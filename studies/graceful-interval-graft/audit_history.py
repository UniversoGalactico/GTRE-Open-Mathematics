#!/usr/bin/env python3
"""Independent direct/reverse audits. No fast cut theorem or C++ calls."""
import argparse
import functools
import itertools
import json
import sys
from collections import Counter
from graft import tree,resolve

def norm(e):
    return tuple(sorted(tuple(sorted(x)) for x in e))

def num(t):
    f=t["labels"];return norm((f[a],f[b]) for a,b in t["edges"])

def graceful(n,e):
    return sorted(abs(x-y) for x,y in e)==list(range(1,n))

def rooted_codes(n,e):
    adj=[[] for _ in range(n)]
    for a,b in e:adj[a].append(b);adj[b].append(a)
    def enc(v,p):
        return '('+''.join(sorted(enc(w,v)for w in adj[v] if w!=p))+')'
    return tuple(enc(i,-1)for i in range(n))

def fc(n,e):return min(rooted_codes(n,e))

def all_shapes(prev,n):
    out={}
    for e in prev.values():
        for u in range(n-1):
            new=e+((u,n-1),);out.setdefault(fc(n,new),new)
    return out

def direct_next(states,n):
    out=set()
    for e in states:
        for g in range(n+1):
            # Directly compute actual shifted differences; no gap-signature rule.
            shifted=tuple((a+(a>=g),b+(b>=g))for a,b in e)
            ds={b-a for a,b in shifted}
            if len(ds)!=len(e):continue
            for v in range(n):
                q=v+(v>=g);h=abs(q-g)
                if h not in ds:out.add(norm(shifted+((q,g),)))
    return out

def old_steps(n,e):
    degrees=Counter(k for edge in e for k in edge)
    for rank,d in sorted(degrees.items()):
        if d!=1:continue
        other=next(b if a==rank else a for a,b in e if rank in (a,b))
        small=norm((a-(a>rank),b-(b>rank)) for a,b in e if rank not in (a,b))
        if graceful(n-1,small):yield rank,other,small

@functools.lru_cache(maxsize=None)
def peel(n,e):
    if n==1:return ()
    for rank,_,small in old_steps(n,e):
        hist=peel(n-1,small)
        if hist is not None:return (rank,)+hist
    return None

def labels_for_shape(n,edges):
    """All n! vertex assignments, excluding a prefix only on duplicate differences."""
    adj=[set()for _ in range(n)]
    for a,b in edges:adj[a].add(b);adj[b].add(a)
    order=[];unused=set(range(n))
    while unused:
        v=max(unused,key=lambda x:(len(adj[x]&set(order)),len(adj[x]),-x))
        order.append(v);unused.remove(v)
    back=[tuple(adj[v]&set(order[:i]))for i,v in enumerate(order)]
    f=[0]*n; allbits=(1<<n)-1
    def dfs(k,free,used):
        if k==n:
            yield tuple(f);return
        v=order[k]
        while free:
            bit=free&-free;free-=bit; x=bit.bit_length()-1
            edge_bits=0
            for w in back[k]:
                mask=1<<abs(x-f[w])
                if (used|edge_bits)&mask:break
                edge_bits|=mask
            else:
                f[v]=x
                # available ranks here exclude all earlier parents, not merely ranks above x
                occupied=sum(1<<f[z] for z in order[:k+1])
                yield from dfs(k+1,allbits^occupied,used|edge_bits)
    return dfs(0,allbits,0)

def iso(e1,e2,n):
    """Return one bijection from numeric vertices of e1 to those of e2."""
    def adjof(e):
        d=[[] for _ in range(n)]
        for a,b in e:d[a].append(b);d[b].append(a)
        return d
    a,b=adjof(e1),adjof(e2)
    def code(adj,v,p):
        return '('+''.join(sorted(code(adj,w,v)for w in adj[v] if w!=p))+')'
    r=0; sig=code(a,0,-1)
    t=next(i for i in range(n)if code(b,i,-1)==sig)
    bij={}
    def match(x,y,px,py):
        bij[x]=y
        aa=sorted((code(a,u,x),u)for u in a[x] if u!=px)
        bb=sorted((code(b,v,y),v)for v in b[y] if v!=py)
        assert [z[0]for z in aa]==[z[0]for z in bb]
        for (_,u),(_,v) in zip(aa,bb):match(u,v,x,y)
    match(r,t,-1,-1)
    assert norm((bij[x],bij[y])for x,y in e1)==e2
    return bij

def history_steps(n,e,ids):
    """Produce actual operations from reverse deletion; ids indexed by current rank."""
    if n==1:return [{"start":ids[0]}]
    for gap,other,small in old_steps(n,e):
        if peel(n-1,small) is not None:
            return history_steps(n-1,small,ids[:gap]+ids[gap+1:])+[{"leaf":ids[gap],"at":ids[other],"gap":gap}]
    raise AssertionError("not hereditary")

def repair(n,e,states_by_shape):
    """One relabel, finitely checkable from singleton; final numeric ranks are IDs."""
    for gap,other,parent in old_steps(n,e):
        p=states_by_shape.get(fc(n-1,parent))
        if p is None:continue
        bij=iso(p,parent,n-1)
        names=[bij[i]+(bij[i]>=gap)for i in range(n-1)]
        steps=history_steps(n-1,p,names)
        steps.append({"relabel":list(range(n-1))})
        steps.append({"leaf":gap,"at":other,"gap":gap})
        cert={"schema":"researchforge.graceful.history/1","steps":steps,
              "result":{"labels":list(range(n)),"edges":[list(q)for q in e]}}
        return cert
    return None

def history_audit(limit=12,cert_id=None):
    states={()};shapes={'()':()}; history_by_shape={}
    for n in range(1,limit+1):
        if n>1:
            states=direct_next(states,n-1);shapes=all_shapes(shapes,n)
        parent_map=history_by_shape;history_by_shape={}
        for e in sorted(states):history_by_shape.setdefault(fc(n,e),e)
        absent=sorted(shapes.keys()-history_by_shape.keys())
        assert set(history_by_shape)<=set(shapes)
        if cert_id is None:print(f"n={n} labeled_histories_as_edge_sets={len(states)} unrooted_shapes={len(shapes)} absent={len(absent)}")
    if limit==12:
        assert len(absent)==4
        for i,shape in enumerate(absent):
            if cert_id not in (None,i):continue
            e=shapes[shape];n=limit; named=distinct=peelable=0; nums=set();cert=None
            for f in labels_for_shape(n,e):
                named+=1;actual=norm((f[a],f[b])for a,b in e)
                if actual in nums:continue
                nums.add(actual);distinct+=1
                assert graceful(n,actual)
                peelable+=peel(n,actual) is not None
                if cert is None:cert=repair(n,actual,parent_map)
            assert named and distinct and not peelable and cert is not None
            resolve(cert)
            if cert_id is None:print(json.dumps(dict(index=i,canonical_shape=shape,edges=e,named=named,distinct=distinct,peelable=peelable,reset_count=1),separators=(",",":")))
            else:print(json.dumps(cert,separators=(",",":")))

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--order",type=int,choices=range(1,13),default=12)
    a.add_argument("--certificate",type=int,choices=range(4),metavar="0..3")
    ns=a.parse_args()
    if ns.certificate is not None and ns.order!=12:a.error("the four repairs are at order 12")
    history_audit(ns.order,ns.certificate)
