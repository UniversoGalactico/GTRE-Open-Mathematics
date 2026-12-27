#!/usr/bin/env python3
"""ResearchForge Math · ordinary graceful interval grafts. Standard library only."""
import argparse
import json
import sys
from pathlib import Path

SCHEMA = "researchforge.graceful.interval-graft/1"
class Invalid(ValueError):
    pass

def nat(x):
    return type(x) is int and x >= 0

def need(test, why):
    if not test: raise Invalid(why)

def tree(t):
    """Check actual named topology and both bijections, not just the weight sum."""
    need(type(t) is dict and set(t) == {"labels","edges"}, "expected labels + edges")
    labels, edges = t["labels"], t["edges"]
    need(isinstance(labels,list) and labels and all(map(nat,labels)), "invalid vertex ranks")
    n = len(labels)
    need(sorted(labels)==list(range(n)), "ranks must permute 0..n-1")
    need(isinstance(edges,list) and len(edges)==n-1, "a tree needs n-1 edges")
    roots = list(range(n))
    def rep(i):
        while roots[i]!=i:
            roots[i]=roots[roots[i]]; i=roots[i]
        return i
    weights = set()
    for e in edges:
        need(isinstance(e,(tuple,list)) and len(e)==2 and all(nat(z) and z<n for z in e), "invalid endpoints")
        a,b=e; x,y=rep(a),rep(b)
        need(x!=y, "cycle, duplicate edge, or loop")
        roots[x]=y
        d=abs(labels[a]-labels[b]); need(d not in weights,"repeated edge difference")
        weights.add(d)
    need(weights==set(range(1,n)), "wrong difference set")
    return {"labels":list(labels),"edges":[list(e) for e in edges]}

def numeric(t):
    a=t["labels"]
    return [(a[x],a[y]) for x,y in t["edges"]]

def sweep(edges,n,r):
    """All n+1 gaps on a fixed graceful base; O(n) updates, independent of r.
    Yields gap, the bridge length forced by the moment, and eligibility."""
    need(nat(r) and r>0, "positive block width required")
    events=[[] for _ in range(n+1)]
    for a,b in edges:
        x,y=sorted((a,b)); d=y-x
        events[x+1].append((-1,d)); events[y+1].append((1,d))
    j=n-1; total=n*(n-1)//2; bad=sum(d%r!=0 for d in range(1,n))
    for g,changes in enumerate(events):
        for sign,d in changes:
            j+=sign; total+=sign*d; bad+=sign*(d%r!=0)
        # j distinct positive multiples: minimum sum iff these are r,2r,...,jr.
        yield g,r*(j+1),bad==0 and 2*total==r*j*(j+1)


def spectrum(base,u):
    """Full free-tip width spectrum r>=2 for one fixed base labeling and vertex."""
    n=len(base["labels"])
    need(nat(u) and u<n,"attachment ID outside base")
    root=base["labels"][u]
    if n==1:
        return {"scope":"fixed labeled base, free tip, widths >= 2","gaps":[0,1],"ray_from":2}
    ed=numeric(base)
    g=next(max(x,y) for x,y in ed if abs(x-y)==1)
    same=[abs(x-y) for x,y in ed if (x<g)==(y<g)]
    out={"scope":"fixed labeled base, free tip, widths >= 2","gap":g,"noncrossing_count":len(same)}
    if not same:
        out["ray_from"]=max(2,(g-root if root<g else root-g+1))
    else:
        r=min(same); j=len(same); h=r*(j+1)
        # The values are distinct positives; no sorting or search over widths.
        possible=r>=2 and all(d%r==0 for d in same) and max(same)==r*j
        nr=root+r*(root>=g)
        tips=[x-g for x in (nr-h,nr+h) if g<=x<g+r] if possible else []
        out["widths"]=[r] if tips else []
        if tips:out["tip_rank"]=tips[0]
    return out

def fits(base,block,u,v):
    n,r=len(base["labels"]),len(block["labels"])
    need(nat(u) and u<n and nat(v) and v<r,"attachment ID outside input tree")
    root,tip=base["labels"][u],block["labels"][v]
    if r>=2:
        spec=spectrum(base,u)
        if "gaps" in spec: return [g for g in spec["gaps"] if abs(root+r*(root>=g)-g-tip)==r]
        g=spec["gap"]
        if "ray_from" in spec:
            return [g] if r>=spec["ray_from"] and abs(root+r*(root>=g)-g-tip)==r else []
        return [g] if spec["widths"]==[r] and tip==spec["tip_rank"] else []
    return [g for g,h,ok in sweep(numeric(base),n,r)
            if ok and abs(root+r*(root>=g)-g-tip)==h]

def assemble(base,block,g,u,v):
    n,r=len(base["labels"]),len(block["labels"])
    need(nat(g) and g<=n,"gap outside 0..n")
    need(nat(u) and u<n and nat(v) and v<r,"attachment ID outside input tree")
    return {"labels":[x+r*(x>=g) for x in base["labels"]]+[g+x for x in block["labels"]],
            "edges":[list(e) for e in base["edges"]]+[[n+a,n+b] for a,b in block["edges"]]+[[u,n+v]]}


def replay_history(obj):
    need(type(obj) is dict and set(obj)=={"schema","steps","result"},"invalid history envelope")
    target=tree(obj["result"]);n=len(target["labels"]);ops=obj["steps"]
    need(type(ops) is list and ops and type(ops[0]) is dict and set(ops[0])=={"start"},"missing unique initial vertex")
    u=ops[0]["start"];need(nat(u) and u<n,"invalid start vertex")
    f={u:0}; ed=[]
    def valid_stage():
        ranks=sorted(f.values());N=len(ranks)
        need(ranks==list(range(N)) and sorted(abs(f[a]-f[b])for a,b in ed)==list(range(1,N)),
             "intermediate graph is not graceful")
    for op in ops[1:]:
        need(type(op) is dict,"history steps must be records")
        if set(op)=={"leaf","at","gap"}:
            leaf,at,g=op["leaf"],op["at"],op["gap"]
            need(nat(leaf) and leaf<n and leaf not in f and nat(at) and at in f and nat(g) and g<=len(f),
                 "invalid leaf, parent, or gap")
            f={i:z+(z>=g)for i,z in f.items()}; f[leaf]=g;ed.append([at,leaf])
        elif set(op)=={"relabel"}:
            L=op["relabel"]
            need(type(L) is list and len(L)==len(f) and all(map(nat,L)),"invalid replacement ranks")
            f=dict(zip(sorted(f),L))
        else:raise Invalid("unrecognized history step")
        valid_stage()
    need(len(f)==n and [f[i]for i in range(n)]==target["labels"],"history gives different final labels")
    norm=lambda es:sorted(tuple(sorted(e)) for e in es)
    need(norm(ed)==norm(target["edges"]),"history gives a different final topology")
    return target

def resolve(obj,depth=0):
    """Standalone replay: recurses over certificates without invoking the fast search."""
    need(depth<=128,"certificate nesting exceeds 128")
    if type(obj) is not dict or "schema" not in obj: return tree(obj)
    if obj["schema"]=="researchforge.graceful.history/1": return replay_history(obj)
    need(set(obj)=={"schema","base","block","gap","bridge","noncrossing","result"} and obj["schema"]==SCHEMA,
         "unsupported certificate or unexpected fields")
    a,b=resolve(obj["base"],depth+1),resolve(obj["block"],depth+1)
    uv=obj["bridge"]
    need(isinstance(uv,list) and len(uv)==2,"bridge needs two named vertex IDs")
    g=obj["gap"]; result=tree(assemble(a,b,g,*uv))
    need(result==tree(obj["result"]),"claimed result differs from actual named-edge graft")
    same=sorted(abs(x-y) for x,y in numeric(a) if (x<g)==(y<g))
    r=len(b["labels"]); u,v=uv; h=abs(result["labels"][u]-result["labels"][len(a["labels"])+v])
    need(isinstance(obj["noncrossing"],list) and all(map(nat,obj["noncrossing"])) and
         obj["noncrossing"]==same==list(range(r,r*(len(same)+1),r)) and h==r*(len(same)+1),
         "inconsistent gap signature")
    return result

def make(a,b,g,u,v):
    left,right=resolve(a),resolve(b)
    need(g in fits(left,right,u,v), "this fixed pair of labelings does not admit that graft")
    result=assemble(left,right,g,u,v)
    cert={"schema":SCHEMA,"base":a,"block":b,"gap":g,"bridge":[u,v],
          "noncrossing":sorted(abs(x-y) for x,y in numeric(left) if (x<g)==(y<g)),
          "result":result}
    resolve(cert)
    return cert

def singleton():return {"labels":[0],"edges":[]}
def sample():
    # Nontrivial r=2, one old noncrossing edge of length 2 (not an alpha cut).
    t={"labels":[0,1,2,3,4],"edges":[[0,4],[0,3],[2,4],[0,1]]}
    b={"labels":[0,1],"edges":[[0,1]]}
    return make(t,b,1,3,0)

def read(path):
    return json.load(sys.stdin) if path=="-" else json.loads(Path(path).read_text(encoding="utf-8"))

def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    modes=p.add_subparsers(dest="mode",required=True)
    modes.add_parser("example",help="emit a replayable certificate")
    c=modes.add_parser("check",help="verify a raw named tree or a nested JSON certificate");c.add_argument("file")
    c=modes.add_parser("spectrum",help="all possible widths >=2, no fixed block-tip rank");c.add_argument("file");c.add_argument("--at",type=int,required=True)
    for name in ("find","build"):
        c=modes.add_parser(name); c.add_argument("base");c.add_argument("block")
        c.add_argument("--at",type=int,required=True,help="vertex ID in base");c.add_argument("--tip",type=int,required=True,help="vertex ID in block")
        if name=="build":c.add_argument("--gap",type=int,required=True)
    a=p.parse_args(argv)
    try:
        if a.mode=="example": out=sample()
        elif a.mode=="spectrum": out=spectrum(resolve(read(a.file)),a.at)
        elif a.mode=="check":
            obj=read(a.file);treeout=resolve(obj);out={"valid":True,"vertices":len(treeout["labels"]),"weights":sorted(abs(x-y) for x,y in numeric(treeout))}
            if obj.get("schema")=="researchforge.graceful.history/1":out["explicit_relabels"]=sum("relabel" in op for op in obj["steps"])
        else:
            base,block=read(a.base),read(a.block)
            if a.mode=="find":
                out={"scope":"fixed supplied labelings and named bridge","gaps":fits(resolve(base),resolve(block),a.at,a.tip)}
            else:out=make(base,block,a.gap,a.at,a.tip)
        print(json.dumps(out,separators=(",",":")));return 0
    except (Invalid,OSError,UnicodeError,json.JSONDecodeError) as e:
        print("invalid:",e,file=sys.stderr); return 2

if __name__=="__main__":sys.exit(main())
