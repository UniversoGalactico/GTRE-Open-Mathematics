"""Independent audits for rooted consecutive-block attachments."""
from itertools import permutations
from collections import Counter
def trees(n):
    parent=list(range(n))
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    e=[]
    def dfs(d):
        if d<=0:
            yield tuple(e)
            return
        for a in range(n-d):
            b=a+d; i,j=root(a),root(b)
            if i==j:continue
            parent[i]=j;e.append((a,b))
            yield from dfs(d-1)
            e.pop();parent[i]=i
    yield from dfs(n-1)
def codes(n,e):
    adj=[[] for _ in range(n)]
    for a,b in e:adj[a].append(b);adj[b].append(a)
    def rec(v,p):return '('+''.join(sorted(rec(k,v) for k in adj[v] if k!=p))+')'
    return [rec(v,-1) for v in range(n)]
def find(n,rs):
    allkeys=set(); hit={r:set() for r in rs}; counts=0; reprs={}
    for e in trees(n):
        ed=sorted(e)
        reflected=sorted((n-1-b,n-1-a) for a,b in e)
        if ed>reflected:continue
        counts+=1;k=codes(n,e);allkeys.update(k)
        for i,x in enumerate(k):reprs.setdefault(x,(e,i))
        for g in range(n+1):
            non=[b-a for a,b in e if not a<g<=b]
            for r in rs:
                h=r*(len(non)+1)
                if set(non)!=set(range(r,h,r)):continue
                for v in range(n):
                    t=v+r*(v>=g)
                    if any(g<=j<g+r for j in [t-h,t+h]):hit[r].add(k[v])
    print('n=%d canonical_graceful_labelsets=%d rooted_shapes_seen=%d'%(n,counts,len(allkeys)),[(r,len(allkeys-hit[r])) for r in rs])
    for r in rs:
        fail=sorted(allkeys-hit[r])
        if fail:print('first',r,fail[0],reprs[fail[0]])
def nine():
    edges=[(0,8),(0,7),(0,6),(0,5),(1,5),(1,4),(3,5),(2,3)]
    count=0; alpha=0; aligned=Counter(); root_ok=Counter()
    for f in permutations(range(9)):
        ranks=[(f[x],f[y])for x,y in edges]
        if sorted(abs(x-y) for x,y in ranks)!=list(range(1,9)):continue
        count+=1
        for g in range(10):
            s=sorted(abs(x-y) for x,y in ranks if (x<g)==(y<g))
            if not s:alpha+=1
            for r in range(1,9):
                h=(len(s)+1)*r
                if s!=list(range(r,h,r)):continue
                aligned[r]+=1;u=f[2]+r*(f[2]>=g)
                if any(g<=x<g+r for x in (u-h,u+h)):root_ok[r]+=1
    assert (count,alpha,dict(aligned),dict(root_ok))==(360,0,{1:1752,2:120},{1:132})
    print("named ordinary graceful layouts:",count,"all-crossing cuts:",alpha,
          "aligned by width:",sorted(aligned.items()),"usable at root 2:",sorted(root_ok.items()))
if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rooted-through",type=int,choices=range(1,10))
    a=p.parse_args();nine()
    if a.rooted_through:
        for n in range(1,a.rooted_through+1):find(n,range(1,9))
