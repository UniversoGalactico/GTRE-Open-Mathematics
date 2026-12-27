"""Exact repair distance for the four minimal counterexamples (named rank sequences).
Computes minimum |i-j| for a *single* graceful rank transposition anywhere in
a complete history. A reverse state remembers actual named vertices, not just shape."""
from functools import lru_cache
from audit_history import labels_for_shape
from target_dp import E,grow_edges
from graft import resolve
from collections import Counter
import argparse,json
targets=[[(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(4,7),(7,8),(8,9),(9,10),(9,11)],E,
         [(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(4,7),(4,8),(5,9),(6,10),(9,11)],
         [(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(4,7),(7,8),(7,9),(8,10),(9,11)]]
def solve(edges,idx,witness=False):
    N=len(edges)+1;layers=[set(x)for x in grow_edges(edges,False)]
    def deletions(xs):
        rank={v:i for i,v in enumerate(xs)}
        adj={v:[]for v in xs}
        for a,b in edges:
            if a in rank and b in rank:adj[a].append(b);adj[b].append(a)
        for i,v in enumerate(xs):
            if len(adj[v])!=1:continue
            ys=xs[:i]+xs[i+1:];rr={x:j for j,x in enumerate(ys)}
            if len({abs(rr[a]-rr[b])for a,b in edges if a in rr and b in rr})==len(ys)-1:
                yield ys,{"leaf":v,"at":adj[v][0],"gap":i}
    @lru_cache(None)
    def prefix(xs):
        if len(xs)==1:return [{"start":xs[0]}]
        for y,op in deletions(xs):
            if y in layers[len(y)]:return prefix(y)+[op]
        raise AssertionError("unreachable prefix")
    @lru_cache(None)
    def repair(xs):
        n=len(xs);best=(N+1,None)
        for i in range(n):
            for j in range(i+1,n):
                if j-i>=best[0]:break
                ys=list(xs);ys[i],ys[j]=ys[j],ys[i];ys=tuple(ys)
                if ys not in layers[n]:continue
                fs={v:i for i,v in enumerate(xs)}
                best=(j-i,prefix(ys)+[{"relabel":[fs[v]for v in sorted(xs)]}])
        for ys,op in deletions(xs):
            d,path=repair(ys)
            if d<best[0]:best=(d,path+[op])
        return best
    histogram=Counter();full_depth=Counter();best=(N+1,None)
    @lru_cache(None)
    def depth(xs):return max((1+depth(y) for y,_ in deletions(xs)),default=0)
    for f in labels_for_shape(N,edges):
        xs=tuple(sorted(range(N),key=lambda x:f[x]))
        full_depth[depth(xs)]+=1
        d,path=repair(xs);histogram[d]+=1
        if d<best[0]:
            obj={"schema":"researchforge.graceful.history/1","steps":path,"result":{"labels":list(f),"edges":[list(e)for e in edges]}}
            resolve(obj);best=(d,obj)
    if witness:
        if best[1] is None:raise SystemExit("no one-transposition repair")
        print(json.dumps(best[1],separators=(",",":")))
    else:print(json.dumps({"index":idx,"minimum_rank_distance":None if best[1] is None else best[0],
          "named_by_best_distance":{("none"if k>N else str(k)):v for k,v in sorted(histogram.items())},
          "named_by_maximum_reverse_steps":dict(sorted(full_depth.items()))},separators=(",",":")),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--witness",type=int,choices=range(4))
    a=p.parse_args()
    for i,e in enumerate(targets):
        if a.witness is None or a.witness==i:solve(e,i,a.witness is not None)
