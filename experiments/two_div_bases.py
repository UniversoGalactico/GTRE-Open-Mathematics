"""Exhaustive literal test of BLOCK-2 at d=3, no external data."""
from itertools import combinations,product,permutations
from time import perf_counter
import json

def run():
    start=perf_counter(); edges=list(product(range(3),range(3,6))); perms=list(permutations(range(3)))
    assignments=[a+b for a in perms for b in perms]; checked=0
    for h in range(4):
        for H in combinations(edges,h):
            groups=[{v} for v in range(6)]
            for u,v in H:
                a=next(g for g in groups if u in g);b=next(g for g in groups if v in g)
                assert a is not b;groups.remove(a);groups.remove(b);groups.append(a|b)
            for anchors in product(range(-1,3),repeat=6):
                R=[v for v,a in enumerate(anchors) if a>=0]
                if not R or len(R)+h>6 or any(sum(v in g for v in R)>1 for g in groups):continue
                if h==0 and (not any(v<3 for v in R) or not any(v>=3 for v in R)):continue
                checked+=1
                assert any(sum(f[u]==f[v] for u,v in H)+sum(f[v]==anchors[v] for v in R)==2 for f in assignments),(H,anchors)
    assert checked==66474
    return {'interfaces':checked,'permutation_pairs':len(assignments),'seconds':perf_counter()-start,'counterexamples':0,'scope':'all literal d=3 interfaces satisfying the precise BLOCK-2 assumptions'}
if __name__=='__main__':print(json.dumps(run(),indent=2))
