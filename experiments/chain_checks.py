"""Finite differential checks of the divisibility-chain construction."""
from algorithms.quotient import chain_labeling
from algorithms.trees import rooted_shapes,shape_edges,random_tree
from time import perf_counter
import json

def verify(n,e,r,chain):
    f=chain_labeling(n,e,r,chain)
    assert sorted(f)==list(range(n)) and f[r]==n-1
    assert all(sum(abs(f[u]-f[v])%d==0 for u,v in e)==(n-1)//d for d in chain)

def run():
    start=perf_counter();cases=0;trees=0
    chains=((2,4,8,16),(3,6,30),(5,35),(2,6,42),(7,),(3,9,27),(4,12,48),())
    for n,shapes in rooted_shapes(10):
        for shape in shapes:
            e=shape_edges(shape);trees+=1
            for c in chains:verify(n,e,0,c);cases+=1
    for n in (30,100,500):
        for seed in range(8):
            e=random_tree(n,seed)
            for c in chains:verify(n,e,seed%n,c);cases+=1
    return {'rooted_trees':trees,'chain_cases':cases,'chains':chains,'seconds':perf_counter()-start,'scope':'finite evidence; not GTC'}
if __name__=='__main__':print(json.dumps(run(),indent=2))
