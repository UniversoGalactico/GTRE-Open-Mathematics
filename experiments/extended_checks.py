"""Exact finite differential checks for OM-0009--OM-0011."""
from itertools import product,permutations
from collections import Counter
from random import Random
from time import perf_counter
import json
from algorithms.forest import supports_condition,brute_forest,check_witness
from algorithms.cut_completion import repeated_cut
from algorithms.involution import lift,count
from algorithms.trees import all_labeled_trees
from verifiers.graceful import graceful,differences

def forest_cases():
    checked=0;positive=0
    for n,k in ((3,2),(4,1)):
        for bits in product(range(2),repeat=2*n*k):
            a=[list(bits[v*k:(v+1)*k]) for v in range(n)];b=[list(bits[(n+v)*k:(n+v+1)*k]) for v in range(n)]
            for s in product(*(range(min(sum(r[t] for r in a),sum(r[t] for r in b))+1) for t in range(k))):
                pred=supports_condition(a,b,s);w=brute_forest(a,b,s)
                assert pred==(w is not None)
                if w is not None:assert check_witness(a,b,s,w);positive+=1
                checked+=1
    r=Random(20261128);random_checked=0
    for _ in range(500):
        n=r.randrange(2,8);k=r.randrange(1,4);a=[[r.randrange(3) for t in range(k)] for v in range(n)];b=[[r.randrange(3) for t in range(k)] for v in range(n)]
        s=tuple(r.randrange(min(sum(x[t] for x in a),sum(x[t] for x in b),n-1)+1) for t in range(k))
        if sum(s)>n-1:continue
        pred=supports_condition(a,b,s);w=brute_forest(a,b,s);assert pred==(w is not None)
        if w is not None:assert check_witness(a,b,s,w)
        random_checked+=1
    return {'binary_capacity_cases':checked,'feasible':positive,'seeded_cases':random_checked}

def cut_cases():
    checked=0;valid=0;seeds=0
    for n in range(1,7):
        for e in all_labeled_trees(n):
            x=list(range(n))
            if not graceful(n,e,x):continue
            seeds+=1
            for L in range(n+1):
                C={abs(u-v) for u,v in e if min(u,v)<L<=max(u,v)};B=set(range(1,n))-C
                for k in range(1,2*n+1):
                    ans=repeated_cut(n,e,x,L,k);good=not any(b-c==k for c in C for b in B)
                    assert good==(ans is not None)
                    if k>=max(1,max(L,n-L)-1):assert good
                    if ans is not None:
                        ee,xx=ans;assert graceful(n+k,ee,xx)
                        assert ee[:n-1]==list(e)
                        assert xx[:n]==[v+(k if v>=L else 0) for v in x]
                        assert all((0<=u<n and v==n+j) for j,(u,v) in enumerate(ee[n-1:]))
                        assert all((xx[u]>=L+k if n-L>=L else xx[u]<L) for u,v in ee[n-1:])
                        valid+=1
                    checked+=1
    return {'seed_edge_sets':seeds,'cut_batch_cases':checked,'valid_insertions':valid}

def involution_cases():
    checked=0;involutions=0
    for n in range(1,8):
        P=[p for p in permutations(range(n)) if all(p[p[i]]==i for i in range(n))];involutions+=len(P)
        # One canonical first assignment per ordered positive triple of class sizes, with zero-size trailing classes allowed.
        for c0 in range(n+1):
            for c1 in range(n-c0+1):
                c2=n-c0-c1;a=(0,)*c0+(1,)*c1+(2,)*c2
                counts=Counter(tuple(a[p[i]] for i in range(n)) for p in P)
                for b in set(permutations(a)):
                    assert count(a,b)==counts[b]
                    q=lift(a,b);assert (q is not None)==bool(counts[b])
                    if q is not None:assert all(q[q[i]]==i and a[q[i]]==b[i] for i in range(n))
                    checked+=1
    return {'class_assignment_pairs':checked,'involutions_permutations_examined_as_witnesses':involutions}

def run():
    t=perf_counter();return {'forest':forest_cases(),'rank_cut':cut_cases(),'involution':involution_cases(),'seconds':perf_counter()-t,'scope':'finite differential tests; no GTC conclusion'}
if __name__=='__main__': print(json.dumps(run(),indent=2))
