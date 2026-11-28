"""Deterministic larger structured/rerooted stress checks of OM-0007.
This verifies exact certificates and cycle/range bounds, not the universal proof.
"""
from collections import Counter
from random import Random
from time import perf_counter
import json
from algorithms.cubic import construct
from algorithms.trees import random_tree
from experiments.reproduce import check_cubic
from verifiers.graceful import is_tree


def families(n):
    yield 'path',[(v-1,v) for v in range(1,n)]
    yield 'star',[(0,v) for v in range(1,n)]
    yield 'binary',[((v-1)//2,v) for v in range(1,n)]
    yield 'ternary',[((v-1)//3,v) for v in range(1,n)]
    k=max(1,n//2)
    yield 'broom',[(v-1,v) for v in range(1,k)]+[(k-1,v) for v in range(k,n)]
    yield 'comb',[(v-1,v) for v in range(1,k)]+[((v-k)%k,v) for v in range(k,n)]
    # Alternating high-branch vertices and deep heavy chains; all indices decrease to root.
    for seed in (13,42):
        r=Random(seed);edges=[];head=0
        for v in range(1,n):
            if v%5 in (0,1,2):edges.append((head,v));head=v
            else:edges.append((max(0,head-r.randrange(min(head,9)+1)),v))
        yield 'fan_heavy_'+str(seed),edges
    for seed in (19,37):yield 'prufer_'+str(seed),random_tree(n,seed)


def verify():
    start=perf_counter();counts=Counter();max_ratio=(0,1,None);max_label=0;vertices=0
    for n in (128,512,2048,8192):
        for name,e in families(n):
            assert is_tree(n,e)
            for root in (0,n//2,n-1):
                f=construct(n,e,root);check_cubic(n,e,f,root)
                bound=160*(4*n+1)*n*n;maximum=max(f)
                if maximum*max_ratio[1]>max_ratio[0]*bound:max_ratio=(maximum,bound,(n,name,root))
                counts[name]+=1;vertices+=n;max_label=max(max_label,maximum)
    return {'cases_by_family':dict(sorted(counts.items())),'total_cases':sum(counts.values()),'vertices_checked':vertices,'largest_label':max_label,'largest_bound_fraction':{'numerator':max_ratio[0],'denominator':max_ratio[1],'case':max_ratio[2]},'seconds':perf_counter()-start,'scope':'10 deterministic tree families, 4 orders, 3 prescribed roots; finite stress checks only'}
if __name__=='__main__':print(json.dumps(verify(),indent=2))
