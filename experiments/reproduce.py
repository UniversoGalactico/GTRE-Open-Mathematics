"""Deterministic local reproducibility suite with explicit finite domains."""
from collections import Counter
from time import perf_counter
import argparse,json
from algorithms.trees import rooted_shapes,shape_edges,random_tree
from algorithms.constructive import root_reserve_labels,irredundant_quota,parity_labeling
from algorithms.cubic import construct
from verifiers.graceful import adjacency,consistent,graceful,quotas,is_tree
from experiments.defect_barrier import verify

def check_cubic(n,edges,x,root):
    if not consistent(n,edges,x,root) or max(x)>160*(4*n+1)*n*n:raise AssertionError('cubic certificate invalid')
    adj=adjacency(n,edges);p={root:None};order=[root];perm={}
    for u in order:
        for v in adj[u]:
            if v not in p:p[v]=u;order.append(v);perm[x[v]]=abs(x[v]-x[u])
    visited=set()
    for a in perm:
        if a in visited:continue
        b=a;k=0
        while b not in visited:visited.add(b);k+=1;b=perm[b]
        if b!=a or k>4:raise AssertionError('cycle certificate invalid')

def run(max_order=10):
    start=perf_counter();counts={};cases=0;max_label=0
    for n,shapes in rooted_shapes(max_order):
        counts[n]=len(shapes)
        for shape in shapes:
            edges=shape_edges(shape);x=construct(n,edges,0);check_cubic(n,edges,x,0)
            z=root_reserve_labels(n,edges,0);assert consistent(n,edges,z,0)
            y=parity_labeling(n,edges);assert sorted(y)==list(range(n)) and quotas(edges,y,2)[1]==(n-1)//2
            cases+=1;max_label=max(max_label,max(x))
    quota_cases=0
    for n in range(3,81):
        for d in range(2,n):
            e,x=irredundant_quota(n,d)
            assert is_tree(n,e) and quotas(e,x,n-1)==[(n-1)//k-(k==d) for k in range(1,n)]
            quota_cases+=1
    structured=0
    for n in (20,100,500):
        for seed in range(8):
            e=random_tree(n,seed);check_cubic(n,e,construct(n,e,seed%n),seed%n);structured+=1
        for e in ([(v-1,v) for v in range(1,n)],[(0,v) for v in range(1,n)], [((v-1)//2,v) for v in range(1,n)]):
            for r in (0,n-1):check_cubic(n,e,construct(n,e,r),r);structured+=1
    return {'rooted_nonisomorphic_counts':counts,'rooted_cases':cases,'rooted_cases_max_cubic_label':max_label,'quota_cases':quota_cases,'random_and_structured_cases':structured,'defect_counterexample':verify(),'seconds':perf_counter()-start,'scope':'finite evidence; no general GTC conclusion'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--max-order',type=int,default=10);a=p.parse_args();print(json.dumps(run(a.max_order),indent=2))
