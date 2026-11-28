"""Bounded independent checks for the historical expansion. No external dependencies."""
import json
from collections import Counter, deque
from itertools import combinations, permutations, product
from math import prod
from algorithms.trees import all_labeled_trees, rooted_shapes,shape_edges,random_tree
from algorithms.historical import *
from algorithms.quotient import chain_labeling
from algorithms.cubic import construct
from verifiers.graceful import differences


def literal_count(n,e):return sum(graceful(n,e,f) for f in permutations(range(n)))
def aut_count(n,e):
    E={frozenset(x) for x in e}
    return sum({frozenset((p[u],p[v])) for u,v in e}==E for p in permutations(range(n)))
def compositions(s,k):
    if k==0:
        if s==0:yield ()
    else:
        for x in range(s+1):
            for tail in compositions(s-x,k-1):yield (x,)+tail

def verify():
    c=Counter(); seeds=[]
    for n,shapes in rooted_shapes(6):
        for s in shapes:
            e=shape_edges(s); count=literal_count(n,e)
            assert graceful_count(n,e)==count
            c['counting_rooted_shapes']+=1
            if n>=3:
                assert count%(2*aut_count(n,e))==0;c['symmetry']+=1
            if n<=5:
                B=prod((i*i-j*j)**2 for i,j in combinations(range(1,n),2))
                assert interpolation_coefficient(n,e)==(-1)**(n*(n-1)//2)*B*count;c['grid_coefficients']+=1
            for f in permutations(range(n)):
                if not graceful(n,e,f):continue
                if n<=4: seeds.append((n,e,f))
                p=profile(n,e,f);assert sum(p)==n*(n-1)//2
                ee,g=corona(n,e,f); assert graceful(2*n,ee,g)
                assert profile(2*n,ee,g)==tuple(min(k,2*n-k)+(p[(k+1)//2-1] if (k+1)//2<n else 0) for k in range(1,2*n))
                c['corona']+=1
                for i in range(n-1):
                    g=list(f);u=f.index(i);v=f.index(i+1);g[u],g[v]=g[v],g[u]
                    if graceful(n,e,g):assert profile(n,e,g)==p;c['adjacent_graceful_swaps']+=1
    for a,ea,fa in seeds:
        for k in range(max(1,a-1)):
            if any((fa[x]<=k)==(fa[y]<=k) for x,y in ea):continue
            for b,eb,fb in seeds:
                for u in range(a):
                    for v in range(b):
                        e,f=alpha_splice(a,ea,fa,b,eb,fb,k,u,v)
                        assert graceful(a+b,e,f)==(abs(f[u]-f[a+v])==b);c['alpha_splices']+=1
    # Fixed literal counterexamples.
    e=[(0,1),(0,3),(1,2),(3,4)];f=[0,2,3,4,1];assert graceful(5,e,f)
    g=[x-(x>3) for x in f];assert sorted(abs(g[u]-g[v]) for u,v in e if 2 not in (u,v))==[2,2,3];c['leaf_deletion_witness']+=1
    e=[(1,0),(1,2),(0,3),(0,4)];f=(0,4,2,1,3);q=deque([f]);seen={f}
    while q:
        x=q.popleft()
        for i,j in combinations(range(5),2):
            g=list(x);g[i],g[j]=g[j],g[i];g=tuple(g)
            if g not in seen and graceful(5,e,g):seen.add(g);q.append(g)
    assert seen=={f,(0,4,2,3,1),(4,0,2,1,3),(4,0,2,3,1)}
    def unimodal(x):return any(list(x[:i+1])==sorted(x[:i+1]) and list(x[i:])==sorted(x[i:],reverse=True) for i in range(len(x)))
    assert all(not unimodal(profile(5,e,g)) for g in seen);assert graceful(5,e,(0,2,1,3,4)) and unimodal(profile(5,e,(0,2,1,3,4)));c['profile_component']+=len(seen)
    for n in range(1,8):
        e=[(0,i) for i in range(1,n)]; signed=0; count=0
        for f in permutations(range(n)):
            d=differences(e,f)
            if len(set(d))==len(d):signed+=(-1)**sum(x>y for x,y in combinations(d,2));count+=1
        assert count>0
        if n>=3:assert signed==0;c['signed_cancellation_stars']+=1
    for n in range(2,9):
        for seed in range(12):
            e=random_tree(n,seed);f=construct(n,e,0)
            for mask in range(1,1<<(n-1)):
                moved={i for i in range(1,n) if mask>>(i-1)&1}
                for t in (-7,-2,-1,1,2,7):
                    g=[x+(t if i in moved else 0) for i,x in enumerate(f)]
                    assert translation_criterion(n,e,f,0,moved,t)==consistent(n,e,g,0);c['translations']+=1
    # Degree multisets (all ordered compositions, deduplicated), independently enumerate rainbow edge choices for n<=6.
    for n in range(2,8):
        ds={tuple(sorted(x+1 for x in row)) for row in compositions(n-2,n)}
        for d in ds:
            ordered,e=degree_order(list(d));assert sorted(ordered)==list(d) and graceful(n,e,list(range(n)))
            assert ordered==[sum(i in uv for uv in e) for i in range(n)];c['degree_multisets']+=1
            if n<=6:
                matches=0
                for es in product(*[[(i,i+j) for i in range(n-j)] for j in range(1,n)]):
                    if ordered==[sum(i in uv for uv in es) for i in range(n)]:matches+=1
                assert matches==1;c['degree_uniqueness']+=1
    for b in range(201):
        for a in range(b+1):
            p=rainbow_matching(a,b);k=min(b-a+1,(2*b+3)//3)
            assert len(p)==len({x for x,y in p})==len({y for x,y in p})==len({x+y for x,y in p})==k
            assert all(x>=0 and y>=0 and a<=x+y<=b for x,y in p);c['matching_intervals']+=1
    for n in range(1,9):
        for m in compositions(n,n):
            assert syndrome_le_one(m)==(n-sum(x>0 for x in m)<=1);c['syndrome_histograms']+=1
    for a in range(1,10):
        n=2**a;e=[(i,i+1) for i in range(n-1)];f=chain_labeling(n,e,0,tuple(2**j for j in range(1,a+1)))
        assert Counter(differences(e,f))==Counter({2**j:2**(a-j-1) for j in range(a)})
        assert sorted(f)==list(range(n)) and f[0]==n-1;c['dyadic_paths']+=1
    for n in range(2,15):
        e=[(i,i+1) for i in range(n-1)]; f=[0]+[2**j for j in range(n-2,-1,-1)]
        assert consistent(n,e,f,0) and max(f)==2**(n-2)
        c['fixed_order_paths']+=1
    for n in range(2,9):
        e=[(i,i+1) for i in range(n-1)]; valid=[]
        for x in permutations(range(1,n)):
            if graceful(n,e,(0,)+x):valid.append((0,)+x)
        assert len(valid)==1;c['unique_endpoint_grace']+=1
    return dict(c)
if __name__=='__main__':print(json.dumps(verify(),sort_keys=True))
