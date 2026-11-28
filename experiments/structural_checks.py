"""Finite checks of modular reconstruction, cut geometry, and rooted families."""
from collections import Counter
from itertools import combinations,product
from time import perf_counter
import json
from algorithms.folded import projection,from_alpha,normal_form,sharp_tree,third_projection_blind,fold
from algorithms.cut_geometry import good_cuts,compatible,insert_batches
from algorithms.rooted_families import family,root_zero,brute_root_zero
from algorithms.trees import all_labeled_trees
from verifiers.graceful import graceful,differences

def modular_checks():
    bases=0;cases=0;third=0;sharp=0
    for q in range(4,41):
        for k in range(2,q//2+1):
            e,x=sharp_tree(q,k);m=q+k
            w=Counter(differences(e,list(range(m+1))));v=[w[d]-1 for d in range(1,m+1)]
            assert v==from_alpha(q,[-1]*(k-1)) and sum(w[d]==0 for d in range(1,m+1))==2*(k-1)
            assert not any(projection(v,q)) and not any(projection(v,q+1)) and graceful(m+1,e,x);sharp+=1
            for j in range(2,k+1):
                a=[0]*(k-1);a[j-2]=1;v=from_alpha(q,a)
                assert not any(projection(v,q)) and not any(projection(v,q+1)) and normal_form(q,v)==a
                assert sum(d*d*x for d,x in enumerate(v,1))==2*q*(q+1);bases+=1
        for p in range(2,81):
            v=from_alpha(q,[1]);assert (not any(projection(v,p)))==third_projection_blind(q,p);third+=1
    for q in range(4,13):
        for k in range(2,q//2+1):
            for a in product(range(-1,3),repeat=k-1):
                v=from_alpha(q,a);assert normal_form(q,v)==list(a)
                hist=[1+x for x in v]
                if min(hist)>=0:assert hist.count(0)<=2*(k-1)
                if all(sum(x*d**(2*t) for d,x in enumerate(v,1))==0 for t in range(1,k)):assert not any(a)
                cases+=1
    return {'sharp_trees':sharp,'basis_checks':bases,'coefficient_vectors':cases,'third_modulus_cases':third}

def cut_checks():
    seeds=0;pair_cases=0;vecs=0
    for n in range(1,7):
        for e in all_labeled_trees(n):
            if not graceful(n,e,list(range(n))):continue
            seeds+=1;G=good_cuts(n,e);interior=[a for c,a,p in G if 0<c<n];assert len(interior)==len(set(interior));assert all(interior[j]<=max(interior[i],interior[k]) for i,j,k in combinations(range(len(interior)),3));bad=n-1-len(interior);assert bad!=1
            if bad==2:
                a,b=sorted(set(range(1,n))-set(interior));assert b-a>=3
            triples=[(c,a,p) for c,a,P in G for p in P]
            for t1,t2 in combinations(triples,2):
                if t1[0]==t2[0] or t1[1]==t2[1]:continue
                pred=compatible((t1,t2));ee,x=insert_batches(n,e,(t1,t2),(1,1));assert pred==graceful(n+2,ee,x);pair_cases+=1
                if pred:
                    for i,j in product(range(3),repeat=2):
                        ee,x=insert_batches(n,e,(t1,t2),(i,j));assert graceful(n+i+j,ee,x);vecs+=1
    return {'seed_edge_sets':seeds,'two_cut_cases':pair_cases,'compatible_batch_vectors':vecs}

def root_checks():
    cases=0;positive=0
    for M in range(4,15):
        for a in range(1,M-2):
            b=M-2-a;w=root_zero(a,b);v=brute_root_zero(a,b);assert (w is None)==(v is None)
            if w is not None:assert w[0]==0 and graceful(M+1,family(a,b),w);positive+=1
            cases+=1
    primes=[]
    for M in range(5,80):
        if any(M%d==0 for d in range(2,int(M**0.5)+1)):continue
        for a in range(1,M-2):assert root_zero(a,M-2-a) is None
        primes.append(M)
    return {'exact_family_cases':cases,'root_zero_feasible':positive,'prime_parameters_checked':len(primes),'prime_family_cases':sum(M-3 for M in primes)}

def run():
    t=perf_counter();return {'modular':modular_checks(),'cut_geometry':cut_checks(),'root_family':root_checks(),'seconds':perf_counter()-t,'scope':'bounded exact checks; no general GTC conclusion'}
if __name__=='__main__':print(json.dumps(run(),indent=2))
