"""Literal and bounded checks for intermediate-round recovery. Standard library only."""
from collections import Counter, defaultdict
from itertools import permutations, combinations, product
from fractions import Fraction
from math import comb
import json
from algorithms.trees import all_labeled_trees, rooted_shapes, shape_edges, random_tree
from algorithms.historical import profile, corona, alpha_splice
from algorithms.intermediate import *


def norm(e):return {tuple(sorted(x)) for x in e}
def degrees(n,e):return tuple(len(x) for x in adjacency(n,e))
def connected(n,e):
    a=[[] for _ in range(n)]
    for u,v in e:a[u].append(v);a[v].append(u)
    seen={0};q=deque([0])
    while q:
        for v in a[q.popleft()]:
            if v not in seen:seen.add(v);q.append(v)
    return len(seen)==n


def verify_joint(n,e):
    f,M=joint_quotient(n,e);m=n//2
    assert len(M)==m and f.count(1)==m and f.count(0)==n-m
    assert len(set(v for edge in M for v in edge))==2*m
    assert all(f[u]!=f[v] for u,v in M)
    E0=[(u,v) for u,v in e if f[u]==f[v]];E1=[(u,v) for u,v in e if f[u]!=f[v]]
    assert len(E1)==m and len(E0)==n-m-1
    assert connected(n,E0+M) and connected(n,E1+M)


def verify_transport(n,s,t):
    cur=norm(s);d=degrees(n,s);moves=degree_transport(n,s,t)
    assert len(moves)<=max(0,n-2)
    for rem,add in moves:
        assert len({v for e in rem for v in e})==4 and norm(rem)<=cur and not norm(add)&cur
        cur=(cur-norm(rem))|norm(add);assert is_tree(n,list(cur)) and degrees(n,list(cur))==d
    assert cur==norm(t)
    return len(moves)


def bad_cut():
    e=[(0,1),(0,4),(1,2),(1,3),(4,5)];zero=set();alpha=set()
    for f in permutations(range(6)):
        if not graceful(6,e,f):continue
        zero.add(f[0])
        for k in range(5):
            if all((f[u]<=k)!=(f[v]<=k) for u,v in e):alpha.add((f[0],k))
    assert zero=={1,2,3,4} and alpha=={(1,3),(2,3),(3,1),(4,1)}
    # Singleton on A needs extreme port in B; singleton on B needs q=k or k+1 in A.
    assert 5 not in zero and all(q not in (k,k+1) for q,k in alpha)
    return 720


def verify():
    c=Counter();c['bad_cut_permutations']=bad_cut()
    for n,shapes in rooted_shapes(6):
        for s in shapes:
            e=shape_edges(s);total=0;graces=0
            for f in permutations(range(n)):
                d=differences(e,f);m=Counter(d);col=sum(comb(v,2) for v in m.values());total+=col
                assert n*sum((m[j]-1)**2 for j in range(1,n))==2*n*col;c['spectral_exact_histograms']+=1
                prof=(0,)+profile(n,e,f)+(0,);assert cut_gradient(n,e,f)==[y-x for x,y in zip(prof,prof[1:])];c['cut_gradients']+=1
                ok=graceful(n,e,f)
                defect,err=moment_data(n,e,f,3)
                for r in (1,2,3):
                    if not any(err[:r]) and defect<=r:assert ok
                c['moment_checks']+=1
                if n<=5:
                    assert cyclotomic_test(n,e,f)==ok
                    for p in (2,3,5,7):
                        if n%p:assert cyclotomic_test(n,e,f,p)==ok;c['cyclotomic_modular']+=1
                    c['cyclotomic_integer']+=1
                if ok:
                    graces+=1
                    p=prof[1:-1];assert sum(p)==n*(n-1)//2 and all(x>=min(k,n-k) for k,x in enumerate(p,1))
                    assert sum(x-min(k,n-k) for k,x in enumerate(p,1))==(n-1)**2//4
                    if n>1:
                        assert (max(p)==n-1)==any(all((f[u]<=k)!=(f[v]<=k) for u,v in e) for k in range(n-1))
                    c['cut_profile_bounds']+=1
                    if n<=4:
                        for a in (1,2,3,4,7,12):
                            ee,ff=path_splice(a,n,e,f,f.index(0));assert graceful(a+n,ee,ff);c['path_splices']+=1
                    if n<=5:
                        ee,ff=corona(n,e,f);M=[(v,v+n) for v in range(n)];g=strong_lift(2*n,ee,M,f)
                        assert graceful(2*n,ee,g) and all(g[u]+g[v]==2*n-1 for u,v in M);c['strong_lifts']+=1
            assert Fraction(total,factorial(n))==collision_expectation(n,e);c['collision_expectations']+=1
    # P8 two-moment barrier persists under padding at its zero-labeled vertex.
    for t in range(51):
        n=8+t;e=[(i,i+1) for i in range(7)]+[(4,i) for i in range(8,n)];f=[1,7,2,6,0,5,4,3]+list(range(8,n))
        assert moment_data(n,e,f,3)==(3,[0,0,-36]);c['moment_barrier_family']+=1
    n=6;e=[(1,0),(1,2),(0,4),(2,3),(4,5)];f=[0,1,5,2,4,3];m=Counter(differences(e,f));F=[1]+[m[i] for i in range(1,n)]
    assert not graceful(n,e,f) and all(not any(remainder(F,b,2)[1]) for d,b in cyclotomics(n).items() if d>1);c['bad_characteristic_witness']+=1
    for x in combinations(range(12),4):
        a,b,c0,d=x;pairs=[((a,b),(c0,d)),((a,c0),(b,d)),((a,d),(b,c0))]
        assert len({tuple(sorted(abs(u-v) for u,v in e)) for e in pairs})==3;c['two_switch_matchings']+=1
    S=[(0,2),(1,5),(3,4),(1,4),(0,5)];T=[(0,4),(1,2),(3,5),(1,4),(0,5)];assert graceful(6,S,list(range(6))) and graceful(6,T,list(range(6))) and degrees(6,S)==degrees(6,T);c['three_switch_witness']+=1
    # Exhaustive labeled trees through order 6, group by vertexwise degrees.
    for n in range(1,7):
        groups=defaultdict(list)
        for e in all_labeled_trees(n):groups[degrees(n,e)].append(e)
        for es in groups.values():
            for e in es:
                c['transport_switches']+=verify_transport(n,es[0],e);c['transport_cases']+=1
    for n,shapes in rooted_shapes(10):
        for s in shapes:
            e=shape_edges(s);f,q=bfs_rank(n,e)
            assert sum(differences(e,f))-n*(n-1)//2==q and (q==0)==graceful(n,e,f);c['bfs_ranks']+=1
            verify_joint(n,e);c['joint_quotients']+=1
    # Selected larger trees; random seeds are deterministic.
    for n in (20,50,100,250):
        for seed in range(12):
            e=random_tree(n,seed);verify_joint(n,e);c['joint_quotients_large']+=1
            f,q=bfs_rank(n,e);assert sum(differences(e,f))-n*(n-1)//2==q;c['bfs_ranks_large']+=1
            # Relabel equal-degree vertices to obtain target trees with same degrees.
            deg=degrees(n,e);groups=defaultdict(list)
            for v,x in enumerate(deg):groups[x].append(v)
            perm=list(range(n))
            for g in groups.values():
                for u,v in zip(g,g[1:]+g[:1]):perm[u]=v
            t=[(perm[u],perm[v]) for u,v in e];c['transport_switches_large']+=verify_transport(n,e,t);c['transport_large']+=1
    return dict(sorted(c.items()))
if __name__=='__main__':print(json.dumps(verify(),indent=2))
