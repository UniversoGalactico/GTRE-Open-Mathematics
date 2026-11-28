"""Independent bounded verification of constructive TWO-DIV witnesses.

This tests a new implementation; it is not a universal proof of TWO-DIV.
"""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random
from algorithms.two_div import exact_score, block_two, two_div_labeling
from algorithms.trees import rooted_shapes, shape_edges, random_tree
from verifiers.graceful import is_tree
import json


def check_block(d,H,A,B):
    P,Q=block_two(d,H,A,B)
    assert sorted(P)==sorted(Q)==list(range(d))
    assert sum(P[u]==Q[v] for u,v in H)+sum(P[i]==c for i,c in A.items())+sum(Q[i]==c for i,c in B.items())==2


def check_tree(n,e,d):
    f=two_div_labeling(n,e,d)
    assert is_tree(n,e) and sorted(f)==list(range(n))
    w=[abs(f[u]-f[v]) for u,v in e]
    assert sum(x%2==0 for x in w)==(n-1)//2
    assert sum(x%d==0 for x in w)==(n-1)//d


def verify():
    c=Counter();rng=Random(3526)
    # Literal permutation oracle, not another use of the matching procedure.
    for flat in product(range(2),repeat=9):
        M=[flat[i:i+3] for i in range(0,9,3)]
        scores={sum(M[i][j] for i,j in enumerate(p)) for p in permutations(range(3))}
        for target in range(3):
            p=exact_score(M,target)
            assert (p is not None)==(target in scores)
            if p is not None:assert sorted(p)==list(range(3)) and sum(M[i][j] for i,j in enumerate(p))==target
            c['binary_score_queries']+=1
    for n in range(1,7):
        for _ in range(100):
            M=[[rng.randrange(4) for j in range(n)] for i in range(n)]
            k=rng.randrange(n+1);fixed=dict(zip(rng.sample(range(n),k),rng.sample(range(n),k)))
            scores={sum(M[i][j] for i,j in enumerate(p)) for p in permutations(range(n)) if all(p[i]==j for i,j in fixed.items())}
            for target in range(3):
                p=exact_score(M,target,fixed)
                assert (p is not None)==(target in scores)
                if p is not None:assert sorted(p)==list(range(n)) and all(p[i]==j for i,j in fixed.items()) and sum(M[i][j] for i,j in enumerate(p))==target
                c['weighted_fixed_score_queries']+=1
    # Test the new construction on every literal order-three interface.
    for h in range(4):
        for H in combinations(product(range(3),repeat=2),h):
            groups=[{v} for v in range(6)]
            for u,v in H:
                a=next(g for g in groups if u in g);b=next(g for g in groups if v+3 in g)
                assert a is not b;groups.remove(a);groups.remove(b);groups.append(a|b)
            for anchors in product(range(-1,3),repeat=6):
                R={v:a for v,a in enumerate(anchors) if a>=0}
                if not R or len(R)+h>6 or any(len(g&R.keys())>1 for g in groups):continue
                A={v:a for v,a in R.items() if v<3};B={v-3:a for v,a in R.items() if v>=3}
                if not H and not (A and B):continue
                check_block(3,H,A,B);c['complete_order_three_witnesses']+=1
    assert c['complete_order_three_witnesses']==66474
    # Larger, deterministic sampled forests; component constraints are imposed literally.
    for d in (5,7,9,11,17):
        for _ in range(1000):
            parent=list(range(2*d));H=[];h=rng.randrange(d+1)
            def root(i):
                while parent[i]!=i:i=parent[i]
                return i
            for u,v in rng.sample(list(product(range(d),repeat=2)),d*d):
                if len(H)==h:break
                a,b=root(u),root(d+v)
                if a!=b:parent[a]=b;H.append((u,v))
            groups={}
            for i in range(2*d):groups.setdefault(root(i),[]).append(i)
            A={};B={}
            for group in groups.values():
                if rng.random()<.7:
                    i=rng.choice(group);(A if i<d else B)[i if i<d else i-d]=rng.randrange(d)
            if not (A or B) or not H and not (A and B):continue
            check_block(d,H,A,B);c['sampled_larger_interfaces']+=1
        # Explicitly exercise the exceptional off-diagonal star and the all-forbidden
        # column cases (including the symmetric, matching-one and no-edge cases).
        cases=[([], {0:0},{0:0}), ([(0,0)], {0:0},{}),
               ([(0,0),(1,0)],{0:0},{1:1}), ([(0,0),(0,1)],{1:1},{0:0}),
               ([(0,0),(1,0)],{0:0},{}), ([(0,0),(1,0)],{2:0},{}),
               ([(i,0) for i in range(2,d)]+[(1,1)],{0:0,1:0},{0:0,**{i:1 for i in range(2,d)}}),
               ([(i,0 if i<(d+1)//2 else 1) for i in range(d)],{}, {0:0,1:0,**{i:1 for i in range(2,d)}}),
               ([(i,i%3) for i in range(d)],{}, {0:0,1:0,2:0})]
        for H,A,B in cases:
            check_block(d,H,A,B);c['targeted_interfaces']+=1
    # All rooted classes through ten, all divisors 1..n+1; trees are tested directly.
    for n,shapes in rooted_shapes(10):
        for shape in shapes:
            e=shape_edges(shape)
            for d in range(1,n+2):check_tree(n,e,d);c['rooted_class_divisor_cases']+=1
    for n in (30,100,200,500):
        families=[random_tree(n,seed) for seed in range(6)]
        families += [[(i,i+1) for i in range(n-1)],[(0,i) for i in range(1,n)],[(i//2,i) for i in range(1,n)]]
        for e in families:
            for d in (1,2,3,4,5,7,9,11,17,n//2,n-1,n,n+1):
                check_tree(n,e,d);c['larger_tree_divisor_cases']+=1
    return dict(c)

if __name__=='__main__':print(json.dumps(verify(),sort_keys=True))
