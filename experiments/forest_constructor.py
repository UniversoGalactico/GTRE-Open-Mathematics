"""Exhaustive comparisons and generated witness checks for strict Hall forest construction."""
from collections import Counter
from itertools import product
from random import Random
import json
from algorithms.forest import supports_condition,strict_hall_matching,construct_forest,check_witness,brute_forest


def verify():
    c=Counter();rng=Random(20261128)
    for n,k in ((3,2),(4,1)):
        for bits in product(range(2),repeat=2*n*k):
            a=[list(bits[v*k:(v+1)*k]) for v in range(n)];b=[list(bits[(n+v)*k:(n+v+1)*k]) for v in range(n)]
            for s in product(*(range(min(sum(r[t] for r in a),sum(r[t] for r in b))+1) for t in range(k))):
                pred=supports_condition(a,b,s);match=strict_hall_matching(a,b,s);w=construct_forest(a,b,s)
                assert pred==match==(w is not None)
                if w is not None:assert check_witness(a,b,s,w);c['binary_feasible']+=1
                c['binary_cases']+=1
    # Random binary tables; literal brute force independent of theorem.
    for _ in range(1200):
        n=rng.randrange(1,7);k=rng.randrange(1,4);a=[[rng.randrange(2) for t in range(k)] for v in range(n)];b=[[rng.randrange(2) for t in range(k)] for v in range(n)]
        s=[0]*k
        for i in range(rng.randrange(n+1)):s[rng.randrange(k)]+=1
        pred=supports_condition(a,b,s);match=strict_hall_matching(a,b,s);w=construct_forest(a,b,s);literal=None if sum(s)>=n else brute_forest(a,b,s)
        assert pred==match==(w is not None)==(literal is not None)
        if w is not None:assert check_witness(a,b,s,w);c['random_feasible']+=1
        c['random_cases']+=1
    # Small multicapacity tables; cap orders for the literal exponential oracle.
    for _ in range(400):
        n=rng.randrange(1,6);k=rng.randrange(1,4)
        a=[[rng.randrange(4) for t in range(k)] for v in range(n)];b=[[rng.randrange(4) for t in range(k)] for v in range(n)]
        s=[0]*k
        for i in range(rng.randrange(n)):s[rng.randrange(k)]+=1
        w=construct_forest(a,b,s);literal=brute_forest(a,b,s)
        assert supports_condition(a,b,s)==strict_hall_matching(a,b,s)==(w is not None)==(literal is not None)
        if w is not None:assert check_witness(a,b,s,w)
        c['multicapacity_cases']+=1
    # Construct forests first, convert edges to typed complementary ports,
    # add surplus (including huge encoded counts), and rebuild independently.
    for n in (10,20,40,80):
        for trial in range(12):
            k=1+trial%8;a=[[0]*k for _ in range(n)];b=[[0]*k for _ in range(n)];s=[0]*k
            for v in range(1,n):
                if rng.randrange(4)==0:continue
                u=rng.randrange(v);t=rng.randrange(k)
                if rng.randrange(2):u,vv=v,u
                else:vv=v
                a[u][t]+=1;b[vv][t]+=1;s[t]+=1
            for i in range(n):
                for t in range(k):
                    if rng.randrange(5)==0:a[i][t]+=10**20
                    if rng.randrange(5)==0:b[i][t]+=rng.randrange(4)
            w=construct_forest(a,b,s);assert w is not None and check_witness(a,b,s,w);c['generated_feasible']+=1;c['constructed_edges']+=len(w)
            # n demanded edges cannot be a forest on n vertices.
            impossible=[0]*k;impossible[0]=n
            assert construct_forest(a,b,impossible) is None;c['generated_infeasible']+=1
    assert construct_forest([],[],[])==[]
    return dict(sorted(c.items()))
if __name__=='__main__':print(json.dumps(verify(),indent=2))
