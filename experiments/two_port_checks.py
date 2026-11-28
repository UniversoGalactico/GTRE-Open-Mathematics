"""Exhaustive small two-port tests against a literal port-choice oracle."""
from itertools import combinations,product
from algorithms.two_ports import quotas
from time import perf_counter
import json

def run():
    start=perf_counter();cases=0;feasible=0;noninterval=0
    for n in range(3,9):
        for a,b in combinations(range(n),2):
            rest=sorted(set(range(n))-{a,b})
            for k in range(n-1):
                for H in combinations(rest,k):
                    oracle={}
                    for q in product((0,1),repeat=k):
                        d=[abs(h-(a,b)[i]) for h,i in zip(H,q)]
                        if len(set(d))==k:oracle.setdefault(tuple(sorted(d)),set()).add(sum(q))
                    for M in combinations(range(1,n),k):
                        target=oracle.get(M,set());actual=quotas(n,H,M,a,b)
                        assert target==actual,(n,H,M,a,b,target,actual)
                        cases+=1;feasible+=bool(actual)
                        noninterval+=bool(actual) and len(actual)<max(actual)-min(actual)+1
    return {'orders':'3..8','instances':cases,'feasible':feasible,'noninterval_spectra':noninterval,'seconds':perf_counter()-start}
if __name__=='__main__':print(json.dumps(run(),indent=2))
