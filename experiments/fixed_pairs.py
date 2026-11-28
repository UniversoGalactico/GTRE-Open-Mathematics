"""Verify the constrained residue-pair counterexamples by literal sign enumeration."""
from itertools import product
from collections import Counter
import json

def run():
    rows=[]
    for k in (3,7,11):
        a=k+2;seq=list(range(k+1))*2+[k+1,k+1];hist=Counter()
        assert len(seq)==2*a and sum(u==v for u,v in zip(seq,seq[1:]))==1
        for x in product((-1,1),repeat=a):
            used=set();signs=[]
            for v in seq:
                signs.append(-x[v] if v in used else x[v]);used.add(v)
            q=sum(u==v for u,v in zip(signs,signs[1:]));E=2*(q-(a-1))
            assert E==2*sum(x[i]*x[i+1] for i in range(k))-x[k]*x[0]-x[k]*x[k+1]
            hist[E]+=1
        assert 0 not in hist and sum(hist.values())==2**a
        rows.append({'k':k,'a':a,'assignments':2**a,'energies':dict(sorted(hist.items()))})
    return rows
if __name__=='__main__':print(json.dumps(run(),indent=2))
