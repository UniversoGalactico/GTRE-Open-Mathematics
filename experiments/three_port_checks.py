"""Literal enumeration of the three-port reconfiguration obstruction."""
from itertools import product
from verifiers.graceful import graceful
import json

def run():
    count=0;rows=[]
    for k in range(2,10):
        n=2*k+2;H=list(range(1,k+1));a,b,c=k+1,k+2,2*k+1
        old=[(a,b)]+[(0,d) for d in range(b,n)];A=[0]+list(range(a,n));rank={x:i for i,x in enumerate(A)}
        assert graceful(len(A),[(rank[u],rank[v]) for u,v in old],list(range(len(A))))
        hits=[]
        for q in product((a,b,c),repeat=k):
            count+=1
            if sorted(abs(u-v) for u,v in old+list(zip(H,q)))==list(range(1,n)):
                assert graceful(n,old+list(zip(H,q)),list(range(n)));hits.append(q)
        assert set(hits)=={(b,)*k,(a,)*(k-1)+(c,)}
        assert sum(u!=v for u,v in zip(*hits))==k
        rows.append({'k':k,'choices':3**k,'valid':2})
    return {'instances':count,'rows':rows}
if __name__=='__main__':print(json.dumps(run(),indent=2))
