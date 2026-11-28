"""Differential test of moment rigidity against expanded edge labels."""
from itertools import combinations,product
from verifiers.graceful import is_tree
import json

def run():
    cases=positive=seeds=0
    for n in range(1,7):
        for e in product(*[[(u,u+d) for u in range(n-d)] for d in range(1,n)]):
            if not is_tree(n,e):continue
            seeds+=1;gaps=[]
            for c in range(1,n+1):
                S={v-u for u,v in e if u<c<=v};A=n-len(S);t=c-A
                if t>=0:gaps.append((c,t,A,S))
            for h in range(1,len(gaps)+1):
                for G in combinations(gaps,h):
                    cond=all(S==set(range(A,n)) for c,t,A,S in G) and all(x[2]<=y[2] for x,y in zip(G,G[1:])) and all(t<G[0][0] for c,t,A,S in G)
                    for k in product((1,2),repeat=h):
                        F=lambda x:x+sum(w for (c,t,A,S),w in zip(G,k) if c<=x)
                        D=[F(v)-F(u) for u,v in e];p=0
                        for (c,t,A,S),w in zip(G,k):
                            D.extend(c+p+j-F(t) for j in range(w));p+=w
                        result=sorted(D)==list(range(1,n+p));assert result==cond,(e,G,k,D,cond)
                        cases+=1;positive+=result
    return {'seeds':seeds,'orders':'1..6','cases':cases,'positive':positive,'negative':cases-positive}
if __name__=='__main__':print(json.dumps(run(),indent=2))
