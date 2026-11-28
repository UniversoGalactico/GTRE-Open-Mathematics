"""Admissible cut geometry on a graceful identity-labeled tree."""
from verifiers.graceful import graceful

def good_cuts(n,edges):
    if not graceful(n,edges,list(range(n))):raise ValueError('requires graceful identity labeling')
    result=[]
    for c in range(n+1):
        S={abs(u-v) for u,v in edges if min(u,v)<c<=max(u,v)};a=n-len(S)
        if S==set(range(a,n)):
            result.append((c,a,tuple(p for p in (c-a,c+a-1) if 0<=p<n)))
    return result

def compatible(triples):
    return all((p<cj<c if p<c else c<cj<=p)==(aj<a) for i,(c,a,p) in enumerate(triples) for j,(cj,aj,pj) in enumerate(triples) if i!=j)

def insert_batches(n,edges,triples,counts):
    if len(triples)!=len(counts) or len({t[0] for t in triples})!=len(triples) or len({t[1] for t in triples})!=len(triples):raise ValueError('invalid triples')
    G=good_cuts(n,edges)
    if any(type(k) is not int or k<0 for k in counts) or any(not any(c==cc and a==aa and p in pp for cc,aa,pp in G) for c,a,p in triples):raise ValueError('invalid count or cut')
    x=[u+sum(k for (c,a,p),k in zip(triples,counts) if c<=u) for u in range(n)];out=list(edges)
    for (c,a,p),k in zip(triples,counts):
        start=c+sum(j for (cc,aa,pp),j in zip(triples,counts) if cc<c)
        for h in range(start,start+k):out.append((p,len(x)));x.append(h)
    return out,x
