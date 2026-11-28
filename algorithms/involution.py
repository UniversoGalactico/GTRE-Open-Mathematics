"""Symmetric-flow test and constructive lift to a label involution."""
from collections import Counter,defaultdict
from math import factorial

def flow(a,b):
    if len(a)!=len(b) or Counter(a)!=Counter(b):raise ValueError('different class sizes')
    return Counter(zip(a,b))

def lift(a,b):
    M=flow(a,b)
    if any(M[j,i]!=v for (i,j),v in M.items()):return None
    groups=defaultdict(list)
    for x,(i,j) in enumerate(zip(a,b)):groups[i,j].append(x)
    p=list(range(len(a)));done=set()
    for (i,j),g in groups.items():
        if i==j or (i,j) in done:continue
        for x,y in zip(g,groups[j,i]):p[x]=y;p[y]=x
        done.add((i,j));done.add((j,i))
    return p

def count(a,b):
    M=flow(a,b)
    if any(M[j,i]!=v for (i,j),v in M.items()):return 0
    ans=1;seen=set()
    for (i,j),m in M.items():
        if (i,j) in seen:continue
        if i==j:ans*=sum(factorial(m)//(2**r*factorial(r)*factorial(m-2*r)) for r in range(m//2+1))
        else:ans*=factorial(m);seen.add((j,i))
        seen.add((i,j))
    return ans
