"""Deterministic, standard-library-only enumeration and tree construction."""
from itertools import combinations
from collections import deque
from heapq import heapify,heappop,heappush
from random import Random

def edges(n,es):
    if type(n) is not int or not 1<=n<=256:raise ValueError("n must be an integer in [1,256]")
    if type(es) not in (list,tuple) or len(es)!=n-1:raise ValueError("a tree has n-1 edges")
    out=[];s=set();uf=list(range(n))
    def root(i):
        while uf[i]!=i:i=uf[i]
        return i
    for e in es:
        if not isinstance(e,(list,tuple)) or len(e)!=2 or not all(type(x) is int and 0<=x<n for x in e):raise ValueError("invalid edge endpoint")
        a,b=sorted(e)
        if (a,b) in s or root(a)==root(b):raise ValueError("loop, duplicate edge or cycle")
        uf[root(a)]=root(b);out.append((a,b));s.add((a,b))
    return sorted(out)
def adj(n,E):
    A=[[] for _ in range(n)]
    for a,b in E:A[a].append(b);A[b].append(a)
    return A
def canonical(n,E):
    A=adj(n,E);d=list(map(len,A));front=[i for i,v in enumerate(d) if v<=1];remaining=n
    while remaining>2:
        remaining-=len(front);new=[]
        for i in front:
            for j in A[i]:
                d[j]-=1
                if d[j]==1:new.append(j)
        front=new
    def root(v,par):
        return '('+''.join(sorted(root(w,v) for w in A[v] if w!=par))+')'
    if len(front)==1:return 'V'+root(front[0],-1)
    a,b=front;return 'E'+''.join(sorted((root(a,b),root(b,a))))
def free_levels(max_n):
    level=[[]];yield 1,level
    for n in range(2,max_n+1):
        seen={}
        for E in level:
            for i in range(n-1):
                es=E+[(i,n-1)];c=canonical(n,es)
                if c not in seen:seen[c]=es
        level=[seen[c] for c in sorted(seen)];yield n,level

def prufer(seq):
    n=len(seq)+2;d=[1]*n
    for i in seq:d[i]+=1
    leaves=[i for i,x in enumerate(d) if x==1];heapify(leaves);E=[]
    for v in seq:
        u=heappop(leaves);E.append((u,v));d[v]-=1
        if d[v]==1:heappush(leaves,v)
    E.append((heappop(leaves),heappop(leaves)));return edges(n,E)
def sample(n,kind,seed):
    r=Random(seed)
    if kind=='uniform':return prufer([r.randrange(n) for _ in range(n-2)])
    if kind=='recursive':return edges(n,[(i,r.randrange(i)) for i in range(1,n)])
    if kind=='degree3':
        # random non-plane tree drawn with a specified degree sequence (not uniform over unlabeled trees)
        k=n//2-1;seq=list(range(k))*2+list(range(k,k+(n-2-2*k)));r.shuffle(seq);return prufer(seq)
    if kind=='spine':
        # Spine with heterogeneous pendant subtrees, deliberately deeper than a caterpillar/lobster.
        k=max(3,n//4);E=[(i,i+1) for i in range(k-1)]
        for i in range(k,n):
            p=r.randrange(1,k-1) if i<2*k else r.randrange(k,i)
            E.append((i,p))
        return edges(n,E)
    if kind=='split':
        # Unequal branching depths with long subdivisions at several interior edges.
        b=max(4,n//3);E=[(i,r.randrange(i)) for i in range(1,b)]
        for i in range(b,n):
            j=r.randrange(len(E));u,v=E[j];E[j]=(u,i);E.append((v,i))
        return edges(n,E)
    raise ValueError("unknown tree family")
def line(n,E):
    return str(n)+' '+ ' '.join(str(x) for e in E for x in e)+'\n'
