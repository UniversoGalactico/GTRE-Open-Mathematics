#!/usr/bin/env python3
"""Independent connected-subset DP for a fixed tripod. Vertex order = increasing rank."""
import argparse
def edges(arms):
    edges=[];num=1
    for length in arms:
        parent=0
        for _ in range(length):edges.append((parent,num));parent=num;num+=1
    return edges
E=edges((5,3,3))
def grow(arms=(5,3,3),verbose=True):return grow_edges(edges(arms),verbose)

def successors(E,N,states,n):
    nxt=set()
    for xs in states:
        cur=set(xs)
        for v in set(range(N))-cur:
            new=cur|{v};e=[(x,y) for x,y in E if x in new and y in new]
            if len(e)!=n:continue
            for g in range(n+1):
                z=xs[:g]+(v,)+xs[g:];rank={u:i for i,u in enumerate(z)}
                if len({abs(rank[x]-rank[y]) for x,y in e})==n:nxt.add(z)
    return nxt

def grow_exchange(E,pure):
    N=1+len(E);out=[[]];S=set()
    for n in range(1,N+1):
        for xs in pure[n]:
            active=[(a,b)for a,b in E if a in xs and b in xs]
            for j in range(n):
                for i in range(j):
                    z=list(xs);z[i],z[j]=z[j],z[i];rank={u:k for k,u in enumerate(z)}
                    if len({abs(rank[a]-rank[b])for a,b in active})==n-1:S.add(tuple(z))
        out.append(sorted(S));S=successors(E,N,S,n) if n<N else set()
    return out

def grow_edges(E,verbose=True):
    N=1+len(E)
    states={(i,) for i in range(N)};layers=[[],sorted(states)]
    for n in range(1,N):
        states=successors(E,N,states,n);layers.append(sorted(states))
        if verbose:print(n+1,len(states))
    return layers
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("arms",type=int,nargs="*",default=[5,3,3])
    a=p.parse_args()
    if len(a.arms)!=3 or any(n<1 for n in a.arms):p.error("give three positive arm lengths")
    grow(tuple(a.arms))
