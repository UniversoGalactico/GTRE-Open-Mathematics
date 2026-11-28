"""Exact feasible leaf counts for two fixed ports and a requested color set."""
from collections import deque

def quota_signature(n,holes,colors,a,b):
    H=set(holes);M=set(colors)
    if not (n>=3 and 0<=a<b<n and a not in H and b not in H and len(H)==len(M) and all(0<=h<n for h in H) and all(1<=d<n for d in M)):raise ValueError('invalid two-port instance')
    adj={};choices={}
    for h in H:
        u=(0,h);adj[u]=set()
        for i,p in enumerate((a,b)):
            d=abs(h-p)
            if d in M:
                v=(1,d);adj[u].add(v);adj.setdefault(v,set()).add(u);choices.setdefault((u,v),set()).add(i)
    for d in M:adj.setdefault((1,d),set())
    queue=deque(v for v in adj if len(adj[v])<=1);fixed=0;mid=0
    while queue:
        v=queue.popleft()
        if v not in adj or len(adj[v])>1:continue
        if not adj[v]:return None
        w=next(iter(adj[v]));u,c=(v,w) if v[0]==0 else (w,v)
        opts=choices[u,c]
        if len(opts)==2:mid+=1
        else:fixed+=next(iter(opts))
        for x in (u,c):
            for y in adj[x].copy():
                if y in adj and y not in (u,c):
                    adj[y].discard(x)
                    if len(adj[y])<=1:queue.append(y)
            del adj[x]
    pairs=0
    for u in [v for v in adj if v[0]==0]:
        if u not in adj:continue
        colors=adj[u].copy();assert len(colors)==2
        c=next(iter(colors));others=adj[c]-{u};assert len(others)==1;w=next(iter(others))
        assert adj[w]==colors and all(adj[x]=={u,w} for x in colors)
        assert u[1]+w[1]==a+b
        for v in {u,w}|colors:del adj[v]
        pairs+=1
    assert not adj and mid<=1
    return fixed,pairs,mid

def quotas(n,holes,colors,a,b):
    sig=quota_signature(n,holes,colors,a,b)
    if sig is None:return set()
    f,s,m=sig
    return {f+2*j+t for j in range(s+1) for t in range(m+1)}
