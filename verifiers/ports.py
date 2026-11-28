"""Fixed-topology complementary-port feasibility; see GTRE-OM-0003."""
from collections import Counter
from verifiers.graceful import adjacency

def solve(n, edges, positive, negative):
    adj=adjacency(n,edges)
    if len(positive)!=n or len(negative)!=n:raise ValueError('port arrays must have n rows')
    types=set().union(*(set(x) for x in positive+negative))
    for v in range(n):
        if any(type(c) is not int or c<0 for c in list(positive[v].values())+list(negative[v].values())):raise ValueError('nonnegative integer counts required')
        if sum(positive[v].values())+sum(negative[v].values())!=len(adj[v]):return None
    parent={0:None};order=[0]
    for u in order:
        for v in adj[u]:
            if v not in parent:parent[v]=u;order.append(v)
    balance=[{t:positive[v].get(t,0)-negative[v].get(t,0) for t in types} for v in range(n)]
    result=[];p=[Counter() for _ in range(n)];m=[Counter() for _ in range(n)]
    for v in reversed(order[1:]):
        nonzero=[(t,x) for t,x in balance[v].items() if x]
        if len(nonzero)!=1 or abs(nonzero[0][1])!=1:return None
        t,x=nonzero[0];u=parent[v];a,b=(v,u) if x==1 else (u,v)
        result.append((a,b,t));p[a][t]+=1;m[b][t]+=1
        for t in types:balance[u][t]+=balance[v][t]
    if any(balance[0].values()):return None
    if any(p[v][t]!=positive[v].get(t,0) or m[v][t]!=negative[v].get(t,0) for v in range(n) for t in types):return None
    return result
