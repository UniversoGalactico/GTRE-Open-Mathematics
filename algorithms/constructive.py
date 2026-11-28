"""Fresh implementations of elementary constructions; see result records."""
from itertools import combinations
from math import isqrt
from collections import deque
from verifiers.graceful import adjacency, consistent, graceful

def prime_factors(x):
    if type(x) is not int or x < 1: raise ValueError('positive integer required')
    out = []
    p = 2
    while p*p <= x:
        if x % p == 0:
            out.append(p)
            while x % p == 0: x //= p
        p += 1 if p == 2 else 2
    if x > 1: out.append(x)
    return out

def irredundant_quota(n, d):
    """Return a depth-2 tree and identity labels missing precisely quota d."""
    if not 2 <= d < n: raise ValueError('require 2 <= d < n')
    primes = prime_factors(d)
    p = primes[0]
    removed = {}
    for k in range(0, len(primes)+1, 2):
        for subset in combinations(primes, k):
            q = 1
            for factor in subset: q *= factor
            a = d // q
            other = a*p if p in subset else a//p
            removed[a] = a-other if a > other else a+other
    return [(w, removed.get(w, 0)) for w in range(1, n)], list(range(n))

def parity_labeling(n, edges):
    """Construct exact quota N(2) by reducing pendant pairs; no GTC claim."""
    adj = [set(x) for x in adjacency(n, edges)]
    alive = set(range(n)); deleted = []
    while len(alive) >= 3:
        leaves = {v for v in alive if len(adj[v]) == 1}
        found = None
        for p in sorted(alive):
            kids = sorted(adj[p] & leaves)
            if len(kids) >= 2:
                found = (p, kids[0], kids[1], False); break
        if found is None:
            for v in sorted(leaves):
                u = next(iter(adj[v]))
                if len(adj[u]) == 2:
                    p = next(iter(adj[u]-{v})); found = (p,u,v,True); break
        if found is None: raise AssertionError('pendant-pair reduction failed')
        p,u,v,path = found
        deleted.append(found)
        for x in (u,v):
            for w in list(adj[x]): adj[w].remove(x)
            adj[x].clear(); alive.remove(x)
    color = dict(zip(sorted(alive), (0,1)))
    for p,u,v,path in reversed(deleted):
        color[u] = color[p]; color[v] = 1-color[p]
    slots = [iter(range(0,n,2)), iter(range(1,n,2))]
    return [next(slots[color[v]]) for v in range(n)]

def root_reserve_labels(n, edges, root):
    """Sibling-offset consistent labels, with possible exponential range."""
    adj = adjacency(n, edges)
    if not 0 <= root < n: raise ValueError('invalid root')
    if n == 1: return [0]
    levels = [[root]]; parent = {root:None}; kids = [[] for _ in range(n)]
    while True:
        nxt = []
        for u in levels[-1]:
            for v in sorted(adj[u]):
                if v not in parent:
                    parent[v] = u; kids[u].append(v); nxt.append(v)
        if not nxt: break
        levels.append(nxt)
    offset = {v:i for i,v in enumerate(levels[1])}
    for depth in range(2,len(levels)):
        used = set()
        pending = []
        for p in levels[depth-1]:
            group = kids[p]; k = len(group)
            if k%2:
                offset[group[0]] = offset[p]; used.add(offset[p]); group = group[1:]
            pending.extend((p,group[i],group[i+1]) for i in range(0,len(group),2))
        for p,u,v in pending:
            c = offset[p]
            t = next(t for t in range(1,len(levels[depth])+1) if c-t not in used and c+t not in used)
            offset[u],offset[v]=c-t,c+t; used.update((c-t,c+t))
    A = max([1]+[1-x for x in offset.values()]+[1+max(offset[v] for v in levels[d+1])-2*min(offset[v] for v in levels[d]) for d in range(1,len(levels)-1)])
    D=len(levels)-1; labels=[0]*n
    for d in range(1,D+1):
        for v in levels[d]: labels[v]=(A+offset[v])*(1<<(D-d))
    if not consistent(n,edges,labels,root): raise AssertionError('invalid consistent labels')
    return labels

def complete_root_leaves(n, edges, root, labels, total_edges):
    if not consistent(n,edges,labels,root): raise ValueError('invalid consistent core')
    if total_edges < max(labels): raise ValueError('insufficient reserve')
    missing = sorted(set(range(total_edges+1))-set(labels))
    out_edges=list(edges)+[(root,n+j) for j in range(len(missing))]
    out_labels=list(labels)+missing
    if not graceful(total_edges+1,out_edges,out_labels): raise AssertionError('invalid completion')
    return out_edges,out_labels
