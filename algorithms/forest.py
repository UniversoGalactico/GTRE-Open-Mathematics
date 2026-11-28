"""Finite complementary-port forest criterion and small exhaustive oracle."""
from itertools import combinations

def supports_condition(a,b,s):
    n=len(a);k=len(s)
    if len(b)!=n or any(len(r)!=k for r in a+b) or any(type(x) is not int or x<0 for r in a+b for x in r) or any(type(x) is not int or x<0 for x in s):raise ValueError('invalid counts')
    if any(s[t]>min(sum(r[t] for r in a),sum(r[t] for r in b)) for t in range(k)):return False
    active=[t for t,x in enumerate(s) if x]
    support={t:{v for v in range(n) if a[v][t]+b[v][t]} for t in active}
    for j in range(1,len(active)+1):
        for J in combinations(active,j):
            if len(set().union(*(support[t] for t in J)))<=sum(s[t] for t in J):return False
    return True

def brute_forest(a,b,s):
    """Exact small-instance oracle, independent of support inequalities."""
    n=len(a);k=len(s);a=[list(r) for r in a];b=[list(r) for r in b];need=list(s);out=[]
    def visit(parent):
        if not any(need):return out.copy()
        t=next(i for i,x in enumerate(need) if x)
        for u in range(n):
            if not a[u][t]:continue
            for v in range(n):
                if not b[v][t] or parent[u]==parent[v]:continue
                x,y=parent[u],parent[v];p=[x if z==y else z for z in parent]
                a[u][t]-=1;b[v][t]-=1;need[t]-=1;out.append((u,v,t))
                ans=visit(p)
                out.pop();need[t]+=1;b[v][t]+=1;a[u][t]+=1
                if ans is not None:return ans
        return None
    return visit(list(range(n)))

def check_witness(a,b,s,edges):
    """Literal count, port, and forest check for a purported witness."""
    n=len(a);k=len(s);p=list(range(n));A=[list(r) for r in a];B=[list(r) for r in b];counts=[0]*k
    for u,v,t in edges:
        if not (0<=u<n and 0<=v<n and 0<=t<k) or p[u]==p[v] or A[u][t]<=0 or B[v][t]<=0:return False
        A[u][t]-=1;B[v][t]-=1;counts[t]+=1;x,y=p[u],p[v];p=[x if z==y else z for z in p]
    return counts==list(s)


def strict_hall_matching(a,b,s):
    """Strict support Hall test using one matching and alternating reachability.

    Unlike the subset oracle this is polynomial in the vertex and type counts.
    No enumeration of unused individual surplus ports is needed.
    """
    from collections import deque
    n=len(a);k=len(s)
    if len(b)!=n or any(len(row)!=k for mat in (a,b) for row in mat) or any(type(x) is not int or x<0 for mat in (a,b) for row in mat for x in row) or any(type(x) is not int or x<0 for x in s):
        raise ValueError('invalid counts')
    if any(s[t]>min(sum(row[t] for row in a),sum(row[t] for row in b)) for t in range(k)):return False
    if not any(s):return True
    if sum(s)>=n:return False
    # Each slot of a type is adjacent to every vertex bearing that type.
    types=[t for t,x in enumerate(s) for _ in range(x)];m=len(types)
    support={t:[v for v in range(n) if a[v][t]+b[v][t]] for t in set(types)}
    neighbors=[support[t] for t in types];by_vertex=[[] for _ in range(n)]
    for j,vs in enumerate(neighbors):
        for v in vs:by_vertex[v].append(j)
    owner=[-1]*n;mate=[-1]*m
    for j in range(m):
        pred={};seen={j};q=deque([j]);end=None
        while q and end is None:
            slot=q.popleft()
            for v in neighbors[slot]:
                if v in pred:continue
                pred[v]=slot
                if owner[v]<0:end=v;break
                other=owner[v]
                if other not in seen:seen.add(other);q.append(other)
        if end is None:return False
        v=end
        while v>=0:
            slot=pred[v];old=mate[slot];mate[slot]=v;owner[v]=slot;v=old
    # From each unused vertex, follow nonmatching edges to slots, then
    # their matched edges to occupied vertices. Flipping such a path
    # gives a full matching that avoids its terminal vertex.
    reached={v for v,j in enumerate(owner) if j<0};q=deque(sorted(reached))
    seen_slots=set()
    while q:
        v=q.popleft()
        for j in by_vertex[v]:
            if j==owner[v] or j in seen_slots:continue
            seen_slots.add(j);w=mate[j]
            if w not in reached:reached.add(w);q.append(w)
    return len(reached)==n


def construct_forest(a,b,s):
    """Produce an exact forest witness or None, with no exponential subset search.

    Uses the deletion and leaf-extension argument of OM-0009; the oracle is
    strict_hall_matching. No input mutation. This is a reference constructor,
    not a highly optimized flow solver.
    """
    if not strict_hall_matching(a,b,s):return None
    need=list(s);n=len(a);k=len(s)
    A=[[min(x,need[t]) for t,x in enumerate(row)] for row in a]
    B=[[min(x,need[t]) for t,x in enumerate(row)] for row in b]
    for C,D in ((A,B),(B,A)):
        for t in range(k):
            extra=sum(row[t] for row in C)-need[t]
            while extra>0:
                # Bulk remove without changing support if possible.
                for v in range(n):
                    removable=max(0,C[v][t]-(D[v][t]==0))
                    take=min(extra,removable)
                    C[v][t]-=take;extra-=take
                    if extra==0:break
                if extra==0:break
                for v in range(n):
                    if not C[v][t]:continue
                    C[v][t]-=1
                    if strict_hall_matching(A,B,need):extra-=1;break
                    C[v][t]+=1
                else:raise AssertionError('surplus deletion invariant failed')
    out=[]
    while any(need):
        v=next((i for i in range(n) if sum(A[i])+sum(B[i])==1),None)
        if v is None:raise AssertionError('balanced leaf invariant failed')
        positive=bool(sum(A[v]));C,D=(A,B) if positive else (B,A)
        t=next(i for i,x in enumerate(C[v]) if x);C[v][t]-=1;need[t]-=1
        for w in range(n):
            if v==w or not D[w][t]:continue
            D[w][t]-=1
            if strict_hall_matching(A,B,need):
                out.append((v,w,t) if positive else (w,v,t));break
            D[w][t]+=1
        else:raise AssertionError('balanced pairing invariant failed')
    if not check_witness(a,b,s,out):raise AssertionError('literal forest certificate failed')
    return out
