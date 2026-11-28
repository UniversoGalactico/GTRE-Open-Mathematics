"""Construct TWO-DIV witnesses using the case analysis in OM-0018.

This is a reference implementation for moderate instances, not a solver for GTC.
Exact-score assignments enumerate at most two positive cells, then match zeros.
All returned labelings are independently checked against the two quotas.
"""
from itertools import combinations, permutations
from verifiers.graceful import adjacency, differences
from algorithms.constructive import parity_labeling
from algorithms.quotient import chain_labeling


def _match(rows, cols, allowed):
    """Return a perfect bipartite matching or None (augmenting paths)."""
    rows = list(rows); cols = list(cols)
    if len(rows) != len(cols):
        raise ValueError('unequal matching sides')
    neighbors = {i: [j for j in cols if allowed(i, j)] for i in rows}
    by_col = {}
    for start in sorted(rows, key=lambda i: (len(neighbors[i]), i)):
        # Iterative alternating BFS, avoiding recursion limits.
        queue = [start]; parent_row = {start: None}; parent_col = {}
        end = None
        for i in queue:
            for j in neighbors[i]:
                if j in parent_col: continue
                parent_col[j] = i
                if j not in by_col:
                    end = j; break
                nxt = by_col[j]
                if nxt not in parent_row:
                    parent_row[nxt] = j; queue.append(nxt)
            if end is not None: break
        if end is None: return None
        j = end
        while j is not None:
            i = parent_col[j]
            by_col[j] = i
            j = parent_row[i]
    return {i:j for j,i in by_col.items()}


def exact_score(matrix, target, fixed=None):
    """Find a permutation of exact score 0, 1 or 2 in a nonnegative integer matrix.

    Every nonzero cell contributes its integer weight. Fixing some rows is allowed.
    Return None exactly when no such permutation exists. Complexity is polynomial
    for this fixed target range, but the straightforward reference may be slow.
    """
    n = len(matrix)
    if (type(target) is not int or not 0 <= target <= 2 or
        any(len(row) != n or any(type(x) is not int or x < 0 for x in row) for row in matrix)):
        raise ValueError('square nonnegative integer matrix and target 0..2 required')
    fixed = dict(fixed or {})
    if (any(type(i) is not int or type(j) is not int or not 0 <= i < n or not 0 <= j < n for i,j in fixed.items()) or
        len(set(fixed.values())) != len(fixed)):
        raise ValueError('invalid fixed assignment')
    rem = target - sum(matrix[i][j] for i,j in fixed.items())
    if rem < 0: return None
    rows = [i for i in range(n) if i not in fixed]
    cols = [j for j in range(n) if j not in fixed.values()]
    ones = [(i,j) for i in rows for j in cols if matrix[i][j] == 1]
    def choices():
        if rem == 0:
            yield (); return
        for i in rows:
            for j in cols:
                if matrix[i][j] == rem: yield ((i,j),)
        if rem == 2:
            for (i,j),(k,l) in combinations(ones,2):
                if i != k and j != l: yield ((i,j),(k,l))
    for chosen in choices():
        additional = dict(chosen)
        m = _match([i for i in rows if i not in additional],
                   [j for j in cols if j not in additional.values()],
                   lambda i,j: matrix[i][j] == 0)
        if m is not None:
            assignment = fixed | additional | m
            out = [assignment[i] for i in range(n)]
            if sum(matrix[i][j] for i,j in enumerate(out)) != target:
                raise AssertionError('score construction failed')
            return out
    return None


def _anchor_matrix(d, anchors):
    M = [[0]*d for _ in range(d)]
    for i,c in anchors.items(): M[i][c] += 1
    return M


def _B_matrix(d,H,anchorsB,P):
    M = _anchor_matrix(d,anchorsB)
    for u,v in H: M[v][P[u]] += 1
    return M


def _extend_permutation(d,fixed):
    out = dict(fixed)
    out.update(zip((i for i in range(d) if i not in fixed),
                   (c for c in range(d) if c not in fixed.values())))
    return [out[i] for i in range(d)]


def block_two(d,H,anchorsA,anchorsB):
    """Construct two permutations with two hits under OM-0018's block hypotheses.

    H uses pairs (u,v), 0<=u,v<d, representing edges between disjoint sides.
    Each anchor dictionary maps a vertex on that side to its required residue.
    A hit is an equal-residue H edge or an anchor assigned its target.
    """
    H = sorted(H); RA = dict(anchorsA); RB = dict(anchorsB)
    if (type(d) is not int or d < 3 or d % 2 == 0 or len(H)>d or len(H)!=len(set(H)) or
        any(type(u) is not int or type(v) is not int or not 0<=u<d or not 0<=v<d for u,v in H) or
        not (RA or RB) or len(H)+len(RA)+len(RB)>2*d or (not H and not (RA and RB)) or
        any(type(i) is not int or type(c) is not int or not 0<=i<d or not 0<=c<d
            for R in (RA,RB) for i,c in R.items())):
        raise ValueError('invalid BLOCK-2 interface')
    parent = list(range(2*d))
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]; i = parent[i]
        return i
    for u,v in H:
        a,b=root(u),root(d+v)
        if a==b: raise ValueError('H is not a forest')
        parent[a]=b
    components=[root(i) for i in RA]+[root(d+i) for i in RB]
    if len(components)!=len(set(components)):
        raise ValueError('two anchors in one component')
    def score(P,Q):
        return (sum(P[u]==Q[v] for u,v in H)+sum(P[i]==c for i,c in RA.items())+
                sum(Q[i]==c for i,c in RB.items()))
    def finish(P,Q):
        if P is None or Q is None or sorted(P)!=list(range(d)) or sorted(Q)!=list(range(d)) or score(P,Q)!=2:
            raise AssertionError('BLOCK-2 construction failed')
        return P,Q
    if d==3:
        for P in permutations(range(d)):
            left=sum(P[i]==c for i,c in RA.items())
            if left>2:continue
            Q=exact_score(_B_matrix(d,H,RB,P),2-left)
            if Q is not None:return finish(list(P),Q)
        raise AssertionError('order-three base failed')
    if not H:
        return finish(exact_score(_anchor_matrix(d,RA),1),exact_score(_anchor_matrix(d,RB),1))
    # Matching number one: normalize the star center to the B side.
    if not any(u!=x and v!=y for (u,v),(x,y) in combinations(H,2)):
        if len({v for u,v in H})!=1:
            Q,P=block_two(d,[(v,u) for u,v in H],RB,RA)
            return finish(P,Q)
        v=H[0][1]; S={u for u,w in H}
        anchored=sorted(S & RA.keys()); outside=sorted(RA.keys()-S)
        if RB:
            fixed={}
            if anchored:
                forbidden={RA[anchored[0]],RB[min(RB)]}
                fixed[v]=next(c for c in range(d) if c not in forbidden)
            Q=exact_score(_anchor_matrix(d,RB),1,fixed)
            if Q is None:raise AssertionError('single-hit B case failed')
            M=_B_matrix(d,[(w,u) for u,w in H],RA,Q)
            return finish(exact_score(M,1),Q)
        if len(H)==1 and len(RA)==1 and anchored:
            u=anchored[0];c=RA[u]
            return finish(_extend_permutation(d,{u:c}),_extend_permutation(d,{v:c}))
        forbidden={RA[anchored[0]]} if anchored else set()
        if outside:forbidden.add(RA[outside[0]])
        c=next(c for c in range(d) if c not in forbidden)
        Q=_extend_permutation(d,{v:c})
        return finish(exact_score(_B_matrix(d,[(w,u) for u,w in H],RA,Q),2),Q)
    # At least two disjoint edges: avoid all A anchor prohibitions if possible.
    F=_anchor_matrix(d,RA)
    for u,v in H:
        if v in RB:F[u][RB[v]]=1
    P=exact_score(F,0)
    if P is not None:
        return finish(P,exact_score(_B_matrix(d,H,RB,P),2))
    # Hall obstruction: all rows forbid the same color alpha.
    alpha=next(c for c in range(d) if F[0][c])
    if any(sum(row)!=1 or not row[alpha] for row in F):
        raise AssertionError('unexpected forbidden matrix')
    if RA:
        u0=min(RA);P=_extend_permutation(d,{u0:alpha})
        Q=exact_score(_B_matrix(d,H,RB,P),1)
        if Q is None:
            # The sole exceptional off-diagonal star is broken by exchanging
            # the two isolated/noncentral anchored A rows (see section 3b).
            others=sorted(set(RA)-{u0})
            if len(others)!=1:raise AssertionError('unexpected score-one exception')
            w=others[0];P[u0],P[w]=P[w],P[u0]
            Q=exact_score(_B_matrix(d,H,RB,P),1)
        return finish(P,Q)
    groups={}
    for u,v in H:groups.setdefault(v,[]).append(u)
    v=min(groups,key=lambda i:(-len(groups[i]),i));neighbors=groups[v]
    fixed={neighbors[0]:alpha}
    if len(groups)==2:
        isolated=set(range(d))-groups.keys()
        targets={RB[i] for i in isolated if i in RB}
        if isolated<=RB.keys() and len(targets)==1 and alpha not in targets:
            fixed[neighbors[1]]=next(iter(targets))
    P=_extend_permutation(d,fixed)
    return finish(P,exact_score(_B_matrix(d,H,RB,P),2,{v:alpha}))


def _prune_pairs(n,edges,base):
    adj=[set(x) for x in adjacency(n,edges)]
    live=set(range(n));removed=[]
    while len(live)>base:
        leaves={v for v in live if len(adj[v])==1};choice=None
        for p in sorted(live):
            children=sorted(adj[p]&leaves)
            if len(children)>=2:
                choice=(p,children[0],children[1]);break
        if choice is None:
            for v in sorted(leaves):
                u=next(iter(adj[v]))
                if len(adj[u])==2:
                    choice=(next(iter(adj[u]-{v})),u,v);break
        if choice is None:raise AssertionError('no pendant pair')
        p,u,v=choice;removed.append(choice)
        for x in (u,v):
            for w in list(adj[x]):adj[w].remove(x)
            adj[x].clear();live.remove(x)
    return sorted(live),list(reversed(removed))


def _short_labeling(n,edges,d):
    f=parity_labeling(n,edges)
    if n<=d:return f
    parity=[x%2 for x in f]
    A=[v for v in range(n) if parity[v]==0];B=[v for v in range(n) if parity[v]==1]
    H={(u,v) if not parity[u] else (v,u) for u,v in edges if parity[u]!=parity[v]}
    r=n-d
    if r==1:chosen=[min(H)]
    else:
        degree={v:sum(v in e for e in H) for v in range(n)}
        fixed=min(H,key=lambda e:(-sum(degree[v] for v in e),e))
        rows=[u for u in A if u!=fixed[0]]
        cols=[v for v in B if v!=fixed[1]]
        if n%2:cols.append(n) # dummy on smaller side
        m=_match(rows,cols,lambda u,v:(u,v) not in H)
        if m is None:raise AssertionError('short-tree complement matching failed')
        chosen=[fixed]+[(u,v) for u,v in sorted(m.items()) if v!=n][:r-1]
    if len(chosen)!=r:raise AssertionError('wrong number of residue pairs')
    out={}
    for i,(u,v) in enumerate(chosen):
        a,b=i,i+d
        if a%2:a,b=b,a
        out[u],out[v]=a,b
    used=set(out.values())
    for p in (0,1):
        out.update(zip((v for v in range(n) if v not in out and parity[v]==p),
                       (i for i in range(p,n,2) if i not in used)))
    return [out[v] for v in range(n)]


def two_div_labeling(n,edges,d):
    """A bijection 0..n-1 satisfying N(2) and N(d), under OM-0018.

    This implementation is educational, optimized for modest orders and divisors.
    It is not an implementation of simultaneous quotas for arbitrary divisors.
    """
    adj=adjacency(n,edges)
    if type(d) is not int or d<1:raise ValueError('positive integer divisor required')
    if d==1 or d>=n:
        out=parity_labeling(n,edges)
    elif d%2==0:
        out=chain_labeling(n,edges,0,(2,) if d==2 else (2,d))
    else:
        base=1+(n-1)%(2*d)
        live,pairs=_prune_pairs(n,edges,base)
        ids={v:i for i,v in enumerate(live)}
        base_edges=[(ids[u],ids[v]) for u,v in edges if u in ids and v in ids]
        f=_short_labeling(base,base_edges,d)
        labels={v:f[i] for i,v in enumerate(live)}
        for j in range(0,len(pairs),d):
            q=len(labels);old=set(labels);par={v:x%2 for v,x in labels.items()}
            new=[]
            for p,u,v in pairs[j:j+d]:
                par[u]=par[p];par[v]=1-par[p];new.extend((u,v))
            A=sorted(v for v in new if par[v]==0);B=sorted(v for v in new if par[v]==1)
            if len(A)!=d or len(B)!=d:raise AssertionError('unbalanced parity block')
            iA={u:i for i,u in enumerate(A)};iB={v:i for i,v in enumerate(B)}
            H=[(iA[u],iB[v]) for u in A for v in adj[u] if v in iB]
            RA={};RB={}
            for v in new:
                parents=[u for u in adj[v] if u in old]
                if len(parents)>1:raise AssertionError('multiple old neighbors')
                if parents:
                    if v in iA:RA[iA[v]]=labels[parents[0]]%d
                    else:RB[iB[v]]=labels[parents[0]]%d
            P,Q=block_two(d,H,RA,RB)
            slot={(x%2,x%d):x for x in range(q,q+2*d)}
            labels.update({v:slot[0,P[i]] for i,v in enumerate(A)})
            labels.update({v:slot[1,Q[i]] for i,v in enumerate(B)})
        out=[labels[v] for v in range(n)]
    w=differences(edges,out)
    if (sorted(out)!=list(range(n)) or sum(x%2==0 for x in w)!=(n-1)//2 or
        sum(x%d==0 for x in w)!=(n-1)//d):
        raise AssertionError('independent TWO-DIV witness check failed')
    return out
