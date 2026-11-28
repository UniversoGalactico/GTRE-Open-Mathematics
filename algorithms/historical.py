"""Small independent implementations of selected historical contracts (OM-0026–0039)."""
from collections import Counter
from itertools import permutations, combinations, product
from math import factorial, prod
from fractions import Fraction
from verifiers.graceful import adjacency, graceful, consistent, is_tree


def graceful_count(n, edges, root=0):
    """Exact squarefree DP on two bitmask resources. Educational cap: eight vertices."""
    if not 1 <= n <= 8 or type(root) is not int or not 0 <= root < n:
        raise ValueError('expected order 1..8 and a valid root')
    adj = adjacency(n, edges)
    def visit(v, parent):
        children = [visit(w, v) for w in adj[v] if w != parent]
        result = []
        for a in range(n):
            states = {(1 << a, 0): 1}
            for child in children:
                options = []
                for b, table in enumerate(child):
                    if b == a: continue
                    bit = 1 << (abs(a-b)-1)
                    options.extend((y, z|bit, c) for (y,z), c in table.items() if not z&bit)
                merged = Counter()
                for (y,z), c in states.items():
                    for yy,zz,cc in options:
                        if not y&yy and not z&zz:
                            merged[y|yy,z|zz] += c*cc
                states = merged
            result.append(states)
        return result
    target = ((1<<n)-1, (1<<(n-1))-1)
    return sum(t.get(target,0) for t in visit(root,-1))


def interpolation_coefficient(n, edges):
    """Evaluate the grid formula literally with rational arithmetic, n<=5."""
    if not 1 <= n <= 5 or not is_tree(n, edges): raise ValueError('order 1..5 tree required')
    derivatives = [(-1)**(n-1-a)*factorial(a)*factorial(n-1-a) for a in range(n)]
    total = Fraction(0)
    for x in product(range(n), repeat=n):
        vertex = prod((a-b)**2 for a,b in combinations(x,2))
        if not vertex: continue
        squares = [(x[u]-x[v])**2 for u,v in edges]
        edge = prod((a-b)**2 for a,b in combinations(squares,2))
        total += Fraction(vertex*edge, prod(derivatives[a] for a in x))
    return total


def alpha_splice(a, ea, fa, b, eb, fb, k, u, v):
    """Return the proposed splice, irrespective of whether its bridge is compatible."""
    if not graceful(a,ea,fa) or not graceful(b,eb,fb): raise ValueError('graceful inputs required')
    if (a==1 and k!=0) or (a>1 and not 0<=k<a-1) or any((fa[x]<=k)==(fa[y]<=k) for x,y in ea):
        raise ValueError('invalid alpha threshold')
    if not 0<=u<a or not 0<=v<b: raise ValueError('invalid port')
    edges = list(ea)+[(a+x,a+y) for x,y in eb]+[(u,a+v)]
    labels = [x if x<=k else x+b for x in fa]+[k+1+x for x in fb]
    return edges, labels


def profile(n,edges,f):
    return tuple(sum(min(f[u],f[v])<k<=max(f[u],f[v]) for u,v in edges) for k in range(1,n))


def corona(n,edges,f):
    if not graceful(n,edges,f): raise ValueError('graceful seed required')
    return list(edges)+[(v,v+n) for v in range(n)], [2*x for x in f]+[2*n-1-2*x for x in f]


def translation_criterion(n,edges,f,root,moved,t):
    """Return false for inadmissible move, otherwise check Laurent reflection exactly."""
    if not consistent(n,edges,f,root): raise ValueError('consistent seed required')
    moved=set(moved)
    if root in moved or not moved <= set(range(n)) or type(t) is not int or not t: return False
    g=[x+(t if v in moved else 0) for v,x in enumerate(f)]
    if min(g)<0 or len(set(g))!=n: return False
    p=Counter()
    for u,v in edges:
        if (u in moved)!=(v in moved):
            if v in moved:u,v=v,u
            p[f[v]-f[u]]+=1
    for u in moved:p[-f[u]]-=1
    keys=set(p)|{t-x for x in p}
    return all(p[x]==p[t-x] for x in keys)


def degree_order(degrees):
    """Assign degrees to ranks and construct the forced rainbow caterpillar."""
    n=len(degrees)
    if n<2 or any(type(d) is not int or d<1 for d in degrees) or sum(degrees)!=2*(n-1):
        raise ValueError('invalid tree degree multiset')
    hubs=[d for d in degrees if d>1]; leaves=degrees.count(1); ordered=[0]*n; edges=[]
    if n==2:return [1,1],[(0,1)]
    lo,hi=0,n-1; ordered[lo]=1; leaves-=1; ordered[hi]=hubs[0]; edges.append((lo,hi)); lo+=1
    hub=hi; rem=hubs[0]-1; idx=1
    while lo<hi:
        other=hi if hub==lo else lo
        edges.append((hub,other))
        if rem==1 and idx<len(hubs):
            ordered[other]=hubs[idx]; rem=hubs[idx]-1; idx+=1
            if hub==lo:lo+=1
            else:hi-=1
            hub=other
        else:
            ordered[other]=1; leaves-=1; rem-=1
            if other==lo:lo+=1
            else:hi-=1
    if rem or leaves or idx!=len(hubs):raise AssertionError('construction bookkeeping')
    return ordered,edges


def rainbow_matching(a,b):
    if type(a) is not int or type(b) is not int or not 0<=a<=b:raise ValueError('invalid color interval')
    k=min(b-a+1,(2*b+3)//3); m=k if k%2 else k+1; r=(m-1)//2
    pairs=[(i,(i+r)%m) for i in range(m)]
    if k%2==0:pairs.remove(max(pairs,key=sum))
    shift=b-max(map(sum,pairs))
    return [(i+shift,j) for i,j in pairs]


def syndrome_le_one(m):
    if any(type(x) is not int or x<0 for x in m) or sum(m)!=len(m):raise ValueError('invalid histogram')
    even=[x for x in m if x%2==0]
    return not even or len(even)==2 and any(even)
