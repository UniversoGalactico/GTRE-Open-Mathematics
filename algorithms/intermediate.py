"""Independent exact routines for intermediate-round arguments.
No external libraries; vertices are numbered 0..n-1.
"""
from collections import Counter, deque
from fractions import Fraction
from math import comb, factorial
from verifiers.graceful import adjacency, graceful, differences, is_tree
from algorithms.historical import alpha_splice


def path_splice(a, b, edges, labels, root):
    if type(a) is not int or a < 1 or not graceful(b, edges, labels) or not 0 <= root < b or labels[root] != 0:
        raise ValueError('positive path order and graceful core with zero port required')
    fa = [i//2 if i%2 == 0 else a-1-i//2 for i in range(a)]
    if a == 1:
        k = 0; labels = [b-1-x for x in labels]
    elif a%2:
        k = a//2-1; fa = [a-1-x for x in fa]
    else:
        k = a//2-1
    return alpha_splice(a, [(i,i+1) for i in range(a-1)],fa,b,edges,labels,k,a-1,root)


def cut_gradient(n, edges, labels):
    adj = adjacency(n, edges)
    if len(labels)!=n or sorted(labels)!=list(range(n)):
        raise ValueError('bijection required')
    out=[0]*n
    for v,a in enumerate(labels):
        out[a]=sum(1 if labels[w]>a else -1 for w in adj[v])
    return out


def moment_data(n, edges, labels, r):
    if not is_tree(n,edges) or sorted(labels)!=list(range(n)) or type(r) is not int or r<1:
        raise ValueError('tree, bijection and positive moment count required')
    d=differences(edges,labels)
    return n-1-len(set(d)), [sum(x**j for x in d)-sum(x**j for x in range(1,n)) for j in range(1,r+1)]


def remainder(a, b, p=None):
    """Exact low-to-high polynomial division by a monic polynomial."""
    a=list(a); b=list(b)
    if not b or b[-1]!=1:raise ValueError('monic divisor required')
    if p is not None:a=[x%p for x in a];b=[x%p for x in b]
    q=[0]*max(0,(len(a)-len(b)+1))
    for i in range(len(a)-len(b),-1,-1):
        v=a[i+len(b)-1];q[i]=v
        for j,x in enumerate(b):
            a[i+j]-=v*x
            if p is not None:a[i+j]%=p
    return q,a[:len(b)-1]


def cyclotomics(n):
    if type(n) is not int or n<1:raise ValueError('positive order required')
    out={}
    for d in range(1,n+1):
        if n%d:continue
        a=[-1]+[0]*(d-1)+[1]
        for e,b in out.items():
            if d%e==0:
                a,r=remainder(a,b);assert not any(r)
        out[d]=a
    return out


def cyclotomic_test(n, edges, labels, p=None):
    """For p prime not dividing n this is exact; bad characteristics are rejected."""
    if p is not None and (type(p) is not int or p<2 or any(p%j==0 for j in range(2,int(p**0.5)+1)) or n%p==0):
        raise ValueError('p must be prime and coprime to order')
    if not is_tree(n,edges) or sorted(labels)!=list(range(n)):raise ValueError('tree and bijection required')
    m=Counter(differences(edges,labels)); F=[1]+[m[j] for j in range(1,n)]
    return all(not any(remainder(F,b,p)[1]) for d,b in cyclotomics(n).items() if d>1)


def collision_expectation(n,edges):
    adj=adjacency(n,edges)
    if n<3:return Fraction(0)
    W=sum(comb(len(x),2) for x in adj)
    pa=Fraction(2*((n-1)**2//4),n*(n-1)*(n-2))
    if n==3:return W*pa
    r=(n-1)//2
    pd=Fraction(4*((n-1)*n*(n-2)//3-2*r*(n-r-1)),n*(n-1)*(n-2)*(n-3))
    return W*pa+(comb(n-1,2)-W)*pd


def degree_transport(n,source,target):
    """Return degree-preserving switches (removed pair, added pair); <= n-2."""
    a=adjacency(n,source); b=adjacency(n,target)
    a=[set(x) for x in a]; b=[set(x) for x in b]
    if list(map(len,a))!=list(map(len,b)):raise ValueError('vertexwise degrees must agree')
    vertices=set(range(n)); moves=[]
    while len(vertices)>2:
        v=min(x for x in vertices if len(a[x])==1)
        x=next(iter(a[v])); y=next(iter(b[v]))
        if x!=y:
            # Mark the first hop from y to every vertex in the current tree.
            first={y:None};q=deque([y])
            while q:
                u=q.popleft()
                for w in a[u]:
                    if w not in first:first[w]=w if u==y else first[u];q.append(w)
            z=min(a[y]-{first[x]})
            rem=((v,x),(y,z));add=((v,y),(x,z))
            for u,w in rem:a[u].remove(w);a[w].remove(u)
            for u,w in add:a[u].add(w);a[w].add(u)
            moves.append((rem,add))
        a[v].remove(y);a[y].remove(v);b[v].remove(y);b[y].remove(v);vertices.remove(v)
    return moves


def bfs_rank(n,edges,root=0):
    """Sorted children, contiguous sibling blocks, even ranks up / odd ranks down."""
    adj=adjacency(n,edges)
    if not 0<=root<n:raise ValueError('invalid root')
    levels=[[root]];parent={root:None};excess=0
    while levels[-1]:
        layer=levels[-1];nxt=[]
        for j,v in enumerate(layer):
            children=sorted(w for w in adj[v] if w!=parent[v]);nxt.extend(children)
            for w in children:parent[w]=v
            excess+=len(children)*(len(layer)-1-j)
        if not nxt:break
        levels.append(nxt)
    f=[None]*n;low=0;high=n-1
    for i,layer in enumerate(levels):
        for v in layer:
            if i%2:f[v]=high;high-=1
            else:f[v]=low;low+=1
    return f,excess


def strong_lift(n, edges, matching, g):
    """Given a graceful quotient labeling, lift via unique tree parity."""
    adj=adjacency(n,edges);m=n//2
    M={frozenset(e) for e in matching}
    if n%2 or len(M)!=m or len(matching)!=m or not M<= {frozenset(e) for e in edges} or Counter(v for e in M for v in e)!=Counter(range(n)):
        raise ValueError('perfect matching required')
    pairs=sorted(tuple(sorted(e)) for e in M);idx={v:i for i,e in enumerate(pairs) for v in e}
    Q=[(idx[u],idx[v]) for u,v in edges if frozenset((u,v)) not in M]
    if not graceful(m,Q,g):raise ValueError('graceful quotient required')
    parity={0:0};q=deque([0])
    while q:
        u=q.popleft()
        for v in adj[u]:
            if v not in parity:parity[v]=parity[u]^(frozenset((u,v)) in M);q.append(v)
    return [2*g[idx[v]] if not parity[v] else n-1-2*g[idx[v]] for v in range(n)]


def joint_quotient(n,edges):
    """Construct balanced cut and cross-matching with both augmented graphs connected."""
    adj0=adjacency(n,edges);adj=[set(x) for x in adj0];left=set(range(n));steps=[]
    while len(left)>2:
        root=min(left);parent={root:None};q=deque([root]);order=[]
        while q:
            u=q.popleft();order.append(u)
            for v in sorted(adj[u]):
                if v not in parent:parent[v]=u;q.append(v)
        v=order[-1];p=parent[v];siblings=[w for w in adj[p] if w!=v and len(adj[w])==1 and parent.get(w)==p]
        if siblings:
            u=min(siblings);anchor=p;steps.append(('siblings',u,v,anchor))
        else:
            u=p;anchor=parent[u];assert len(adj[u])==2 and anchor is not None;steps.append(('path',u,v,anchor))
        for x in (u,v):
            for y in list(adj[x]):adj[y].remove(x)
            adj[x].clear();left.remove(x)
    color={min(left):0};mate={}
    if len(left)==2:
        u,v=sorted(left);color[v]=1;mate[u]=v;mate[v]=u
    for kind,u,v,p in reversed(steps):
        color[u]=color[p];color[v]=1-color[p]
        if kind=='siblings':mate[u]=v;mate[v]=u
        elif p not in mate:mate[p]=v;mate[v]=p
        else:
            b=mate[p];mate[p]=v;mate[v]=p;mate[u]=b;mate[b]=u
    return [color[v] for v in range(n)], sorted((v,w) for v,w in mate.items() if v<w)
