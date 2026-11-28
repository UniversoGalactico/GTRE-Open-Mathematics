"""Small local tree generators. Prüfer enumeration is deliberately capped."""
from itertools import product
import heapq, random

def from_prufer(code):
    n=len(code)+2
    if any(type(v) is not int or not 0<=v<n for v in code): raise ValueError('invalid Prüfer code')
    degree=[1]*n
    for v in code: degree[v]+=1
    leaves=[i for i,d in enumerate(degree) if d==1];heapq.heapify(leaves)
    edges=[]
    for v in code:
        u=heapq.heappop(leaves);edges.append((u,v));degree[u]-=1;degree[v]-=1
        if degree[v]==1:heapq.heappush(leaves,v)
    edges.append(tuple(leaves));return edges

def all_labeled_trees(n):
    if n==1: yield [];return
    if not 2<=n<=6: raise ValueError('enumeration capped at 6 vertices')
    for code in product(range(n),repeat=n-2):yield from_prufer(code)

def random_tree(n, seed):
    if n<1: raise ValueError('positive order required')
    if n==1:return []
    r=random.Random(seed);return from_prufer([r.randrange(n) for _ in range(n-2)])

def rooted_shapes(max_order):
    """One canonical encoding per unlabeled rooted tree of each order.

    Encoding () is a singleton; a tuple of sorted child encodings is a tree.
    The multiset of child types characterizes rooted isomorphism. Each
    multiset of total size n-1 is generated once in index order.
    """
    if not 1<=max_order<=14:raise ValueError('rooted shape generator capped at 14')
    pool=[(1,())];yield 1,[()]
    for n in range(2,max_order+1):
        result=[]
        def generate(remaining,start,children):
            if not remaining:
                result.append(tuple(children));return
            for i in range(start,len(pool)):
                size,shape=pool[i]
                if size>remaining:break
                generate(remaining-size,i,children+[shape])
        generate(n-1,0,[])
        if len(result)!=len(set(result)):raise AssertionError('duplicate shape')
        yield n,result
        pool.extend((n,x) for x in result)

def shape_edges(shape):
    edges=[];next_id=1
    def visit(parent,node):
        nonlocal next_id
        for child in node:
            v=next_id;next_id+=1;edges.append((parent,v));visit(v,child)
    visit(0,shape);return edges
