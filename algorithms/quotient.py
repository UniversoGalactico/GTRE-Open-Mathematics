"""Construct exact divisor quotas for an arbitrary divisibility chain."""
from verifiers.graceful import adjacency

def rooted_order(n,edges,root):
    adj=adjacency(n,edges); parent={root:None}; order=[root]
    for u in order:
        for v in sorted(adj[u]):
            if v not in parent: parent[v]=u;order.append(v)
    return order,parent

def radix_blocks(n,edges,root,b):
    if type(b) is not int or b<2:raise ValueError('integer radix >=2 required')
    order,parent=rooted_order(n,edges,root)
    a=(n-1)%b+1
    if b==2:
        live=set(order); adj=[set(x) for x in adjacency(n,edges)]; deleted=[]
        while len(live)>a:
            choice=None
            for p in reversed(order):
                if p not in live:continue
                children=sorted(v for v in adj[p] if parent[v]==p)
                if len(children)>=2 and all(len(adj[v])==1 for v in children):
                    choice=(children[0],children[1]);break
                if p!=root and len(children)==1 and len(adj[children[0]])==1:
                    choice=(p,children[0]);break
            if choice is None:raise AssertionError('no removable rooted pair')
            deleted.append(choice)
            for u in choice:
                for v in list(adj[u]):adj[v].remove(u)
                adj[u].clear();live.remove(u)
        blocks=[[v for v in order if v in live]]+list(reversed(deleted))
    else:blocks=[order[:a]]+[order[i:i+b] for i in range(a,n,b)]
    color={v:i for i,v in enumerate(v for v in blocks[0] if v!=root)};color[root]=a-1
    owner={v:0 for v in blocks[0]}; quotient=[]
    for j,block in enumerate(blocks[1:],1):
        forbidden={v:color[parent[v]] for v in block if parent[v] in color}
        assert forbidden
        if b==2:
            u,v=block; assert u in forbidden
            local={u:forbidden[u],v:1-forbidden[u]}
            if v in forbidden and forbidden[v]!=forbidden[u]:
                # This cannot occur for the sibling-pair reduction.
                raise AssertionError('unexpected pair boundary')
            anchor=u
        else:
            freq={c:sum(x==c for x in forbidden.values()) for c in set(forbidden.values())}
            c=min(freq,key=lambda x:(-freq[x],x));anchor=next(v for v in block if forbidden.get(v)==c)
            others=[v for v in block if v!=anchor]
            local=dict(zip(others,(x for x in range(b) if x!=c)));local[anchor]=c
            while True:
                bad=[v for v in others if local[v]==forbidden.get(v)]
                if not bad:break
                u=bad[0]
                if len(bad)>1:v=bad[1]
                else:v=next(w for w in others if w!=u and forbidden.get(w)!=local[u])
                local[u],local[v]=local[v],local[u]
        quotient.append((owner[parent[anchor]],j))
        color.update(local);owner.update({v:j for v in block})
    return blocks,quotient,owner,color

def chain_labeling(n,edges,root,chain):
    """Return a bijection 0..n-1 with root n-1 and N(d)=floor((n-1)/d) for d in chain."""
    chain=tuple(chain)
    if any(type(x) is not int or x<2 for x in chain) or any(y<=x or y%x for x,y in zip(chain,chain[1:])):raise ValueError('strict divisibility chain required')
    if not chain:
        out=[0]*n
        for i,v in enumerate(v for v in range(n) if v!=root):out[v]=i
        out[root]=n-1;return out
    b=chain[0]
    blocks,q,owner,color=radix_blocks(n,edges,root,b)
    labels=chain_labeling(len(blocks),q,0,[d//b for d in chain[1:]])
    return [b*labels[owner[v]]+color[v] for v in range(n)]
