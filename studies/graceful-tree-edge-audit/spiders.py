"""One explicit caterpillar family; m always counts EDGES. No search in the two constructions."""
from verify import tree,certificate,verify
def tree123(m):
    if type(m)!=int or not 4<=m<=255:raise ValueError('public certificate format supports 4..255 edges in this family')
    # hub=0; one short arm 1, a double arm 2,3, long arm 4..m.
    return {'n':m+1,'edges':[[0,1],[0,2],[2,3],[0,4]]+[[i-1,i] for i in range(5,m+1)]}
def make(m,hub,two_fronts=False):
    obj=tree123(m);n,E=tree(obj)
    if two_fronts and m%3==2:
        r=m-3;q=[0,1]
        while len(q)<r:
            s=len(q);q=[s+1,0,s+2]+[s-x for x in q]
        L=[0,m,m-1,1]+[2+x for x in q]
    elif hub or two_fronts:
        if m%3==2:return obj,None
        q=m//3;N=m-2;s=q-1
        a,b,c=(m,m-1,q) if m%3==0 else (m-1,m,q+1)
        def zig(i):
            return i//2 if i%2==0 else N-i//2-(i//2>=s)
        L=[0,a,b,b-c]+[zig(i) for i in range(1,N)]
    else:
        lo,hi=2,m-2;walk=[]
        while lo<=hi:
            walk.append(lo);lo+=1
            if lo<=hi:walk.append(hi);hi-=1
        L=[m-1,1,0,m]+walk
    c=certificate(n,E,L);verify(obj,c,0 if hub or two_fronts else None,2 if two_fronts else 1)
    return obj,c


