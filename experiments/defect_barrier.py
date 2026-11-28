"""Independent finite certificate checker for M28-AG03-0001."""
from collections import deque
from itertools import combinations
from verifiers.graceful import graceful, is_tree, differences
EDGES=[(1,0),(1,2),(0,5),(2,3),(2,4),(5,6),(5,7)]
SEED=(1,5,4,2,7,6,0,3)

def swap(x,a,b):
    y=list(x); y[a],y[b]=y[b],y[a]; return tuple(y)

def defect(edges,x): return len(edges)-len(set(differences(edges,x)))

def verify():
    assert is_tree(8,EDGES) and sorted(SEED)==list(range(8)) and defect(EDGES,SEED)==1
    assert SEED[4]==7 and sum(4 in e for e in EDGES)==1
    keep=[v for v in range(8) if v!=4]; remap={v:i for i,v in enumerate(keep)}
    core=[(remap[u],remap[v]) for u,v in EDGES if 4 not in (u,v)]
    assert graceful(7,core,[SEED[v] for v in keep])
    seen={SEED}; q=deque([SEED]);moves=list(combinations(range(8),2))
    while q:
        x=q.popleft()
        for a,b in moves:
            y=swap(x,a,b)
            if defect(EDGES,y)<=1 and y not in seen:seen.add(y);q.append(y)
    assert len(seen)==4 and all(defect(EDGES,x)==1 for x in seen)
    x=SEED
    for a,b in ((0,1),(4,7),(5,6)):x=swap(x,a,b)
    assert graceful(8,EDGES,x)
    return {'component_size':len(seen),'graceful_after_involution':list(x),'reachable_graceful_at_cap_one':False}
if __name__=='__main__': print(verify())
