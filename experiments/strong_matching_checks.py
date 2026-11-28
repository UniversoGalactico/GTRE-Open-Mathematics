"""Independent exact count comparisons for OM-0055 on perfect-matching trees."""
from collections import Counter
from itertools import permutations
from random import Random
import json
from algorithms.trees import all_labeled_trees, random_tree
from algorithms.intermediate import strong_lift
from verifiers.graceful import adjacency, differences, graceful, is_tree


def perfect_matching(n,e):
    """Leaf elimination is a literal forced matching algorithm for trees."""
    adj=[set(x) for x in adjacency(n,e)];live=set(range(n));m=[]
    while live:
        v=next((v for v in sorted(live) if len(adj[v])==1),None)
        if v is None:return None
        u=next(iter(adj[v]));m.append(tuple(sorted((u,v))))
        for w in (v,u):
            for z in list(adj[w]):adj[z].remove(w)
            adj[w].clear();live.remove(w)
    return sorted(m)


def literal(n,e,m):
    q=n//2;idx={v:i for i,pair in enumerate(m) for v in pair};M=set(m)
    Q=[(idx[u],idx[v]) for u,v in e if tuple(sorted((u,v))) not in M]
    assert is_tree(q,Q)
    gcount=0;lifted=set()
    for g in permutations(range(q)):
        if set(differences(Q,g))!=set(range(1,q)):continue
        gcount+=1;f=tuple(strong_lift(n,e,m,g));ff=tuple(n-1-x for x in f)
        assert graceful(n,e,f) and graceful(n,e,ff) and all(f[u]+f[v]==n-1 for u,v in m)
        lifted.update((f,ff))
    strong=set();odd=set();expected=set(range(1,n))
    for f in permutations(range(n)):
        if set(differences(e,f))!=expected:continue
        if all(f[u]+f[v]==n-1 for u,v in m):strong.add(f)
        if all((f[u]-f[v])%2 for u,v in m):odd.add(f)
    assert strong==odd==lifted and len(strong)==2*gcount
    return gcount,len(strong)


def verify():
    c=Counter()
    for n in (2,4,6):
        for e in all_labeled_trees(n):
            m=perfect_matching(n,e)
            if m is None:continue
            g,s=literal(n,e,m);c['exhaustive_named_matching_trees']+=1;c['exhaustive_quotient_graces']+=g;c['exhaustive_strong_graces']+=s
    r=Random(20261128)
    for m in (4,5):
        for seed in range(8 if m==4 else 2):
            e=[(2*u+r.randrange(2),2*v+r.randrange(2)) for u,v in random_tree(m,seed)]+[(2*v,2*v+1) for v in range(m)]
            matching=perfect_matching(2*m,e);assert matching==[(2*v,2*v+1) for v in range(m)]
            g,s=literal(2*m,e,matching);c['generated_matching_trees']+=1;c['generated_quotient_graces']+=g;c['generated_strong_graces']+=s
    return dict(sorted(c.items()))
if __name__=='__main__':print(json.dumps(verify(),indent=2))
