"""Exhaustive small-order search. A timeout is UNKNOWN, never a negative."""
from itertools import permutations
from time import monotonic
from verifiers.graceful import is_tree, graceful

def find(n, edges, root=None, timeout=2.0):
    if not is_tree(n,edges):raise ValueError('not a tree')
    if root is not None and not 0<=root<n:raise ValueError('invalid root')
    if n>10:raise ValueError('factorial baseline capped at 10')
    t=monotonic(); tested=0
    for x in permutations(range(n)):
        if monotonic()-t>timeout:return 'UNKNOWN',None,tested
        if root is not None and x[root]!=0:continue
        tested+=1
        if graceful(n,edges,x):return 'WITNESS',x,tested
    return 'EXHAUSTED',None,tested
