# OM-0004 — Defect-one swap repair is not universal

**State:** REFUTED (the precise universal repair claim below). Source: M28-AG03-0001. Independent exact finite checker included.

For a bijection x on a tree with m edges define defect δ=m−number of distinct edge differences. Consider the claim that every bijection formed by appending a new leaf with maximal label to a graceful smaller tree, with δ≤1, can be made graceful by single transpositions of vertex labels along a path of states all satisfying δ≤1. This claim is false.

Take n=8, edges (1,0),(1,2),(0,5),(2,3),(2,4),(5,6),(5,7), and labels in vertex order (1,5,4,2,7,6,0,3). Vertex 4 is a leaf of maximal label 7, and deleting it yields a graceful core. The full labeling has defect one. The graph of permitted states (one edge per single transposition, restrict δ≤1) has a reachable component of exactly four states, all of defect one. The component certificate is checked exhaustively by breadth-first search over all 28 swaps from each reachable state. Swapping the three disjoint pairs (0,1), (4,7), (5,6) simultaneously yields a graceful labeling, so this is not a nongraceful tree.

Reproduce: `python -m experiments.defect_barrier`. The BFS is a finite proof of nonreachability for this exact seed and move set; it is not a statement about all possible starting labelings, simultaneous moves, other repair budgets, H2, or GTC.
