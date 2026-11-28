# OM-0023 — Unbounded reconfiguration moves with three fixed ports

**State: REFUTED** for bounded feasible-move connectivity. Historical result: M28-AG06-0003. This concerns fixed embedded seeds across different quota vectors; it says nothing about fixed-quota fibers or GTC.

For every k≥2 there is an embedded graceful core with k vacant labels and three allowed old ports whose only two graceful leaf completions differ in every attachment. Consequently no constant B independent of k bounds the number of attachments that must be changed in a single feasible reconfiguration step.

**Construction.** Use labels 0,...,2k+1 and reserve holes 1,...,k. The old edges join k+1 to k+2, and join 0 to every label from k+2 through 2k+1. This is a tree on the retained labels. Its order-compressed labeling has edges (1,2) and (0,j), 2≤j≤k+1, hence is graceful. In the embedded label range, the missing differences are precisely 2,...,k+1. The three ports are a=k+1, b=k+2, c=2k+1.

A hole h has distance d=a−h, with 1≤d≤k. Its distances to the ports are d,d+1,d+k. Restricting to the missing differences leaves the alternatives {2,k+1} when d=1, and {d,d+1} otherwise. Each alternative is realized by one distinct port. View each hole as an edge between its two possible colors. These k edges form one cycle on colors 2,...,k+1 (two parallel edges if k=2). Choosing one endpoint per edge with each vertex chosen once gives exactly two orientations of that cycle. The resulting assignments are (i) every hole chooses b, or (ii) the d=1 hole chooses c and the others choose a. Their quota vectors in port order a,b,c are respectively (0,k,0) and (k−1,0,1). Both completions use every missing difference once, attach leaves to the connected old tree, and are graceful. They differ at every hole, and no other feasible state exists. For any B, take k>B. □

**Literal witness.** At k=3, use old edges (4,5),(0,5),(0,6),(0,7), holes 1,2,3 and ports 4,5,7. The assignments in hole order are (5,5,5) and (4,4,7). The verifier in [three_port_checks.py](../../experiments/three_port_checks.py) enumerates all port assignments for k=2,...,9 and checks gracefulness and rank-compressed core validity. The proof handles arbitrary k, independently of this bounded verification.

**Limits.** The result does not exclude temporarily defective states, alternative cores or embeddings, or paths between assignments in a single fixed quota fiber. It rules out only a universal bounded move size for the specified feasible-state space.
