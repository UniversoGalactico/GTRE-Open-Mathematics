# OM-0014 — Geometry and compatibility of order-preserving leaf insertions

**State:** PROOF_PENDING_REVIEW. Source: M27 AG10, §2 and C1/C3/C4. The general CUT-EXIST obligation remains open. No priority claim.

Use the identity labeling on the named vertices 0,…,m of a graceful tree (relabel any graceful witness this way). A cut c between c−1 and c, 1≤c≤m, is crossed by the edge of color d exactly when the cut lies in that edge's interval of d consecutive cuts. Let S_c be the set of crossing colors. An insertion of one new label at c preserves distinctness of old edge colors exactly if S_c is a suffix [a,m]. Indeed, each crossing color increases by one, and a collision occurs exactly at a consecutive pattern crossing then noncrossing. The unique missing color is a; the old label of a parent must be c−a or c+a−1 in range. Exterior cuts c=0,m+1 have empty S_c, threshold m+1, and use the opposite endpoint label as parent. Call these cuts admissible or good, with a specified parent when necessary.

## 1. Distinct thresholds and a valley

Two good interior cuts c<e cannot have the same threshold: every edge would cross both or neither, so no edge could connect the nonempty interval [c,e−1] to its complement. Connectedness forbids that. For three good interior cuts c<e<g, the edge of color max(a(c),a(g)) crosses both outer cuts, thus also the middle by interval convexity. Hence a(e)≤max(a(c),a(g)). With distinct values this means the sequence strictly decreases to its minimum then strictly increases: any earlier increase or later decrease violates the three-point inequality using the minimum. In particular there is no repeated threshold among good interior cuts.

If there are b bad interior cuts, let A be the b missing good thresholds in [1,m]. Every edge of color d crosses exactly d cuts, of which the good ones are precisely the good thresholds ≤d. Thus it crosses |A intersect [1,d]| bad cuts. If b=1, the sole bad cut is crossed exactly by a suffix, contradiction. If b=2 with missing thresholds alpha<beta, the two bad cuts are each crossed by exactly one edge of each color in [alpha,beta−1] (one of the two cuts per color). Before alpha neither is crossed, from beta both are crossed. Each bad cut must have a crossing followed by a noncrossing in the intermediate block, or its crossing set would be a suffix. Thus this block needs at least three colors, so beta−alpha≥3. This exposition does not include the stronger geometric claim about adjacency; that remains for separate review.

## 2. Simultaneous insertions

Choose distinct good cuts c_i with distinct thresholds a_i (at most one exterior), and one admissible old parent p_i per cut. Insert k_i≥0 consecutive new leaf labels at each cut; preserve old label order and attach each batch to its chosen old parent. Define chi_ij=1 if the other cut c_j lies between p_i and the new batch at c_i: precisely p_i<c_j<c_i if p_i<c_i, or c_i<c_j≤p_i otherwise. For i≠j the construction succeeds for **every** nonnegative vector (k_i) iff

`chi_ij = 1[a_j < a_i]`.

Proof: shift each old label x by sum_{c_j≤x} k_j. An old edge of color d gains sum_{a_j≤d} k_j because each good cut crosses a suffix. These old colors stay strictly increasing as a function of d. The omitted colors are disjoint batches of size k_i starting at A_i=a_i+sum_{a_j<a_i}k_j. A new leaf batch i gives consecutive differences starting at B_i=a_i+sum_{j≠i}chi_ij k_j, since precisely those other insertions separate the parent from the batch. Matching the starts proves sufficiency. For necessity set k_i=k_j=1, others zero, and assume a_i<a_j. The missing smallest color is a_i, so it must be given by batch i and chi_ij=0. The other missing color is a_j+1, forcing chi_ji=1. This applies to all pairs.

Compatibility is not automatic. In the star with labels 0,1,2,3 and center 0, cuts (c,a,p)=(1,1,0) and (2,2,3) each permit one leaf individually; together their proposed parents fail chi_21=1. This refutes automatic simultaneous compatibility for that witness, not gracefulness of the resulting topology.

**CUT-EXIST:** the unresolved assertion is that every rooted tree has some graceful labeling with a good cut whose admissible parent is its root. If true, removing a leaf and reinserting at its parent would inductively establish GTC. The converse is not established. The criterion and geometry above do not select a suitable labeling for an arbitrary tree. See also [OM-0010](OM-0010-repeated-cut-leaves.md).
