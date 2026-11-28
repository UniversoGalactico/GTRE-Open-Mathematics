# OM-0002 — Root leaf reserves from sibling reflections

**State:** PROOF_PENDING_REVIEW. Source: M28-AG01-0001. Internal AI mathematical reconstruction and finite tests, not human peer review. The qualitative consistent-labeling extension has earlier literature (see bibliography); no claim of priority for this construction.

**Theorem.** Let H be a finite tree with prescribed root r, h=|V(H)|−1≥1, and height D≥1. Adjoin t≥0 leaves at r. If h+t≥(4h−3)2^(D−1), the resulting tree is graceful with r labeled zero. A singleton core has the star construction. The result does not require H to be graceful and does not imply every unmodified tree meets the reserve condition.

## Proof

Let w_i be the number of vertices at depth i. Assign distinct integer offsets to each depth, beginning with 0,…,w_1−1. At a subsequent level, for each parent with an odd number of children, give one child the parent's offset. These reserved offsets are distinct because offsets at the previous depth are distinct. Process all remaining sibling pairs. For parent offset p, select a positive integer k≤w_i such that p−k and p+k are not used on this level. Every used offset forbids at most one positive k and at most w_i−2 offsets have been assigned before a pair. Thus such k exists. Both new offsets are distinct. Along any descent, the increase in absolute offset is at most the size of the new level, giving |offset(v)|≤h−1.

Choose an integer A large enough to make all A+offset positive, and to satisfy A>max(offset at depth i+1)−2 min(offset at depth i) for 1≤i<D. For example use the maximum of 1, 1−offset(v) over all nonroot vertices, and 1+the indicated differences. It is at most 3h−2. Define x(r)=0 and x(v)=(A+offset(v))2^(D−i) at depth i. Labels on each level are distinct; the strict inequality for A makes every label on a deeper level smaller than every label on the previous level. Therefore x is injective and positive away from the root. Its maximum B is at depth 1 and satisfies B≤(4h−3)2^(D−1).

The root edges have differences equal to child labels. For a reserved single child, the label is half the parent label, so its incoming difference equals its own label. For two reflected siblings, their labels sum to the parent label, so their incoming differences exchange the two child labels. Thus the multiset of edge differences of H equals the multiset of positive vertex labels. This is a consistent labeling, not necessarily a graceful one.

Let M=h+t≥B. There are exactly t unused positive labels in 1,…,M. Assign these bijectively to the new root leaves. Each added edge has difference equal to its new leaf label. The complete tree is now gracefully labeled.

## Limitations

A deep path forces a large scale in this template; the sufficient bound is not necessary. Using added leaves changes the tree unless they already exist in the target. A maximum-support selector would need a separate argument that some admissible root has adequate real leaves; this theorem alone does not provide one.

Reproduce using `algorithms/constructive.py::root_reserve_labels` and `complete_root_leaves`. The public benchmark avoids materializing huge reserves.
