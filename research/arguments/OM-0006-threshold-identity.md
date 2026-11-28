# OM-0006 — Consistent range and exact root-padding threshold

**State:** PROOF_PENDING_REVIEW. Source: M28-IV, with earlier consistent-labeling and eventual extension literature attributed in the bibliography. Internal AI reconstruction, no priority claim.

A consistent labeling of a rooted n-vertex tree H is an injective nonnegative integer labeling with root r receiving 0, whose edge-difference multiset equals the multiset of positive vertex labels. Existence follows, for example, from OM-0002's core construction; no GTC assumption is needed. Let B(H,r) be the minimum possible largest label. Let a(H,r) be the smallest nonnegative number of leaves appended at r needed to obtain a graceful tree with r labeled 0. Both minima exist: any consistent core can be completed by the missing positive labels at r.

**Identity:** a(H,r)=B(H,r)−(n−1).

Indeed, a consistent core with largest label B uses n−1 positive labels. Add B−(n−1) leaves at r with precisely the remaining positive labels up to B; every new leaf contributes its own label as difference. Conversely, any graceful extension by a leaves at r has maximum n−1+a. Removing the added leaves deletes exactly the same labels as differences because the root label is zero. The restriction is consistent, with maximum at most n−1+a. The two inequalities prove equality.

**Equivalent universal obligations.** (i) Every rooted tree satisfies a(H,r)≤1. (ii) In every tree of order at least two, every vertex incident to a leaf can receive zero in a graceful labeling. From (i), remove one actual leaf adjacent to the proposed root and apply (i); if the minimum is zero, a further leaf with the next largest label preserves grace. From (ii), append one leaf to the prescribed root and apply (ii). Either assertion implies GTC by choosing a leaf's neighbor (the singleton is trivial). Neither follows here from GTC; both remain open in this project. The identity by itself proves neither.

Historical census results in M28-IV are not reproduced by this candidate. OM-0007 provides a preliminary sufficient upper bound, not the optimal value.
