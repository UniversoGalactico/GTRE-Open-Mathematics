# OM-0015 — Exact root-zero criterion for two stars joined through their centers' neighbor

**State:** PROOF_PENDING_REVIEW. Source: M27 AG02, T7 individual criterion and T8, T10; its source attributes the original criterion to M15. The paired-seed refinement is not included here. No novelty claim.

Let D(a,b), a,b≥1, consist of a root r of degree two, two adjacent-to-root centers, and a and b private leaves respectively. There are M+1 vertices where M=a+b+2. Then D(a,b) has a graceful labeling with r=0 iff some divisor k of M, 1≤k≤M/2, and c in {a,b} satisfy

`j=c−(M/k−2),   0≤j≤k−1,   and (k even or j even).`

**Proof.** The edge of difference M must join the root 0 to a center M. Let the other center have label d=M−k, 1≤k≤M−1, and let C be the set of labels of its c leaves. All other noncentral positive labels are leaves of center M.

For every difference t≥k, a leaf labeled above d cannot contribute it from the low center, because x−d≤k−1 for x<M. A high-center edge of difference t≥k would come from label x=M−t, while the low center can contribute only via the root or a leaf labeled x−k. If k>d, difference k is impossible: the candidate high-center leaf label d is itself the low center, and every low-center edge difference is less than k. Hence k≤d.

Take x=M−t, 0≤x≤d. At x=0 the root–M edge is present. For 1≤x<k, the high center must supply the difference, forcing x outside C. At x=k<d, the low-center root edge supplies it, forcing k in C. For k<x<d, exactly one of the high-center edge (present iff x outside C) and low-center edge (present iff x−k in C) exists, forcing membership of x equal to membership of x−k. At x=d, the high-center candidate is forbidden since d is a center; if d>k this forces d−k in C. The recurrence forces k|d, or k|M; the case d=k satisfies this as well. The part of C below d is now exactly the multiples k,2k,…,M−2k. Its size is M/k−2, leaving j leaves with labels Y in the interval {d+1,…,M−1}, size k−1.

For each 1≤t<k the high-center contribution is 1−[M−t in Y] and the low-center contribution is [d+t in Y]. Their sum equals one exactly when Y is invariant under reflection x↦M+d−x on this interval. A reflected set of k−1 elements has a fixed middle point iff k is even; otherwise all orbits have size two. It admits an invariant subset of size j exactly under the stated size and parity constraints. These conditions give both necessity and an explicit labeling: choose any such subset Y, set C to the forced lower multiples plus Y, and give all other labels to the high-center leaves. Each difference is accounted for exactly once.

**Prime obstruction.** If M is prime, k=1 is the only admissible divisor; then j=0 requires c=M−2=a+b, impossible since both leaf groups are nonempty. Thus this family supplies roots that cannot receive zero, not trees that cannot be gracefully labeled. For example D(1,2), with M=5, has no root-zero grace. A different graceful labeling may exist.

**Pendant root reduction.** If the prescribed root of a tree is a leaf, a root-zero graceful labeling must put label n−1 at its neighbor because the maximal difference has to be incident to label zero. Remove the leaf and replace every other label x by n−1−x; this gives a graceful labeling of the remaining tree with zero at that neighbor. Conversely reflect a root-zero labeling of the smaller tree with the same formula, and restore the leaf at zero. Thus existence is equivalent, even after any length of pendant root extension. The criterion does not establish a universal rule for selecting a support or extreme root in arbitrary trees.

The executable criterion is in `algorithms/rooted_families.py`; independent small-order checks compare against direct enumeration of center labels and leaf sets.
