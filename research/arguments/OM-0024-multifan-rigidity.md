# OM-0024 — Rigidity of count-balanced simultaneous upward fans

**State: PROOF_PENDING_REVIEW.** Historical source: M28-AG07-0002; proof reconstructed using moments. It strengthens the single-cut criterion under a restricted simultaneous-insertion contract; CUT-EXIST is not established.

Use a tree with a fixed graceful labeling 0,...,n−1, writing its edges in label coordinates u<v. For a gap c in {1,...,n}, let S(c) be the set of old differences v−u for edges crossing u<c≤v. Select distinct gaps c1<...<ch, positive fan sizes k_i, and original parents t_i with 0≤t_i<c_i. Write S_i=S(c_i), a_i=n−|S_i| and assume the count balance t_i=c_i−a_i. Insert each fan of k_i new leaves in the corresponding gap, connected to its prescribed parent, preserving the order of all old labels. Then the resulting labeling is graceful **if and only if**

1. S_i is the full suffix {a_i,...,n−1} for every i (empty if a_i=n);
2. a_i is nondecreasing in gap order;
3. every parent t_i is below c1.

## Proof

Set K=sum k_i and P_i=sum_{j<i} k_j. The old label x becomes x+sum_{c_j≤x} k_j, while fan i fills c_i+P_i through c_i+P_i+k_i−1. This gives a bijection, and the attached leaves preserve the tree. The old edge of difference d obtains new difference d+sum_{i:d∈S_i}k_i. Fan i contributes a consecutive interval of k_i differences beginning at a_i+sum_{j<i:t_i<c_j} k_j, since all inserted labels are above their parent.

Define an ideal arithmetic inventory by replacing S_i with its suffix S_i* of the same cardinality. The ideal old differences strictly increase with d. The missing differences are intervals of lengths k_i starting at a_i plus the prefix sum of lengths in nondecreasing a_i order. This follows directly by inserting k_i slots before old difference a_i (after all old differences if a_i=n); it holds for ties in any order. Old and missing ideal differences together exhaust 1,...,n+K−1.

The sum of actual old differences equals the sum of ideal old differences, because every S_i has the same size as its ideal suffix. The sum of ideal fan differences is sum_i [k_i a_i+k_i(k_i−1)/2]+sum_{j<i}k_i k_j; each unordered pair of fans contributes its product once, regardless of ideal order. The actual fan sum lacks precisely the terms k_i k_j for j<i and t_i≥c_j. If the labeling is graceful, total sums agree, so every one of those missing positive terms must be absent. This is equivalent to all parents below the first gap. Under that condition fan i starts at a_i+P_i.

Now compare squares of the old differences. Expanding gives the ideal-minus-actual deficit

2 sum_i k_i (sum_{d∈S_i*} d − sum_{d∈S_i} d) + 2 sum_{i<j}k_i k_j (min(|S_i|,|S_j|) − |S_i∩S_j|).

The pure k_i squared terms cancel by equal cardinality. Each summand is nonnegative, and the first sum vanishes only when every S_i equals the ideal suffix, because among sets of a fixed size that suffix uniquely maximizes the sum.

For the fan squares, compare consecutive intervals in their actual gap order to the ideal a_i order. If two neighboring fans of sizes p,q have thresholds A>B, then reordering them as B,A (with unchanged earlier prefix) increases their combined square sum by 2pq(A−B). To see this, fan A shifts upward by q and fan B downward by p; expand both shifts of consecutive-integer square sums. All later intervals remain fixed. Removing inversions therefore gives a nonnegative ideal-minus-actual fan deficit, zero precisely when thresholds were nondecreasing. Grace requires the sum of both deficits to vanish; hence conditions 1 and 2 follow in addition to 3. Conversely, with all three conditions, actual old differences equal ideal old differences and actual fan intervals equal the ideal intervals, so the labeling is graceful. □

For distinct internal cuts, equality of suffix sets is impossible: vertices between them form a nonempty proper band, and an edge between that band and its complement crosses exactly one cut. Connectedness guarantees such an edge. Therefore in the suffix case the a_i are distinct.

**Negative example and boundary.** A star centered at 3 with leaves 0,1,2 admits individually valid unit insertions at (gap,parent)=(2,0) and (3,2). The combined labeling has differences 1,2,2,4,5 rather than 1,...,5. The theorem rules out collective rescue in the count-balanced upward-only contract, not arbitrary simultaneous extension strategies.

**Reproduction.** `python -m experiments.multifan_checks` tests all fixed graceful seed graphs through order six, every nonempty subset of count-balanced gaps, sizes 1 or 2 per fan, and compares the stated criterion with literal label expansion. The finite check does not certify the general moment proof.
