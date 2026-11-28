# OM-0010 — Completion by leaves after a repeated rank cut

**State:** PROOF_PENDING_REVIEW. Source: M27 AG06, T_LEAVES / R_REPEAT; earlier related constructions credited in that manuscript. No claim of priority.

Let T be a tree gracefully labeled by 0,…,n−1. Choose a cut 0≤L≤n and insert k≥1 consecutive new labels L,…,L+k−1: translate each old label x≥L by k, leave the others unchanged. Let C be the set of original edge differences that crossed the cut, and B the complementary set. An old edge of color d acquires color d+k for d in C, or d for d in B. Hence the old edge differences stay distinct exactly when there are no c in C, b in B with b−c=k. This is the necessary condition for retaining the order-preserving injection and adding new edges.

**Theorem.** Whenever the old differences remain distinct, the shifted labeling extends to a graceful labeling of a larger tree by attaching k new leaves, using all k inserted labels; all parents may be chosen on the larger side of the original cut. In particular k≥max(1,max(L,n−L)−1) always suffices. The parents are not prescribed in advance.

**Proof.** Put b=max(L,n−L)−1. Every old edge with both endpoints on one side has difference ≤b; thus all colors larger than b cross the cut. Their shifted values fill the interval b+k+1,…,n+k−1. The distinct shifted differences lie in 1,…,n+k−1 and exactly k values are absent. Order these as m_1<…<m_k. They obey j≤m_j≤b+j, since they are positive, increasing, and m_k≤b+k.

If the right side is larger (ties allowed), use new label H_j=L+k−j and parent label H_j+m_j. These parents lie between L+k and L+k+b=n+k−1, so all are occupied by old vertices. If the left side is larger, use H_j=L+j−1 and parent label H_j−m_j, which lies between L−1−b=0 and L−1. In either case every new label is used once, and its new edge gives exactly m_j. Adding a leaf to an old vertex preserves the tree property, while all differences now fill the entire required interval. For the sufficient bound on k, any noncrossing color is at most b, and any crossing color is at least 1, so no forbidden difference b'−c can be ≥b. This proves the result, including the boundary cuts L=0,n.

The construction does not prove that a prescribed larger tree admits such a reduction; its attachment locations are outputs, not inputs. Implementation: `algorithms/cut_completion.py`.
