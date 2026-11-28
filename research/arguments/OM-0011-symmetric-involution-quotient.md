# OM-0011 — Symmetric transition flows for involutions

**State:** PROOF_PENDING_REVIEW. Source: M24 AG01, T2. The counting argument is elementary; no novelty claim. This does not settle universal H2.

Let a and b assign each of N distinguishable labels to one of k classes, with the same prescribed class sizes for a and b. Define M_ij as the number of labels that start in i and must finish in j. An involutive permutation of the labels carries the first class assignment to the second (without prescribing their order within classes) if and only if M is symmetric.

Proof: a transposition between different classes sends one label each way; fixed labels and transpositions within a class do not change any off-diagonal flow. Thus symmetry is necessary. For sufficiency, match the set of labels flowing i→j bijectively with those flowing j→i, for every i<j, and transpose each matched pair. Fix all labels on the diagonal. The pairs are disjoint, so their product is an involution with exactly the requested class movement.

Every cross-class transposition accounts for two labels, and each off-diagonal label must move; the construction minimizes transpositions, giving sum_{i<j} M_ij. The number of possible involutions is

`product_{i<j} (M_ij!) × product_i I(M_ii)`,

where I(s)=sum_{r=0..floor(s/2)} s!/(2^r r! (s−2r)!) counts involutions on s objects by choosing r disjoint pairs. This follows because a bijective pairing is arbitrary for each pair of opposite off-diagonal sets, and diagonal sets admit arbitrary internal involutions independently.

For a tree, choose singleton classes for internal vertices and classes of leaves sharing their parent (for a tree on one or two vertices, singleton classes suffice). Permuting labels inside a class does not change the multiset of edge differences. Thus the existence of two involutions from a fixed seed to a graceful labeling, with intermediate defect ≤1, can be expressed exactly as the existence of two successive class assignments with symmetric transitions and the corresponding defect conditions. This removes leaf-permutation redundancy, but does not establish that either assignment exists. The restricted strategy in [OM-0004](../barriers/OM-0004-defect-one.md) is not the general two-involution problem.
