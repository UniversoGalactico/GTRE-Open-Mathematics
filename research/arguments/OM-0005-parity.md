# OM-0005 — A balanced parity labeling of every tree

**State:** PROOF_PENDING_REVIEW. Source: M27 lateral TWO-DIV §2.1; a basic lemma, not a novelty claim. This exposition does not assert the full TWO-DIV theorem.

For every finite tree T with n≥1 vertices, there is a bijection to 0,…,n−1 with exactly ⌊(n−1)/2⌋ even edge differences.

Proof: if a tree has at least three vertices, root it arbitrarily. A deepest internal vertex has only leaf children. If there are two or more such children, remove two sibling leaves; if it has exactly one child, remove it and that leaf (the internal vertex is nonroot, since otherwise the entire tree would have only two vertices). The remaining graph is a nonempty tree. Iterate to one or two vertices. Give a singleton parity 0; give the two adjacent base vertices distinct parities in the even-order case. Reinsert each removed pair. For siblings, give one the parity of their parent and the other opposite parity; for a pendant path p–u–v give u the parity of p and v the opposite. Each operation adds one even and one odd vertex and exactly one edge across parity classes. At the end the two vertex counts match those of 0,…,n−1; assign the available labels arbitrarily within each parity. The count of odd edge differences is ⌊n/2⌋, hence the remaining n−1−⌊n/2⌋=⌊(n−1)/2⌋ differences are even. QED.

`algorithms/constructive.py::parity_labeling` implements this reduction. Finite checks cover all labeled trees through n=6 and additional rooted classes in the benchmark. The construction does not control any other quota or ensure distinct differences.
