# OM-0054 — BFS parity ranks succeed exactly on caterpillars

**State:** `PROOF_PENDING_REVIEW`.

## Restricted method

Root a tree, order the children of each vertex, and list vertices breadth first with each sibling block contiguous. Assign ascending labels from zero to even-level vertices in this order; assign descending labels from n−1 to odd-level vertices in their order. If level i has size t_i and vertex j (zero-based) has c_ij children, the excess of the total weight over n(n−1)/2 is

`Q = Σ_i Σ_j c_ij (t_i−1−j)`.

## Argument

Build the tree by its breadth-first prefixes. On adding a vertex, previous odd labels increase by one while previous even labels stay fixed. Thus every existing edge weight increases by one. The new vertex attaches to parent j in level i; exactly t_i−1−j same-parity vertices follow that parent in the prefix. Directly from the rank assignments the new edge has weight t_i−j. The expected triangular total increases by the previous vertex count, so the excess increases by t_i−j−1. This gives the formula, including Q≥0.

Equality holds precisely when each parent with children is last in its level. Under this condition, each new edge has weight 1 and old weights shift by 1, proving grace by induction. Grace implies zero excess conversely. If some root and child order meet this criterion, all non-leaf vertices lie on one downward path (each level has at most one active parent), hence the tree is a caterpillar: removing its leaves leaves a path, a singleton or the empty graph. Conversely, root a caterpillar at an end of its non-leaf path and list the leaf children before the next path vertex. Every active parent is last at its level. Small singleton/path cases follow directly.

The statement concerns this one rank procedure. It is not a classification of graceful trees in general. Other labelings may work on noncaterpillars. The historical manuscript studies the method in connection with Okechukwu's supertree construction; the formula here is self-contained and makes no claim about the author's full construction.

## Provenance and reproduction

M09 AG08 §§1–3. No claim of bibliographic priority. The written argument awaits independent academic review.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
