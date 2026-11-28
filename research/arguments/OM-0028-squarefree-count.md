# OM-0028 — Positive squarefree dynamic program for counting

**State:** PROOF_PENDING_REVIEW. Historical source: M01 AG06 §5. New AI-assisted exposition; no literature priority or independent human review claimed.

For a tree rooted at r and a fixed global label universe 0,...,n−1, use the commutative integer ring on variables Y_a (labels) and Z_d (positive differences), with Y_a²=Z_d²=0. Define the message at vertex v and candidate label a by

    M_v(a) = Y_a ∏_{w child of v} (Σ_{b ≠ a} Z_|a−b| M_w(b)).

The coefficient of the product of *all* Y and Z in Σ_a M_r(a) equals N(T).

**Argument.** Each expanded term chooses one label per vertex. A repeated label or difference kills the monomial by a square relation. A surviving term has one vertex factor per vertex and one positive edge factor per edge; at full order these must exhaust the respective universes. Its coefficient counts assignments, with no cancellation. Induction over children justifies the product, including a singleton. The implementation uses two bitmasks and merges disjoint resources; it does not store a symbolic expression.

**Limit.** A compact recursive description does not imply polynomial evaluation time. Expanded state tables can be exponential. The supplied implementation deliberately caps n at 8 and is intended for educational exact comparison only.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
