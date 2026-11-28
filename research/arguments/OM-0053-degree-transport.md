# OM-0053 — Degree-preserving transport between named trees

**State:** `PROOF_PENDING_REVIEW`.

Two trees on the same n≥2 vertices with equal degrees at every named vertex can be connected by at most n−2 tree-preserving two-edge switches, each conserving every degree. The intervening labelings need not be graceful.

Induct on order. Choose a common leaf v and its neighbors a in the current tree and b in the target. If a=b, delete v and work on the remaining trees. Otherwise b has degree at least two in both trees. In the current tree select a neighbor c of b not on the path from b to a. Remove va and bc and add vb and ac. The removal of bc detaches the c-side away from a,b; removal of va isolates v. The new edges reconnect exactly these parts to the main component without a cycle. The four degrees are preserved and v now has the correct neighbor. Delete v in both trees and continue, retaining already corrected leaves when lifting the switches. For n=2 no move is needed, so the bound follows.

With a fixed bijection, replacing two edges can lose at most two distinct weights. Starting from a graceful tree, after s such switches the resulting fixed-label defect is therefore at most 2s. OM-0052 explains why this is not a sequence of graceful fixed-label moves in general. Degree-class connectivity is a topology statement, not grace connectivity.

## Provenance and reproduction

M10 AG02 §§6 bis–6 ter. No claim of bibliographic priority. The written argument awaits independent academic review.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
