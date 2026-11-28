# OM-0038 — Exact parity syndrome for defect at most one

**State:** PROOF_PENDING_REVIEW. Historical source: M24 AG01 T5. New AI-assisted exposition; no literature priority or independent human review claimed.

Let m_1,...,m_N be nonnegative integer multiplicities summing to N, and define defect δ=N−|{d:m_d>0}|. Write σ_d=m_d mod 2. Then δ≤1 if and only if either every σ_d=1, or exactly two positions a,b have σ=0 and at least one of these two positions has positive multiplicity.

**Argument.** Defect zero means every multiplicity is one. Defect one means exactly one missing color and exactly one doubled color, all others single. Conversely, if all parities are odd, all multiplicities are positive and sum N, so all are one. If exactly two are even, the N−2 odd entries consume at least N−2 units. A positive even entry consumes at least two units, hence exactly two, leaving all odd entries equal to one and the other even entry zero. If both even entries are zero, the remaining two units instead form a triple among odd entries; then defect is two. This last case explains why parity alone is insufficient. The equivalence δ≤1 ⇔ Σ_d binom(m_d,2)≤1 also follows by distributing the N units.

This statement is a local inventory identity. It does not guarantee that any sequence of swaps or two involutions can reach a prescribed syndrome, nor that arbitrary multiplicities are realizable on a fixed tree.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
