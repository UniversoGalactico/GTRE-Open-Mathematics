# OM-0027 — Signed determinant cancellation is not nonexistence

**State:** REFUTED. Historical source: M01 AG06 §4. New AI-assisted exposition; no literature priority or independent human review claimed.

Consider the false implication that a zero signed determinant sum over all bijective labelings rules out grace. For each bijection, form the (n−1)×(n−1) matrix with one 1 per edge row at its difference column. Its determinant squared is the indicator of grace. Its determinant alone is signed.

If a tree has an automorphism that induces an odd permutation on the edges, compose every labeling with that automorphism. This is a bijection of the summation domain, and permutes the matrix rows oddly. The signed sum equals its negative and is zero over the integers. Every star with at least two leaves admits such an automorphism, yet assigning its center zero and its leaves the other labels is graceful.

The signed sum therefore fails as a necessary-and-sufficient existence test. The sum of *squared* determinants remains a correct counting expression. No tree without grace is exhibited.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
