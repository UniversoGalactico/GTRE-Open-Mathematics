# OM-0042 — Bounded checks for recovered historical mathematics

**State:** FINITE_EVIDENCE. Source: RC2 independent local reproduction. No claim of priority or independent human review.

The script `python -m experiments.historical_checks` compares exact implementations and literal enumeration on small deterministic domains. It covers algebraic counting, symmetry, alpha splices, corona profiles, repair counterexamples, Laurent translation, forced degree order, triangular matching, defect syndromes, dyadic quotas and the fixed-order path obstruction.

See `experiments/historical_checks.py` for exact loops and caps. The printed JSON reports case counts separately; domains overlap and should not be added as distinct discoveries. Tests compare concrete identities, not the universal correctness of every written proof. No external datasets or historical executables are required.

## Recorded exact check domains

| Case group | Count |
|---|---:|
| adjacent graceful swaps | 2,626 |
| alpha splices | 24,649 |
| corona | 1,127 |
| counting rooted shapes | 37 |
| degree multisets | 19 |
| degree uniqueness | 12 |
| dyadic paths | 9 |
| fixed order paths | 13 |
| grid coefficients | 17 |
| leaf deletion witness | 1 |
| matching intervals | 20,301 |
| profile component | 4 |
| signed cancellation stars | 5 |
| symmetry | 35 |
| syndrome histograms | 8,788 |
| translations | 17,784 |
| unique endpoint grace | 7 |

The counts reflect the supplied reference implementation; they are not a measure of distinct theorems or literature novelty.
