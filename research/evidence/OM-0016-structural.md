# OM-0016 — Finite checks of folded projections, cut geometry and extreme roots

**State: FINITE_EVIDENCE.** Reproduce with `python -m experiments.structural_checks`.

| Domain | Checked instances |
|---|---:|
| Sharp modular examples, q=4..40 and k=2..floor(q/2) | 361 |
| Explicit cycle-basis vectors on the same domain | 2,470 |
| Integer coefficient vectors in [-1,2] for q=4..12 | 2,260 |
| Third-modulus criterion, q=4..40, p=2..80 | 2,923 |
| Graceful identity-labeled edge sets of order 1..6 | 60 |
| Pairs of distinct good cuts and distinct thresholds, one leaf each | 1,178 |
| Compatible two-cut batch vectors (sizes 0..2) | 9,450 |
| Rooted two-star D(a,b) families, M=4..14, compared with literal enumeration | 66 |
| Prime M between 5 and 79, all positive a,b with M=a+b+2 | 726 |

The checks include exact graceful witnesses for the sharp modular examples and all feasible root-zero examples; the root-family oracle examines center labels and all leaf-label subsets, exploiting only the symmetry of leaves sharing a parent. Results support the claimed domains, not general GTC, CUT-EXIST or universal root selection. No historical Lean file was compiled in this session.
