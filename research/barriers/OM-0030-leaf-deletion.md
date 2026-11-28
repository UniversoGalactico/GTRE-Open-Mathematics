# OM-0030 — Graceful labelings need not survive rank-compacted leaf deletion

**State:** REFUTED. Historical source: M01 AG06 §5.1. New AI-assisted exposition; no literature priority or independent human review claimed.

The claim that deleting a leaf from *every given* graceful labeling and closing the numerical gap preserves grace is false. Use vertices 0,...,4 with edges (0,1),(0,3),(1,2),(3,4) and labels (0,2,3,4,1). The edge differences are 2,4,1,3. Delete vertex 2 (label 3), then decrement each surviving label above 3. The remaining differences are 2,3,2, not 1,2,3.

Thus a counting recurrence that keeps only graceful intermediate seeds misses valid final labelings. The counterexample does not exclude another choice of leaf, another labeling, or more general insertion procedures. No minimality claim is made here.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
