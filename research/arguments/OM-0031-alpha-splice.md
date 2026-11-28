# OM-0031 — Exact alpha-block splice with prescribed ports

**State:** PROOF_PENDING_REVIEW. Historical source: M02 AG04 T1. New AI-assisted exposition; no literature priority or independent human review claimed.

Let A,B be disjoint trees of orders a,b≥1 with graceful labelings f,g. Assume f has an alpha threshold k: every edge of A joins labels at most k and greater than k. For a singleton A use k=0; otherwise 0≤k≤a−2. Join one specified vertex u of A to v of B. Keep low labels of A, add b to its high labels, and translate the labels of B by k+1.

**Criterion.** The result is graceful exactly when the new bridge has difference b. Equivalently, for q=f(u), y=g(v), the equations are y=b−1−(k−q) when q≤k, and y=q−k−1 when q>k.

**Argument.** The inserted B labels occupy the gap k+1,...,k+b. Together with the remaining labels this is a permutation. Internal differences of A increase by b and those of B are unchanged. Their spectra therefore use every positive difference up to a+b−1 except b. The bridge must and may fill precisely that gap. The two equations follow by substituting the proposed labels. Empty internal edge sets obey the same inventory argument.

This is a conditional composition theorem, not an existence guarantee for appropriate seeds or ports on arbitrary fixed trees. Alpha-labeling composition has a classical literature; this presentation asserts no novelty.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
