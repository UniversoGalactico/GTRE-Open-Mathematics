# OM-0037 — Exact rainbow matching capacity of triangular sums

**State:** PROOF_PENDING_REVIEW. Historical source: M23 principles T5. New AI-assisted exposition; no literature priority or independent human review claimed.

For integers 0≤a≤b, consider bipartite vertices L_i,R_j indexed by nonnegative integers, with an edge colored i+j when its color is in [a,b]. The largest matching using distinct colors has size

    k = min(b−a+1, floor((2b+3)/3)).

**Upper bound.** A matching of size s uses s distinct indices on each side, whose sum is at least s(s−1). Its s distinct colors sum to at most sb−s(s−1)/2. Comparing gives 3(s−1)≤2b; also s≤b−a+1.

**Construction.** Take odd m=k if k is odd, else m=k+1, and r=(m−1)/2. Pair i with (i+r) mod m for 0≤i<m. The sums are exactly r,...,3r: for i≤r they are r,r+2,...,3r; for i≥r+1 they are r+1,r+3,...,3r−1. When k is even delete the edge of largest sum. The remaining k consecutive sums have maximum ceil(3(k−1)/2), at most b. Translate the left indices by b minus this maximum. Then the sum interval is [b−k+1,b], within [a,b]. Distinct endpoints are preserved, attaining the bound.

For a host with maximum label N, large differences correspond to deficits i+j from N when the low and high endpoint ranges are disjoint. This matching capacity is not a prescribed-tree realization theorem.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
