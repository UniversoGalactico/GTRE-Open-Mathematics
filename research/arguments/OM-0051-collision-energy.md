# OM-0051 — Spectral energy and expected pair collisions

**State:** `PROOF_PENDING_REVIEW`.

Write C=Σ_j binom(m_j,2) for the number of unordered pairs of edges with equal weights. For a bijective labeling and ω a primitive n-th root, define S_k=F(ω^k) as in OM-0049. Then

`Σ_{k=1}^{n−1}|S_k|² = n Σ_{j=1}^{n−1}(m_j−1)² = 2n C`.

To see this, subtract C_n from F. The coefficient at zero is now 0 and the other coefficients sum to zero. Orthogonality of roots of unity (the geometric-series identity) gives the first equality after expanding the squared sums; the k=0 term is zero. The last equality follows from Σ m_j=n−1. In particular the spectral energy can be computed using only integers.

For uniformly random bijections, let W=Σ_v binom(deg(v),2) and r=floor((n−1)/2). For n≥4 the expected C is `W p_a + (binom(n−1,2)−W) p_d`, where

- p_a = 2 floor((n−1)²/4) / [n(n−1)(n−2)];
- p_d = 4[(n−1)n(n−2)/3−2r(n−r−1)] / [n(n−1)(n−2)(n−3)].

For adjacent edges the shared label must be a midpoint: there are 2 min(j,n−1−j) ordered choices of the other labels for midpoint j. For disjoint edges with fixed weight k, there are M=n−k possible unordered label pairs, and max(n−2k,0) unordered pairs of them sharing an endpoint. Therefore M(M−1)−2max(n−2k,0) ordered disjoint pairs, each with four endpoint orientations. Sum over k and divide by the number of ordered distinct quadruples. The elementary sums give the stated p_d. Summing event probabilities over tree edge pairs proves the expectation. At n=3 only p_a is needed; at n≤2 the expectation is zero.

An expectation less than 1 certifies existence of a collision-free labeling. It need not be less than 1 even for graceful trees: the star has expectation floor((n−1)²/4)/n, at least 1 for n≥6. The identity is not a general existence proof.

## Provenance and reproduction

M10 AG06 §§4–5. No claim of bibliographic priority. The written argument awaits independent academic review.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
