# OM-0026 — An exact grid coefficient counts graceful labelings

**State:** PROOF_PENDING_REVIEW. Historical source: M01 AG06 §§1–3. New AI-assisted exposition; no literature priority or independent human review claimed.

Let T have n vertices. Write N(T) for the number of graceful bijections of its *named* vertices. Put y_e=(x_u−x_v)^2 and let P be the product of all squared vertex-label differences and all squared differences y_e−y_h between distinct unordered pairs of edges. On the grid {0,...,n−1}^n, P is nonzero exactly at graceful labelings: its first factor forces a permutation and the second forces n−1 distinct positive edge squares. Empty products equal one.

Reduce P in each variable modulo H(t)=∏_{a=0}^{n−1}(t−a), obtaining R with each coordinate degree ≤n−1. The coefficient of ∏ x_i^(n−1) in R is

    (−1)^[n(n−1)/2] B_n N(T),
    B_n = ∏_{1≤d<e≤n−1}(e²−d²)².

**Argument.** Tensor-product Lagrange interpolation expresses the coefficient as Σ_x P(x)/∏_i H'(x_i). Only graceful points survive. For such a point the vertex factor is (∏_{k=0}^{n−1}k!)² and the edge factor is B_n. Since H'(a)=(−1)^(n−1−a)a!(n−1−a)!, the vertex factor cancels the absolute denominator, with the same sign for every surviving point. The formula follows in characteristic zero, including n=1. The monic reductions also show that the coefficient is integral.

**Limit.** The unreduced polynomial's degree is (n−1)(3n−4), exceeding n(n−1) when n≥3. No simple direct degree argument supplies nonvanishing. The coefficient may in principle vanish; proving otherwise for every tree is precisely the unsolved existence problem. This is a specialization of ordinary interpolation, not a claim of a new Nullstellensatz.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
