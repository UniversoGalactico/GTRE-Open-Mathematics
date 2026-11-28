# OM-0035 — Laurent symmetry criterion for consistent-label translations

**State:** PROOF_PENDING_REVIEW. Historical source: M18 AG01 T18.2. New AI-assisted exposition; no literature priority or independent human review claimed.

Let f be a consistent nonnegative injective labeling of a rooted tree, with root label zero and positive labels equal as a multiset to edge differences. Translate all labels of a subset U not containing the root by an integer t≠0. Assume the result g is nonnegative and injective (thus the root remains the only zero). Define the finite Laurent polynomial

    P(z)=Σ_{uv crossing U, u∈U} z^(f(v)−f(u)) − Σ_{u∈U} z^(−f(u)).

The translated labeling is consistent if and only if P(z)=z^t P(z^−1).

**Argument.** Represent an unsigned magnitude d by z^d+z^−d. Subtract the vertex spectrum (except root) from the edge spectrum. The old defect polynomial vanishes. Only boundary edges and moved vertices change; their new-minus-old contribution is (z^−t−1)P(z)+(z^t−1)P(z^−1), which factors into (z^−t−1)(P(z)−z^tP(z^−1)). The integer Laurent polynomial ring is an integral domain and the first factor is nonzero. Positive-power coefficients encode the multisets exactly. This proves equivalence. If P≠0, the extreme exponents determine at most one possible t, namely their sum. P=0 permits every admissible translation.

A negative coefficient of P can occur only at an exponent −f(u); reflection about t/2 would require a negative coefficient at t+f(u)>0, impossible. Hence a successful move has |∂U|≥|U| by evaluating the nonnegative P at z=1. In particular a pendant subtree of more than one vertex cannot be translated as a whole under this contract. The criterion provides no guarantee of a globally descending move.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
