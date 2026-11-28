# OM-0049 — Cyclotomic characterization of a given labeling

**State:** `PROOF_PENDING_REVIEW`.

Let m_j count the weights j of a bijective labeling on an n-vertex tree. Put F(X)=1+Σ_{j=1}^{n−1} m_j X^j and C_n(X)=1+X+⋯+X^{n−1}. The labeling is graceful exactly when each cyclotomic polynomial Φ_d with d|n, d>1 divides F over the integers. The same condition over a prime field F_p works if p does not divide n.

Over Q, the factors of C_n are the distinct Φ_d for those divisors. Divisibility by all implies divisibility by their product. Since deg F≤n−1 and F(0)=1, the quotient must equal 1. Over F_p with p∤n, X^n−1 is squarefree by its derivative; the reduced factors are therefore mutually coprime, and the identical degree/constant-term argument applies. In that case each m_j≡1 mod p; nonnegativity and their total n−1 force every m_j=1. The n=1 case has no conditions.

Neither the polynomial identity nor the modular certificate makes finding the original labeling automatic. The vertex bijection is a separate hypothesis. A single primitive root is not sufficient at general composite n.

## Provenance and reproduction

M10 AG06 §§1–3. No claim of bibliographic priority. The written argument awaits independent academic review.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
