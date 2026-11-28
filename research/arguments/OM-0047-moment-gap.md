# OM-0047 — Moment agreement excludes small nonzero defect

**State:** `PROOF_PENDING_REVIEW`.

For a bijective labeling of an n-vertex tree define defect δ as n−1 minus the number of distinct weights. Compare its first r positive integer power sums with those of 1,…,n−1, where r≥1. If they agree, then either δ=0 or δ≥r+1.

Remove one occurrence of every present weight from both the observed and target multisets. The residual target multiset A consists of missing weights, and the residual observed multiset B consists of extra copies. Both have δ elements and disjoint supports. If 1≤δ≤r, their first δ power sums agree. Newton's identities determine, recursively from these sums in characteristic zero, the elementary symmetric functions up to degree δ, starting with e₀=1. The monic polynomials with roots A and B consequently have identical coefficients. Their root multisets must agree, contradicting disjoint nonempty supports.

The theorem requires the same labeling to satisfy all moment equalities and the defect bound. Separately finding an optimal-defect labeling and a correct-moment labeling is insufficient.

## Provenance and reproduction

M07 AG03 §§1–2. No claim of bibliographic priority. The written argument awaits independent academic review.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
