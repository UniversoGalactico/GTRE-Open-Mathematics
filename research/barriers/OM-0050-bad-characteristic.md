# OM-0050 — Bad characteristic can give a false cyclotomic certificate

**State:** `REFUTED`.

A version of OM-0049 without the condition p∤n is false. Use n=6 with edges `(1,0),(1,2),(0,4),(2,3),(4,5)` and labels `(0,1,5,2,4,3)`. The weights are `(1,4,4,3,1)`, not 1,…,5. The polynomial is F=1+2X+X³+2X⁴. In characteristic 2 it becomes 1+X³=(X+1)(X²+X+1). The factors Φ₂, Φ₃ and Φ₆ all divide it modulo 2, since the latter two have the same reduction. Thus a naive divisibility check accepts a nongraceful bijection.

Use the coprime-characteristic contract or check the weights directly. No assertion is made about the absence of a different graceful labeling of this tree.

## Provenance and reproduction

M10 AG06 §3. No claim of bibliographic priority. This status is limited to the exact contract above.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
