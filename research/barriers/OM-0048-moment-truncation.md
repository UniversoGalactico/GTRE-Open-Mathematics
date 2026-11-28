# OM-0048 — Two moment equalities allow defect three at arbitrary order

**State:** `REFUTED`.

The assertion that matching the first two weight moments implies grace, even for arbitrarily large trees, is false.

Use the eight-vertex path in consecutive vertex order and labels `(1,7,2,6,0,5,4,3)`. Its weights are `(6,5,4,6,5,1,1)`. Missing weights {2,3,7} and extra weights {1,5,6} have equal sums (12) and square sums (62); their cubic sums differ. Defect equals 3. For every integer t≥0 attach t new leaves to vertex 4 (label zero) and label them 8,…,7+t. Their weights are exactly the newly required weights, leaving both discrepancies and defect unchanged.

The example is a bad labeling, not a nongraceful tree. Combined with OM-0047 it shows sharpness of the moment gap for r=2.

## Provenance and reproduction

M07 AG03 §3. No claim of bibliographic priority. This status is limited to the exact contract above.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
