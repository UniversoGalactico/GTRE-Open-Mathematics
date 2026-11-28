# OM-0052 — Two-edge switches cannot preserve grace at fixed labels

**State:** `REFUTED`.

The claim that a nontrivial reconnection of two disjoint edges can preserve a graceful labeling with all labels fixed is false.

Sort the four endpoint labels. Let their consecutive gaps be positive A,B,C. The three possible endpoint matchings have length multisets {A,C}, {A+B,B+C}, {A+B+C,B}. The first total is smaller than either other total. The second minimum exceeds B, the third minimum. No two multisets coincide. When all other edges of a graceful tree remain unchanged, the replaced edges must preserve the removed weight multiset, which is impossible.

This does not prohibit switches through defective states or changes of labels. Three-edge fixed-label moves can preserve grace: use edges `(0,2),(1,5),(3,4),(1,4),(0,5)` and replace the first three by `(0,4),(1,2),(3,5)`. Both six-vertex trees have identity labels and weights 1,…,5. This only exhibits one feasible larger move, not connectivity of the graceful fiber.

## Provenance and reproduction

M10 AG02 §§2–3. No claim of bibliographic priority. This status is limited to the exact contract above.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
