# OM-0059 — Constructive forest witness checks

**State:** `FINITE_EVIDENCE`.

Run `python -m experiments.forest_constructor` to reproduce a bounded comparison of the subset oracle, the strict Hall matching oracle and the new constructor from OM-0058. Exact binary domains are all capacity tables for (n,types)=(3,2) and (4,1), with all admissible individual demands. The experiment also uses 1,200 seeded small binary tables and 400 seeded small multicapacity tables, compared to a literal forest oracle (edge-count impossibility is checked directly when applicable). For larger generated forests at orders 10,20,40,80, capacity tables are formed from an existing forest plus surplus counts, including large integers; the new constructor must return a certificate accepted by the literal checker. Impossible total demands are tested separately.

Observed counters from the release test: 17,528 exact binary cases (14,230 feasible), 1,600 seeded small cases, 48 generated feasible and 48 generated infeasible cases, and 1,336 reconstructed forest edges in the large feasible domain. The initial wider brute-force attempt was bounded by a runtime limit and not counted; the final script has explicit smaller brute-force domains.

Counts are finite tests, not unique scientific discoveries. The matching oracle checks port support, not prescribed topology. No universal graceful-labeling conclusion follows.
