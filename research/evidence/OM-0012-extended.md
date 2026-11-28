# OM-0012 — Differential finite validation of three constructions

**State: FINITE_EVIDENCE.** Run `python -m experiments.extended_checks`. It performs independent exact brute-force comparisons, not a proof of GTC.

- OM-0009: 17,528 binary-capacity demand cases with n=3, two types or n=4, one type; 14,230 feasible. A further 389 accepted seeded cases of capacities 0–2 (seed 20261128; only feasible total edge counts retained) agree with literal forest search. Each positive answer has a checked witness.
- OM-0010: all 60 graceful identity-labeled edge sets among labeled trees of orders 1–6; 4,304 pairs of cut and batch size from 1 to 2n, of which 4,228 permit a completion. Each positive output verifies old edges and labels, parent side, and exact gracefulness.
- OM-0011: 3,279 class assignment pairs with up to three classes and orders 1–7 (first assignment canonical up to renaming labels). Enumerating all involutions at each order (351 across orders) gives counts and feasibility; independently compare the formula and verify constructed involution witnesses.

The domains do not exhaust arbitrary port counts, larger trees, or larger class assignments. The code includes all exact bounds and assertions. Results are not formal or human peer-reviewed certificates.
