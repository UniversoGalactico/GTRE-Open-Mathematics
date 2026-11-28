# OM-0008 — bounded deterministic construction checks

**State: FINITE_EVIDENCE.** No general GTC conclusion follows.

Run `python -m experiments.reproduce --max-order 13` using only Python's standard library. The run enumerates 20,299 rooted nonisomorphic trees of orders 1–13 using canonical recursively sorted child encodings. For these cases it checks cubic consistency, the witness cycle bound, the label range, the root-reserve construction and the parity condition. It also checks 3,081 divisor-quota construction cases over orders 3–80 and 42 seeded random or structured examples of larger orders. The defect-one obstruction is reproduced by an exhaustive graph traversal of reachable states.

Counts by order: 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486. These counts are cross-checks on generator coverage, not external certification. See [reproduction program](../../experiments/reproduce.py) for exact domains and assertions. Timings depend on hardware. No proof assistant or human academic reviewer was involved.

## RC2 structured stress checks

`python -m experiments.cubic_stress` independently checks the consistency, label bound and incoming-edge cycle certificate on 120 deterministic cases: paths, stars, binary and ternary trees, brooms, combs, heavy-path/fan mixtures and Prüfer-generated trees at orders 128, 512, 2048 and 8192, using three prescribed roots per case. The release run checked 326,400 vertex labels. It is finite stress evidence, not a new universal proof.
