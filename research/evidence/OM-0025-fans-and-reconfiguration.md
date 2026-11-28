# OM-0025 — Finite reconfiguration and multifan checks

**State: FINITE_EVIDENCE.**

`python -m experiments.three_port_checks` enumerates all 29,520 port-choice vectors over the eight fixed-core instances k=2,...,9; each has exactly two graceful completions. It separately checks the rank-compressed graceful core and the Hamming distance of the two valid choices.

`python -m experiments.multifan_checks` generates all fixed graceful label-coordinate tree graphs of orders 1–6 by selecting one edge per old difference and testing the tree condition (60 seeds). For each, every nonempty subset of count-balanced gaps is tested with all sizes 1 or 2 per fan; 7,926 expansions, of which 4,218 graceful and 3,708 nongraceful. No mismatch with the moment criterion was found. Neither experiment establishes GTC or the existence of suitable cuts universally.
