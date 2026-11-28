# OM-0022 — Small two-port quota census

**State: FINITE_EVIDENCE.**

Run `python -m experiments.two_port_checks`. For each N from 3 through 8, take every unordered pair of distinct ports, every subset of other labels as holes, and every equally sized subset of positive differences as requested colors. The oracle enumerates every binary choice of ports per hole, rejects repeated differences, and records all feasible quotas by color set. The peeling algorithm agrees on all 60,059 instances, of which 8,395 are feasible and 1,055 feasible spectra are not full integer intervals. This is an exhaustive check of the bounded domain, not an independent proof of the general theorem or a universal tree-extension selection.
