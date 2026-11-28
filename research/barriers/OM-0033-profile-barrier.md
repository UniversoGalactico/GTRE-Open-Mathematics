# OM-0033 — A graceful component has no unimodal cut profile

**State:** REFUTED. Historical source: M03 AG06 T3. New AI-assisted exposition; no literature priority or independent human review claimed.

The universal claim that any graceful labeling can reach a unimodal cut profile through transpositions that preserve grace at every step is false. On vertices 0,...,4 take edges (1,0),(1,2),(0,3),(0,4), and start with f=(0,4,2,1,3). Its profile is (3,2,3,2), not unimodal. Exhaustively enumerate all 120 bijections and connect graceful ones differing by one transposition. The start component consists of exactly four states: f, (0,4,2,3,1), (4,0,2,1,3), (4,0,2,3,1). All four fail unimodality. In contrast (0,2,1,3,4) is graceful and has profile (3,4,2,1).

This is a finite graph-reachability certificate. It refutes the strategy, not existence of a unimodal graceful labeling of every tree (which is a distinct open obligation here).

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
