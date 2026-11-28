# OM-0032 — Adjacent graceful swaps preserve the entire cut profile

**State:** PROOF_PENDING_REVIEW. Historical source: M03 AG06 T1–T2. New AI-assisted exposition; no literature priority or independent human review claimed.

For a bijection f on any simple graph with n vertices, let b_f(k) count edges crossing between labels <k and ≥k, for 1≤k<n. Each edge of difference d crosses exactly d cuts, hence Σ_k b_f(k)=Σ_e d_e. If labels i<j at vertices x,y are swapped, only cuts i+1,...,j can change. Within that range put A={v:f(v)<k} minus x. The change is

    deg(y)−deg(x)−2(|N(y)∩A|−|N(x)∩A|).

Indeed adding a vertex to a set changes its boundary by the vertex degree minus twice its neighbors inside the set. For adjacent labels j=i+1, just one cut can change; if the swap preserves the difference multiset, the area is unchanged, forcing that cut to remain unchanged too. Therefore any sequence of graceful adjacent-label swaps preserves the complete profile, not merely its area.

This prohibits strict improvement of profile unimodality by such swaps alone; it is not a prohibition on nonadjacent swaps or more general repairs.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
