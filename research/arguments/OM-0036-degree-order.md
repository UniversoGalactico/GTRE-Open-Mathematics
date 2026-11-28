# OM-0036 — A degree sequence admits a uniquely forced rainbow caterpillar

**State:** PROOF_PENDING_REVIEW. Historical source: M22 AG04 T11. New AI-assisted exposition; no literature priority or independent human review claimed.

Given n≥2 positive integer degrees summing to 2(n−1), there is an ordering of these degrees on labels 0,...,n−1 for which exactly one simple graph realizes the ordered degrees with each difference 1,...,n−1 occurring once. That graph is a caterpillar tree.

**Construction and proof.** For n=2 the edge suffices. Otherwise arrange the vertices with degree ≥2 as a list of hubs. Place a leaf at one extreme and the first hub at the other, joining them with the longest edge. Retire the leaf, reducing the hub's residual degree by one. At each step the active interval has a hub at one endpoint. If a later hub remains and the current residual degree exceeds one, place and consume a leaf at the opposite endpoint. If a later hub remains and residual degree is one, place the next hub at the opposite endpoint, join it, and retire the old hub. When no later hub remains, fill the opposite endpoints with leaves until all degrees are used. The degree sum ensures exactly 2+Σ_h(deg(h)−2) leaves, matching consumption. Each step uses the longest remaining difference and retires a saturated endpoint. The internal hubs form a path, so the output is a tree. For uniqueness under this particular ordered degree assignment, the longest difference is forced to connect both extremes; each saturated vertex cannot occur in further edges. Inductively the next largest difference is forced between the extremes of the remaining interval. The entire edge set is forced.

Classical caterpillar grace is not claimed new. The ordering may differ from a given tree's labels; the result cannot be transferred to arbitrary topology with the same degrees.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
