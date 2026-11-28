# OM-0040 — Fixed-order compression can require exponential range

**State:** REFUTED. Source: M17 T-M17.2–3. No claim of priority or independent human review.

The claim that every consistent labeling can be compressed to a polynomial range while preserving its vertex order is false. Let a path have m=n−1 edges and root at its first endpoint. Assign 0,2^(m−1),2^(m−2),...,1 along the path. Its edge differences are exactly its positive labels.

More generally, any consistent labeling on this path with strictly decreasing positive labels x_m>x_(m−1)>...>x_1 in path order must have x_j=2^(j−1)x_1. The root edge already contributes the largest label. The gap x_2−x_1 is positive and smaller than x_2, so it must equal x_1. For every j≥3, the gap x_j−x_(j−1) must be a label smaller than x_j, but x_1,...,x_(j−2) have already appeared as earlier gaps. Thus it equals x_(j−1). Induction gives the formula and maximum at least 2^(m−1).

In contrast, a graceful endpoint-zero labeling of a path is 0,m,1,m−1,2,m−2,..., forced by successively realizing the largest unused difference between the last used vertex and an unused label. The obstruction concerns *preserving a chosen order*, not path grace or GTC. The historical manuscript also studies bounded numbers of order exceptions and more elaborate upper bounds; those are not promoted here.
