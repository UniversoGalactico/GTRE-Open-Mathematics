# OM-0009 — Forest saturation with unused complementary ports

**State:** PROOF_PENDING_REVIEW. Source: M27 AG05, T1 and its audit of M26 forest saturation. New exposition and independent Python check. No claim of mathematical priority.

Let V be a finite vertex set; each vertex has nonnegative integer counts a(v,t) and b(v,t) of two opposite signs of type t. A valid edge matches distinct vertices' opposite ports of the same type. No port is used twice, and the resulting edges form a forest (no loops or parallel edges). Given required counts s(t) with 0≤s(t)≤min(sum a, sum b), write S(t) for vertices with at least one port of type t, and for active type subsets J let S(J) be their union and s(J) the sum of their demands. A forest with exactly these counts exists if and only if

`|S(J)| ≥ s(J)+1` for every nonempty subset J of types with positive demand.

This concerns **free topology** and fully interchangeable opposite ports of the same type, not fixed edges or additional numerical constraints. Necessity follows by considering the subforest of edges of types in J.

## Balanced case

Suppose each sign has precisely m(t)=s(t) ports. For nonempty vertex subsets U, let d(t,U) count all ports of type t in U. Define L(U)=sum_t max(0,d(t,U)−m(t)). The support condition is equivalent to L(U)≤|U|−1. Indeed, L(U) is the maximum over J of sum_{t in J} d(t,U)−m(J); the maximum of sum_{t in J} d(t,U)−|U| over nonempty U is 2m(J)−|S(J)| for nonempty active J (attained at S(J)). The empty J causes no violation.

Induct on total m. Zero is trivial. There are at least m+1 occupied vertices but only 2m ports, so some occupied vertex v has exactly one port, of type t. Reverse signs for t if needed so this port is positive. We will pair it to a negative port at w and remove v and the matched port. It suffices to preserve the L inequalities for all nonempty U not containing v.

Call U tight if L(U)=|U|−1, and heavy if d(t,U)≥m(t). Two heavy sets not containing v intersect: disjointness would require at least 2m(t) ports outside v, impossible. L is supermodular: each summand is the positive part of a modular count minus a constant. For intersecting tight sets, the bounds on their union/intersection force equality in supermodularity, and both are tight. Moreover if both are heavy, their intersection must be heavy. Otherwise the t summand has strict supermodularity slack, since d(t,U∪W)=d(t,U)+d(t,W)−d(t,U∩W). Thus the intersection I of all heavy tight sets is itself heavy and tight whenever the family is nonempty. It contains a negative t port because only m(t)−1 positive ports remain outside v.

Choose w in I with a negative t port; if the family is empty, choose any negative port. Upon removing the two matched ports the t term increases only for heavy sets U that do not contain w, and by at most one. Every tight heavy U contains w by construction, while all nontight U have at least one unit of slack. So the inequalities survive. Induction pairs all remaining ports into a forest on V without v; append the edge v–w to add a leaf and keep a forest. This proves the balanced case, including isolated vertices.

## Reducing surplus capacities

Ignore zero-demand types. Repeatedly remove one surplus port of a selected sign of a type t until each sign count equals s(t), preserving the support condition. Let F(J)=|S(J)|−s(J). It is submodular (union cardinality is submodular). All nonempty active J satisfy F(J)≥1. Tight type sets F(J)=1 containing t have a nonempty intersection; their intersection and union remain tight. If no tight set contains t, every single surplus port is safe to remove.

Otherwise let I be the intersection of all tight sets containing t. A dangerous deletion must remove the last type-t port at a vertex outside the other types' support in some tight J. Hence every dangerous port is alone in type t at its vertex, and lies in C=S(I)\\S(I without t). If I has other types, the inequalities give |C|≤s(t), so the ≥s(t)+1 surplus-sign ports cannot all be dangerous. If I={t}, |C|=s(t)+1; if all surplus-sign ports were dangerous they would occupy all vertices in S(t), alone in type t, contradicting existence of at least s(t) ports of the opposite sign. Some safe deletion always exists. Repeating reaches the balanced case, which establishes sufficiency.

The initial implementation provides a transparent subset oracle plus independent small-case brute search. The newer [strict Hall constructor](OM-0058-strict-hall-constructor.md) avoids subset enumeration and generates forest witnesses. Neither is a proof for prescribed tree topology. See also [OM-0003](OM-0003-fixed-topology-ports.md).
