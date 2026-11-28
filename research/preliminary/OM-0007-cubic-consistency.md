# OM-0007 — Cubic-range consistent labels with prescribed root

**State:** PROOF_PENDING_REVIEW. Source: M28-II C1. The proof below is a condensed reconstruction of the historical argument, internally examined by AI. A fresh implementation and finite verification are provided. No formal proof, human academic peer review, or novelty claim. Consistent labelings and qualitative eventual leaf extension have earlier antecedents (bibliography).

**Contract.** For every finite rooted tree H with n vertices, there exists a consistent labeling x (definition in OM-0006) with max x≤160(4n+1)n². In addition, the permutation mapping each nonroot vertex label to the difference of its incoming edge has cycles of length at most four. This is not a graceful labeling unless the labels occupy the interval 0,…,n−1. The construction uses only the original edges. The singleton is trivial.

## 1. Local blocks and heavy paths

For a positive already assigned head label P, choose t>0 and the following new labels. The new edge differences are a permutation of the new labels:

- One child: P/2 (requires even P).
- Two sibling children: t,P−t.
- A three-edge path from the head: t,P−t,P−2t, in path order.
- A path of three edges from the head through a,b,c, with a fourth edge from a to d: assign a=t,d=P−t,b=P−2t,c=P−3t. The weights on head–a,a–d,a–b,b–c are x(d),x(b),x(c),x(a).
- A root child can receive any positive label t, since the root has label zero.

Require all new labels positive. The identities follow directly by subtraction. They do not themselves guarantee global injectivity.

Let S(v) be subtree size. At each internal vertex choose a child h(v) of maximum subtree size (the heavy child); the remaining children are light, and each light child has at most (S(v)−1)/2 vertices in its subtree. Partition the nonroot vertices into maximal heavy paths starting at root children and light children. From the head of each path, group successive sets of three heavy edges into blocks; the final suffix has at most two heavy edges. If the first interior vertex a of a triple has light children, incorporate its largest such child d into the four-edge fan. Pair the remaining light edges at each vertex, with one half-child if their number is odd. For each of the last at most two heavy edges, pair the heavy child with a light child if the number of remaining light children is odd, otherwise use a half-child on that heavy edge. At the root use separate children. Each edge belongs to exactly one block. No nonroot vertex has more than one half-child.

Dependencies go from a block head to its primary outputs, and from a parent to its half-child. They all point to proper descendants. For each nonroot vertex v define R(v) as the maximum number of half-steps along any dependency path beginning at v. In a reverse-depth recurrence, a half-child contributes R(child)+1 and a primary output contributes R(output), taking the maximum with zero. Light half-steps reduce subtree size by at least a factor of two. A heavy half-step occurs only near the end of a maximal heavy path: its destination is either a leaf or a vertex all of whose children are leaves, by maximality of the heavy child. There are then at most two total heavy half-steps along a dependency path, and all other half-steps are light. Hence 2^R(v)≤4S(v). Require each assigned label to be divisible by 2^R(v). For a block with outputs U, write D(U)=2^max R(u) over u∈U. Divisibility of the head by D(U) follows from the recurrence; choose t divisible by D(U). For a half-child, the extra factor of two is already guaranteed.

## 2. Capacities

Set B=4n+1 and C=8B. Process heavy paths in an order that processes each light subtree first. Let d(v) be the special light child incorporated into a fan (if any), and define

A(v)=C·2^R(v)+2∑ F(u), where the sum ranges over light children except d(v).

The F-values are required only at heavy-path heads, block heads and final suffix positions. At the last vertex of a path set F(v)=A(v)=C. For a final heavy edge v→h set F(v)=A(v)+2F(h). For a triple v→a→b→c (with optional d at a), let k=2 for the triple and k=3 for the fan, and use

F(v)=A(v)+k[A(a)+C D(U)]+A(b)+F(c)+F(d),

omitting F(d) if absent. Interior vertices a,b need A, not F. All F-values dominate A at their vertex.

Use a parameter t in [F(u),F(u)+C D(U)] for a root child u or the first child u in a pair. For a pair, C D(U)≤max(F(u),F(w)), and the head capacity dominates 2(F(u)+F(w)); thus P−t≥F(w). This applies also when one child is the last heavy child, using the suffix recurrence. Half-children have enough capacity because the parent includes twice the relevant F. For a triple/fan choose t in [A(a),A(a)+C D(U)]. The F(v) recurrence ensures t≥A(a), P−jt positive and at least the required capacities A(b), F(c), F(d) for the other outputs. In particular P>kt. These inequalities hold throughout the respective interval, not just for a particular selected t. Therefore positivity, divisibility and capacity are compatible with a whole arithmetic progression of candidate parameters.

## 3. Avoiding collisions

When a block with a free parameter is processed, assign its primary outputs and every consecutive half-child descendant at once. At most four half-chains are created. Every label in this group is one of t/2^j or (P−a t)/2^j with a∈{1,2,3}; all are positive and integral. Let D(U)=2^q. Choose e among q,q+1,q+2 so that ν₂(P) is neither e nor e+1 (at the root, e=q). There is always such a choice. Restrict t to integers of valuation e, an arithmetic progression of step ≤8D(U). Its intersection with the capacity interval of length C D(U) has at least B candidates. The valuation of P−at is the minimum of the unequal valuations ν₂(P) and e+ν₂(a); each half-step decreases the valuation by one. Thus the valuations of all newly assigned labels are known before selecting t, and distinct within a chain.

For each old label there is at most one potentially equal label in each new chain, and each equality forbids at most one t because its slope is nonzero. For pairs of new chains, each label can match at most one label in another chain by valuation. Two distinct chains cannot give identical affine functions: t/2^j has positive slope, the others have negative slopes; for two negative forms equality of constant terms forces the same denominator, and their primary coefficients differ. Hence each possible collision forbids at most one t. With U_old prior labels and g new ones, the total is at most 4U_old+3g/2<4n+1, since U_old+g≤n. There is an admissible parameter. Continue until every vertex has a label. Local identities and disjoint block ownership imply exact global consistency; all permutation cycles lie inside blocks and have length ≤4.

## 4. Quantitative bound

Define a weighted potential W(v)=S(v)+W(h(v))+∑ c(v,u)W(u), with terms absent for nonexistent children. Heavy coefficients are 1. Ordinary light coefficients are 2; at the first interior vertex of a fan, the incorporated largest light child has coefficient 1 and the others 6. Inductively W(v)≤S(v)². Write H for the heavy subtree size and L₁≥L₂≥… for light subtree sizes. All L_i≤H. In expanding (H+∑L_i)², the incremental terms from the light subtrees are at least 3L₁², 5L₂², and 7L_i² for i≥3. In the ordinary case these dominate 2∑L_i²; in the fan case 3L₁²+5L₂²≥L₁²+6L₂² and later terms dominate 6L_i². The heavy term H² is also covered. Thus the weighted sum of children's squared sizes is ≤(S(v)−1)², and adding S(v) preserves the bound (including leaves).

Expand the F recurrence along a heavy path. Since 2^R(v)≤4S(v) and D(U)≤4S(v) for a block headed at v, the base terms of a triple/fan are bounded by 16C S(v)+12C S(a)+4C S(b); coefficients on light-subtree F terms are at most the defined weights. The suffix can double A at the penultimate vertex, but all of its children are leaves with F=C, so 2A≤12C S there; the terminal leaf contribution is at most 4C. Consequently each path-head recurrence is bounded by 16C times the sum of its path subtree sizes plus weighted F-values of light-path heads. Induction on light-path dependencies gives F(v)≤16C W(v)≤16C S(v)² for each head. Every nonroot label in a block is below its head (except root-child blocks); thus the global maximum is a root-child label. It is at most max(F(u)+C2^R(u))≤16Cn²+4Cn≤20Cn²=160(4n+1)n².

The implementation enumerates admissible parameters using exact integers; the argument bounds the number of candidates by O(n) per group and each label is assigned in one group. Checking candidate group values against a set yields O(n²) candidate-label checks, ignoring bit-level costs and ordinary tree setup. Numbers in the bound have O(log n) bits. The reference code is a clear baseline rather than a tuned large-tree solver.

## 5. Consequences and boundary

By OM-0006, appending sufficiently many root leaves yields a graceful extension. In an original target tree, one may remove actual leaves at a selected root and apply the construction to the core; it suffices that the target's edge count cover the constructed maximum. This does not establish that enough leaves exist in every original tree. Polynomial range does not imply linear range, and even an O(n) range need not use exactly n consecutive labels. No GTC proof is claimed.

Reproduce `algorithms/cubic.py` via unit tests and `python -m experiments.reproduce`. The finite verifier independently checks the exact tree, root, injectivity, difference multiset, range, and cycle lengths. Review priority: check the heavy-path partition, suffix capacity inequalities, candidate exclusion bound and weighted-potential inequality in a separate formal/human review.
