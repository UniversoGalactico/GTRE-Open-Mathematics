# OM-0003 — Cut rigidity for complementary ports on a fixed tree

**State:** PROOF_PENDING_REVIEW. Source: M28-AG05-0001. Internal AI reconstruction; no claim of novelty or human peer review.

Let T be a fixed finite tree, and let C be a finite set of port types. Each vertex v has prescribed nonnegative integral counts a(v,t), b(v,t) of positive and negative ports of type t. Total ports at v equal its degree. Every port must be used once, and every edge must use one positive and one negative port of the same type at its endpoints. All pairings of complementary ports of the same type are assumed allowed; no additional numerical labeling constraint is imposed.

Root T at any r. For every v≠r let S_v denote its rooted descendant subtree and define the vector D_v(t)=∑_{u∈S_v}(a(u,t)−b(u,t)).

**Criterion.** A solution exists if and only if all three tests pass:

1. The total signed balance in the entire tree is zero for every type.
2. Every D_v is a coordinate unit vector or its negative. This forces the type and sign of the sole edge crossing the subtree cut: + means positive at the child endpoint, − means negative at the child endpoint.
3. The forced edge signs and types give exactly the prescribed counts at every vertex.

Necessity: on summing balances in a subtree, each interior edge cancels its positive and negative ends. The sole edge leaving the subtree contributes a signed coordinate unit. On the whole tree every edge cancels. Counts must match by definition. Sufficiency: assign the type and orientation of each edge from its unique child-subtree vector, then at each vertex biject its incident endpoints of each forced sign/type with its available ports. The third condition gives the needed bijections. This constructs a solution on precisely T. Edge types and orientations are forced, but distinguishable ports of the same sign and type may be permuted. The direct algorithm uses O(|V||C|) arithmetic operations for the vectors, plus output.

**Sign-pure corollary.** If a(v,t)b(v,t)=0 for every vertex/type, test 3 follows from 1, 2 and degree equality. Subtracting the child-subtree balances from the balance at a parent gives the prescribed divergence in each type, including the root by global balance. Forced unsigned degree at a vertex equals its degree, and is at least the sum of absolute divergences. Under sign purity the latter is the prescribed unsigned degree, hence equality in every coordinate and no cancellation.

## Explicit obstruction without sign purity

On path 0–1–2–3–4 use types s,t. Port sets at the vertices: 0:+s; 1:+t,−t; 2:−s,+t; 3:+s,−s; 4:−t. Total balances are zero, degrees match, and each cut has unit balance. The forced edge types along the path are s,s,t,t, violating local counts at vertices 1 and 3. Thus the incidence condition is essential in general. A different topology can realize these ports (edges with positive endpoints first: (0,3,s),(3,2,s),(2,1,t),(1,4,t)). This refutes an unjustified simplification on fixed topology, not GTC.

Reproduce with `verifiers/ports.py`; tests check the obstruction and positive examples. Arithmetic constraints on actual labels remain an independent problem.
