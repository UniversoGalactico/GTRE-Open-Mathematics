# OM-0056 — A balanced cut with two connected matched quotients

**State:** `PROOF_PENDING_REVIEW`.

Every tree of order n has a split into sets A,B of sizes ceil(n/2), floor(n/2), respectively, with exactly floor(n/2) cross edges E1; write E0 for the remaining edges. There is a cross-matching M, not necessarily contained in the tree, covering all of B and leaving at most one unmatched vertex of A, such that both augmented graphs (V,E0+M) and (V,E1+M) are connected. Parallel edges must be counted separately. Equivalently the two graphs after contracting M are connected, the first a tree and the second a tree or a connected unicyclic multigraph according to odd/even order.

For n=1 use A containing the lone vertex; for n=2 split the endpoints and match them. For larger n root the tree and find a deepest leaf. If it has a sibling, remove two sibling leaves u,v with parent p. Otherwise its parent u has degree two and the terminal pair u,v forms a path p−u−v; remove that pair. The remaining graph is a nonempty tree. Apply induction and give u the color of p and v the opposite color. One edge of each type is added, and one vertex of each color.

For siblings, match u with v. Both augmented graphs attach the new pair to p via one of their new tree edges. For a terminal path, if p is unmatched, match p with v and leave u unmatched. If p was matched to b, replace that matching edge by p−v and u−b. In E0+M the old p−b connection becomes p−u−b, with v attached at p. In E1+M it becomes p−v−u−b. If p was unmatched, the corresponding two-edge paths simply attach to p. All vertices remain connected; any coincident tree edge retains its separate copy. Matching size, color counts and cross-edge count are preserved as required.

This is a structural existence statement without a graceful seed. It does not make the two quotient labelings compatible or guarantee simultaneous arithmetic lifting. In particular it does not resolve UPAQ, RAD1, or GTC.

## Provenance and reproduction

M16 AG03 §§1–2. No claim of bibliographic priority. The written argument awaits independent academic review.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
