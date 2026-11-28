# OM-0055 — Strong grace and contraction of a perfect matching

**State:** `PROOF_PENDING_REVIEW`.

Let T have order 2m and perfect matching M; it is unique since the symmetric difference of two distinct perfect matchings would contain an alternating cycle. Contract M to the m-vertex tree Q. A strong graceful labeling of T has complementary labels on every matching edge, i.e. sum 2m−1.

For a graceful labeling g of Q, assign a bit p to each vertex of T such that the bit changes along matching edges and stays the same along all other tree edges. There are exactly two such assignments, one for each starting bit. Set L=2m−1, and label v by 2g(q(v)) if p(v)=0, or L−2g(q(v)) if p(v)=1. Each contracted pair uses one even and one odd label, with no repeats. The matching weights |4j−L| for j=0,…,m−1 are distinct odd integers (opposite-sign equality for unequal j would require 2(j+j′)=L). The other weights are the doubled graceful weights of Q. Thus the labeling is strong graceful.

Conversely, take the even member of every complementary pair and halve it to define g. Off-matching weights are even because the odd weights are already occupied by the m complementary edges. Their halves give all weights of Q. The recovered parity assignment is one of the two global choices. Thus the number of strong graceful labelings of named T equals twice the number of graceful labelings of named Q.

If a graceful labeling has odd weights on all M edges then it is strong: weight L forces the pair {0,L}; after removing those endpoints the largest remaining odd weight L−2 forces the next extreme pair, and induction finishes. Every Q is the matching contraction of its corona. Universal strong grace on perfect-matching trees is therefore equivalent to GTC, not a proof of it. The classical equivalence is credited to Broersma and Hoede (1999), not GTRE.

## Provenance and reproduction

M12 AG04 §1 (classical Broersma–Hoede equivalence and counting refinement). No claim of bibliographic priority. The written argument awaits independent academic review.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
