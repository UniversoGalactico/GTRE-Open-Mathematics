# OM-0034 — Graceful corona by parity doubling

**State:** PROOF_PENDING_REVIEW. Historical source: M03 AG06 T5. New AI-assisted exposition; no literature priority or independent human review claimed.

Given a graceful tree on n≥1 vertices with labels f, attach one new leaf v′ to each vertex v. Set F(v)=2f(v) and F(v′)=2n−1−2f(v). The old labels are all even, the new labels all odd. Old differences are exactly the even positive differences up to 2n−2. New differences |4i−(2n−1)|, i=0,...,n−1, are positive odds no larger than 2n−1. Equality for two distinct i would force 4(i+j)=2(2n−1), impossible modulo four. Thus they exhaust the n odd differences, proving grace.

The new cut profile is b_F(k)=min(k,2n−k)+b_f(ceil(k/2)) with b_f(n)=0. Each leaf pair connects positions on opposite sides of the middle cut, so the leaf matching contributes the triangular term; even old labels yield the second term. The result changes topology and assumes the original tree already has grace. It does not solve the arbitrary-tree problem.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
