# OM-0013 — Consecutive folded projections and moment reconstruction

**State:** PROOF_PENDING_REVIEW. Source: M27 AG09, T1–T6. The historical source reports partial Lean formalization; that has not been replayed here and is not a certificate of this entire statement. No priority claim.

For an integer p≥2, define F_p(d)=min(d mod p, p−(d mod p)). For an integer residual histogram v=(v_1,…,v_m), define its folded projection as the sums of v_d over each equal F_p(d). A graceful labeling has v=0 when v_d is observed multiplicity minus one. Exact projections modulo q and q+1 mean both vectors of sums are zero.

## 1. Integral cycle basis

Take a bipartite multigraph with vertices A_0,…,A_floor(q/2) and B_0,…,B_floor((q+1)/2), with an edge indexed by d=1,…,m from A_Fq(d) to B_F(q+1)(d). The simultaneous projection constraints say precisely that the oriented incidence map annihilates v (multiply the B equations by −1).

For m=q+1 this graph is a spanning tree. Put a=floor(q/2), b=floor((q+1)/2). The edges d=1,…,a join A_d to B_d; the edges d=q+1−j for j=1,…,b join A_(j−1) to B_j. These q edges form a path covering every vertex except B_0. The remaining edge d=q+1 joins A_1 to B_0. Consequently the simultaneous projections are injective for m≤q+1 (a subforest has no nonzero circulation). For m>q+1 each extra edge determines a unique fundamental cycle with this tree. Giving that edge coefficient +1 and alternating signs on the tree path yields an integral kernel vector. Eliminate all extra coordinates with these vectors; the remaining circulation on the tree is zero. The extra coordinates also prove independence. This is an integer basis, not merely a rational rank calculation.

## 2. Explicit kernel for a short extension

If q≥4, 2≤k≤floor(q/2), and m=q+k, the extra edges q+j (2≤j≤k) join A_j to B_(j−1). Their tree paths use edges j, q+1−j and j−1. With e_d the coordinate unit vector, the exact normal form is

`v = sum_(j=2..k) alpha_j (e_(q+j)+e_(q+1−j)−e_j−e_(j−1))`.

The alpha_j are uniquely the extra coordinates v_(q+j). The high and middle coordinate ranges are disjoint from each other and from the low range because 2k≤q. With alpha_1=alpha_(k+1)=0, nonnegativity of the histogram 1+v is equivalent to alpha_j≥−1 and alpha_i+alpha_(i+1)≤1. For a simple graph with distinct labels 0,…,m, additionally alpha_k≤0, since only one edge can have difference m. These are necessary arithmetic constraints, not a claim of graph realizability.

The count of missing differences is at most 2(k−1): each negative alpha is −1 and gives two missing differences in the middle/high ranges. Each missing low difference requires a pair of consecutive alpha summing to 1, so at least one positive alpha; each such positive coordinate participates in at most two pairs. The bound is attained on a tree: start with the star on 0,…,m centered at 0, and for every j=2,…,k move the leaves q+j and q+1−j to parent q. This changes their old colors to j and j−1, giving alpha_j=−1 everywhere. The result remains a tree, and has both projections correct but is not gracefully labeled. It has a different graceful labeling: give the centers 0 and m, the 2(k−1) leaves of m the symmetric set [1,k−1] union [m−k+1,m−1], and the remaining leaves the other interior labels. Reflection in m permutes the first leaf set and hence its edge differences. This is not a counterexample to GTC.

## 3. Adding moments

Under the same domain, if in addition the residual moments sum_d v_d d^(2t) vanish for t=1,…,k−1, then v=0. Substitute the basis expression. The coefficient of alpha_j in moment t equals

`(q+j)^(2t)+(q+1−j)^(2t)−j^(2t)−(j−1)^(2t)`.

Put u=j−1/2 and c=q+1/2. By expanding the symmetric pairs, odd powers of u cancel; the highest even power also cancels between the two pairs. In X=u² the coefficient polynomial has degree t−1 with leading coefficient 2 binom(2t,2) q(q+1), nonzero. The k−1 polynomials thus span all polynomials of degree at most k−2. The values X_j are distinct; Lagrange interpolation isolates each alpha_j, so all vanish. For t=1 the coefficient is the constant 2q(q+1). Therefore just the second moment suffices if all alpha_j have the same weak sign.

For m=q+2 the sole alpha is in {−1,0} in a simple graph. The nonzero case misses m and m−3 and duplicates 1 and 2. Consequently the two folded projections plus the extreme edge {0,m}, or plus a nonnegative residual second moment, suffice to certify gracefulness in this domain. A third projection modulo p≥2 eliminates the nonzero case exactly when it distinguishes the multiset of folded classes of q+2,q−1 from that of 2,1. This fails exactly if p divides q, p divides q+1, or p divides 6 and q is congruent to 2 or 3 modulo p. To derive this, compare the two possible pairings and use F_p(x)=F_p(y) iff x≡±y modulo p: the direct pairing requires (p|q or p|q+4) and (p|q or p|q−2), the crossed pairing requires (p|q+1 or p|q+3) and (p|q+1 or p|q−3). Reducing the intersections gives the stated condition. In particular a prime p>3 not dividing q(q+1) suffices.

None of these exact reconstruction criteria establishes that an arbitrary tree admits a labeling satisfying the constraints simultaneously. They are tools for auditing compressed histograms. See `algorithms/folded.py` and `experiments/structural_checks.py`.
