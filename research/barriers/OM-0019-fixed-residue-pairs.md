# OM-0019 — A fixed residue partition need not admit a parity lift

**State: REFUTED** for the universal lifting claim specified below. Historical source: M27 lateral, ISING-PATH. This is not a counterexample to TWO-DIV or GTC.

**False claim:** For any odd a≥3, any tree on 2a vertices, and any partition of its vertices into a pairs with exactly one edge inside a pair, one can assign the pairs distinct residues modulo a and assign the labels of each pair to its two vertices so that the parity quota N_f(2)=a−1 also holds. (The partition already forces N_f(a)=1.)

**Counterexample family.** Take k≥3 with k≡3 modulo 4, and put a=k+2. Make a path with the following sequence of pair identifiers:

v0, v1, ..., vk, v0, v1, ..., vk, w, w.

Every identifier occurs twice; only the final edge joins equal identifiers. Any pair assigned residue j uses the two labels j and j+a (0≤j<a). Since a is odd their parities are opposite, regardless of which distinct residue is assigned to a particular identifier. Encode the parity of its first occurrence by a sign x_i in {−1,+1}, and that of its second occurrence by −x_i; use x_w for w similarly. Every allowed assignment of parities has this form.

Of the 2a−1 path edges, the final within-pair edge has opposite parities. On the other 2a−2 edges let E be the sum of products of the endpoint signs. The number of equal-parity edges is a−1+E/2. The required quota is equivalent to E=0. The repeated sequence gives

E = 2 sum_{i=0}^{k−1} x_i x_{i+1} − x_k x_0 − x_k x_w.

Write y_i=x_i x_{i+1} and z=−x_k x_0. Then z times the product of all y_i is −1. If E=0, the signed cycle contribution 2 sum y_i + z must equal x_k x_w∈{−1,+1}. Since k is odd, sum y_i is odd; it must be 1 or −1, with z=−1 or +1 respectively. In the first case the number of negative y_i is (k−1)/2, odd, so z times their product is +1. In the second it is (k+1)/2, even, and again z times their product is +1. Both contradict the cycle-product identity. Hence no parity lift exists, although the fixed residue partition realizes the a-quota exactly. The argument is independent of the permutation of residue names. □

The smallest member k=3 has ten vertices, a=5. The executable checks [fixed_pairs.py](../../experiments/fixed_pairs.py) enumerate every sign assignment for k=3,7,11 and evaluate literal path edge products, also comparing with the displayed formula. The actual tree is a path and is graceful (use alternating smallest and largest remaining labels); this is a failure of a constrained lifting order, not of gracefulness.
