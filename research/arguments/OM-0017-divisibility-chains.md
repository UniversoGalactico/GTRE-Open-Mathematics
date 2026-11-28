# OM-0017 — Exact quotas along a divisibility chain

**State: PROOF_PENDING_REVIEW.** Historical origin: M26 hierarchical quotients (Q-TRANSFER, Q-CHAIN). The following is a reconstructed argument and fresh implementation, not a priority or peer-review claim.

For any finite tree T of n vertices, any selected root r, and any finite strict divisibility chain d1 | d2 | ... | ds with d1 ≥ 2, there is a bijection f from the vertices to {0,...,n−1} with f(r)=n−1 and

N_f(di) = floor((n−1)/di) for all i,

where N_f(d) counts edges with differences divisible by d. A chain can be empty. Complementing all labels instead makes f(r)=0.

## Transfer at radix b

Write n=b(k−1)+a with 1≤a≤b. Partition the tree vertices into an initial connected block of a vertices containing r and k−1 blocks of size b. We give each block distinct residues modulo b, with the first block using exactly 0,...,a−1, r receiving a−1. The construction requires that each later block has exactly one residue-equal edge to a previous block, and no other residue-equal edge inside it or to earlier blocks. The equal edges define a quotient tree Q on the blocks, with each later block joined to one earlier block.

For b≥3, use any parent-before-child order and divide it into the required block sizes. A vertex with parent in a previous block forbids that parent's residue, unless it is the selected anchor. Every block has at least one such vertex (its first vertex). Choose a most frequent forbidden residue c and one corresponding vertex w. Fix w's residue to c and distribute the remaining residues bijectively among the other b−1 vertices. If two vertices violate their prohibition, exchange their distinct residues; both become valid. If exactly one violates its prohibition at value h, some other nonanchor vertex does not forbid h: otherwise h would occur b−1 times as a forbidden residue, contradicting the maximal frequency of c (which would occur only once). Exchange those two residues. The first now differs from h and the second is allowed h. Vertices with parents inside the block cannot create equality, since all residues in a block are distinct. Exactly the edge at w is equal.

For b=2, remove pairs not containing the root until the base size is reached. Each pair consists either of two leaf siblings or a leaf and its nonroot parent, which has no other child. Such a pair exists whenever the remaining size is at least 3: take an internal vertex of maximum depth; all its children are leaves. If it has at least two children remove two, otherwise remove it and its child; the latter vertex cannot be the root in a tree of at least three vertices. Reverse the removals. In each pair, give one vertex adjacent to the earlier block the residue of its earlier parent; give the other the opposite residue. Whether siblings or a pendant path, exactly one equal edge is created. The base is a connected tree of one or two vertices with distinct residues as required.

Now let g be any bijection on Q with labels 0,...,k−1 and base block label k−1. For vertex v in block B define f(v)=b*g(B)+p(v), with p the assigned residue. The first block fills the top partial interval and all other blocks fill complete consecutive intervals; thus f is a bijection with the specified root maximum. An original edge has difference divisible by b if and only if its residues agree, and precisely one such edge corresponds to each quotient edge. In addition, for every positive integer h,

N_f(bh)=N_g(h).

Indeed on an equal-residue edge the difference is b times the quotient label difference; on an unequal-residue edge b does not divide it. No claim is made about unequal-residue edges at other divisors.

## Induction on chain length

An empty chain permits any bijection with the desired root label. For a nonempty chain set b=d1 and apply the transfer. Induct on Q for the remaining chain d2/b,...,ds/b, preserving the maximum at the base block. The quotient has k vertices, giving N_f(b)=k−1=floor((n−1)/b). For each later divisor bh the quotient quota is floor((k−1)/h), which equals floor((n−1)/(bh)). This proves the stated result. Radices exceeding the number of vertices pose no problem: there is just one partial block. □

## Limits and reproducibility

This supplies simultaneous exact counts along a chain, not across arbitrary divisors; it does not solve graceful labeling. It does not certify the stronger TWO-DIV statement for incomparable divisors.

Implementation: [quotient.py](../../algorithms/quotient.py). Test: `python -m experiments.chain_checks`. The checks are finite and separate from the written argument.
