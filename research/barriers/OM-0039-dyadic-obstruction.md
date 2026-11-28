# OM-0039 — Exact dyadic quotas do not force near-grace

**State:** REFUTED. Historical source: M26 hierarchical quotients §2. New AI-assisted exposition; no literature priority or independent human review claimed.

For every integer a≥1 let n=2^a and take a path on n vertices, with an endpoint prescribed as the maximum. Use the radix-two quotient construction of OM-0017, pairing consecutive vertices by terminal pruning. The first pair contains the root. In each pair labels differ by one; each connecting edge has equal residues and corresponds to a quotient edge of the path on n/2 blocks. Thus the multiset of differences contains n/2 copies of one plus twice the multiset on the quotient path. Induction shows that its distinct differences are precisely the powers of two {2^j:0≤j<a}, with multiplicity 2^(a−j−1). The prescribed-root bijection exists by the transfer construction.

For each divisor 2^k, 1≤k≤a, summing these multiplicities over j≥k gives 2^(a−k)−1=floor((n−1)/2^k). Yet the defect is n−1−a. For a≥2 this disproves the implication from all dyadic quotas to grace; as a→∞ the fraction of distinct colors tends to zero. The same path has other graceful labelings. This is not a counterexample to GTC or Q-CHAIN.

**Reproduce:** `python -m experiments.historical_checks`. A finite check is not the general proof.
