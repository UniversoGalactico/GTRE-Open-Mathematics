# OM-0001 — Irredundancy of divisor quotas on tree labelings

**State:** PROOF_PENDING_REVIEW. Written proof reconstructed and internally checked using AI; finite validation is included. Sources: M28-AG08-0001 and independently M28-AG09-0001. No priority claim. The two records establish the same quantified statement; AG08 supplies the depth-two refinement.

For a tree on n vertices labeled bijectively by 0,…,N with N=n−1, let C_k count the edges whose absolute difference is divisible by k. All quotas C_k=⌊N/k⌋ (1≤k≤N) imply gracefulness: let m_j be the multiplicity of difference j. Then C_k=∑_{j multiple of k}m_j. Descending from k=N to 1 determines m_k uniquely as C_k minus the already determined proper-multiple terms. The quotas agree with m_j=1, so every m_j=1. The converse is immediate.

**Theorem.** For each n≥3 and each d with 2≤d≤N, there exists a tree on the named vertices 0,…,N, rooted at 0 with depth at most two, whose identity labeling has C_k=⌊N/k⌋−1[k=d] for every 1≤k≤N. Hence none of the nontrivial quotas can be dropped from the above implication on the class of arbitrary tree labelings.

## Proof

Take the star centered at 0. Let μ be the Möbius function, and choose the smallest prime p dividing d. The divisors a of d with μ(d/a) nonzero split into R, where the value is +1, and A, where it is −1. Toggle the presence of p in the squarefree quotient d/a. This bijectively pairs each a∈R with b∈A; either a=pb or b=pa.

For every a∈R replace edge {0,a} with {a,c}. If a=pb, use c=a−b=(p−1)b. If b=pa, use c=a+b=(p+1)a. In the first case c>0 and c≤d. When p=2, c=b∈A. When p is odd, some prime factor of p−1 is smaller than p, so c does not divide d. In the second case μ(d/a)=+1 and p divides d/a, so another distinct prime q divides this squarefree quotient. Then c≤pqa≤d. For odd p, c is even and cannot divide odd d. For p=2, either 3 does not divide d/a, in which case c=3a does not divide d, or it does and removing 3 flips the Möbius sign, so c∈A. Thus every c is outside R and is a valid positive vertex label.

All vertices outside R other than 0 retain their original star edges. Each vertex of R is attached to one of them, so the result is a connected acyclic graph of depth at most two. Each replacement removes one occurrence of difference a and adds one occurrence of difference b. The new multiplicities are 1−μ(d/j) for j|d, and 1 otherwise. For a positive k dividing d, the change in C_k equals −∑_{k|j|d}μ(d/j)=−1[k=d]; if k does not divide d it is zero. The Möbius sum follows by expanding ∏_{p|d/k}(1−1). This proves the contract.

## Scope and reproduction

The topology may depend on d. The theorem does not exclude a different graceful labeling of that tree, nor refute GTC or the existence of labelings chosen by a stronger algorithm. See `algorithms/constructive.py::irredundant_quota` and `python -m experiments.reproduce`.
