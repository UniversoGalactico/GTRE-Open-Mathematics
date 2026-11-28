# OM-0020 — Quotient chains and finite TWO-DIV bases

**State: FINITE_EVIDENCE.** These checks are executable without the historical archives.

- `python -m experiments.chain_checks`: 1,205 rooted nonisomorphic trees of orders 1–10, eight specified chains on each, plus eight chains on each of 24 seeded trees of orders 30, 100 and 500; 9,832 exact quota/bijection checks.
- `python -m experiments.two_div_bases`: all 66,474 literal BLOCK-2 interfaces of order three satisfying the hypotheses; test each against up to 36 pairs of permutations. Zero failures.
- `g++ -std=c++17 -O2 experiments/two_div_bases.cpp -o score2_check` then `./score2_check`: all 7,119,516 binary matrices of order five with at most ten ones; up to 120 permutation scores per matrix; no score-two gaps. This is an optional C++17 check.
- `python -m experiments.fixed_pairs`: all 32, 512 and 8,192 sign assignments for k=3,7,11 in OM-0019. None realizes the parity quota for that fixed partition.

The exhaustive finite bases are dependencies of the written TWO-DIV argument. They do not establish the symbolic induction on their own, or certify the proof in a formal kernel. See [OM-0017](../arguments/OM-0017-divisibility-chains.md), [OM-0018](../arguments/OM-0018-two-div.md), [OM-0019](../barriers/OM-0019-fixed-residue-pairs.md). Counts are not numbers of distinct conjectures.
