# OM-0043 — Constructive TWO-DIV witness checks

**State: FINITE_EVIDENCE.** A fresh reference implementation of [OM-0018](../arguments/OM-0018-two-div.md) generates explicit labelings rather than only testing the finite assignment bases. This record is about the bounded execution of that implementation, not independent human review or a formal proof.

From the root directory, run `python -m experiments.two_div_witnesses`. No packages are needed. The experiment checks each returned witness directly by computing all edge differences and testing both quotas. Exact score 0, 1 or 2 is also compared with a literal permutation oracle.

| Domain | Cases |
|---|---:|
| All binary 3×3 matrices, three target scores per matrix | 1,536 |
| 100 weighted matrices per order 1–6, fixed rows, three target scores | 1,800 |
| All admissible literal order-three block interfaces | 66,474 |
| Seeded larger block interfaces of orders 5, 7, 9, 11, 17 | 5,000 |
| Targeted interfaces exercising case distinctions, including an exceptional star | 45 |
| All rooted nonisomorphic tree classes through order 10, divisors 1..n+1 | 12,415 |
| Seeded, path, star and binary-tree examples of orders 30, 100, 200, 500, thirteen specified divisor queries per tree | 468 |

The random seed is 3526 for matrices and interfaces, and 0–5 for larger random trees. Each sample is tested directly; the larger interface samples are not an exhaustive census. Rooted classes can represent the same unrooted tree more than once. No failures were observed in these domains.

## Try it on a new tree

```python
from algorithms.two_div import two_div_labeling
from algorithms.trees import random_tree
from verifiers.graceful import quotas
edges = random_tree(30, seed=42)
f = two_div_labeling(30, edges, 5)
q = quotas(edges, f, 5)
assert q[1] == 14 and q[4] == 5
```

This computes two quotas, not all quotas or a graceful labeling. The proof remains pending independent review, particularly its universal block lemma; the order-three and order-five exhaustive bases remain separately described in [OM-0020](OM-0020-quotient-bases.md).
