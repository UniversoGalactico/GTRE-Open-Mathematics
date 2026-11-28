# Learning guide (English)

A tree is a connected graph without cycles; n vertices imply n−1 edges. In a graceful labeling, every integer from 0 to n−1 appears once on the vertices, and every positive difference from 1 to n−1 appears once on the edges. A four-vertex path can be labeled 0,3,1,2 in order: differences 3,2,1.

From the repository root, run `python -m unittest discover -s tests -v`. Then try:

```python
from algorithms.trees import random_tree, all_labeled_trees
from verifiers.graceful import graceful, differences, consistent
from experiments.exact_search import find
from algorithms.cubic import construct
edges = [(0,1),(1,2),(2,3)]
assert graceful(4, edges, [0,3,1,2])
assert not graceful(4, edges, [0,1,2,3])
print(differences(edges, [0,3,1,2]))
tree = random_tree(7, seed=42)
print(find(7, tree, timeout=2))
x = construct(7, tree, root=0)
assert consistent(7, tree, x, 0)
print(x)
```

`all_labeled_trees(n)` uses Prüfer sequences for n≤6; it enumerates labeled trees, not isomorphism classes. `find` uses factorial-time brute force and is intentionally capped at 10 vertices. `WITNESS` means a valid labeling was found; `EXHAUSTED` means the exact selected domain was exhausted, and `UNKNOWN` means the time limit was hit. The cubic construction may output large gaps; a consistent labeling alone does not prove GTC.

## Try your own tree without programming

The example [path4.json](path4.json) describes a tree and a labeling. From the repository root:

```sh
python -m verifiers.cli check docs/learn/path4.json
python -m verifiers.cli search docs/learn/path4.json --timeout 2
```

Copy the example and edit `order` (vertex count), `edges` (pairs of zero-based vertices), and `labels` (in vertex order). Optional `root` constrains `search` to root-zero; `check --consistent` requires it. `construct` generates consistent labels, not necessarily graceful ones. Exit codes distinguish success (0), invalid witness or exhausted domain (1), input error (2), and inconclusive search (3). Search is capped at order 10 and at most 30 seconds. JSON is data, not executable code. On successful `search` or `construct`, add `--case-only` to obtain a reusable JSON witness (save it outside the repository if you want the original manifest to remain valid).

To test a conjecture, write a precisely quantified predicate and try it against small trees. Preserve every counterexample with edge list, labels if relevant, domain and an exact verification script. To extend an argument, read its dependencies in the [index](../../research/catalog/INDEX.md). Prove universal steps independently of experiments; cite existing work and ask for review.
