# GTRE Open Mathematics

**v0.1.0 · Open Research Preview**

An AI-assisted, reproducible research collection on graceful tree labelings: learn the problem, run exact checks, or investigate a mathematical argument. No private service, GPU or AI subscription is required.

[Español](README.es.md) · [Scientific status](SCIENTIFIC_STATUS.md) · [AI disclosure](AI_DISCLOSURE.md)

## The problem

Can every finite tree with n vertices be labeled 0 through n−1 so that its edge differences are exactly 1 through n−1? This is the Graceful Tree Conjecture (GTC), and it remains open.

For example, the path `0 — 3 — 1 — 2` has differences `3, 2, 1`.

## Choose your starting point

| I want to… | Start here |
|---|---|
| Understand the mathematics | [Learning guide](docs/learn/START.md) |
| Run a local example | [Quick start](docs/REPRODUCE.md) |
| Explore the research or contribute | [Research guide](research/README.md) |

## Try it locally

Extract the archive, open a terminal at its root, and use Python 3.10 or newer:

```sh
python -m experiments.demo
```

The demonstration checks a graceful path, finds a small labeling and counts solutions exactly. Run `python -m unittest discover -s tests -v` for the quick regression suite. Longer experiments and the optional C++17 checker are listed in the [reproduction guide](docs/REPRODUCE.md).

## Research supplement (2026-12-27)

[Three reproducible graceful-tree studies](studies/README.md): exact double-star label counts, a formally checked obstruction to leaf-by-leaf insertion, and a counterexample to a strengthened 2011 conjecture with a new search/certificate tool. The general GTC remains open. The historical catalog of 60 records is unchanged.

## What to expect

This preview contains 60 catalog records: written arguments awaiting independent review, reproducible negative results, finite evidence, and two open questions. **No result here is presented as a proof of GTC, as peer-reviewed research, or as a claim of literature priority.** Read individual contracts and limitations before citing them.

[Complete catalog](research/catalog/INDEX.md) · [Contribute or report a mathematical error](CONTRIBUTING.md) · [Cite a result](CITATION.cff)

The preview is intentionally selective; original archives, massive model-output banks and private data are not distributed. See the [licensing scope](LICENSES/README.md) for reuse terms.
