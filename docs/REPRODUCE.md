# Reproduce the results

[Español](REPRODUCE.es.md) · [Home](../README.md)

## Quick start

Install Python 3.10 or later from https://www.python.org/downloads/ if needed. No package installation is required. Open a terminal in the extracted repository (the folder containing `README.md`). On Windows, `py` can replace `python` if that is your installed launcher.

```sh
python -m experiments.demo
python -m unittest discover -s tests -v
```

The first command checks a concrete four-vertex path. The second runs local regressions. An error or timeout is not evidence against a conjecture. The finite experiments below are separate from universal written arguments; none is a certification of GTC.

## Choose one experiment

| Theme | Command |
|---|---|
| Defect-one repair barrier | `python -m experiments.defect_barrier` |
| Root reserve, parity, consistent range | `python -m experiments.reproduce` |
| Forest capacity, repeated cuts, involutions | `python -m experiments.extended_checks` |
| Folded residues, cut geometry, rooted families | `python -m experiments.structural_checks` |
| Divisibility chains | `python -m experiments.chain_checks` |
| TWO-DIV order-three interface base | `python -m experiments.two_div_bases` |
| Constructive TWO-DIV witnesses | `python -m experiments.two_div_witnesses` |
| Fixed residue-pair obstruction | `python -m experiments.fixed_pairs` |
| Two-port quotas | `python -m experiments.two_port_checks` |
| Three-port reconfiguration | `python -m experiments.three_port_checks` |
| Multifans | `python -m experiments.multifan_checks` |
| Recovered historical mathematics (M01–M26) | `python -m experiments.historical_checks` |
| Intermediate-round identities and constructions | `python -m experiments.intermediate_checks` |
| Constructive forest witnesses | `python -m experiments.forest_constructor` |
| Larger cubic construction stress checks | `python -m experiments.cubic_stress` |
| Exact strong-matching counts | `python -m experiments.strong_matching_checks` |

All commands run from the repository root and use the standard library. The scripts report finite domains and deterministic seeds where relevant; duration depends on the machine. Do not run with Python optimization `-O`, which disables assertions used by these research scripts.

## Optional extensive verification

A C++17 compiler is only needed for the order-five matrix base of TWO-DIV. Linux/macOS or Windows with an installed `g++`:

```sh
g++ -std=c++17 -O2 experiments/two_div_bases.cpp -o score2_check
./score2_check
```

On Windows use `score2_check.exe` as the output and `.\score2_check.exe` to execute. The C++ program enumerates its complete stated finite domain; the mathematical reduction from the universal problem is separate.

## Catalog and integrity

- `python research/catalog/build_index.py` checks IDs, dependencies, states and paths, then regenerates the English and Spanish indexes.
- `python research/catalog/check_integrity.py` checks the shipped file manifest, before modifying files.
- [Complete catalog](../research/catalog/INDEX.md) gives the exact commands attached to each result.

A green CI means the scripted checks passed, not that every mathematical argument is correct. For independent reproduction use a clean extraction; inspect code from outside this collection before running it.

## Research supplement (2026-12-27)

See [studies/README.md](../studies/README.md) and individual instructions for separate scripts and proof reproduction. Python 3.11+, a C++17 compiler for the optional search, and Lean 4.12.0 for formal proofs. Run the repository manifest check before building generated artifacts.
