# OM-0057 — Intermediate-round finite checks

**State:** `FINITE_EVIDENCE`.

The executable `experiments/intermediate_checks.py` implements independent exact tests on selected historical constructions and identities. It compares polynomial certificates against literal grace, matches moment and cut identities with direct histograms, tests expected collisions using exhaustive permutations, checks the fixed-edge obstruction, and validates switch paths, parity rank labels and both matched-quotient graphs. Rooted classes are enumerated through order six or ten as specified in code; labeled trees through order six are grouped by degree vector; larger tests use deterministic seeds. Path and strong matching lifts use explicit graceful seeds. The fixed moment family is checked through 50 added leaves.

All listed domains are finite. In particular, the matching and quotient experiments do not imply graceful arithmetic for arbitrary trees. See the reproduction output for counters; a test count is not a count of independent theorems.

## Provenance and reproduction

RC2 independent local reproduction of intermediate-round contracts. No claim of bibliographic priority. This status is limited to the exact contract above.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.

An additional exact enumeration `python -m experiments.strong_matching_checks` examines all 733 named perfect-matching trees of orders 2,4,6 and ten generated examples of orders 8 and 10. It compares the literal set of strong graceful labelings with the odd-matching condition and the two lifts of every graceful quotient labeling. In the exhaustive named domain, 2,905 quotient labelings correspond to 5,810 strong labelings. These counts concern named trees and labelings, not nonisomorphic tree classes.
