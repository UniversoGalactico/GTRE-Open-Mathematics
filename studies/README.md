# Graceful-tree research supplement / Suplemento de investigación

**27 December 2026 — AI-assisted research, open for independent verification.** This supplement is separate from the original 60-record catalog. The Graceful Tree Conjecture (GTC), that every finite tree admits a graceful labeling, remains **OPEN**. No priority or human peer review is claimed.

| Study | What was obtained | Evidence and limits |
|---|---|---|
| [Double stars](double-star-leaf-block/README.md) | Exact census by central edge weight; classification of when leaf labels form a consecutive block | Specific general propositions formally verified in Lean 4.12.0; not a classification of all trees. An OEIS discrepancy is reported under a stated counting convention and dated snapshot. |
| [Interval grafting and leaf insertion](graceful-interval-graft/README.md) | Necessary and sufficient criterion for consecutive-block insertion; four 12-vertex trees obstruct pure leaf-insertion histories | Criterion and a tripod obstruction formally verified; minimality and other census results computationally cross-checked. Obstructs a method, not GTC. |
| [Edge-front audit and search](graceful-tree-edge-audit/README.md) | A 48-vertex tripod refutes a stronger conjecture proposed in 2011; optimal two-front construction for a specified infinite family; reusable search and certificate tool | Exact counterexample and construction checked in Lean. Census of 2,972 tripods and 350 selected classical instances is finite and does not establish the general conjecture. |

## Reproduction

Read each study's instructions and relevant upstream references. Default local checks use Python; some experiments require C++17. Formal checks require Lean 4.12.0; optional second-kernel instructions are documented where applicable. There are no remote AI calls, private data, or third-party datasets bundled.

From the repository root:

```sh
python -B rf_graceful.py build
python -B studies/graceful-tree-edge-audit/regression.py
python -B studies/graceful-tree-edge-audit/campaign.py --verify studies/graceful-tree-edge-audit/evidence/campaign.json
(cd studies/graceful-interval-graft && python -B -m unittest -v test_graft)
(cd studies/double-star-leaf-block && python -B verify.py)
```

These are research tools; a timeout, failed search, or restricted obstruction is **not** a counterexample to GTC. Formal statements and finite computations are distinguished in each study. The interrupted stronger transposition-closure investigation is not included as a formally established result.

## En español

Tres aportes: clasificación y conteo exacto de estrellas dobles; barreras a la inducción que conserva el orden de las etiquetas; y contraejemplo formalizado a una condición más fuerte publicada en 2011, con una construcción reparada y un buscador general. La conjetura original sigue abierta. Los antecedentes y notas de prioridad se conservan; se invita a comprobar los contratos, el código y las pruebas antes de citar. No se afirma novedad mundial ni revisión académica humana.

[Declaración de IA](../AI_DISCLOSURE.md) · [Estados científicos](../SCIENTIFIC_STATUS.md) · [Licencias](../LICENSES/README.md)
