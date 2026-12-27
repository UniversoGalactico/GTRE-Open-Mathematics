# Scientific status / Estado científico

Every catalog record has one primary state. Supporting evidence and the scope of any review are recorded separately. States are not ordinal scores. A historical author's status is not automatically inherited.

| State | Required evidence | Not sufficient |
|---|---|---|
| FORMALLY_VERIFIED | Exact statement checked by a named proof assistant/kernel and pinned version; complete proof, axioms and dependencies disclosed, no admitted goals | A `.lean` file, a compiler log, or an unrelated formal lemma |
| INDEPENDENTLY_REVIEWED | A separate reviewer explicitly examines the complete contract, proof, assumptions and dependencies; identity/type and verdict recorded | A self-review, CI green or a second model's unsupported approval; AI review is not human academic review |
| PROOF_PENDING_REVIEW | A complete or purported written argument is available, but the required independent review has not been completed | Treating the proof as established or novel |
| COMPUTER_ASSISTED | A proof combines mathematical reduction with exhaustive, reproducible computational certificates; all universal reduction steps must be supplied | A large finite census alone |
| FINITE_EVIDENCE | Exact verified instances or bounded domain; parameters and coverage specified | An extrapolation to all orders |
| REFUTED | A precise claim is false, with a valid counterexample or proof of impossibility | Timeout, unknown, or failure of one algorithm |
| OPEN | Explicitly stated unresolved proposition or obligation | A promise that a proof exists |
| INCONCLUSIVE | Evidence, meaning, validity or dependencies are insufficient to classify more strongly | Automatically assigning a negative result |

No result in the original 60-record catalog claims formal verification or independent human academic peer review. The separate [2026-12-27 research supplement](studies/README.md) documents the specific auxiliary statements checked in Lean 4.12.0, bounded computational evidence, and remaining limitations; it does not claim human peer review or establish priority. Internal AI-based mathematical checks and fresh finite tests are identified as such. No claim of originality is implicit in any state. A refuted auxiliary strategy is not a refutation of GTC.

**GTC: OPEN.** See [OM-0000](research/open/GTC.md).

## Cómo interpretar los estados (español)

- **Argumento pendiente:** hay una demostración escrita o propuesta, pero no se ha completado la revisión independiente requerida.
- **Evidencia finita:** los casos enumerados se verificaron dentro de un dominio concreto. No implica validez para todos los órdenes.
- **Afirmación refutada:** existe un contraejemplo o una imposibilidad demostrada para el contrato exacto; no significa que GTC sea falsa.
- **Abierto:** no se conoce una resolución en el proyecto. Un límite de tiempo o un fallo de búsqueda no demuestra inexistencia.

Los restantes estados de la tabla requieren, según el caso, una verificación formal del enunciado y sus dependencias, una revisión independiente documentada, o una prueba universal con reducción matemática y certificados computacionales. Ninguno de esos tres estados se atribuye a los 60 registros de esta versión.
