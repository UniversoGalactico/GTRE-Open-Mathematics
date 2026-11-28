# Research roadmap / Hoja de ruta

This is a research preview, not a claim that the following steps are sufficient to solve GTC. Select one small question and document its exact contract before experimenting.

| Topic | A useful next task | Start |
|---|---|---|
| Root reserve | Review the capacity bounds in the cubic construction and compare the historical M17 near-quadratic proposal. Do not claim the latter until its complete argument is reconstructed. | [OM-0006](research/arguments/OM-0006-threshold-identity.md), [OM-0007](research/preliminary/OM-0007-cubic-consistency.md), [OM-0040](research/barriers/OM-0040-order-compression.md) |
| Divisibility | Audit the symbolic branches of TWO-DIV separately from its two finite bases. Try incompatible triples without presupposing simultaneous satisfiability. | [OM-0018](research/arguments/OM-0018-two-div.md), [OM-0039](research/barriers/OM-0039-dyadic-obstruction.md) |
| Fixed topology | Compare the exact fixed-port test with free forest capacity. Search for small counterexamples to stronger selection rules. | [OM-0003](research/arguments/OM-0003-fixed-topology-ports.md), [OM-0009](research/arguments/OM-0009-forest-saturation.md) |
| Repair | Distinguish a local repair obstruction from impossibility of a globally chosen seed. Test candidate moves with explicit defect cap. | [OM-0004](research/barriers/OM-0004-defect-one.md), [OM-0038](research/arguments/OM-0038-defect-syndrome.md) |
| Induction | Investigate existence of admissible cuts (CUT-EXIST) or alternative guards, without assuming the desired conclusion. | [OM-0014](research/arguments/OM-0014-admissible-cuts.md), [OM-0024](research/arguments/OM-0024-multifan-rigidity.md) |
| Counting | Compare exact algorithms, preserve known obstructions to signed counting, and investigate bounds without assuming positive counts. | [OM-0028](research/arguments/OM-0028-squarefree-count.md), [OM-0027](research/barriers/OM-0027-signed-cancellation.md) |

For a first contribution, verify one lemma, report a typo or reproduce a small exact experiment. Recover further historical material only when its rights and provenance are sufficient. Formalization and independent human review may follow initial publication; scientific status must not be promoted prematurely.
