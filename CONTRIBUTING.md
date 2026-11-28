# Contributing / Contribuciones

1. State a precise claim: domain, quantifiers, definitions, hypotheses and conclusion. Search the result index and the literature before claiming novelty.
2. Give a full proof or a counterexample; use a bounded finite experiment to challenge assumptions. Document seed, range, timeout, and certificate format. Distinguish UNKNOWN from a refutation.
3. Include a reproducible command and an independent checker when possible. Keep proof statements separate from solver results. Add regression tests.
4. Record dependencies and cite the original sources; do not include private information, copied papers, conversations or code you cannot redistribute. Disclose AI assistance.
5. Request a separate review before any state promotion. A human review, if performed, must be described as such; do not fabricate it. Corrections preserve prior stable IDs and document which proposition changed.

Use the GitHub templates for a mathematical review or reproducibility issue when the public repository is available. A small, precise report is enough; do not provide private identifying information.

Use the schema in `research/catalog/result_schema.json`. Add a concise Spanish title and scope in `research/catalog/summaries.es.json`; update the topic assignment in `build_index.py` for new IDs. A correction or exact counterexample is as welcome as a positive result. Before the initial public release, keep the review candidate private until the maintainer activates licensing and publication.

After editing an existing entry, run `python research/catalog/build_index.py` and the relevant tests. Only after review of the changed content, run `python research/catalog/check_integrity.py --refresh` and include the updated manifest in the same change. The manifest authenticates nothing by itself; releases may be compared to a trusted archive hash.

## Contribuye en español

No necesitas conocer todo el proyecto. Elige un identificador OM del [índice en español](research/catalog/INDEX.es.md), indica qué afirmación exacta examinaste y adjunta un argumento, un contraejemplo o un comando reproducible. Incluye hipótesis, dominio, límites y uso de IA si corresponde. Una corrección pequeña es útil; no compartas archivos privados ni promociones estados sin revisión.
