# OM-0045 — A prescribed edge need not support either alpha splice orientation

**State:** `REFUTED`.

## Refuted claim

Every edge in every tree admits a compatible splice of the form in OM-0031 in at least one orientation.

## Witness

On vertices 0,…,6 take edges `(0,1),(0,4),(0,6),(1,2),(1,3),(4,5)`. Consider the edge (0,6). The six-vertex component K has port 0; the other component is a singleton. Exhaust all 6! bijections of K (a reproducible finite certificate). Its graceful port labels are exactly {1,2,3,4}. For alpha-graceful labelings, the possible pairs (port label, threshold) are exactly (1,3),(2,3),(3,1),(4,1).

If the singleton is A, the bridge requires the label 5 at the port of K, impossible. If K is A, the bridge weight 1 requires its port to equal k or k+1, depending on which side of the threshold the port lies. None of the four alpha pairs meets that condition. Both orientations therefore fail.

The failure is about this edge and this splice contract. It does not show that all cuts fail, or that the seven-vertex tree is not graceful. The original universal existence question requires at least one good cut, not every cut.

## Provenance and reproduction

M04 AG01 §5. No claim of bibliographic priority. This status is limited to the exact contract above.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
