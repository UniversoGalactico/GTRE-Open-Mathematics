# OM-0044 — A path attached at a zero port admits an alpha splice

**State:** `PROOF_PENDING_REVIEW`.

## Contract

Let H have a graceful labeling with vertex v labeled zero. Attach an arbitrary disjoint path of a vertices, a ≥ 1, by joining one endpoint u to v. There is a compatible alpha splice as in [OM-0031](OM-0031-alpha-splice.md), hence a graceful labeling of the joined tree. No assertion about a zero port in an arbitrary rooted tree is made.

## Argument

Number the path from its far endpoint to u using alternating smallest and largest unused labels. Its weights are a−1 down to 1, and all edges cross a central threshold k. For even a=2m the final label is m and k=m−1. For odd a=2m+1>1 complement the labels; again the final label is m and the threshold is m−1. Thus u is the first label above the threshold. In the splice, the upper block of the path shifts by |H| and the labels of H shift by k+1. The bridge weight is |H| because v originally had label 0. All other weights have the inventories already established in OM-0031.

For a=1, complement H, label u=0 and shift H by 1. Its root becomes |H|, which supplies the only missing weight.

This gives a family of extensions, not an unconditional reduction of every tree.

## Provenance and reproduction

M04 AG01 §2. No claim of bibliographic priority. The written argument awaits independent academic review.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
