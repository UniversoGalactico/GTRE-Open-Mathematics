# OM-0046 — Cut gradient, triangular lower bound and alpha maximum

**State:** `PROOF_PENDING_REVIEW`.

Let f be a bijection onto 0,…,n−1 on a tree. Let b(k) count edges from a label less than k to a label at least k, including b(0)=b(n)=0. If v has label j and L(v) neighbors with smaller labels, then

`b(j+1)−b(j) = deg(v)−2 L(v)`.

Moving the cut past one vertex introduces each edge to a higher label and removes each edge to a lower label. Hence the profile is weakly unimodal exactly when no strictly negative increment precedes a strictly positive increment.

If f is graceful and 1≤k<n, every weight at least max(k,n−k) crosses the cut because neither side can contain such an edge internally. There are min(k,n−k) such weights. Thus b(k)≥min(k,n−k), a pointwise sharp bound (use a star at the appropriate extreme label).

Double-counting incidences of an edge with cuts gives Σ b(k)=n(n−1)/2. Subtracting the triangular lower envelope, whose sum is floor(n²/4), yields total excess floor((n−1)²/4).

For n≥2 a graceful labeling is alpha precisely when some cut crosses all n−1 edges. This is equivalent to max b(k)=n−1. In that case the profile grows until that cut and decreases thereafter: all vertices on the lower side only introduce edges, and all on the upper side only remove them.

The inequalities and sums alone do not characterize grace or prove the unimodal existence problem [OM-0041](../open/OM-0041-unimodal-cut.md).

## Provenance and reproduction

M05 AG03 §§1–3. No claim of bibliographic priority. The written argument awaits independent academic review.

Run `python -m experiments.intermediate_checks` for bounded corroboration; this is not a universal proof.
