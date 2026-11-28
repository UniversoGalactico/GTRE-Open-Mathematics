# OM-0058 — Constructive strict Hall oracle for complementary ports

**State:** `PROOF_PENDING_REVIEW`. An algorithmic implementation of the support criterion in [OM-0009](OM-0009-forest-saturation.md), not an independent extension to prescribed topology.

## Contract

The type counts, opposite ports and forest constraints are exactly those of OM-0009. Assuming its written argument, a forest witness can be found without enumerating subsets of types or individual surplus ports. Work is polynomial in the number of vertices and active types and the bit size of the input integers. The implementation is a reference algorithm, not an optimized solver.

## Strict Hall test

For each demand s(t)>0 create s(t) slots adjacent to all vertices with at least one port of type t. A full matching assigns distinct vertices to all slots. The condition |S(J)|≥s(J)+1 for every nonempty active type subset is equivalent to the existence of a full matching after deleting any one vertex. In one direction, every nonempty subset of slots has neighbors S(J) for its set of types J, and its size is at most s(J); deleting one vertex preserves the ordinary Hall inequalities. Conversely, for a nonempty J, choose any vertex of S(J) and apply Hall to all slots of J after deleting that vertex. If S(J) is empty, matching is already impossible. Zero demand is handled separately.

There is no need to recompute a matching for each deletion. Find one full matching by augmenting paths. From all unused vertices, traverse nonmatching edges toward slots and the matching edge from a slot to its assigned vertex. Exactly the vertices reachable this way can be left unused by some full matching. For sufficiency flip the edges on an alternating path. For necessity take the symmetric difference with a full matching leaving that vertex unused: the component containing it has an alternating path ending at an originally unused vertex, since both matchings cover all slots. All vertices must be reachable for strict Hall. This gives the same test as OM-0009, now by one matching and one reachability search. For nonzero demand, reject total demand ≥ number of vertices before constructing slots.

## Constructing the forest

The proof of OM-0009 shows that surplus ports can always be deleted while maintaining the support condition and that in a balanced instance a leaf port can be paired while preserving it. Use the strict Hall test as the oracle for trying those deletions and pairings. Cap each per-vertex sign count at s(t) initially: the total on each sign still reaches demand, and every active support remains unchanged. Bulk removal of surplus counts that does not change support is safe. A support-changing deletion removes a final port of its type at a vertex, so there are only polynomially many such candidates to try. With balanced counts, the number of remaining edges drops by one after a successful leaf pairing. The forest witness is then verified against the original, uncapped counts and demanded types.

The proof depends on the surplus-deletion and balanced leaf-pairing arguments of OM-0009. It guarantees free forest topology only; the input can be infeasible when a specific topology is also imposed. The local implementation uses deterministic ordering for reproducibility.

## Reproduction

Run `python -m experiments.forest_constructor`. The subset oracle, strict Hall oracle and constructor are compared on small exact domains, with independent literal forest checks and additional larger generated cases. See [OM-0059](../evidence/OM-0059-forest-constructor.md). These checks do not certify the general proof or GTC.
