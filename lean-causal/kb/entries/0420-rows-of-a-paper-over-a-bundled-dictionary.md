---
id: 0420
title: "Rows of a paper over a bundled dictionary: printed objects, two maps that are inverse by rfl, one line per row"
kind: pattern
created: 2026-12-28
---
`Causal.Remarks.SingularCBGRows` (nine rows of ETT § 4); T-loc-singular-cbg-rows. After [0419](0419-from-an-abstract-geometry-to-a-printed-theorem.md).

**The abstract theorems speak of `Dev`, `CommonSubDev` over a `Geometry`; the paper of extensions, embeddings, maps.** Define the printed objects on the concrete structures, then two maps `toX`, `ofX` with `toX (ofX Y) = Y` by `rfl`. Prove « morphism iff
morphism », « maximal iff maximal »; each row is then one line.

**Causalities.** The concrete one is a field with an equation, the abstract one is computed. Keep one lemma (`causality_toDev`) and rewrite with it, never `simp`.

**« The » object.** A gluing along any maximal common sub-extension is homeomorphic to the library's, the two relations being equal through a surjection (`exists_gluing_homeomorph`). Carry the structure over (`CauchyExtension.transport`): the carrier is then
the printed quotient, by `rfl`.

**A printed set that contains the trivial pairs** (`C` and the graph). State a row for the printed set where it is true, it is the stronger form; prove once that the ruled set is its boundary part (`Cdist_eq_inter`). Where the row is false or empty as printed,
state the ruled form and prove the refutation, or the emptiness, beside it.

**A ruled form can still be half empty.** `J(Σ₁, p')` is empty at `p'` below `Σ₁`: ask which data make the conclusion trivial, and state the form that keeps the side of time (`cauchy_point_min_future`).

**« It follows from »** in a remark: test it on an object where the premise holds and the conclusion fails (`exists_not_t2Space_gluing`).

**Pitfall.** `haveI` on a `DecidableEq` hides its value; use `letI`.
