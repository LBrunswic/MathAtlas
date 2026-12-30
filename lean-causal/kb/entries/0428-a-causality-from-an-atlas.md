---
id: 0428
title: "A causality from an atlas: any family of charts whose changes are local isomorphisms; quotients, (G,X)-manifolds and sums are cases"
kind: pattern
created: 2026-12-30
---
`Causal.Transport`, `.Transport.PlainNotLocal`, `.Transport.Circle`, `Causal.Model.Transport`.

**One theorem.** `existsUnique_causality_of_charts`: charts `e i` of `M` in spaces `X i` with causalities `D i`, sources that cover `M`, and near each point of an overlap an
isomorphism `ψ` with `ψ (e i z) = e j z`. One and only one causality on `M` makes every `e i` an isomorphism. No arc-connectedness, the gluing field being enough, and no separation
axiom. For a quotient `ψ` is an element of the group, for a `(G,X)`-manifold an element of `G`.

**Local isomorphisms by sections.** `LocalIsomorphism C D π` is the same as local sections of `π` that are `ChartIso` (`LocalIsomorphism.exists_section`,
`localIsomorphism_of_sections`). Work with the sections, not with the images `U = π(V')`.

**What descends to a quotient.** On `T1` spaces, plainness and push-up (`LocalIsomorphism.causallyPlain`, `.pushUp_of_pushUp`). Not the absence of loops (`circle_lt_self`).

**`T1` is for push-up.** Local push-up gives push-up on `T1` spaces only (`veeCausality`), and plainness goes through it: five points, two plain open sets, not plain
(`Causal.Transport.PlainNotLocal`). With push-up assumed, plainness is local on every space (`causallyPlain_of_forall_plainAround_of_pushUp`).
