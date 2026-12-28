---
id: 0423
title: "The inductive limit of a directed family of extensions, by hand: what directedness gives, and in which order"
kind: pattern
created: 2026-12-28
---
`Causal.Remarks.SingularCBGLimit` (`CBG_of_hasOverExtensions`, `DirectedSystem`); T-loc-singular-cbg-limit.

**The system.** Arrows are injective morphisms over `M₀`, unique by rigidity. Store only « any two members have arrows to a third »: no functor, no order on the index. Identify `(i, x)` and `(j, y)` when they agree in some `k`; the uniqueness of the
arrows gives transitivity, no cocycle, and lets the relation be read in any common `k` (`Rel.eq`).

**What directedness gives for nothing.** Hausdorff: two points lie in one open piece. The structure: the change between two members is read in a third (`exists_massStr_of_charts`). `≤`: a chain is finite (`Causality.transGen_of_le_iSup`). The
diamonds: a member is causally convex in a larger one. The Cauchy surface: `isCauchySurfaceOn_iSup_of_isAcausalOn`.

**Order.** The Cauchy surface first, second countability from it. Use convexity in a member, which is second countable, never in the limit.

**Smallness.** Index by structures on subsets of `Set ℕ`, a type in the universe of `M₀`.

**« Does proof A use theorem B? »** Walk the constants of A (types and values of theorems, definitions and opaques), and list those of the module where B is proved; imports say nothing. Check the walk on a proof which does use B. Here
`CauchyExtension.IsHom.injective` uses `theo:CBG`, and so does `nonempty_commonOverExtension`: ask injectivity in the arrows.
