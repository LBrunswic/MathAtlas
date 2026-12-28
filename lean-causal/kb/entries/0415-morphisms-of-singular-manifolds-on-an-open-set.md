---
id: 0415
title: "Morphisms of singular (G,X)-manifolds on an open set: IsMorOn, its sheaf laws, and rigidity from the regular part"
kind: pattern
created: 2026-12-28
---
`Causal.Remarks.SingularRigid` (`rem:CBG_analytique`, unmarked; fields of `Causal.CBG.Geometry`).

**The definition.** `IsMorOn G X W f`: near each point of the open `W`, `f` is an `IsAEChart`. Restriction, locality, identity,
composition, congruence and inverse are a few lines each, by `IsAEChart.trans`, `.symm`, `isAEChart_refl`. On the whole space it
is « a.e. morphism and local homeomorphism » (`isMorOn_top_iff`). For morphisms into an open subset use
`isMorOn_corestrict_iff`: the structure induced on `U` (`opensSingularGXStructure`) is an instance.

**Rigidity needs no model.** The regular part is portly, so connected in a connected space, and dense; two morphisms are there
locally isometries. This is `IsAEMorphism.eq_of_eqOn` (`Causal.Port.SingularAtlas`), branched maps included. On a connected
open `W`, read it on the space `W` (`IsMorOn.eqOn`). Do not compute at the singular points. The target must be Hausdorff; the
source need be neither Hausdorff nor covered by the models.

**Causalities.** An `IsAEChart` between `E≥0`-manifolds is a `ChartIso` of the natural causalities (`chartIso_of_isAEChart`), and a
`ChartIso` is an `IsEMorphismOn` on its source (`ChartIso.isEMorphismOn`).

**In a structure instance** the fields of `Causal.CBG.PreGeometry` take no binder names.
