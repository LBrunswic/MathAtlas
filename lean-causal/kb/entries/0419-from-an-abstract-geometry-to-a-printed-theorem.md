---
id: 0419
title: "From an abstract geometry to a printed theorem: state the weakest words, prove the rest; universes by a copy"
kind: pattern
created: 2026-12-28
---
`Causal.Remarks.SingularCBG` (`theo:CBG`, marked), `.SingularCBG.Extension`; T-loc-singular-cbg.

**State the objects with the weakest words of the paper**: an injective a.e. morphism, a Hausdorff connected target, some Cauchy surface. Prove the rest beside: open embedding (`BranchedOpen.isOpenMap_of_isAEMorphism`), an isometry in the charts
near each point (`isMorOn_top_of_injective`), every Cauchy surface (`isMassCauchyEmbedding_iff_forall`), second countable (`CauchyExtension.secondCountable`). The reader then needs no word of the abstract theorem (`Causal.CBG.cbg`).

**Morphisms over `M₀` need not be asked injective.** Compose with the morphism to the universal extension, which is injective, and use that two a.e. morphisms equal on an open set are equal, branched maps included (`IsAEMorphism.eq_of_eqOn`): `IsHom.injective`.

**Universes.** `CBG.Dev` lives in one universe. A second countable T0 space has a copy in every universe (`CBG.basisCode`), and `exists_massStr_of_charts` carries the structure to it: `CauchyExtension.exists_copy`. So « universal » and « maximal » do not depend on
the universe of the extensions tested (`IsUniversal.univ`, `IsMaximal.univ`).

**Which reading.** For a theorem of ETT § 4 the morphisms are ruled: rigid ones (DEC-60, DEC-25). OQ-207 is about the marks of the three definitions.

**Pitfall.** A structure over `s₀` blocks `rw` with `causality s₀ = C₀` (motive): pass through a lemma on variables with `subst` (`congr_causality`).
