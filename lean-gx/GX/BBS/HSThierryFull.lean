import GX.BBS.HSThierry
import GX.BBS.HSPhotonCircles

/-!
# The classification of the closed connected causal HS-surfaces positive in the convention of record, without cited input

`papers/bbs/legacy/labeled/colI_v1.tex`, § 5. 0 `sorry`, standard axioms only. « Positive » means attracting, by the author's answer to OQ-179 (DEC-388): `A.IsPositiveGlue`.

* **`bbsthm:thierry`** — `colI_v1.tex:2175` — `GX.Thierry.thierry_printed`, with `GX.Thierry.situations_described` for « connecting » and for the signs in case (2); in the readings of DEC-293, DEC-323 (b), DEC-328.
* `bbscor:de_sitter_region_homeomorphic` is marked in `GX/BBS/DSShapesRegular.lean`, without the sign; `GX.Thierry.dsRegions_shapes` is the form with the sign.
* **`bbscor:Lclosed`** — `colI_v1.tex:2046` — `GX.Thierry.leaves_limitSets`; in the readings of DEC-323 (b), (c), DEC-325.

The cited input of `GX/BBS/HSThierry.lean`, `GX.CompactOneManifoldInput` (DEC-295), is a theorem, `GX.CompactOneManifold.compactOneManifoldInput`. This file puts the two together; the readings, the printed text word by word and the instances are in `GX/BBS/HSThierry.lean`.

## Main declarations

* `thierry_printed`: the theorem as printed, on a sphere. `thierry`: without « homeomorphic to the sphere »; case (3) then does not say « sphere ». `situations_described`: the four situations in full.
* `dsRegions_shapes`, `leaves_limitSets`: the two corollaries, for the surfaces of `thierry`.
* `dsRegions_shapes_of_noClosedExtLeaf`, `leaves_limitSets_of_noClosedExtLeaf`: the two corollaries without a hypothesis of sign or on the holonomies; instead, no de Sitter region contains a closed leaf continued through `S₂` (OQ-193; no statement of record uses them, DEC-388 (g)).
* `circles`: on a closed connected causal singular HS-surface every component of the non-isolated photons is homeomorphic to `Circle`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « singular […] HS-surface », « causal », « homeomorphic to the sphere » (l.2176) | ✓ carried; « an oriented surface » (l.949) is not asked |
| « positive » (l.1509–1511, l.2022–2023) | ✓ `A.IsPositiveGlue` (DEC-388, the author's answer to OQ-179) |
| — | ✗ **added**: no link based at a point of `dS²` of type `.trivialHolonomy 2` (DEC-323) |
| the conclusions | as in the checklist of `GX/BBS/HSThierry.lean` |

## SCOPE (disclosed)

* **(a)** What separates `thierry_printed` from the printed text: the condition of DEC-323, and the readings of the cases (DEC-293, DEC-328: in case (3), « sphere » is said of the region with its cuspidal points; in case (1), « connecting » is adjacency, given by `situations_described`).
* **(b)** The scope of `GX/BBS/HSThierry.lean` holds here, but for the cited input.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set GX.HyphypNonPositive GX.LeafExtended
open GX.CycleReturn (HasHolonomyAt)
open GX.HyphypRegular (discSituation)

namespace GX.Thierry

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **The circles of photons**: on a closed connected causal singular HS-surface every component of the non-isolated photons is homeomorphic to `Circle`. -/
theorem circles (hS : IsClosedCausalHSSurface A) : Circles A := circles_of_input hS CompactOneManifold.compactOneManifoldInput

/-- **The classification, without cited input**: `Σ` closed, connected and causal, `A.IsPositiveGlue`, every point of `S₂` with a link of non-trivial holonomy. At most one past and one future hyperbolic region, and exactly one of the four situations `discSituation A i`. « Homeomorphic to the sphere » is not a
hypothesis, and case (3) does not say « sphere ». -/
theorem thierry (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) :
    A.AtMostOneHypRegion ∧ ∃! i, discSituation A i := thierry_of_circles hS hp hh (circles hS)

/-- **The theorem as printed (l.2176–2193), without cited input**: `Σ` a singular HS-surface, causal, `A.IsPositiveGlue`, homeomorphic to the sphere, no point of which has a link at `p̄` based at a point of `dS²` and of type `.trivialHolonomy 2` (DEC-323 (a)). At most one past and one future hyperbolic region, and
exactly one of the four printed situations. -/
theorem thierry_printed (hA : IsSingularHSSurface M A) (hc : A.IsCausal) (hp : A.IsPositiveGlue) (hs : Nonempty (M ≃ₜ Sph2))
    (hh : ∀ (x : M) (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L), A.IsApexLink x K → K.pt ∈ HS.piece 2 .deSitter → ¬ K.HasType (.trivialHolonomy 2)) :
    A.AtMostOneHypRegion ∧ ∃! i, printedSituation A i := thierry_printed_of_input hA hc hp hs hh CompactOneManifold.compactOneManifoldInput

/-- **The four situations, described**, under the hypotheses of `thierry`: the conclusion of `descriptions`. -/
theorem situations_described (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) :
    (A.ThierryRegular → ∃ T Hm Hp Cm Cp, RegularPicture A T Hm Hp Cm Cp) ∧
    (A.ThierryHoles → ∃ b H, A.hypRegions b = {H} ∧ A.hypRegions (!b) = ∅ ∧ A.dsRegions.Nonempty ∧ ∀ T ∈ A.dsRegions, ∃ Z, HolePicture A b T H Z) ∧
    (A.ThierryBigBang → ∃ b V, A.dsRegions = ∅ ∧ A.hypRegions (!b) = ∅ ∧ A.hypRegions b = {V} ∧ Vᶜ = {x | HSAnnulusFill.IsCuspidalAt A x} ∧ hypCompletion A V = univ) ∧
    (ThierryAssembly.ThierryWhiteBlackOne A → ∃ T x y, WhiteBlackPicture A T x y) := descriptions hS hp hh (circles hS)

/-- **The de Sitter regions (l.2036–2038), without cited input**, for the surfaces of `thierry`: the conclusion of `dsRegions_shapes_of_circles`. -/
theorem dsRegions_shapes (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) :
    ThierryAssembly.DSShapesPrinted A ∧ ThierryAssembly.DSShapes A ∧ ∀ T ∈ A.dsRegions, RegionShapesTachyon.HasShape A T :=
  dsRegions_shapes_of_circles hS hp hh (circles hS)

/-- **The limit sets of the leaves (l.2048–2052), without cited input**, for the surfaces of `thierry`: the conclusion of `leaves_limitSets_of_circles`. -/
theorem leaves_limitSets (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) :
    ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ¬ A.IsBTZLikeAt p →
      LimitPrinted A T true (LeafEndsRegular.limitSet (ExtRel A ε) p) ∧ LimitPrinted A T false (LeafEndsRegular.limitSet (fun x y => ExtRel A ε y x) p) :=
  leaves_limitSets_of_circles hS hp hh (circles hS)

/-- **The de Sitter regions, no sign asked**: `Σ` closed, connected and causal, no de Sitter region of which contains a closed `ε`-leaf continued through `S₂`, `ε = ±1`. The text of l.2036–2038, and the form with the exact number of BTZ-like points. -/
theorem dsRegions_shapes_of_noClosedExtLeaf (hS : IsClosedCausalHSSurface A)
    (hx : ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T) : ThierryAssembly.DSShapesPrinted A ∧ ThierryAssembly.DSShapes A :=
  (shapes_aux hS hx (circles hS)).symm

/-- **The limit sets of the leaves, no sign asked**: the hypotheses of `dsRegions_shapes_of_noClosedExtLeaf`, the conclusion of `leaves_limitSets`. -/
theorem leaves_limitSets_of_noClosedExtLeaf (hS : IsClosedCausalHSSurface A) (hx : ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T) :
    ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ¬ A.IsBTZLikeAt p →
      LimitPrinted A T true (LeafEndsRegular.limitSet (ExtRel A ε) p) ∧ LimitPrinted A T false (LeafEndsRegular.limitSet (fun x y => ExtRel A ε y x) p) := by
  intro T hT ε hε p hpT hpb
  haveI := hS.compactSpace
  have hA := hS.isSingularHSSurface
  obtain ⟨hc, -, hs⟩ := region_conditions hS hx T hT
  have hpr : p ∈ T ∩ (A.regDeSitter ∪ sTwo A) := by rw [← ExtLeafProduct.deBTZ_eq hA hT hs]; exact ⟨hpT, hpb⟩
  have key : ∀ {b : Bool} {S : Set M}, (∃ z, LeafEndsNoTachyon.IsEnd A T b z ∧ S = {z}) → LimitPrinted A T b S := by
    rintro b S ⟨z, h1 | ⟨h1, h2⟩, rfl⟩
    · exact limitPrinted_of_limitCase (circles hS) ⟨z, rfl, Or.inl h1⟩
    · obtain ⟨-, h3, h4⟩ := LeafEndsNoTachyon.boundary_component hA (fun x hx _ => hS.isCausal.1 x hx) hT h1 h2
      refine limitPrinted_of_limitCase (circles hS) ⟨z, rfl, Or.inr ⟨?_, ⟨h1, h2⟩, h3, h4⟩⟩
      rw [singleton_inter_eq_empty]
      exact fun hz => h1.2 (by rwa [(hA.isOpen_of_mem_dsRegions hT).interior_eq])
  obtain ⟨h1, h2⟩ := LeafEndsGeneral.limitSets hA hε hT hc (hx T hT ε hε) hs hpT hpr.2
  exact ⟨key h1, key h2⟩

end GX.Thierry
