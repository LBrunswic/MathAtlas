import Lorentz.PrintedDefinitions.Theorems
import Lorentz.IsometryRigid.Examples

/-!
# Instances of Sbierski's printed definitions: Minkowski's data

Target T-loc-vacuum-definitions (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 4: tests. No label is marked.
Source: Sbierski, arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:353–398`, `:527–533`.

* `flatVacuumData F hd`: the flat data `(F, ⟨·, ·⟩, 0)`, `d ≥ 1`; `minkowskiGHD F hd`: Minkowski space with the slice `{t = 0}`, a GHD of them.
* `minkowskiGHD_halfSpace_isCGHDIn`: the half-space `{t < a}`, `a > 0`, is a CGHD of Minkowski space and itself (Def 2.4), and
  `minkowskiGHD_halfSpace_corresponding`: every `(a, x)` corresponds to itself (Def 3.5). `minkowskiGHD_halfSpace_not_isMCGHD`: it is not the
  maximal one, which is `⊤` (`GHD.isMCGHD_self`); no hypothesis.
* `minkowskiGHD_isMGHD`: Minkowski space is the maximal GHD of the flat data, under Theorem 2.6; without it, `minkowskiGHD_isMGHD_of_uniqueness`.
* `not_descends_without_data`: **the isometries of GHDs must commute with the embeddings of the data**. `{t < 1}` and `{t < 2}` are GHDs of the flat
  data, isometric by a translation; `{t < 1}` is an extension of itself and not of `{t < 2}`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none printed: these are instances | `F` a Euclidean space of finite dimension `d ≥ 1` |

## SCOPE (disclosed)

* All these data have `k̄ = 0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Causal.CBG

universe u w

namespace GHD

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {D : VacuumData.{u} K}

/-- The whole of `M` is the maximal common development of `M` and an extension `M'` of `M`. -/
theorem isMCGHD_top {M M' : GHD E D} (h : M'.IsExtension M) : M.IsMCGHD M' ⊤ :=
  isMCGHD_iff.2 ⟨isCGHDIn_iff.2 (h.imp fun _ a ↦ ⟨M.isDevelopmentOf, a.isMorOn, a.injective.injOn, a.comp_eq⟩), fun _ _ ↦ le_top⟩

theorem isMCGHD_self (M : GHD E D) : M.IsMCGHD M ⊤ := isMCGHD_top (.refl M)

end GHD

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hd : 1 ≤ finrank ℝ F)

/-- **The flat initial data** `(F, ⟨·, ·⟩, 0)`, `d = dim F ≥ 1`. -/
def flatVacuumData : VacuumData.{u} F where
  carrier := F
  data := flatData F
  constraints := flatData_satisfiesVacuumConstraints F
  one_le_finrank := hd

/-- **Minkowski space with the slice `{t = 0}`**, a GHD of the flat data. -/
def minkowskiGHD : GHD (ℝ × F) (flatVacuumData F hd) where
  carrier := ℝ × F
  str := flatToVacuum F (minkowskiStr F)
  emb := graphMap (0 : F)
  isGHD := minkowski_isGHD F

variable {F}

/-- The half-space `{t < a}`, as an open subset of `minkowskiGHD F hd`. -/
def minkowskiGHDHalf (a : ℝ) : Opens (minkowskiGHD F hd).carrier := halfSpace F a

/-- **An instance of Def 2.4**: the half-space `{t < a}`, `a > 0`, is a CGHD of Minkowski space and itself. -/
theorem minkowskiGHD_halfSpace_isCGHDIn {a : ℝ} (ha : 0 < a) :
    (minkowskiGHD F hd).IsCGHDIn (minkowskiGHD F hd) (minkowskiGHDHalf hd a) :=
  GHD.isCGHDIn_iff.2 ⟨id, minkowski_halfSpace_isCommonGHD ha⟩

/-- **An instance of Def 3.5**: every boundary point `(a, x)` of the half-space corresponds to itself. -/
theorem minkowskiGHD_halfSpace_corresponding {a : ℝ} (ha : 0 < a) (x : F) :
    (minkowskiGHD F hd).IsCorrespondingBoundaryPoints (minkowskiGHD F hd) (minkowskiGHDHalf hd a) ((a, x) : ℝ × F) ((a, x) : ℝ × F) :=
  (GHD.isCorrespondingBoundaryPoints_iff_corresponds (M := minkowskiGHD F hd) (M' := minkowskiGHD F hd)
    (U := minkowskiGHDHalf hd a) (minkowski_halfSpace_isCommonGHD ha)).2 (minkowski_halfSpace_corresponds a x)

/-- **The half-space is not the maximal common development**; no hypothesis. -/
theorem minkowskiGHD_halfSpace_not_isMCGHD (a : ℝ) :
    ¬ (minkowskiGHD F hd).IsMCGHD (minkowskiGHD F hd) (minkowskiGHDHalf hd a) := fun h ↦ by
  have h1 := (GHD.isMCGHD_iff.1 h).2 ⊤ (GHD.isMCGHD_iff.1 (minkowskiGHD F hd).isMCGHD_self).1
  have h2 : ((a, 0) : ℝ × F) ∈ halfSpace F a := h1 (show ((a, 0) : ℝ × F) ∈ (⊤ : Opens (ℝ × F)) from trivial)
  exact lt_irrefl a h2

/-- **Minkowski space is the maximal GHD of the flat data**, under Theorem 2.6. With nothing cited: `minkowskiGHD_isMGHD_of_uniqueness`
(`Lorentz/VacuumUniqueness/Examples.lean`). -/
theorem minkowskiGHD_isMGHD (h : VacuumLocalTheory (ℝ × F) F) : (minkowskiGHD F hd).IsMGHD := fun M ↦
  GHD.isExtension_iff_isExtensionOf.2
    ((minkowski_isMaximalGHD (h.vacuumCommonDevelopment (minkowskiGHD F hd))).2 M.carrier M.str M.emb M.isGHD)

/-- The half-space `{t < a}`, `a > 0`, as a GHD of the flat data. -/
def halfSpaceGHD {a : ℝ} (ha : 0 < a) : GHD (ℝ × F) (flatVacuumData F hd) :=
  (minkowskiGHD F hd).restrict (minkowskiGHDHalf hd a) (minkowskiGHD_halfSpace_isCGHDIn hd ha).choose

/-- `{t < b}` is an extension of `{t < a}` exactly when `a ≤ b`. -/
theorem halfSpaceGHD_isExtension_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (halfSpaceGHD hd hb).IsExtension (halfSpaceGHD hd ha) ↔ a ≤ b := by
  refine (GHD.isExtension_restrict_iff _ _).trans ⟨fun h ↦ ?_, fun h z (hz : (z : ℝ × F).1 < a) ↦ lt_of_lt_of_le hz h⟩
  exact le_of_forall_lt fun c hc ↦ (h (show ((c, 0) : ℝ × F) ∈ halfSpace F a from hc) : ((c, 0) : ℝ × F) ∈ halfSpace F b)

/-- **Any two half-spaces are isometric as time-oriented spacetimes**, by a translation. -/
theorem halfSpaceGHD_exists_isometry {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ Φ : (halfSpaceGHD (F := F) hd ha).carrier ≃ₘ^∞⟮𝓘(ℝ, ℝ × F), 𝓘(ℝ, ℝ × F)⟯ (halfSpaceGHD (F := F) hd hb).carrier,
      (halfSpaceGHD hd ha).metric.IsIsometricMap (halfSpaceGHD hd hb).metric Φ ∧
        (halfSpaceGHD hd ha).orientation.PreservesTimeOrientation (halfSpaceGHD hd hb).orientation Φ := by
  let f : halfSpace F a → halfSpace F b := fun x ↦ ⟨x.1 + (b - a, 0), by
    have := x.2; change x.1.1 < a at this; change x.1.1 + (b - a) < b; linarith⟩
  have h1 : ((minkowskiTime F).restrict (halfSpace F a)).IsMorOn (minkowskiTime F) ∞ ⊤ (Subtype.val ∘ f) :=
    (TimeOrientation.IsMorOn.restrict_iff (f := fun x : ℝ × F ↦ x + (b - a, 0)) (by simp)).1
      (minkowski_translation_isMorOn (b - a, 0) ∞ (halfSpace F a))
  have h2 : (halfSpaceGHD hd ha).orientation.IsMorOn (halfSpaceGHD hd hb).orientation ∞ ⊤ f :=
    (TimeOrientation.IsMorOn.corestrict_iff (τM := minkowskiTime F) (by simp)).2 h1
  have h3 : Bijective f := by
    refine ⟨fun x y hxy ↦ Subtype.ext (add_right_cancel (congrArg Subtype.val hxy)), fun y ↦ ?_⟩
    refine ⟨⟨y.1 - (b - a, 0), ?_⟩, Subtype.ext (sub_add_cancel _ _)⟩
    have := y.2; change y.1.1 < b at this; change y.1.1 - (b - a) < a; linarith
  obtain ⟨Φ, hΦ⟩ := h2.toIsIsometricOn.exists_diffeomorph (by simp) h3
  rw [← hΦ] at h2
  exact ⟨Φ, (GHD.isMorOn_top_iff.1 h2).2⟩

/-- **Def 2.2 does not descend to the classes of the GHDs that are isometric as spacetimes only**: `N` and `N'` are isometric by a map that preserves the
time orientation, but not the embedding of the data; `M` is an extension of `N` and not of `N'`. So the isometries of Remark 2.5 (1) commute with
the embeddings of the data, as in Def 2.2 and `GHD.IsIsometric`. -/
theorem not_descends_without_data : ∃ M N N' : GHD (ℝ × F) (flatVacuumData F hd),
    (∃ Φ : N.carrier ≃ₘ^∞⟮𝓘(ℝ, ℝ × F), 𝓘(ℝ, ℝ × F)⟯ N'.carrier, N.metric.IsIsometricMap N'.metric Φ ∧
      N.orientation.PreservesTimeOrientation N'.orientation Φ) ∧ M.IsExtension N ∧ ¬ M.IsExtension N' :=
  ⟨halfSpaceGHD hd one_pos, halfSpaceGHD hd one_pos, halfSpaceGHD hd two_pos, halfSpaceGHD_exists_isometry hd _ _, .refl _,
    fun h ↦ absurd ((halfSpaceGHD_isExtension_iff hd _ _).1 h) (by norm_num)⟩

end Lorentz
