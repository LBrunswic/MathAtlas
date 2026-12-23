import Lorentz.VacuumGeometry.Complete
import Lorentz.ExtendIsometry.Examples

/-!
# Flat spacetimes: the maximal development with no hypothesis on the class; an example

Target T-loc-vacuum-geometry (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `flat_exists_isUniversal`, `flat_exists_common_extension`: **Theorems 2.8 and 2.7 over a spacetime, for the flat metrics**
  modelled on `ℝ × F`. The three hypotheses on the class are theorems (`isLocalClass_isLocallyIsometricTo`,
  `passesToOpens_isLocallyIsometricTo`, `localUniqueness_flat`).
* `minkowskiOpen_isUniversal`: **the maximal flat development of a causally convex open subset `W ⊇ {t = 0}` of Minkowski
  space is Minkowski space.**
* `minkowskiHalfSpace_isUniversal`: the half-space `{t < a}`, `a > 0`. Its maximal development is strictly larger.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `Ric = 0` | flat: locally isometric to Minkowski space |
| `IsLocalClass`, `PassesToOpens`, `LocalUniqueness` | proved |
| `M₀` globally hyperbolic with a Cauchy surface | carried in the theorems; proved in the examples |

## SCOPE (disclosed)

* The model space is `ℝ × F`, `F` a Euclidean space of finite dimension, `F = 0` included.
* `Causal.CBG.flat_cbg` of lean-causal is the analogue for another presentation of the flat spacetimes, by atlases whose changes
  of charts are affine isometries (linear part in `SO₀(1, d)`). There a form without the Cauchy surface as a hypothesis is proved too
  (`flat_cbg_gh`); here it is asked. The two geometries are not compared here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The smooth time-oriented flat spacetimes modelled on `ℝ × F`. -/
abbrev flatPreGeometry : Causal.CBG.PreGeometry.{u} :=
  classPreGeometry (E := ℝ × F) fun M _ _ _ g ↦ IsFlatMetric F M g

omit [FiniteDimensional ℝ F] in
theorem isLocalClass_flat : IsLocalClass.{u, u} (E := ℝ × F) ∞ ∞ fun M _ _ _ g ↦ IsFlatMetric F M g :=
  isLocalClass_isLocallyIsometricTo (minkowski F) (by simp)

omit [FiniteDimensional ℝ F] in
theorem passesToOpens_flat : PassesToOpens.{u, u} (E := ℝ × F) ∞ ∞ fun M _ _ _ g ↦ IsFlatMetric F M g :=
  passesToOpens_isLocallyIsometricTo (minkowski F) (by simp)

section Theorems

variable {F} {M₀ : Type u} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀] {s₀ : (flatPreGeometry F).Str M₀}

/-- **Theorem 2.7 over a flat spacetime**: two flat developments of `M₀` have a common extension. No hypothesis on local
uniqueness. -/
theorem flat_exists_common_extension (N₁ N₂ : Causal.CBG.Dev (flatPreGeometry F) s₀) :
    ∃ (Q : Causal.CBG.Dev (flatPreGeometry F) s₀) (f₁ : N₁.carrier → Q.carrier) (f₂ : N₂.carrier → Q.carrier),
      N₁.IsMorphism Q f₁ ∧ N₂.IsMorphism Q f₂ ∧ IsOpenEmbedding f₁ ∧ IsOpenEmbedding f₂ :=
  classDev_exists_common_extension (isLocalClass_flat F) (passesToOpens_flat F) (localUniqueness_flat (K := F))
    (by simp [finrank_prod, add_comm]) N₁ N₂

/-- **Theorem 2.8 over a flat spacetime**: a globally hyperbolic flat spacetime with a Cauchy surface has a maximal globally
hyperbolic flat development, unique up to a unique isomorphism. No hypothesis on local uniqueness. -/
theorem flat_exists_isUniversal (hG : ((flatPreGeometry F).causality s₀).GloballyHyperbolic) {S : Set M₀}
    (hS : ((flatPreGeometry F).causality s₀).IsCauchySurface S) :
    ∃ Q : Causal.CBG.Dev (flatPreGeometry F) s₀, Q.IsUniversal ∧
      ∀ Q' : Causal.CBG.Dev (flatPreGeometry F) s₀, Q'.IsUniversal →
        ∃! f : Q.carrier → Q'.carrier, Q.IsMorphism Q' f ∧
          ∃ g : Q'.carrier → Q.carrier, Q'.IsMorphism Q g ∧ g ∘ f = id ∧ f ∘ g = id :=
  classDev_exists_isUniversal (isLocalClass_flat F) (passesToOpens_flat F) (localUniqueness_flat (K := F))
    (by simp [finrank_prod, add_comm]) hG hS

end Theorems

/-! ### Open subsets of Minkowski space -/

/-- Minkowski space, as a flat spacetime. -/
def minkowskiStr : (flatPreGeometry F).Str (ℝ × F) :=
  ⟨minkowskiStructure F ∞ ∞, minkowski_isFlatMetric⟩

/-- An open subset of Minkowski space, as a flat spacetime. -/
def minkowskiOpenStr (W : Opens (ℝ × F)) : (flatPreGeometry F).Str W :=
  ⟨(minkowskiStr F).1.restrict W, (minkowskiStr F).2.restrict (passesToOpens_flat F) W⟩

theorem minkowskiStr_isGeodesicallyComplete : (minkowskiStr F).1.IsGeodesicallyComplete :=
  haveI := FiniteDimensional.complete ℝ F
  minkowski_expDomain

variable {F} {W : Opens (ℝ × F)} (hW : (minkowskiTime F).causality.CausallyConvexIn (W : Set (ℝ × F)) ⊤)
  (hSW : {z : ℝ × F | z.1 = 0} ⊆ W)

omit [FiniteDimensional ℝ F] in
theorem minkowskiOpenStr_causality : (flatPreGeometry F).causality (minkowskiOpenStr F W) =
    ((minkowskiTime F).causality.restrict W).toSubtype :=
  (minkowskiTime F).restrict_causality W

omit [FiniteDimensional ℝ F] in
theorem minkowskiOpenStr_isMor_val (W : Opens (ℝ × F)) :
    (flatPreGeometry F).IsMor (minkowskiOpenStr F W) (minkowskiStr F) ⊤ Subtype.val :=
  TimeOrientation.IsMorOn.val (minkowskiTime F) ∞ (by simp) W ⊤

include hW in
theorem minkowskiOpenStr_globallyHyperbolic :
    ((flatPreGeometry F).causality (minkowskiOpenStr F W)).GloballyHyperbolic := by
  haveI := FiniteDimensional.proper ℝ F
  rw [minkowskiOpenStr_causality]
  exact Causal.Causality.globallyHyperbolic_toSubtype (.of_causallyConvexIn
    ((minkowski_isCkMetric F ∞).a2Facts (τ := minkowskiTime F) (by simp) minkowskiTime_globallyHyperbolic).causallyArcConnected
    minkowskiTime_globallyHyperbolic hW)

include hW hSW in
/-- `{t = 0}` is a Cauchy surface of a causally convex `W` that contains it. -/
theorem minkowski_isCauchySurfaceOn_of_causallyConvexIn :
    (minkowskiTime F).causality.IsCauchySurfaceOn W {z : ℝ × F | z.1 = 0} :=
  Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn (B := ⊤) minkowskiTime_isCauchySurface hW hSW

include hW hSW in
theorem minkowskiOpen_connectedSpace : ConnectedSpace W := by
  have hS := minkowskiTime_isCauchySurface (F := F)
  have hWS := minkowski_isCauchySurfaceOn_of_causallyConvexIn hW hSW
  have h1 : IsPreconnected {z : ℝ × F | z.1 = 0} := (convex_hyperplane (𝕜 := ℝ) (f := (Prod.fst : ℝ × F → ℝ))
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 0).isPreconnected
  have h2 := Causal.Causality.isPreconnected_inf minkowskiTime_globallyHyperbolic.1
    (Causal.Causality.curvesExtend_of_t1_secondCountable _) hS hWS hWS
    (by rwa [inf_idem]) h1
  rw [inf_idem] at h2
  exact isConnected_iff_connectedSpace.1 ⟨⟨(0, 0), hSW rfl⟩, h2⟩

/-- **Minkowski space, as a development of its open subset `W`**, by the inclusion. -/
def minkowskiOpenDev : Causal.CBG.Dev (flatPreGeometry F) (minkowskiOpenStr F W) where
  carrier := ℝ × F
  str := minkowskiStr F
  emb := Subtype.val
  isCauchyEmbedding :=
    { globallyHyperbolic_source := minkowskiOpenStr_globallyHyperbolic hW
      globallyHyperbolic_target := minkowskiTime_globallyHyperbolic
      isEMorphism := classPreGeometry_isEMorphismOn (s := minkowskiOpenStr F W) (t := minkowskiStr F)
        (minkowskiOpenStr_isMor_val W)
      injective := Subtype.val_injective
      exists_cauchy := ⟨Subtype.val ⁻¹' {z : ℝ × F | z.1 = 0}, by
        rw [minkowskiOpenStr_causality]
        exact Causal.Causality.IsCauchySurfaceOn.toSubtype
          (minkowski_isCauchySurfaceOn_of_causallyConvexIn hW hSW), by
        have h : (Subtype.val : W → ℝ × F) '' (Subtype.val ⁻¹' {z : ℝ × F | z.1 = 0}) = {z : ℝ × F | z.1 = 0} := by
          exact image_preimage_eq_of_subset fun z hz ↦ ⟨⟨z, hSW hz⟩, rfl⟩
        rw [h]
        exact minkowskiTime_isCauchySurface⟩ }
  isMor := minkowskiOpenStr_isMor_val W

/-- **The maximal flat development of a causally convex open `W ⊇ {t = 0}` of Minkowski space is Minkowski space.** -/
theorem minkowskiOpen_isUniversal : (minkowskiOpenDev hW hSW).IsUniversal := by
  haveI := minkowskiOpen_connectedSpace hW hSW
  exact classDev_isUniversal_of_isGeodesicallyComplete (isLocalClass_flat F) (passesToOpens_flat F)
    (localUniqueness_flat (K := F)) (by simp [finrank_prod, add_comm]) _ (minkowskiStr_isGeodesicallyComplete F)

omit [FiniteDimensional ℝ F] in
theorem halfSpace_causallyConvexIn (a : ℝ) :
    (minkowskiTime F).causality.CausallyConvexIn (halfSpace F a : Set (ℝ × F)) ⊤ := by
  refine ⟨fun _ _ ↦ trivial, fun x _ z hz y hy ↦ ?_⟩
  have h3 := minkowskiTime_norm_le_of_le (Causal.Causality.mem_diamond.1 hy).2
  have hz : z.1 < a := hz
  change y.1 < a
  linarith [norm_nonneg (z.2 - y.2)]

/-- **The half-space `{t < a}`, `a > 0`: every hypothesis holds, and the maximal development is strictly larger.** The
half-space is globally hyperbolic with a Cauchy surface; Minkowski space is its maximal flat development; the inclusion is
not onto, so the half-space is not its own maximal development. -/
theorem minkowskiHalfSpace_isUniversal {a : ℝ} (ha : 0 < a) :
    ∃ hS : {z : ℝ × F | z.1 = 0} ⊆ halfSpace F a,
      ((flatPreGeometry F).causality (minkowskiOpenStr F (halfSpace F a))).GloballyHyperbolic ∧
      ((flatPreGeometry F).causality (minkowskiOpenStr F (halfSpace F a))).IsCauchySurface
        (Subtype.val ⁻¹' {z : ℝ × F | z.1 = 0}) ∧
      (minkowskiOpenDev (halfSpace_causallyConvexIn a) hS).IsUniversal ∧
      ¬ Surjective (minkowskiOpenDev (halfSpace_causallyConvexIn a) hS).emb := by
  have hS : {z : ℝ × F | z.1 = 0} ⊆ halfSpace F a := fun z hz ↦ by
    change z.1 < a; rw [show z.1 = 0 from hz]; exact ha
  have hc := halfSpace_causallyConvexIn (F := F) a
  refine ⟨hS, minkowskiOpenStr_globallyHyperbolic hc, ?_, minkowskiOpen_isUniversal hc hS, fun h ↦ ?_⟩
  · rw [minkowskiOpenStr_causality]
    exact Causal.Causality.IsCauchySurfaceOn.toSubtype (minkowski_isCauchySurfaceOn_of_causallyConvexIn hc hS)
  · obtain ⟨x, hx⟩ := h ((a, 0) : ℝ × F)
    have h1 : x.1.1 < a := x.2
    have h2 : x.1.1 = a := congrArg Prod.fst hx
    linarith

end Lorentz
