import Lorentz.MaxwellGauge.Field
import Causal.Model.StaticCauchy

/-!
# The potential of Maxwell is determined up to gauge, in every dimension

Target `T-lor-maxwell-gauge` (`programme/roadmap.toml`; `programme/pde/QUESTIONS.md`, Q7, « first step »). **No label is marked**: there is no label.

The theorems of `Causal.PotentialGauge`, without hypothesis on the field: `MaxwellGauge.Field` proves it.

* **`maxwell_fieldDeterminedByPast`**: the hypothesis `hF` of `Causal.PotentialGauge.maxwell_exists_gauge`, for the light cones of `ℝ × ℝⁿ` (`minkowskiPair n`) and every faster causality,
  the cones of `static_hypotheses` for instance (`minkowski_leNested_static`).
* **`maxwell_exists_gauge_light`**: two solutions of `d*dA = 0` on `ℝ × ℝⁿ` which are equivalent near a closed `S`, not reached again, are equivalent near `D⁺(S)`.
  **`maxwell_exists_gauge_of_slice`**: if they are equivalent near `{t = t₀}`, they are equivalent on `ℝ × ℝⁿ`, by a function which extends the given one.
* The same on `ℝ × F` with a source `J`: **`exists_gauge_futureDomain`**, `exists_gauge_pastDomain`, **`exists_gauge_of_slice`**; `exists_gauge_of_subset_slice`, for a closed subset of a slice,
  where nothing is left to check on `S`.
* `light_hypotheses`, `light_isCausal`, `light_isCauchySurface_slice`, `light_notReachedAgain`: what the theorems ask of the causality and of `S`.
* `F` Euclidean: `lightPair_orthonormal`, the light cones are `‖dx‖ ≤ dt`; `maxwellPotentialEquation_orthonormal`, the equation does not depend on the orthonormal basis;
  `exists_gauge_ball`, a ball and its domain of dependence.

## Hypothesis checklist

| the target | here |
|---|---|
| `ℝ × ℝⁿ`, `n ≥ 1` | ⚠ weakened: every `n`, and `ℝ × F`, `F` a normed space of finite dimension with a basis taken as orthonormal |
| the hypotheses of `maxwell_exists_gauge` on `S`: closed, not reached again | ✓ carried; proved for the closed subsets of a slice |
| « near the slice » | ✓ on an open set which contains it; no uniform size is asked |
| a source | ✓ any `J`, the same for the two potentials |

## SCOPE (disclosed)

* The potentials and the changes of gauge are of class `C^∞`, as in `Causal.Model.DeterminationGauge`.
* The data are an equivalence on an open neighbourhood of `S`, and not initial data on `S` (`E` and `B` on the slice).
* `F` is a vector space: no manifold, no curved metric.
* In `exists_gauge_of_subset_slice` the two functions `χ`, for `D⁺(S)` and `D⁻(S)`, are not glued.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace
open Causal (Causality Equation ConePair IsCone IsRegularCone staticCausality speedCausality speedScale StaticCurve slopePair slopeClosed slopeOpen constPair
  constPair_le_iff_of_convex constPair_causality_eq)
open Causal.PdeNegative (curvature maxwellEquation)
open Causal.PotentialGauge

set_option maxSynthPendingDepth 3

noncomputable section

/-! ### Constant cones -/

namespace Causal.PotentialGauge

universe u

section Const

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω K : Set V} {hΩ : IsCone Ω} {ho : IsOpen Ω} {hK : IsCone K}
  {hr : K = univ ∨ IsRegularCone K} {hcl : IsClosed (K ∪ {0})} {hΩK : Ω ⊆ K}

/-- **For constant cones `≤` is locally closed.** -/
theorem constPair_smallClosedLe : (constPair Ω K hΩ ho hK hr hcl hΩK).causality.SmallClosedLe := fun p N hp ↦ by
  obtain ⟨r, hr', hb⟩ := Metric.isOpen_iff.1 N.isOpen p hp
  refine ⟨⟨Metric.ball p r, Metric.isOpen_ball⟩, hb, Metric.mem_ball_self hr', ?_⟩
  rintro ⟨x, y⟩ ⟨hxy, hx, hy⟩
  refine (constPair_le_iff_of_convex (convex_ball p r)).2 ⟨hx, hy, ?_⟩
  have h1 : IsClosed {z : V × V | z.2 - z.1 ∈ K ∪ {0}} := hcl.preimage (by fun_prop)
  exact closure_minimal (fun z hz ↦ ((constPair_le_iff_of_convex (convex_ball p r)).1 hz).2.2) h1 hxy

/-- On the whole space, `x ≤ y` if and only if `y - x ∈ K ∪ {0}`. -/
theorem constPair_le_top_iff {x y : V} : (constPair Ω K hΩ ho hK hr hcl hΩK).causality.le ⊤ x y ↔ y - x ∈ K ∪ {0} :=
  (constPair_le_iff_of_convex convex_univ).trans ⟨fun h ↦ h.2.2, fun h ↦ ⟨trivial, trivial, h⟩⟩

end Const

/-- **The static causality of speed `L` over a normed space is the causality of the cones `‖dx‖ ≤ L dt`.** -/
theorem slopePair_causality_eq_speed {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ} (hL : 0 < L) :
    (slopePair F L L hL le_rfl).causality = speedCausality F L hL := by
  refine constPair_causality_eq (fun U hU x y ↦ ?_) (fun U hU x y ↦ ?_)
  · rw [slopeClosed_union_zero]
    constructor
    · intro h
      exact ⟨Precausality.le_mem_left _ h, Precausality.le_mem_right _ h, by
        have := speedCausality_le_top_iff.1 (Precausality.le_mono _ le_top h)
        rwa [dist_comm, dist_eq_norm] at this⟩
    · rintro ⟨hx, hy, h⟩
      have h' : ‖y.2 - x.2‖ ≤ L * (y.1 - x.1) := h
      rcases (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h') hL).eq_or_lt with he | hlt
      · have : x = y := Prod.ext (sub_eq_zero.1 he.symm).symm (by
          rw [← he, mul_zero] at h'; exact (sub_eq_zero.1 (norm_le_zero_iff.1 h')).symm)
        subst this; exact Precausality.le_refl _ hx
      · exact speedCausality_le_iff.2 ⟨(sub_pos.1 hlt).le, static_segment hU hx hy (sub_pos.1 hlt) h'⟩
  · constructor
    · intro h
      refine ⟨Precausality.lt_mem_left _ h, Precausality.lt_mem_right _ h, ?_⟩
      obtain ⟨h1, k, hk, γ, h2, h3, h4⟩ := speedCausality_lt_iff.1 h
      have h5 := h4.lip y.1 ⟨h1.le, le_rfl⟩ x.1 ⟨le_rfl, h1.le⟩
      rw [h2, h3, dist_eq_norm, abs_of_pos (sub_pos.2 h1)] at h5
      exact h5.trans_lt (mul_lt_mul_of_pos_right hk (sub_pos.2 h1))
    · rintro ⟨hx, hy, h⟩
      have h' : ‖y.2 - x.2‖ < L * (y.1 - x.1) := h
      have hlt : 0 < y.1 - x.1 := pos_of_mul_pos_right ((norm_nonneg _).trans_lt h') hL.le
      exact speedCausality_lt_iff.2 ⟨sub_pos.1 hlt, _, (div_lt_iff₀ hlt).2 h', static_segment hU hx hy (sub_pos.1 hlt)
        (L := ‖y.2 - x.2‖ / (y.1 - x.1)) (by rw [div_mul_cancel₀ _ hlt.ne'])⟩

/-- **The slices `{t = t₀}` are Cauchy surfaces at every speed.** -/
theorem speed_isCauchySurface_slice {X : Type u} [MetricSpace X] [GeodesicSpace X] [CompleteSpace X] {L : ℝ} (hL : 0 < L) (t₀ : ℝ) :
    (speedCausality X L hL).IsCauchySurface {p : ℝ × X | p.1 = t₀} := by
  have h := (isCausalIso_speedScale X hL).isCauchySurface_image_iff.1 (staticCausality.isCauchySurface_slice (X := X) (L * t₀))
  convert h using 1
  ext p
  constructor
  · intro hp
    have hp : p.1 = t₀ := hp
    exact ⟨(L * p.1, p.2), by simp [hp], by rw [speedScale_apply, inv_mul_cancel_left₀ hL.ne']⟩
  · rintro ⟨q, hq, rfl⟩
    have hq : q.1 = L * t₀ := hq
    simp [speedScale_apply, hq, hL.ne']

end Causal.PotentialGauge

namespace SymmetricHyperbolic.Maxwell

universe u v

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type v} [Fintype ι] (b : Basis ι ℝ F)

/-! ### The causality of the light cones -/

theorem light_le_top_iff {p q : ℝ × F} : (lightPair b).causality.le ⊤ p q ↔ ‖toEuclid b (q.2 - p.2)‖ ≤ q.1 - p.1 := by
  refine constPair_le_top_iff.trans ?_
  have h := Causal.slopeClosed_union_zero (F := EuclideanSpace ℝ ι) 1
  have h1 : q - p ∈ toMinkowski b ⁻¹' slopeClosed (EuclideanSpace ℝ ι) 1 ∪ {0} ↔ toMinkowski b (q - p) ∈ slopeClosed (EuclideanSpace ℝ ι) 1 ∪ {0} := by
    simp only [mem_union, mem_preimage, mem_singleton_iff, EmbeddingLike.map_eq_zero_iff]
  rw [h1, h]
  simp [toMinkowski_apply]

theorem light_fst_le {p q : ℝ × F} (h : (lightPair b).causality.le ⊤ p q) : p.1 ≤ q.1 :=
  sub_nonneg.1 ((norm_nonneg _).trans ((light_le_top_iff b).1 h))

theorem light_eq_of_fst_le {p q : ℝ × F} (h : (lightPair b).causality.le ⊤ p q) (h' : q.1 ≤ p.1) : p = q := by
  have h1 := (light_le_top_iff b).1 h
  have h2 : toEuclid b (q.2 - p.2) = 0 := norm_le_zero_iff.1 (h1.trans (sub_nonpos.2 h'))
  have h3 : q.2 - p.2 = 0 := (EmbeddingLike.map_eq_zero_iff (f := toEuclid b)).1 h2
  exact Prod.ext (le_antisymm (light_fst_le b h) h') (sub_eq_zero.1 h3).symm

theorem light_isCausal : (lightPair b).causality.IsCausal := fun _ _ h h' ↦ light_eq_of_fst_le b h (light_fst_le b h')

theorem light_nonempty : (toMinkowski b ⁻¹' slopeClosed (EuclideanSpace ℝ ι) 1).Nonempty :=
  ⟨(1, 0), fun h ↦ one_ne_zero (congrArg Prod.fst h), by simp [toMinkowski_apply]⟩

/-- **The light cones have all the properties which the theorems of `Causal.DeterminationGauge` ask.** -/
theorem light_hypotheses : (lightPair b).causality.CausallyArcConnected ∧ (lightPair b).causality.SmallClosedLe ∧ (lightPair b).causality.ConnectedBefore ∧
    (lightPair b).causality.dual.ConnectedBefore ∧
    (∀ (U : Opens (ℝ × F)) (p : ℝ × F), p ∈ U → ∃ y, (lightPair b).causality.le U y p ∧ y ≠ p) ∧
    ∀ (U : Opens (ℝ × F)) (p : ℝ × F), p ∈ U → ∃ y, (lightPair b).causality.le U p y ∧ y ≠ p :=
  ⟨(lightPair b).causality_causallyArcConnected, constPair_smallClosedLe, constPair_connectedBefore (isRegularCone_light b),
    constPair_dual_connectedBefore (isRegularCone_light b), fun U p hp ↦ (constPair_exists_past (isRegularCone_light b) (light_nonempty b) U p hp).1,
    fun U p hp ↦ (constPair_exists_past (isRegularCone_light b) (light_nonempty b) U p hp).2⟩

/-- The light cones are in the cones `‖dx‖ ≤ L dt` of the norm of `F`, for `L` large. -/
theorem exists_light_leNested_speed : ∃ (L : ℝ) (hL : 0 < L), (lightPair b).causality.LeNested (speedCausality F L hL) := by
  refine ⟨‖((toEuclid b).symm : EuclideanSpace ℝ ι →L[ℝ] F)‖ + 1, by positivity, ?_⟩
  rw [← slopePair_causality_eq_speed]
  refine ConePair.leNested_of_subset ?_
  rintro ⟨p, v⟩ hv
  obtain ⟨h1, h2⟩ := (mem_lightPair b).1 hv
  refine ⟨h1, ?_⟩
  change ‖v.2‖ ≤ (‖((toEuclid b).symm : EuclideanSpace ℝ ι →L[ℝ] F)‖ + 1) * v.1
  have h3 := ((toEuclid b).symm : EuclideanSpace ℝ ι →L[ℝ] F).le_opNorm (toEuclid b v.2)
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h3
  have h4 : 0 ≤ v.1 := (norm_nonneg _).trans h2
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg ((toEuclid b).symm : EuclideanSpace ℝ ι →L[ℝ] F))]

/-- **The slices `{t = t₀}` are Cauchy surfaces for the light cones.** -/
theorem light_isCauchySurface_slice (t₀ : ℝ) : (lightPair b).causality.IsCauchySurface {p : ℝ × F | p.1 = t₀} := by
  haveI := b.finiteDimensional_of_finite
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨L, hL, h⟩ := exists_light_leNested_speed b
  obtain ⟨h1, h2, -, -, h5, h6⟩ := light_hypotheses b
  refine Causality.isCauchySurface_of_leNested h h1 ⟨?_, ?_⟩ h2 ?_ (speed_isCauchySurface_slice hL t₀)
  · exact Causality.noPastEndpoint_iff.2 fun x ↦ (h5 ⊤ x trivial).imp fun y hy ↦ ⟨hy.2, hy.1⟩
  · exact Causality.noFutureEndpoint_iff.2 fun x ↦ (h6 ⊤ x trivial).imp fun y hy ↦ ⟨hy.2, hy.1⟩
  · intro x y hxy hyx
    have h3 := Causal.speedCausality_le_top_iff.1 hxy
    have h4 := Causal.speedCausality_le_top_iff.1 hyx
    have h7 : x.1 ≤ y.1 := sub_nonneg.1 (nonneg_of_mul_nonneg_right (dist_nonneg.trans h3) hL)
    have h8 : y.1 ≤ x.1 := sub_nonneg.1 (nonneg_of_mul_nonneg_right (dist_nonneg.trans h4) hL)
    have h9 := le_antisymm h7 h8
    rw [h9, sub_self, mul_zero] at h3
    exact Prod.ext h9 (dist_le_zero.1 h3)

theorem light_Jplus_slice (t₀ : ℝ) : (lightPair b).causality.Jplus ⊤ {p : ℝ × F | p.1 = t₀} = {p | t₀ ≤ p.1} := by
  ext p
  constructor
  · rintro ⟨q, hq, h⟩
    have hq : q.1 = t₀ := hq
    exact hq ▸ light_fst_le b h
  · intro hp
    have hp : t₀ ≤ p.1 := hp
    exact ⟨(t₀, p.2), rfl, (light_le_top_iff b).2 (by simpa using hp)⟩

theorem light_Jminus_slice (t₀ : ℝ) : (lightPair b).causality.Jminus ⊤ {p : ℝ × F | p.1 = t₀} = {p | p.1 ≤ t₀} := by
  ext p
  constructor
  · rintro ⟨q, hq, h⟩
    have hq : q.1 = t₀ := hq
    exact hq ▸ light_fst_le b h
  · intro hp
    have hp : p.1 ≤ t₀ := hp
    exact ⟨(t₀, p.2), rfl, (light_le_top_iff b).2 (by simpa using hp)⟩

/-- **A subset of a slice `{t = t₀}` is not reached again**, from its two domains of dependence. -/
theorem light_notReachedAgain {S : Set (ℝ × F)} {t₀ : ℝ} (h : S ⊆ {p | p.1 = t₀}) :
    (lightPair b).causality.NotReachedAgain S ∧ (lightPair b).causality.dual.NotReachedAgain S := by
  haveI := b.finiteDimensional_of_finite
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  constructor
  · refine fun s hs ↦ ⟨⊤, trivial, fun y hy hys ↦ ?_⟩
    have h1 : closure ((lightPair b).causality.futureDomain ⊤ S \ S) ⊆ {p | t₀ ≤ p.1} := closure_minimal (fun p hp ↦ by
      obtain ⟨q, hq, hqp⟩ := Causality.futureDomain_subset_Jplus hp.1
      have hq' : q.1 = t₀ := h hq
      exact hq' ▸ light_fst_le b hqp) (isClosed_le continuous_const continuous_fst)
    have hs' : s.1 = t₀ := h hs
    exact light_eq_of_fst_le b hys (hs' ▸ h1 hy)
  · refine fun s hs ↦ ⟨⊤, trivial, fun y hy hys ↦ ?_⟩
    have h1 : closure ((lightPair b).causality.dual.futureDomain ⊤ S \ S) ⊆ {p | p.1 ≤ t₀} := closure_minimal (fun p hp ↦ by
      obtain ⟨q, hq, hqp⟩ := Causality.futureDomain_subset_Jplus hp.1
      have hq' : q.1 = t₀ := h hq
      exact hq' ▸ light_fst_le b (show (lightPair b).causality.le ⊤ p q from hqp)) (isClosed_le continuous_fst continuous_const)
    have hs' : s.1 = t₀ := h hs
    have hys' : (lightPair b).causality.le ⊤ s y := hys
    exact (light_eq_of_fst_le b hys' (hs' ▸ h1 hy)).symm

/-! ### The theorems -/

section Theorems

variable {b} {J : ℝ × F → ℝ × F → ℝ} {A A' : ℝ × F → (ℝ × F) →L[ℝ] ℝ}

/-- **Maxwell's potential is determined by the past up to gauge**, for the light cones, in every dimension and with every source `J`. Two potentials `A`, `A'` of class `C^∞`, solutions of
`d*dA = J`, with `A' = A + dχ₀` near a closed set `S` which is not reached again: then `A' = A + dχ` on a neighbourhood of `D⁺(S)`, with `χ = χ₀` near `S`.
Nothing is assumed on the field. -/
theorem exists_gauge_futureDomain (hA : (maxwellPotentialEquation b J).IsSolution A) (hA' : (maxwellPotentialEquation b J).IsSolution A') {S : Set (ℝ × F)} (hS : IsClosed S)
    (hSr : (lightPair b).causality.NotReachedAgain S) {O₀ : Opens (ℝ × F)} (hO₀ : S ⊆ O₀) {χ₀ : ℝ × F → ℝ}
    (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ (O : Opens (ℝ × F)) (χ : ℝ × F → ℝ), (lightPair b).causality.futureDomain ⊤ S ⊆ O ∧ (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A' z = A z + fderiv ℝ χ z) ∧
      ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ := by
  haveI := b.finiteDimensional_of_finite
  obtain ⟨h1, h2, h3, -, h5, -⟩ := light_hypotheses b
  exact exists_gauge_of_futureDomain h1 h2 h3 h5 (fieldDeterminedByPast (fun _ _ _ h ↦ h) hA).1 hA hA' hS hSr hO₀ hχ₀

/-- **The same towards the past**: on a neighbourhood of `D⁻(S)`. -/
theorem exists_gauge_pastDomain (hA : (maxwellPotentialEquation b J).IsSolution A) (hA' : (maxwellPotentialEquation b J).IsSolution A') {S : Set (ℝ × F)} (hS : IsClosed S)
    (hSr : (lightPair b).causality.dual.NotReachedAgain S) {O₀ : Opens (ℝ × F)} (hO₀ : S ⊆ O₀) {χ₀ : ℝ × F → ℝ}
    (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ (O : Opens (ℝ × F)) (χ : ℝ × F → ℝ), (lightPair b).causality.pastDomain ⊤ S ⊆ O ∧ (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A' z = A z + fderiv ℝ χ z) ∧
      ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ := by
  haveI := b.finiteDimensional_of_finite
  obtain ⟨h1, h2, -, h4, -, h6⟩ := light_hypotheses b
  exact exists_gauge_of_futureDomain (C := (lightPair b).causality.dual) (Causality.dual_causallyArcConnectedOn.2 h1) h2.dual h4 h6 (fieldDeterminedByPast (fun _ _ _ h ↦ h) hA).2 hA hA' hS hSr hO₀ hχ₀

/-- **For a closed subset `S` of a slice `{t = t₀}`**, a ball for instance, no hypothesis on `S` is left: an equivalence given near `S` extends to a neighbourhood of `D⁺(S)`, and to one of
`D⁻(S)`. -/
theorem exists_gauge_of_subset_slice (hA : (maxwellPotentialEquation b J).IsSolution A) (hA' : (maxwellPotentialEquation b J).IsSolution A') {S : Set (ℝ × F)} (hS : IsClosed S)
    {t₀ : ℝ} (hSt : S ⊆ {p | p.1 = t₀}) {O₀ : Opens (ℝ × F)} (hO₀ : S ⊆ O₀) {χ₀ : ℝ × F → ℝ} (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    (∃ (O : Opens (ℝ × F)) (χ : ℝ × F → ℝ), (lightPair b).causality.futureDomain ⊤ S ⊆ O ∧ (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A' z = A z + fderiv ℝ χ z) ∧
      ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀) ∧
    ∃ (O : Opens (ℝ × F)) (χ : ℝ × F → ℝ), (lightPair b).causality.pastDomain ⊤ S ⊆ O ∧ (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A' z = A z + fderiv ℝ χ z) ∧
      ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ :=
  ⟨exists_gauge_futureDomain hA hA' hS (light_notReachedAgain b hSt).1 hO₀ hχ₀, exists_gauge_pastDomain hA hA' hS (light_notReachedAgain b hSt).2 hO₀ hχ₀⟩

/-- **Maxwell's potential on the whole of `ℝ × F` is determined by the slice `{t = t₀}` up to gauge**, in every dimension and with every source `J`: if `A' = A + dχ₀` near the slice, then
`A' = A + dχ` everywhere, with `χ` of class `C^∞` and equal to `χ₀` near the slice. -/
theorem exists_gauge_of_slice (hA : (maxwellPotentialEquation b J).IsSolution A) (hA' : (maxwellPotentialEquation b J).IsSolution A') (t₀ : ℝ) {O₀ : Opens (ℝ × F)}
    (hO₀ : {p : ℝ × F | p.1 = t₀} ⊆ O₀) {χ₀ : ℝ × F → ℝ} (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ χ : ℝ × F → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, A' z = A z + fderiv ℝ χ z) ∧ ∀ s, s.1 = t₀ → χ =ᶠ[𝓝 s] χ₀ := by
  haveI := b.finiteDimensional_of_finite
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := light_hypotheses b
  obtain ⟨hF, hF'⟩ := fieldDeterminedByPast (fun _ _ _ h ↦ h) hA
  exact exists_gauge_of_isCauchySurface h1 h2 (light_isCausal b) h3 h4 h5 h6 hF hF' hA hA' (light_isCauchySurface_slice b t₀)
    (by rw [light_Jplus_slice]; exact isClosed_le continuous_const continuous_fst) (by rw [light_Jminus_slice]; exact isClosed_le continuous_fst continuous_const) hO₀ hχ₀

end Theorems

/-! ### `ℝ × ℝⁿ`, in the vocabulary of `Causal.Model.DeterminationGauge` -/

section Coordinates

variable {n : ℕ} {A A' : ℝ × (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ}

/-- **The light cones of `ℝ × ℝⁿ`**, `|x|² = ∑ xᵢ² ≤ t²`, `t > 0`, on the space `ℝ × (Fin n → ℝ)` of `Causal.PdeNegative.maxwellEquation`. -/
abbrev minkowskiPair (n : ℕ) : ConePair (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)) := lightPair (Pi.basisFun ℝ (Fin n))

theorem mem_minkowskiPair {p v : ℝ × (Fin n → ℝ)} :
    (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ))) ∈ (minkowskiPair n).causal.carrier ↔ v ≠ 0 ∧ √(∑ i, v.2 i ^ 2) ≤ v.1 := by
  rw [mem_lightPair, EuclideanSpace.norm_eq]
  simp [toEuclid_apply]

/-- **The hypothesis of `Causal.PotentialGauge.maxwell_exists_gauge` holds**, for the past and for the future, in every dimension, for the light cones and for every faster causality. -/
theorem maxwell_fieldDeterminedByPast {C : Causality (ℝ × (Fin n → ℝ))} (hC : (minkowskiPair n).causality.LeNested C) (hA : (maxwellEquation n).IsSolution A) :
    FieldDeterminedByPast C (maxwellEquation n) A ∧ FieldDeterminedByPast C.dual (maxwellEquation n) A := by
  rw [maxwellEquation_eq] at hA ⊢
  exact fieldDeterminedByPast hC hA

/-- The cones `‖dx‖ ≤ dt` of `static_hypotheses`, where `‖·‖` is the maximum of the coordinates, contain the light cones: they determine the field too. -/
theorem minkowski_leNested_static : (minkowskiPair n).causality.LeNested (staticCausality (Fin n → ℝ)) := by
  rw [← slopePair_causality_eq_static]
  refine ConePair.leNested_of_subset ?_
  rintro ⟨p, v⟩ hv
  obtain ⟨h1, h2⟩ := (mem_lightPair _).1 hv
  refine ⟨h1, ?_⟩
  change ‖v.2‖ ≤ 1 * v.1
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h2)).2 fun i ↦ le_trans ?_ h2
  exact PiLp.norm_apply_le (toEuclid (Pi.basisFun ℝ (Fin n)) v.2) i

/-- **`Causal.PotentialGauge.maxwell_exists_gauge` without hypothesis on the field**: the light cones of `ℝ × ℝⁿ`, every `n`. -/
theorem maxwell_exists_gauge_light (hA : (maxwellEquation n).IsSolution A) (hA' : (maxwellEquation n).IsSolution A') {S : Set (ℝ × (Fin n → ℝ))} (hS : IsClosed S)
    (hSr : (minkowskiPair n).causality.NotReachedAgain S) {O₀ : Opens (ℝ × (Fin n → ℝ))} (hO₀ : S ⊆ O₀) {χ₀ : ℝ × (Fin n → ℝ) → ℝ}
    (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ (O : Opens (ℝ × (Fin n → ℝ))) (χ : ℝ × (Fin n → ℝ) → ℝ), (minkowskiPair n).causality.futureDomain ⊤ S ⊆ O ∧
      (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A' z = A z + fderiv ℝ χ z) ∧ ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := light_hypotheses (Pi.basisFun ℝ (Fin n))
  exact maxwell_exists_gauge h1 h2 h3 h5 (maxwell_fieldDeterminedByPast (fun _ _ _ h ↦ h) hA).1 hA hA' hS hSr hO₀ hχ₀

/-- **Maxwell's potential in `ℝ × ℝⁿ` is determined by an initial slice up to gauge, for every `n`.** For `n = 1` it is `Causal.PotentialGauge.maxwell_one_exists_gauge`. -/
theorem maxwell_exists_gauge_of_slice (hA : (maxwellEquation n).IsSolution A) (hA' : (maxwellEquation n).IsSolution A') (t₀ : ℝ) {O₀ : Opens (ℝ × (Fin n → ℝ))}
    (hO₀ : {p : ℝ × (Fin n → ℝ) | p.1 = t₀} ⊆ O₀) {χ₀ : ℝ × (Fin n → ℝ) → ℝ} (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ χ : ℝ × (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, A' z = A z + fderiv ℝ χ z) ∧ ∀ s, s.1 = t₀ → χ =ᶠ[𝓝 s] χ₀ := by
  rw [maxwellEquation_eq] at hA hA'
  exact exists_gauge_of_slice hA hA' t₀ hO₀ hχ₀

end Coordinates

/-! ### A Euclidean space -/

section Euclidean

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type v} [Fintype ι] (b : OrthonormalBasis ι ℝ F)

theorem norm_toEuclid (x : F) : ‖toEuclid b.toBasis x‖ = ‖x‖ := by
  have h : toEuclid b.toBasis x = b.repr x := by ext i; rw [toEuclid_apply, b.coe_toBasis_repr_apply]
  rw [h, b.repr.norm_map]

/-- **For an orthonormal basis of a Euclidean space, the light cones are `‖dx‖ ≤ dt`.** They do not depend on the basis. -/
theorem lightPair_orthonormal : lightPair b.toBasis = slopePair F 1 1 one_pos le_rfl := by
  have h1 : toMinkowski b.toBasis ⁻¹' slopeOpen (EuclideanSpace ℝ ι) 1 = slopeOpen F 1 := by
    ext v; simp [slopeOpen, toMinkowski_apply, norm_toEuclid]
  have h2 : toMinkowski b.toBasis ⁻¹' slopeClosed (EuclideanSpace ℝ ι) 1 = slopeClosed F 1 := by
    ext v
    simp only [slopeClosed, mem_preimage, mem_setOf_eq, ne_eq, EmbeddingLike.map_eq_zero_iff]
    simp [toMinkowski_apply, norm_toEuclid]
  simp only [lightPair, slopePair, h1, h2]

theorem lightPair_orthonormal_causality : (lightPair b.toBasis).causality = staticCausality F := by
  rw [lightPair_orthonormal, slopePair_causality_eq_static]

/-- **The divergence does not depend on the orthonormal basis**, nor does Maxwell's equation: `maxwellPotentialEquation_orthonormal`. -/
theorem divergence_orthonormal {κ : Type*} [Fintype κ] (b' : OrthonormalBasis κ ℝ F) {G : ℝ × F → ℝ × F → ℝ × F → ℝ} {z : ℝ × F} (hG : ∀ y, IsTwoForm (G y))
    (hd : ∀ v w, DifferentiableAt ℝ (fun y ↦ G y v w) z) (w : ℝ × F) : divergence b.toBasis G z w = divergence b'.toBasis G z w := by
  have a1 : ∀ x y w, (fun y' ↦ G y' (0, x + y) w) = fun y' ↦ G y' (0, x) w + G y' (0, y) w := fun x y w ↦ funext fun y' ↦ by
    rw [← (hG y').add_left]; simp
  have a2 : ∀ (c : ℝ) x w, (fun y' ↦ G y' (0, c • x) w) = fun y' ↦ c * G y' (0, x) w := fun c x w ↦ funext fun y' ↦ by
    rw [← (hG y').smul_left]; simp
  have a3 : ∀ x y : F, ((0 : ℝ), x + y) = (0, x) + (0, y) := fun x y ↦ by simp
  have a4 : ∀ (c : ℝ) (x : F), ((0 : ℝ), c • x) = c • ((0 : ℝ), x) := fun c x ↦ by simp
  let B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x x' ↦ fderiv ℝ (fun y ↦ G y (0, x') w) z (0, x)) (fun x y x' ↦ by rw [a3, map_add])
    (fun c x x' ↦ by rw [a4, map_smul]) (fun x x' y' ↦ by rw [a1, fderiv_fun_add (hd _ _) (hd _ _)]; rfl)
    (fun c x x' ↦ by rw [a2, fderiv_const_mul (hd _ _)]; rfl)
  have key : ∑ i, B (b i) (b i) = ∑ j, B (b' j) (b' j) := by
    have h1 : ∀ i, B (b i) (b i) = ∑ j, ⟪b i, b' j⟫ * B (b' j) (b i) := fun i ↦ by
      have h3 := congrArg (fun x ↦ B x (b i)) (b'.sum_repr' (b i))
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h3
      exact h3.symm.trans (Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm])
    have h2 : ∀ j, B (b' j) (b' j) = ∑ i, ⟪b i, b' j⟫ * B (b' j) (b i) := fun j ↦ by
      have h3 := congrArg (B (b' j)) (b.sum_repr' (b' j))
      simp only [map_sum, map_smul, smul_eq_mul] at h3
      exact h3.symm
    simp only [h1, h2]
    exact Finset.sum_comm
  have h1 : ∀ x : F, fderiv ℝ (fun y ↦ G y (0, x) w) z (0, x) = B x x := fun _ ↦ rfl
  simp only [divergence, OrthonormalBasis.coe_toBasis, h1, key]

/-- **On a Euclidean space Maxwell's equation is the same in all the orthonormal bases.** -/
theorem maxwellPotentialEquation_orthonormal {κ : Type*} [Fintype κ] (b' : OrthonormalBasis κ ℝ F) (J : ℝ × F → ℝ × F → ℝ) (A : ℝ × F → (ℝ × F) →L[ℝ] ℝ) :
    (maxwellPotentialEquation b.toBasis J).IsSolution A ↔ (maxwellPotentialEquation b'.toBasis J).IsSolution A := by
  refine Causal.PdeNegative.potentialEquation_isSolution_iff.trans (.trans ?_ Causal.PdeNegative.potentialEquation_isSolution_iff.symm)
  refine and_congr_right fun hA ↦ forall_congr' fun z ↦ forall_congr' fun w ↦ ?_
  have h1 : ContDiff ℝ 1 (fderiv ℝ A) := hA.fderiv_right (by norm_cast)
  have h2 : ∀ v w, DifferentiableAt ℝ (fun y ↦ fderiv ℝ A y v w) z := fun v w ↦
    ((h1.differentiable one_ne_zero z).clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const w)
  rw [divergence_orthonormal b b' (isTwoForm_curvature A) (fun v w ↦ (h2 v w).sub (h2 w v)) w]

/-- **An instance: a ball.** In `ℝ × F`, `F` Euclidean and not `0`, two potentials with the same source which are equivalent near the ball `{0} × B(x₀, r)` are equivalent near the cone
`{t ≥ 0, |x - x₀| + t ≤ r}`, which is its domain of dependence, by an equivalence which is the given one near the ball. -/
theorem exists_gauge_ball [Nontrivial F] {J : ℝ × F → ℝ × F → ℝ} {A A' : ℝ × F → (ℝ × F) →L[ℝ] ℝ} (hA : (maxwellPotentialEquation b.toBasis J).IsSolution A)
    (hA' : (maxwellPotentialEquation b.toBasis J).IsSolution A') (x₀ : F) (r : ℝ) {O₀ : Opens (ℝ × F)} (hO₀ : ({0} ×ˢ Metric.closedBall x₀ r : Set (ℝ × F)) ⊆ O₀)
    {χ₀ : ℝ × F → ℝ} (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ (O : Opens (ℝ × F)) (χ : ℝ × F → ℝ), {p : ℝ × F | 0 ≤ p.1 ∧ dist p.2 x₀ + p.1 ≤ r} ⊆ O ∧
      (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A' z = A z + fderiv ℝ χ z) ∧ ∀ s ∈ ({0} ×ˢ Metric.closedBall x₀ r : Set (ℝ × F)), χ =ᶠ[𝓝 s] χ₀ := by
  haveI := b.toBasis.finiteDimensional_of_finite
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have h := (exists_gauge_of_subset_slice hA hA' (isClosed_singleton.prod Metric.isClosed_closedBall) (t₀ := 0) (fun p hp ↦ hp.1) hO₀ hχ₀).1
  rwa [lightPair_orthonormal_causality, Causality.static_futureDomain_ball x₀ r (Causality.exists_dist_eq_add x₀)] at h

end Euclidean

end SymmetricHyperbolic.Maxwell
