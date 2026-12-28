import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Composition with a `C^n` map is `C^n` on `C(K, E)`

For `K` compact and `f : E → F` of class `C^n` on an open set `U`, `n : ℕ∞`, the composition
operator `γ ↦ f ∘ γ` is `C^n` on the open set of the `γ : C(K, E)` with values in `U`. Its
derivative at `γ` is `h ↦ (t ↦ f' (γ t) (h t))`.

The spaces are Banach or not, of any dimension: only the compactness of `K` is used.

## Main results

* `ContinuousMap.nemytskii f γ`: the map `f ∘ γ` when it is continuous, and `0` otherwise.
* `ContinuousMap.hasFDerivAt_nemytskii`: its derivative.
* `ContinuousMap.contDiffOn_nemytskii`: its regularity.

## SCOPE (disclosed)

Target T-lor-ode-dependence (no paper, no label). `E` and `F` share a universe, because the proof
is an induction which replaces `F` by `E →L[ℝ] F`. The analytic case `n = ω` is not treated.

## Provenance of this file

Written as `Lorentz.OdeDependence.Nemytskii` of `lean-lorentz` (target T-lor-ode-dependence) and moved here, proofs unchanged, inside the namespace `Causal` (T-lor-ode-dependence-move): `lean-lorentz` depends on this package
and imports this file; its `Lorentz.OdeDependence.Names` keeps the names without the prefix.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace Causal

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section Mul

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Pointwise application `(A, h) ↦ (t ↦ A t (h t))`, as a continuous bilinear map on spaces of
continuous maps. -/
noncomputable def applyCLM : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(K, E →L[ℝ] F)) (h : C(K, E)) =>
        (⟨fun t => A t (h t), A.continuous.clm_apply h.continuous⟩ : C(K, F)))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)) 1
    (fun A h => by
      rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
      intro t
      exact ((A t).le_opNorm _).trans (by gcongr <;> exact ContinuousMap.norm_coe_le_norm _ t))

@[simp] theorem applyCLM_apply (A : C(K, E →L[ℝ] F)) (h : C(K, E)) (t : K) :
    applyCLM A h t = A t (h t) := rfl

end Mul

section Nemytskii

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

open Classical in
/-- The composition operator `γ ↦ f ∘ γ` on continuous maps, with the value `0` where `f ∘ γ` is
not continuous. -/
noncomputable def nemytskii (f : E → F) (γ : C(K, E)) : C(K, F) :=
  if h : Continuous (f ∘ γ) then ⟨f ∘ γ, h⟩ else 0

omit [CompactSpace K] in
theorem nemytskii_apply {f : E → F} {U : Set E} (hf : ContinuousOn f U) {γ : C(K, E)}
    (hγ : ∀ t, γ t ∈ U) (t : K) : nemytskii f γ t = f (γ t) := by
  have h : Continuous (f ∘ γ) := hf.comp_continuous γ.continuous hγ
  simp [nemytskii, h]

theorem isOpen_setOf_forall_mem {U : Set E} (hU : IsOpen U) :
    IsOpen {γ : C(K, E) | ∀ t, γ t ∈ U} := by
  simpa [MapsTo] using ContinuousMap.isOpen_setOf_mapsTo (X := K) (Y := E) isCompact_univ hU

/-- Near `γ`, a function continuous on a neighbourhood of the range of `γ` varies little,
uniformly in `t`. -/
theorem exists_forall_dist_comp_lt {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContinuousOn f U)
    {γ : C(K, E)} (hγ : ∀ t, γ t ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, ∀ y ∈ ball (γ t) δ, y ∈ U ∧ dist (f y) (f (γ t)) < ε := by
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  have hsub : range γ ⊆ U := range_subset_iff.2 hγ
  have h1 := hK.uniformContinuousAt_of_continuousAt f
    (fun a ha => hf.continuousAt (hU.mem_nhds (hsub ha))) (dist_mem_uniformity hε)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_uniformity_dist.1 h1
  obtain ⟨δ₂, hδ₂, h2⟩ := hK.exists_thickening_subset_open hU hsub
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t y hy => ⟨h2 ?_, ?_⟩⟩
  · exact mem_thickening_iff.2 ⟨γ t, mem_range_self t, hy.trans_le (min_le_right _ _)⟩
  · have := h1 (a := γ t) (b := y) ((mem_ball'.1 hy).trans_le (min_le_left _ _))
      (mem_range_self t)
    rw [dist_comm]; exact this

theorem continuousOn_nemytskii {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContinuousOn f U) :
    ContinuousOn (nemytskii f) {γ : C(K, E) | ∀ t, γ t ∈ U} := by
  intro γ hγ
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, h⟩ := exists_forall_dist_comp_lt hU hf hγ hε
  refine ⟨δ, hδ, fun {η} hη => (ContinuousMap.dist_lt_iff hε).2 fun t => ?_⟩
  have key := fun t => h t (η t) ((ContinuousMap.dist_apply_le_dist t).trans_lt hη)
  rw [nemytskii_apply hf hγ, nemytskii_apply hf fun t => (key t).1]
  exact (key t).2

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- The composition operator is differentiable, with derivative `h ↦ (t ↦ f' (γ t) (h t))`. -/
theorem hasFDerivAt_nemytskii {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {γ : C(K, E)} (hγ : ∀ t, γ t ∈ U) :
    HasFDerivAt (nemytskii f) (applyCLM (nemytskii (fderiv ℝ f) γ)) γ := by
  have hf' : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, h⟩ := exists_forall_dist_comp_lt hU hf' hγ hε
  filter_upwards [ball_mem_nhds γ hδ] with η hη
  have key : ∀ t, η t ∈ ball (γ t) δ := fun t =>
    (ContinuousMap.dist_apply_le_dist t).trans_lt hη
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  simp only [ContinuousMap.sub_apply, applyCLM_apply]
  rw [nemytskii_apply hf.continuousOn hγ, nemytskii_apply hf' hγ,
    nemytskii_apply hf.continuousOn fun t => (h t _ (key t)).1]
  refine ((convex_ball (γ t) δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (C := ε)
    (fun y hy => ((hf.contDiffAt (hU.mem_nhds (h t y hy).1)).differentiableAt one_ne_zero))
    (fun y hy => ?_) (mem_ball_self hδ) (key t)).trans ?_
  · rw [← dist_eq_norm]; exact (h t y hy).2.le
  · gcongr
    exact ContinuousMap.norm_coe_le_norm (η - γ) t

end Nemytskii

section ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffOn_nemytskii_nat {U : Set E} (hU : IsOpen U) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}, ContDiffOn ℝ n f U →
      ContDiffOn ℝ n (nemytskii f) {γ : C(K, E) | ∀ t, γ t ∈ U} := by
  induction n with
  | zero =>
    intro F _ _ f hf
    exact contDiffOn_zero.2 (continuousOn_nemytskii hU hf.continuousOn)
  | succ n ih =>
    intro F _ _ f hf
    have hS := isOpen_setOf_forall_mem (K := K) hU
    have h1 : ContDiffOn ℝ 1 f U := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    push_cast at hf ⊢
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU] at hf
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hS]
    refine ⟨fun γ hγ => (hasFDerivAt_nemytskii hU h1 hγ).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have h2 := (ih hf.2.2).continuousLinearMap_comp (applyCLM (K := K) (E := E) (F := F))
    exact h2.congr fun γ hγ => (hasFDerivAt_nemytskii hU h1 hγ).fderiv

/-- **Composition with a `C^n` map is `C^n` on the space of continuous maps.** -/
theorem contDiffOn_nemytskii {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {U : Set E} (hU : IsOpen U) {n : ℕ∞} (hf : ContDiffOn ℝ n f U) :
    ContDiffOn ℝ n (nemytskii f) {γ : C(K, E) | ∀ t, γ t ∈ U} :=
  contDiffOn_iff_forall_nat_le.2 fun m hm =>
    contDiffOn_nemytskii_nat hU m (hf.of_le (by exact_mod_cast hm))

end ContDiff

end ContinuousMap

end Causal
