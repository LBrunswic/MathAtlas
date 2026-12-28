import Causal.OdeDependence.Nemytskii
import Causal.OdeDependence.Volterra
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# The flow of a `C^n` vector field is `C^n`

`E` is a real Banach space, of any dimension, `U` an open subset and `f : E → E` a vector field of
class `C^n` on `U`, with `n : ℕ∞`, `n ≠ 0`. The solutions of `γ' = f γ` which stay in `U` depend on
the time and on the initial point, jointly, in a `C^n` way, on the whole of their maximal domain.

## Main definitions

* `ODE.IsUnitCurve f U (t, x) u`: `u` solves `u' = t • f u` on `[0, 1]`, in `U`, from `x`. The time
  `t` is a parameter of the equation, so regularity in `t` comes with regularity in `x`.
* `ODE.flowDomain f U`: the `(t, x)` such that the solution from `x` lives in `U` up to time `t`.
* `ODE.flow f U`: the maximal flow, as a function on `ℝ × E`.

## Main results

* `ContDiffOn.exists_localFlow`: near every point of `U` there is a local flow, `C^n` jointly in
  `(t, x)`, and unique. This is the target's statement.
* `ODE.isOpen_flowDomain`, `ODE.contDiffOn_flow`, `ODE.hasDerivAt_flow`,
  `ODE.flow_eq_of_isIntegralCurveOn`:
  the same for the maximal flow.
* `ODE.ordConnected_flowDomain`, `ODE.mem_flowDomain_iff`: the times of the domain at a point form
  an interval, the largest on which an integral curve in `U` exists.
* `ODE.contDiffOn_of_isLocalFlow`: every local flow of `f` is `C^n`, continuous in `x` or not.
* `ODE.flow_smul`, `ODE.flow_map`, `ODE.flow_flow`: rescaling of time, semiconjugation, group law.

## Proof

The solution up to time `t` is the zero `u ∈ C([0, 1], E)` of `u - x - t ∫₀ f(u)`, which is `C^n` in
`((t, x), u)` (`ContinuousMap.contDiffOn_nemytskii`), with an invertible derivative in `u`
(`ODE.isUnit_one_sub_primitive_comp`). The implicit function theorem concludes.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `E` a real Banach space | ✓ carried, in any dimension |
| `f` of class `C^k` on an open set, `k ≥ 1`, `k` natural or `∞` | ✓ carried: `IsOpen U`, `ContDiffOn ℝ n f U`, `n : ℕ∞`, `n ≠ 0` |
| uniqueness on `(-ε, ε) × V` | ✓ and more: among the integral curves in `U`, on any interval `J ∋ 0`, inside `(-ε, ε)` or not |

## SCOPE (disclosed)

Target T-lor-ode-dependence (no paper, no label). The field is autonomous. A field depending on time
or on a parameter `p` is covered by the usual suspension `(t, x) ↦ (1, f (t, x))`,
`(p, x) ↦ (0, f (p, x))`, which is not written here. The analytic case `n = ω` is not treated.

## Provenance of this file

Written as `Lorentz.OdeDependence.Flow` of `lean-lorentz` (target T-lor-ode-dependence) and moved here, proofs unchanged, inside the namespace `Causal` (T-lor-ode-dependence-move): `lean-lorentz` depends on this package
and imports this file; its `Lorentz.OdeDependence.Names` keeps the names without the prefix.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Metric Filter Topology ContinuousMap
open scoped ContDiff

universe u

namespace Causal

open ContinuousMap

namespace ODE

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {U : Set E}

/-! ### Solutions on `[0, 1]`, with the time as a parameter -/

/-- `u` solves `u' = p.1 • f u` on `[0, 1]`, stays in `U`, and starts from `p.2`. Then
`u τ` is the solution of `γ' = f γ` from `p.2` at the time `τ * p.1`. -/
structure IsUnitCurve (f : E → E) (U : Set E) (p : ℝ × E) (u : ℝ → E) : Prop where
  init : u 0 = p.2
  mem : ∀ τ ∈ Icc (0 : ℝ) 1, u τ ∈ U
  deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (p.1 • f (u τ)) (Icc 0 1) τ

theorem IsUnitCurve.continuousOn {p : ℝ × E} {u : ℝ → E} (hu : IsUnitCurve f U p u) :
    ContinuousOn u (Icc 0 1) := fun τ hτ => (hu.deriv τ hτ).continuousWithinAt

/-- Two solutions in `U` from the same point are equal. -/
theorem IsUnitCurve.eqOn (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {p : ℝ × E} {u v : ℝ → E}
    (hu : IsUnitCurve f U p u) (hv : IsUnitCurve f U p v) : EqOn u v (Icc 0 1) := by
  set S : Set E := u '' Icc 0 1 ∪ v '' Icc 0 1
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hu.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hv.continuousOn)
  have hSU : S ⊆ U := by
    rintro _ (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    exacts [hu.mem τ hτ, hv.mem τ hτ]
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    (f := fun y => p.1 • f y) (fun x hx => by
      obtain ⟨K, t, ht, h⟩ := ((hf.contDiffAt (hU.mem_nhds (hSU hx))).const_smul
        p.1).exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩)
  have hIci : ∀ τ ∈ Ico (0 : ℝ) 1, Icc (0 : ℝ) 1 ∈ 𝓝[Ici τ] τ := fun τ hτ =>
    mem_of_superset (Icc_mem_nhdsGE hτ.2) (Icc_subset_Icc_left hτ.1)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ y => p.1 • f y) (s := fun _ => S)
    (fun _ _ => hK) hu.continuousOn
    (fun τ hτ => (hu.deriv τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin (hIci τ hτ))
    (fun τ hτ => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self hτ))) hv.continuousOn
    (fun τ hτ => (hv.deriv τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin (hIci τ hτ))
    (fun τ hτ => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self hτ)))
    (hu.init.trans hv.init.symm)

/-- The solution up to a fraction `σ` of the time. -/
theorem IsUnitCurve.rescale {p : ℝ × E} {u : ℝ → E} (hu : IsUnitCurve f U p u) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) : IsUnitCurve f U (σ * p.1, p.2) (fun τ => u (σ * τ)) := by
  have hmaps : MapsTo (fun τ => σ * τ) (Icc (0 : ℝ) 1) (Icc 0 1) := fun τ hτ =>
    ⟨mul_nonneg hσ.1 hτ.1, mul_le_one₀ hσ.2 hτ.1 hτ.2⟩
  refine ⟨by simpa using hu.init, fun τ hτ => hu.mem _ (hmaps hτ), fun τ hτ => ?_⟩
  have h1 : HasDerivWithinAt (fun τ : ℝ => σ * τ) σ (Icc 0 1) τ := by
    simpa using ((hasDerivAt_id τ).const_mul σ).hasDerivWithinAt
  have := HasDerivWithinAt.scomp τ (hu.deriv _ (hmaps hτ)) h1 hmaps
  rwa [smul_smul] at this

/-! ### The integral equation on `C([0, 1], E)` -/

/-- The map `((t, x), γ) ↦ γ - x - t ∫₀ f(γ)`, whose zeros are the solutions. -/
noncomputable def flowResidual (f : E → E) (q : (ℝ × E) × C(Icc (0 : ℝ) 1, E)) :
    C(Icc (0 : ℝ) 1, E) :=
  q.2 - ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1) q.1.2 - q.1.1 • primitiveCLM (nemytskii f q.2)

theorem flowResidual_apply (hf : ContinuousOn f U) {p : ℝ × E} {γ : C(Icc (0 : ℝ) 1, E)}
    (hγ : ∀ t, γ t ∈ U) (t : Icc (0 : ℝ) 1) :
    flowResidual f (p, γ) t = γ t - p.2 - p.1 • ∫ τ in (0 : ℝ)..t, f (iccExt γ τ) := by
  have : iccExt (nemytskii f γ) = fun τ => f (iccExt γ τ) := by
    ext τ
    exact nemytskii_apply hf hγ _
  simp [flowResidual, primitiveCLM_apply, this]

variable [CompleteSpace E]

/-- A zero of `flowResidual` in `U` is a solution. -/
theorem isUnitCurve_of_flowResidual (hf : ContinuousOn f U) {p : ℝ × E} {γ : C(Icc (0 : ℝ) 1, E)}
    (hγ : ∀ t, γ t ∈ U) (h : flowResidual f (p, γ) = 0) : IsUnitCurve f U p (iccExt γ) := by
  have hc : Continuous fun τ => f (iccExt γ τ) :=
    hf.comp_continuous (continuous_iccExt γ) fun τ => hγ _
  have key : ∀ τ ∈ Icc (0 : ℝ) 1, iccExt γ τ = p.2 + p.1 • ∫ σ in (0 : ℝ)..τ, f (iccExt γ σ) := by
    intro τ hτ
    have := congrArg (fun g => g ⟨τ, hτ⟩) h
    simp only [flowResidual_apply hf hγ, ContinuousMap.zero_apply] at this
    rw [iccExt_of_mem γ hτ, ← sub_eq_zero, ← this]
    abel
  refine ⟨?_, fun τ _ => hγ _, fun τ hτ => ?_⟩
  · simpa using key 0 (left_mem_Icc.2 zero_le_one)
  · refine HasDerivWithinAt.congr_of_mem ?_ key hτ
    exact (((hc.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_smul p.1).const_add
      p.2).hasDerivWithinAt

omit [CompleteSpace E] in
/-- The restriction to `[0, 1]` of a solution, as a continuous map. -/
def IsUnitCurve.toContinuousMap {p : ℝ × E} {u : ℝ → E} (hu : IsUnitCurve f U p u) :
    C(Icc (0 : ℝ) 1, E) := ⟨(Icc (0 : ℝ) 1).restrict u, hu.continuousOn.restrict⟩

/-- A solution is a zero of `flowResidual`. -/
theorem IsUnitCurve.flowResidual_eq_zero (hf : ContinuousOn f U) {p : ℝ × E} {u : ℝ → E}
    (hu : IsUnitCurve f U p u) : flowResidual f (p, hu.toContinuousMap) = 0 := by
  have hmem : ∀ t, hu.toContinuousMap t ∈ U := fun t => hu.mem t t.2
  ext t
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right t.2.2
  have hc : ContinuousOn (fun τ => p.1 • f (u τ)) (Icc 0 1) :=
    (hf.comp hu.continuousOn hu.mem).const_smul p.1
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1
    (hu.continuousOn.mono hsub)
    (fun τ hτ => (hu.deriv τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
      (Icc_mem_nhds hτ.1 (hτ.2.trans_le t.2.2)))
    ((hc.mono hsub).intervalIntegrable_of_Icc t.2.1)
  have h2 : ∫ τ in (0 : ℝ)..t, f (iccExt hu.toContinuousMap τ) = ∫ τ in (0 : ℝ)..t, f (u τ) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le t.2.1] at hτ
    simp only [iccExt_of_mem _ (hsub hτ)]
    rfl
  rw [flowResidual_apply hf hmem, h2, ← intervalIntegral.integral_smul, h1, hu.init]
  simp [IsUnitCurve.toContinuousMap]

omit [CompleteSpace E] in
theorem contDiffAt_flowResidual {n : ℕ∞} (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) {p : ℝ × E}
    {γ : C(Icc (0 : ℝ) 1, E)} (hγ : ∀ t, γ t ∈ U) : ContDiffAt ℝ n (flowResidual f) (p, γ) := by
  have hN : ContDiffAt ℝ n (nemytskii f) γ :=
    (contDiffOn_nemytskii hU hf).contDiffAt ((isOpen_setOf_forall_mem hU).mem_nhds hγ)
  have hN' : ContDiffAt ℝ n (fun q : (ℝ × E) × C(Icc (0 : ℝ) 1, E) => nemytskii f q.2) (p, γ) :=
    ContDiffAt.comp (p, γ) (g := nemytskii f) hN contDiffAt_snd
  have h1 := hN'.continuousLinearMap_comp (primitiveCLM (E := E))
  have h2 : ContDiffAt ℝ n (fun q : (ℝ × E) × C(Icc (0 : ℝ) 1, E) => q.1.2) (p, γ) :=
    contDiffAt_snd.comp (p, γ) contDiffAt_fst
  have h3 := h2.continuousLinearMap_comp (ContinuousLinearMap.const (M := E) ℝ (Icc (0 : ℝ) 1))
  exact (contDiffAt_snd.sub h3).sub
    ((contDiffAt_fst.comp (p, γ) contDiffAt_fst).smul h1)

omit [CompleteSpace E] in
/-- The partial derivative of `flowResidual` in `γ`. -/
theorem hasFDerivAt_flowResidual_right (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (p : ℝ × E)
    {γ : C(Icc (0 : ℝ) 1, E)} (hγ : ∀ t, γ t ∈ U) :
    HasFDerivAt (fun η => flowResidual f (p, η))
      (1 - primitiveCLM ∘L (p.1 • applyCLM (nemytskii (fderiv ℝ f) γ))) γ := by
  have h1 := (primitiveCLM (E := E)).hasFDerivAt.comp γ (hasFDerivAt_nemytskii hU hf hγ)
  have h2 := ((hasFDerivAt_id (𝕜 := ℝ) γ).sub_const
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) 1) p.2)).sub (h1.const_smul p.1)
  refine h2.congr_fderiv ?_
  ext h t
  simp

theorem isInvertible_fderiv_flowResidual (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (p : ℝ × E)
    {γ : C(Icc (0 : ℝ) 1, E)} (hγ : ∀ t, γ t ∈ U) :
    (fderiv ℝ (flowResidual f) (p, γ) ∘L .inr ℝ (ℝ × E) C(Icc (0 : ℝ) 1, E)).IsInvertible := by
  have h1 : HasFDerivAt (flowResidual f) (fderiv ℝ (flowResidual f) (p, γ)) (p, γ) :=
    ((contDiffAt_flowResidual (n := 1) hU hf hγ).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := (h1.comp γ (hasFDerivAt_prodMk_right p γ)).unique
    (hasFDerivAt_flowResidual_right hU hf p hγ)
  rw [h2]
  have h3 : IsUnit (1 - primitiveCLM ∘L (p.1 • applyCLM (nemytskii (fderiv ℝ f) γ))) := by
    refine isUnit_one_sub_primitive_comp
      (K := |p.1| * ‖nemytskii (fderiv ℝ f) γ‖) (by positivity) fun g t => ?_
    have : (p.1 • applyCLM (nemytskii (fderiv ℝ f) γ)) g t =
        p.1 • (nemytskii (fderiv ℝ f) γ t) (g t) := rfl
    rw [this, norm_smul, Real.norm_eq_abs, mul_assoc]
    gcongr
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by gcongr; exact ContinuousMap.norm_coe_le_norm _ t)
  obtain ⟨v, hv⟩ := h3
  rw [← hv]
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ _ v, rfl⟩

/-- **The implicit function theorem for solutions.** A solution up to time `p.1` from `p.2` extends
to a family of solutions, up to time `q.1` from `q.2`, `C^n` in `q` for the uniform norm. -/
theorem IsUnitCurve.exists_family {n : ℕ∞} (hn : n ≠ 0) (hU : IsOpen U) (hf : ContDiffOn ℝ n f U)
    {p : ℝ × E} {u : ℝ → E} (hu : IsUnitCurve f U p u) :
    ∃ ψ : ℝ × E → C(Icc (0 : ℝ) 1, E), ContDiffAt ℝ n ψ p ∧
      ∀ᶠ q in 𝓝 p, (∀ t, ψ q t ∈ U) ∧ flowResidual f (q, ψ q) = 0 := by
  have hf1 : ContDiffOn ℝ 1 f U :=
    hf.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  have hn' : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn
  have hmem : ∀ t, hu.toContinuousMap t ∈ U := fun t => hu.mem t t.2
  have hG := contDiffAt_flowResidual (p := p) hU hf hmem
  have hinv := isInvertible_fderiv_flowResidual hU hf1 p hmem
  have hψ := hG.contDiffAt_implicitFunction hn' hinv
  refine ⟨hG.implicitFunction hn' hinv, hψ, ?_⟩
  have h1 := hG.eventually_apply_implicitFunction hn' hinv
  have h2 : ∀ᶠ q in 𝓝 p, hG.implicitFunction hn' hinv q ∈
      {γ : C(Icc (0 : ℝ) 1, E) | ∀ t, γ t ∈ U} := by
    refine hψ.continuousAt.eventually_mem ((isOpen_setOf_forall_mem hU).mem_nhds ?_)
    rw [hG.implicitFunction_apply_self hn' hinv]
    exact hmem
  filter_upwards [h1, h2] with q hq hq'
  exact ⟨hq', hq.trans (hu.flowResidual_eq_zero hf.continuousOn)⟩

/-! ### The maximal flow -/

omit [CompleteSpace E] in
/-- The domain of the flow of `f` in `U`: the `(t, x)` such that the solution from `x` lives in `U`
up to time `t`. -/
def flowDomain (f : E → E) (U : Set E) : Set (ℝ × E) := {p | ∃ u, IsUnitCurve f U p u}

open Classical in
/-- The maximal flow of `f` in `U`: `flow f U (t, x)` is the value at time `t` of the solution of
`γ' = f γ` from `x`. Outside of `flowDomain f U` the value is `x`, without meaning. -/
noncomputable def flow (f : E → E) (U : Set E) (p : ℝ × E) : E :=
  if h : p ∈ flowDomain f U then Classical.choose h 1 else p.2

omit [CompleteSpace E]

theorem IsUnitCurve.flow_eq (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {p : ℝ × E} {u : ℝ → E}
    (hu : IsUnitCurve f U p u) : flow f U p = u 1 := by
  have h : p ∈ flowDomain f U := ⟨u, hu⟩
  rw [flow, dif_pos h]
  exact (Classical.choose_spec h).eqOn hU hf hu (right_mem_Icc.2 zero_le_one)

theorem IsUnitCurve.flow_mul_eq (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {p : ℝ × E}
    {u : ℝ → E} (hu : IsUnitCurve f U p u) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    flow f U (τ * p.1, p.2) = u τ := by
  simpa using (hu.rescale hτ).flow_eq hU hf

/-- The flow domain is star-shaped in time. -/
theorem mul_mem_flowDomain {p : ℝ × E} (hp : p ∈ flowDomain f U) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (τ * p.1, p.2) ∈ flowDomain f U :=
  let ⟨_, hu⟩ := hp
  ⟨_, hu.rescale hτ⟩

theorem isUnitCurve_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {p : ℝ × E}
    (hp : p ∈ flowDomain f U) : IsUnitCurve f U p (fun τ => flow f U (τ * p.1, p.2)) := by
  obtain ⟨u, hu⟩ := hp
  have key : ∀ τ ∈ Icc (0 : ℝ) 1, flow f U (τ * p.1, p.2) = u τ := fun τ hτ =>
    hu.flow_mul_eq hU hf hτ
  refine ⟨(key 0 (left_mem_Icc.2 zero_le_one)).trans hu.init, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rw [key τ hτ]; exact hu.mem τ hτ
  · rw [key τ hτ]; exact (hu.deriv τ hτ).congr_of_mem key hτ

theorem flow_mem (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {p : ℝ × E}
    (hp : p ∈ flowDomain f U) : flow f U p ∈ U := by
  simpa using (isUnitCurve_flow hU hf hp).mem 1 (right_mem_Icc.2 zero_le_one)

theorem isUnitCurve_zero {x : E} (hx : x ∈ U) : IsUnitCurve f U (0, x) fun _ => x :=
  ⟨rfl, fun _ _ => hx, fun τ _ => by simpa using hasDerivWithinAt_const τ (Icc (0 : ℝ) 1) x⟩

@[simp] theorem zero_mem_flowDomain {x : E} : (0, x) ∈ flowDomain f U ↔ x ∈ U :=
  ⟨fun ⟨_, hu⟩ => by simpa [hu.init] using hu.mem 0 (left_mem_Icc.2 zero_le_one),
    fun hx => ⟨_, isUnitCurve_zero hx⟩⟩

theorem mem_of_mem_flowDomain {p : ℝ × E} (hp : p ∈ flowDomain f U) : p.2 ∈ U := by
  simpa using mul_mem_flowDomain hp (left_mem_Icc.2 zero_le_one)

/-- The times of the flow domain at `x` form an interval. It contains `0` when `x ∈ U`
(`zero_mem_flowDomain`), and is empty otherwise (`mem_of_mem_flowDomain`). -/
theorem ordConnected_flowDomain (x : E) : {r : ℝ | (r, x) ∈ flowDomain f U}.OrdConnected := by
  refine ⟨fun a ha b hb r hr => ?_⟩
  have key : ∀ c, (c, x) ∈ flowDomain f U → c ≠ 0 → r / c ∈ Icc (0 : ℝ) 1 →
      (r, x) ∈ flowDomain f U := fun c hc hc0 hrc => by
    simpa [div_mul_cancel₀ r hc0] using mul_mem_flowDomain hc hrc
  rcases lt_trichotomy r 0 with h | rfl | h
  · have ha0 : a < 0 := hr.1.trans_lt h
    exact key a ha ha0.ne ⟨div_nonneg_of_nonpos h.le ha0.le, (div_le_one_of_neg ha0).2 hr.1⟩
  · exact zero_mem_flowDomain.2 (mem_of_mem_flowDomain ha)
  · have hb0 : 0 < b := h.trans_le hr.2
    exact key b hb hb0.ne' ⟨div_nonneg h.le hb0.le, (div_le_one hb0).2 hr.2⟩

@[simp] theorem flow_zero (x : E) : flow f U (0, x) = x := by
  by_cases h : ((0 : ℝ), x) ∈ flowDomain f U
  · rw [flow, dif_pos h]
    have hu := Classical.choose_spec h
    have := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun τ hτ => (hu.deriv τ hτ).differentiableWithinAt)
      (fun τ hτ => by
        have h2 := (hu.deriv τ hτ).hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc zero_lt_one τ hτ)
        rw [h2]; ext; simp)
      (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    exact this.trans hu.init
  · rw [flow, dif_neg h]

/-- An integral curve in `U`, on an interval containing `0`, solves the unit time equation. -/
theorem isUnitCurve_of_isIntegralCurveOn {γ : ℝ → E} {J : Set ℝ} (hJ : J.OrdConnected)
    (h0 : 0 ∈ J) (hγ : IsIntegralCurveOn γ (fun _ => f) J) (hγU : MapsTo γ J U) {t : ℝ}
    (ht : t ∈ J) : IsUnitCurve f U (t, γ 0) fun τ => γ (τ * t) := by
  have hmaps : MapsTo (fun τ => τ * t) (Icc (0 : ℝ) 1) J := fun τ hτ => by
    refine (Set.OrdConnected.convex (𝕜 := ℝ) hJ).segment_subset h0 ht ?_
    rw [segment_eq_image]
    exact ⟨τ, hτ, by simp⟩
  refine ⟨by simp, fun τ hτ => hγU (hmaps hτ), fun τ hτ => ?_⟩
  have h1 : HasDerivWithinAt (fun τ : ℝ => τ * t) t (Icc 0 1) τ := by
    simpa using ((hasDerivAt_id τ).mul_const t).hasDerivWithinAt
  exact HasDerivWithinAt.scomp τ (hγ _ (hmaps hτ)) h1 hmaps

/-- **Uniqueness and maximality.** An integral curve in `U`, on an interval containing `0`, has its
times in the domain of the flow, and it is the flow. -/
theorem flow_eq_of_isIntegralCurveOn (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {γ : ℝ → E}
    {J : Set ℝ} (hJ : J.OrdConnected) (h0 : 0 ∈ J) (hγ : IsIntegralCurveOn γ (fun _ => f) J)
    (hγU : MapsTo γ J U) {t : ℝ} (ht : t ∈ J) :
    (t, γ 0) ∈ flowDomain f U ∧ flow f U (t, γ 0) = γ t := by
  have h := isUnitCurve_of_isIntegralCurveOn hJ h0 hγ hγU ht
  exact ⟨⟨_, h⟩, by simpa using h.flow_eq hU hf⟩

/-- Derivatives along all the rescaled segments `[0, 1] ∋ τ ↦ τ * s` give a derivative. -/
theorem hasDerivAt_of_forall_rescale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u w : ℝ → F} {I : Set ℝ} (hI : IsOpen I) (h0 : 0 ∈ I)
    (h : ∀ s ∈ I, ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ => u (τ * s)) (s • w (τ * s)) (Icc 0 1) τ) :
    ∀ t ∈ I, HasDerivAt u (w t) t := by
  have key : ∀ s ∈ I, s ≠ 0 → ∀ t, t / s ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt u (w t) ((fun r => r / s) ⁻¹' Icc 0 1) t := by
    intro s hs hs0 t ht
    have h1 : HasDerivWithinAt (fun r : ℝ => r / s) (1 / s) ((fun r => r / s) ⁻¹' Icc 0 1) t :=
      ((hasDerivAt_id t).div_const s).hasDerivWithinAt
    have h2 := HasDerivWithinAt.scomp t (h s hs _ ht) h1 (mapsTo_preimage _ _)
    have h3 : ((fun τ => u (τ * s)) ∘ fun r => r / s) = u := by
      ext r; simp [div_mul_cancel₀ _ hs0]
    rwa [h3, div_mul_cancel₀ _ hs0, smul_smul, one_div_mul_cancel hs0, one_smul] at h2
  intro t ht
  rcases eq_or_ne t 0 with rfl | ht0
  · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hI 0 h0
    have hm : δ / 2 ∈ I ∧ -(δ / 2) ∈ I := by
      constructor <;> apply hsub <;> simp [abs_of_pos hδ, hδ]
    have h1 := key _ hm.1 (by positivity) 0 (by simp)
    have h2 := key _ hm.2 (by simpa using hδ.ne') 0 (by simp)
    refine (h1.union h2).hasDerivAt (mem_of_superset
      (Icc_mem_nhds (a := -(δ / 2)) (b := δ / 2) (by linarith) (by linarith)) fun r hr => ?_)
    rcases le_total 0 r with h' | h'
    · exact Or.inl ⟨by positivity, (div_le_one (by positivity)).2 hr.2⟩
    · refine Or.inr ⟨div_nonneg_of_nonpos h' (by linarith), ?_⟩
      exact (div_le_one_of_neg (by linarith)).2 hr.1
  · obtain ⟨δ, hδI, hδ⟩ : ∃ δ : ℝ, (1 + δ) * t ∈ I ∧ 0 < δ := by
      have hc : ContinuousAt (fun δ : ℝ => (1 + δ) * t) 0 := by fun_prop
      have := (hc.eventually_mem (hI.mem_nhds (by simpa using ht))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))
      exact (this.and self_mem_nhdsWithin).exists
    have hq : t / ((1 + δ) * t) = 1 / (1 + δ) := by
      field_simp
    have hlt : t / ((1 + δ) * t) ∈ Ioo (0 : ℝ) 1 := by
      rw [hq]; exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    refine (key _ hδI (mul_ne_zero (by positivity) ht0) t (Ioo_subset_Icc_self hlt)).hasDerivAt ?_
    exact (continuous_id.div_const _).continuousAt.preimage_mem_nhds
      (Icc_mem_nhds hlt.1 hlt.2)

variable [CompleteSpace E]

/-- The domain of the flow of a `C¹` field on an open set is open. -/
theorem isOpen_flowDomain (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    IsOpen (flowDomain f U) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨u, hu⟩ => ?_
  obtain ⟨ψ, -, hψ⟩ := hu.exists_family (n := 1) one_ne_zero hU hf
  filter_upwards [hψ] with q hq
  exact ⟨_, isUnitCurve_of_flowResidual hf.continuousOn hq.1 hq.2⟩

/-- **The flow of a `C^n` vector field is `C^n`**, jointly in the time and the initial point, on
the whole of its domain. -/
theorem contDiffOn_flow {n : ℕ∞} (hn : n ≠ 0) (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) :
    ContDiffOn ℝ n (flow f U) (flowDomain f U) := by
  have hf1 : ContDiffOn ℝ 1 f U :=
    hf.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  rintro p ⟨u, hu⟩
  obtain ⟨ψ, hψ, hψ'⟩ := hu.exists_family hn hU hf
  have h1 := hψ.continuousLinearMap_comp
    (ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1))
  refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hψ'] with q hq
  rw [(isUnitCurve_of_flowResidual hf.continuousOn hq.1 hq.2).flow_eq hU hf1,
    iccExt_of_mem _ (right_mem_Icc.2 zero_le_one)]
  rfl

/-- The flow solves the equation. -/
theorem hasDerivAt_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {t : ℝ} {x : E}
    (hp : (t, x) ∈ flowDomain f U) :
    HasDerivAt (fun s => flow f U (s, x)) (f (flow f U (t, x))) t := by
  have hI : IsOpen {s : ℝ | (s, x) ∈ flowDomain f U} :=
    (isOpen_flowDomain hU hf).preimage (by fun_prop)
  refine hasDerivAt_of_forall_rescale (w := fun s => f (flow f U (s, x))) hI
    (zero_mem_flowDomain.2 (mem_of_mem_flowDomain hp)) (fun s hs => ?_) t hp
  exact (isUnitCurve_flow hU hf hs).deriv

/-- The flow is an integral curve on the interval of times of its domain. -/
theorem isIntegralCurveOn_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (x : E) :
    IsIntegralCurveOn (fun s => flow f U (s, x)) (fun _ => f) {s | (s, x) ∈ flowDomain f U} :=
  fun _ hs => (hasDerivAt_flow hU hf hs).hasDerivWithinAt

/-- **The flow domain is maximal**: `(t, x)` is in it if and only if some integral curve in `U` from
`x`, on an interval containing `0`, reaches the time `t`. -/
theorem mem_flowDomain_iff (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {t : ℝ} {x : E} :
    (t, x) ∈ flowDomain f U ↔ ∃ (J : Set ℝ) (γ : ℝ → E), J.OrdConnected ∧ 0 ∈ J ∧ t ∈ J ∧
      γ 0 = x ∧ IsIntegralCurveOn γ (fun _ => f) J ∧ MapsTo γ J U := by
  constructor
  · intro h
    exact ⟨{r | (r, x) ∈ flowDomain f U}, fun r => flow f U (r, x), ordConnected_flowDomain x,
      zero_mem_flowDomain.2 (mem_of_mem_flowDomain h), h, flow_zero x,
      isIntegralCurveOn_flow hU hf x, fun _ hr => flow_mem hU hf hr⟩
  · rintro ⟨J, γ, hJ, h0, ht, rfl, hγ, hγU⟩
    exact (flow_eq_of_isIntegralCurveOn hU hf hJ h0 hγ hγU ht).1

/-- **Every local flow is `C^n`.** `Φ` is a flow of `f` in `U` on an open set `Ω`, star-shaped in
time. No continuity of `Φ` in the initial point is assumed. -/
theorem contDiffOn_of_isLocalFlow {n : ℕ∞} (hn : n ≠ 0) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) {Φ : ℝ × E → E} {Ω : Set (ℝ × E)}
    (hstar : ∀ p ∈ Ω, ∀ τ ∈ Icc (0 : ℝ) 1, (τ * p.1, p.2) ∈ Ω)
    (h0 : ∀ x, (0, x) ∈ Ω → Φ (0, x) = x) (hΦU : MapsTo Φ Ω U)
    (hΦ : ∀ t x, (t, x) ∈ Ω → HasDerivAt (fun s => Φ (s, x)) (f (Φ (t, x))) t) :
    ContDiffOn ℝ n Φ Ω := by
  have hf1 : ContDiffOn ℝ 1 f U :=
    hf.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  have key : ∀ p ∈ Ω, IsUnitCurve f U p fun τ => Φ (τ * p.1, p.2) := by
    intro p hp
    refine ⟨?_, fun τ hτ => hΦU (hstar p hp τ hτ), fun τ hτ => ?_⟩
    · have := hstar p hp 0 (left_mem_Icc.2 zero_le_one)
      rw [zero_mul] at this
      simpa using h0 _ this
    · have h1 : HasDerivAt (fun τ : ℝ => τ * p.1) p.1 τ := by
        simpa using (hasDerivAt_id τ).mul_const p.1
      exact (HasDerivAt.scomp τ (hΦ _ _ (hstar p hp τ hτ)) h1).hasDerivWithinAt
  exact ((contDiffOn_flow hn hU hf).mono fun p hp => ⟨_, key p hp⟩).congr fun p hp => by
    simpa using ((key p hp).flow_eq hU hf1).symm

/-! ### Rescaling, semiconjugation, group law -/

omit [CompleteSpace E] in
/-- Rescaling of time: the domains. -/
theorem mem_flowDomain_smul {c t : ℝ} {x : E} :
    (t, x) ∈ flowDomain (fun y => c • f y) U ↔ (t * c, x) ∈ flowDomain f U := by
  have : ∀ u, IsUnitCurve (fun y => c • f y) U (t, x) u ↔ IsUnitCurve f U (t * c, x) u := by
    intro u
    constructor <;> intro h <;> refine ⟨h.init, h.mem, fun τ hτ => ?_⟩ <;>
      simpa [smul_smul] using h.deriv τ hτ
  exact exists_congr this

omit [CompleteSpace E] in
/-- **Rescaling of time**: the flow of `c • f` at time `t` is the flow of `f` at time `t * c`. -/
theorem flow_smul (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (c t : ℝ) (x : E) :
    flow (fun y => c • f y) U (t, x) = flow f U (t * c, x) := by
  by_cases h : (t * c, x) ∈ flowDomain f U
  · obtain ⟨u, hu⟩ := h
    have hu' : IsUnitCurve (fun y => c • f y) U (t, x) u :=
      ⟨hu.init, hu.mem, fun τ hτ => by simpa [smul_smul] using hu.deriv τ hτ⟩
    rw [hu.flow_eq hU hf, hu'.flow_eq hU (hf.const_smul c)]
  · rw [flow, flow, dif_neg h, dif_neg (mt mem_flowDomain_smul.1 h)]

omit [CompleteSpace E] in
/-- **Semiconjugation.** If a linear map `A` carries `f` to `g` up to a factor `c` of time,
`g (A y) = c • A (f y)`, it carries the flow of `f` to that of `g`. For a geodesic spray and
`A (x, v) = (x, c • v)` this is the homogeneity of geodesics. -/
theorem flow_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → F} {W : Set F}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W)
    (A : E →L[ℝ] F) (hA : MapsTo A U W) {c : ℝ} (hfg : ∀ y ∈ U, g (A y) = c • A (f y))
    {t : ℝ} {x : E} (h : (c * t, x) ∈ flowDomain f U) :
    (t, A x) ∈ flowDomain g W ∧ flow g W (t, A x) = A (flow f U (c * t, x)) := by
  obtain ⟨u, hu⟩ := h
  have hv : IsUnitCurve g W (t, A x) (A ∘ u) := by
    refine ⟨congrArg A hu.init, fun τ hτ => hA (hu.mem τ hτ), fun τ hτ => ?_⟩
    have := A.hasFDerivAt.comp_hasDerivWithinAt τ (hu.deriv τ hτ)
    simpa [hfg _ (hu.mem τ hτ), smul_smul, mul_comm c t] using this
  exact ⟨⟨_, hv⟩, by rw [hv.flow_eq hW hg, hu.flow_eq hU hf]; rfl⟩

/-- **Group law**, where both sides are defined from `x`. -/
theorem flow_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {s t : ℝ} {x : E}
    (ht : (t, x) ∈ flowDomain f U) (hst : (t + s, x) ∈ flowDomain f U) :
    (s, flow f U (t, x)) ∈ flowDomain f U ∧
      flow f U (s, flow f U (t, x)) = flow f U (t + s, x) := by
  have hord := ordConnected_flowDomain (f := f) (U := U) x
  have hJ : ((fun r => t + r) ⁻¹' {r : ℝ | (r, x) ∈ flowDomain f U}).OrdConnected :=
    hord.preimage_mono fun _ _ h => by gcongr
  have hγ : IsIntegralCurveOn (fun r => flow f U (t + r, x)) (fun _ => f)
      ((fun r => t + r) ⁻¹' {r : ℝ | (r, x) ∈ flowDomain f U}) := fun r hr =>
    ((hasDerivAt_flow hU hf hr).comp_const_add t r).hasDerivWithinAt
  have := flow_eq_of_isIntegralCurveOn hU hf hJ (by simpa using ht) hγ
    (fun r hr => flow_mem hU hf hr) (t := s) hst
  simpa using this

end ODE

/-! ### The local theorem -/

/-- **Smooth dependence on the initial point.** `f` is a vector field of class `C^n`, `n : ℕ∞`,
`n ≠ 0`, on an open subset `U` of a real Banach space. Near every `x₀ ∈ U` there is a local flow `Φ`
of `f`, defined for `|t| < ε` and `x ∈ V`, which is `C^n` jointly in `(t, x)`. It is unique: every
integral curve of `f` in `U` from a point `x ∈ V`, on an interval `J` containing `0`, is
`t ↦ Φ (t, x)` on `J`, even beyond `ε`. -/
theorem ContDiffOn.exists_localFlow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {U : Set E} {n : ℕ∞} (hf : ContDiffOn ℝ n f U) (hn : n ≠ 0)
    (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ ε > (0 : ℝ), ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ∃ Φ : ℝ × E → E,
      (∀ x ∈ V, Φ (0, x) = x) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ x ∈ V,
        Φ (t, x) ∈ U ∧ HasDerivAt (fun s => Φ (s, x)) (f (Φ (t, x))) t) ∧
      ContDiffOn ℝ n Φ (Ioo (-ε) ε ×ˢ V) ∧
      ∀ x ∈ V, ∀ (J : Set ℝ) (γ : ℝ → E), J.OrdConnected → 0 ∈ J → γ 0 = x →
        IsIntegralCurveOn γ (fun _ => f) J → MapsTo γ J U → EqOn γ (fun t => Φ (t, x)) J := by
  have hf1 : ContDiffOn ℝ 1 f U :=
    hf.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  have h0 : ODE.flowDomain f U ∈ 𝓝 ((0 : ℝ), x₀) :=
    (ODE.isOpen_flowDomain hU hf1).mem_nhds (ODE.zero_mem_flowDomain.2 hx₀)
  obtain ⟨S, hS, V, hV, hSV⟩ := mem_nhds_prod_iff.1 h0
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hεS
  obtain ⟨V', hV'V, hV'o, hxV'⟩ := _root_.mem_nhds_iff.1 hV
  have hsub : Ioo (-ε) ε ×ˢ V' ⊆ ODE.flowDomain f U := (prod_mono hεS hV'V).trans hSV
  refine ⟨ε, hε, V', hV'o, hxV', fun x hx => ?_, ODE.flow f U, fun x _ => ODE.flow_zero x,
    fun t ht x hx => ?_, (ODE.contDiffOn_flow hn hU hf).mono hsub, ?_⟩
  · exact ODE.mem_of_mem_flowDomain (hsub (mk_mem_prod (show (0 : ℝ) ∈ _ by simpa using hε) hx))
  · exact ⟨ODE.flow_mem hU hf1 (hsub (mk_mem_prod ht hx)),
      ODE.hasDerivAt_flow hU hf1 (hsub (mk_mem_prod ht hx))⟩
  · rintro x hx J γ hJ h0 rfl hγ hγU t ht
    exact (ODE.flow_eq_of_isIntegralCurveOn hU hf1 hJ h0 hγ hγU ht).2.symm

end Causal
