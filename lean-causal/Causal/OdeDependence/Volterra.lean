import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Volterra operators on `C([0, 1], E)`

The primitive `g ↦ (t ↦ ∫₀ᵗ g)` is a continuous linear endomorphism of `C([0, 1], E)`. Composed
with an operator `M` such that `‖M g t‖ ≤ K ‖g t‖` pointwise, it is quasi-nilpotent: its `n`-th
power has norm at most `Kⁿ / n!`. So `1 - primitive ∘ M` is invertible, whatever the size of `K`.

## Main results

* `ODE.primitiveCLM`: the primitive vanishing at `0`.
* `ODE.isUnit_one_sub_primitive_comp`: the invertibility.

## SCOPE (disclosed)

Target T-lor-ode-dependence (no paper, no label). Complete.

## Provenance of this file

Written as `Lorentz.OdeDependence.Volterra` of `lean-lorentz` (target T-lor-ode-dependence) and moved here, proofs unchanged, inside the namespace `Causal` (T-lor-ode-dependence-move): `lean-lorentz` depends on this package
and imports this file; its `Lorentz.OdeDependence.Names` keeps the names without the prefix.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set MeasureTheory intervalIntegral Filter Topology
open scoped Nat

namespace Causal

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extension of a continuous map on `[0, 1]` to `ℝ`, constant on each side. -/
noncomputable abbrev iccExt (g : C(Icc (0 : ℝ) 1, E)) : ℝ → E := IccExtend zero_le_one g

omit [NormedSpace ℝ E] in
theorem continuous_iccExt (g : C(Icc (0 : ℝ) 1, E)) : Continuous (iccExt g) :=
  g.continuous.Icc_extend'

omit [NormedSpace ℝ E] in
theorem iccExt_of_mem (g : C(Icc (0 : ℝ) 1, E)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iccExt g t = g ⟨t, ht⟩ := IccExtend_of_mem _ _ ht

omit [NormedSpace ℝ E] in
@[simp] theorem iccExt_coe (g : C(Icc (0 : ℝ) 1, E)) (t : Icc (0 : ℝ) 1) : iccExt g t = g t :=
  IccExtend_val _ _ t

omit [NormedSpace ℝ E] in
theorem norm_iccExt_le (g : C(Icc (0 : ℝ) 1, E)) (t : ℝ) : ‖iccExt g t‖ ≤ ‖g‖ :=
  g.norm_coe_le_norm _

/-- The primitive of `g` which vanishes at `0`, as a continuous linear map on `C([0, 1], E)`. -/
noncomputable def primitiveCLM : C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E) :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨fun t => ∫ τ in (0 : ℝ)..t, iccExt g τ,
        (continuous_primitive (fun a b => (continuous_iccExt g).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := fun g h => by
        ext t
        exact integral_add ((continuous_iccExt g).intervalIntegrable _ _)
          ((continuous_iccExt h).intervalIntegrable _ _)
      map_smul' := fun c g => by
        ext t
        exact integral_smul c (iccExt g) } 1
    (fun g => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro t
      refine (norm_integral_le_of_norm_le_const fun τ _ => norm_iccExt_le g τ).trans ?_
      rw [sub_zero, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_right (norm_nonneg _) t.2.2)

theorem primitiveCLM_apply (g : C(Icc (0 : ℝ) 1, E)) (t : Icc (0 : ℝ) 1) :
    primitiveCLM g t = ∫ τ in (0 : ℝ)..t, iccExt g τ := rfl

theorem norm_primitive_comp_pow_le {M : C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E)} {K : ℝ}
    (hK : 0 ≤ K) (hM : ∀ g t, ‖M g t‖ ≤ K * ‖g t‖) (n : ℕ) :
    ∀ g t, ‖((primitiveCLM ∘L M) ^ n) g t‖ ≤ K ^ n / n ! * (t : ℝ) ^ n * ‖g‖ := by
  induction n with
  | zero => intro g t; simpa using g.norm_coe_le_norm t
  | succ n ih =>
    intro g t
    rw [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      primitiveCLM_apply]
    set h := ((primitiveCLM ∘L M) ^ n) g
    have hle : ‖∫ τ in (0 : ℝ)..t, iccExt (M h) τ‖ ≤
        ∫ τ in (0 : ℝ)..t, K * (K ^ n / n ! * τ ^ n * ‖g‖) := by
      refine norm_integral_le_of_norm_le t.2.1 (ae_of_all _ fun τ hτ => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans t.2.2⟩
      rw [iccExt_of_mem _ hτ']
      exact (hM h _).trans (by gcongr; exact ih g ⟨τ, hτ'⟩)
    refine hle.trans (le_of_eq ?_)
    have : (fun τ : ℝ => K * (K ^ n / n ! * τ ^ n * ‖g‖)) =
        fun τ => (K * (K ^ n / n !) * ‖g‖) * τ ^ n := by ext; ring
    rw [this, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n ! : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- `1 - primitive ∘ M` is invertible when `M` is bounded pointwise: Volterra. -/
theorem isUnit_one_sub_primitive_comp [CompleteSpace E]
    {M : C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E)} {K : ℝ}
    (hK : 0 ≤ K) (hM : ∀ g t, ‖M g t‖ ≤ K * ‖g t‖) :
    IsUnit (1 - primitiveCLM ∘L M) := by
  set S := primitiveCLM ∘L M with hS
  obtain ⟨n, hn⟩ : ∃ n : ℕ, K ^ n / n ! < 1 :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop K).eventually
      (gt_mem_nhds one_pos)).exists
  have hSn : ‖S ^ n‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_) hn
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    refine (norm_primitive_comp_pow_le hK hM n g t).trans ?_
    gcongr
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ t.2.1 t.2.2)
  have h1 : IsUnit (1 - S ^ n) := (Units.oneSub (S ^ n) hSn).isUnit
  rw [← mul_neg_geom_sum S n] at h1
  have hc : Commute (1 - S) (∑ i ∈ Finset.range n, S ^ i) :=
    (mul_neg_geom_sum S n).trans (geom_sum_mul_neg S n).symm
  exact (hc.isUnit_mul_iff.1 h1).1

end ODE

end Causal
