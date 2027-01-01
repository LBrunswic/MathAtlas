import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A function of `L²(ℝ × F)` as a curve in `L²(F)`, and operators of multiplication

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`): from functions on `ℝ × F` to the setting of `Lorentz.OsgoodDuality`. **No label is marked.**

* `curve ν φ t`: the function `φ(t, ·)` in `L²(F)`, for almost every `t`. `inner_curve`, `norm_sq_curve`, `integral_norm_sq_curve`.
* **`memLp_curve`**: the curve is in `L²(ℝ; L²(F))`, if `φ` is a limit in `L²` of functions whose curves are measurable.
* `mulOp a`: the operator of `L²(F; X)` of multiplication by a bounded continuous field `a` of operators of `X`; its norm is at most `sup ‖a‖` (`norm_mulOp_sub_le`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction


noncomputable section

namespace Lorentz.OsgoodWavesN

variable {F X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-! ### `L²` norms -/

section Norms

variable {α : Type*} [MeasurableSpace α] {m : Measure α} {f g : α → X}

theorem inner_toLp (hf : MemLp f 2 m) (hg : MemLp g 2 m) : ⟪hf.toLp, hg.toLp⟫ = ∫ x, ⟪f x, g x⟫ ∂m := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

theorem norm_sq_toLp (hf : MemLp f 2 m) : ‖hf.toLp‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  simp only [real_inner_self_eq_norm_sq]

theorem integral_norm_sq_le (hf : MemLp f 2 m) {ε : ℝ} (hε : 0 ≤ ε) (h : eLpNorm f 2 m ≤ ENNReal.ofReal ε) : ∫ x, ‖f x‖ ^ 2 ∂m ≤ ε ^ 2 := by
  rw [← norm_sq_toLp hf, Lp.norm_toLp]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
  exact ENNReal.toReal_le_of_le_ofReal hε h

omit [InnerProductSpace ℝ X] in
theorem enorm_toLp_sq (hf : MemLp f 2 m) : ‖hf.toLp‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂m := by
  rw [Lp.enorm_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_mul]
  norm_num

end Norms

/-! ### Operators of multiplication -/

section Mul

variable [MeasurableSpace F] {ν : Measure F} [TopologicalSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem memLp_mul (a : F →ᵇ (X →L[ℝ] X)) (f : Lp X 2 ν) : MemLp (fun x ↦ a x (f x)) 2 ν :=
  MemLp.of_le_mul (c := ‖a‖) (Lp.memLp f) (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (a.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f)))
    (Eventually.of_forall fun x ↦ ((a x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _)))

/-- **The operator of multiplication** by a bounded continuous field of operators. -/
def mulOp (ν : Measure F) (a : F →ᵇ (X →L[ℝ] X)) : Lp X 2 ν →L[ℝ] Lp X 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mul a f).toLp
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, map_add]; rfl
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, map_smul]; rfl }
    ‖a‖ fun f ↦ by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_mul a f).coeFn_toLp] with x hx
      change ‖((memLp_mul a f).toLp : F → X) x‖ ≤ _
      rw [hx]
      exact ((a x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))

theorem coeFn_mulOp (a : F →ᵇ (X →L[ℝ] X)) (f : Lp X 2 ν) : mulOp ν a f =ᵐ[ν] fun x ↦ a x (f x) := (memLp_mul a f).coeFn_toLp

theorem norm_mulOp_sub_le {a b : F →ᵇ (X →L[ℝ] X)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖a x - b x‖ ≤ C) : ‖mulOp ν a - mulOp ν b‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (mulOp ν a f) (mulOp ν b f), coeFn_mulOp a f, coeFn_mulOp b f] with x h1 h2 h3
  rw [sub_apply, h1, Pi.sub_apply, h2, h3, ← sub_apply]
  exact ((a x - b x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))

theorem inner_mulOp_toLp (a : F →ᵇ (X →L[ℝ] X)) {f g : F → X} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : ⟪mulOp ν a hf.toLp, hg.toLp⟫ = ∫ x, ⟪a x (f x), g x⟫ ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp a hf.toLp, hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3]

theorem mulOp_symm {a : F →ᵇ (X →L[ℝ] X)} (ha : ∀ x v w, ⟪a x v, w⟫ = ⟪v, a x w⟫) (f g : Lp X 2 ν) : ⟪mulOp ν a f, g⟫ = ⟪f, mulOp ν a g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulOp a f, coeFn_mulOp a g] with x h1 h2
  rw [h1, h2, ha]

end Mul

/-! ### Curves -/

variable [MeasurableSpace F] {ν : Measure F} [SFinite ν]

open scoped Classical in
/-- **The function `φ` of `(t, x)` as a curve `t ↦ φ(t, ·)` in `L²(F)`**; `0` if `φ(t, ·)` is not in `L²`. -/
def curve (ν : Measure F) (φ : ℝ × F → X) (t : ℝ) : Lp X 2 ν := if h : MemLp (fun x ↦ φ (t, x)) 2 ν then h.toLp else 0

omit [InnerProductSpace ℝ X] [SFinite ν] in
theorem curve_of_memLp {φ : ℝ × F → X} {t : ℝ} (h : MemLp (fun x ↦ φ (t, x)) 2 ν) : curve ν φ t = h.toLp := dif_pos h

omit [InnerProductSpace ℝ X] [SFinite ν] in
theorem curve_congr {φ ψ : ℝ × F → X} {t : ℝ} (h : ∀ x, φ (t, x) = ψ (t, x)) : curve ν φ t = curve ν ψ t := by
  have h1 : (fun x ↦ φ (t, x)) = fun x ↦ ψ (t, x) := funext h
  by_cases h2 : MemLp (fun x ↦ φ (t, x)) 2 ν
  · rw [curve_of_memLp h2, curve_of_memLp (h1 ▸ h2)]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall h)
  · rw [curve, curve, dif_neg h2, dif_neg (h1 ▸ h2)]

omit [InnerProductSpace ℝ X] in
theorem ae_memLp {φ : ℝ × F → X} (hφ : MemLp φ 2 ((volume : Measure ℝ).prod ν)) : ∀ᵐ t, MemLp (fun x ↦ φ (t, x)) 2 ν := by
  filter_upwards [hφ.1.prodMk_left, ((memLp_two_iff_integrable_sq_norm hφ.1).1 hφ).prod_right_ae] with t h1 h2
  exact (memLp_two_iff_integrable_sq_norm h1).2 h2

omit [SFinite ν] in
theorem inner_curve {φ ψ : ℝ × F → X} {t : ℝ} (h : MemLp (fun x ↦ φ (t, x)) 2 ν) (h' : MemLp (fun x ↦ ψ (t, x)) 2 ν) : ⟪curve ν φ t, curve ν ψ t⟫ = ∫ x, ⟪φ (t, x), ψ (t, x)⟫ ∂ν := by
  rw [curve_of_memLp h, curve_of_memLp h', inner_toLp]

omit [SFinite ν] in
theorem norm_sq_curve {φ : ℝ × F → X} {t : ℝ} (h : MemLp (fun x ↦ φ (t, x)) 2 ν) : ‖curve ν φ t‖ ^ 2 = ∫ x, ‖φ (t, x)‖ ^ 2 ∂ν := by
  rw [curve_of_memLp h, norm_sq_toLp]

omit [InnerProductSpace ℝ X] [SFinite ν] in
theorem curve_sub {φ ψ : ℝ × F → X} {t : ℝ} (h : MemLp (fun x ↦ φ (t, x)) 2 ν) (h' : MemLp (fun x ↦ ψ (t, x)) 2 ν) : curve ν (fun z ↦ φ z - ψ z) t = curve ν φ t - curve ν ψ t := by
  rw [curve_of_memLp h, curve_of_memLp h', curve_of_memLp (h.sub h'), ← MemLp.toLp_sub]
  rfl

theorem integrable_norm_sq_curve {φ : ℝ × F → X} (hφ : MemLp φ 2 ((volume : Measure ℝ).prod ν)) : Integrable fun t ↦ ‖curve ν φ t‖ ^ 2 := by
  have h1 := ((memLp_two_iff_integrable_sq_norm hφ.1).1 hφ).integral_prod_left
  exact h1.congr ((ae_memLp hφ).mono fun t ht ↦ (norm_sq_curve ht).symm)

theorem integral_norm_sq_curve {φ : ℝ × F → X} (hφ : MemLp φ 2 ((volume : Measure ℝ).prod ν)) : ∫ t, ‖curve ν φ t‖ ^ 2 = ∫ z, ‖φ z‖ ^ 2 ∂(volume : Measure ℝ).prod ν := by
  rw [integral_prod _ ((memLp_two_iff_integrable_sq_norm hφ.1).1 hφ)]
  exact integral_congr_ae ((ae_memLp hφ).mono fun t ht ↦ norm_sq_curve ht)

omit [InnerProductSpace ℝ X] in
/-- **The curve is measurable**, if `φ` is a limit of functions whose curves are measurable. -/
theorem aestronglyMeasurable_curve {φ : ℝ × F → X} (hφ : MemLp φ 2 ((volume : Measure ℝ).prod ν))
    (happ : ∀ ε > 0, ∃ ψ : ℝ × F → X, MemLp ψ 2 ((volume : Measure ℝ).prod ν) ∧ AEStronglyMeasurable (curve ν ψ) volume ∧ eLpNorm (fun z ↦ φ z - ψ z) 2 ((volume : Measure ℝ).prod ν) ≤ ENNReal.ofReal ε) :
    AEStronglyMeasurable (curve ν φ) volume := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k ↦ by positivity
  choose ψ hψ hψm hψe using fun k : ℕ ↦ happ _ (hpos k)
  set N : ℕ → ℝ → ENNReal := fun k t ↦ ∫⁻ x, ‖φ (t, x) - ψ k (t, x)‖ₑ ^ (2 : ℝ) ∂ν with hN
  have hae : ∀ k, AEMeasurable (fun z ↦ ‖φ z - ψ k z‖ₑ ^ (2 : ℝ)) ((volume : Measure ℝ).prod ν) := fun k ↦ ((hφ.sub (hψ k)).1.enorm).pow_const _
  have hNm : ∀ k, AEMeasurable (N k) volume := fun k ↦ (hae k).lintegral_prod_right'
  have hNi : ∀ k, ∫⁻ t, N k t ≤ ENNReal.ofReal ((1 / 2) ^ k) := fun k ↦ by
    rw [hN]
    dsimp only
    rw [← lintegral_prod _ (hae k)]
    have h1 := ENNReal.rpow_le_rpow (hψe k) (by norm_num : (0 : ℝ) ≤ 2)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_mul] at h1
    rw [show (1 / (2 : ENNReal).toReal * 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one, show (2 : ENNReal).toReal = 2 by norm_num] at h1
    refine h1.trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hpos k).le (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 := hpos k
    rw [Real.rpow_two]
    nlinarith
  have hsum : ∫⁻ t, ∑' k, N k t ≠ ⊤ := by
    rw [lintegral_tsum hNm]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hNi)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hpos k).le) (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hfin := ae_lt_top' (AEMeasurable.tsum hNm) hsum
  refine aestronglyMeasurable_of_tendsto_ae atTop hψm ?_
  filter_upwards [hfin, ae_memLp hφ, ae_all_iff.2 fun k ↦ ae_memLp (hψ k)] with t h1 h2 h3
  have h4 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h1.ne
  have h5 : ∀ k, ‖curve ν (ψ k) t - curve ν φ t‖ₑ = N k t ^ (1 / 2 : ℝ) := fun k ↦ by
    have h7 : N k t = ‖curve ν (fun z ↦ φ z - ψ k z) t‖ₑ ^ (2 : ℝ) := by
      rw [curve_of_memLp (φ := fun z ↦ φ z - ψ k z) (h2.sub (h3 k)), enorm_toLp_sq]
    rw [h7, ← ENNReal.rpow_mul, ← enorm_neg, neg_sub, ← curve_sub h2 (h3 k)]
    norm_num
  rw [tendsto_iff_edist_tendsto_0]
  have h6 : Tendsto (fun k ↦ N k t ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h4
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
    exact this
  refine h6.congr fun k ↦ ?_
  rw [edist_eq_enorm_sub, h5]

theorem memLp_curve {φ : ℝ × F → X} (hφ : MemLp φ 2 ((volume : Measure ℝ).prod ν)) (hm : AEStronglyMeasurable (curve ν φ) volume) : MemLp (curve ν φ) 2 volume :=
  (memLp_two_iff_integrable_sq_norm hm).2 (integrable_norm_sq_curve hφ)

end Lorentz.OsgoodWavesN
