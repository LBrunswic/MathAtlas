import Lorentz.OsgoodWavesN.Corollaries
import Lorentz.Minkowski

/-!
# A static metric in every dimension which is not Lipschitz, whose light cones dominate

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.**

* `cuspMetric F`: `-(1 + √|x|) dt² + |dx|²` on `ℝ × F`, `F` a real inner product space; `cuspMetric_not_isLocallyLipschitz` for `F ≠ 0`.
* **`cuspTime_dominatesAE`**: its closed light cones have push-up and dominate the wave equation in `H¹_loc`, for every `F` of finite dimension.
* `minkowskiTime_dominatesAE`: Minkowski space.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace OsgoodWavesN

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The form `-(1 + √|x|) dt² + |dx|²` at `(t, x)`. -/
def cuspForm (p : ℝ × F) : (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ :=
  minkowskiForm F - √‖p.2‖ • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ F) (ContinuousLinearMap.fst ℝ ℝ F)

theorem cuspForm_apply (p v w : ℝ × F) : cuspForm F p v w = -((1 + √‖p.2‖) * (v.1 * w.1)) + inner ℝ v.2 w.2 := by
  simp [cuspForm]; ring

theorem isLorentzForm_cuspForm (p : ℝ × F) : IsLorentzForm (cuspForm F p) := by
  have h0 : 0 < 1 + √‖p.2‖ := by positivity
  refine ⟨fun v w ↦ by rw [cuspForm_apply, cuspForm_apply, mul_comm v.1, real_inner_comm], (1, 0), by rw [cuspForm_apply]; simp; linarith, fun v hv hv0 ↦ ?_⟩
  rw [cuspForm_apply] at hv ⊢
  have h1 : v.1 = 0 := by
    have h2 : (1 + √‖p.2‖) * v.1 = 0 := by simpa using hv
    exact (mul_eq_zero.1 h2).resolve_left h0.ne'
  have h3 : v.2 ≠ 0 := fun h ↦ hv0 (Prod.ext h1 h)
  rw [h1]
  simp only [mul_zero, neg_zero, zero_add, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.2 h3) 2

theorem continuous_cuspForm : Continuous (cuspForm F) := continuous_const.sub ((continuous_snd.norm.sqrt).smul continuous_const)

/-- **`-(1 + √|x|) dt² + |dx|²`** on `ℝ × F`. -/
def cuspMetric : Metric (ℝ × F) (ℝ × F) := Metric.ofFormSpace (cuspForm F) (isLorentzForm_cuspForm F) (continuous_cuspForm F)

/-- Its time orientation by `∂_t`. -/
def cuspTime : TimeOrientation (cuspMetric F) where
  field _ := ((1, 0) : ℝ × F)
  continuous_field := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × F)).symm.continuous.comp (f := fun x : ℝ × F ↦ ((x, (1, 0)) : ModelProd (ℝ × F) (ℝ × F))) (continuous_id.prodMk continuous_const)
  timelike p := by
    change cuspForm F p (1, 0) (1, 0) < 0
    rw [cuspForm_apply]
    have h0 : 0 < 1 + √‖p.2‖ := by positivity
    simp; linarith

/-- **It is not locally Lipschitz.** -/
theorem cuspMetric_not_isLocallyLipschitz [Nontrivial F] : ¬ (cuspMetric F).IsLocallyLipschitz := by
  intro h
  obtain ⟨K, s, hs, hK⟩ := (Metric.ofFormSpace_isLocallyLipschitz_iff _ _ _).1 h (0, 0)
  obtain ⟨ρ, hρ, hball⟩ := _root_.Metric.mem_nhds_iff.1 hs
  obtain ⟨e, he⟩ := exists_norm_eq F (zero_le_one (α := ℝ))
  set v : ℝ × F := (1, 0) with hv
  set C : ℝ := K * ‖v‖ * ‖v‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have key : ∀ x : ℝ, 0 < x → x < ρ → √x ≤ C * x := by
    intro x hx hxρ
    have hn : ‖x • e‖ = x := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hx.le]
    have h3 : dist ((0, x • e) : ℝ × F) (0, 0) = x := by rw [Prod.dist_eq, dist_self, dist_zero_right, hn, max_eq_right hx.le]
    have h1 : ((0, x • e) : ℝ × F) ∈ s := hball (by rw [_root_.Metric.mem_ball]; exact h3.trans_lt hxρ)
    have h2 := hK.dist_le_mul _ h1 _ (mem_of_mem_nhds hs)
    rw [h3, dist_eq_norm] at h2
    have h4 := (cuspForm F (0, x • e) - cuspForm F (0, 0)).le_opNorm₂ v v
    have h5 : (cuspForm F (0, x • e) - cuspForm F (0, 0)) v v = -√x := by
      rw [sub_apply, sub_apply, cuspForm_apply, cuspForm_apply]; simp [hv, hn]
    rw [h5, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h4
    calc √x ≤ ‖cuspForm F (0, x • e) - cuspForm F (0, 0)‖ * ‖v‖ * ‖v‖ := h4
      _ ≤ K * x * ‖v‖ * ‖v‖ := by gcongr
      _ ≤ C * x := by rw [hC]; nlinarith
  set x := min (ρ / 2) (1 / (4 * C ^ 2)) with hx
  have hx0 : 0 < x := lt_min (by positivity) (by positivity)
  have h1 := key x hx0 ((min_le_left _ _).trans_lt (by linarith))
  have h2 : x ≤ 1 / (4 * C ^ 2) := min_le_right _ _
  have h3 : x = √x * √x := (Real.mul_self_sqrt hx0.le).symm
  have h4 : 0 < √x := Real.sqrt_pos.2 hx0
  have h5 : 1 ≤ C * √x := by
    have : √x * 1 ≤ √x * (C * √x) := by nlinarith
    exact le_of_mul_le_mul_left this h4
  have h6 : 1 ≤ C ^ 2 * x := by nlinarith
  have h7 : C ^ 2 * x ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  linarith

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **The closed light cones of `-(1 + √|x|) dt² + |dx|²` have push-up, and they dominate the wave equation in `H¹_loc`**, in every dimension. -/
theorem cuspTime_dominatesAE (μ : Measure (ℝ × F)) [μ.IsAddHaarMeasure] : (cuspTime F).coneCausality.PushUp ∧ DominatesEquationAE (cuspTime F).coneCausality (waveEquation (cuspMetric F)) μ :=
  coneCausality_dominatesAE_of_invariant (cuspTime F) μ (T := (1, 0)) (fun p ↦ (cuspTime F).timelike p) fun y r ↦ by
    change cuspForm F _ = cuspForm F _
    simp [cuspForm]

/-- Minkowski space. -/
theorem minkowskiTime_dominatesAE (μ : Measure (ℝ × F)) [μ.IsAddHaarMeasure] : DominatesEquationAE (minkowskiTime F).coneCausality (waveEquation (minkowski F)) μ :=
  (coneCausality_dominatesAE_of_invariant (minkowskiTime F) μ (T := (1, 0)) (fun p ↦ (minkowskiTime F).timelike p) fun _ _ ↦ rfl).2

end OsgoodWavesN

end Lorentz
