import Lorentz.OsgoodWavesN.Corollaries
import Lorentz.OsgoodWavesN.Classical
import Lorentz.OsgoodWavesN.Examples
import Lorentz.OsgoodDuality.LinearOde

/-!
# An instance in dimension `1 + 2` whose modulus along the time is not Lipschitz, with solutions which are not zero

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.**

`wMetric`: `-dt² + e(t) |dx|²` on `ℝ × ℝ²`, `e(t) = 1 + ω(|t|)`, `ω(s) = s log (1/s)` near `0`. The metrics of `Examples` do not depend on the time; this one is not Lipschitz in it.

* `waveNear_of_flux`: a function of class `C¹` whose flux `√|g| g^{ij} ∂_j u` is of class `C¹`, with no divergence, is a solution. `u` is not asked to be of class `C²`.
* **`wMetric_dominatesAE`**: `wMetric` is not locally Lipschitz, its closed light cones have push-up and dominate the equation in `H¹_loc`; and for each `k ∈ ℝ²` and each `b` the function `f(t) cos ⟨k, x⟩` is a solution, where `f' = q/e`,
  `q' = -|k|² f`, `f(0) = 1`, `q(0) = b`.

## SCOPE (disclosed)

* The coefficients depend on the time only. In this case uniqueness is expected with no modulus, mode by mode; the solutions show that the equation is not empty, and not that Osgood's condition is needed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory Module
open scoped Manifold ContDiff RealInnerProductSpace
set_option maxSynthPendingDepth 3
noncomputable section
namespace Lorentz.OsgoodWavesN

/-- A function of class C¹ whose flux is of class C¹ with no divergence is a weak solution. -/
theorem waveNear_of_flux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hL : ∀ x, IsLorentzForm (G x)) {u : E → ℝ} (hu : ContDiff ℝ 1 u) {V : E → E} (hV : ContDiff ℝ 1 V)
    (hVu : ∀ x, fluxOp (G x) (fderiv ℝ u x) = V x) (h0 : ∀ x, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) = 0) (p : E) : WaveNear G u p := by
  refine ⟨Metric.ball p 1, fderiv ℝ u, Metric.isOpen_ball, Metric.mem_ball_self one_pos, isH1On_of_contDiffOn isOpen_univ hu.contDiffOn (subset_univ _), fun ψ hψ ↦ ?_⟩
  have h1 := integral_div (μ := (Measure.addHaar : Measure E)) isOpen_univ hV.contDiffOn ((hψ.mono (subset_univ _)).of_le (by norm_cast))
  simp only [h0, mul_zero, integral_zero, neg_zero] at h1
  rw [← h1]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only []; rw [fluxOp_symm (hL x), hVu])

/-- The space `ℝ²`. -/
abbrev F2 := EuclideanSpace ℝ (Fin 2)

/-- `e(t) = 1 + ω(|t|)`. -/
def ee (t : ℝ) : ℝ := 1 + logModulus |t|
theorem ee_pos (t : ℝ) : 1 ≤ ee t := le_add_of_nonneg_right (isConcaveModulus_logModulus.isModulus.nonneg (abs_nonneg t))
theorem continuous_ee : Continuous ee := continuous_const.add (isConcaveModulus_logModulus.continuousOn.comp_continuous continuous_abs fun t ↦ abs_nonneg t)

/-- The form `-dt² + e(t) |dx|²` at `(t, x)`. -/
def wForm (p : ℝ × F2) : (ℝ × F2) →L[ℝ] (ℝ × F2) →L[ℝ] ℝ :=
  minkowskiForm F2 + logModulus |p.1| • ((innerForm F2).bilinearComp (ContinuousLinearMap.snd ℝ ℝ F2) (ContinuousLinearMap.snd ℝ ℝ F2))
theorem wForm_apply (p v w : ℝ × F2) : wForm p v w = -(v.1 * w.1) + ee p.1 * ⟪v.2, w.2⟫ := by
  simp [wForm, ee]; ring

/-- `(t, x) ↦ (t, √e x)`. -/
def sc (t : ℝ) : (ℝ × F2) →L[ℝ] (ℝ × F2) := (ContinuousLinearMap.id ℝ ℝ).prodMap (√(ee t) • ContinuousLinearMap.id ℝ F2)
theorem sc_apply (t : ℝ) (v : ℝ × F2) : sc t v = (v.1, √(ee t) • v.2) := rfl
theorem wForm_eq (p : ℝ × F2) : wForm p = (minkowskiForm F2).bilinearComp (sc p.1) (sc p.1) := by
  have h0 := zero_le_one.trans (ee_pos p.1)
  ext v w <;> simp [wForm_apply, sc_apply, inner_smul_left, inner_smul_right, ← mul_assoc, Real.mul_self_sqrt h0]
theorem det_sc (t : ℝ) : (sc t).det = ee t := by
  have h0 := zero_le_one.trans (ee_pos t)
  have h1 : ((sc t : (ℝ × F2) →L[ℝ] (ℝ × F2)) : (ℝ × F2) →ₗ[ℝ] (ℝ × F2)) = (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (√(ee t) • (LinearMap.id : F2 →ₗ[ℝ] F2)) := rfl
  change LinearMap.det _ = _
  rw [h1, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id]
  simp [Real.sq_sqrt h0]
theorem mink_lor : IsLorentzForm (minkowskiForm F2) := by
  have := isLorentzForm_cuspForm F2 0
  simpa [cuspForm] using this
theorem sc_inv (t : ℝ) : (sc t).IsInvertible := isInvertible_of_det_ne_zero (by rw [det_sc]; exact (zero_lt_one.trans_le (ee_pos t)).ne')
theorem wForm_lor (p : ℝ × F2) : IsLorentzForm (wForm p) := by
  have h0 := zero_lt_one.trans_le (ee_pos p.1)
  refine ⟨fun v w ↦ by rw [wForm_apply, wForm_apply, mul_comm v.1, real_inner_comm], (1, 0), by rw [wForm_apply]; simp, fun v hv hv0 ↦ ?_⟩
  rw [wForm_apply] at hv ⊢
  have h1 : v.1 = 0 := by simpa using hv
  have h3 : v.2 ≠ 0 := fun h ↦ hv0 (Prod.ext h1 h)
  rw [h1, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 h3
  simp; positivity
theorem continuous_wForm : Continuous wForm :=
  Continuous.add (f := fun _ ↦ minkowskiForm F2) continuous_const (((isConcaveModulus_logModulus.continuousOn.comp_continuous continuous_abs fun t ↦ abs_nonneg t).comp continuous_fst).smul continuous_const)

/-- **`-dt² + e(t) |dx|²`** on `ℝ × ℝ²`. -/
def wMetric : Metric (ℝ × F2) (ℝ × F2) := Metric.ofFormSpace wForm wForm_lor continuous_wForm

/-- Its time orientation by `∂_t`. -/
def wTime : TimeOrientation wMetric where
  field _ := ((1, 0) : ℝ × F2)
  continuous_field := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × F2)).symm.continuous.comp (f := fun x : ℝ × F2 ↦ ((x, (1, 0)) : ModelProd (ℝ × F2) (ℝ × F2))) (continuous_id.prodMk continuous_const)
  timelike p := by
    change wForm p (1, 0) (1, 0) < 0
    rw [wForm_apply]; simp

theorem wForm_sub (y : ℝ × F2) (r : ℝ) (v w : ℝ × F2) : |wForm (y + r • ((1, 0) : ℝ × F2)) v w - wForm y v w| ≤ 1 * logModulus |r| * ‖v‖ * ‖w‖ := by
  have h1 : wForm (y + r • ((1, 0) : ℝ × F2)) v w - wForm y v w = (logModulus |y.1 + r| - logModulus |y.1|) * ⟪v.2, w.2⟫ := by
    rw [wForm_apply, wForm_apply]; simp [ee]; ring
  have h2 := isConcaveModulus_logModulus.abs_sub_le (y.1 + r) y.1
  rw [add_sub_cancel_left] at h2
  have h3 : |⟪v.2, w.2⟫| ≤ ‖v‖ * ‖w‖ := (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le v) (norm_snd_le w) (norm_nonneg _) (norm_nonneg _))
  rw [h1, abs_mul, one_mul, mul_assoc]
  exact mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2)

theorem wMetric_time (x : ℝ × F2) : wMetric.HasTimeModulusAt logModulus x := by
  have hf : ∀ y, wMetric.form y = wForm y := fun y ↦ Metric.form_ofFormSpace _ _ _ y
  refine ⟨chartAt _ x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source _ x, (1, 0), ?_, 1, univ, univ_mem, fun y _ r _ v w ↦ ?_⟩
  · rw [coordIn_chartAt_self, hf, wForm_apply]; simp
  · rw [coordIn_chartAt_self, coordIn_chartAt_self, hf, hf]; exact wForm_sub y r v w

theorem wMetric_not_lip : ¬ wMetric.IsLocallyLipschitz := by
  intro h
  obtain ⟨K, s, hs, hK⟩ := (Metric.ofFormSpace_isLocallyLipschitz_iff _ _ _).1 h (0, 0)
  set v : ℝ × F2 := (0, EuclideanSpace.single 0 1) with hv
  set C : ℝ := K * ‖v‖ * ‖v‖ with hC
  have hc : Tendsto (fun t : ℝ ↦ ((t, 0) : ℝ × F2)) (𝓝[>] 0) (𝓝 (0, 0)) := (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := (((hc.eventually hs).and (tendsto_logModulus_div.eventually_gt_atTop C)).and self_mem_nhdsWithin).exists
  have ht : 0 < t := h3
  have h4 := hK.dist_le_mul _ h1 _ (mem_of_mem_nhds hs)
  have h5 : dist ((t, 0) : ℝ × F2) (0, 0) = t := by rw [Prod.dist_eq, dist_self, dist_zero_right, Real.norm_of_nonneg ht.le, max_eq_left ht.le]
  rw [h5, dist_eq_norm] at h4
  have h6 := (wForm (t, 0) - wForm (0, 0)).le_opNorm₂ v v
  have h7 : (wForm (t, 0) - wForm (0, 0)) v v = logModulus t := by
    rw [sub_apply, sub_apply, wForm_apply, wForm_apply]; simp [hv, ee, abs_of_pos ht, isConcaveModulus_logModulus.zero]
  rw [h7] at h6
  have h8 : logModulus t ≤ C * t := by
    refine (le_abs_self _).trans (h6.trans ?_)
    calc _ ≤ K * t * ‖v‖ * ‖v‖ := by gcongr
      _ = C * t := by rw [hC]; ring
  exact absurd ((div_le_iff₀ ht).2 h8) (not_le.2 h2)

/-- The constant of the density of Minkowski space, in the basis of `formDet`. -/
def cF : ℝ := √|formDet (minkowskiForm F2)|
theorem flux_mink (τ : ℝ) (k : F2) : fluxOp (minkowskiForm F2) (τ • ContinuousLinearMap.fst ℝ ℝ F2 + (innerSL ℝ k) ∘L ContinuousLinearMap.snd ℝ ℝ F2) = cF • ((-τ, k) : ℝ × F2) := by
  rw [fluxOp, smul_apply, cF]
  congr 1
  refine mink_lor.isInvertible.inverse_apply_eq.2 ?_
  ext v <;> simp

/-- the flux of `τ dt + ⟨k, dx⟩` -/
theorem flux_w (p : ℝ × F2) (τ : ℝ) (k : F2) : fluxOp (wForm p) (τ • ContinuousLinearMap.fst ℝ ℝ F2 + (innerSL ℝ k) ∘L ContinuousLinearMap.snd ℝ ℝ F2) = cF • ((-(ee p.1 * τ), k) : ℝ × F2) := by
  have h0 := zero_lt_one.trans_le (ee_pos p.1)
  have hB : wForm p (-(τ), (ee p.1)⁻¹ • k) = τ • ContinuousLinearMap.fst ℝ ℝ F2 + (innerSL ℝ k) ∘L ContinuousLinearMap.snd ℝ ℝ F2 := by
    ext v <;> simp [wForm_apply, inner_smul_left, h0.ne']
  have hd : √|formDet (wForm p)| = ee p.1 * cF := by
    rw [wForm_eq, formDet_comp, det_sc, abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0.le, cF]
  rw [fluxOp, smul_apply, (wForm_lor p).isInvertible.inverse_apply_eq.2 hB.symm, hd, mul_comm, mul_smul]
  congr 1
  ext <;> simp [h0.ne']

/-- `f' = q/e`, `q' = -κ² f`, `f(0) = 1`, `q(0) = b`. -/
theorem exists_mode (κ b : ℝ) : ∃ f q : ℝ → ℝ, f 0 = 1 ∧ q 0 = b ∧ (∀ t, HasDerivAt f (q t / ee t) t) ∧ ∀ t, HasDerivAt q (-(κ ^ 2) * f t) t := by
  let L : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun t ↦ ((ee t)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-(κ ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hee : Continuous fun t ↦ (ee t)⁻¹ := continuous_ee.inv₀ fun t ↦ (zero_lt_one.trans_le (ee_pos t)).ne'
  have hL : Continuous L := continuous_clm_apply.2 fun y ↦ by
    change Continuous fun t ↦ ((ee t)⁻¹ • y.2, -(κ ^ 2) • y.1)
    fun_prop
  set v : ℝ × ℝ := (1, b)
  let p : ℝ → ℝ × ℝ := fun t ↦ v + t • L 0 v
  have hpc : Continuous p := by fun_prop
  have hp : ∀ t, HasDerivAt p (L 0 v) t := fun t ↦ (((hasDerivAt_id t).smul_const (L 0 v)).const_add v).congr_deriv (one_smul _ _)
  let c : ℝ → ℝ × ℝ := fun t ↦ L t (p t) - L 0 v
  have hc : Continuous c := (hL.clm_apply hpc).sub continuous_const
  have hc0 : c 0 = 0 := by simp [c, p]
  obtain ⟨z, hz0, hz⟩ := OsgoodDuality.exists_linearOde (b := fun t ↦ c (max t 0)) hL (hc.comp (by fun_prop)) fun t ht ↦ by rw [max_eq_right ht, hc0]
  obtain ⟨y, hy0, hy⟩ := OsgoodDuality.exists_linearOde_backward (T := 0) (b := fun t ↦ c (min t 0)) hL (hc.comp (by fun_prop)) fun t ht ↦ by rw [min_eq_right ht, hc0]
  have h : ∀ t, HasDerivAt (fun t ↦ p t + z t + y t) (L t (p t + z t + y t)) t := fun t ↦ by
    refine (((hp t).add (hz t)).add (hy t)).congr_deriv ?_
    have h1 : c (max t 0) + c (min t 0) = c t := by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, min_eq_left h, hc0, zero_add]
      · rw [max_eq_left h, min_eq_right h, hc0, add_zero]
    calc _ = L 0 v + L t (z t) + L t (y t) + (c (max t 0) + c (min t 0)) := by abel
      _ = _ := by rw [h1, map_add, map_add]; simp only [c]; abel
  refine ⟨fun t ↦ (p t + z t + y t).1, fun t ↦ (p t + z t + y t).2, by simp [p, v, hz0 0 le_rfl, hy0 0 le_rfl], by simp [p, v, hz0 0 le_rfl, hy0 0 le_rfl], fun t ↦ ?_, fun t ↦ ?_⟩
  · refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h t)).congr_deriv ?_
    change (ee t)⁻¹ * _ = _
    rw [div_eq_inv_mul]; rfl
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h t)

theorem wave_solution (k : F2) {f q : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (q t / ee t) t) (hq : ∀ t, HasDerivAt q (-(‖k‖ ^ 2) * f t) t) :
    (waveEquation wMetric).IsSolution fun z ↦ f z.1 * Real.cos ⟪k, z.2⟫ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hf t).continuousAt
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun t ↦ (hq t).continuousAt
  have hf1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.2 ⟨fun t ↦ (hf t).differentiableAt, by
    rw [show deriv f = fun t ↦ q t / ee t from funext fun t ↦ (hf t).deriv]
    exact hqc.div continuous_ee fun t ↦ (zero_lt_one.trans_le (ee_pos t)).ne'⟩
  have hq1 : ContDiff ℝ 1 q := contDiff_one_iff_deriv.2 ⟨fun t ↦ (hq t).differentiableAt, by
    rw [show deriv q = fun t ↦ -(‖k‖ ^ 2) * f t from funext fun t ↦ (hq t).deriv]
    exact continuous_const.mul hfc⟩
  have hk : ContDiff ℝ 1 fun z : ℝ × F2 ↦ ⟪k, z.2⟫ := contDiff_const.inner ℝ contDiff_snd
  have hkd : ∀ z : ℝ × F2, HasFDerivAt (fun z : ℝ × F2 ↦ ⟪k, z.2⟫) ((innerSL ℝ k) ∘L ContinuousLinearMap.snd ℝ ℝ F2) z := fun z ↦ ((innerSL ℝ k) ∘L ContinuousLinearMap.snd ℝ ℝ F2).hasFDerivAt
  have hfst : ∀ z : ℝ × F2, HasFDerivAt (fun z : ℝ × F2 ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ F2) z := fun z ↦ hasFDerivAt_fst
  have hu : ContDiff ℝ 1 fun z : ℝ × F2 ↦ f z.1 * Real.cos ⟪k, z.2⟫ := (hf1.comp contDiff_fst).mul (Real.contDiff_cos.comp hk)
  rw [waveEquation_isSolution_iff]
  intro p e he _
  rw [chartedSpaceSelf_atlas] at he
  subst he
  have hG : wMetric.coordIn (OpenPartialHomeomorph.refl (ℝ × F2)) = wForm := funext fun y ↦ by
    have := coordIn_chartAt_self (g := wMetric) p y
    exact this.trans (Metric.form_ofFormSpace _ _ _ y)
  rw [hG]
  refine waveNear_of_flux wForm_lor hu (V := fun z ↦ (-(q z.1) * Real.cos ⟪k, z.2⟫) • (cF • ((1, 0) : ℝ × F2)) + (-(f z.1) * Real.sin ⟪k, z.2⟫) • (cF • ((0, k) : ℝ × F2))) ?_ (fun z ↦ ?_) (fun z ↦ ?_) _
  · exact (((hq1.comp contDiff_fst).neg.mul (Real.contDiff_cos.comp hk)).smul contDiff_const).add (((hf1.comp contDiff_fst).neg.mul (Real.contDiff_sin.comp hk)).smul contDiff_const)
  · have h0 := zero_lt_one.trans_le (ee_pos z.1)
    have h1 : HasFDerivAt (fun z : ℝ × F2 ↦ f z.1 * Real.cos ⟪k, z.2⟫) ((q z.1 / ee z.1 * Real.cos ⟪k, z.2⟫) • ContinuousLinearMap.fst ℝ ℝ F2 + (innerSL ℝ ((-(f z.1) * Real.sin ⟪k, z.2⟫) • k)) ∘L ContinuousLinearMap.snd ℝ ℝ F2) z := by
      refine (((hf z.1).comp_hasFDerivAt z (hfst z)).mul (hkd z).cos).congr_fderiv ?_
      ext v <;> simp <;> ring
    rw [h1.fderiv, flux_w]
    ext <;> simp <;> field_simp
  · have h1 := ((((hq z.1).comp_hasFDerivAt z (hfst z)).neg.mul (hkd z).cos).smul_const (cF • ((1, 0) : ℝ × F2))).add ((((hf z.1).comp_hasFDerivAt z (hfst z)).neg.mul (hkd z).sin).smul_const (cF • ((0, k) : ℝ × F2)))
    have h2 : fderiv ℝ (fun z : ℝ × F2 ↦ (-(q z.1) * Real.cos ⟪k, z.2⟫) • (cF • ((1, 0) : ℝ × F2)) + (-(f z.1) * Real.sin ⟪k, z.2⟫) • (cF • ((0, k) : ℝ × F2))) z = _ := h1.fderiv
    rw [h2]
    have h3 : ∀ (a : (ℝ × F2) →L[ℝ] ℝ) (w : ℝ × F2), LinearMap.trace ℝ (ℝ × F2) ((a.smulRight w : (ℝ × F2) →L[ℝ] (ℝ × F2)) : (ℝ × F2) →ₗ[ℝ] (ℝ × F2)) = a w := fun a w ↦ LinearMap.trace_smulRight (a : (ℝ × F2) →ₗ[ℝ] ℝ) w
    rw [ContinuousLinearMap.toLinearMap_add, map_add, h3, h3]
    simp; ring

/-- **An instance in dimension `1 + 2`**: not Lipschitz in the time, dominated, with solutions of every space frequency. -/
theorem wMetric_dominatesAE : ¬ wMetric.IsLocallyLipschitz ∧ wTime.coneCausality.PushUp ∧ DominatesEquationAE wTime.coneCausality (waveEquation wMetric) volume ∧
    ∀ (k : F2) (b : ℝ), ∃ f q : ℝ → ℝ, f 0 = 1 ∧ q 0 = b ∧ (∀ t, HasDerivAt f (q t / ee t) t) ∧ (∀ t, HasDerivAt q (-(‖k‖ ^ 2) * f t) t) ∧
      (waveEquation wMetric).IsSolution fun z ↦ f z.1 * Real.cos ⟪k, z.2⟫ :=
  have h := osgood_pushUp_and_dominates wTime (isLebesgueClass_self volume) fun x ↦ ⟨_, isConcaveModulus_logModulus.isModulus, osgood_logModulus, wMetric_time x⟩
  ⟨wMetric_not_lip, h.1, h.2.2.1, fun k b ↦
    let ⟨f, q, h1, h2, h3, h4⟩ := exists_mode ‖k‖ b
    ⟨f, q, h1, h2, h3, h4, wave_solution k h3 h4⟩⟩
end Lorentz.OsgoodWavesN
