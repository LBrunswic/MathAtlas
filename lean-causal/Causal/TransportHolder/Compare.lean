import Causal.TransportHolder.Dominates
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The weak transport equation and the curves of `(1, f)`

Programme target `T-loc-transport-holder`, the remarks. **No label is marked**: there is no paper and no ledger. `f` is continuous on `Ω ⊆ ℝ × E`, without divergence in `x`, in the weak sense.

* `integral_eq_of_contDiff_one`: a weak equation `-div X = h`, `X` continuous, is satisfied with the test functions of class `C¹`.
* **`mem_annihilated_iff_mem_weakTransport`**: for a `u` of class `C¹`, and `0 ≤ a ≤ 1`, the weak equation is `∂ₜu + f · ∇u = 0`. So the solutions of class `C¹` of `weakTransport Ω f 0 a`
  are those of `ConePair.annihilated`, for which `Causal.dominatesEquation_halfLine_annihilated` is known, for `f` only continuous.
* **`mem_invariants_of_one_lt_add`**: if `a + b > 1`, a weak solution is constant along each solution of `x' = f(t, x)`; the domination is then that of
  `Causal.dominatesEquation_halfLine_invariants`. If `a + b = 1` this is false, and `2a + b > 1` is still enough for the domination: `Causal.Model.TransportHolder`.

## SCOPE (disclosed)

* `div f = 0` and `c = 0` only. Nothing on `a + b > 1` with another divergence, nor on `u` Lipschitz with `f` only continuous.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory Measure TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Causal.HolderTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {W : Set (ℝ × E)} {f : ℝ × E → E} {u : ℝ × E → ℝ} {a b : ℝ}

attribute [local instance] borelSpace_prod isAddHaarMeasure_prod

/-! ### Test functions of class `C¹` -/

/-- **A weak equation `-div X = h`, with `X` continuous, is satisfied with the test functions of class `C¹`.** -/
theorem integral_eq_of_contDiff_one {X : ℝ × E → ℝ × E} {h : ℝ × E → ℝ} (hW : IsOpen W) (hX : ContinuousOn X W) (hh : ∀ K ⊆ W, IsCompact K → IntegrableOn h K)
    (he : ∀ ψ, IsTest ψ W → ∫ z, fderiv ℝ ψ z (X z) = ∫ z, ψ z * h z) {χ : ℝ × E → ℝ} (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ W) :
    ∫ z, fderiv ℝ χ z (X z) = ∫ z, χ z * h z := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hrW⟩ := hχc.isCompact.exists_cthickening_subset_open hW hχs
  set K := Metric.cthickening r (tsupport χ) with hK
  have hKc : IsCompact K := hχc.isCompact.cthickening
  obtain ⟨C, ε, δ, k, -, -, hεr, hεt, hδε, -, -, hk⟩ := exists_kernels (μ := (volume : Measure (ℝ × E))) (w := χ) hχ.continuous hχc
    (f := fun _ ↦ (0 : E)) continuous_const HasCompactSupport.zero hr 0 0
  have hdχ := hχ.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨M', hM'⟩ := hdχ.bounded_above_of_compact_support (hχc.fderiv ℝ)
  have h0 : ∀ n, ∀ z ∉ K, adj volume (k n) χ z = 0 := fun n z hz ↦ adj_eq_zero fun y hy ↦ by
    by_contra hc
    refine hz (Metric.mem_cthickening_of_dist_le z (z + y) r _ (subset_tsupport _ hc) ?_)
    obtain ⟨h1, h2⟩ := (hk n).small y (subset_tsupport _ hy)
    rw [dist_self_add_right, Prod.norm_def]
    exact max_le ((h1.trans (hδε n)).trans (hεr n).le) (h2.trans (hεr n).le)
  have hsupp : ∀ n, tsupport (adj volume (k n) χ) ⊆ K := fun n ↦ closure_minimal (fun z hz ↦ by by_contra h; exact hz (h0 n z h)) hKc.isClosed
  have ht : ∀ n, IsTest (adj volume (k n) χ) W := fun n ↦ ⟨contDiff_adj (hk n).contDiff (hk n).compact hχ.continuous,
    hKc.of_isClosed_subset (isClosed_tsupport _) (hsupp n), (hsupp n).trans hrW⟩
  have hd : ∀ n z, fderiv ℝ (adj volume (k n) χ) z = adj volume (k n) (fderiv ℝ χ) z := fun n z ↦
    (hasFDerivAt_adj (hk n).contDiff.continuous hχ hχc z).fderiv
  -- the two limits
  have l1 : Tendsto (fun n ↦ ∫ z, fderiv ℝ (adj volume (k n) χ) z (X z)) atTop (𝓝 (∫ z, fderiv ℝ χ z (X z))) := by
    have hXi : Integrable (K.indicator fun z ↦ M' * ‖X z‖) :=
      (integrable_indicator_iff hKc.measurableSet).2 ((((hX.mono hrW).norm).integrableOn_compact hKc).const_mul M')
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hXi (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · exact (integrable_fderiv_apply hX ((ht n).contDiff.of_le (by simp)) (ht n).compact (ht n).subset).aestronglyMeasurable
    · by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, hd]
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have := norm_adj_sub_le (hk n) hdχ (z := z) (c := 0) (α := M') fun y _ ↦ by simpa using hM' _
        simpa using this
      · rw [indicator_of_notMem hz, fderiv_eq_zero_of_notMem fun h ↦ hz (hsupp n h)]; simp
    · simp only [hd]
      have h1 := tendsto_adj hk hδε hεt (χn := fun _ ↦ fderiv ℝ χ) (fun _ ↦ hdχ) ((hχc.fderiv ℝ).uniformContinuous_of_continuous hdχ)
        (fun η hη ↦ Eventually.of_forall fun n z ↦ by simpa using hη.le) z
      exact ((ContinuousLinearMap.apply ℝ ℝ (X z)).continuous.tendsto _).comp h1
  have l2 : Tendsto (fun n ↦ ∫ z, adj volume (k n) χ z * h z) atTop (𝓝 (∫ z, χ z * h z)) := by
    have hhi : Integrable (K.indicator fun z ↦ M * |h z|) := (integrable_indicator_iff hKc.measurableSet).2 ((hh K hrW hKc).abs.const_mul M)
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hhi (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · exact (integrable_mul_test hh (ht n).contDiff.continuous (ht n).compact (ht n).subset).aestronglyMeasurable
    · by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have := norm_adj_sub_le (hk n) hχ.continuous (z := z) (c := 0) (α := M) fun y _ ↦ by simpa using hM _
        simpa using this
      · rw [indicator_of_notMem hz, h0 n z hz]; simp
    · exact (tendsto_adj hk hδε hεt (χn := fun _ ↦ χ) (fun _ ↦ hχ.continuous) (hχc.uniformContinuous_of_continuous hχ.continuous)
        (fun η hη ↦ Eventually.of_forall fun n z ↦ by simpa using hη.le) z).mul_const _
  exact tendsto_nhds_unique l1 (l2.congr fun n ↦ (he _ (ht n)).symm)

/-! ### Solutions of class `C¹` -/

/-- For a `C¹` function the weak equation is an equation for the derivative. -/
theorem integral_mul_fderiv_eq_neg (hW : IsOpen W) (hf : ContinuousOn f W) (hdiv : HasWeakDiv f 0 W) (hu : ∀ z ∈ W, ContDiffAt ℝ 1 u z) {ψ : ℝ × E → ℝ} (hψ : IsTest ψ W) :
    ∫ z, u z * fderiv ℝ ψ z (1, f z) = -∫ z, ψ z * fderiv ℝ u z (1, f z) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have hX : ContinuousOn (fun z ↦ ((1 : ℝ), f z)) W := continuousOn_const.prodMk hf
  have huc : ContinuousOn u W := fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt
  have hduc : ContinuousOn (fun z ↦ fderiv ℝ u z (1, f z)) W := by
    have h1 : ContinuousOn (fderiv ℝ u) W := fun z hz ↦ ((hu z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    exact h1.clm_apply hX
  have hψ1 : ContDiff ℝ 1 ψ := hψ.contDiff.of_le (by simp)
  have hX0 : ∀ χ, IsTest χ W → ∫ z, fderiv ℝ χ z ((1 : ℝ), f z) = ∫ z, χ z * (0 : ℝ) := fun χ hχ ↦ by
    have h1 : ∀ z, fderiv ℝ χ z (1, f z) = fderiv ℝ χ z (1, 0) + fderiv ℝ χ z (0, f z) := fun z ↦ by rw [← map_add]; simp
    have hχ1 : ContDiff ℝ 1 χ := hχ.contDiff.of_le (by simp)
    simp only [h1]
    rw [integral_add (integrable_fderiv_apply continuousOn_const hχ1 hχ.compact hχ.subset) (integrable_fderiv_apply (continuousOn_const.prodMk hf) hχ1 hχ.compact hχ.subset),
      integral_fderiv_eq_zero hχ1 hχ.compact, hdiv χ hχ]
    simp
  have hχ : ContDiff ℝ 1 fun z ↦ ψ z * u z := contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : z ∈ tsupport ψ
    · exact hψ1.contDiffAt.mul (hu z (hψ.subset hz))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have h1 := integral_eq_of_contDiff_one hW hX (h := fun _ ↦ 0) (fun _ _ _ ↦ integrableOn_zero) hX0 hχ hψ.compact.mul_right (tsupport_mul_subset_left.trans hψ.subset)
  have i1 : Integrable fun z ↦ u z * fderiv ℝ ψ z (1, f z) := by
    have := integrable_fderiv_apply (μ := volume) (X := fun z ↦ _) (huc.smul hX) hψ1 hψ.compact hψ.subset
    simpa only [map_smul, smul_eq_mul] using this
  have i2 : Integrable fun z ↦ ψ z * fderiv ℝ u z (1, f z) :=
    integrable_mul_test (fun K hK hKc ↦ (hduc.mono hK).integrableOn_compact hKc) hψ1.continuous hψ.compact hψ.subset
  have h2 : ∀ z, fderiv ℝ (fun z ↦ ψ z * u z) z (1, f z) = u z * fderiv ℝ ψ z (1, f z) + ψ z * fderiv ℝ u z (1, f z) := fun z ↦ by
    by_cases hz : z ∈ tsupport ψ
    · rw [fderiv_fun_mul (hψ1.differentiable one_ne_zero z) ((hu z (hψ.subset hz)).differentiableAt one_ne_zero)]
      simp; ring
    · have h3 : (fun z ↦ ψ z * u z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      rw [h3.fderiv_eq, fderiv_eq_zero_of_notMem hz, image_eq_zero_of_notMem_tsupport hz]
      simp
  simp only [h2, mul_zero, integral_zero] at h1
  rw [integral_add i1 i2] at h1
  linarith

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A `C¹` function is locally uniformly Hölder in `x`, of every exponent in `[0, 1]`. -/
theorem locHolder_of_contDiffAt (hu : ∀ z ∈ W, ContDiffAt ℝ 1 u z) (ha : 0 ≤ a) (ha1 : a ≤ 1) : LocHolder a u W := by
  refine LocHolder.of_le (fun p hp ↦ ?_) ha ha1
  obtain ⟨K, N, hN, hK⟩ := (hu p hp).exists_lipschitzOnWith
  refine ⟨N, hN, K, K.2, fun z hz z' hz' e ↦ ?_⟩
  have h1 := hK.dist_le_mul z hz z' hz'
  rw [dist_eq_norm, Prod.dist_eq, e, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h1
  rwa [Real.rpow_one]

/-- **For `u` of class `C¹`, the weak equation is `∂ₜu + f · ∇u = 0`.** -/
theorem isWeakTransport_iff_of_contDiffAt (hW : IsOpen W) (hf : ContinuousOn f W) (hdiv : HasWeakDiv f 0 W) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hu : ∀ z ∈ W, ContDiffAt ℝ 1 u z) : IsWeakTransport f 0 a u W ↔ ∀ z ∈ W, fderiv ℝ u z (1, f z) = 0 := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have hX : ContinuousOn (fun z ↦ ((1 : ℝ), f z)) W := continuousOn_const.prodMk hf
  have hduc : ContinuousOn (fun z ↦ fderiv ℝ u z (1, f z)) W := by
    have h1 : ContinuousOn (fderiv ℝ u) W := fun z hz ↦ ((hu z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    exact h1.clm_apply hX
  constructor
  · intro h
    have h1 : ∀ᵐ z, z ∈ W → fderiv ℝ u z (1, f z) = 0 := by
      refine hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hduc.locallyIntegrableOn hW.measurableSet) fun ψ h2 h3 h4 ↦ ?_
      have h5 := h.3 ψ ⟨h2, h3, h4⟩
      rw [integral_mul_fderiv_eq_neg hW hf hdiv hu ⟨h2, h3, h4⟩] at h5
      simpa using h5
    exact eqOn_open_of_ae_eq ((ae_restrict_iff' hW.measurableSet).2 h1) hW hduc continuousOn_const
  · intro h
    refine ⟨fun z hz ↦ (hu z hz).continuousAt.continuousWithinAt, locHolder_of_contDiffAt hu ha ha1, fun ψ hψ ↦ ?_⟩
    rw [integral_mul_fderiv_eq_neg hW hf hdiv hu hψ]
    have h1 : ∀ z, ψ z * fderiv ℝ u z (1, f z) = 0 := fun z ↦ by
      by_cases hz : z ∈ W
      · rw [h z hz, mul_zero]
      · rw [hψ.eq_zero hz, zero_mul]
    simp [h1]

variable {Ω : Opens (ℝ × E)}

/-- **The solutions of class `C¹` of the weak equation are those of `ConePair.annihilated`**, the equation of `Causal.dominatesEquation_halfLine_annihilated`. -/
theorem mem_annihilated_iff_mem_weakTransport (hf : ContinuousOn f Ω) (hdiv : HasWeakDiv f 0 Ω) (ha : 0 ≤ a) (ha1 : a ≤ 1) {U : Opens Ω} {u : ℝ × E → ℝ} :
    (fun x : U ↦ u x.1.1) ∈ ((halfLinePair Ω f hf).annihilated ℝ).Sol U ↔
      (∀ p ∈ U, ContDiffAt ℝ 1 u p.1) ∧ (fun x : U ↦ u x.1.1) ∈ (weakTransport Ω f 0 a).Sol U := by
  have hUo : IsOpen (Subtype.val '' (U : Set Ω)) := Ω.isOpen.isOpenMap_subtype_val _ U.isOpen
  have hUΩ : Subtype.val '' (U : Set Ω) ⊆ Ω := by rintro _ ⟨z, -, rfl⟩; exact z.2
  rw [mem_annihilated_halfLine_iff, mem_weakTransport_iff hf .zero, forall₂_and]
  refine and_congr_right fun hu ↦ ?_
  have hu' : ∀ z ∈ Subtype.val '' (U : Set Ω), ContDiffAt ℝ 1 u z := by rintro _ ⟨z, hz, rfl⟩; exact hu z hz
  rw [isWeakTransport_iff_of_contDiffAt hUo (hf.mono hUΩ) (hdiv.mono hUΩ) ha ha1 hu', forall_mem_image]
  rfl

/-! ### `a + b > 1` -/

private theorem integral_sub4 {S : Type*} [MeasurableSpace S] {μ : Measure S} {F₁ F₂ F₃ F₄ : S → ℝ} (i₁ : Integrable F₁ μ) (i₂ : Integrable F₂ μ) (i₃ : Integrable F₃ μ)
    (i₄ : Integrable F₄ μ) : ∫ z, (F₁ z - F₂ z - (F₃ z - F₄ z)) ∂μ = ∫ z, F₁ z ∂μ - ∫ z, F₂ z ∂μ - (∫ z, F₃ z ∂μ - ∫ z, F₄ z ∂μ) := by
  rw [integral_sub (f := fun z ↦ F₁ z - F₂ z) (g := fun z ↦ F₃ z - F₄ z) (i₁.sub i₂) (i₃.sub i₄), integral_sub i₁ i₂, integral_sub i₃ i₄]

/-- **The derivative of the mollified solution along `(1, f)`**: it tends to `0`, uniformly near a point, if `a + b > 1`. -/
theorem IsWeakTransport.exists_approx (hW : IsOpen W) (hf : ContinuousOn f W) (hfb : LocHolder b f W) (hdiv : HasWeakDiv f 0 W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 < a + b) (h : IsWeakTransport f 0 a u W) {p : ℝ × E} (hp : p ∈ W) :
    ∃ ρ > 0, Metric.ball p ρ ⊆ W ∧ ∃ (U : ℕ → ℝ × E → ℝ) (η : ℕ → ℝ), (∀ n, Differentiable ℝ (U n)) ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ z ∈ Metric.ball p ρ, Tendsto (fun n ↦ U n z) atTop (𝓝 (u z))) ∧ ∀ n, ∀ z ∈ Metric.ball p ρ, |fderiv ℝ (U n) z (1, f z)| ≤ η n := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨R, hR, hRw⟩ := h.2.exists_cutoff hW h.1 hp
  obtain ⟨R', hR', hRf⟩ := hfb.exists_cutoff hW hf hp
  set r : ℝ := min R R' with hr
  have hr0 : 0 < r := lt_min hR hR'
  obtain ⟨h3W, w, A, hwc, hwk, hwe, hA, hwH⟩ := hRw r hr0 (min_le_left _ _)
  obtain ⟨-, g, B, hgc, hgk, hge, hB, hgH⟩ := hRf r hr0 (min_le_right _ _)
  have hb3W : Metric.ball p (3 * r) ⊆ W := Metric.ball_subset_closedBall.trans h3W
  have h23 : Metric.ball p (2 * r) ⊆ Metric.ball p (3 * r) := Metric.ball_subset_ball (by linarith)
  obtain ⟨C, ε, δ, k, hC, hε0, hεr, hεt, hδε, hδw, hδg, hk⟩ := exists_kernels (μ := (volume : Measure (ℝ × E))) hwc hwk hgc hgk hr0 a b
  refine ⟨2 * r, by positivity, h23.trans hb3W, fun n ↦ moll volume (k n) w, fun n ↦ (A + 1) * ε n ^ a * (C / ε n * ((B + 1) * ε n ^ b)),
    fun n ↦ (contDiff_moll (hk n).contDiff (hk n).compact hwc).differentiable (by simp), ?_, fun z hz ↦ ?_, fun n z hz ↦ ?_⟩
  · have h1 : Tendsto (fun n ↦ ε n ^ (a + b - 1)) atTop (𝓝 0) := by
      have := hεt.rpow_const (p := a + b - 1) (Or.inr (by linarith))
      rwa [Real.zero_rpow (by linarith)] at this
    have h2 := h1.const_mul ((A + 1) * C * (B + 1))
    rw [mul_zero] at h2
    refine h2.congr fun n ↦ ?_
    have h0 := hε0 n
    rw [Real.rpow_sub h0, Real.rpow_add h0, Real.rpow_one]
    field_simp
  · rw [← hwe z (h23 hz), Metric.tendsto_nhds]
    intro η hη
    filter_upwards [eventually_moll_sub_le hk hδε hεt (hwk.uniformContinuous_of_continuous hwc) (half_pos hη)] with n hn
    rw [dist_eq_norm]; exact (hn z).trans_lt (by linarith)
  · have hsm : ∀ y ∈ tsupport (k n), z - y ∈ Metric.ball p (3 * r) := fun y hy ↦ by
      obtain ⟨h1, h2⟩ := (hk n).small y hy
      have h3 : ‖y‖ ≤ ε n := by rw [Prod.norm_def]; exact max_le (h1.trans (hδε n)) h2
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      rw [show z - y - p = z - p - y by abel]
      linarith [norm_sub_le (z - p) y, hεr n]
    have hα : 0 ≤ (A + 1) * ε n ^ a := mul_nonneg (by linarith) (Real.rpow_nonneg (hε0 n).le _)
    have hosc : ∀ y ∈ tsupport (k n), |w (z - y) - w z| ≤ (A + 1) * ε n ^ a := fun y hy ↦ osc_le (hεr n) ha hA hwH (hδw n) hz ((hk n).small y hy)
    have hosc' : ∀ y ∈ tsupport (k n), ‖g z - g (z - y)‖ ≤ (B + 1) * ε n ^ b := fun y hy ↦ by
      rw [norm_sub_rev]; exact osc_le (hεr n) hb hB hgH (hδg n) hz ((hk n).small y hy)
    -- the test function `k(z - ·)`
    set χ : ℝ × E → ℝ := fun z' ↦ k n (z - z') with hχ
    have hχt : IsTest χ (Metric.ball p (3 * r)) := by
      have h1 : tsupport χ ⊆ (fun z' ↦ z - z') ⁻¹' tsupport (k n) :=
        closure_minimal (fun z' hz' ↦ subset_tsupport _ hz') ((isClosed_tsupport _).preimage (continuous_const.sub continuous_id))
      refine ⟨(hk n).contDiff.comp (contDiff_const.sub contDiff_id), (hk n).compact.comp_homeomorph (Homeomorph.subLeft z), fun z' hz' ↦ ?_⟩
      have := hsm _ (h1 hz')
      rwa [sub_sub_cancel] at this
    have hχd : ∀ z' v, fderiv ℝ χ z' v = -fderiv ℝ (k n) (z - z') v := fun z' v ↦ by
      have h1 : HasFDerivAt (k n) (fderiv ℝ (k n) (z - z')) (z - z') := ((hk n).contDiff.differentiable (by simp) _).hasFDerivAt
      have h2 := h1.comp z' ((hasFDerivAt_id (𝕜 := ℝ) z').const_sub z)
      have h3 : fderiv ℝ χ z' = _ := h2.fderiv
      rw [h3]; simp
    have hdk := (hk n).contDiff.continuous_fderiv (by simp)
    have hdk0 : ∀ y ∉ tsupport (k n), fderiv ℝ (k n) y = 0 := fun y hy ↦ fderiv_eq_zero_of_notMem hy
    have hint : ∀ {H : ℝ × E → ℝ}, Continuous H → (∀ y ∉ tsupport (k n), H y = 0) → Integrable H := fun hH h0 ↦
      hH.integrable_of_hasCompactSupport (HasCompactSupport.intro (hk n).compact.isCompact h0)
    have e1 : ∫ y, fderiv ℝ (k n) y (1, g (z - y)) * w (z - y) = 0 := by
      have h1 := h.3 χ (hχt.mono hb3W)
      simp only [Pi.zero_apply, zero_mul, integral_zero] at h1
      have h2 : ∀ z', fderiv ℝ (k n) (z - z') (1, g z') * w z' = -(u z' * fderiv ℝ χ z' (1, f z')) := fun z' ↦ by
        by_cases hz' : z' ∈ Metric.ball p (3 * r)
        · rw [hχd, hwe z' hz', hge z' hz']; ring
        · have h3 := hχd z' (1, g z')
          rw [hχt.fderiv_eq_zero hz', zero_apply, zero_eq_neg] at h3
          rw [h3, hχt.fderiv_eq_zero hz']; simp
      rw [← integral_sub_left_eq_self _ volume z]
      simp only [sub_sub_cancel, h2]
      rw [integral_neg, h1, neg_zero]
    have e2 : ∫ y, fderiv ℝ (k n) y (0, g (z - y)) = 0 := by
      have h1 := hdiv χ (hχt.mono hb3W)
      simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] at h1
      have h2 : ∀ z', fderiv ℝ (k n) (z - z') (0, g z') = -fderiv ℝ χ z' (0, f z') := fun z' ↦ by
        by_cases hz' : z' ∈ Metric.ball p (3 * r)
        · rw [hχd, hge z' hz', neg_neg]
        · have h3 := hχd z' (0, g z')
          rw [hχt.fderiv_eq_zero hz', zero_apply, zero_eq_neg] at h3
          rw [h3, hχt.fderiv_eq_zero hz']; simp
      rw [← integral_sub_left_eq_self _ volume z]
      simp only [sub_sub_cancel, h2]
      rw [integral_neg, h1, neg_zero]
    have e3 : ∫ y, fderiv ℝ (k n) y (0, g z) = 0 := integral_fderiv_eq_zero ((hk n).contDiff.of_le (by simp)) (hk n).compact _
    obtain ⟨L, hL1, hL2⟩ := hasFDerivAt_moll (μ := volume) (hk n).contDiff (hk n).compact hwc z
    have e4 : fderiv ℝ (moll volume (k n) w) z (1, f z) = ∫ y, fderiv ℝ (k n) y (0, g z - g (z - y)) * (w (z - y) - w z) := by
      rw [hL1.fderiv, hL2, ← hge z (h23 hz)]
      have i1 : Integrable fun y ↦ fderiv ℝ (k n) y (1, g z) * w (z - y) := hint (by fun_prop) fun y hy ↦ by simp [hdk0 y hy]
      have i2 : Integrable fun y ↦ fderiv ℝ (k n) y (1, g (z - y)) * w (z - y) := hint (by fun_prop) fun y hy ↦ by simp [hdk0 y hy]
      have i3 : Integrable fun y ↦ fderiv ℝ (k n) y (0, g z) := hint (by fun_prop) fun y hy ↦ by simp [hdk0 y hy]
      have i4 : Integrable fun y ↦ fderiv ℝ (k n) y (0, g (z - y)) := hint (by fun_prop) fun y hy ↦ by simp [hdk0 y hy]
      have h1 : ∀ y, fderiv ℝ (k n) y (0, g z - g (z - y)) * (w (z - y) - w z) =
          (fderiv ℝ (k n) y (1, g z) * w (z - y) - fderiv ℝ (k n) y (1, g (z - y)) * w (z - y)) - (fderiv ℝ (k n) y (0, g z) * w z - fderiv ℝ (k n) y (0, g (z - y)) * w z) := fun y ↦ by
        have v1 : ((0 : ℝ), g z - g (z - y)) = (1, g z) - (1, g (z - y)) := by simp
        have v2 : ((0 : ℝ), g z - g (z - y)) = (0, g z) - (0, g (z - y)) := by simp
        rw [mul_sub]
        conv_lhs => rw [v1]
        rw [show fderiv ℝ (k n) y ((1, g z) - (1, g (z - y))) * w z = fderiv ℝ (k n) y ((0, g z) - (0, g (z - y))) * w z by rw [← v1, v2], map_sub, map_sub]
        ring
      rw [integral_congr_ae (Eventually.of_forall h1), integral_sub4 i1 i2 (i3.mul_const _) (i4.mul_const _), integral_mul_const, integral_mul_const, e1, e2, e3]
      simp
    rw [e4]
    exact (hk n).abs_integral_fderiv_le hα hosc hosc'

/-- **If `a + b > 1`, the weak solutions are constant along each solution of `x' = f(t, x)`**, for `f` without divergence in `x`. -/
theorem mem_invariants_of_one_lt_add (hf : ContinuousOn f Ω) (hfb : LocHolder b f Ω) (hdiv : HasWeakDiv f 0 Ω) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 < a + b) {U : Opens Ω}
    {u : ℝ × E → ℝ} (hu : (fun x : U ↦ u x.1.1) ∈ (weakTransport Ω f 0 a).Sol U) : (fun x : U ↦ u x.1.1) ∈ ((halfLinePair Ω f hf).causality.invariants ℝ).Sol U := by
  have hUo : IsOpen (Subtype.val '' (U : Set Ω)) := Ω.isOpen.isOpenMap_subtype_val _ U.isOpen
  have hUΩ : Subtype.val '' (U : Set Ω) ⊆ Ω := by rintro _ ⟨z, -, rfl⟩; exact z.2
  have h := (mem_weakTransport_iff hf .zero).1 hu
  intro x y hxy
  obtain ⟨hle, ξ, ex, ey, hξ⟩ := halfLinePair_le_iff.1 hxy
  set I := Icc x.1.1.1 y.1.1.1 with hI
  have hξc : ContinuousOn ξ I := fun t ht ↦ by
    obtain ⟨m, -, -, h1⟩ := hξ t ht
    exact h1.continuousWithinAt
  have hξd : ∀ t ∈ I, HasDerivWithinAt ξ (f (t, ξ t)) I t := fun t ht ↦ by
    obtain ⟨m, -, hm, h1⟩ := hξ t ht
    rwa [hm] at h1
  have h1 : ∀ t ∈ I, HasDerivWithinAt (fun t ↦ u (t, ξ t)) 0 I t := fun t ht ↦ by
    obtain ⟨m, hmU, hm, -⟩ := hξ t ht
    obtain ⟨ρ, hρ, hρW, V, η, hV, hη, hVu, hVd⟩ := h.exists_approx hUo (hf.mono hUΩ) (hfb.mono hUΩ) (hdiv.mono hUΩ) ha hb hab (p := (t, ξ t)) ⟨m, hmU, hm⟩
    have h2 : ContinuousWithinAt (fun s ↦ (s, ξ s)) I t := continuousWithinAt_id.prodMk (hξc t ht)
    obtain ⟨τ, hτ, hτb⟩ := Metric.mem_nhdsWithin_iff.1 (h2 (Metric.ball_mem_nhds _ hρ))
    have hconv : Convex ℝ (Metric.ball t τ ∩ I) := (convex_ball t τ).inter (convex_Icc _ _)
    have htJ : t ∈ Metric.ball t τ ∩ I := ⟨Metric.mem_ball_self hτ, ht⟩
    have h3 : ∀ s ∈ Metric.ball t τ ∩ I, u (s, ξ s) = u (t, ξ t) := fun s hs ↦ by
      have h4 : ∀ n, ‖V n (s, ξ s) - V n (t, ξ t)‖ ≤ η n * ‖s - t‖ := fun n ↦ by
        refine hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ V n (s, ξ s)) (f' := fun s ↦ fderiv ℝ (V n) (s, ξ s) (1, f (s, ξ s))) (fun s hs ↦ ?_)
          (fun s hs ↦ hVd n _ (hτb hs)) htJ hs
        exact ((hV n (s, ξ s)).hasFDerivAt.comp_hasDerivWithinAt s ((hasDerivWithinAt_id s _).prodMk (hξd s hs.2))).mono inter_subset_right
      have h5 := le_of_tendsto_of_tendsto (((hVu _ (hτb hs)).sub (hVu _ (hτb htJ))).norm) (hη.mul_const ‖s - t‖) (Eventually.of_forall h4)
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h5
      exact h5
    refine (hasDerivWithinAt_const t I (u (t, ξ t))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hτ)) self_mem_nhdsWithin] with s hs using h3 s hs
  have h2 := (convex_Icc x.1.1.1 y.1.1.1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h1 (fun _ _ ↦ by simp) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, ex, ey] at h2
  exact h2.symm

end Causal.HolderTransport
