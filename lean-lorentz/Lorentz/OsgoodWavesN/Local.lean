import Lorentz.OsgoodWavesN.Change
import Lorentz.OsgoodWavesN.Slab
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Uniqueness across a space-like hypersurface, for the functions of `H¹`, on a vector space

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.**

* `OsgoodEstimate`: the theorem `OsgoodDuality.ae_eq_zero` for all the moduli which satisfy Osgood's condition, as a proposition.
* `isChange_lens`: the chart `lens` has a constant Jacobian.
* **`exists_ae_eq_zero_of_isWeakOn`**: `E` of finite dimension, `A` a continuous field of symmetric maps from the covectors to the vectors near `p`, with the modulus `C ω` along a vector `T` only, `∫₀ ds/ω = ∞`; `l = dφ_p`
  time-like for `A p`, `l(T) ≠ 0`, `A p` positive on the covectors which vanish on `T`. A function of `H¹` near `p` which satisfies `∂_i (A^{ij} ∂_j u) = 0` and is `0` almost everywhere where `φ < φ(p)` is `0` almost everywhere
  near `p`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodWavesN

/-- **The estimate of `Lorentz.OsgoodDuality`**, for every modulus which satisfies Osgood's condition. -/
def OsgoodEstimate : Prop := ∀ m : ℝ → ℝ, IsModulus m → Osgood m → DualityEstimate m

theorem _root_.Lorentz.IsModulus.const_mul {m : ℝ → ℝ} (h : IsModulus m) {K : ℝ} (hK : 0 < K) : IsModulus fun s ↦ K * m s :=
  ⟨continuousOn_const.mul h.continuousOn, fun s hs t ht hst ↦ mul_le_mul_of_nonneg_left (h.monotoneOn hs ht hst) hK.le, by rw [h.zero, mul_zero], fun s hs ↦ mul_pos hK (h.pos s hs)⟩

theorem _root_.Lorentz.Osgood.const_mul {m : ℝ → ℝ} (h : Osgood m) {K : ℝ} (hK : 0 < K) : Osgood fun s ↦ K * m s := fun hc ↦ h (by
  have := hc.const_mul K
  refine this.congr (Eventually.of_forall fun s ↦ ?_)
  simp only [mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {n : ℕ}

/-! ### The Jacobian of the chart -/

section Jacobian

variable {p T : E} {l : E →L[ℝ] ℝ} {L : Space n →L[ℝ] E} {P : E →L[ℝ] Space n} {η : ℝ}

/-- The shear `(s, x) ↦ (s - η |x|², x)` preserves the measure. -/
theorem measurePreserving_shear (η : ℝ) : MeasurePreserving (fun z : ℝ × Space n ↦ (z.1 - η * ‖z.2‖ ^ 2, z.2)) volume volume := by
  have h1 : MeasurePreserving (fun q : Space n × ℝ ↦ (id q.1, q.2 - η * ‖q.1‖ ^ 2)) ((volume : Measure (Space n)).prod volume) ((volume : Measure (Space n)).prod volume) :=
    MeasurePreserving.skew_product (g := fun x s ↦ s - η * ‖x‖ ^ 2) (MeasurePreserving.id _)
      (by exact (measurable_snd.sub ((measurable_fst.norm.pow_const 2).const_mul η))) (Eventually.of_forall fun x ↦ map_sub_right_eq_self volume _)
  exact (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap

/-- The linear part of the chart. -/
def Frame.equiv (hF : Frame T l L P) : (ℝ × Space n) ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ ℝ (Space n)).smulRight T + L ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)) (l.prod P)
    (fun z ↦ by simp [hF.l_T, hF.l_L, hF.P_T, hF.P_L]) fun y ↦ by simpa using hF.decomp y

/-- **The chart multiplies the measures by a constant.** -/
theorem exists_map_lens (hF : Frame T l L P) (p : E) (η : ℝ) (μ : Measure E) [μ.IsAddHaarMeasure] : ∃ c : ℝ, 0 < c ∧ Measure.map (lens p T L η) volume = ENNReal.ofReal c • μ := by
  have h1 : lens p T L η = (fun y ↦ p + y) ∘ hF.equiv ∘ fun z : ℝ × Space n ↦ (z.1 - η * ‖z.2‖ ^ 2, z.2) := by
    funext z; simp [lens, Frame.equiv]
  have h2 : Measure.map (lens p T L η) volume = Measure.map hF.equiv volume := by
    rw [h1, ← Measure.map_map (measurable_const_add p) (hF.equiv.continuous.measurable.comp (measurePreserving_shear η).measurable),
      ← Measure.map_map hF.equiv.continuous.measurable (measurePreserving_shear η).measurable, (measurePreserving_shear η).map_eq]
    haveI := hF.equiv.isAddHaarMeasure_map (volume : Measure (ℝ × Space n))
    exact map_add_left_eq_self _ p
  haveI := hF.equiv.isAddHaarMeasure_map (volume : Measure (ℝ × Space n))
  have h3 := Measure.isAddLeftInvariant_eq_smul (Measure.map hF.equiv (volume : Measure (ℝ × Space n))) μ
  have h4 := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (Measure.map hF.equiv (volume : Measure (ℝ × Space n))) μ
  exact ⟨_, h4, h2.trans (h3.trans (congrArg (fun c : ENNReal ↦ c • μ) ENNReal.ofReal_coe_nnreal.symm))⟩

theorem isChange_lens (hF : Frame T l L P) (p : E) (η : ℝ) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ IsChange volume μ (lensHomeo hF p η).toOpenPartialHomeomorph fun _ ↦ c := by
  obtain ⟨c, hc, h⟩ := exists_map_lens hF p η μ
  have he : MeasurableEmbedding (lens p T L η) := (lensHomeo hF p η).measurableEmbedding
  have hμ : μ = ENNReal.ofReal c⁻¹ • Measure.map (lens p T L η) volume := by
    rw [h, smul_smul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_smul]
  refine ⟨c⁻¹, by positivity, ⟨contDiff_lens.contDiffOn.of_le (by norm_cast), contDiff_lensInv.contDiffOn.of_le (by norm_cast), continuousOn_const, fun _ _ ↦ by positivity, fun g ↦ ?_, fun g ↦ ?_⟩⟩
  · change ∫⁻ y in univ, g y ∂μ = ∫⁻ x in univ, _ * g (lens p T L η x)
    rw [Measure.restrict_univ, Measure.restrict_univ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    conv_lhs => rw [hμ]
    rw [lintegral_smul_measure, he.lintegral_map, smul_eq_mul]
  · change ∫ y in univ, g y ∂μ = ∫ x in univ, _ * g (lens p T L η x)
    rw [Measure.restrict_univ, Measure.restrict_univ, integral_const_mul]
    conv_lhs => rw [hμ]
    rw [integral_smul_measure, he.integral_map, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]

theorem ae_of_ae_lens (hF : Frame T l L P) (p : E) (η : ℝ) {Q : E → Prop} (h : ∀ᵐ z, Q (lens p T L η z)) : ∀ᵐ y ∂μ, Q y := by
  obtain ⟨c, hc, h1⟩ := exists_map_lens hF p η μ
  have he : MeasurableEmbedding (lens p T L η) := (lensHomeo hF p η).measurableEmbedding
  have hμ : ENNReal.ofReal c⁻¹ • Measure.map (lens p T L η) volume = μ := by
    rw [h1, smul_smul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_smul]
  have h2 := Measure.ae_smul_measure (he.ae_map_iff.2 h) (ENNReal.ofReal c⁻¹)
  rwa [hμ] at h2

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem lens_sub (a : ℝ) (z : ℝ × Space n) : lens (p - a • T) T L η z = lens p T L η (z.1 - a, z.2) := by
  have h := lens_add (p := p) (T := T) (L := L) (η := η) z.1 (-a) z.2
  rw [← sub_eq_add_neg] at h
  rw [h]
  simp only [lens]; rw [neg_smul]; abel

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem lensCoef_sub (A : E → (E →L[ℝ] ℝ) →L[ℝ] E) (a : ℝ) (z : ℝ × Space n) : lensCoef (p - a • T) T l L P η A z = lensCoef p T l L P η A (z.1 - a, z.2) := by
  rw [lensCoef, lensCoef, lens_sub]

end Jacobian

/-! ### The retraction on the box -/

/-- A retraction on the box `|t - a| ≤ X`, `|x| ≤ X`. -/
def clampBox (a X : ℝ) (z : ℝ × Space n) : ℝ × Space n := (max (-X) (min X (z.1 - a)), (X / max X ‖z.2‖) • z.2)

theorem continuous_clampBox {a X : ℝ} (hX : 0 < X) : Continuous (clampBox (n := n) a X) := by
  unfold clampBox
  refine (continuous_const.max (continuous_const.min (continuous_fst.sub continuous_const))).prodMk (Continuous.smul (continuous_const.div (continuous_const.max continuous_snd.norm) fun z ↦ ?_) continuous_snd)
  exact (lt_max_of_lt_left hX).ne'

theorem clampBox_mem {a X : ℝ} (hX : 0 < X) (z : ℝ × Space n) : clampBox a X z ∈ box n X := by
  refine ⟨abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  have h1 : 0 < max X ‖z.2‖ := lt_max_of_lt_left hX
  rw [clampBox, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ h1]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hX.le

theorem clampBox_of_mem {a X : ℝ} (hX : 0 < X) {z : ℝ × Space n} (h : (z.1 - a, z.2) ∈ box n X) : clampBox a X z = (z.1 - a, z.2) := by
  have h1 := abs_le.1 h.1
  have h2 : ‖z.2‖ ≤ X := h.2
  have h3 : z.1 - a ≤ X := h1.2
  have h4 : -X ≤ z.1 - a := h1.1
  rw [clampBox, min_eq_right h3, max_eq_right h4, max_eq_left h2, div_self hX.ne', one_smul]

theorem abs_clampBox_sub_le (a X : ℝ) (s t : ℝ) (x : Space n) : |(clampBox a X (s, x)).1 - (clampBox a X (t, x)).1| ≤ |s - t| := by
  have h1 := abs_max_sub_max_le_max (-X) (min X (s - a)) (-X) (min X (t - a))
  have h2 := abs_min_sub_min_le_max X (s - a) X (t - a)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min X (s - a) - min X (t - a)))] at h1
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (s - a - (t - a)))] at h2
  exact h1.trans (h2.trans_eq (by congr 1; ring))

/-! ### The theorem, normalised -/

/-- The theorem for `l(T) = 1`. -/
theorem exists_ae_eq_zero_aux (hest : OsgoodEstimate) {A : E → (E →L[ℝ] ℝ) →L[ℝ] E} {u : E → ℝ} {D : E → E →L[ℝ] ℝ} {W : Set E} {p : E} (hW : IsOpen W) (hp : p ∈ W) (h : IsWeakOn μ A u D W) (hA : ContinuousOn A W)
    (hsymm : ∀ x ∈ W, ∀ α β : E →L[ℝ] ℝ, α (A x β) = β (A x α)) {T : E} {l : E →L[ℝ] ℝ} {L : Space n →L[ℝ] E} {P : E →L[ℝ] Space n} (hF : Frame T l L P) (h00 : l (A p l) < 0) (hsp : ∀ b : E →L[ℝ] ℝ, b T = 0 → b ≠ 0 → 0 < b (A p b))
    {m : ℝ → ℝ} (hm : IsModulus m) (hO : Osgood m) {C : ℝ} (hmod : ∀ y ∈ W, ∀ r : ℝ, y + r • T ∈ W → ‖A (y + r • T) - A y‖ ≤ C * m |r|) {φ : E → ℝ} (hφ : HasFDerivAt φ l p)
    (h0 : ∀ᵐ x ∂μ, x ∈ W → φ x < φ p → u x = 0) : ∃ N ∈ 𝓝 p, ∀ᵐ x ∂μ, x ∈ N → u x = 0 := by
  obtain ⟨η, c, X, s₀, B, M, hη, hc, hX, hs₀, hs₀X, hNb, hBb, hMb, htb, hsb, hz1, hz2⟩ := exists_lens hF (hW.mem_nhds hp) (hA.continuousAt (hW.mem_nhds hp)) h00 hsp hφ
  -- the chart moved in time, and the box
  set a : ℝ := 2 * X with ha
  set p' : E := p - a • T with hp'
  obtain ⟨J, hJ, hch⟩ := isChange_lens hF p' η μ
  set τ := (lensHomeo hF p' η).toOpenPartialHomeomorph with hτ
  have hτz : ∀ z, τ z = lens p T L η (z.1 - a, z.2) := fun z ↦ lens_sub a z
  have hdτ : ∀ z, fderiv ℝ τ z = dlens T L η z.2 := fun z ↦ (hasFDerivAt_lens (p := p') z).fderiv
  set Q : Set (ℝ × Space n) := {z | |z.1 - a| ≤ X ∧ ‖z.2‖ ≤ X} with hQ
  set W₁ : Set (ℝ × Space n) := {z | |z.1 - a| < X ∧ ‖z.2‖ < X} with hW₁
  have hWQ : W₁ ⊆ Q := fun z hz ↦ ⟨hz.1.le, hz.2.le⟩
  have hQbox : ∀ z ∈ Q, (z.1 - a, z.2) ∈ box n X := fun z hz ↦ hz
  have hQc : IsCompact Q := by
    refine (((isCompact_Icc (a := a - X) (b := a + X)).prod (isCompact_closedBall (0 : Space n) X))).of_isClosed_subset ?_ fun z hz ↦ ?_
    · exact (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const).inter (isClosed_le continuous_snd.norm continuous_const)
    · have h1 := abs_le.1 hz.1
      exact ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.2 hz.2⟩
  have hW₁o : IsOpen W₁ := (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)
  have hQW : ∀ z ∈ Q, τ z ∈ W := fun z hz ↦ by rw [hτz]; exact hNb _ (hQbox z hz)
  -- the equation in the chart
  set A₁ : ℝ × Space n → (ℝ × Space n →L[ℝ] ℝ) →L[ℝ] ℝ × Space n := fun z ↦ lensCoef p T l L P η A (z.1 - a, z.2) with hA₁
  have hsymm₁ : ∀ z ∈ box n X, ∀ α β : ℝ × Space n →L[ℝ] ℝ, α (lensCoef p T l L P η A z β) = β (lensCoef p T l L P η A z α) := fun z hz α β ↦ by
    rw [apply_lensCoef, apply_lensCoef]; exact hsymm _ (hNb z hz) _ _
  have hw := hch.isWeakOn (A₁ := A₁) (k := J⁻¹) h hW hA hQc (subset_univ _) hW₁o hWQ (fun z hz ↦ hQW z (hWQ hz)) fun z hz α β ↦ by
    have h1 : ∀ γ : E →L[ℝ] ℝ, (γ ∘L dlens T L η z.2) ∘L dlensInv l P η z.2 = γ := fun γ ↦ by
      ext y; simp only [ContinuousLinearMap.comp_apply, dlens_dlensInv hF]
    rw [hA₁, hdτ]
    dsimp only
    rw [apply_lensCoef, h1, h1, ← mul_assoc, inv_mul_cancel₀ hJ.ne', one_mul, hτz]
  set uc : ℝ × Space n → ℝ := fun z ↦ u (τ z) with huc
  set Dc : ℝ × Space n → ℝ × Space n →L[ℝ] ℝ := fun z ↦ D (τ z) ∘L fderiv ℝ τ z with hDc
  -- where it vanishes
  have hucae : ∀ᵐ z, z ∈ Q → φ (τ z) < φ p → uc z = 0 := by
    have h1 := hch.ae_comp (P := fun y ↦ y ∈ W → φ y < φ p → u y = 0) (h0.mono fun y hy _ ↦ hy)
    filter_upwards [h1] with z hz hzQ hzφ
    exact hz (mem_univ _) (hQW z hzQ) hzφ
  set O : Set (ℝ × Space n) := {z | z ∈ W₁ ∧ (z.1 - a < -(X / 2) ∨ (X / 2 < ‖z.2‖ ∧ z.1 - a < s₀))} with hOdef
  have hOo : IsOpen O := hW₁o.inter ((isOpen_lt (continuous_fst.sub continuous_const) continuous_const).union
    ((isOpen_lt continuous_const continuous_snd.norm).inter (isOpen_lt (continuous_fst.sub continuous_const) continuous_const)))
  have hOW : O ⊆ W₁ := fun z hz ↦ hz.1
  have hO0 : ∀ᵐ z, z ∈ O → uc z = 0 := hucae.mono fun z hz hzO ↦ by
    refine hz (hWQ hzO.1) ?_
    rw [hτz]
    rcases hzO.2 with h1 | h1
    · exact hz1 _ (hQbox z (hWQ hzO.1)) h1.le
    · exact hz2 _ (hQbox z (hWQ hzO.1)) h1.1.le h1.2.le
  have hO1 : ∀ᵐ z, z ∈ O → Dc z = 0 := hw.toIsH1On.ae_eq_zero hOo hOW hO0
  -- the cut-off
  set T' : ℝ := a + s₀ / 2 with hT'
  set Kc : Set (ℝ × Space n) := {z | (-(X / 2) ≤ z.1 - a ∧ z.1 - a ≤ s₀ / 2) ∧ ‖z.2‖ ≤ X / 2} with hKc
  have hKcW : Kc ⊆ W₁ := fun z hz ↦ ⟨abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, lt_of_le_of_lt hz.2 (by linarith)⟩
  have hKcc : IsCompact Kc := hQc.of_isClosed_subset (((isClosed_le continuous_const (continuous_fst.sub continuous_const)).inter (isClosed_le (continuous_fst.sub continuous_const) continuous_const)).inter
    (isClosed_le continuous_snd.norm continuous_const)) (hKcW.trans hWQ)
  have hcover : ∀ z ∈ W₁, z.1 < T' → z ∈ Kc ∨ z ∈ O := fun z hz hzT ↦ by
    rcases lt_or_ge (z.1 - a) (-(X / 2)) with h1 | h1
    · exact Or.inr ⟨hz, Or.inl h1⟩
    rcases lt_or_ge (X / 2) ‖z.2‖ with h2 | h2
    · exact Or.inr ⟨hz, Or.inr ⟨h2, by linarith⟩⟩
    · exact Or.inl ⟨⟨h1, by linarith⟩, h2⟩
  obtain ⟨χ, hχ, hχ1⟩ := exists_cutoff hKcc hW₁o hKcW
  have hχK : ∀ z ∈ Kc, χ z = 1 ∧ fderiv ℝ χ z = 0 := fun z hz ↦ by
    have h1 : χ =ᶠ[𝓝 z] fun _ ↦ 1 := Filter.Eventually.filter_mono (nhds_le_nhdsSet hz) hχ1
    exact ⟨h1.self_of_nhds, by rw [h1.fderiv_eq, fderiv_fun_const]; rfl⟩
  have hv := hw.toIsH1On.mul hW₁o.measurableSet hχ
  -- the coefficients on the whole space
  set B' : ℝ × Space n → (ℝ × Space n →L[ℝ] ℝ) →L[ℝ] ℝ × Space n := fun z ↦ lensCoef p T l L P η A (clampBox a X z) with hB'
  have hB'c : Continuous B' := continuousOn_univ.1 ((continuousOn_lensCoef (p := p) (T := T) (l := l) (L := L) (P := P) (η := η) hA).comp (continuous_clampBox hX).continuousOn fun z _ ↦ hNb _ (clampBox_mem hX z))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hBb _ (clampBox_mem (a := a) hX 0))
  set K₁ : ℝ := B ^ 2 * |C| with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hmB : ∀ s t x, ‖B' (s, x) - B' (t, x)‖ ≤ K₁ * m |s - t| := fun s t x ↦ by
    set σ := (clampBox a X (s, x)).1 with hσ
    set σ' := (clampBox a X (t, x)).1 with hσ'
    set y := (clampBox a X (t, x)).2 with hy
    have e1 : clampBox a X (s, x) = (σ' + (σ - σ'), y) := Prod.ext (by simp [hσ]) rfl
    have e2 : clampBox a X (t, x) = (σ', y) := rfl
    have b1 := clampBox_mem (a := a) hX (s, x)
    have b2 := clampBox_mem (a := a) hX (t, x)
    rw [e1] at b1
    rw [e2] at b2
    have b3 := hNb _ b1
    rw [lens_add] at b3
    simp only [hB']
    rw [e1, e2]
    refine (norm_lensCoef_sub_le (hBb _ b2)).trans ?_
    rw [hK₁, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hmod _ (hNb _ b2) _ b3).trans ?_) (by positivity)
    have b4 : m |σ - σ'| ≤ m |s - t| := hm.monotoneOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (abs_nonneg _)) (abs_clampBox_sub_le a X s t x)
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (hm.nonneg (abs_nonneg _))).trans (mul_le_mul_of_nonneg_left b4 (abs_nonneg C))
  set K₂ : ℝ := ‖opL n‖ * K₁ + 1 with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  have hm₂ : ∀ s, 0 ≤ s → ‖opL n‖ * (K₁ * m s) ≤ K₂ * m s := fun s hs ↦ by
    have := hm.nonneg hs
    rw [hK₂, ← mul_assoc, add_mul, one_mul]; linarith
  -- the equation on the slab
  have heq : ∀ ψ, IsTest 1 ψ {z : ℝ × Space n | z.1 < T'} → ∫ z, (χ z • Dc z + uc z • fderiv ℝ χ z) (B' z (fderiv ℝ ψ z)) = 0 := fun ψ hψ ↦ by
    have h11 : (1 : ℕ∞ω) ≤ ∞ := by norm_cast
    have ht : IsTest 1 (fun z ↦ ψ z * χ z) W₁ := (hχ.of_le h11).mul hψ.contDiff
    have hA₁c : ContinuousOn A₁ W₁ := by
      refine (continuousOn_lensCoef (p := p) (T := T) (l := l) (L := L) (P := P) (η := η) hA).comp (by fun_prop) fun z hz ↦ hNb _ (hQbox z (hWQ hz))
    rw [← hw.integral_eq_C1 hW₁o hA₁c ht]
    have hd : ∀ z, fderiv ℝ (fun z ↦ ψ z * χ z) z = ψ z • fderiv ℝ χ z + χ z • fderiv ℝ ψ z := fun z ↦ ((hψ.hasFDerivAt le_rfl z).mul (hχ.hasFDerivAt h11 z)).fderiv
    refine integral_congr_ae ?_
    filter_upwards [hO0, hO1] with z hz0 hz1
    by_cases hzW : z ∈ W₁
    swap
    · rw [hd, hχ.eq_zero hzW, hχ.fderiv_eq_zero hzW]; simp
    rcases lt_or_ge z.1 T' with hzT | hzT
    · rcases hcover z hzW hzT with hzK | hzO
      · have e1 : B' z = A₁ z := by simp only [hB', hA₁]; rw [clampBox_of_mem hX (hQbox z (hWQ hzW))]
        rw [hd, (hχK z hzK).1, (hχK z hzK).2, e1]; simp
      · rw [hz0 hzO, hz1 hzO]; simp
    · have e1 : ψ z = 0 := hψ.eq_zero fun hc ↦ absurd hc (not_lt.2 hzT)
      have e2 : fderiv ℝ ψ z = 0 := hψ.fderiv_eq_zero fun hc ↦ absurd hc (not_lt.2 hzT)
      rw [hd, e1, e2]; simp
  have hfin := ae_eq_zero_slab hB'c (fun z ↦ hMb _ (clampBox_mem hX z)) (fun z ↦ hsymm₁ _ (clampBox_mem hX z)) hc (fun z ↦ htb _ (clampBox_mem hX z)) (fun z ↦ hsb _ (clampBox_mem hX z)) (m := fun s ↦ K₁ * m s) hmB
    (m₂ := fun s ↦ K₂ * m s) hm₂ (hest _ (hm.const_mul hK₂0) (hO.const_mul hK₂0)) hv (K := tsupport χ) hχ.compact (fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
    (t₀ := X) hX (fun z hz ↦ by have := (abs_lt.1 (hχ.subset hz).1).1; rw [ha] at this; linarith) (T := a + s₀ / 4) (T' := T') (by positivity) (by rw [hT']; linarith) heq
  -- back to `E`
  set Ω : Set (ℝ × Space n) := {z | |z.1 - a| < min (s₀ / 4) (X / 2) ∧ ‖z.2‖ < X / 2} with hΩ
  have hΩo : IsOpen Ω := (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)
  have hp1 : lensInv p' l P η p = (a, 0) := by
    have h1 : lens p' T L η (a, 0) = p := by rw [hp', lens_sub, sub_self]; exact lens_zero
    rw [← h1, lensInv_lens hF]
  refine ⟨lensInv p' l P η ⁻¹' Ω, contDiff_lensInv.continuous.continuousAt.preimage_mem_nhds (hΩo.mem_nhds ?_), ae_of_ae_lens hF p' η (hfin.mono fun z hz hzΩ ↦ ?_)⟩
  · rw [hp1]
    refine ⟨?_, ?_⟩
    · simp only [sub_self, abs_zero]; exact lt_min (by positivity) (by positivity)
    · simp only [norm_zero]; positivity
  · have hzΩ : z ∈ Ω := by rw [mem_preimage, lensInv_lens hF] at hzΩ; exact hzΩ
    have h1 := abs_lt.1 (hzΩ.1.trans_le (min_le_left _ _))
    have h2 := abs_lt.1 (hzΩ.1.trans_le (min_le_right _ _))
    have h3 := hz (by linarith)
    rw [(hχK z ⟨⟨by linarith, by linarith⟩, hzΩ.2.le⟩).1, one_mul] at h3
    exact h3

/-- **Uniqueness across a space-like hypersurface for the functions of `H¹`**, for the equation `∂_i (A^{ij} ∂_j u) = 0` on a space of finite dimension. `A` is continuous, and it has the modulus `C m`, `∫₀ ds/m = ∞`, along the
one direction `T`; `l = dφ_p` and `T` are time-like for `A p`. If `u = 0` almost everywhere where `φ < φ(p)`, near `p`, then `u = 0` almost everywhere near `p`.
No density is asked: `A` need not be `√|det G| G⁻¹` for a metric `G`. In dimension `1 + 1` this covers `∂_j (a_{jk} ∂_k u) = 0` with `det a` not constant, in `H¹`; in dimension `1 + n`, `n ≥ 2`, each such `A` is the density of a metric. -/
theorem exists_ae_eq_zero_of_isWeakOn (hest : OsgoodEstimate) {A : E → (E →L[ℝ] ℝ) →L[ℝ] E} {u : E → ℝ} {D : E → E →L[ℝ] ℝ} {W : Set E} {p : E} (hW : IsOpen W) (hp : p ∈ W) (h : IsWeakOn μ A u D W) (hA : ContinuousOn A W)
    (hsymm : ∀ x ∈ W, ∀ α β : E →L[ℝ] ℝ, α (A x β) = β (A x α)) {T : E} {l : E →L[ℝ] ℝ} (hlT : l T ≠ 0) (h00 : l (A p l) < 0) (hsp : ∀ b : E →L[ℝ] ℝ, b T = 0 → b ≠ 0 → 0 < b (A p b))
    {m : ℝ → ℝ} (hm : IsModulus m) (hO : Osgood m) {C : ℝ} (hmod : ∀ y ∈ W, ∀ r : ℝ, y + r • T ∈ W → ‖A (y + r • T) - A y‖ ≤ C * m |r|) {φ : E → ℝ} (hφ : HasFDerivAt φ l p)
    (h0 : ∀ᵐ x ∂μ, x ∈ W → φ x < φ p → u x = 0) : ∃ N ∈ 𝓝 p, ∀ᵐ x ∂μ, x ∈ N → u x = 0 := by
  -- a positive multiple of `l`, and `T` or `-T`
  obtain ⟨σ, hσ, hσl⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * l T = |l T| := by
    rcases lt_or_gt_of_ne hlT with h1 | h1
    · exact ⟨-1, by simp, by rw [abs_of_neg h1]; ring⟩
    · exact ⟨1, abs_one, by rw [abs_of_pos h1, one_mul]⟩
  have hl0 : 0 < |l T| := abs_pos.2 hlT
  have h1 : (|l T|⁻¹ • l) (σ • T) = 1 := by
    rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hσl, inv_mul_cancel₀ hl0.ne']
  obtain ⟨L, P, hF⟩ := exists_frame h1
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  refine exists_ae_eq_zero_aux hest hW hp h hA hsymm hF ?_ (fun b hb hb0 ↦ hsp b ?_ hb0) hm hO (C := C) (fun y hy r hr ↦ ?_) (φ := fun y ↦ |l T|⁻¹ * φ y) (hφ.const_mul _) (h0.mono fun x hx hxW hxφ ↦ hx hxW ?_)
  · rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact mul_neg_of_pos_of_neg (by positivity) h00
  · rw [map_smul, smul_eq_mul] at hb
    exact (mul_eq_zero.1 hb).resolve_left hσ0
  · rw [smul_smul] at hr ⊢
    have h2 := hmod y hy _ hr
    rwa [abs_mul, hσ, mul_one] at h2
  · exact lt_of_mul_lt_mul_left hxφ (by positivity)

end Lorentz.OsgoodWavesN
