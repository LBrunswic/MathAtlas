import Lorentz.SmoothCauchyTime.Theorem
import Lorentz.MetricCone.Spiral
import Lorentz.SmoothGeroch.Examples

/-!
# Instances: a metric that is only continuous, Minkowski space, a closed FLRW spacetime

Programme target `T-loc-c0-smooth-cauchy-time`. No label.

* `Spiral.spiral_isSmoothCauchyTime`: for the continuous metric of `Lorentz.MetricCone.Spiral` on `ℝ × ℂ`, `D` is globally hyperbolic and `(t, z) ↦ (1 + K) t`,
  `K = 1 + 2 / log 2`, is a smooth Cauchy time function.
* **`Spiral.spiral_not_globallyHyperbolic`: for the same metric `C`, the causality of the piecewise C¹ curves, is not globally hyperbolic.** So for a
  metric that is only continuous global hyperbolicity can depend on the choice of the causal curves (OQ-180).
* `Spiral.spiral_slice_not_isCauchySurface`: the slice `{t = 0}` is a Cauchy surface of `D`, and not of `C`. The half `t < 0` of the spiral converges to the
  origin, which is not after its points in `≤` of `C`; so it is an inextensible curve of `C` that does not meet the slice.
* `minkowski_isSmoothCauchyTime_exists`, `flrwSphere_isSmoothCauchyTime_exists`: the theorem applied.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module Complex
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Spiral

/-! ### `D` is globally hyperbolic -/

/-- The bound of the inverse shears. -/
def spiralK : ℝ := 1 + 2 / Real.log 2

theorem spiralK_pos : 0 < spiralK := by have := Real.log_pos one_lt_two; unfold spiralK; positivity

theorem norm_le_shear (z v : ℂ) : ‖v‖ ≤ spiralK * ‖shear z v‖ := by
  have hL := Real.log_pos one_lt_two
  rcases eq_or_ne z 0 with rfl | hz
  · rw [shear_zero, ContinuousLinearMap.id_apply]
    have : 0 ≤ 2 / Real.log 2 * ‖v‖ := by positivity
    unfold spiralK; linarith
  set w := shear z v with hw
  have h1 : v = w - (shear z - ContinuousLinearMap.id ℝ ℂ) w := by
    refine sub_eq_zero.1 (shear_injective (z := z) ?_)
    have h2 : (shear z - ContinuousLinearMap.id ℝ ℂ) w = (kap (normSq z) * dot z w : ℝ) * (I * z) := by
      rw [_root_.sub_apply, shear_apply]; simp
    rw [map_sub, h2, shear_unshear, sub_self]
  have h3 := (shear z - ContinuousLinearMap.id ℝ ℂ).le_opNorm w
  have h4 : ‖shear z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 2 / Real.log 2 := by
    refine (norm_shear_sub_le hz).trans ?_
    have : 0 < (normSq z)⁻¹ := inv_pos.2 (normSq_pos.2 hz)
    exact div_le_div_of_nonneg_left zero_le_two hL (Real.log_le_log zero_lt_two (by linarith))
  calc ‖v‖ ≤ ‖w‖ + ‖(shear z - ContinuousLinearMap.id ℝ ℂ) w‖ := by nth_rewrite 1 [h1]; exact norm_sub_le _ _
    _ ≤ ‖w‖ + 2 / Real.log 2 * ‖w‖ := by gcongr; exact h3.trans (by gcongr)
    _ = _ := by unfold spiralK; ring

/-- The proper function `√(1 + t² + |z|²)`. -/
def spiralRho (p : ℝ × ℂ) : ℝ := √(1 + p.1 ^ 2 + (p.2.re ^ 2 + p.2.im ^ 2))

theorem spiralRho_pos (p : ℝ × ℂ) : 0 < spiralRho p := Real.sqrt_pos.2 (by positivity)

theorem spiralRho_sq (p : ℝ × ℂ) : spiralRho p ^ 2 = 1 + p.1 ^ 2 + (p.2.re ^ 2 + p.2.im ^ 2) := Real.sq_sqrt (by positivity)

theorem contDiff_spiralRho : ContDiff ℝ ∞ spiralRho := by
  refine ContDiff.sqrt ?_ fun p ↦ by positivity
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ ↦ p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ ↦ p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.add (contDiff_fst.pow 2)).add ((h1.pow 2).add (h2.pow 2))

theorem isProperMap_spiralRho : IsProperMap spiralRho := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨contDiff_spiralRho.continuous, fun S hS ↦ ?_⟩
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : ℝ × ℂ) r).of_isClosed_subset (hS.isClosed.preimage contDiff_spiralRho.continuous) fun p hp ↦ ?_
  have h1 : spiralRho p ≤ r := (le_abs_self _).trans (by simpa using hr hp)
  have h0 := (spiralRho_pos p).le
  have h2 := spiralRho_sq p
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine (max_le ?_ ?_).trans h1
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2.re, sq_nonneg p.2.im]) h0
  · refine le_of_sq_le_sq ?_ h0
    rw [← normSq_eq_norm_sq, normSq_apply, h2]
    nlinarith [sq_nonneg p.1]

/-- `|dρ(v)| ≤ |v₁| + |v₂|`. -/
theorem abs_fderiv_spiralRho_le (p v : ℝ × ℂ) : |fderiv ℝ spiralRho p v| ≤ |v.1| + ‖v.2‖ := by
  have hd := (contDiff_spiralRho.differentiable (by simp) p).hasFDerivAt
  have h1 : HasFDerivAt (fun p ↦ spiralRho p ^ 2) ((2 * spiralRho p) • fderiv ℝ spiralRho p) p := by
    simpa using hd.pow 2
  have h2 : HasFDerivAt (fun p : ℝ × ℂ ↦ 1 + p.1 ^ 2 + (p.2.re ^ 2 + p.2.im ^ 2))
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℂ + ((2 * p.2.re) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
        (2 * p.2.im) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) p := by
    have a1 : HasFDerivAt (fun p : ℝ × ℂ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
    have a2 : HasFDerivAt (fun p : ℝ × ℂ ↦ p.2.re) (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
    have a3 : HasFDerivAt (fun p : ℝ × ℂ ↦ p.2.im) (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
    have := ((a1.pow 2).const_add 1).add ((a2.pow 2).add (a3.pow 2))
    refine this.congr_fderiv ?_
    simp
  have h3 := h1.unique (by simpa only [spiralRho_sq] using h2)
  have h4 := congrArg (fun L : (ℝ × ℂ) →L[ℝ] ℝ ↦ L v) h3
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    reCLM_apply, imCLM_apply, smul_eq_mul] at h4
  have hr := spiralRho_pos p
  have hs := spiralRho_sq p
  have h5 : spiralRho p * fderiv ℝ spiralRho p v = p.1 * v.1 + (p.2.re * v.2.re + p.2.im * v.2.im) := by linarith
  have b1 : |p.1| ≤ spiralRho p := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2.re, sq_nonneg p.2.im]) hr.le
  have b2 : ‖p.2‖ ≤ spiralRho p := le_of_sq_le_sq (by
    rw [← normSq_eq_norm_sq, normSq_apply, hs]; nlinarith [sq_nonneg p.1]) hr.le
  have b3 : |p.2.re * v.2.re + p.2.im * v.2.im| ≤ ‖p.2‖ * ‖v.2‖ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    nlinarith [sq_nonneg (p.2.re * v.2.im - p.2.im * v.2.re)]
  have h6 : spiralRho p * |fderiv ℝ spiralRho p v| ≤ spiralRho p * (|v.1| + ‖v.2‖) := by
    calc spiralRho p * |fderiv ℝ spiralRho p v| = |p.1 * v.1 + (p.2.re * v.2.re + p.2.im * v.2.im)| := by rw [← h5, abs_mul, abs_of_pos hr]
      _ ≤ |p.1| * |v.1| + ‖p.2‖ * ‖v.2‖ := (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
      _ ≤ spiralRho p * |v.1| + spiralRho p * ‖v.2‖ := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h6 hr

/-- The time function `(1 + K) t`. -/
def spiralT (p : ℝ × ℂ) : ℝ := (1 + spiralK) * p.1

/-- **For the spiral metric `D` is globally hyperbolic and `(1 + K) t` is a smooth Cauchy time function.** -/
theorem spiral_isSmoothCauchyTime :
    spiralTime.coneCausality.GloballyHyperbolic ∧ spiralTime.IsSmoothCauchyTime spiralTime.coneCausality ∞ spiralT := by
  have hT : ContDiff ℝ ∞ spiralT := contDiff_const.mul contDiff_fst
  have hdT : ∀ p v : ℝ × ℂ, fderiv ℝ spiralT p v = (1 + spiralK) * v.1 := fun p v ↦ by
    have h : HasFDerivAt spiralT ((1 + spiralK) • ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst.const_mul _
    rw [h.fderiv]; simp
  have hd : ∀ (f : ℝ × ℂ → ℝ) (p v : ℝ × ℂ), Causal.dAt f (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) = fderiv ℝ f p v := fun f p v ↦ by
    unfold Causal.dAt; rw [mfderiv_eq_fderiv]; rfl
  refine TimeOrientation.isSmoothCauchyTime_of_isSteep (by exact_mod_cast le_top) hT.contMDiff
    (contDiff_spiralRho.of_le (by exact_mod_cast le_top)).contMDiff isProperMap_spiralRho ⟨fun p v hv ↦ ?_, fun p v hv ↦ ?_⟩
  · have h1 := ((isFutureCausal_iff (p := p) v).1 hv).1
    rw [hd, hdT]
    have := spiralK_pos
    positivity
  · obtain ⟨h1, h2⟩ := (isFutureCausal_iff (p := p) v).1 hv
    rw [hd, hd, hdT]
    refine (abs_fderiv_spiralRho_le p v).trans ?_
    have h3 := norm_le_shear p.2 (v : ℝ × ℂ).2
    have h4 := mul_le_mul_of_nonneg_left h2 spiralK_pos.le
    rw [abs_of_pos h1]
    linarith

/-! ### `C` is not -/

/-- **For the spiral metric the causality of the piecewise C¹ curves is not globally hyperbolic**: its `≤` is not closed. -/
theorem spiral_not_globallyHyperbolic : ¬ spiralTime.causality.GloballyHyperbolic := fun hG ↦ by
  obtain ⟨a, -, b, -, h1, h2⟩ := spiral_not_closed (V := ⊤) trivial
  exact h2 ((TimeOrientation.isClosed_le_of_globallyHyperbolic hG).1.closure_subset h1)

/-- The metric is invariant by `p ↦ -p`. -/
theorem isFutureCausal_neg {x v : ℝ × ℂ} (h : spiralTime.IsFutureCausal (x := x) v) : spiralTime.IsFutureCausal (x := -x) v := by
  have h1 := (isFutureCausal_iff (p := x) v).1 h
  refine (isFutureCausal_iff (p := -x) v).2 ⟨h1.1, ?_⟩
  have h2 : ∀ z w : ℂ, shear (-z) w = shear z w := fun z w ↦ by
    have h3 : dot (-z) w = -dot z w := by simp only [dot_apply, neg_re, neg_im]; ring
    rw [shear_apply, shear_apply, normSq_neg, h3]
    push_cast; ring
  rw [Prod.snd_neg, h2]
  exact h1.2

theorem causalStep_neg {p q : ℝ × ℂ} (h : spiralTime.CausalStep ⊤ p q) : spiralTime.CausalStep ⊤ (-q) (-p) := by
  obtain ⟨γ, h⟩ := h
  have hm : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 : ContDiffOn ℝ 1 (fun t ↦ -γ (1 - t)) (Icc 0 1) := ((contMDiffOn_iff_contDiffOn.1 h.contMDiffOn).comp (by fun_prop) hm).neg
  refine ⟨fun t ↦ -γ (1 - t), contMDiffOn_iff_contDiffOn.2 h1, fun _ _ ↦ trivial, fun t ht ↦ ?_, by simp [h.target], by simp [h.source]⟩
  have h2 := ((CausalBubble.hasDerivWithinAt_of_contMDiffOn h.contMDiffOn (hm ht)).scomp t
    (((hasDerivAt_id t).const_sub 1).hasDerivWithinAt (s := Icc 0 1)) hm).neg
  have h3 := velocity_eq_of_hasDerivWithinAt ht h2
  rw [neg_smul, one_smul, neg_neg] at h3
  have := isFutureCausal_neg (h.velocity _ (hm ht))
  rw [← h3] at this
  exact this

theorem le_neg {p q : ℝ × ℂ} (h : spiralTime.causality.le ⊤ p q) : spiralTime.causality.le ⊤ (-q) (-p) := by
  rcases h with ⟨rfl, -⟩ | h
  · exact Or.inl ⟨rfl, trivial⟩
  · exact Or.inr (Relation.TransGen.lift (r := fun x y ↦ spiralTime.CausalStep ⊤ y x) (fun z ↦ -z)
      (fun _ _ h ↦ causalStep_neg h) (Relation.transGen_swap.2 h))

/-- The end of the spiral on the axis is not reached by C¹ arcs either. -/
theorem spiral_not_le_origin : ¬ spiralTime.causality.le ⊤ (-1, spiral (-1)) 0 := fun h ↦ by
  have h1 := le_neg h
  rw [neg_zero, Prod.neg_mk, neg_neg, spiral_neg, neg_neg] at h1
  exact spiral_not_le one_pos (spiralTime.causality.le_trans h h1)

/-- Off the axis the spiral is a causal curve of `C`. -/
theorem spiral_le {V : Opens (ℝ × ℂ)} {s t : ℝ} (hst : s < t) (ht : t < 0) (hV : ∀ r ∈ Icc s t, (r, spiral r) ∈ V) :
    spiralTime.causality.le V (s, spiral s) (t, spiral t) := by
  have hn : ‖(t : ℂ) - (s : ℂ)‖ = t - s := by rw [← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
  have he : ∀ r : ℝ, (s : ℂ) + r * ((t : ℂ) - s) = ((s + r * (t - s) : ℝ) : ℂ) := fun r ↦ by push_cast; ring
  have hI : ∀ r ∈ Icc (0 : ℝ) 1, s + r * (t - s) ∈ Icc s t := fun r hr ↦ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have h := segment_le (V := V) (T := s) (w₀ := s) (w₁ := t) (fun h ↦ hst.ne' (ofReal_injective h))
    (fun r hr ↦ by rw [he]; exact ofReal_ne_zero.2 (by linarith [(hI r hr).2]))
    (fun r hr ↦ by rw [he, hn]; exact hV _ (hI r hr))
  rwa [hn, add_sub_cancel] at h

/-- **The half of the spiral before the axis is an inextensible causal curve of `C`**: the only possible end is on the axis, and it is not
in the relation `≤` of `C` with the curve. -/
theorem spiral_half_inextensible : spiralTime.causality.Inextensible ⊤ (Iio 0) fun t ↦ (t, spiral t) := by
  have hc : Continuous fun t : ℝ ↦ ((t, spiral t) : ℝ × ℂ) := by
    refine continuous_id.prodMk (LipschitzWith.continuous (K := Real.toNNReal spiralK) (LipschitzWith.of_dist_le_mul fun x y ↦ ?_))
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ spiralK_pos.le]
    exact norm_spiral_sub_le y x
  refine ⟨⟨⟨-1, by norm_num⟩, ordConnected_Iio, fun a _ b hb ↦ ⟨fun _ _ ↦ trivial, fun t _ N _ htN ↦ ?_⟩⟩, ?_⟩
  · obtain ⟨δ, hδ, hsub⟩ := _root_.Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (N.isOpen.mem_nhds htN))
    refine ⟨t - δ, t + δ, by linarith, by linarith, fun s _ s' hs' h1 h2 h3 ↦ spiral_le h2 (hs'.2.trans_lt hb) fun r hr ↦ hsub ?_⟩
    rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rintro ⟨I', c', hc', ⟨φ, hφ, hφI, hφo, hφc⟩, t', ht', hnew⟩
  have hI : ∀ {t : ℝ}, t < 0 → t ∈ Iio (0 : ℝ) := fun h ↦ h
  have hside : (∀ t ∈ Iio (0 : ℝ), φ t < t') ∨ ∀ t ∈ Iio (0 : ℝ), t' < φ t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨t₁, ht₁, h1⟩, t₂, ht₂, h2⟩ := hcon
    obtain ⟨t, ht, htt⟩ := hφo.out (mem_image_of_mem φ ht₂) (mem_image_of_mem φ ht₁) ⟨h2, h1⟩
    exact hnew t ht (by rw [← htt]; exact hφc t ht)
  have hm1 : (-1 : ℝ) ∈ Iio (0 : ℝ) := hI (by norm_num)
  rcases hside with hs | hs
  · -- the end point would be the origin
    have hbdd : BddAbove (φ '' Iio 0) := ⟨t', by rintro _ ⟨t, ht, rfl⟩; exact (hs t ht).le⟩
    have hne : (φ '' Iio 0).Nonempty := ⟨_, mem_image_of_mem φ hm1⟩
    set b := sSup (φ '' Iio 0)
    have hub : ∀ t ∈ Iio (0 : ℝ), φ t ≤ b := fun t ht ↦ le_csSup hbdd (mem_image_of_mem φ ht)
    have hbI : b ∈ I' := hc'.ordConnected.out (hφI hm1) ht' ⟨hub _ hm1, csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact (hs t ht).le)⟩
    have h1 := (hc'.curve _ (hφI hm1) _ hbI)
    have h2 := h1.le_of_le le_rfl (hub _ hm1) le_rfl
    rw [hφc _ hm1] at h2
    have h3 := Causal.CurveOn.continuousOn spiralTime.causality.isRelFamily_le h1 b ⟨hub _ hm1, le_rfl⟩
    have h4 : c' b = 0 := by
      -- `φ t → b` as `t → 0`
      have h5 : Tendsto φ (𝓝[<] 0) (𝓝[Icc (φ (-1)) b] b) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩, ?_⟩
        · obtain ⟨_, ⟨t, ht, rfl⟩, h6⟩ := exists_lt_of_lt_csSup hne hr
          filter_upwards [Ioo_mem_nhdsLT (show t < 0 from ht)] with x hx using h6.trans (hφ ht (hI hx.2) hx.1)
        · filter_upwards [self_mem_nhdsWithin] with x hx using (hub x hx).trans_lt hr
        · filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with x hx using ⟨(hφ hm1 (hI hx.2) hx.1).le, hub x (hI hx.2)⟩
      have h6 : Tendsto (fun t ↦ c' (φ t)) (𝓝[<] 0) (𝓝 (c' b)) := h3.tendsto.comp h5
      have h7 : Tendsto (fun t : ℝ ↦ ((t, spiral t) : ℝ × ℂ)) (𝓝[<] 0) (𝓝 (0, spiral 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h8 : spiral 0 = 0 := by simp [spiral]
      rw [h8] at h7
      exact tendsto_nhds_unique h6 (h7.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (hφc x hx).symm))
    rw [h4] at h2
    exact spiral_not_le_origin h2
  · -- the time is not bounded below
    set r := min ((c' t').1 - 1) (-1) with hr
    have hr0 : r ∈ Iio (0 : ℝ) := hI ((min_le_right _ _).trans_lt (by norm_num))
    have h1 := (hc'.curve _ ht' _ (hφI hr0)).le_of_le le_rfl (hs r hr0).le le_rfl
    rw [hφc r hr0] at h1
    have h2 := (norm_nonneg _).trans (norm_le_of_le h1)
    have h3 : r ≤ (c' t').1 - 1 := min_le_left _ _
    simp only at h2
    linarith

/-- **The slice `{t = 0}` is a Cauchy surface of `D` and not of `C`.** -/
theorem spiral_slice_not_isCauchySurface : spiralTime.coneCausality.IsCauchySurface {p : ℝ × ℂ | p.1 = 0} ∧
    ¬ spiralTime.causality.IsCauchySurface {p : ℝ × ℂ | p.1 = 0} := by
  constructor
  · have h := spiral_isSmoothCauchyTime.2.isCauchySurface 0
    have hK : (1 + spiralK) ≠ 0 := by have := spiralK_pos; positivity
    rwa [show spiralT ⁻¹' {0} = {p : ℝ × ℂ | p.1 = 0} by ext p; simp [spiralT, hK]] at h
  · intro h
    obtain ⟨_, ⟨⟨t, ht, rfl⟩, h0⟩, -⟩ := h _ _ spiral_half_inextensible
    exact (show t < 0 from ht).ne h0

end Spiral

/-! ### The theorem applied -/

/-- Minkowski space. -/
theorem minkowski_isSmoothCauchyTime_exists (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ T, (minkowskiTime F).IsSmoothCauchyTime (minkowskiTime F).causality ∞ T := by
  haveI : SecondCountableTopology F := haveI : ProperSpace F := FiniteDimensional.proper ℝ F; inferInstance
  exact (minkowskiTime F).exists_isSmoothCauchyTime (n := ∞) (by exact_mod_cast le_top) le_rfl
    ((minkowski_isCkMetric F 1).isLocallyLipschitz_of_one_le le_rfl) minkowskiTime_globallyHyperbolic

open WarpedProduct
open scoped Lorentz.WarpedProduct

/-- The closed FLRW spacetime `(]0, ∞[ × S³, -dt² + t² g_{S³})`: a smooth Cauchy time function, and levels that are smooth spacelike Cauchy
surfaces. -/
theorem flrwSphere_isSmoothCauchyTime_exists : haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    ∀ (ha : ContinuousOn (id : ℝ → ℝ) (posLine : Set ℝ)) (ha0 : ∀ t ∈ posLine, 0 < (id : ℝ → ℝ) t),
      ∃ T, (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).IsSmoothCauchyTime (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).causality ∞ T := by
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro ha ha0
  have hG := flrwSphere_globallyHyperbolic (V := EuclideanSpace ℝ (Fin 4)) (n := 3) (ha := ha) (ha0 := ha0) contDiffOn_id
  have hg := flrwMetric_isCkMetric ha ha0 (isCkForm_roundMetric (V := EuclideanSpace ℝ (Fin 4)) (n := 3) ∞) contDiffOn_id
  haveI : IsManifold 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 2 (posLine × _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  exact TimeOrientation.exists_isSmoothCauchyTime (n := ∞) (by exact_mod_cast le_top) le_rfl _
    (hg.isLocallyLipschitz_of_one_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hG

end Lorentz
