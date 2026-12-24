import Lorentz.FlrwHyperbolicModel.Causal
import Lorentz.FlrwHyperbolicModel.Geometry

/-!
# The FLRW spacetimes with `K = -1` of the paper, and three instances

Programme target T-loc-flrw-hyperbolic-model (`programme/roadmap.toml`; layer 3, model `flrw`), part 6. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

* **`sbierski_prop_3_1_hyperbolic`**: Proposition 3.1 for `K = -1` on `]0, ∞[ × ℍ^d`. **`flrwHyp_model`**: dimension `d + 1`, metric of class C², globally hyperbolic, Cauchy slices, future one-connected in both senses.
* **`a(t) = t`**, `milne_isIsometricMap`: the map to Minkowski space is an isometry onto `I⁺(0)`. `milne_bump_homotopic_rest`: two different timelike curves with the same ends, and their homotopy. `milne_lt_iff`: the points
  `≪`-after `(1, 0)`.
* **`a(t) = t²`**, `sq_hypotheses`: it has all the hypotheses of Theorem 1.6. `range_coneMap_sq`: the image is `{X ∈ I⁺(0), |X| < e}`; `not_convex_range_coneMap_sq`: it is not convex, though there are no particle horizons.

## Hypothesis checklist

| paper | here |
|---|---|
| `a > 0` of class C² on `]0, ∞[` | ✓ `flrwHyp_model`; ⚠ weakened to continuous in `sbierski_prop_3_1_hyperbolic` |
| `a → 0` for `t → 0` | ⚠ weakened: not used |
| `d ≥ 2` | ⚠ weakened: `d ≥ 1` in `flrwHyp_model`, for Definition 2.12 of 1507.00601 only; every `d` in `sbierski_prop_3_1_hyperbolic` |
| `∂_t` future-directed (`:117`) | ✓ `flrwTime` |

## SCOPE (disclosed)

* Theorem 1.6 is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

/-! ### The spacetimes of the paper -/

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- **The FLRW spacetime with `K = -1`** (`:113–117`): `(]0, ∞[ × ℍ, -dt² + a(t)² g_ℍ)`, time-oriented by `∂_t`; `ℍ` is `V` with the metric `hypMetric V`. For dimension `d + 1` take `V = ℝ^d`. -/
abbrev flrwHyp {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) : TimeOrientation (flrwMetric posLine (hypMetric V) ha ha0) :=
  flrwTime posLine (hypMetric V) ha ha0

/-- **Sbierski 2312.07443, Proposition 3.1 for `K = -1`**, every `d`: `]0, ∞[ × ℍ^d` with `-dt² + a(t)² g_{-1}` is future one-connected (Definition 2.7, piecewise smooth curves and homotopies), for every
positive continuous `a`. -/
theorem sbierski_prop_3_1_hyperbolic (d : ℕ) {a : ℝ → ℝ} (ha : ContinuousOn a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) :
    (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) ha ha0).IsFutureOneConnected ∞ :=
  flrw_hyp_isFutureOneConnected (J := posLine) ha ha0 (k := ⊤) (by simp) _

/-- **The FLRW spacetimes with `K = -1` as printed**, `d ≥ 1`, `a > 0` of class C² on `]0, ∞[`: of dimension `d + 1`, with a metric of class C², globally hyperbolic, every slice a Cauchy surface of ETT and a
Cauchy hypersurface of Sbierski, future one-connected for the piecewise smooth timelike curves and for the chronal curves of ETT. -/
theorem flrwHyp_model {d : ℕ} (hd : 1 ≤ d) {a : ℝ → ℝ} (haC : ContDiffOn ℝ 2 a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) :
    finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 ∧
    (flrwMetric posLine (hypMetric (EuclideanSpace ℝ (Fin d))) (a := a) haC.continuousOn ha0).IsCkMetric 2 ∧
    (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0).causality.GloballyHyperbolic ∧
    (∀ t₀ : posLine, (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0).causality.IsCauchySurface {x | x.1 = t₀} ∧
      (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0).IsCauchyHypersurface (EuclideanSpace ℝ (Fin d)) (timeSlice (F := EuclideanSpace ℝ (Fin d)) t₀)) ∧
    (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0).IsFutureOneConnected ∞ ∧
    (flrwHyp (EuclideanSpace ℝ (Fin d)) (a := a) haC.continuousOn ha0).causality.FutureOneConnected :=
  ⟨by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm], flrwMetric_isCkMetric _ _ (isCkForm_hypMetric 2) haC, flrw_hyp_globallyHyperbolic ordConnected_posLine,
    fun t₀ ↦ ⟨flrw_hyp_isCauchySurface ordConnected_posLine t₀, flrw_hyp_isCauchyHypersurface ordConnected_posLine (by rwa [finrank_euclideanSpace_fin]) t₀⟩,
    sbierski_prop_3_1_hyperbolic d _ _, flrw_hyp_futureOneConnected ordConnected_posLine⟩

/-! ### `a(t) = t`: the light cone -/

theorem one_mem_posLine : (1 : ℝ) ∈ posLine := show (0 : ℝ) < 1 from one_pos

theorem coneMap_id (z : posLine × V) : coneMap id 1 z = (z.1 : ℝ) • hypPoint z.2 := by rw [coneMap, flrwRadius_id z.1.2]

/-- **For `a(t) = t` the map `(t, x) ↦ t (√(1 + |x|²), x)` is an isometry onto the future light cone of the origin of Minkowski space**, which is `I⁺(0)`. -/
theorem milne_isIsometricMap : (flrwMetric posLine (hypMetric V) (a := id) continuousOn_id fun _ ht ↦ ht).IsIsometricMap (minkowski V) (coneMap id 1) ∧
    Injective (coneMap (V := V) (J := posLine) id 1) ∧ range (coneMap (V := V) (J := posLine) id 1) = {X | ‖X.2‖ < X.1} ∧
    range (coneMap (V := V) (J := posLine) id 1) = (minkowskiTime V).causality.Iplus ⊤ {0} := by
  have h0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) (id : ℝ → ℝ) posLine := contDiffOn_id
  have hp : ∀ t ∈ posLine, 0 < (id : ℝ → ℝ) t := fun _ ht ↦ ht
  let e := coneDiffeo V ordConnected_posLine continuousOn_id hp one_mem_posLine h0
  have hr : range (coneMap (V := V) (J := posLine) id 1) = {X | ‖X.2‖ < X.1} := by
    ext X
    refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ coneMap_mem_cone z, fun hX ↦ ⟨(⟨coneNorm X, coneNorm_pos hX⟩, (coneNorm X)⁻¹ • X.2), ?_⟩⟩
    rw [coneMap_id]; exact hypPoint_inv_smul hX
  refine ⟨⟨fun z ↦ (contMDiffAt_opens_val_comp_iff.2 (e.contMDiff z)).of_le le_add_self, fun z v w ↦ ?_⟩, fun z z' h ↦ e.injective (Subtype.ext h), hr, ?_⟩
  · refine (minkowskiForm_mfderiv_coneMap ordConnected_posLine continuousOn_id hp one_mem_posLine z v w).trans ?_
    have h1 : flrwRadius id 1 z.1 / id (z.1 : ℝ) = 1 := by rw [flrwRadius_id z.1.2]; exact div_self z.1.2.ne'
    rw [h1, one_pow, one_mul]
  · rw [hr]
    ext X
    rw [Causal.Precausality.mem_Iplus_singleton]
    refine Iff.trans ?_ minkowskiTime_lt_iff.symm
    simp

/-! ### `a(t) = t²`: a scale factor of Theorem 1.6 -/

theorem conformalTime_sq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : flrwConformalTime (fun t ↦ t ^ 2) s t = s⁻¹ - t⁻¹ := by
  have hpos : ∀ u ∈ uIcc s t, 0 < u := fun u hu ↦ (lt_min hs ht).trans_le hu.1
  rw [flrwConformalTime, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ -u⁻¹) (f' := fun u ↦ (u ^ 2)⁻¹)]
  · ring
  · intro u hu
    exact (hasDerivAt_inv (hpos u hu).ne').fun_neg.congr_deriv (neg_neg _)
  · exact ContinuousOn.intervalIntegrable ((continuousOn_id.pow 2).inv₀ fun u hu ↦ (pow_pos (hpos u hu) 2).ne')

theorem hasNoHorizon_sq : HasNoHorizon posLine fun t ↦ t ^ 2 := fun s hs L ↦ by
  have hs : 0 < s := hs
  have h1 : 0 < s⁻¹ + |L| + 1 := by positivity
  refine ⟨(s⁻¹ + |L| + 1)⁻¹, inv_pos.2 h1, inv_lt_of_inv_lt₀ hs (by linarith [abs_nonneg L]), ?_⟩
  rw [conformalTime_sq (inv_pos.2 h1) hs, inv_inv]
  linarith [le_abs_self L]

/-- `a(t) = t²` has the hypotheses of Theorem 1.6 (`:153–157`): C², positive, `a → 0`, no particle horizons, `a(t) exp ∫_t^1 dt'/a → ∞`. -/
theorem sq_hypotheses : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ 2) (Ioi 0) ∧ (∀ t ∈ Ioi (0 : ℝ), 0 < t ^ 2) ∧ Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) ∧
    NoParticleHorizons (fun t ↦ t ^ 2) ∧ Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (flrwConformalTime (fun t ↦ t ^ 2) t 1)) (𝓝[>] 0) atTop := by
  have h0 : ∀ t ∈ Ioi (0 : ℝ), 0 < t ^ 2 := fun t ht ↦ pow_pos ht 2
  refine ⟨by fun_prop, h0, ?_, (hasNoHorizon_iff (by fun_prop) h0).1 hasNoHorizon_sq, ?_⟩
  · have : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have h1 : Tendsto (fun u : ℝ ↦ Real.exp (-1) * (Real.exp u / u ^ 2)) atTop atTop := (Real.tendsto_exp_div_pow_atTop 2).const_mul_atTop (Real.exp_pos _)
    refine (h1.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    rw [conformalTime_sq ht one_pos, comp_apply, inv_one, sub_eq_neg_add, Real.exp_add]
    field_simp

/-- For `a(t) = t²` the image is `{X ∈ I⁺(0), |X| < e}`. -/
theorem range_coneMap_sq : range (coneMap (V := V) (J := posLine) (fun t ↦ t ^ 2) 1) = {X | ‖X.2‖ < X.1 ∧ coneNorm X < Real.exp 1} := by
  ext X
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨coneMap_mem_cone z, ?_⟩
    rw [coneNorm_coneMap, flrwRadius, conformalTime_sq one_pos z.1.2, inv_one]
    exact Real.exp_lt_exp.2 (by linarith [inv_pos.2 (show 0 < (z.1 : ℝ) from z.1.2)])
  · rintro ⟨h1, h2⟩
    have h3 := coneNorm_pos h1
    have h4 : 0 < 1 - Real.log (coneNorm X) := by linarith [(Real.log_lt_iff_lt_exp h3).2 h2]
    refine ⟨(⟨(1 - Real.log (coneNorm X))⁻¹, inv_pos.2 h4⟩, (coneNorm X)⁻¹ • X.2), ?_⟩
    have h5 : flrwRadius (fun t ↦ t ^ 2) 1 (1 - Real.log (coneNorm X))⁻¹ = coneNorm X := by
      rw [flrwRadius, conformalTime_sq one_pos (inv_pos.2 h4), inv_one, inv_inv, sub_sub_cancel, Real.exp_log h3]
    change flrwRadius (fun t ↦ t ^ 2) 1 (1 - Real.log (coneNorm X))⁻¹ • hypPoint ((coneNorm X)⁻¹ • X.2) = X
    rw [h5, hypPoint_inv_smul h1]

/-- **This image is not convex**, `d ≥ 1`. -/
theorem not_convex_range_coneMap_sq [Nontrivial V] : ¬ Convex ℝ (range (coneMap (V := V) (J := posLine) (fun t ↦ t ^ 2) 1)) := by
  rw [range_coneMap_sq]
  exact not_convex_coneBand (K := ⟨Iio (Real.exp 1), isOpen_Iio⟩) one_pos (Real.one_lt_exp_iff.2 one_pos) fun _ hs ↦ (mem_Iio.1 hs).le

/-! ### Two timelike curves for `a(t) = t` -/

/-- The clock `s ↦ e^{2s}`. -/
def expClock₂ (s : ℝ) : posLine := ⟨Real.exp (2 * s), Real.exp_pos _⟩

/-- The curve `s ↦ (e^{2s}, r (s - s²) e)`, `|e| = 1`, `0 ≤ r ≤ 1`, is future timelike for `a(t) = t`. -/
theorem isFutureDirectedCurve_bump {k : ℕ∞} (hk : k ≠ 0) {e : V} (he : ‖e‖ = 1) {r : ℝ} (hr : |r| ≤ 1) :
    (flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht).IsFutureDirectedCurve k (Icc 0 1) fun s ↦ (expClock₂ s, (r * (s - s ^ 2)) • e) := by
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, (Metric.velocityOn (E := ℝ) expClock₂ (Icc 0 1) s : ℝ) = 2 * Real.exp (2 * s) := fun s hs ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp (2 * s)) (2 * Real.exp (2 * s)) s := (((hasDerivAt_id s).const_mul 2).exp).congr_deriv (by simp only [id]; ring)
    exact (Metric.velocityOn_opens (E := ℝ) (c := expClock₂) (J := Icc 0 1) (t := s)).symm.trans
      ((velocityOn_eq_derivWithin _ _ _).trans (h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one s hs)))
  refine (TimeOrientation.isFutureDirectedCurve_iff hk').2 ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, TimeOrientation.IsTimelikeSegment.isPiecewiseTimelike hk' ?_⟩
  refine (isTimelikeSegment_hyp_iff hk' zero_lt_one).2 ⟨⟨?_, fun s hs ↦ ?_⟩, by fun_prop, fun s hs ↦ ?_⟩
  · exact contMDiffOn_curve_opens_iff.1 (contMDiffOn_iff_contDiffOn.2 (by change ContDiffOn ℝ k (fun s ↦ Real.exp (2 * s)) _; fun_prop))
  · refine (iff_of_eq (congrArg (fun v : ℝ ↦ (lineTime.restrict posLine).IsFutureTimelike (x := expClock₂ s) v) (hv s hs))).2 ?_
    exact (lineTime_isFutureTimelike_iff (t := Real.exp (2 * s))).2 (by positivity)
  · have h1 : derivWithin (fun s : ℝ ↦ (r * (s - s ^ 2)) • e) (Icc 0 1) s = (r * (1 - 2 * s)) • e :=
      ((((hasDerivAt_id s).sub (hasDerivAt_pow 2 s)).const_mul r).smul_const e |>.congr_deriv (by simp)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one s hs)
    rw [h1, hv s hs, norm_hypRoot_sq]
    change Real.exp (2 * s) ^ 2 * _ < -(-(2 * Real.exp (2 * s) * (2 * Real.exp (2 * s))))
    have h2 := hypForm_le_norm_sq ((r * (s - s ^ 2)) • e) ((r * (1 - 2 * s)) • e)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at h2
    have h3 : (r * (1 - 2 * s)) ^ 2 ≤ 1 := by
      rw [mul_pow]
      have h4 : r ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hr
      exact mul_le_one₀ h4 (sq_nonneg _) (by nlinarith [hs.1, hs.2])
    nlinarith [pow_pos (Real.exp_pos (2 * s)) 2]

/-- **An instance of Proposition 3.1, `K = -1`**, `a(t) = t`: the observer at rest at `0` and the curve `s ↦ (e^{2s}, (s - s²) e)` are different future timelike curves from `(1, 0)` to `(e², 0)`, and
they are timelike homotopic. -/
theorem milne_bump_homotopic_rest {k : ℕ∞} (hk : k ≠ 0) {e : V} (he : ‖e‖ = 1) :
    (flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht).TimelikeHomotopic k (fun s ↦ (expClock₂ s, 0)) (fun s ↦ (expClock₂ s, (s - s ^ 2) • e)) ∧
      ((fun s ↦ (expClock₂ s, 0)) : ℝ → posLine × V) (1 / 2) ≠ (expClock₂ (1 / 2), ((1 / 2 : ℝ) - (1 / 2) ^ 2) • e) := by
  have k0 := isFutureDirectedCurve_bump hk he (r := 0) (by simp)
  have k1 := isFutureDirectedCurve_bump hk he (r := 1) (by simp)
  simp only [zero_mul, zero_smul, one_mul] at k0 k1
  refine ⟨flrw_hyp_isFutureOneConnected _ _ hk V _ _ _ _ k0 rfl rfl k1 (by simp) (by simp), fun h ↦ ?_⟩
  have h1 := (congrArg Prod.snd h).symm
  have h2 : ((1 / 2 : ℝ) - (1 / 2) ^ 2) • e = 0 := h1
  rcases smul_eq_zero.1 h2 with h3 | h3
  · norm_num at h3
  · rw [h3, norm_zero] at he; exact zero_ne_one he

/-- **`(1, 0) ≪ (t, x)` for `a(t) = t`** if and only if `1 < t` and `2 √(1 + |x|²) < t + 1/t`. -/
theorem milne_lt_iff (t : posLine) (x : V) : (flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht).causality.lt ⊤ (⟨1, one_mem_posLine⟩, 0) (t, x) ↔
    1 < t.1 ∧ 2 * hypW x < t + (t.1)⁻¹ := by
  rw [flrw_hyp_lt_iff ordConnected_posLine, hypCosh_zero_left]
  refine and_congr Iff.rfl ?_
  have h1 : Real.exp (flrwConformalTime id 1 t) = t := flrwRadius_id t.2
  change hypW x < Real.cosh (flrwConformalTime id 1 t) ↔ _
  rw [Real.cosh_eq, Real.exp_neg, h1, lt_div_iff₀ two_pos, mul_comm]

end WarpedProduct

end Lorentz
