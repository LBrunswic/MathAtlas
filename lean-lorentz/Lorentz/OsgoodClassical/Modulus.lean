import Lorentz.Osgood.Modulus
import Lorentz.MetricRegularity
import Lorentz.OpenFields
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Maps with a modulus of continuity which satisfies Osgood's condition, near a point

Programme target `T-lor-osgood-classical` (`programme/roadmap.toml`). **No label is marked**: there is no paper and no ledger.

* **`Osgood.add_id`**: if `ω` satisfies Osgood's condition, so does `ω(r) + r`. For two arbitrary moduli this is not claimed.
* `OsgoodAt f p`: near `p`, `‖f y - f z‖ ≤ C ω(‖y - z‖)` for some modulus `ω` with `∫₀ ds/ω = ∞`. The modulus and the constant may depend on `p`.
  Lipschitz maps and maps of class `C¹` are so (`osgoodAt_of_lipschitz`, `osgoodAt_of_contDiffAt`), and so is `G ∘ f` for `G` Lipschitz near `f p` (`OsgoodAt.comp_lipschitz`).
* `Metric.LocallyOsgood g`: the coefficients of the metric `g` are so in the preferred chart at each point, on a manifold of any dimension. For a surface it is `Metric.IsLocallyOsgood`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory TopologicalSpace
open scoped Manifold

noncomputable section

namespace Lorentz

variable {ω : ℝ → ℝ}

theorem IsModulus.add_id (h : IsModulus ω) : IsModulus fun s ↦ ω s + s where
  continuousOn := h.continuousOn.add continuousOn_id
  monotoneOn := h.monotoneOn.add monotoneOn_id
  zero := by simp [h.zero]
  pos s hs := add_pos (h.pos s hs) hs

/-- **Adding the Lipschitz modulus keeps Osgood's condition.** -/
theorem Osgood.add_id (hO : Osgood ω) (h : IsModulus ω) : Osgood fun s ↦ ω s + s := by
  intro hI
  have h' := h.add_id
  -- the integral near `0` is small
  have hsmall : ∃ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc 0 a, ∫ s in (b / 2)..b, (ω s + s)⁻¹ < 1 / 4 := by
    have hi : IntervalIntegrable (fun s ↦ (ω s + s)⁻¹) volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hI
    have hc : ContinuousOn (fun b ↦ ∫ s in (0 : ℝ)..b, (ω s + s)⁻¹) (Icc 0 1) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun s ↦ (ω s + s)⁻¹) (a := 0) (b := 1)
        (by rwa [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc])
      rwa [uIcc_of_le zero_le_one] at this
    have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
    rw [ContinuousWithinAt, intervalIntegral.integral_same] at h0
    have h1 := h0.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)
    obtain ⟨a, ha, hsub⟩ := _root_.Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨min (a / 2) 1, ⟨lt_min (by positivity) one_pos, min_le_right _ _⟩, fun b hb ↦ ?_⟩
    have hb1 : b ≤ 1 := hb.2.trans (min_le_right _ _)
    have h2 : ∫ s in (0 : ℝ)..b, (ω s + s)⁻¹ < 1 / 4 := hsub ⟨by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hb.1.le]; linarith [hb.2.trans (min_le_left _ _)], hb.1.le, hb1⟩
    have hi' : ∀ c d, 0 ≤ c → c ≤ d → d ≤ 1 → IntervalIntegrable (fun s ↦ (ω s + s)⁻¹) volume c d := fun c d hc hcd hd ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).2 (hI.mono_set (Ioc_subset_Ioc hc hd))
    have h3 := intervalIntegral.integral_add_adjacent_intervals (hi' 0 (b / 2) le_rfl (by linarith [hb.1]) (by linarith [hb.1]))
      (hi' (b / 2) b (by linarith [hb.1]) (by linarith [hb.1]) hb1)
    have h4 : 0 ≤ ∫ s in (0 : ℝ)..(b / 2), (ω s + s)⁻¹ := intervalIntegral.integral_nonneg (by linarith [hb.1]) fun s hs ↦
      inv_nonneg.2 (add_nonneg (h.nonneg hs.1) hs.1)
    linarith
  obtain ⟨a, ha, hsm⟩ := hsmall
  -- so `ω r > r` near `0`
  have hgt : ∀ b ∈ Ioc 0 a, b < ω b := fun b hb ↦ by
    by_contra! hc
    have hb0 := hb.1
    have h1 : ∫ s in (b / 2)..b, (2 * b)⁻¹ ≤ ∫ s in (b / 2)..b, (ω s + s)⁻¹ := by
      refine intervalIntegral.integral_mono_on (by linarith) (by simp)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 (h'.integrableOn_inv (by linarith) b)) fun s hs ↦ ?_
      have hs0 : 0 < s := by linarith [hs.1]
      refine inv_anti₀ (h'.pos s hs0) ?_
      have := h.monotoneOn hs0.le hb0.le hs.2
      linarith [hs.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : (b - b / 2) * (2 * b)⁻¹ = 1 / 4 := by field_simp; norm_num
    linarith [hsm b hb]
  refine (h.osgood_iff_of_pos ha.1).1 hO ?_
  refine Integrable.mono' (g := fun s ↦ 2 * (ω s + s)⁻¹) ((hI.mono_set (Ioc_subset_Ioc_right ha.2)).const_mul 2) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioc
    exact ((h.continuousOn s hs.1.le).mono fun _ hs ↦ hs.1.le).inv₀ (h.pos s hs.1).ne'
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ ?_)
    have h1 := h.pos s hs.1
    rw [Real.norm_of_nonneg (inv_nonneg.2 h1.le), ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h1 (h'.pos s hs.1)]
    linarith [hgt s hs]

/-! ### Maps of Osgood modulus near a point -/

section Maps

variable {V E E' : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedAddCommGroup E'] {f f' : V → E} {p : V}

/-- **Near `p`, `f` has a modulus of continuity which satisfies Osgood's condition.** -/
def OsgoodAt (f : V → E) (p : V) : Prop :=
  ∃ ω, IsModulus ω ∧ Osgood ω ∧ ∃ C : ℝ, ∃ s ∈ 𝓝 p, ∀ y ∈ s, ∀ z ∈ s, ‖f y - f z‖ ≤ C * ω ‖y - z‖

theorem OsgoodAt.congr (h : OsgoodAt f p) (he : f' =ᶠ[𝓝 p] f) : OsgoodAt f' p := by
  obtain ⟨ω, h1, h2, C, s, hs, hC⟩ := h
  exact ⟨ω, h1, h2, C, s ∩ {y | f' y = f y}, inter_mem hs he, fun y hy z hz ↦ by rw [hy.2, hz.2]; exact hC y hy.1 z hz.1⟩

theorem osgoodAt_of_lipschitz (h : ∃ K, ∃ s ∈ 𝓝 p, LipschitzOnWith K f s) : OsgoodAt f p := by
  obtain ⟨K, s, hs, hK⟩ := h
  exact ⟨fun s ↦ s, isConcaveModulus_id.isModulus, osgood_id, K, s, hs, fun y hy z hz ↦ by simpa [dist_eq_norm] using hK.dist_le_mul y hy z hz⟩

theorem osgoodAt_of_contDiffAt [NormedSpace ℝ V] [NormedSpace ℝ E] (h : ContDiffAt ℝ 1 f p) : OsgoodAt f p :=
  osgoodAt_of_lipschitz h.exists_lipschitzOnWith

theorem OsgoodAt.continuousAt (h : OsgoodAt f p) : ContinuousAt f p := by
  obtain ⟨ω, h1, -, C, s, hs, hC⟩ := h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_of_mem hs fun y hy ↦ hC y hy p (mem_of_mem_nhds hs)) ?_)
  have h2 : Continuous fun y ↦ C * ω |‖y - p‖| := (h1.continuous_abs.comp (by fun_prop : Continuous fun y ↦ ‖y - p‖)).const_mul C
  have h3 := h2.tendsto p
  simpa [h1.zero] using h3

/-- **A Lipschitz map of a map of Osgood modulus.** -/
theorem OsgoodAt.comp_lipschitz {H : E → E'} (hH : ∃ K, ∃ N ∈ 𝓝 (f p), LipschitzOnWith K H N) (h : OsgoodAt f p) : OsgoodAt (fun x ↦ H (f x)) p := by
  have hc := h.continuousAt
  obtain ⟨K, N, hN, hK⟩ := hH
  obtain ⟨ω, h1, h2, C, s, hs, hC⟩ := h
  refine ⟨ω, h1, h2, K * C, s ∩ f ⁻¹' N, inter_mem hs (hc hN), fun y hy z hz ↦ ?_⟩
  have h3 := hK.dist_le_mul _ hy.2 _ hz.2
  rw [dist_eq_norm, dist_eq_norm] at h3
  exact h3.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC y hy.1 z hz.1) K.2)

/-- **The coefficients of a quasilinear equation along a solution**: `H(x, j)` has an Osgood modulus in `x`, uniformly for `j` near `j₀ = f p`, and is Lipschitz in `j`, uniformly in `x`;
`f` is Lipschitz near `p`. Then `x ↦ H(x, f x)` has an Osgood modulus near `p`, namely `C (ω(r) + r)`. -/
theorem osgoodAt_comp_of_lipschitz {H : V → E → E'} (hω : IsModulus ω) (hO : Osgood ω)
    (hx : ∃ C : ℝ, ∃ s ∈ 𝓝 p, ∃ N ∈ 𝓝 (f p), ∀ y ∈ s, ∀ z ∈ s, ∀ j ∈ N, ‖H y j - H z j‖ ≤ C * ω ‖y - z‖)
    (hj : ∃ K, ∃ N ∈ 𝓝 (f p), ∀ᶠ x in 𝓝 p, LipschitzOnWith K (H x) N) (hf : ∃ K, ∃ s ∈ 𝓝 p, LipschitzOnWith K f s) : OsgoodAt (fun x ↦ H x (f x)) p := by
  obtain ⟨C, s, hs, N, hN, hC⟩ := hx
  obtain ⟨K, N', hN', hK⟩ := hj
  obtain ⟨L, t, ht, hL⟩ := hf
  have hc : ContinuousAt f p := hL.continuousOn.continuousAt ht
  refine ⟨fun s ↦ ω s + s, hω.add_id, hO.add_id hω, max |C| (K * L), s ∩ t ∩ f ⁻¹' (N ∩ N') ∩ {x | LipschitzOnWith K (H x) N'},
    inter_mem (inter_mem (inter_mem hs ht) (hc (inter_mem hN hN'))) hK, fun y hy z hz ↦ ?_⟩
  have h1 := hC y hy.1.1.1 z hz.1.1.1 _ hy.1.2.1
  have h2 := (hz.2).dist_le_mul _ hy.1.2.2 _ hz.1.2.2
  have h3 := hL.dist_le_mul _ hy.1.1.2 _ hz.1.1.2
  rw [dist_eq_norm, dist_eq_norm] at h2 h3
  have h4 : ‖H z (f y) - H z (f z)‖ ≤ K * L * ‖y - z‖ := h2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 K.2)
  have h5 : ‖H y (f y) - H z (f z)‖ ≤ ‖H y (f y) - H z (f y)‖ + ‖H z (f y) - H z (f z)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h6 := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_max_left _ ((K : ℝ) * L))) (hω.nonneg (norm_nonneg (y - z)))
  have h7 := mul_le_mul_of_nonneg_right (le_max_right |C| ((K : ℝ) * L)) (norm_nonneg (y - z))
  rw [mul_add]
  linarith

end Maps

/-! ### Metrics -/

/-- **The coefficients of the metric have near each point a modulus which satisfies Osgood's condition**, in the preferred chart at the point and in all directions. In dimension two it is
`Metric.IsLocallyOsgood`. -/
def Metric.LocallyOsgood {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) : Prop :=
  ∀ x₀ : M, OsgoodAt (g.coord x₀) (chartAt E x₀ x₀)

end Lorentz
