import Lorentz.ExteriorInextendible.Theorem
import Lorentz.ExteriorInextendible.Eddington

/-!
# Instances of Theorem 4.10, and why it asks `v^* → ∞`

Programme target T-loc-schw-exterior-inextendible (`programme/roadmap.toml`; layer 3, model `schwarzschild`). No label is marked: instances of `schwthm:Exterior` (Sbierski, arXiv
1507.00601, Theorem 4.10, `InexSchwarzschild2.tex:785–788`), for every `d ≥ 3`, `m > 0` and every angle `θ`. The extension is `eddMap` (`Eddington`), smooth, through the future horizon.

* **`slopeCurve_not_extends`**: the curves `t = -1/s`, `r^* = κ t` over `[-1, 0)`, `-1 < κ < 1`. They are future-directed timelike and `v^* = (1 + κ) t → ∞`. For `κ < 0`, `r → r₊`; for
  `κ > 0`, `r → ∞`; `κ = 0` is an observer at rest. By Theorem 4.10 their images by `eddMap` do not extend as timelike curves.
* **`eddMap_extends`**: the hypothesis `v^* → ∞` cannot be left out: the curve `v^* = s`, `r = r₊ - s` over `[-1, 0)` is timelike in `M_ext`, `v^* → 0` along it, and its image by `eddMap`
  extends to `[-1, 0]` as a timelike curve, whose end is on `r = r₊`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| an extension; a timelike curve with `v^* → ∞` | proved of the examples |

## SCOPE (disclosed)

* The curves are of fixed angle. The extension is not the maximal one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {c κ : ℝ}

theorem nontrivial_Ico_neg_one : (Ico (-1 : ℝ) 0).Nontrivial := ⟨-1, by simp, -1 / 2, by norm_num, by norm_num⟩

variable (d m) in
/-- The curve `t = -1/s`, `r^* = κ t` of angle `θ`; `r^*` vanishes at `r₊ + 1`. -/
def slopeCurve (κ : ℝ) (θ : Sph d) (s : ℝ) : Exterior d m := (⟨(-s⁻¹, radius d m (κ * -s⁻¹)), lt_radius _⟩, θ)

/-- For `|κ| < 1` it is a future-directed timelike curve over `[-1, 0)`. -/
theorem slopeCurve_isFutureDirectedCurve (h1 : -1 < κ) (h2 : κ < 1) (θ : Sph d) : (extTime d m).IsFutureDirectedCurve ∞ (Ico (-1) 0) (slopeCurve d m κ θ) := by
  have hα : ∀ s ∈ Ico (-1 : ℝ) 0, HasDerivAt (fun s : ℝ ↦ -s⁻¹) ((s ^ 2)⁻¹) s := fun s hs ↦ by simpa using (hasDerivAt_inv hs.2.ne).fun_neg
  have hc : ContDiffOn ℝ ∞ (fun s : ℝ ↦ -s⁻¹) (Ico (-1) 0) := (contDiffOn_id.inv fun s hs ↦ hs.2.ne).neg
  refine ext_isFutureDirectedCurve_of_hasDerivAt (α' := fun s ↦ (s ^ 2)⁻¹) (ρ' := fun s ↦ D d m (radius d m (κ * -s⁻¹)) * (κ * (s ^ 2)⁻¹)) (by simp) ordConnected_Ico nontrivial_Ico_neg_one θ
    (fun _ ↦ lt_radius _) hc (contDiff_radius.comp_contDiffOn (contDiffOn_const.mul hc)) hα
    (fun s hs ↦ HasDerivAt.comp (h₂ := radius d m) s (hasDerivAt_radius _) ((hα s hs).const_mul κ)) (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have := hs.2.ne; positivity
  · have := hs.2.ne
    have hD := D_radius_pos (d := d) (m := m) (κ * -s⁻¹)
    generalize D d m (radius d m (κ * -s⁻¹)) = D' at hD
    have h3 : D'⁻¹ * (D' * (κ * (s ^ 2)⁻¹)) ^ 2 = κ ^ 2 * (D' * (s ^ 2)⁻¹ ^ 2) := by field_simp
    rw [h3]
    exact mul_lt_of_lt_one_left (by positivity) (by nlinarith)

theorem tendsto_neg_inv : Tendsto (fun s : ℝ ↦ -s⁻¹) (𝓝[<] 0) atTop := tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero

theorem slopeCurve_vStar (h1 : -1 < κ) (θ : Sph d) : Tendsto (fun s ↦ vStar d m (rPlus d m + 1) (slopeCurve d m κ θ s).1.1) (𝓝[<] 0) atTop := by
  refine (tendsto_neg_inv.const_mul_atTop (by linarith : 0 < 1 + κ)).congr fun s ↦ ?_
  have h2 : tort d m (radius d m (κ * -s⁻¹)) = κ * -s⁻¹ := tort_radius _
  change (1 + κ) * -s⁻¹ = -s⁻¹ + tort d m (radius d m (κ * -s⁻¹))
  rw [h2]; ring

/-- **Instances of Theorem 4.10.** For `-1 < κ < 1` the curve `t = -1/s`, `r^* = κ t` over `[-1, 0)` is timelike and `v^* → ∞` along it; `r → r₊` if `κ < 0`, `r → ∞` if `κ > 0`; its image in the
smooth extension `eddMap` of `M_ext` does not extend to `[-1, 0]` as a timelike curve. -/
theorem slopeCurve_not_extends (h1 : -1 < κ) (h2 : κ < 1) (θ : Sph d) (hc : 0 ≤ c) :
    (extMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) (slopeCurve d m κ θ) ∧ Tendsto (fun s ↦ vStar d m (rPlus d m + 1) (slopeCurve d m κ θ s).1.1) (𝓝[<] 0) atTop ∧
      (κ < 0 → Tendsto (fun s ↦ (slopeCurve d m κ θ s).1.1.2) (𝓝[<] 0) (𝓝 (rPlus d m))) ∧ (0 < κ → Tendsto (fun s ↦ (slopeCurve d m κ θ s).1.1.2) (𝓝[<] 0) atTop) ∧
        (extTime d m).IsCkExtension (eddMetric d m) 0 (eddMap d m c) ∧
          ¬ ∃ γ' : ℝ → Eddington d, (eddMetric d m).IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ eddMap d m c (slopeCurve d m κ θ s)) (Ico (-1) 0) := by
  have h3 := (slopeCurve_isFutureDirectedCurve (m := m) h1 h2 θ).1
  exact ⟨h3, slopeCurve_vStar h1 θ, fun hκ ↦ tendsto_radius_atBot.comp (tendsto_neg_inv.const_mul_atTop_of_neg hκ),
    fun hκ ↦ tendsto_radius_atTop.comp (tendsto_neg_inv.const_mul_atTop hκ), eddMap_isCkExtension hc 0,
    exterior_not_extends (eddMap_isCkExtension hc 0) (by linarith [rPlus_pos (d := d) (m := m)]) h3 (slopeCurve_vStar h1 θ)⟩

/-! ### Without `v^* → ∞` -/

variable (d m) in
/-- The radius `r₊ - s`, for `s < 0`. -/
def crossRadius (s : ℝ) : ℝ := rPlus d m + if s < 0 then -s else 1

omit hd hm in
theorem lt_crossRadius (s : ℝ) : rPlus d m < crossRadius d m s := by
  unfold crossRadius
  split_ifs <;> linarith

variable (d m) in
/-- The curve `v = s`, `r = r₊ - s` of angle `θ`, read in `M_ext` for `s < 0`. -/
def crossCurve (c : ℝ) (θ : Sph d) (s : ℝ) : Exterior d m := (⟨(s - rStar d m c (crossRadius d m s), crossRadius d m s), lt_crossRadius s⟩, θ)

/-- The curve `v = s`, `r = r₊ - s` over `[-1, 0]` in the extension; it is on `r = r₊` at `s = 0`. -/
theorem crossing_isPiecewiseTimelikeCurve (θ : Sph d) {γ : ℝ → Eddington d} (hγ : ∀ s ∈ Icc (-1 : ℝ) 0, (γ s).1.1 = (s, rPlus d m - s) ∧ (γ s).2 = θ) :
    (eddMetric d m).IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ := by
  have hu : UniqueDiffOn ℝ (Icc (-1 : ℝ) 0) := uniqueDiffOn_Icc (by norm_num)
  have h1 : ContDiffOn ℝ ∞ (fun s ↦ (γ s).1.1.1) (Icc (-1) 0) := contDiffOn_id.congr fun s hs ↦ congrArg Prod.fst (hγ s hs).1
  have h2 : ContDiffOn ℝ ∞ (fun s ↦ (γ s).1.1.2) (Icc (-1) 0) := (contDiffOn_const.sub contDiffOn_id).congr fun s hs ↦ congrArg Prod.snd (hγ s hs).1
  have h3 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (d - 1)) ∞ (fun s ↦ (γ s).2) (Icc (-1) 0) := contMDiffOn_const.congr fun s hs ↦ (hγ s hs).2
  have hcd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Model d) ∞ γ (Icc (-1) 0) := contMDiffOn_curve_iff.2 ⟨h1, h2, h3⟩
  have hdiff := fun s hs ↦ (hcd s hs).mdifferentiableWithinAt (by simp)
  have hpos := rPlus_pos (d := d) (m := m)
  have hvel : ∀ s ∈ Icc (-1 : ℝ) 0, (eddMetric d m).IsTimelike (Metric.velocityOn (E := Model d) γ (Icc (-1) 0) s) := fun s hs ↦ by
    have a1 := velocityOn_curve (hdiff s hs) (hu s hs)
    have a2 : derivWithin (fun s ↦ (γ s).1.1.1) (Icc (-1) 0) s = 1 :=
      ((hasDerivWithinAt_id s _).congr (f₁ := fun s ↦ (γ s).1.1.1) (fun t ht ↦ congrArg Prod.fst (hγ t ht).1) (congrArg Prod.fst (hγ s hs).1)).derivWithin (hu s hs)
    have a3 : derivWithin (fun s ↦ (γ s).1.1.2) (Icc (-1) 0) s = -1 :=
      (((hasDerivAt_id s).const_sub (rPlus d m)).hasDerivWithinAt.congr (f₁ := fun s ↦ (γ s).1.1.2) (fun t ht ↦ congrArg Prod.snd (hγ t ht).1) (congrArg Prod.snd (hγ s hs).1)).derivWithin
        (hu s hs)
    have a4 : (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (γ s).2) (Icc (-1) 0) s : EuclideanSpace ℝ (Fin (d - 1))) = 0 := by
      refine (Metric.velocityOn_congr (E := EuclideanSpace ℝ (Fin (d - 1))) (c := fun _ : ℝ ↦ θ) (fun s hs ↦ (hγ s hs).2) hs).trans ?_
      unfold Metric.velocityOn
      rw [mfderivWithin_const]; rfl
    rw [a2, a3, a4] at a1
    refine (iff_of_eq (congrArg (fun v : Model d ↦ (eddMetric d m).form (γ s) v v < 0) a1)).2 ?_
    rw [eddMetric_form]
    have hr : rPlus d m ≤ (γ s).1.1.2 := by rw [(hγ s hs).1]; change rPlus d m ≤ rPlus d m - s; linarith [hs.2]
    have hD : 0 ≤ D d m (γ s).1.1.2 := by
      rcases hr.eq_or_lt with h | h
      · rw [← h, D_rPlus]
      · exact (D_pos h).le
    have h0 : sphForm d (γ s).2 0 0 = 0 := by rw [map_zero]
    change -(D d m (γ s).1.1.2 * (1 * 1)) + (1 * -1 + -1 * 1) + (γ s).1.1.2 ^ 2 * sphForm d (γ s).2 0 0 < 0
    rw [h0]
    linarith
  refine ⟨ordConnected_Icc, ⟨-1, by simp, 0, by simp, by norm_num⟩, (isPiecewiseContMDiff_Icc_iff (by norm_num)).2 ⟨1, fun k ↦ (k : ℝ) - 1, by simp, by simp, fun k hk ↦ ?_⟩, fun s hs _ ↦ hvel s hs,
    fun s hs hl hr hne ↦ ?_⟩
  · obtain rfl : k = 0 := by omega
    norm_num
    exact hcd
  · -- no corner: both one-sided derivatives are the derivative
    obtain ⟨x, hx, hxs⟩ := hl
    obtain ⟨y, hy, hys⟩ := hr
    have e1 : Icc (-1 : ℝ) 0 ∩ Iic s = Icc (-1) s := Set.ext fun z ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    have e2 : Icc (-1 : ℝ) 0 ∩ Ici s = Icc s 0 := Set.ext fun z ↦ ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩
    refine absurd ?_ hne
    exact (Metric.velocityOn_subset (E := Model d) inter_subset_left (hdiff s hs) (e1 ▸ uniqueDiffOn_Icc (hx.1.trans_lt hxs) s (right_mem_Icc.2 hs.1))).trans
      (Metric.velocityOn_subset (E := Model d) inter_subset_left (hdiff s hs) (e2 ▸ uniqueDiffOn_Icc (lt_of_lt_of_le hys hy.2) s (left_mem_Icc.2 hs.2))).symm

/-- **Theorem 4.10 without `v^* → ∞` is false.** The curve `v^* = s`, `r = r₊ - s` over `[-1, 0)` is a timelike curve of `M_ext`, and `v^* → 0` along it. Its image in the smooth extension `eddMap`
extends to `[-1, 0]` as a timelike curve. -/
theorem eddMap_extends (hc : 0 ≤ c) (θ : Sph d) : (extTime d m).IsCkExtension (eddMetric d m) 0 (eddMap d m c) ∧
    (extMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) (crossCurve d m c θ) ∧ (∀ s, vStar d m c (crossCurve d m c θ s).1.1 = s) ∧
      ∃ γ' : ℝ → Eddington d, (eddMetric d m).IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ eddMap d m c (crossCurve d m c θ s)) (Ico (-1) 0) := by
  have hv : ∀ s, vStar d m c (crossCurve d m c θ s).1.1 = s := fun s ↦ sub_add_cancel _ _
  have hρ : ∀ s < 0, crossRadius d m s = rPlus d m - s := fun s hs ↦ by rw [crossRadius, if_pos hs]; ring
  have hc1 : ContDiffOn ℝ ∞ (crossRadius d m) (Ico (-1) 0) := (contDiffOn_const.sub contDiffOn_id).congr fun s hs ↦ hρ s hs.2
  have hd1 : ∀ s ∈ Ico (-1 : ℝ) 0, HasDerivAt (crossRadius d m) (-1) s := fun s hs ↦
    ((hasDerivAt_id s).const_sub (rPlus d m)).congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds hs.2] with u hu using hρ u hu)
  refine ⟨eddMap_isCkExtension hc 0, ?_, hv, fun s ↦ (⟨(s, max (rPlus d m - s) (rPlus d m / 2)), lt_max_of_lt_right (half_pos rPlus_pos)⟩, θ), crossing_isPiecewiseTimelikeCurve θ fun s hs ↦ ⟨?_, rfl⟩, fun s hs ↦ ?_⟩
  · refine (ext_isFutureDirectedCurve_of_hasDerivAt (α' := fun s ↦ 1 - (D d m (crossRadius d m s))⁻¹ * -1) (ρ' := fun _ ↦ -1) (by simp) ordConnected_Ico nontrivial_Ico_neg_one θ lt_crossRadius
      (contDiffOn_id.sub ((contDiffOn_rStar hc).comp hc1 fun s _ ↦ ⟨rPlus_pos.trans (lt_crossRadius s), (lt_crossRadius s).ne'⟩)) hc1 (fun s hs ↦ ?_) hd1 (fun s _ ↦ ?_) fun s _ ↦ ?_).1
    · exact (hasDerivAt_id s).sub (HasDerivAt.comp (h₂ := rStar d m c) s (hasDerivAt_rStar hc (rPlus_pos.trans (lt_crossRadius s)) (lt_crossRadius s).ne') (hd1 s hs))
    · have := inv_pos.2 (D_pos (lt_crossRadius (d := d) (m := m) s)); linarith
    · have hD := D_pos (lt_crossRadius (d := d) (m := m) s)
      generalize D d m (crossRadius d m s) = D' at hD
      have h1 : D' * (1 - D'⁻¹ * -1) ^ 2 = D' + 2 + D'⁻¹ := by field_simp; ring
      rw [h1]; linarith
  · have := rPlus_pos (d := d) (m := m)
    exact congrArg (Prod.mk s) (max_eq_left (by linarith [hs.2]))
  · have := rPlus_pos (d := d) (m := m)
    refine Prod.ext (Subtype.ext (Prod.ext (hv s).symm ?_)) rfl
    change max (rPlus d m - s) (rPlus d m / 2) = crossRadius d m s
    rw [hρ s hs.2]
    exact max_eq_left (by linarith [hs.2])

end Schwarzschild

end Lorentz
