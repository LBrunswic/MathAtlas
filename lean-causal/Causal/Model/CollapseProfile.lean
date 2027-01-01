import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Instances.CantorSet

/-!
# A speed on the line, and the time to go from one level to another

Tools, in one real variable, for `Causal.Model.CollapseLower` and `Causal.Model.CollapseUpper`. No causality here. No paper label is certified.

`f ≥ 0` is a continuous speed on the line of the `u`. It may vanish, so `u' = f(u)` may have several solutions. A *light profile*
(`LightProfile f φ`) is one of them, `u = φ(w)`, which is an increasing homeomorphism of `ℝ`, and which is at a zero of `f` only for a set of times `w`
of Lebesgue measure zero. Example: `f(u) = 2√|u|`, `φ(w) = w|w|`. Then `φ⁻¹(u)` is the time of the level `u`.

## What is proved

* `delay f l u`, the integral of `1 / (f + l)` from `0` to `u`: the time of the level `u` for the speed `f + l`, `l > 0`. It is `C¹`, also where `f = 0`.
* **`LightProfile.tendsto_delay_sub`**: as `l` tends to `0`, the delay from the level `φ(a)` to the level `φ(b)` tends to `b - a`. So a monotonicity
  which holds for the `C¹` functions `delay f l` passes to `φ⁻¹`, and no crossing of a zero of `f` has to be studied.
* `LightProfile.exists_delay_eq`: each duration between the delay for `f + 1` and the delay for `f` is the delay for a speed `f + l`, `0 ≤ l ≤ 1`.
* `LightProfile.gap_strictMono`, `LightProfile.gap_surjective`: `u ↦ φ⁻¹(u) - delay f 1 u` is a coordinate of the line, if `f` is bounded.
* **`exists_lightProfile`**: every closed set `Z ⊂ ℝ` of measure zero is the set of the times at which some light profile is at a zero of `f`. By hand:
  `φ(w)` is the integral of a continuous function which vanishes on `Z` only, multiplied by a factor which makes `φ` onto.
* `volume_cantorSet`: the Cantor set has measure zero.

## Hypothesis checklist

| by hand | here |
|---|---|
| `f` continuous, `f ≥ 0` | ✓ |
| `φ' = f ∘ φ`, `φ` increasing and onto | ✓ |
| the zeros of `f ∘ φ` have measure zero | ✓ `null`; used in `continuousOn_integral` and `integral_zero` only |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped Interval Pointwise

noncomputable section

namespace Causal.Collapse

/-- **A light profile**: `f ≥ 0` is a continuous speed on the line, and `φ` is an increasing homeomorphism of `ℝ` with `φ' = f ∘ φ`, which meets the
zeros of `f` at a set of times of measure zero. -/
structure LightProfile (f : ℝ → ℝ) (φ : ℝ ≃ₜ ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ u, 0 ≤ f u
  mono : StrictMono φ
  deriv : ∀ w, HasDerivAt φ (f (φ w)) w
  null : volume {w | f (φ w) = 0} = 0

/-- `∫₀ᵘ ds / (f(s) + l)`: the time to go from `0` to `u` with the speed `f + l`. -/
def delay (f : ℝ → ℝ) (l u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, (f s + l)⁻¹

section Delay

variable {f : ℝ → ℝ} {l : ℝ}

theorem continuous_speed_inv (hf : Continuous f) (h0 : ∀ u, 0 ≤ f u) (hl : 0 < l) : Continuous fun s => (f s + l)⁻¹ :=
  (hf.add continuous_const).inv₀ fun s => ne_of_gt (show 0 < f s + l by linarith [h0 s])

theorem hasDerivAt_delay (hf : Continuous f) (h0 : ∀ u, 0 ≤ f u) (hl : 0 < l) (u : ℝ) : HasDerivAt (delay f l) (f u + l)⁻¹ u :=
  ((continuous_speed_inv hf h0 hl).integral_hasStrictDerivAt 0 u).hasDerivAt

theorem contDiff_delay (hf : Continuous f) (h0 : ∀ u, 0 ≤ f u) (hl : 0 < l) : ContDiff ℝ 1 (delay f l) :=
  contDiff_one_iff_deriv.2 ⟨fun u => (hasDerivAt_delay hf h0 hl u).differentiableAt, by
    rw [show deriv (delay f l) = fun s => (f s + l)⁻¹ from funext fun u => (hasDerivAt_delay hf h0 hl u).deriv]
    exact continuous_speed_inv hf h0 hl⟩

theorem strictMono_delay (hf : Continuous f) (h0 : ∀ u, 0 ≤ f u) (hl : 0 < l) : StrictMono (delay f l) :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_delay hf h0 hl u).deriv]; have := h0 u; positivity

/-- The slower the speed, the longer the delay. -/
theorem delay_sub_antitone (hf : Continuous f) (h0 : ∀ u, 0 ≤ f u) (hl : 0 < l) {l' : ℝ} (hl' : l ≤ l') {u v : ℝ} (huv : u ≤ v) :
    delay f l' v - delay f l' u ≤ delay f l v - delay f l u := by
  have hm : Monotone fun u => delay f l u - delay f l' u := by
    refine monotone_of_deriv_nonneg (fun u => ((hasDerivAt_delay hf h0 hl u).sub (hasDerivAt_delay hf h0 (hl.trans_le hl') u)).differentiableAt)
      fun u => ?_
    have h1 := (hasDerivAt_delay hf h0 hl u).sub (hasDerivAt_delay hf h0 (hl.trans_le hl') u)
    have h2 : deriv (fun u => delay f l u - delay f l' u) u = (f u + l)⁻¹ - (f u + l')⁻¹ := h1.deriv
    rw [h2, sub_nonneg]
    have := h0 u
    exact inv_anti₀ (by positivity) (by linarith)
  have := hm huv
  simp only at this
  linarith

end Delay

namespace LightProfile

variable {f : ℝ → ℝ} {φ : ℝ ≃ₜ ℝ} (h : LightProfile f φ) {l a b : ℝ}
include h

theorem symm_mono : StrictMono φ.symm := fun u v huv => by
  by_contra hc
  have := h.mono.monotone (not_lt.1 hc)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at this
  exact absurd huv (not_lt.2 this)

/-- The delay between `φ(a)` and `φ(b)`, as an integral over the times of `φ`. -/
theorem delay_sub_eq (hl : 0 < l) (a b : ℝ) :
    delay f l (φ b) - delay f l (φ a) = ∫ w in a..b, (f (φ w) + l)⁻¹ * f (φ w) := by
  have hc := continuous_speed_inv h.cont h.nonneg hl
  rw [delay, delay, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  exact (intervalIntegral.integral_comp_mul_deriv (g := fun s => (f s + l)⁻¹) (fun w _ => h.deriv w)
    (h.cont.comp φ.continuous).continuousOn hc).symm

/-- Along `φ` one goes at least as fast. -/
theorem delay_sub_le (hl : 0 < l) (hab : a ≤ b) : delay f l (φ b) - delay f l (φ a) ≤ b - a := by
  rw [h.delay_sub_eq hl]
  have hc : Continuous fun w => (f (φ w) + l)⁻¹ * f (φ w) :=
    ((continuous_speed_inv h.cont h.nonneg hl).comp φ.continuous).mul (h.cont.comp φ.continuous)
  have := intervalIntegral.integral_mono_on (μ := volume) hab (hc.intervalIntegrable a b) (g := fun _ => (1 : ℝ)) (continuous_const.intervalIntegrable a b)
    fun w _ => by
      have := h.nonneg (φ w)
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
  simpa using this

/-- Along `φ` one goes strictly faster. -/
theorem delay_sub_lt (hl : 0 < l) (hab : a < b) : delay f l (φ b) - delay f l (φ a) < b - a := by
  have hl2 : 0 < l / 2 := half_pos hl
  have hm : StrictMono fun u => delay f (l / 2) u - delay f l u := by
    refine strictMono_of_deriv_pos fun u => ?_
    have h1 : _root_.deriv (fun u => delay f (l / 2) u - delay f l u) u = (f u + l / 2)⁻¹ - (f u + l)⁻¹ :=
      ((hasDerivAt_delay h.cont h.nonneg hl2 u).sub (hasDerivAt_delay h.cont h.nonneg hl u)).deriv
    rw [h1, sub_pos]
    have := h.nonneg u
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have h1 := hm (h.mono hab)
  simp only at h1
  linarith [h.delay_sub_le hl2 hab.le]

/-- The difference between the time `φ⁻¹(u)` and the delay for `f + 1` is a coordinate of the line, if `f` is bounded. -/
theorem gap_strictMono : StrictMono fun u => φ.symm u - delay f 1 u := fun u v huv => by
  have := h.delay_sub_lt one_pos (h.symm_mono huv)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at this
  simp only; linarith

theorem gap_continuous : Continuous fun u => φ.symm u - delay f 1 u :=
  φ.symm.continuous.sub (contDiff_delay h.cont h.nonneg one_pos).continuous

theorem gap_surjective {B : ℝ} (hB : ∀ u, f u ≤ B) : Function.Surjective fun u => φ.symm u - delay f 1 u := by
  have hB0 : 0 ≤ B := (h.nonneg 0).trans (hB 0)
  set c : ℝ := (1 / 2) * ((B + 1) * (B + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hm : Monotone fun u => delay f (1 / 2) u - delay f 1 u - c * u := by
    have hd : ∀ u, HasDerivAt (fun u => delay f (1 / 2) u - delay f 1 u - c * u) ((f u + 1 / 2)⁻¹ - (f u + 1)⁻¹ - c * 1) u := fun u =>
      ((hasDerivAt_delay h.cont h.nonneg (by norm_num) u).sub (hasDerivAt_delay h.cont h.nonneg one_pos u)).sub ((hasDerivAt_id u).const_mul c)
    refine monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt) fun u => ?_
    rw [(hd u).deriv, mul_one, sub_nonneg]
    have h1 := h.nonneg u
    have h2 := hB u
    have h3 : (f u + 1 / 2)⁻¹ - (f u + 1)⁻¹ = (1 / 2) * ((f u + 1 / 2) * (f u + 1))⁻¹ := by
      have : f u + 1 / 2 ≠ 0 := by positivity
      have : f u + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [h3, hc]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)))
      (by norm_num)
  have key : ∀ u v, u ≤ v → c * (v - u) ≤ (φ.symm v - delay f 1 v) - (φ.symm u - delay f 1 u) := fun u v huv => by
    have h1 := hm huv
    have h2 := h.delay_sub_le (l := 1 / 2) (by norm_num) (h.symm_mono.monotone huv)
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at h2
    simp only at h1
    linarith
  refine h.gap_continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (φ.symm 0 - delay f 1 0) (tendsto_id.const_mul_atTop hc0))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have := key 0 u hu
    simp only [id]; linarith
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right atBot (φ.symm 0 - delay f 1 0) (tendsto_id.const_mul_atBot hc0))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with u hu
    have := key u 0 hu
    simp only [id]; linarith

/-- **The delays from `φ(a)` to `φ(b)` for the speeds `f + l` are continuous in `l ≥ 0`**, with the value `b - a` at `l = 0`. This is where the zeros of
`f` must be met at a set of times of measure zero. -/
theorem continuousOn_integral (a b : ℝ) : ContinuousOn (fun l : ℝ => ∫ w in a..b, (f (φ w) + l)⁻¹ * f (φ w)) (Ici 0) := by
  intro l hl
  have hl : 0 ≤ l := hl
  have hfφ := h.cont.comp φ.continuous
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => 1) ?_ ?_ (by simp) ?_
  · refine Eventually.of_forall fun l => ?_
    exact (((hfφ.measurable.add_const l).inv).mul hfφ.measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with l hl
    have hl : 0 ≤ l := hl
    refine Eventually.of_forall fun w _ => ?_
    have h1 := h.nonneg (φ w)
    rw [Real.norm_of_nonneg (by positivity)]
    rcases (add_nonneg h1 hl).eq_or_lt with e | hp
    · have e : f (φ w) + l = 0 := e.symm
      simp [e]
    · rw [inv_mul_le_iff₀ hp]; linarith
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.null] with w hw _
    have h1 : 0 < f (φ w) := lt_of_le_of_ne (h.nonneg _) fun e => hw e.symm
    exact ((continuousWithinAt_const.add continuousWithinAt_id).inv₀ (ne_of_gt (show 0 < f (φ w) + l by linarith))).mul continuousWithinAt_const

theorem integral_zero (a b : ℝ) : ∫ w in a..b, (f (φ w) + 0)⁻¹ * f (φ w) = b - a := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ))]
  · simp
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.null] with w hw _
    rw [add_zero, inv_mul_cancel₀ hw]

/-- As `l` tends to `0`, the delay from `φ(a)` to `φ(b)` tends to `b - a`. -/
theorem tendsto_delay_sub (a b : ℝ) : Tendsto (fun l => delay f l (φ b) - delay f l (φ a)) (𝓝[>] 0) (𝓝 (b - a)) := by
  have h1 := ((h.continuousOn_integral a b) 0 (mem_Ici.2 le_rfl)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [h.integral_zero] at h1
  exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with l hl using (h.delay_sub_eq hl a b).symm)

/-- **Each duration between the delay for `f + 1` and the delay for `f` is the delay for a speed `f + l`, `0 ≤ l ≤ 1`.** -/
theorem exists_delay_eq {X : ℝ} (h1 : delay f 1 (φ b) - delay f 1 (φ a) ≤ X) (h2 : X ≤ b - a) :
    X = b - a ∨ ∃ l, 0 < l ∧ l ≤ 1 ∧ X = delay f l (φ b) - delay f l (φ a) := by
  have hc := (h.continuousOn_integral a b).mono (Icc_subset_Ici_self (a := (1 : ℝ)) (b := 0))
  have := intermediate_value_Icc' zero_le_one hc (show X ∈ Icc _ _ from
    ⟨by rw [← h.delay_sub_eq one_pos]; exact h1, by rw [h.integral_zero]; exact h2⟩)
  obtain ⟨l, hl, hX⟩ := this
  simp only at hX
  rcases hl.1.eq_or_lt with e | hp
  · rw [← e, h.integral_zero] at hX; exact Or.inl hX.symm
  · exact Or.inr ⟨l, hp, hl.2, by rw [h.delay_sub_eq hp, hX]⟩

end LightProfile

/-! ## Every closed set of measure zero is the set of the stops of a profile -/

private theorem integral_pos_of_zeros {d : ℝ → ℝ} (hd : Continuous d) (h0 : ∀ w, 0 ≤ d w) (hz : volume {w | d w = 0} = 0) {a b : ℝ}
    (hab : a < b) : 0 < ∫ w in a..b, d w := by
  refine intervalIntegral.integral_pos hab hd.continuousOn (fun w _ => h0 w) ?_
  by_contra hc
  push Not at hc
  have h1 : Icc a b ⊆ {w | d w = 0} := fun w hw => le_antisymm (hc w hw) (h0 w)
  have h2 := measure_mono_null h1 hz
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h2
  linarith

/-- **Every closed set of Lebesgue measure zero is the set of the times at which a light profile stops.** -/
theorem exists_lightProfile {Z : Set ℝ} (hZ : IsClosed Z) (hnull : volume Z = 0) :
    ∃ f φ, LightProfile f φ ∧ ∀ w, f (φ w) = 0 ↔ w ∈ Z := by
  -- a continuous function which vanishes on `Z` only
  obtain ⟨d, hd, hd0, hdZ⟩ : ∃ d : ℝ → ℝ, Continuous d ∧ (∀ w, 0 ≤ d w) ∧ ∀ w, d w = 0 ↔ w ∈ Z := by
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun _ => by simp⟩
    · exact ⟨fun w => Metric.infDist w Z, Metric.continuous_infDist_pt Z, fun _ => Metric.infDist_nonneg, fun w =>
        ⟨fun h => hZ.closure_eq ▸ (Metric.mem_closure_iff_infDist_zero hne).2 h, fun h => Metric.infDist_zero_of_mem h⟩⟩
  have hzd : {w | d w = 0} = Z := by ext w; exact hdZ w
  have hpos : ∀ n : ℤ, 0 < ∫ w in (n : ℝ)..(n + 1), d w := fun n =>
    integral_pos_of_zeros hd hd0 (by rw [hzd]; exact hnull) (lt_add_one _)
  -- a large factor, so that each unit interval is crossed by at least one unit
  obtain ⟨k, hk⟩ := exists_continuous_forall_mem_convex_of_local_const (X := ℝ) (E := ℝ)
    (t := fun y => Ici (∫ w in (⌊y⌋ : ℝ)..(⌊y⌋ + 1), d w)⁻¹) (fun y => convex_Ici _) fun x => by
      refine ⟨max (∫ w in (⌊x⌋ : ℝ)..(⌊x⌋ + 1), d w)⁻¹ (∫ w in ((⌊x⌋ - 1 : ℤ) : ℝ)..((⌊x⌋ - 1 : ℤ) + 1), d w)⁻¹, ?_⟩
      filter_upwards [Ioo_mem_nhds (show ((⌊x⌋ - 1 : ℤ) : ℝ) < x by push_cast; linarith [Int.floor_le x]) (Int.lt_floor_add_one x)] with y hy
      have h1 : ⌊x⌋ - 1 ≤ ⌊y⌋ := Int.le_floor.2 hy.1.le
      have h2 : ⌊y⌋ < ⌊x⌋ + 1 := Int.floor_lt.2 (by push_cast; exact hy.2)
      rcases (by omega : ⌊y⌋ = ⌊x⌋ ∨ ⌊y⌋ = ⌊x⌋ - 1) with e | e
      · rw [e]; exact mem_Ici.2 (le_max_left _ _)
      · rw [e]; exact mem_Ici.2 (le_max_right _ _)
  have hk0 : ∀ y, 0 < k y := fun y => (inv_pos.2 (hpos ⌊y⌋)).trans_le (hk y)
  let g : ℝ → ℝ := fun w => d w * k w
  have hg : Continuous g := hd.mul k.continuous
  have hg0 : ∀ w, 0 ≤ g w := fun w => mul_nonneg (hd0 w) (hk0 w).le
  have hgZ : ∀ w, g w = 0 ↔ w ∈ Z := fun w => by rw [← hdZ w]; simp [g, (hk0 w).ne']
  have hzg : volume {w | g w = 0} = 0 := by rw [show {w | g w = 0} = Z from by ext w; exact hgZ w]; exact hnull
  let F : ℝ → ℝ := fun w => ∫ s in (0 : ℝ)..w, g s
  have hF : ∀ w, HasDerivAt F (g w) w := fun w => (hg.integral_hasStrictDerivAt 0 w).hasDerivAt
  have hsub : ∀ a b, F b - F a = ∫ w in a..b, g w := fun a b =>
    intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have hmono : StrictMono F := fun a b hab => sub_pos.1 (by rw [hsub]; exact integral_pos_of_zeros hg hg0 hzg hab)
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun w => (hF w).continuousAt
  have hone : ∀ n : ℤ, F n + 1 ≤ F (n + 1) := fun n => by
    have h1 : (∫ w in (n : ℝ)..(n + 1), d w * (∫ w in (n : ℝ)..(n + 1), d w)⁻¹) ≤ ∫ w in (n : ℝ)..(n + 1), g w := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) ((hd.mul continuous_const).intervalIntegrable _ _)
        (hg.intervalIntegrable _ _) fun w hw => mul_le_mul_of_nonneg_left ?_ (hd0 w)
      have e : ⌊w⌋ = n := Int.floor_eq_iff.2 ⟨hw.1.le, hw.2⟩
      have := hk w
      rw [e] at this
      exact this
    rw [intervalIntegral.integral_mul_const, mul_inv_cancel₀ (hpos n).ne', ← hsub] at h1
    linarith
  have hint : ∀ m n : ℤ, m ≤ n → (n : ℝ) - m ≤ F n - F m := fun m n hmn => by
    induction n, hmn using Int.leInduction with
    | base => simp
    | succ n _ ih => have := hone n; push_cast; linarith
  have hF0 : F 0 = 0 := by simp [F]
  have hsurj : Function.Surjective F := by
    refine hcont.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
      have h1 := hint 0 ⌊w⌋ (Int.floor_nonneg.2 hw)
      have h2 := hmono.monotone (Int.floor_le w)
      have h3 := Int.lt_floor_add_one w
      simp only [Int.cast_zero, hF0] at h1
      simp only [id]; linarith
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right atBot (1 : ℝ) tendsto_id)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with w hw
      have h1 := hint ⌈w⌉ 0 (Int.ceil_le.2 (by simpa using hw))
      have h2 := hmono.monotone (Int.le_ceil w)
      have h3 := Int.ceil_lt_add_one w
      simp only [Int.cast_zero, hF0] at h1
      simp only [id]; linarith
  let φ : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective F hsurj).toHomeomorph
  have hφ : ∀ w, φ w = F w := fun _ => rfl
  have e : ∀ w, g (φ.symm (φ w)) = g w := fun w => by rw [φ.symm_apply_apply]
  refine ⟨fun u => g (φ.symm u), φ, ⟨hg.comp φ.symm.continuous, fun u => hg0 _, hmono, fun w => ?_, ?_⟩, fun w => ?_⟩
  · simp only [e]; exact hF w
  · simp only [e]; exact hzg
  · simp only [e]; exact hgZ w

/-- The Cantor set has measure zero. -/
theorem volume_cantorSet : volume cantorSet = 0 := by
  have h1 : volume cantorSet ≤ ENNReal.ofReal (2 / 3) * volume cantorSet := by
    have e1 : (fun x : ℝ => x / 3) '' cantorSet = (1 / 3 : ℝ) • cantorSet := by
      rw [← image_smul]; exact image_congr fun x _ => by rw [smul_eq_mul]; ring
    have e2 : (fun x : ℝ => (2 + x) / 3) '' cantorSet = (fun x => 2 / 3 + x) '' ((1 / 3 : ℝ) • cantorSet) := by
      rw [← image_smul, image_image]; exact image_congr fun x _ => by rw [smul_eq_mul]; ring
    have e3 : volume ((1 / 3 : ℝ) • cantorSet) = ENNReal.ofReal (1 / 3) * volume cantorSet := by
      rw [Measure.addHaar_smul]; norm_num
    conv_lhs => rw [cantorSet_eq_union_halves]
    refine (measure_union_le _ _).trans ?_
    rw [e1, e2, image_add_left, measure_preimage_add, e3, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have h2 : volume cantorSet ≠ ⊤ := isCompact_cantorSet.measure_lt_top.ne
  by_contra h0
  have h3 : ENNReal.ofReal (2 / 3) * volume cantorSet < 1 * volume cantorSet :=
    (ENNReal.mul_lt_mul_iff_left h0 h2).2 (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num))
  rw [one_mul] at h3
  exact absurd h1 (not_le.2 h3)

end Causal.Collapse
