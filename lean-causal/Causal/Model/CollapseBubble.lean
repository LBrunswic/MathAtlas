import Causal.Model.CollapseLower
import Causal.Model.MarginBubble

/-!
# The bubble of Chruściel and Grant: only (A) fails

A model file. No paper label is certified. `Causal.bubblePair` is the pair of the cones `2√|u| dx ≤ du ≤ (2√|u| + 1) dx` on the plane of the `(x, u)`, the
root cut at `|u| = 1`. This module applies `Causal.Model.CollapseLower` to it.

## What is proved

* **`bubblePair_collapses`**: (A) fails, `≤` is larger than its open core; (B), (C) and (D) hold. So `≪` is exactly the opening of the core, on every open set.
* `bubblePair_core_isConstantCone`: the core is a constant quadrant, in continuous coordinates. Near the axis the time of the lower edge is
  `w(u) = ±√|u|` (`bubbleFlow_symm_of_abs_le`).
* `bubblePair_bubble`: for `0 < u ≤ x²`, `x ≤ 1`, the origin opens on `(x, u)`, and `(x, u)` does not open on the origin, is not in its chronological
  future, and is not in `K⁺(0)`. If `u < x²`, it is not in the future of the origin for the core.
* `bubblePair_K_bubble`: but `(1, ε²) ∈ K⁺((-1, -ε²))`, and not `(-1, -ε²) ≪ (1, ε²)`.
* **`bubblePair_openings_of_le`**: for `≤` itself, the opening to the future is neither the opening to the past nor `K⁻`.
* `bubblePair_sqrt_sub_le`, `bubblePair_bubble_notMem_Kplus`, `bubblePair_core_bubble`: three statements on the points near the origin.

## Hypothesis checklist

| the notes | here |
|---|---|
| a metric with a causal bubble (`ex:bubble`) | the cone pair `bubblePair`, which has the same mechanism |
| every open set `U` | ✓ for the collapses; the descriptions are on the whole plane |

## SCOPE (disclosed)

* That the cones `bubblePair` come from a continuous Lorentzian metric is said in `Causal.Model.ConeFieldLadder`, not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace MeasureTheory

noncomputable section

namespace Causal.Collapse

/-! ## 7. The bubble pair -/

section BubblePair

open MarginBubble TransportContinuous

/-- The speed `2|w|`, cut at `|w| = 1`. -/
private def rate (w : ℝ) : ℝ := 2 * min |w| 1

private theorem continuous_rate : Continuous rate := by unfold rate; fun_prop

private theorem rate_eq {w : ℝ} (hw : |w| ≤ 1) : rate w = 2 * √|signSq w| := by
  rw [rate, min_eq_left hw, signSq, abs_mul, abs_abs, Real.sqrt_mul_self (abs_nonneg w)]

private def flow (w : ℝ) : ℝ := ∫ s in (0 : ℝ)..w, rate s

private theorem hasDerivAt_flow (w : ℝ) : HasDerivAt flow (rate w) w := (continuous_rate.integral_hasStrictDerivAt 0 w).hasDerivAt

private theorem flow_sub (a b : ℝ) : flow b - flow a = ∫ s in a..b, rate s :=
  intervalIntegral.integral_interval_sub_left (continuous_rate.intervalIntegrable _ _) (continuous_rate.intervalIntegrable _ _)

private theorem flow_of_abs_le {w : ℝ} (hw : |w| ≤ 1) : flow w = signSq w := by
  have h1 : ∀ s ∈ uIcc 0 w, HasDerivAt signSq (rate s) s := fun s hs => by
    have h2 : |s| ≤ 1 := by
      rw [abs_le] at hw ⊢
      rcases mem_uIcc.1 hs with h | h <;> constructor <;> linarith [h.1, h.2]
    rw [rate_eq h2]
    simpa using hasDerivAt_signSq 0 s
  rw [flow, intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (continuous_rate.intervalIntegrable _ _)]
  simp [signSq]

private theorem flow_of_one_le {w : ℝ} (hw : 1 ≤ w) : flow w = 2 * w - 1 := by
  have h1 : flow w - flow 1 = 2 * (w - 1) := by
    rw [flow_sub, intervalIntegral.integral_congr (g := fun _ => (2 : ℝ)) fun s hs => ?_]
    · simp; ring
    · rw [uIcc_of_le hw] at hs
      simp only [rate]
      rw [min_eq_right (hs.1.trans (le_abs_self s)), mul_one]
  rw [flow_of_abs_le (w := 1) (by simp)] at h1
  simp only [signSq, abs_one, mul_one] at h1
  linarith

private theorem flow_of_le_neg_one {w : ℝ} (hw : w ≤ -1) : flow w = 2 * w + 1 := by
  have h1 : flow (-1) - flow w = 2 * (-1 - w) := by
    rw [flow_sub, intervalIntegral.integral_congr (g := fun _ => (2 : ℝ)) fun s hs => ?_]
    · simp; ring
    · rw [uIcc_of_le hw] at hs
      simp only [rate]
      rw [min_eq_right ((by linarith [hs.2] : 1 ≤ -s).trans (neg_le_abs s)), mul_one]
  rw [flow_of_abs_le (w := -1) (by simp)] at h1
  simp only [signSq, abs_neg, abs_one, mul_one] at h1
  linarith

private theorem slope_flow (w : ℝ) : bubbleSlope (flow w) = rate w := by
  rcases le_total |w| 1 with hw | hw
  · have h1 : |signSq w| ≤ 1 := by rw [signSq, abs_mul, abs_abs]; exact mul_le_one₀ hw (abs_nonneg _) hw
    rw [flow_of_abs_le hw, rate_eq hw, bubbleSlope_of_le h1]
  · have h1 : 1 ≤ |flow w| := by
      rcases le_abs.1 hw with h | h
      · rw [flow_of_one_le h, abs_of_nonneg (by linarith)]; linarith
      · rw [flow_of_le_neg_one (by linarith), abs_of_neg (by linarith)]; linarith
    rw [bubbleSlope, rate, min_eq_right h1, min_eq_right hw, Real.sqrt_one]

private theorem strictMono_flow : StrictMono flow := by
  have h1 : StrictMonoOn flow (Icc (-1) 1) := fun a ha b hb hab => by
    rw [flow_of_abs_le (abs_le.2 ha), flow_of_abs_le (abs_le.2 hb)]
    exact monotone_signSq.strictMono_of_injective (Function.LeftInverse.injective root_signSq) hab
  have h2 : StrictMonoOn flow (Ici 1) := fun a ha b hb hab => by rw [flow_of_one_le ha, flow_of_one_le hb]; linarith
  have h3 : StrictMonoOn flow (Iic (-1)) := fun a ha b hb hab => by rw [flow_of_le_neg_one ha, flow_of_le_neg_one hb]; linarith
  have h4 := h3.union h1 (isGreatest_Iic) (isLeast_Icc (by norm_num))
  rw [Iic_union_Icc_eq_Iic (by norm_num)] at h4
  exact strictMonoOn_univ.1 (by simpa using h4.union h2 isGreatest_Iic isLeast_Ici)

private theorem surjective_flow : Function.Surjective flow := by
  refine (continuous_iff_continuousAt.2 fun w => (hasDerivAt_flow w).continuousAt).surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
    rw [flow_of_one_le hw]; simp only [id]; linarith
  · refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right atBot 1 (tendsto_id.const_mul_atBot (two_pos : (0 : ℝ) < 2)))
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with w hw
    rw [flow_of_le_neg_one hw]; simp only [id]; linarith

/-- The light-like curve `u = φ(x)` of the lower edge of the bubble pair: `u = x|x|` for `|x| ≤ 1`, and then the slope is `2`. -/
def bubbleFlow : ℝ ≃ₜ ℝ := (strictMono_flow.orderIsoOfSurjective flow surjective_flow).toHomeomorph

private theorem bubbleFlow_apply (w : ℝ) : bubbleFlow w = flow w := rfl

theorem bubbleSlope_eq_zero_iff (u : ℝ) : bubbleSlope u = 0 ↔ u = 0 := by
  rw [bubbleSlope, mul_eq_zero, or_iff_right two_ne_zero, Real.sqrt_eq_zero (le_min (abs_nonneg _) zero_le_one)]
  constructor
  · intro h
    rcases min_choice |u| 1 with h1 | h1
    · rw [h1] at h; exact abs_eq_zero.1 h
    · rw [h1] at h; exact absurd h one_ne_zero
  · rintro rfl; simp

theorem bubble_profile : LightProfile bubbleSlope bubbleFlow where
  cont := continuous_bubbleSlope
  nonneg := bubbleSlope_nonneg
  mono := strictMono_flow
  deriv w := by rw [bubbleFlow_apply, slope_flow]; exact hasDerivAt_flow w
  null := by
    have : {w | bubbleSlope (bubbleFlow w) = 0} = {0} := by
      ext w
      rw [mem_setOf_eq, bubbleFlow_apply, slope_flow, rate, mul_eq_zero, or_iff_right two_ne_zero, mem_singleton_iff]
      constructor
      · intro h
        rcases min_choice |w| 1 with h1 | h1
        · rw [h1] at h; exact abs_eq_zero.1 h
        · rw [h1] at h; exact absurd h one_ne_zero
      · rintro rfl; simp
    rw [this]; simp

/-- Near the axis, the time of the lower edge is `w(u) = ±√|u|`. -/
theorem bubbleFlow_symm_of_abs_le {u : ℝ} (hu : |u| ≤ 1) : bubbleFlow.symm u = root u := by
  rw [Homeomorph.symm_apply_eq, bubbleFlow_apply, flow_of_abs_le, signSq_root]
  rcases le_total 0 u with h | h
  · rw [root_of_nonneg h, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 ((le_abs_self u).trans hu)
  · rw [root_of_nonpos h, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 ((neg_le_abs u).trans hu)

private theorem slope_le (u : ℝ) : bubbleSlope u ≤ 2 := bubbleSlope_le_two u

/-- **The bubble of Chruściel and Grant, for the cones `2√|u| dx ≤ du ≤ (2√|u| + 1) dx`: only (A) fails.** The core is smaller than `≤`, and `≪` is the
opening of the core, on every open set. -/
theorem bubblePair_collapses : ¬ bubblePair.causality.CoreCollapse ∧ bubblePair.causality.SidesCollapse ∧
    bubblePair.causality.ChronologyCollapse ∧ ∀ U, bubblePair.causality.ReachCollapse U :=
  ⟨lowPair_not_coreCollapse (hf := continuous_bubbleSlope) bubble_profile bubbleSlope_eq_zero_iff, Causality.sidesCollapse_of_chronalNeighbours (lowPair_chronalNeighbours (hf := continuous_bubbleSlope)),
    lowPair_chronologyCollapse (hf := continuous_bubbleSlope) bubble_profile slope_le fun u => (bubbleSlope_eq_zero_iff u).1,
    Causality.reachCollapse_of_chronalNeighbours (lowPair_chronalNeighbours (hf := continuous_bubbleSlope))⟩

/-- **The core of the bubble pair is the quadrant `dx ≤ dw`, `dv ≤ dx`**, `w(u)` the time of the lower edge, `v(u)` the time of the upper edge. -/
theorem bubblePair_core_isConstantCone : IsConstantCone bubblePair.causality.core (lowCoord bubble_profile slope_le) quad :=
  lowPair_core_isConstantCone (hf := continuous_bubbleSlope) bubble_profile slope_le fun u => (bubbleSlope_eq_zero_iff u).1

/-- **The bubble of the origin**: for `0 < u ≤ x²`, `x ≤ 1`, the origin opens on `(x, u)` for `≤`; `(x, u)` does not open on the origin; not `0 ≪ (x, u)`;
`(x, u)` is not in `K⁺(0)`; and, if `u < x²`, the origin is not before `(x, u)` for the core. -/
theorem bubblePair_bubble {x u : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hu : 0 < u) (hux : u ≤ x ^ 2) :
    bubblePair.causality.Margin ⊤ (0, 0) (x, u) ∧ ¬ bubblePair.causality.dual.Margin ⊤ (x, u) (0, 0) ∧
      ¬ bubblePair.causality.lt ⊤ (0, 0) (x, u) ∧ (x, u) ∉ bubblePair.causality.Kplus ⊤ {(0, 0)} ∧
        (u < x ^ 2 → ¬ bubblePair.causality.core.le ⊤ (0, 0) (x, u)) := by
  have hu1 : |u| ≤ 1 := by rw [abs_of_pos hu]; nlinarith
  have h1 : √u ≤ x := Real.sqrt_le_iff.2 ⟨hx.le, hux⟩
  have e1 : bubbleFlow.symm u = √u := by rw [bubbleFlow_symm_of_abs_le hu1, root_of_nonneg hu.le]
  have e0 : bubbleFlow.symm 0 = 0 := by rw [bubbleFlow_symm_of_abs_le (by simp), root_of_nonneg le_rfl, Real.sqrt_zero]
  have h2 : bubbleFlow.symm ((x, u) : ℝ × ℝ).2 - ((x, u) : ℝ × ℝ).1 ≤ bubbleFlow.symm ((0, 0) : ℝ × ℝ).2 - ((0, 0) : ℝ × ℝ).1 := by
    simp only [e1, e0]; linarith
  obtain ⟨k1, k2⟩ := lowPair_margin_ne_dual (hf := continuous_bubbleSlope) (p := (0, 0)) (q := (x, u)) bubble_profile bubbleSlope_eq_zero_iff rfl hu h2
  refine ⟨k1, k2, fun h => ?_, lowPair_notMem_Kplus (hf := continuous_bubbleSlope) bubble_profile bubbleSlope_eq_zero_iff rfl h2, fun h3 h => ?_⟩
  · have := ((lowPair_lt_top_iff (hf := continuous_bubbleSlope) bubble_profile slope_le fun u => (bubbleSlope_eq_zero_iff u).1).1 h).1
    linarith
  · have h4 := lowPair_core_symm_le (hf := continuous_bubbleSlope) bubble_profile (fun u => (bubbleSlope_eq_zero_iff u).1) h
    have h5 : √u < x := (Real.sqrt_lt' hx).2 h3
    simp only [e1, e0] at h4
    linarith

/-- **A part of the bubble which `K^±` see**: `(-1, -ε²)` and `(1, ε²)`, for `0 < ε < 1`, are related by `K^±`, and not by `≪`. -/
theorem bubblePair_K_bubble {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (1, ε ^ 2) ∈ bubblePair.causality.Kplus ⊤ {(-1, -ε ^ 2)} ∧ (-1, -ε ^ 2) ∈ bubblePair.causality.Kminus ⊤ {(1, ε ^ 2)} ∧
      ¬ bubblePair.causality.lt ⊤ (-1, -ε ^ 2) (1, ε ^ 2) := by
  have h1 : |ε ^ 2| ≤ 1 := by rw [abs_of_pos (by positivity)]; nlinarith
  have e1 : bubbleFlow.symm (ε ^ 2) = ε := by rw [bubbleFlow_symm_of_abs_le h1, root_of_nonneg (by positivity), Real.sqrt_sq hε.le]
  have e2 : bubbleFlow.symm (-ε ^ 2) = -ε := by
    rw [bubbleFlow_symm_of_abs_le (by rwa [abs_neg]), root_of_nonpos (by nlinarith [sq_nonneg ε]), neg_neg, Real.sqrt_sq hε.le]
  have h2 := bubble_profile.delay_sub_le one_pos (show -ε ≤ ε by linarith)
  rw [← e2, bubbleFlow.apply_symm_apply, e2, show ε = bubbleFlow.symm (ε ^ 2) from e1.symm, bubbleFlow.apply_symm_apply, e1] at h2
  have hK := lowPair_mem_K (hf := continuous_bubbleSlope) (p := (-1, -ε ^ 2)) (q := (1, ε ^ 2)) bubble_profile slope_le bubbleSlope_eq_zero_iff
    (by simp only; nlinarith) (by simp only; positivity) (by simp only; linarith)
  refine ⟨hK.1, hK.2, fun h => ?_⟩
  have := ((lowPair_lt_top_iff (hf := continuous_bubbleSlope) bubble_profile slope_le fun u => (bubbleSlope_eq_zero_iff u).1).1 h).1
  simp only [e1, e2] at this
  linarith

/-- **For `≤` itself the openings do not collapse**: in the plane with the bubble, the opening to the future is neither the opening to the past, nor `K⁻`. So
(B) and (D) must be read on the core. -/
theorem bubblePair_openings_of_le : bubblePair.causality.Margin ⊤ (0, 0) (1, 1) ∧ ¬ bubblePair.causality.dual.Margin ⊤ (1, 1) (0, 0) ∧
    (0, 0) ∉ bubblePair.causality.Kminus ⊤ {(1, 1)} := by
  obtain ⟨h1, h2, -⟩ := bubblePair_bubble one_pos le_rfl one_pos (by norm_num)
  refine ⟨h1, h2, (lowPair_Kminus_ne_margin (hf := continuous_bubbleSlope) (p := (0, 0)) (q := (1, 1)) bubble_profile
    bubbleSlope_eq_zero_iff rfl one_pos ?_).2⟩
  simp only
  rw [bubbleFlow_symm_of_abs_le (by simp), bubbleFlow_symm_of_abs_le (by simp), root_of_nonneg zero_le_one, root_of_nonneg le_rfl]
  simp

end BubblePair

end Causal.Collapse

namespace Causal

open Collapse

/-- Above the axis, a causal curve does not get closer to the parabola from below: `√u - x` does not decrease. -/
theorem bubblePair_sqrt_sub_le {δ x u : ℝ} (hδ : 0 < δ) (hu1 : u ≤ 1) (h : bubblePair.causality.le ⊤ (0, δ) (x, u)) : √δ ≤ √u - x := by
  have h1 : δ ≤ u := lowPair_snd_le (hf := continuous_bubbleSlope) bubbleSlope_nonneg h
  have h2 := lowPair_symm_le (hf := continuous_bubbleSlope) bubble_profile h fun v hv h0 => by
    have := hv.1
    rw [(bubbleSlope_eq_zero_iff v).1 h0] at this
    exact absurd hδ (not_lt.2 this)
  simp only at h2
  rw [bubbleFlow_symm_of_abs_le (by rw [abs_of_pos] <;> linarith), bubbleFlow_symm_of_abs_le (by rw [abs_of_pos] <;> linarith),
    MarginBubble.root_of_nonneg hδ.le, MarginBubble.root_of_nonneg (by linarith)] at h2
  linarith

/-- **`K⁺` does not see the bubble** of the cones `2√|u| dx ≤ du`, light leaving the axis on the inner edge. -/
theorem bubblePair_bubble_notMem_Kplus {x u : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hux : u ≤ x ^ 2) :
    (x, u) ∉ bubblePair.causality.Kplus ⊤ {(0, 0)} := by
  rcases lt_or_ge 0 u with hu | hu
  · exact (bubblePair_bubble hx hx1 hu hux).2.2.2.1
  · refine lowPair_notMem_Kplus (hf := continuous_bubbleSlope) bubble_profile bubbleSlope_eq_zero_iff rfl ?_
    have := bubble_profile.symm_mono.monotone hu
    simp only; linarith

/-- **The open core of the bubble pair excludes the bubble.** -/
theorem bubblePair_core_bubble {x u : ℝ} (hx : 0 < x) (hx1 : x < 1) (hux : u < x ^ 2) : ¬ bubblePair.causality.core.le ⊤ (0, 0) (x, u) := by
  rcases lt_or_ge 0 u with hu | hu
  · exact (bubblePair_bubble hx hx1.le hu hux.le).2.2.2.2 hux
  · intro h
    have h1 := lowPair_core_symm_le (hf := continuous_bubbleSlope) bubble_profile (fun u => (bubbleSlope_eq_zero_iff u).1) h
    have := bubble_profile.symm_mono.monotone hu
    simp only at h1
    linarith

end Causal
