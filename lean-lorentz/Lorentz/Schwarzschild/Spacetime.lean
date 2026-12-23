import Lorentz.Schwarzschild.Isometries
import Lorentz.Schwarzschild.Curves
import Lorentz.LipschitzPushUp

/-!
# The Schwarzschild regions as spacetimes, and instances

Programme target T-loc-schw-regions (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex`). **No label is marked**: § 4.1 has no
ledger row.

* **`exterior_spacetime`, `interior_spacetime`**: for every `d ≥ 3` and `m > 0`, the regions are connected, Hausdorff, second countable analytic manifolds of dimension `d + 1`
  with an analytic metric; their causality is causally
  arc-connected (ladder `causally_arc_connected`), causal, with chronal neighbours and push-up.
* `extPlane_three`: for `d = 3` the plane and its form are those of `Lorentz.schwMetric`, over which `Lorentz.WarpedProduct.schwSphereMetric` is built.
* `schw_instance_five`: `d = 4`, `m = 1/2`, where `r₊ = 1` and `r^*_int(r) = r - (1/2) log ((1 + r)/(1 - r))`: related and unrelated points in both regions.

## SCOPE (disclosed)

* Global hyperbolicity is not here (T-loc-schw-interior-reach).
* `extPlane_three` compares the open sets and the forms of the planes; the two metrics are on different types of points and are not equated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable (d : ℕ) (m : ℝ) [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

/-- **`M_ext`** is an analytic manifold of dimension `d + 1`, Hausdorff, second countable and connected, `g_ext` is analytic; its causality is causally arc-connected, causal, has chronal
neighbours and push-up. -/
theorem exterior_spacetime : IsManifold 𝓘(ℝ, Model d) ω (Exterior d m) ∧ finrank ℝ (Model d) = d + 1 ∧ T2Space (Exterior d m) ∧ SecondCountableTopology (Exterior d m) ∧
    ConnectedSpace (Exterior d m) ∧ (extMetric d m).IsCkMetric ω ∧ (extTime d m).causality.CausallyArcConnected ∧ (extTime d m).causality.IsCausal ∧
      (extTime d m).causality.ChronalNeighbours ∧ (extTime d m).causality.PushUp :=
  ⟨inferInstance, finrank_model d, inferInstance, inferInstance, inferInstance, extMetric_isCkMetric _, (extTime d m).causality_causallyArcConnected, extTime_isCausal,
    (extTime d m).causality_chronalNeighbours, ((extMetric_isCkMetric 1).causality_pushUp _ le_rfl).2.1⟩

/-- **`M_int`**: the same. -/
theorem interior_spacetime : IsManifold 𝓘(ℝ, Model d) ω (Interior d m) ∧ finrank ℝ (Model d) = d + 1 ∧ T2Space (Interior d m) ∧ SecondCountableTopology (Interior d m) ∧
    ConnectedSpace (Interior d m) ∧ (intMetric d m).IsCkMetric ω ∧ (intTime d m).causality.CausallyArcConnected ∧ (intTime d m).causality.IsCausal ∧
      (intTime d m).causality.ChronalNeighbours ∧ (intTime d m).causality.PushUp :=
  ⟨inferInstance, finrank_model d, inferInstance, inferInstance, inferInstance, intMetric_isCkMetric _, (intTime d m).causality_causallyArcConnected, intTime_isCausal,
    (intTime d m).causality_chronalNeighbours, ((intMetric_isCkMetric 1).causality_pushUp _ le_rfl).2.1⟩

/-! ### Dimension `3 + 1`: the metric of `Lorentz.WarpedProduct.Examples` -/

/-- For `d = 3` the exterior plane and its form are those of `Lorentz.schwMetric`. -/
theorem extPlane_three (m : ℝ) [hm : Fact (0 < m)] : extPlane 3 m = schwExterior m ∧ ∀ p, planeForm 3 m p = schwField m p := by
  refine ⟨Opens.ext (Set.ext fun p ↦ ?_), fun p ↦ ?_⟩
  · change rPlus 3 m < p.2 ↔ 0 < p.2 ∧ 2 * m < p.2
    rw [rPlus_three]
    exact ⟨fun h ↦ ⟨(mul_pos two_pos hm.out).trans h, h⟩, fun h ↦ h.2⟩
  · rw [planeForm, schwField, D_three, schwF]

/-! ### An instance of dimension `4 + 1` -/

section Instance

theorem fact_four : Fact (3 ≤ 4) := ⟨by norm_num⟩

theorem fact_half : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩

attribute [local instance] fact_four fact_half

theorem rPlus_four_half : rPlus 4 (1 / 2) = 1 := by simp [rPlus]

theorem D_four_half (r : ℝ) : D 4 (1 / 2) r = 1 - 1 / r ^ 2 := by norm_num [D]

/-- `r^*_int` for `d = 4`, `m = 1/2`: `r - (1/2) log ((1 + r)/(1 - r))`. -/
theorem rStarInt_four_half {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : rStarInt 4 (1 / 2) r = r - (Real.log (1 + r) - Real.log (1 - r)) / 2 := by
  have h1 : ∀ s ∈ uIcc 0 r, HasDerivAt (fun r ↦ r - (Real.log (1 + r) - Real.log (1 - r)) / 2) (s ^ 2 / (s ^ 2 - 1)) s := fun s hs ↦ by
    rw [uIcc_of_le hr] at hs
    have h2 : 0 < 1 + s := by linarith [hs.1]
    have h3 : 0 < 1 - s := by linarith [hs.2]
    have h4 := (hasDerivAt_id s).fun_sub ((((hasDerivAt_id s).const_add 1).log h2.ne').fun_sub (((hasDerivAt_id s).const_sub 1).log h3.ne') |>.div_const 2)
    refine h4.congr_deriv ?_
    have h5 : s ^ 2 - 1 ≠ 0 := by nlinarith
    simp only [id]
    field_simp
    ring
  have h2 : ∫ s in (0 : ℝ)..r, s ^ 2 / (s ^ 2 - 1) = r - (Real.log (1 + r) - Real.log (1 - r)) / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1]
    · simp
    · refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
      rw [uIcc_of_le hr] at hs
      have h5 : s ^ 2 - 1 ≠ 0 := by nlinarith [hs.1, hs.2]
      exact (((continuous_pow 2).continuousAt).div (((continuous_pow 2).sub continuous_const).continuousAt) h5).continuousWithinAt
  rw [← h2, rStarInt]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le hr] at hs
  have h3 : s ^ 2 ≠ 0 := (pow_pos hs.1 2).ne'
  rw [D_four_half, one_sub_div h3, inv_div]

/-- **An instance**, `d = 4`, `m = 1/2`, `r₊ = 1`, for every angle `θ`. In the exterior `(0, 2, θ) ≪ (1, 2, θ)`; `t` and `v^*` do not decrease, so `(1, 2, θ)` is not `≤ (0, 2, θ)`. In the
interior `(0, 1/2, θ) ≪ (0, 1/4, θ)`, towards smaller `r`; and `(1, 1/4, θ)` is not in the causal future of `(0, 1/2, θ)`, nor of any point `(0, r, θ′)`, `r ≤ 1/2`. -/
theorem schw_instance_five (θ : Sph 4) :
    (extTime 4 (1 / 2)).causality.lt ⊤ (⟨(0, 2), by rw [mem_extPlane, rPlus_four_half]; norm_num⟩, θ) (⟨(1, 2), by rw [mem_extPlane, rPlus_four_half]; norm_num⟩, θ) ∧
    ¬ (extTime 4 (1 / 2)).causality.le ⊤ (⟨(1, 2), by rw [mem_extPlane, rPlus_four_half]; norm_num⟩, θ) (⟨(0, 2), by rw [mem_extPlane, rPlus_four_half]; norm_num⟩, θ) ∧
    (intTime 4 (1 / 2)).causality.lt ⊤ (⟨(0, 1 / 2), by rw [mem_intPlane, rPlus_four_half]; norm_num⟩, θ) (⟨(0, 1 / 4), by rw [mem_intPlane, rPlus_four_half]; norm_num⟩, θ) ∧
    ∀ (x : Interior 4 (1 / 2)), x.1.1.1 = 0 → x.1.1.2 ≤ 1 / 2 → ¬ (intTime 4 (1 / 2)).causality.le ⊤ x (⟨(1, 1 / 4), by rw [mem_intPlane, rPlus_four_half]; norm_num⟩, θ) := by
  refine ⟨(ext_lt_rest_iff θ _).2 zero_lt_one, fun h ↦ ?_, (int_lt_radial_iff θ _ _).2 (by norm_num), fun x hx hx' h ↦ ?_⟩
  · have := (abs_nonneg _).trans (ext_abs_le_of_le (c := 0) le_rfl h)
    norm_num at this
  · have h1 := int_abs_le_of_le h
    have h0 : (0 : ℝ) < rPlus 4 (1 / 2) := rPlus_pos
    have h2 : rStarInt 4 (1 / 2) (1 / 2) ≤ rStarInt 4 (1 / 2) x.1.1.2 :=
      strictAntiOn_rStarInt.antitoneOn ⟨x.1.2.1.le, x.1.2.2⟩ ⟨by norm_num, by rw [rPlus_four_half]; norm_num⟩ hx'
    have h3 : rStarInt 4 (1 / 2) (1 / 4) < 0 := rStarInt_neg (by norm_num) (by rw [rPlus_four_half]; norm_num)
    rw [rStarInt_four_half (by norm_num) (by norm_num)] at h2
    have h4 : Real.log (1 + 1 / 2) - Real.log (1 - 1 / 2) ≤ 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    change |1 - x.1.1.1| ≤ rStarInt 4 (1 / 2) (1 / 4) - rStarInt 4 (1 / 2) x.1.1.2 at h1
    rw [hx, sub_zero, abs_one] at h1
    linarith

end Instance

end Schwarzschild
end Lorentz
