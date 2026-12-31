import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Osgood's condition for a modulus of continuity

Programme target `T-lor-osgood-bubble`, step 1. Pure analysis of one variable. No label is marked.

* `IsModulus ω`: `ω` is continuous and nondecreasing on `[0, ∞[`, `ω 0 = 0`, and `ω > 0` on `]0, ∞[`. Its values at the
  negative numbers play no role. `IsConcaveModulus ω`: « nondecreasing » is replaced by « concave », which implies it
  (`IsConcaveModulus.isModulus`).
* `Osgood ω`: `1/ω` is not integrable on `]0, 1]`, that is `∫₀ ds/ω = ∞` (`IsModulus.osgood_iff_lintegral`,
  `IsModulus.osgood_iff_tendsto`: `∫_η^1 ds/ω → ∞`; `IsModulus.osgood_iff_of_pos`: the end `1` can be any `r > 0`).
* **`Osgood.solutions_tendsto`, Osgood's lemma**: for `K, L, r > 0` and `ε` small, `f' = K ω(f) + ε`, `f(0) = 0` has a solution on `[0, L]`,
  and every solution on `[0, L]` has its values in `[0, r]`.
* Instances: `s ↦ s^a`, `0 < a ≤ 1`, satisfies the condition iff `a = 1`; `logModulus s = s log (1/s)` near `0` satisfies it, and
  `logModulus s / s → ∞`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Lorentz

/-- **A modulus of continuity**: continuous and nondecreasing on `[0, ∞[`, `0` at `0` and positive after. -/
structure IsModulus (ω : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn ω (Ici 0)
  monotoneOn : MonotoneOn ω (Ici 0)
  zero : ω 0 = 0
  pos : ∀ s, 0 < s → 0 < ω s

/-- **A concave modulus of continuity**: continuous and concave on `[0, ∞[`, `0` at `0` and positive after. -/
structure IsConcaveModulus (ω : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn ω (Ici 0)
  concaveOn : ConcaveOn ℝ (Ici 0) ω
  zero : ω 0 = 0
  pos : ∀ s, 0 < s → 0 < ω s

/-- **Osgood's condition** `∫₀ ds/ω(s) = ∞`: the positive function `1/ω` is not integrable on `]0, 1]`. -/
def Osgood (ω : ℝ → ℝ) : Prop := ¬ IntegrableOn (fun s ↦ (ω s)⁻¹) (Ioc 0 1)

namespace IsModulus

variable {ω : ℝ → ℝ} (h : IsModulus ω)
include h

theorem nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ω s := by
  rcases hs.eq_or_lt with rfl | hs
  · exact h.zero.ge
  · exact (h.pos s hs).le

theorem continuous_abs : Continuous fun s ↦ ω |s| :=
  h.continuousOn.comp_continuous _root_.continuous_abs fun s ↦ abs_nonneg s

theorem continuousOn_inv {η : ℝ} (hη : 0 < η) (r : ℝ) : ContinuousOn (fun s ↦ (ω s)⁻¹) (Icc η r) :=
  (h.continuousOn.mono fun _ hs ↦ hη.le.trans hs.1).inv₀ fun s hs ↦ (h.pos s (hη.trans_le hs.1)).ne'

theorem integrableOn_inv {η : ℝ} (hη : 0 < η) (r : ℝ) : IntegrableOn (fun s ↦ (ω s)⁻¹) (Ioc η r) :=
  ((h.continuousOn_inv hη r).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- The end `1` of the interval plays no role. -/
theorem osgood_iff_of_pos {r : ℝ} (hr : 0 < r) : Osgood ω ↔ ¬ IntegrableOn (fun s ↦ (ω s)⁻¹) (Ioc 0 r) := by
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → IntegrableOn (fun s ↦ (ω s)⁻¹) (Ioc 0 a) →
      IntegrableOn (fun s ↦ (ω s)⁻¹) (Ioc 0 b) := fun {a b} ha _ hI ↦
    (hI.union (h.integrableOn_inv ha b)).mono_set fun s hs ↦ by
      rcases le_or_gt s a with hsa | hsa
      exacts [Or.inl ⟨hs.1, hsa⟩, Or.inr ⟨hsa, hs.2⟩]
  exact not_congr ⟨key one_pos hr, key hr one_pos⟩

/-- **`∫₀¹ ds/ω(s) = +∞`**, as an integral with values in `[0, +∞]`. -/
theorem osgood_iff_lintegral : Osgood ω ↔ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ω s)⁻¹ = ∞ := by
  have hm : AEStronglyMeasurable (fun s ↦ (ω s)⁻¹) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioc
    exact ((h.continuousOn s hs.1.le).mono fun _ hs ↦ hs.1.le).inv₀ (h.pos s hs.1).ne'
  have h0 : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun s ↦ (ω s)⁻¹ := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ inv_nonneg.2 (h.pos s hs.1).le)
  rw [Osgood, IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hm h0, not_not]

/-- **Osgood's condition gives an arbitrarily large integral near `0`.** -/
theorem exists_large (hO : Osgood ω) {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ∃ η ∈ Ioo 0 r, A < ∫ s in η..r, (ω s)⁻¹ := by
  by_contra hc
  push Not at hc
  refine (h.osgood_iff_of_pos hr).1 hO ?_
  have ha : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h1 : ∀ n : ℕ, r / ((n : ℝ) + 2) ∈ Ioo 0 r := fun n ↦
    ⟨by positivity, div_lt_self hr (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)⟩
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (l := atTop) (I := A) (a := fun n : ℕ ↦ r / ((n : ℝ) + 2))
    (fun n ↦ h.integrableOn_inv (h1 n).1 r) ha (Eventually.of_forall fun n ↦ ?_)
  refine le_trans (le_of_eq ?_) (hc _ (h1 n))
  rw [intervalIntegral.integral_of_le (h1 n).2.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
    Real.norm_of_nonneg (inv_nonneg.2 (h.pos s ((h1 n).1.trans hs.1)).le)

theorem integral_inv_anti {r η η' : ℝ} (hη : 0 < η) (h1 : η ≤ η') (h2 : η' ≤ r) :
    ∫ s in η'..r, (ω s)⁻¹ ≤ ∫ s in η..r, (ω s)⁻¹ := by
  have hi : ∀ a b, η ≤ a → a ≤ b → IntervalIntegrable (fun s ↦ (ω s)⁻¹) volume a b := fun a b ha hab ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (h.integrableOn_inv (hη.trans_le ha) b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi η η' le_rfl h1) (hi η' r h1 h2)]
  have := intervalIntegral.integral_nonneg (μ := volume) h1 fun s hs ↦ inv_nonneg.2 (h.pos s (hη.trans_le hs.1)).le
  linarith

/-- **`∫_η^1 ds/ω(s) → ∞` when `η → 0`.** -/
theorem osgood_iff_tendsto : Osgood ω ↔ Tendsto (fun η ↦ ∫ s in η..1, (ω s)⁻¹) (𝓝[>] 0) atTop := by
  constructor
  · refine fun hO ↦ tendsto_atTop.2 fun A ↦ ?_
    obtain ⟨η, hη, hA⟩ := h.exists_large hO one_pos A
    filter_upwards [Ioo_mem_nhdsGT hη.1] with s hs
    exact hA.le.trans (h.integral_inv_anti hs.1 hs.2.le hη.2.le)
  · intro ht hI
    have hb : ∀ᶠ η : ℝ in 𝓝[>] 0, ∫ s in η..1, (ω s)⁻¹ ≤ ∫ s in Ioc (0 : ℝ) 1, (ω s)⁻¹ := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with η hη
      rw [intervalIntegral.integral_of_le hη.2.le]
      refine setIntegral_mono_set hI ?_ (Ioc_subset_Ioc_left hη.1.le).eventuallyLE
      exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ inv_nonneg.2 (h.pos s hs.1).le)
    obtain ⟨η, h1, h2⟩ := (hb.and (ht.eventually_gt_atTop _)).exists
    exact absurd h1 (not_le.2 h2)

end IsModulus

/-! ### The solutions of `f' = K ω(f) + ε` -/

section Solutions

variable {ω : ℝ → ℝ} {K ε : ℝ}

/-- The time to go from `0` to `r` at the speed `K ω + ε`. -/
def osgoodTime (ω : ℝ → ℝ) (K ε r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, (K * ω |s| + ε)⁻¹

theorem IsModulus.speed_pos (h : IsModulus ω) (hK : 0 ≤ K) (hε : 0 < ε) (s : ℝ) : 0 < K * ω |s| + ε := by
  have := mul_nonneg hK (h.nonneg (abs_nonneg s)); linarith

theorem IsModulus.continuous_speed (h : IsModulus ω) (K ε : ℝ) : Continuous fun s ↦ K * ω |s| + ε :=
  (h.continuous_abs.const_mul K).add continuous_const

theorem IsModulus.hasDerivAt_osgoodTime (h : IsModulus ω) (hK : 0 ≤ K) (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (osgoodTime ω K ε) (K * ω |r| + ε)⁻¹ r := by
  have hc : Continuous fun s ↦ (K * ω |s| + ε)⁻¹ := (h.continuous_speed K ε).inv₀ fun s ↦ (h.speed_pos hK hε s).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem IsModulus.strictMono_osgoodTime (h : IsModulus ω) (hK : 0 ≤ K) (hε : 0 < ε) : StrictMono (osgoodTime ω K ε) :=
  strictMono_of_deriv_pos fun r ↦ by
    rw [(h.hasDerivAt_osgoodTime hK hε r).deriv]; exact inv_pos.2 (h.speed_pos hK hε r)

theorem osgoodTime_zero : osgoodTime ω K ε 0 = 0 := by simp [osgoodTime]

/-- **Under Osgood's condition the time to reach `r` tends to infinity** when `ε → 0`. -/
theorem IsModulus.exists_osgoodTime_ge (h : IsModulus ω) (hO : Osgood ω) (hK : 0 < K) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, L < osgoodTime ω K ε r := by
  obtain ⟨η, hη, hA⟩ := h.exists_large hO hr (2 * K * L)
  have hωη := h.pos η hη.1
  refine ⟨K * ω η, mul_pos hK hωη, fun ε hε ↦ ?_⟩
  have hc : Continuous fun s ↦ (K * ω |s| + ε)⁻¹ := (h.continuous_speed K ε).inv₀ fun s ↦ (h.speed_pos hK.le hε.1 s).ne'
  have h1 : ∫ s in η..r, (2 * K)⁻¹ * (ω s)⁻¹ ≤ ∫ s in η..r, (K * ω |s| + ε)⁻¹ := by
    refine intervalIntegral.integral_mono_on hη.2.le (((intervalIntegrable_iff_integrableOn_Ioc_of_le hη.2.le).2
      (h.integrableOn_inv hη.1 r)).const_mul _) (hc.intervalIntegrable _ _) fun s hs ↦ ?_
    have hs0 : 0 < s := hη.1.trans_le hs.1
    rw [← mul_inv, abs_of_pos hs0]
    refine inv_anti₀ (by have := mul_pos hK (h.pos s hs0); linarith [hε.1]) ?_
    have := mul_le_mul_of_nonneg_left (h.monotoneOn hη.1.le hs0.le hs.1) hK.le
    linarith [hε.2]
  have h2 : osgoodTime ω K ε r = osgoodTime ω K ε η + ∫ s in η..r, (K * ω |s| + ε)⁻¹ :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have h3 := h.strictMono_osgoodTime hK.le hε.1 hη.1
  rw [osgoodTime_zero] at h3
  rw [intervalIntegral.integral_const_mul] at h1
  have h4 : L < (2 * K)⁻¹ * ∫ s in η..r, (ω s)⁻¹ := by
    rw [inv_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
  linarith

/-- **Osgood's lemma.** For `ε > 0` small, the equation `f' = K ω(f) + ε`, `f(0) = 0` has a solution on `[0, L]`, and each of its
solutions on `[0, L]` (with `ω(|f|)`: `f ≥ 0` is not assumed) has values in `[0, r]`: the solutions tend to `0`, uniformly on `[0, L]`, when `ε → 0`. -/
theorem Osgood.solutions_tendsto (hO : Osgood ω) (h : IsModulus ω) (hK : 0 < K) (L : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      (∃ f : ℝ → ℝ, f 0 = 0 ∧ ∀ t ∈ Icc 0 L, f t ∈ Icc 0 r ∧ HasDerivAt f (K * ω (f t) + ε) t) ∧
      ∀ f : ℝ → ℝ, f 0 = 0 → (∀ t ∈ Icc 0 L, HasDerivWithinAt f (K * ω |f t| + ε) (Icc 0 L) t) →
        ∀ t ∈ Icc 0 L, f t ∈ Icc 0 r := by
  obtain ⟨ε₀, hε₀, hL⟩ := h.exists_osgoodTime_ge hO hK L hr
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  set G := osgoodTime ω K ε with hG
  have hd := h.hasDerivAt_osgoodTime hK.le hε.1
  have hm : StrictMono G := h.strictMono_osgoodTime hK.le hε.1
  have h00 : G 0 = 0 := osgoodTime_zero
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun s ↦ (hd s).continuousAt
  constructor
  · -- the inverse of `G`
    rcases lt_or_ge L 0 with hL0 | hL0
    · exact ⟨0, rfl, fun t ht ↦ absurd (ht.1.trans ht.2) (not_le.2 hL0)⟩
    have hneg : G (-1) < 0 := by have := hm (show (-1 : ℝ) < 0 by norm_num); rwa [h00] at this
    have hrange : ∀ t ∈ Ioo (G (-1)) (G r), t ∈ range G := fun t ht ↦ by
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : (-1 : ℝ) ≤ r) hGc.continuousOn (Ioo_subset_Icc_self ht)
      exact ⟨s, hs⟩
    let f : ℝ → ℝ := Function.invFun G
    have hfG : ∀ s, f (G s) = s := Function.leftInverse_invFun hm.injective
    have hGf : ∀ t ∈ Ioo (G (-1)) (G r), G (f t) = t := fun t ht ↦ Function.invFun_eq (hrange t ht)
    have hfc : ∀ t ∈ Ioo (G (-1)) (G r), ContinuousAt f t := fun t ht ↦ by
      have hmono : StrictMonoOn f (Ioo (G (-1)) (G r)) := fun a ha b hb hab ↦ by
        rw [← hGf a ha, ← hGf b hb] at hab; exact hm.lt_iff_lt.1 hab
      refine hmono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds ht.1 ht.2) ?_
      have h1 : f t ∈ Ioo (-1) r := ⟨hm.lt_iff_lt.1 (by rw [hGf t ht]; exact ht.1), hm.lt_iff_lt.1 (by rw [hGf t ht]; exact ht.2)⟩
      exact mem_of_superset (Ioo_mem_nhds h1.1 h1.2) fun s hs ↦ ⟨G s, ⟨hm hs.1, hm hs.2⟩, hfG s⟩
    refine ⟨f, by have := hfG 0; rwa [h00] at this, fun t ht ↦ ?_⟩
    have ht' : t ∈ Ioo (G (-1)) (G r) := ⟨hneg.trans_le ht.1, ht.2.trans_lt (hL ε hε)⟩
    have h1 := HasDerivAt.of_local_left_inverse (hfc t ht') (hd (f t)) (inv_pos.2 (h.speed_pos hK.le hε.1 _)).ne'
      (by filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs using hGf s hs)
    have h2 : 0 ≤ f t := hm.le_iff_le.1 (by rw [hGf t ht', h00]; exact ht.1)
    rw [inv_inv, abs_of_nonneg h2] at h1
    exact ⟨⟨h2, hm.le_iff_le.1 (by rw [hGf t ht']; exact ht'.2.le)⟩, h1⟩
  · intro f hf0 hf t ht
    -- `G ∘ f` has derivative `1`
    have h1 : ∀ s ∈ Icc 0 L, HasDerivWithinAt (fun s ↦ G (f s) - s) 0 (Icc 0 L) s := fun s hs ↦ by
      have := ((hd (f s)).comp_hasDerivWithinAt s (hf s hs)).sub (hasDerivWithinAt_id s _)
      rwa [inv_mul_cancel₀ (h.speed_pos hK.le hε.1 _).ne', sub_self] at this
    have h2 := (convex_Icc 0 L).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h1 (by simp)
      (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, ht.1.trans ht.2⟩) ht
    simp only [zero_mul, norm_le_zero_iff, hf0, h00, sub_zero] at h2
    have h3 : G (f t) = t := by linarith
    refine ⟨hm.le_iff_le.1 ?_, hm.le_iff_le.1 ?_⟩
    · rw [h3, h00]; exact ht.1
    · rw [h3]; exact ht.2.trans (hL ε hε).le

end Solutions

/-! ### Concave moduli -/

namespace IsConcaveModulus

variable {ω : ℝ → ℝ} (h : IsConcaveModulus ω)
include h

theorem monotoneOn : MonotoneOn ω (Ici 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  by_contra hc
  have hc := not_le.1 hc
  -- the line through `x` and `y` reaches `0`
  have hx0 : (0 : ℝ) ≤ x := hx
  set z := y + (y - x) * (ω y / (ω x - ω y)) with hz
  have hy0 : 0 < y := hx0.trans_lt hxy
  have hd : 0 < ω x - ω y := sub_pos.2 hc
  have hωy := h.pos y hy0
  have hyz : y < z := by rw [hz]; have := mul_pos (sub_pos.2 hxy) (div_pos hωy hd); linarith
  have h1 := h.concaveOn.slope_anti_adjacent hx (hy0.trans hyz).le hxy hyz
  have h2 : z - y = (y - x) * (ω y / (ω x - ω y)) := by rw [hz]; ring
  have h3 : ω z ≤ 0 := by
    rw [div_le_div_iff₀ (sub_pos.2 hyz) (sub_pos.2 hxy), h2] at h1
    have h4 : (ω y - ω x) * ((y - x) * (ω y / (ω x - ω y))) = -(y - x) * ω y := by field_simp; ring
    rw [h4] at h1
    nlinarith [sub_pos.2 hxy]
  exact absurd h3 (not_le.2 (h.pos z (hy0.trans hyz)))

theorem isModulus : IsModulus ω := ⟨h.continuousOn, h.monotoneOn, h.zero, h.pos⟩

/-- A concave modulus is subadditive. -/
theorem add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : ω (s + t) ≤ ω s + ω t := by
  rcases (add_nonneg hs ht).eq_or_lt with h0 | h0
  · have h1 : s = 0 := by linarith
    have h2 : t = 0 := by linarith
    simp [h1, h2, h.zero]
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ s + t → a / (s + t) * ω (s + t) ≤ ω a := fun a ha hat ↦ by
    have := h.concaveOn.2 (show s + t ∈ Ici 0 from h0.le) (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici) (div_nonneg ha h0.le)
      (sub_nonneg.2 ((div_le_one h0).2 hat)) (add_sub_cancel _ _)
    simpa [h.zero, div_mul_cancel₀ a h0.ne'] using this
  have h1 := key s hs (by linarith)
  have h2 := key t ht (by linarith)
  have h3 : s / (s + t) * ω (s + t) + t / (s + t) * ω (s + t) = ω (s + t) := by field_simp
  linarith

/-- **`ω(|·|)` has the modulus `ω`.** -/
theorem abs_sub_le (s t : ℝ) : |ω (|s|) - ω (|t|)| ≤ ω |s - t| := by
  have key : ∀ s t : ℝ, ω |s| - ω |t| ≤ ω |s - t| := fun s t ↦ by
    have h1 : |s| ≤ |s - t| + |t| := by simpa using abs_add_le (s - t) t
    have h2 := h.monotoneOn (abs_nonneg s) (add_nonneg (abs_nonneg (s - t)) (abs_nonneg t)) h1
    have h3 := h.add_le (abs_nonneg (s - t)) (abs_nonneg t)
    linarith
  exact abs_le.2 ⟨by have := key t s; rw [abs_sub_comm t s] at this; linarith, key s t⟩

end IsConcaveModulus

/-! ### Instances -/

theorem isConcaveModulus_rpow {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : IsConcaveModulus fun s ↦ s ^ a :=
  ⟨(Real.continuous_rpow_const ha.le).continuousOn, Real.concaveOn_rpow ha.le ha1, Real.zero_rpow ha.ne',
    fun _ hs ↦ Real.rpow_pos_of_pos hs a⟩

/-- **`s^a` satisfies Osgood's condition iff `a ≥ 1`.** -/
theorem osgood_rpow_iff {a : ℝ} : Osgood (fun s ↦ s ^ a) ↔ 1 ≤ a := by
  have h1 : IntegrableOn (fun s : ℝ ↦ (s ^ a)⁻¹) (Ioc 0 1) ↔ IntegrableOn (fun s : ℝ ↦ s ^ (-a)) (Ioo 0 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact integrableOn_congr_fun (fun s hs ↦ (Real.rpow_neg hs.1.le a).symm) measurableSet_Ioc
  rw [Osgood, h1, intervalIntegral.integrableOn_Ioo_rpow_iff one_pos, not_lt]
  constructor <;> intro h <;> linarith

theorem isConcaveModulus_id : IsConcaveModulus fun s ↦ s :=
  ⟨continuousOn_id, concaveOn_id (convex_Ici 0), rfl, fun _ hs ↦ hs⟩

/-- **The Lipschitz modulus satisfies Osgood's condition.** -/
theorem osgood_id : Osgood fun s ↦ s := by
  have := (osgood_rpow_iff (a := 1)).2 le_rfl
  simpa using this

/-- **The log-Lipschitz modulus**: `s log (1/s)` on `[0, 1/e]`, and `1/e` after. -/
def logModulus (s : ℝ) : ℝ := Real.negMulLog (min s (Real.exp (-1)))

theorem logModulus_eq {s : ℝ} (hs : s ≤ Real.exp (-1)) : logModulus s = s * Real.log (1 / s) := by
  rw [logModulus, min_eq_left hs, Real.negMulLog, one_div, Real.log_inv]; ring

theorem isConcaveModulus_logModulus : IsConcaveModulus logModulus := by
  have hmono : MonotoneOn Real.negMulLog (Icc 0 (Real.exp (-1))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) Real.continuous_negMulLog.continuousOn ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (Real.differentiableAt_negMulLog hs.1.ne').differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [Real.deriv_negMulLog hs.1.ne']
      have := (Real.log_lt_log hs.1 hs.2).le
      rw [Real.log_exp] at this
      linarith
  have himg : (fun s ↦ min s (Real.exp (-1))) '' Ici 0 ⊆ Icc 0 (Real.exp (-1)) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨le_min hs (Real.exp_pos _).le, min_le_right _ _⟩
  refine ⟨(Real.continuous_negMulLog.comp (continuous_id.min continuous_const)).continuousOn, ?_, ?_, fun s hs ↦ ?_⟩
  · have h1 : ConcaveOn ℝ (Ici (0 : ℝ)) fun s ↦ min s (Real.exp (-1)) :=
      (concaveOn_id (convex_Ici 0)).inf (concaveOn_const _ (convex_Ici 0))
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' := himg ⟨x, hx, rfl⟩
    have hy' := himg ⟨y, hy, rfl⟩
    refine (Real.concaveOn_negMulLog.2 (show min x _ ∈ Ici 0 from hx'.1) (show min y _ ∈ Ici 0 from hy'.1) ha hb hab).trans ?_
    refine hmono ((convex_Icc _ _) hx' hy' ha hb hab) (himg ⟨_, (convex_Ici (0 : ℝ)) hx hy ha hb hab, rfl⟩) (h1.2 hx hy ha hb hab)
  · simp [logModulus, (Real.exp_pos (-1)).le]
  · have h1 : 0 < min s (Real.exp (-1)) := lt_min hs (Real.exp_pos _)
    have h2 : min s (Real.exp (-1)) < 1 := (min_le_right _ _).trans_lt (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num))
    have := mul_pos h1 (neg_pos.2 (Real.log_neg h1 h2))
    rw [logModulus, Real.negMulLog]; linarith

/-- **The log-Lipschitz modulus satisfies Osgood's condition.** -/
theorem osgood_logModulus : Osgood logModulus := by
  have he := Real.exp_pos (-1)
  have hd : ∀ᶠ s : ℝ in 𝓝[>] 0, HasDerivAt (fun s ↦ Real.log (-Real.log s)) (-(logModulus s)⁻¹) s := by
    filter_upwards [Ioo_mem_nhdsGT he] with s hs
    have h1 : Real.log s < -1 := by have := Real.log_lt_log hs.1 hs.2; rwa [Real.log_exp] at this
    refine (HasDerivAt.log (f := fun s ↦ -Real.log s) (Real.hasDerivAt_log hs.1.ne').neg (by linarith)).congr_deriv ?_
    rw [logModulus, min_eq_left hs.2.le, Real.negMulLog]
    have h2 : Real.log s ≠ 0 := by linarith
    have := hs.1.ne'
    field_simp
  refine not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter (f := fun s ↦ Real.log (-Real.log s)) (𝓝[>] (0 : ℝ))
    (Ioc_mem_nhdsGT one_pos) (hd.mono fun s h ↦ h.differentiableAt) ?_ ?_
  · refine tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))
  · refine Asymptotics.IsBigO.of_bound 1 (hd.mono fun s h ↦ ?_)
    rw [h.deriv, norm_neg, one_mul]

/-- **It is not Lipschitz**: `logModulus s / s → ∞` at `0`. -/
theorem tendsto_logModulus_div : Tendsto (fun s ↦ logModulus s / s) (𝓝[>] 0) atTop := by
  refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with s hs
  rw [logModulus, min_eq_left hs.2.le, Real.negMulLog, Function.comp_apply]
  field_simp [hs.1.ne']

end Lorentz
