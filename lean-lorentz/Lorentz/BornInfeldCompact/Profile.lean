import Lorentz.BornInfeldGHDs.Regions
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# A profile cut off far away, with the integrals of the Gaussian

Programme target T-loc-born-infeld-compact-data (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.** A tool for the remark on compactly
supported data after Theorem 3.45 of Eperon–Reall–Sbierski 1802.03020 (`ghd_02_19.tex:734–736`).

The solution of the hodograph formulas depends on the profile `φ` through `φ`, `φ'`, `∫_ρ^∞ φ'²` and `∫_{-∞}^σ φ'²`. `IsCut a R h`: `h` is smooth with compact support, equal to `a e^{-x²}` on
`[-R, R]`, with the same `∫ h` and `∫ h²` on `(-∞, -R]`, the same `∫ h²` on `(R, ∞)`, and `∫ h = 0`; outside `[-R, R]` it is at most `a e^{-x²}`, or at most `b < 1/a`, in absolute value.
So `φ̃ = ∫_{-∞}^x h` has compact support, and on `[-R, R]` the four functions above are those of the Gaussian profile, exactly.

* `exists_box`: a smooth function with compact support, far to the right, with prescribed `∫ ψ = d₁` and `∫ ψ² = d₂`, and `0 ≤ ψ ≤ κ d₂/d₁`: a wide and low bump.
* `exists_isCut`: such an `h` exists for every `R` large. The Gaussian is multiplied by a cutoff `χ`; what is lost on the left is given back by a wide bump farther to the left; on the right a wide
  negative bump gives back the `∫ h²` and makes `∫ h = 0`.
* `IsCut.isBump`: the profile `φ̃` satisfies `IsBump` with the same radius `r₀`.

## SCOPE (disclosed)

* `φ̃` is not increasing: `φ̃' = h` is negative on the bump on the right. So `hodographSolution_ne` does not apply to it; the values are compared where `φ̃ = φ`, in `Theorems`.
* `R` large, without an estimate.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

/-! ### Wide bumps -/

/-- **A wide and low bump** with prescribed `∫ ψ` and `∫ ψ²`, to the right of `L`. The constant `κ` depends on nothing. -/
theorem exists_box : ∃ κ : ℝ, 0 < κ ∧ ∀ d₁ d₂ L : ℝ, 0 < d₁ → 0 < d₂ → ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x ≤ L, ψ x = 0) ∧
    (∀ x, 0 ≤ ψ x ∧ ψ x ≤ κ * (d₂ / d₁)) ∧ ∫ x, ψ x = d₁ ∧ ∫ x, ψ x ^ 2 = d₂ := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 : 0 < ∫ x, β x := β.integral_pos
  have h2 : 0 < ∫ x, β x ^ 2 := by
    refine (β.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (β.hasCompactSupport.comp_left (g := fun y ↦ y ^ 2) (by simp)) (fun x ↦ sq_nonneg _)
      (x := 0) ?_
    rw [show β 0 = 1 from β.one_of_mem_closedBall (by simp [β])]; norm_num
  set m₁ := ∫ x, β x
  set m₂ := ∫ x, β x ^ 2
  refine ⟨m₁ / m₂, div_pos h1 h2, fun d₁ d₂ L hd₁ hd₂ ↦ ?_⟩
  set b := m₁ / m₂ * (d₂ / d₁) with hb
  have hb0 : 0 < b := by positivity
  set w := d₁ / (b * m₁) with hw
  have hw0 : 0 < w := by positivity
  set x₀ := L + 2 * w with hx₀
  have hint : ∀ f : ℝ → ℝ, ∫ x, f ((x - x₀) / w) = w * ∫ x, f x := fun f ↦ by
    rw [integral_sub_right_eq_self (fun x ↦ f (x / w)) x₀, Measure.integral_comp_div, abs_of_pos hw0, smul_eq_mul]
  have hz : ∀ x, 2 * w ≤ |x - x₀| → β ((x - x₀) / w) = 0 := fun x hx ↦ by
    refine β.zero_of_le_dist ?_
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hw0]
    exact (le_div_iff₀ hw0).2 hx
  refine ⟨fun x ↦ b * β ((x - x₀) / w), contDiff_const.mul (β.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)),
    HasCompactSupport.intro (isCompact_Icc (a := x₀ - 2 * w) (b := x₀ + 2 * w)) fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ⟨mul_nonneg hb0.le β.nonneg, ?_⟩, ?_, ?_⟩
  · rw [hz x, mul_zero]
    by_contra! h
    have := abs_lt.1 h
    exact hx ⟨by linarith, by linarith⟩
  · simp only
    rw [hz x, mul_zero]
    rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · exact mul_le_of_le_one_right hb0.le β.le_one
  · rw [integral_const_mul, hint fun x ↦ β x, hw]
    field_simp
    rfl
  · simp only [mul_pow]
    rw [integral_const_mul, hint fun x ↦ β x ^ 2, hw, hb]
    field_simp
    rfl

/-! ### The cut profile -/

/-- **`h` is `a e^{-x²}`, cut off far away.** -/
structure IsCut (a R : ℝ) (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  compact : HasCompactSupport h
  eqOn : ∀ x, |x| ≤ R → h x = a * Real.exp (-x ^ 2)
  left : ∫ x in Iic (-R), h x = ∫ x in Iic (-R), a * Real.exp (-x ^ 2)
  left_sq : ∫ x in Iic (-R), h x ^ 2 = ∫ x in Iic (-R), (a * Real.exp (-x ^ 2)) ^ 2
  right_sq : ∫ x in Ioi R, h x ^ 2 = ∫ x in Ioi R, (a * Real.exp (-x ^ 2)) ^ 2
  total : ∫ x, h x = 0
  bound : ∃ b : ℝ, a * b < 1 ∧ ∀ x, |h x| ≤ a * Real.exp (-x ^ 2) ∨ |h x| ≤ b

private theorem setIntegral_pos_of {f : ℝ → ℝ} {s s' : Set ℝ} (hf : IntegrableOn f s) (h0 : ∀ x, 0 ≤ f x) (hss : s' ⊆ s)
    (hv : 0 < volume s') (hp : ∀ x ∈ s', 0 < f x) : 0 < ∫ x in s, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall h0) hf]
  exact hv.trans_le (measure_mono fun x hx ↦ ⟨(hp x hx).ne', hss hx⟩)

theorem integrable_gauss_sq (a : ℝ) : Integrable fun x : ℝ ↦ (a * Real.exp (-x ^ 2)) ^ 2 := by
  have h1 := (integrable_exp_neg_mul_sq two_pos).const_mul (a ^ 2)
  refine h1.congr (Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- **The cut profile exists**, for every `R` large. -/
theorem exists_isCut {a : ℝ} (ha : 1 < a) : ∃ R₁ : ℝ, ∀ R > R₁, ∃ h, IsCut a R h := by
  have ha0 : 0 < a := one_pos.trans ha
  obtain ⟨κ, hκ, hbox⟩ := exists_box
  set g : ℝ → ℝ := fun x ↦ a * Real.exp (-x ^ 2) with hg
  have g0 : ∀ x, 0 < g x := fun x ↦ by simp only [hg]; positivity
  have gc : ContDiff ℝ ∞ g := by simp only [hg]; fun_prop
  have gi : Integrable g := integrable_gauss a
  have gi2 : Integrable fun x ↦ g x ^ 2 := integrable_gauss_sq a
  have gneg : ∀ x, g (-x) = g x := fun x ↦ by simp [hg]
  have gmono : ∀ {x y}, 0 ≤ x → x ≤ y → g y ≤ g x := fun {x y} hx hxy ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) ha0.le
  have hG : 0 < ∫ x, g x := by
    rw [← setIntegral_univ]
    exact setIntegral_pos_of gi.integrableOn (fun x ↦ (g0 x).le) subset_rfl (by simp) fun x _ ↦ g0 x
  have hA₀ : 0 < ∫ x in Iic (0 : ℝ), g x := setIntegral_pos_of gi.integrableOn (fun x ↦ (g0 x).le) subset_rfl (by simp) fun x _ ↦ g0 x
  set G := ∫ x, g x
  set A₀ := ∫ x in Iic (0 : ℝ), g x
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -x ^ 2) atTop atBot := tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul a
  -- `g(R)` small
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show 0 < min (1 / (2 * a * (κ * 2))) (1 / (2 * a * (κ * (G / A₀)))) by positivity))
  refine ⟨max R₂ 0, fun R hR ↦ ?_⟩
  obtain ⟨hRR, hR0⟩ := max_lt_iff.1 hR
  obtain ⟨hs1, hs2⟩ := lt_min_iff.1 (hR₂ R hRR.le)
  rw [lt_div_iff₀ (by positivity)] at hs1 hs2
  -- the cutoff
  let χ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR0, lt_add_one R⟩
  have χ1 : ∀ x, |x| ≤ R → χ x = 1 := fun x hx ↦ χ.one_of_mem_closedBall (by simpa using hx)
  have χ0 : ∀ x, R + 1 ≤ |x| → χ x = 0 := fun x hx ↦ χ.zero_of_le_dist (by simpa using hx)
  have χn : ∀ x, 0 ≤ χ x := fun x ↦ χ.nonneg
  have χl : ∀ x, χ x ≤ 1 := fun x ↦ χ.le_one
  have χc : HasCompactSupport fun x ↦ χ x * g x := χ.hasCompactSupport.mul_right
  have χs : ContDiff ℝ ∞ fun x ↦ χ x * g x := χ.contDiff.mul gc
  have χi : Integrable fun x ↦ χ x * g x := χs.continuous.integrable_of_hasCompactSupport χc
  have χi2 : Integrable fun x ↦ (χ x * g x) ^ 2 :=
    (χs.continuous.pow 2).integrable_of_hasCompactSupport (χc.comp_left (g := fun y ↦ y ^ 2) (by simp))
  -- what is lost
  have e1 : ∀ x, g x - χ x * g x = (1 - χ x) * g x := fun x ↦ by ring
  have e2 : ∀ x, g x ^ 2 - (χ x * g x) ^ 2 = (1 - χ x) * (1 + χ x) * g x ^ 2 := fun x ↦ by ring
  have n1 : ∀ x, 0 ≤ g x - χ x * g x := fun x ↦ by rw [e1]; exact mul_nonneg (sub_nonneg.2 (χl x)) (g0 x).le
  have n2 : ∀ x, 0 ≤ g x ^ 2 - (χ x * g x) ^ 2 := fun x ↦ by
    rw [e2]; exact mul_nonneg (mul_nonneg (sub_nonneg.2 (χl x)) (by linarith [χn x])) (sq_nonneg _)
  have p1 : ∀ x, R + 1 ≤ |x| → 0 < g x - χ x * g x := fun x hx ↦ by rw [χ0 x hx]; simpa using g0 x
  have p2 : ∀ x, R + 1 ≤ |x| → 0 < g x ^ 2 - (χ x * g x) ^ 2 := fun x hx ↦ by rw [χ0 x hx, zero_mul, zero_pow two_ne_zero, sub_zero]; exact pow_pos (g0 x) 2
  have hl : ∀ x ∈ Iic (-(R + 1)), R + 1 ≤ |x| := fun x hx ↦ by rw [abs_of_nonpos (by linarith [mem_Iic.1 hx])]; linarith [mem_Iic.1 hx]
  have hr : ∀ x ∈ Ioi (R + 1), R + 1 ≤ |x| := fun x hx ↦ (mem_Ioi.1 hx).le.trans (le_abs_self x)
  have d1 : 0 < ∫ x in Iic (-R), (g x - χ x * g x) := setIntegral_pos_of (gi.sub χi).integrableOn n1
    (Iic_subset_Iic.2 (by linarith)) (by simp) fun x hx ↦ p1 x (hl x hx)
  have d2 : 0 < ∫ x in Iic (-R), (g x ^ 2 - (χ x * g x) ^ 2) := setIntegral_pos_of (gi2.sub χi2).integrableOn n2
    (Iic_subset_Iic.2 (by linarith)) (by simp) fun x hx ↦ p2 x (hl x hx)
  have d3 : 0 < ∫ x in Ioi R, (g x ^ 2 - (χ x * g x) ^ 2) := setIntegral_pos_of (gi2.sub χi2).integrableOn n2
    (Ioi_subset_Ioi (by linarith)) (by simp) fun x hx ↦ p2 x (hr x hx)
  set l₁ := ∫ x in Iic (-R), (g x - χ x * g x) with hl₁
  set l₂ := ∫ x in Iic (-R), (g x ^ 2 - (χ x * g x) ^ 2) with hl₂
  set r₂ := ∫ x in Ioi R, (g x ^ 2 - (χ x * g x) ^ 2) with hr₂
  set A := (∫ x, χ x * g x) + l₁ with hAdef
  have hA : A₀ ≤ A := by
    have h1 : ∫ x in Iic (0 : ℝ), χ x * g x ≤ ∫ x, χ x * g x := setIntegral_le_integral χi (Eventually.of_forall fun x ↦ mul_nonneg (χn x) (g0 x).le)
    have h2 : ∫ x in Iic (0 : ℝ), (g x - χ x * g x) = l₁ := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic (Iic_subset_Iic.2 (by linarith)) fun x hx ↦ ?_
      rw [χ1 x (abs_le.2 ⟨(not_le.1 hx.2).le, (mem_Iic.1 hx.1).trans hR0.le⟩)]; ring
    rw [integral_sub gi.integrableOn χi.integrableOn] at h2
    linarith
  have hA0 : 0 < A := hA₀.trans_le hA
  -- the sizes
  have q1 : l₂ ≤ 2 * g R * l₁ := by
    rw [hl₁, hl₂, ← integral_const_mul]
    refine setIntegral_mono_on (gi2.sub χi2).integrableOn ((gi.sub χi).const_mul _).integrableOn measurableSet_Iic fun x hx ↦ ?_
    have h1 : g x ≤ g R := by rw [← gneg x]; exact gmono hR0.le (by linarith [mem_Iic.1 hx])
    rw [e1, e2]
    have h2 : (1 + χ x) * g x ≤ 2 * g R := mul_le_mul (by linarith [χl x]) h1 (g0 x).le (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (sub_nonneg.2 (χl x)) (g0 x).le)
    linarith
  have q2 : r₂ ≤ g R * G := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := Ioi R) gi (Eventually.of_forall fun x ↦ (g0 x).le)) (g0 R).le)
    rw [hr₂, ← integral_const_mul]
    refine setIntegral_mono_on (gi2.sub χi2).integrableOn (gi.const_mul _).integrableOn measurableSet_Ioi fun x hx ↦ ?_
    have h1 : g x ≤ g R := gmono hR0.le (mem_Ioi.1 hx).le
    nlinarith [mul_le_mul_of_nonneg_right h1 (g0 x).le, sq_nonneg (χ x * g x)]
  have b1 : a * (κ * (l₂ / l₁)) < 1 := by
    have h1 : l₂ / l₁ ≤ 2 * g R := (div_le_iff₀ d1).2 q1
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos ha0 hκ).le
    linarith
  have b2 : a * (κ * (r₂ / A)) < 1 := by
    have h1 : r₂ / A ≤ g R * (G / A₀) := by
      rw [← mul_div_assoc]
      exact div_le_div₀ (mul_pos (g0 R) hG).le q2 hA₀ hA
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos ha0 hκ).le
    linarith
  obtain ⟨ψ₁, s1, c1, z1, k1, i1, j1⟩ := hbox l₁ l₂ (R + 1) d1 d2
  obtain ⟨ψ₂, s2, c2, z2, k2, i2, j2⟩ := hbox A r₂ (R + 1) hA0 d3
  have ii1 : Integrable ψ₁ := s1.continuous.integrable_of_hasCompactSupport c1
  have ii2 : Integrable ψ₂ := s2.continuous.integrable_of_hasCompactSupport c2
  have ij1 : Integrable fun x ↦ ψ₁ x ^ 2 := (s1.continuous.pow 2).integrable_of_hasCompactSupport (c1.comp_left (g := fun y ↦ y ^ 2) (by simp))
  have ij2 : Integrable fun x ↦ ψ₂ x ^ 2 := (s2.continuous.pow 2).integrable_of_hasCompactSupport (c2.comp_left (g := fun y ↦ y ^ 2) (by simp))
  -- the reflected bump is to the left, the other one to the right
  have t1 : ∀ x, -(R + 1) ≤ x → ψ₁ (-x) = 0 := fun x hx ↦ z1 _ (by linarith)
  have full : ∀ f : ℝ → ℝ, (∀ x ≤ R + 1, f x = 0) → ∫ x in Ioi R, f x = ∫ x, f x := fun f hf ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf x (by linarith [not_lt.1 (fun h ↦ hx (mem_Ioi.2 h))])
  refine ⟨fun x ↦ χ x * g x + ψ₁ (-x) - ψ₂ x, ⟨(χs.add (s1.comp contDiff_neg)).sub s2, ?_, fun x hx ↦ ?_, ?_, ?_, ?_, ?_, max (κ * (l₂ / l₁)) (κ * (r₂ / A)), ?_, fun x ↦ ?_⟩⟩
  · exact (χc.add (c1.comp_homeomorph (Homeomorph.neg ℝ))).sub c2
  · have h1 := abs_le.1 hx
    rw [χ1 x hx, t1 x (by linarith), z2 x (by linarith)]; simp [hg]
  · have h1 : ∫ x in Iic (-R), (χ x * g x + ψ₁ (-x) - ψ₂ x) = ∫ x in Iic (-R), (χ x * g x + ψ₁ (-x)) :=
      setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by rw [z2 x (by linarith [mem_Iic.1 hx])]; ring
    rw [h1, integral_add χi.integrableOn ii1.comp_neg.integrableOn, integral_comp_neg_Iic, neg_neg, full ψ₁ z1, i1, hl₁,
      integral_sub gi.integrableOn χi.integrableOn]
    ring
  · have h1 : ∫ x in Iic (-R), (χ x * g x + ψ₁ (-x) - ψ₂ x) ^ 2 = ∫ x in Iic (-R), ((χ x * g x) ^ 2 + ψ₁ (-x) ^ 2) :=
      setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        rw [z2 x (by linarith [mem_Iic.1 hx])]
        rcases le_total (-(R + 1)) x with h2 | h2
        · rw [t1 x h2]; ring
        · rw [χ0 x (hl x h2)]; ring
    rw [h1, integral_add χi2.integrableOn (ij1.comp_neg (f := fun x ↦ ψ₁ x ^ 2)).integrableOn, integral_comp_neg_Iic (-R) (fun x ↦ ψ₁ x ^ 2), neg_neg,
      full (fun x ↦ ψ₁ x ^ 2) (fun x hx ↦ by simp [z1 x hx]), j1, hl₂, integral_sub gi2.integrableOn χi2.integrableOn]
    ring
  · have h1 : ∫ x in Ioi R, (χ x * g x + ψ₁ (-x) - ψ₂ x) ^ 2 = ∫ x in Ioi R, ((χ x * g x) ^ 2 + ψ₂ x ^ 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [t1 x (by linarith [mem_Ioi.1 hx])]
        rcases le_total x (R + 1) with h2 | h2
        · rw [z2 x h2]; ring
        · rw [χ0 x (h2.trans (le_abs_self x))]; ring
    rw [h1, integral_add χi2.integrableOn ij2.integrableOn, full (fun x ↦ ψ₂ x ^ 2) (fun x hx ↦ by simp [z2 x hx]), j2, hr₂,
      integral_sub gi2.integrableOn χi2.integrableOn]
    ring
  · have h1 : ∫ x, (χ x * g x + ψ₁ (-x) - ψ₂ x) = (∫ x, (χ x * g x + ψ₁ (-x))) - ∫ x, ψ₂ x := integral_sub (χi.add ii1.comp_neg) ii2
    rw [h1, integral_add χi ii1.comp_neg, integral_neg_eq_self ψ₁, i1, i2]; ring
  · rcases max_choice (κ * (l₂ / l₁)) (κ * (r₂ / A)) with h1 | h1 <;> rw [h1] <;> assumption
  · rcases lt_or_ge |x| (R + 1) with h1 | h1
    · have h2 := abs_lt.1 h1
      rw [t1 x h2.1.le, z2 x h2.2.le, add_zero, sub_zero, abs_of_nonneg (mul_nonneg (χn x) (g0 x).le)]
      exact .inl (mul_le_of_le_one_left (g0 x).le (χl x))
    · right
      rw [χ0 x h1, zero_mul, zero_add]
      rcases le_total 0 x with h2 | h2
      · rw [abs_of_nonneg h2] at h1
        rw [t1 x (by linarith), zero_sub, abs_neg, abs_of_nonneg (k2 x).1]; exact (k2 x).2.trans (le_max_right _ _)
      · rw [abs_of_nonpos h2] at h1
        rw [z2 x (by linarith), sub_zero, abs_of_nonneg (k1 _).1]; exact (k1 _).2.trans (le_max_left _ _)

/-! ### The profile `φ̃` -/

private theorem interval_eq {R : ℝ} {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (hfg : ∀ x, |x| ≤ R → f x = g x)
    (hl : ∫ x in Iic (-R), f x = ∫ x in Iic (-R), g x) {x : ℝ} (hx : |x| ≤ R) : ∫ s in Iic x, f s = ∫ s in Iic x, g s := by
  have h1 := intervalIntegral.integral_Iic_sub_Iic (a := -R) (b := x) hf.integrableOn hf.integrableOn
  have h2 := intervalIntegral.integral_Iic_sub_Iic (a := -R) (b := x) hg.integrableOn hg.integrableOn
  have h3 : ∫ s in (-R)..x, f s = ∫ s in (-R)..x, g s := intervalIntegral.integral_congr fun s hs ↦ hfg s (by
    rw [uIcc_of_le (abs_le.1 hx).1] at hs
    exact abs_le.2 ⟨hs.1, hs.2.trans (abs_le.1 hx).2⟩)
  linarith

/-- `φ̃(x) = ∫_{-∞}^x h`. -/
def cutProfile (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in Iic x, h s

namespace IsCut

variable {a R : ℝ} {h : ℝ → ℝ} (H : IsCut a R h)
include H

theorem integrable : Integrable h := H.smooth.continuous.integrable_of_hasCompactSupport H.compact

theorem integrable_sq : Integrable fun x ↦ h x ^ 2 :=
  (H.smooth.continuous.pow 2).integrable_of_hasCompactSupport (H.compact.comp_left (g := fun y ↦ y ^ 2) (by simp))

theorem hasDerivAt (x : ℝ) : HasDerivAt (cutProfile h) (h x) x := by
  have e : cutProfile h = fun s ↦ (∫ x in Iic (0 : ℝ), h x) + ∫ x in (0 : ℝ)..s, h x := by
    funext s
    rw [← intervalIntegral.integral_Iic_sub_Iic H.integrable.integrableOn H.integrable.integrableOn, cutProfile]
    ring
  have hc := H.smooth.continuous
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _

theorem deriv_eq : deriv (cutProfile h) = h := funext fun x ↦ (H.hasDerivAt x).deriv

theorem contDiff : ContDiff ℝ ∞ (cutProfile h) := contDiff_infty_iff_deriv.2 ⟨fun x ↦ (H.hasDerivAt x).differentiableAt, by rw [H.deriv_eq]; exact H.smooth⟩

theorem isProfile : IsProfile (cutProfile h) (cutProfile h) :=
  .of_integrable H.contDiff H.contDiff (by simpa only [H.deriv_eq] using H.integrable_sq) (by simpa only [H.deriv_eq] using H.integrable_sq)

/-- **`φ̃` and `φ̃'` vanish far away**, since `∫ h = 0`. -/
theorem exists_eq_zero : ∃ L : ℝ, ∀ x, L < |x| → cutProfile h x = 0 ∧ h x = 0 := by
  obtain ⟨L, hL⟩ := H.compact.isCompact.isBounded.subset_closedBall 0
  have hz : ∀ x, L < |x| → h x = 0 := fun x hx ↦ by
    by_contra hne
    have := hL (subset_tsupport _ (Function.mem_support.2 hne))
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    exact absurd hx (not_lt.2 this)
  refine ⟨L, fun x hx ↦ ⟨?_, hz x hx⟩⟩
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hz y ((hx.trans (not_le.1 hy)).trans_le (le_abs_self y))).trans H.total
  · rw [abs_of_nonpos h0] at hx
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hz y (by rw [abs_of_nonpos ((mem_Iic.1 hy).trans h0)]; linarith [mem_Iic.1 hy])

/-- **On `[-R, R]`, `φ̃ = φ`.** -/
theorem profile_eq {x : ℝ} (hx : |x| ≤ R) : cutProfile h x = gaussProfile a x :=
  interval_eq H.integrable (integrable_gauss a) H.eqOn H.left hx

theorem deriv_eq_of_le {x : ℝ} (hx : |x| ≤ R) : deriv (cutProfile h) x = deriv (gaussProfile a) x := by
  rw [H.deriv_eq, deriv_gaussProfile, H.eqOn x hx]

/-- On `[-R, R]` the integrals `∫_{-∞}^x φ̃'²` and `∫_{-∞}^x φ'²` are equal. -/
theorem leftTail_eq {x : ℝ} (hx : |x| ≤ R) : ∫ s in Iic x, deriv (cutProfile h) s ^ 2 = ∫ s in Iic x, deriv (gaussProfile a) s ^ 2 := by
  simp only [H.deriv_eq, deriv_gaussProfile]
  exact interval_eq H.integrable_sq (integrable_gauss_sq a) (fun x hx ↦ by simp only [H.eqOn x hx]) H.left_sq hx

theorem integral_sq_eq (hR : 0 ≤ R) : ∫ s, deriv (cutProfile h) s ^ 2 = ∫ s, deriv (gaussProfile a) s ^ 2 := by
  have h1 := H.leftTail_eq (x := R) (by rw [abs_of_nonneg hR])
  have h2 := H.right_sq
  simp only [H.deriv_eq, deriv_gaussProfile] at h1 ⊢
  have e : ∀ f : ℝ → ℝ, Integrable f → (∫ x in Iic R, f x) + ∫ x in Ioi R, f x = ∫ x, f x := fun f hf ↦ by
    rw [← compl_Iic]; exact integral_add_compl measurableSet_Iic hf
  rw [← e _ H.integrable_sq, ← e _ (integrable_gauss_sq a), h1, h2]

/-- On `[-R, R]` the integrals `∫_x^∞ φ̃'²` and `∫_x^∞ φ'²` are equal. -/
theorem rightTail_eq (hR : 0 ≤ R) {x : ℝ} (hx : |x| ≤ R) : rightTail (cutProfile h) x = rightTail (gaussProfile a) x := by
  have h1 := H.leftTail_eq hx
  have h2 := H.integral_sq_eq hR
  have e : ∀ f : ℝ → ℝ, Integrable f → (∫ s in Iic x, f s) + ∫ s in Ioi x, f s = ∫ s, f s := fun f hf ↦ by
    rw [← compl_Iic]; exact integral_add_compl measurableSet_Iic hf
  have i1 : Integrable fun s ↦ deriv (cutProfile h) s ^ 2 := by simpa only [H.deriv_eq] using H.integrable_sq
  have i2 : Integrable fun s ↦ deriv (gaussProfile a) s ^ 2 := by simpa only [deriv_gaussProfile] using integrable_gauss_sq a
  have h3 := e _ i1
  have h4 := e _ i2
  simp only [rightTail]
  linarith

/-- **`φ̃` satisfies `IsBump`, with the radius of the Gaussian**, for `R ≥ r₀`. -/
theorem isBump (ha : 1 < a) (hr : bumpRadius a ≤ R) : IsBump (cutProfile h) (bumpRadius a) := by
  have B := isBump_gaussProfile ha
  have ha0 : 0 < a := one_pos.trans ha
  have key : ∀ x, |x| ≤ bumpRadius a → deriv (cutProfile h) x = deriv (gaussProfile a) x := fun x hx ↦ H.deriv_eq_of_le (hx.trans hr)
  have hdisc : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 < bumpRadius a ^ 2 → |x| ≤ bumpRadius a := fun {x y} h1 ↦ abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) B.pos.le
  refine ⟨H.isProfile, by simpa only [H.deriv_eq] using H.integrable_sq, B.pos, fun x hx ↦ by rw [key x hx.le]; exact B.deriv_pos x hx, fun x hx y hy hxy ↦ ?_,
    fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · simp only
    rw [key x (by rw [abs_of_nonneg hx.1]; exact hx.2), key y (by rw [abs_of_nonneg hy.1]; exact hy.2)]
    exact B.anti hx hy hxy
  · have h1 := B.outside x y hxy
    simp only [deriv_gaussProfile] at h1
    rw [H.deriv_eq]
    obtain ⟨b, hb, hbd⟩ := H.bound
    set gx := a * Real.exp (-x ^ 2) with hgx
    set gy := a * Real.exp (-y ^ 2) with hgy
    have hle : ∀ z : ℝ, a * Real.exp (-z ^ 2) ≤ a := fun z ↦ mul_le_of_le_one_right ha0.le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg z]))
    have hgx0 : 0 < gx := by positivity
    have hgy0 : 0 < gy := by positivity
    have h2 : |h x| * |h y| < 1 := by
      have hb' : ∀ z, |h z| ≤ b → b < 1 := fun z hz ↦ by nlinarith [(abs_nonneg (h z)).trans hz]
      rcases hbd x with h3 | h3 <;> rcases hbd y with h4 | h4
      · refine (mul_le_mul h3 h4 (abs_nonneg _) hgx0.le).trans_lt ?_
        rw [← mul_pow] at h1
        exact (sq_lt_one_iff₀ (mul_pos hgx0 hgy0).le).1 h1
      · exact (mul_le_mul (h3.trans (hle x)) h4 (abs_nonneg _) ha0.le).trans_lt hb
      · refine (mul_le_mul h3 (h4.trans (hle y)) (abs_nonneg _) ((abs_nonneg _).trans h3)).trans_lt ?_
        rwa [mul_comm]
      · refine (mul_le_mul h3 h4 (abs_nonneg _) ((abs_nonneg _).trans h3)).trans_lt ?_
        nlinarith [hb' x h3, (abs_nonneg (h x)).trans h3]
    rw [← mul_pow, ← sq_abs, abs_mul]
    exact pow_lt_one₀ (by positivity) h2 two_ne_zero
  · rw [key x (hdisc hxy), key y (hdisc (by rwa [add_comm] at hxy))]
    exact B.inside x y hxy

end IsCut

end BornInfeld

end Quasilinear

end Lorentz
