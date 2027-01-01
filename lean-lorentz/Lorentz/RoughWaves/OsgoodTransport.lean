import Lorentz.Osgood.Modulus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A transport in dimension `1 + 1` whose velocity has an Osgood modulus in space: an estimate in `L¹`

Programme target `T-lor-waves-log-lipschitz` (`programme/roadmap.toml`), the analysis of result R13 of `programme/pde/atlas.toml`. **No label is marked**: there is no paper and no ledger.

* **`abs_integral_mul_deriv_le`**: if `f` has the modulus `C ω` and `G` is zero at the ends of `[-X, X]`, `|∫ f G'| ≤ C ω(∫|G|) (1 + ∫|G'|)`. One replaces `f` by its mean on `[x, x + δ]`, and takes `δ = ∫|G|`.
* `sat s = s²/(1 + s²)`: bounded, with a bounded derivative, zero at `0` only.
* `capWeight k μ (t, x) = g(k - t - μ x²)`, `g(s) = e^{-1/s}` for `s > 0`: a weight which does not increase along `(1, f)` where `2 μ |x f| ≤ 1`.
* **`exists_transport_small`**: let `w` be `0` at the time `-k`, with `|∂_x w| ≤ P`, `|∂_t w + f ∂_x w| ≤ η P` and `∫∫P ≤ M`. If `f` has in `x` the modulus `C ω`, where `∫₀ ds/ω = ∞`, then `∫ χ sat(w) dx` is
  small at each time if `η` is small, and `η` depends on `C`, `M`, `k`, `μ`, `X` only.

## The proof

`E(t) = ∫ χ sat(w) dx` satisfies `E' ≤ C ω(E) (A + p(t)) + η p(t)`, `p(t) = ∫ P dx`. **The scale `δ` at the time `t` is `E(t)`.** With one scale `ε` for all the times one would have `E' ≤ C (ω(ε)/ε) E + C ω(ε) p`, and
the condition `ω(ε) exp(T ω(ε)/ε) → 0` in place of Osgood's. The end is Osgood's lemma with the time `∫ (A + p)`. No flow, no measure, no concavity of `ω`.

## SCOPE (disclosed)

* One space variable. `w` is of class `C¹`; the error `η P` is that of a mollified solution. The modulus is asked in `x` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory intervalIntegral

noncomputable section

namespace Lorentz.RoughWaves

local notation "ℝ²" => ℝ × ℝ

variable {ω : ℝ → ℝ} {C : ℝ}

/-! ### One variable -/

/-- A function with a modulus is continuous. -/
theorem continuous_of_modulus (hω : IsModulus ω) {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ C * ω |x - y|) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have h1 : Tendsto (fun y ↦ C * ω |y - x|) (𝓝 x) (𝓝 0) := by
    have h2 : Continuous fun y ↦ C * ω |y - x| := (hω.continuous_abs.comp (continuous_id.sub continuous_const)).const_mul C
    simpa [hω.zero] using h2.tendsto x
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun y ↦ hf y x) h1

/-- **`|∫ f G'| ≤ C ω(∫|G|) (1 + ∫|G'|)`** on `[-X, X]`, for `f` of modulus `C ω` and `G` of class `C¹`, zero at the ends. -/
theorem abs_integral_mul_deriv_le (hω : IsModulus ω) (hC : 0 ≤ C) {f : ℝ → ℝ} (hf : ∀ x y, |f x - f y| ≤ C * ω |x - y|) {X : ℝ} (hX : 0 ≤ X)
    {G G' : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : Continuous G') (h1 : G (-X) = 0) (h2 : G X = 0) :
    |∫ x in -X..X, f x * G' x| ≤ C * ω (∫ x in -X..X, |G x|) * (1 + ∫ x in -X..X, |G' x|) := by
  have hfc := continuous_of_modulus hω hf
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x ↦ (hG x).continuousAt
  have hXX : -X ≤ X := by linarith
  set N := ∫ x in -X..X, |G x| with hN
  set N' := ∫ x in -X..X, |G' x| with hN'
  have hN0 : 0 ≤ N := integral_nonneg hXX fun _ _ ↦ abs_nonneg _
  have hN'0 : 0 ≤ N' := integral_nonneg hXX fun _ _ ↦ abs_nonneg _
  have key : ∀ δ > 0, |∫ x in -X..X, f x * G' x| ≤ C * ω δ * N' + C * ω δ / δ * N := fun δ hδ ↦ by
    have hωδ := hω.nonneg hδ.le
    set m : ℝ → ℝ := fun x ↦ δ⁻¹ * ∫ y in x..x + δ, f y with hm
    have hmd : ∀ x, HasDerivAt m (δ⁻¹ * (f (x + δ) - f x)) x := fun x ↦ by
      have e1 : ∀ x, ∫ y in x..x + δ, f y = (∫ y in (0 : ℝ)..x + δ, f y) - ∫ y in (0 : ℝ)..x, f y := fun x ↦
        (integral_interval_sub_left (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)).symm
      have e2 : ∀ x, HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, f y) (f x) x := fun x ↦ integral_hasDerivAt_right (hfc.intervalIntegrable _ _)
        (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt
      have e3 : HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x + δ, f y) (f (x + δ)) x := by
        simpa using (e2 (x + δ)).comp_add_const x δ
      simp only [hm, e1]
      exact (e3.sub (e2 x)).const_mul _
    have hm'c : Continuous fun x ↦ δ⁻¹ * (f (x + δ) - f x) := by fun_prop
    have hmc : Continuous m := continuous_iff_continuousAt.2 fun x ↦ (hmd x).continuousAt
    have b1 : ∀ x, |f x - m x| ≤ C * ω δ := fun x ↦ by
      have e1 : f x - m x = δ⁻¹ * ∫ y in x..x + δ, (f x - f y) := by
        rw [integral_sub (by simp) (hfc.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, hm]
        field_simp; ring
      have e2 : ‖∫ y in x..x + δ, (f x - f y)‖ ≤ C * ω δ * |x + δ - x| := norm_integral_le_of_norm_le_const fun y hy ↦ by
        rw [uIoc_of_le (by linarith)] at hy
        refine (hf x y).trans (mul_le_mul_of_nonneg_left (hω.monotoneOn (mem_Ici.2 (abs_nonneg _)) hδ.le ?_) hC)
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      rw [e1, abs_mul, abs_of_pos (inv_pos.2 hδ), inv_mul_le_iff₀ hδ]
      rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hδ] at e2
      linarith
    have b2 : ∀ x, |δ⁻¹ * (f (x + δ) - f x)| ≤ C * ω δ / δ := fun x ↦ by
      have e1 := hf (x + δ) x
      rw [add_sub_cancel_left, abs_of_pos hδ] at e1
      rw [abs_mul, abs_of_pos (inv_pos.2 hδ), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right e1 hδ.le
    have e1 : ∫ x in -X..X, m x * G' x = -∫ x in -X..X, δ⁻¹ * (f (x + δ) - f x) * G x := by
      rw [integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hmd x) (fun x _ ↦ hG x) (hm'c.intervalIntegrable _ _) (hG'.intervalIntegrable _ _), h1, h2]
      ring
    have e2 : ∫ x in -X..X, f x * G' x = (∫ x in -X..X, (f x - m x) * G' x) + ∫ x in -X..X, m x * G' x := by
      refine Eq.trans (integral_congr fun x _ ↦ ?_) (integral_add (((hfc.sub hmc).mul hG').intervalIntegrable _ _) ((hmc.mul hG').intervalIntegrable _ _))
      change f x * G' x = (f x - m x) * G' x + m x * G' x; ring
    have e3 : |∫ x in -X..X, (f x - m x) * G' x| ≤ C * ω δ * N' := by
      rw [← intervalIntegral.integral_const_mul]
      refine (abs_integral_le_integral_abs hXX).trans (integral_mono_on hXX ((((hfc.sub hmc).mul hG').abs).intervalIntegrable _ _)
        ((hG'.abs.const_mul _).intervalIntegrable _ _) fun x _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (b1 x) (abs_nonneg _)
    have e4 : |∫ x in -X..X, δ⁻¹ * (f (x + δ) - f x) * G x| ≤ C * ω δ / δ * N := by
      rw [← intervalIntegral.integral_const_mul]
      refine (abs_integral_le_integral_abs hXX).trans (integral_mono_on hXX (((hm'c.mul hGc).abs).intervalIntegrable _ _)
        ((hGc.abs.const_mul _).intervalIntegrable _ _) fun x _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (b2 x) (abs_nonneg _)
    rw [e2, e1]
    refine (abs_add_le _ _).trans (add_le_add e3 ?_)
    rwa [abs_neg]
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0, hω.zero, mul_zero, zero_mul]
    have h3 : Tendsto (fun δ ↦ C * ω δ * N') (𝓝[>] 0) (𝓝 0) := by
      have h4 : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
        have := (hω.continuousOn 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
        rwa [hω.zero] at this
      simpa using (h4.const_mul C).mul_const N'
    refine ge_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have := key δ hδ
    rwa [← h0, mul_zero, add_zero] at this
  · refine (key N h0).trans_eq ?_
    field_simp
    ring

/-! ### The function `s²/(1 + s²)` -/

/-- `s²/(1 + s²)`. -/
def sat (s : ℝ) : ℝ := s ^ 2 / (1 + s ^ 2)

/-- Its derivative. -/
def sat' (s : ℝ) : ℝ := 2 * s / (1 + s ^ 2) ^ 2

theorem sat_zero : sat 0 = 0 := by simp [sat]
theorem sat_nonneg (s : ℝ) : 0 ≤ sat s := by unfold sat; positivity
theorem sat_le_one (s : ℝ) : sat s ≤ 1 := by unfold sat; rw [div_le_one (by positivity)]; linarith
theorem sat_eq_zero {s : ℝ} (h : sat s = 0) : s = 0 := by
  rcases div_eq_zero_iff.1 h with h | h
  · simpa using h
  · nlinarith [sq_nonneg s]
theorem contDiff_sat : ContDiff ℝ 1 sat := by
  unfold sat; exact (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun s ↦ by positivity
theorem hasDerivAt_sat (s : ℝ) : HasDerivAt sat (sat' s) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  refine (h1.div (h1.const_add 1) (by positivity)).congr_deriv ?_
  unfold sat'; congr 1; ring
theorem abs_sat'_le (s : ℝ) : |sat' s| ≤ 1 := by
  unfold sat'
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + s ^ 2) ^ 2), div_le_one (by positivity), abs_le]
  constructor <;> nlinarith [sq_nonneg (s - 1), sq_nonneg (s + 1), sq_nonneg (s ^ 2), sq_nonneg s]
theorem abs_sat_sub_le (a b : ℝ) : |sat a - sat b| ≤ |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := sat) (f' := sat') (C := 1) (x := b) (y := a)
    (fun s _ ↦ (hasDerivAt_sat s).hasDerivWithinAt) (fun s _ ↦ abs_sat'_le s) trivial trivial
  simpa using this
theorem sat_half_add_le (a b : ℝ) : sat ((a + b) / 2) ≤ sat a + sat b := by
  have key : ∀ a b : ℝ, a ^ 2 ≤ b ^ 2 → sat a ≤ sat b := fun a b h ↦ by
    unfold sat; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rcases le_total (a ^ 2) (b ^ 2) with h | h
  · have := key ((a + b) / 2) b (by nlinarith [sq_nonneg (a - b)]); linarith [sat_nonneg a]
  · have := key ((a + b) / 2) a (by nlinarith [sq_nonneg (a - b)]); linarith [sat_nonneg b]

/-! ### The weight -/

/-- `g(k - t - μ x²)`, with `g(s) = e^{-1/s}` for `s > 0` and `0` for `s ≤ 0`. -/
def capWeight (k μ : ℝ) (z : ℝ²) : ℝ := expNegInvGlue (k - z.1 - μ * z.2 ^ 2)

section Weight

variable {k μ : ℝ} {z : ℝ²}

theorem contDiff_capWeight : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (capWeight k μ) :=
  expNegInvGlue.contDiff.comp ((contDiff_const.sub contDiff_fst).sub (contDiff_const.mul (contDiff_snd.pow 2)))

theorem capWeight_nonneg (z : ℝ²) : 0 ≤ capWeight k μ z := expNegInvGlue.nonneg _
theorem capWeight_le_one (z : ℝ²) : capWeight k μ z ≤ 1 := by
  unfold capWeight expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))
theorem capWeight_pos (h : z.1 + μ * z.2 ^ 2 < k) : 0 < capWeight k μ z := expNegInvGlue.pos_of_pos (by linarith)
theorem capWeight_eq_zero (h : k ≤ z.1 + μ * z.2 ^ 2) : capWeight k μ z = 0 := expNegInvGlue.zero_of_nonpos (by linarith)

theorem fderiv_capWeight (z v : ℝ²) :
    fderiv ℝ (capWeight k μ) z v = -(deriv expNegInvGlue (k - z.1 - μ * z.2 ^ 2) * (v.1 + 2 * μ * z.2 * v.2)) := by
  have h1 : HasDerivAt expNegInvGlue (deriv expNegInvGlue (k - z.1 - μ * z.2 ^ 2)) (k - z.1 - μ * z.2 ^ 2) :=
    (((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero) _).hasDerivAt
  have h2 : HasFDerivAt (fun z : ℝ² ↦ k - z.1 - μ * z.2 ^ 2)
      (-ContinuousLinearMap.fst ℝ ℝ ℝ - μ • (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    have h3 : HasFDerivAt (fun z : ℝ² ↦ z.2 ^ 2) ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_sub k).sub (h3.const_mul μ)
  have h3 := (h1.comp_hasFDerivAt z h2).fderiv
  change fderiv ℝ (expNegInvGlue ∘ fun z : ℝ² ↦ k - z.1 - μ * z.2 ^ 2) z v = _
  rw [h3]
  simp
  ring

/-- The weight does not increase along `(1, f)`. -/
theorem fderiv_capWeight_nonpos {f : ℝ} (h : 2 * μ * |z.2| * |f| ≤ 1) (hμ : 0 ≤ μ) : fderiv ℝ (capWeight k μ) z (1, f) ≤ 0 := by
  rw [fderiv_capWeight]
  have h1 : 0 ≤ deriv expNegInvGlue (k - z.1 - μ * z.2 ^ 2) := expNegInvGlue.monotone.deriv_nonneg
  have h2 : |2 * μ * z.2 * f| ≤ 1 := by rwa [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * μ)]
  exact neg_nonpos.2 (mul_nonneg h1 (by have := (abs_le.1 h2).1; simp only; linarith))

end Weight

/-! ### The estimate -/

/-- **The estimate.** For a modulus with `∫₀ ds/ω = ∞` and `r₀ > 0` there is `η > 0` such that `∫ χ sat(w) dx ≤ r₀` at each time `t ∈ [-k, k]`, for each velocity `f` of modulus `C ω` in `x`, bounded by `F`, and each `w` which is
`0` at the time `-k` and satisfies, where the weight `χ` is positive, `|∂_x w| ≤ P` and `|∂_t w + f ∂_x w| ≤ η P`, with `∫∫P ≤ M`. -/
theorem exists_transport_small (hω : IsModulus ω) (hO : Osgood ω) (hC : 0 < C) {F M k μ X : ℝ} (hk : 0 < k) (hμ : 0 ≤ μ) (hX : 0 < X)
    (hμX : 2 * k ≤ μ * X ^ 2) (hμF : 2 * μ * X * F ≤ 1) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ η > 0, ∀ (f : ℝ → ℝ → ℝ) (w P : ℝ² → ℝ), (∀ t ∈ Icc (-k) k, ∀ x y, |f t x - f t y| ≤ C * ω |x - y|) →
      (∀ t ∈ Icc (-k) k, ∀ x, |f t x| ≤ F) → ContDiff ℝ 1 w → Continuous P → (∀ z, 0 ≤ P z) → (∫ t in -k..k, ∫ x in -X..X, P (t, x)) ≤ M →
      (∀ x ∈ Icc (-X) X, w (-k, x) = 0) →
      (∀ t ∈ Icc (-k) k, ∀ x ∈ Icc (-X) X, t + μ * x ^ 2 < k → |fderiv ℝ w (t, x) (0, 1)| ≤ P (t, x) ∧ |fderiv ℝ w (t, x) (1, f t x)| ≤ η * P (t, x)) →
      ∀ t ∈ Icc (-k) k, ∫ x in -X..X, capWeight k μ (t, x) * sat (w (t, x)) ≤ r₀ := by
  have hXX : -X ≤ X := by linarith
  have hkk : -k ≤ k := by linarith
  -- a bound for the derivative of the weight
  have hχ := contDiff_capWeight (k := k) (μ := μ)
  have hχd : Continuous fun z : ℝ² ↦ fderiv ℝ (capWeight k μ) z (0, 1) := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨A, hA⟩ := ((isCompact_Icc (a := -k) (b := k)).prod (isCompact_Icc (a := -X) (b := X))).exists_bound_of_continuousOn hχd.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA (0, 0) ⟨⟨by linarith, hk.le⟩, ⟨by linarith, hX.le⟩⟩)
  set A₁ := 2 + A * (X - -X) with hA₁
  have hA₁0 : 2 ≤ A₁ := by have : 0 ≤ A * (X - -X) := mul_nonneg hA0 (by linarith); linarith
  obtain ⟨η, hη, hL⟩ := hω.exists_osgoodTime_ge hO hC (A₁ * (k - -k) + M) hr₀
  refine ⟨η, hη, fun f w P hf hF hw hP hP0 hM hw0 hwP ↦ ?_⟩
  have hL := hL η ⟨hη, le_rfl⟩
  -- the product
  set G : ℝ² → ℝ := fun z ↦ capWeight k μ z * sat (w z) with hG
  have hGC : ContDiff ℝ 1 G := (hχ.of_le (by norm_cast)).mul (contDiff_sat.comp hw)
  have hG' : ∀ z v, fderiv ℝ G z v = capWeight k μ z * (sat' (w z) * fderiv ℝ w z v) + sat (w z) * fderiv ℝ (capWeight k μ) z v := fun z v ↦ by
    have h1 := ((hasDerivAt_sat (w z)).comp_hasFDerivAt z ((hw.differentiable one_ne_zero) z).hasFDerivAt)
    have h2 := (((hχ.differentiable (by simp)) z).hasFDerivAt.mul h1).fderiv
    have h3 : fderiv ℝ G z = _ := h2
    rw [h3]; simp
  have hGv : ∀ v, Continuous fun z ↦ fderiv ℝ G z v := fun v ↦ (hGC.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hGd : ∀ z, HasFDerivAt G (fderiv ℝ G z) z := fun z ↦ ((hGC.differentiable one_ne_zero) z).hasFDerivAt
  have hGx : ∀ t x, HasDerivAt (fun x ↦ G (t, x)) (fderiv ℝ G (t, x) (0, 1)) x := fun t x ↦
    (hGd (t, x)).comp_hasDerivAt (f := fun x ↦ ((t, x) : ℝ²)) x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have hGt : ∀ t x, HasDerivAt (fun t ↦ G (t, x)) (fderiv ℝ G (t, x) (1, 0)) t := fun t x ↦
    (hGd (t, x)).comp_hasDerivAt (f := fun t ↦ ((t, x) : ℝ²)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hc2 : ∀ {h : ℝ² → ℝ}, Continuous h → ∀ t, Continuous fun x ↦ h (t, x) := fun h t ↦ h.comp (by fun_prop)
  have hG0 : ∀ z, 0 ≤ G z := fun z ↦ mul_nonneg (capWeight_nonneg z) (sat_nonneg _)
  have hzero : ∀ z : ℝ², k ≤ z.1 + μ * z.2 ^ 2 → capWeight k μ z = 0 ∧ ∀ v, fderiv ℝ (capWeight k μ) z v = 0 := fun z hz ↦ by
    have h1 := capWeight_eq_zero hz
    refine ⟨h1, fun v ↦ ?_⟩
    have h2 : IsLocalMin (capWeight k μ) z := Eventually.of_forall fun y ↦ by rw [h1]; exact capWeight_nonneg y
    rw [h2.fderiv_eq_zero]; rfl
  -- the two pointwise bounds
  have hb1 : ∀ t ∈ Icc (-k) k, ∀ x ∈ Icc (-X) X, |fderiv ℝ G (t, x) (0, 1)| ≤ A + P (t, x) := fun t ht x hx ↦ by
    rw [hG']
    rcases lt_or_ge (t + μ * x ^ 2) k with h | h
    · have e1 := (hwP t ht x hx h).1
      have e2 := hA (t, x) ⟨ht, hx⟩
      rw [Real.norm_eq_abs] at e2
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (capWeight_nonneg _), abs_of_nonneg (sat_nonneg _)]
      have e3 : |sat' (w (t, x))| * |fderiv ℝ w (t, x) (0, 1)| ≤ P (t, x) := (mul_le_of_le_one_left (abs_nonneg _) (abs_sat'_le _)).trans e1
      have e4 : capWeight k μ (t, x) * (|sat' (w (t, x))| * |fderiv ℝ w (t, x) (0, 1)|) ≤ P (t, x) :=
        (mul_le_of_le_one_left (by positivity) (capWeight_le_one _)).trans e3
      have e5 := (mul_le_of_le_one_left (abs_nonneg _) (sat_le_one (w (t, x)))).trans e2
      linarith
    · obtain ⟨e1, e2⟩ := hzero (t, x) h
      rw [e1, e2, zero_mul, mul_zero, add_zero, abs_zero]
      exact add_nonneg hA0 (hP0 _)
  have hb2 : ∀ t ∈ Icc (-k) k, ∀ x ∈ Icc (-X) X, fderiv ℝ G (t, x) (1, 0) ≤ -(f t x * fderiv ℝ G (t, x) (0, 1)) + η * P (t, x) := fun t ht x hx ↦ by
    have e0 : fderiv ℝ G (t, x) (1, f t x) = fderiv ℝ G (t, x) (1, 0) + f t x * fderiv ℝ G (t, x) (0, 1) := by
      rw [show ((1, f t x) : ℝ²) = (1, 0) + f t x • (0, 1) by simp, map_add, map_smul, smul_eq_mul]
    have e6 : fderiv ℝ G (t, x) (1, f t x) ≤ η * P (t, x) := by
      rw [hG']
      rcases lt_or_ge (t + μ * x ^ 2) k with h | h
      · have e1 := (hwP t ht x hx h).2
        have e2 : fderiv ℝ (capWeight k μ) (t, x) (1, f t x) ≤ 0 := by
          refine fderiv_capWeight_nonpos ?_ hμ
          refine le_trans ?_ hμF
          have h1 : |x| ≤ X := abs_le.2 hx
          have h2 := hF t ht x
          change 2 * μ * |x| * |f t x| ≤ _
          gcongr
        have e3 : sat' (w (t, x)) * fderiv ℝ w (t, x) (1, f t x) ≤ η * P (t, x) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sat'_le _)).trans e1
        have e4 : capWeight k μ (t, x) * (sat' (w (t, x)) * fderiv ℝ w (t, x) (1, f t x)) ≤ η * P (t, x) :=
          (mul_le_mul_of_nonneg_left e3 (capWeight_nonneg _)).trans (mul_le_of_le_one_left (mul_nonneg hη.le (hP0 _)) (capWeight_le_one _))
        have e5 := mul_nonpos_of_nonneg_of_nonpos (sat_nonneg (w (t, x))) e2
        linarith
      · obtain ⟨e1, e2⟩ := hzero (t, x) h
        rw [e1, e2, zero_mul, mul_zero, add_zero]
        exact mul_nonneg hη.le (hP0 _)
    linarith
  -- the function `E`
  set E : ℝ → ℝ := fun t ↦ ∫ x in -X..X, G (t, x) with hE
  set p : ℝ → ℝ := fun t ↦ ∫ x in -X..X, P (t, x) with hp
  have hpc : Continuous p := continuous_parametric_intervalIntegral_of_continuous' (f := fun t x ↦ P (t, x)) hP _ _
  have hp0 : ∀ t, 0 ≤ p t := fun t ↦ integral_nonneg hXX fun x _ ↦ hP0 _
  have hE0 : ∀ t, 0 ≤ E t := fun t ↦ integral_nonneg hXX fun x _ ↦ hG0 _
  have hEd : ∀ t, HasDerivAt E (∫ x in -X..X, fderiv ℝ G (t, x) (1, 0)) t := fun t ↦ by
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod (isCompact_Icc (a := -X) (b := X))).exists_bound_of_continuousOn (hGv (1, 0)).continuousOn
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x ↦ G (t, x)) (F' := fun t x ↦ fderiv ℝ G (t, x) (1, 0)) (bound := fun _ ↦ B)
      (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)) (Eventually.of_forall fun s ↦ (hc2 hGC.continuous s).aestronglyMeasurable)
      ((hc2 hGC.continuous t).intervalIntegrable _ _) (hc2 (hGv _) t).aestronglyMeasurable (Eventually.of_forall fun x hx s hs ↦ ?_) (by simp)
      (Eventually.of_forall fun x _ s _ ↦ hGt s x)).2
    rw [uIoc_of_le hXX] at hx
    exact hB (s, x) ⟨hs, Ioc_subset_Icc_self hx⟩
  have hEineq : ∀ t ∈ Icc (-k) k, (∫ x in -X..X, fderiv ℝ G (t, x) (1, 0)) ≤ (A₁ + p t) * (C * ω |E t| + η) := fun t ht ↦ by
    have hfc := continuous_of_modulus hω (hf t ht)
    have hGx' := hc2 (hGv (0, 1)) t
    have hX2 : ∀ x : ℝ, x ^ 2 = X ^ 2 → G (t, x) = 0 := fun x hx ↦ by
      have : capWeight k μ (t, x) = 0 := capWeight_eq_zero (by simp only [hx]; linarith [ht.1])
      simp only [hG, this, zero_mul]
    have e1 := abs_integral_mul_deriv_le hω hC.le (hf t ht) hX.le (hGx t) hGx' (hX2 _ (by ring)) (hX2 _ rfl)
    have e2 : ∫ x in -X..X, |G (t, x)| = E t := integral_congr fun x _ ↦ abs_of_nonneg (hG0 _)
    have e3 : ∫ x in -X..X, |fderiv ℝ G (t, x) (0, 1)| ≤ A * (X - -X) + p t := by
      have e4 : ∫ x in -X..X, (A + P (t, x)) = A * (X - -X) + p t := by
        rw [integral_add (by simp) ((hc2 hP t).intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← e4]
      exact integral_mono_on hXX (hGx'.abs.intervalIntegrable _ _) ((continuous_const.add (hc2 hP t)).intervalIntegrable _ _) (hb1 t ht)
    have e5 : (∫ x in -X..X, fderiv ℝ G (t, x) (1, 0)) ≤ -(∫ x in -X..X, f t x * fderiv ℝ G (t, x) (0, 1)) + η * p t := by
      have e4 : ∫ x in -X..X, (-(f t x * fderiv ℝ G (t, x) (0, 1)) + η * P (t, x)) = -(∫ x in -X..X, f t x * fderiv ℝ G (t, x) (0, 1)) + η * p t := by
        refine (integral_add ((hfc.mul hGx').neg.intervalIntegrable _ _) (((hc2 hP t).const_mul η).intervalIntegrable _ _)).trans ?_
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
        rfl
      rw [← e4]
      exact integral_mono_on hXX ((hc2 (hGv _) t).intervalIntegrable _ _) (((hfc.mul hGx').neg.add ((hc2 hP t).const_mul η)).intervalIntegrable _ _) (hb2 t ht)
    rw [e2] at e1
    have e6 := (abs_le.1 e1).1
    have e7 : 0 ≤ C * ω (E t) := mul_nonneg hC.le (hω.nonneg (hE0 t))
    have e8 := mul_le_mul_of_nonneg_left e3 e7
    have e9 := hp0 t
    rw [abs_of_nonneg (hE0 t)]
    have e10 : (A₁ + p t) * (C * ω (E t) + η) = C * ω (E t) * (A₁ + p t) + η * p t + η * A₁ := by ring
    have e11 : 0 ≤ η * A₁ := by positivity
    rw [e10, hA₁]
    nlinarith
  -- Osgood's lemma
  intro t ht
  set H := osgoodTime ω C η with hH
  have hHd := hω.hasDerivAt_osgoodTime hC.le hη
  have hq : ∀ s, HasDerivAt (fun s ↦ ∫ x in -k..s, (A₁ + p x)) (A₁ + p s) s := fun s ↦
    integral_hasDerivAt_right ((continuous_const.add hpc).intervalIntegrable _ _) ((continuous_const.add hpc).stronglyMeasurableAtFilter _ _)
      (continuous_const.add hpc).continuousAt
  have hanti : AntitoneOn (fun s ↦ H (E s) - ∫ x in -k..s, (A₁ + p x)) (Icc (-k) k) := by
    have hd : ∀ s, HasDerivAt (fun s ↦ H (E s) - ∫ x in -k..s, (A₁ + p x)) ((C * ω |E s| + η)⁻¹ * (∫ x in -X..X, fderiv ℝ G (s, x) (1, 0)) - (A₁ + p s)) s :=
      fun s ↦ ((hHd (E s)).comp s (hEd s)).sub (hq s)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hd s).deriv, sub_nonpos, inv_mul_le_iff₀ (hω.speed_pos hC.le hη _), mul_comm]
    exact hEineq s (interior_subset hs)
  have h1 := hanti ⟨le_rfl, hkk⟩ ht ht.1
  have h2 : E (-k) = 0 := by
    have : ∀ x ∈ uIcc (-X) X, G (-k, x) = (fun _ ↦ (0 : ℝ)) x := fun x hx ↦ by
      rw [uIcc_of_le hXX] at hx
      simp only [hG, hw0 x hx, sat_zero, mul_zero]
    simp only [hE]
    rw [integral_congr this, intervalIntegral.integral_const, smul_zero]
  simp only [h2, integral_same, sub_zero, hH, osgoodTime_zero, sub_nonpos] at h1
  have h3 : ∫ x in -k..t, (A₁ + p x) ≤ A₁ * (k - -k) + M := by
    have h4 : ∫ x in -k..k, (A₁ + p x) = A₁ * (k - -k) + ∫ x in -k..k, p x := by
      rw [integral_add (by simp) (hpc.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have h5 := integral_add_adjacent_intervals ((continuous_const.add hpc).intervalIntegrable (μ := volume) (-k) t) ((continuous_const.add hpc).intervalIntegrable (μ := volume) t k) (f := fun x ↦ A₁ + p x)
    have h6 : 0 ≤ ∫ x in t..k, (A₁ + p x) := integral_nonneg ht.2 fun x _ ↦ by linarith [hp0 x]
    have h7 : (∫ x in -k..k, p x) ≤ M := hM
    linarith
  exact ((hω.strictMono_osgoodTime hC.le hη).lt_iff_lt.1 ((h1.trans h3).trans_lt hL)).le

end Lorentz.RoughWaves
