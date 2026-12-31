import Causal.Model.Dominating
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The solutions of the equation of heat are analytic in `x`

Target `T-loc-heat-horizontal` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: there is no label. The claim is that of
`programme/pde/atlas.toml`, entry `heat`.

> Direct proof for the half-line of d_x: a smooth solution is analytic in x for fixed t. If w is 0 near (t_0, x_0 - s), then in a box, for
> each t near t_0, w(t,.) is 0 on an interval, so it is 0.

* `max_principle`: the weak maximum principle for `∂ₜ - ∂ₓ²` on a rectangle.
* `abs_dx_le`: **Bernstein's estimate** `|∂ₓf(p)| ≤ 4 M / s`, if `|f| ≤ M` on the closed square of centre `p` and radius `s ≤ 1`.
* `abs_iterate_dx_le_pow`: `|∂ₓⁿf| ≤ (4n/δ)ⁿ M` on the square of radius `δ ≤ 1`, if `|f| ≤ M` on that of radius `2δ`.
* `analyticAt_of_bound`: a function of class `C^∞` with `|g⁽ⁿ⁾| ≤ K Aⁿ n!` near `x₀` is analytic at `x₀`.
* **`analyticAt_slice`**: if `f` is a solution near `(t, x)`, then `f(t, ·)` is analytic at `x`.
* **`eqOn_slice`**: two solutions near a horizontal segment `{t} × J`, equal at the points `(t, x)` with `x` near `x₁ ∈ J`, are equal on it.

## The proof

Let `p = (t₀, x₀)`, `r = s² - (x - x₀)²`, `τ = t - t₀ + s²`, `χ = r τ`, `v = ∂ₓf`. On `[t₀ - s², t₀] × [x₀ - s, x₀ + s]`, the function
`P = χ² v² + 15 s⁶ f²` satisfies `∂ₜP - ∂ₓ²P ≤ 0`:
`∂ₓ²P - ∂ₜP = (30 s⁶ - 2 r²τ - 4 r τ² - 24 (x - x₀)² τ²) v² + 2 (χ ∂ₓv - 4 (x - x₀) τ v)²`, and `0 ≤ r, τ, (x - x₀)² ≤ s²`. As `χ = 0` on the
parabolic boundary, `s⁸ v(p)² ≤ P(p) ≤ 15 s⁶ M²`. The function `∂ₓf` is a solution too, so `n` steps of size `s = δ/n` give the bound in
`(4n/δ)ⁿ ≤ (4e/δ)ⁿ n!`. The formula of Taylor-Lagrange ends the proof.

## Hypothesis checklist

| the claim | here |
|---|---|
| a solution of class `C^∞` | ✓ `HeatAt f`, at the points near `(t, x)` |
| « in a box, for each t near t_0, w(t,.) is 0 on an interval » | ⚠ weakened: `w(t, ·) = 0` near one point, for one `t` |

## SCOPE (disclosed)

* The constants `4` and `15` are not the best ones. In `x` only: a solution of class `C^∞` is not analytic in `t` in general
  (`Causal.exists_tychonoff`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.HeatHorizontal

open Set Topology Filter Metric
open scoped ContDiff Nat

/-! ### The maximum principle -/

/-- At a maximum from the left, the derivative is `≥ 0`. -/
theorem deriv_nonneg_of_max_left {g : ℝ → ℝ} {g' a t : ℝ} (hat : a < t) (hg : HasDerivAt g g' t)
    (hmax : ∀ s ∈ Icc a t, g s ≤ g t) : 0 ≤ g' := by
  have h1 : Tendsto (slope g t) (𝓝[<] t) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hmax s ⟨hs.1.le, hs.2.le⟩]) (by linarith [hs.2])

/-- At a local maximum, the second derivative is `≤ 0`. -/
theorem deriv2_nonpos_of_max {g g₁ : ℝ → ℝ} {g₂ x : ℝ} (hg : ∀ᶠ y in 𝓝 x, HasDerivAt g (g₁ y) y) (hg₂ : HasDerivAt g₁ g₂ x)
    (hmax : IsLocalMax g x) : g₂ ≤ 0 := by
  by_contra! h
  have e1 : deriv g =ᶠ[𝓝 x] g₁ := hg.mono fun y hy => hy.deriv
  have e2 : deriv (deriv g) x = g₂ := by rw [e1.deriv_eq, hg₂.deriv]
  have e3 : deriv g x = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin g x := isLocalMin_of_deriv_deriv_pos (by rw [e2]; exact h) e3 hg.self_of_nhds.continuousAt
  have hc : g =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [hmax, hmin] with y h1 h2 using le_antisymm h1 h2
  have e4 : deriv g =ᶠ[𝓝 x] fun _ => 0 := hc.deriv.trans (by simp)
  rw [e4.deriv_eq, deriv_const] at e2
  linarith

/-- **The weak maximum principle** for `∂ₜ - ∂ₓ²` on `[a, b] × [c, d]`: a subsolution is at most its bound `m` on the parabolic boundary. -/
theorem max_principle {P : ℝ × ℝ → ℝ} {a b c d m : ℝ} (hP : ContinuousOn P (Icc a b ×ˢ Icc c d))
    (hsub : ∀ t ∈ Ioc a b, ∀ x ∈ Ioo c d, ∃ (P₀ : ℝ) (P₁ : ℝ → ℝ) (P₂ : ℝ), HasDerivAt (fun τ => P (τ, x)) P₀ t ∧
      (∀ᶠ y in 𝓝 x, HasDerivAt (fun z => P (t, z)) (P₁ y) y) ∧ HasDerivAt P₁ P₂ x ∧ P₀ ≤ P₂)
    (hbot : ∀ x ∈ Icc c d, P (a, x) ≤ m) (hl : ∀ t ∈ Icc a b, P (t, c) ≤ m) (hr : ∀ t ∈ Icc a b, P (t, d) ≤ m) :
    ∀ q ∈ Icc a b ×ˢ Icc c d, P q ≤ m := by
  intro q hq
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hba : 0 ≤ b - a := by linarith [hq.1.1, hq.1.2]
  set η := ε / (b - a + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηε : η * (b - a) ≤ ε := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set Q : ℝ × ℝ → ℝ := fun z => P z - η * (z.1 - a) with hQ
  have hQc : ContinuousOn Q (Icc a b ×ˢ Icc c d) := hP.sub (by fun_prop)
  obtain ⟨z, hz, hzmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨q, hq⟩ hQc
  have hzm : Q z ≤ m := by
    obtain ⟨t, x⟩ := z
    obtain ⟨ht, hx⟩ := hz
    simp only at ht hx
    have h0 : 0 ≤ η * (t - a) := mul_nonneg hη0.le (by linarith [ht.1])
    rcases ht.1.eq_or_lt with h1 | h1
    · have := hbot x hx; subst h1; simp only [hQ]; linarith
    rcases hx.1.eq_or_lt with h2 | h2
    · have := hl t ht; subst h2; simp only [hQ]; linarith
    rcases hx.2.eq_or_lt with h3 | h3
    · have := hr t ht; subst h3; simp only [hQ]; linarith
    exfalso
    obtain ⟨P₀, P₁, P₂, d0, d1, d2, hle⟩ := hsub t ⟨h1, ht.2⟩ x ⟨h2, h3⟩
    have hd0 : HasDerivAt (fun τ => Q (τ, x)) (P₀ - η) t := by
      exact (d0.sub (((hasDerivAt_id t).sub_const a).const_mul η)).congr_deriv (by simp)
    have k1 := deriv_nonneg_of_max_left h1 hd0 fun s hs => hzmax (show (s, x) ∈ _ from ⟨⟨hs.1, hs.2.trans ht.2⟩, hx⟩)
    have hd1 : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z => Q (t, z)) (P₁ y) y := d1.mono fun y hy => by
      simpa [hQ] using hy.sub_const (η * (t - a))
    have k2 := deriv2_nonpos_of_max hd1 d2 (by
      filter_upwards [Icc_mem_nhds h2 h3] with y hy using hzmax (show (t, y) ∈ _ from ⟨ht, hy⟩))
    linarith
  have h1 : Q q ≤ Q z := hzmax hq
  have h2 : η * (q.1 - a) ≤ η * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hq.1.2]) hη0.le
  simp only [hQ] at h1 hzm
  linarith

/-! ### The derivative in `x` -/

/-- The derivative `∂ₓf`. -/
noncomputable def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- The derivative `∂ₜf`. -/
noncomputable def dt (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

variable {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {s M : ℝ}

theorem hasDerivAt_dx {t x : ℝ} (hf : DifferentiableAt ℝ f (t, x)) : HasDerivAt (fun z => f (t, z)) (dx f (t, x)) x :=
  hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

theorem hasDerivAt_dt {t x : ℝ} (hf : DifferentiableAt ℝ f (t, x)) : HasDerivAt (fun τ => f (τ, x)) (dt f (t, x)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem contDiffAt_dx (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (dx f) p :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem contDiffAt_dt (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (dt f) p :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The equation, with `dt` and `dx`. -/
theorem heatAt_iff : HeatAt f p ↔ ContDiffAt ℝ ∞ f p ∧ dt f p = dx (dx f) p := by
  obtain ⟨t, x⟩ := p
  refine and_congr_right fun hf => ?_
  have h1 := (hasDerivAt_dt (hf.differentiableAt (by simp))).deriv
  have h2 : ∀ᶠ y in 𝓝 x, deriv (fun z => f (t, z)) y = dx f (t, y) := by
    have h3 : ∀ᶠ q in 𝓝 (t, x), ContDiffAt ℝ 1 f q := (hf.of_le (by simp)).eventually (by simp)
    filter_upwards [(by fun_prop : Continuous fun y : ℝ => (t, y)).continuousAt.eventually h3] with y hy
    exact (hasDerivAt_dx (hy.differentiableAt (by simp))).deriv
  have h4 := (hasDerivAt_dx ((contDiffAt_dx hf).differentiableAt (by simp))).deriv
  simp only
  rw [h1, EventuallyEq.deriv_eq h2, h4]

/-- **`∂ₓf` is a solution near the points near which `f` is one.** -/
theorem eventually_heatAt_dx (hf : ∀ᶠ q in 𝓝 p, HeatAt f q) : ∀ᶠ q in 𝓝 p, HeatAt (dx f) q := by
  filter_upwards [hf.eventually_nhds] with q hq
  have h1 := (heatAt_iff.1 hq.self_of_nhds).1
  refine heatAt_iff.2 ⟨contDiffAt_dx h1, ?_⟩
  have h2 : dt f =ᶠ[𝓝 q] dx (dx f) := hq.mono fun r hr => (heatAt_iff.1 hr).2
  have h3 : dx (dt f) q = dx (dx (dx f)) q := by
    rw [dx, dx, h2.fderiv_eq]
  rw [← h3]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) q := (h1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have e : ∀ v w : ℝ × ℝ, fderiv ℝ (fun r => fderiv ℝ f r v) q w = fderiv ℝ (fderiv ℝ f) q w v := fun v w => by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hs := h1.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  exact (e (0, 1) (1, 0)).trans ((hs _ _).trans (e (1, 0) (0, 1)).symm)

/-! ### The gradient estimate -/

/-- **Bernstein's estimate**: if `f` is a solution near the closed square of centre `p` and radius `s ≤ 1`, and `|f| ≤ M` there, then
`|∂ₓf(p)| ≤ 4 M / s`. -/
theorem abs_dx_le (hs : 0 < s) (hs1 : s ≤ 1) (hf : ∀ q ∈ closedBall p s, ∀ᶠ r in 𝓝 q, HeatAt f r)
    (hM : ∀ q ∈ closedBall p s, |f q| ≤ M) : |dx f p| ≤ 4 / s * M := by
  obtain ⟨t₀, x₀⟩ := p
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hbox : ∀ q ∈ Icc (t₀ - s ^ 2) t₀ ×ˢ Icc (x₀ - s) (x₀ + s), q ∈ closedBall (t₀, x₀) s := by
    rintro ⟨t, x⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    simp only at h1 h2 h3 h4
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (t₀, x₀) (mem_closedBall_self hs.le))
  set χ : ℝ → ℝ → ℝ := fun t x => (s ^ 2 - (x - x₀) ^ 2) * (t - t₀ + s ^ 2) with hχ
  set P : ℝ × ℝ → ℝ := fun q => χ q.1 q.2 ^ 2 * dx f q ^ 2 + 15 * s ^ 6 * f q ^ 2 with hPdef
  have hfsq : ∀ q ∈ Icc (t₀ - s ^ 2) t₀ ×ˢ Icc (x₀ - s) (x₀ + s), 15 * s ^ 6 * f q ^ 2 ≤ 15 * s ^ 6 * M ^ 2 := fun q hq => by
    have := sq_le_sq' (abs_le.1 (hM q (hbox q hq))).1 (abs_le.1 (hM q (hbox q hq))).2
    gcongr
  have hmain := max_principle (P := P) (a := t₀ - s ^ 2) (b := t₀) (c := x₀ - s) (d := x₀ + s) (m := 15 * s ^ 6 * M ^ 2)
    ?_ ?_ ?_ ?_ ?_ (t₀, x₀) ⟨⟨by nlinarith, le_rfl⟩, by linarith, by linarith⟩
  · simp only [hPdef, hχ] at hmain
    have h1 : s ^ 8 * dx f (t₀, x₀) ^ 2 ≤ 15 * s ^ 6 * M ^ 2 := by
      have : 0 ≤ 15 * s ^ 6 * f (t₀, x₀) ^ 2 := by positivity
      nlinarith
    have h2 : (s * dx f (t₀, x₀)) ^ 2 ≤ (4 * M) ^ 2 := by
      have h3 : s ^ 6 * (s * dx f (t₀, x₀)) ^ 2 ≤ s ^ 6 * (15 * M ^ 2) := by nlinarith
      have h4 := le_of_mul_le_mul_left h3 (by positivity)
      nlinarith [sq_nonneg M]
    have h3 := abs_le_of_sq_le_sq h2 (by positivity)
    rw [abs_mul, abs_of_pos hs] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  · intro q hq
    have h1 := (heatAt_iff.1 (hf q (hbox q hq)).self_of_nhds).1
    have h2 := (contDiffAt_dx h1).continuousAt
    have h3 := h1.continuousAt
    have h4 : Continuous fun q : ℝ × ℝ => χ q.1 q.2 := by simp only [hχ]; fun_prop
    exact (((h4.continuousAt.pow 2).mul (h2.pow 2)).add (continuousAt_const.mul (h3.pow 2))).continuousWithinAt
  · intro t ht x hx
    have hq : (t, x) ∈ closedBall (t₀, x₀) s := hbox _ ⟨⟨ht.1.le, ht.2⟩, hx.1.le, hx.2.le⟩
    have hG := hf _ hq
    have hG' := eventually_heatAt_dx hG
    have w := heatAt_iff.1 hG.self_of_nhds
    have v := heatAt_iff.1 hG'.self_of_nhds
    have hdiff : ∀ {g : ℝ × ℝ → ℝ} {q}, ContDiffAt ℝ ∞ g q → DifferentiableAt ℝ g q := fun h => h.differentiableAt (by simp)
    have a1 : HasDerivAt (fun τ => χ τ x) (s ^ 2 - (x - x₀) ^ 2) t := by
      simpa [hχ] using (((hasDerivAt_id t).sub_const t₀).add_const (s ^ 2)).const_mul (s ^ 2 - (x - x₀) ^ 2)
    have a2 : ∀ y, HasDerivAt (fun z => χ t z) (-2 * (y - x₀) * (t - t₀ + s ^ 2)) y := fun y => by
      have := ((((hasDerivAt_id y).sub_const x₀).pow 2).const_sub (s ^ 2)).mul_const (t - t₀ + s ^ 2)
      refine this.congr_deriv ?_
      simp only [id]; push_cast; ring
    have a3 : HasDerivAt (fun y => -2 * (y - x₀) * (t - t₀ + s ^ 2)) (-2 * (t - t₀ + s ^ 2)) x := by
      simpa using (((hasDerivAt_id x).sub_const x₀).const_mul (-2)).mul_const (t - t₀ + s ^ 2)
    have hnear : ∀ᶠ y in 𝓝 x, HeatAt f (t, y) :=
      (by fun_prop : Continuous fun y : ℝ => (t, y)).continuousAt.eventually hG
    refine ⟨_, fun y => 2 * χ t y * (-2 * (y - x₀) * (t - t₀ + s ^ 2)) * dx f (t, y) ^ 2 +
        χ t y ^ 2 * (2 * dx f (t, y) * dx (dx f) (t, y)) + 15 * s ^ 6 * (2 * f (t, y) * dx f (t, y)), _,
      ((a1.pow 2).mul ((hasDerivAt_dt (hdiff v.1)).pow 2)).add (((hasDerivAt_dt (hdiff w.1)).pow 2).const_mul (15 * s ^ 6)),
      hnear.mono fun y hy => ?_,
      ((((((a2 x).const_mul 2).mul a3).mul ((hasDerivAt_dx (hdiff v.1)).pow 2)).add
        (((a2 x).pow 2).mul (((hasDerivAt_dx (hdiff v.1)).const_mul 2).mul (hasDerivAt_dx (hdiff (contDiffAt_dx v.1)))))).add
        ((((hasDerivAt_dx (hdiff w.1)).const_mul 2).mul (hasDerivAt_dx (hdiff v.1))).const_mul (15 * s ^ 6))), ?_⟩
    · have hy1 := (heatAt_iff.1 hy).1
      refine (((a2 y).pow 2).mul ((hasDerivAt_dx (hdiff (contDiffAt_dx hy1))).pow 2)).add
        (((hasDerivAt_dx (hdiff hy1)).pow 2).const_mul (15 * s ^ 6)) |>.congr_deriv ?_
      simp only [Pi.pow_apply]; push_cast; ring
    · simp only [Pi.pow_apply, Pi.mul_apply]
      rw [w.2, v.2]
      set V := dx f (t, x)
      set V₁ := dx (dx f) (t, x)
      set V₂ := dx (dx (dx f)) (t, x)
      set y := x - x₀ with hy
      set τ := t - t₀ + s ^ 2 with hτ
      have hτ0 : 0 ≤ τ := by linarith [ht.1]
      have hτ1 : τ ≤ s ^ 2 := by linarith [ht.2]
      have hy2 : y ^ 2 ≤ s ^ 2 := by nlinarith [hx.1, hx.2]
      have hχv : χ t x = (s ^ 2 - y ^ 2) * τ := rfl
      rw [hχv]
      set r := s ^ 2 - y ^ 2 with hr
      have hr0 : 0 ≤ r := by linarith
      have hr1 : r ≤ s ^ 2 := by nlinarith [sq_nonneg y]
      -- the three bounds
      have b1 : r * τ * r ≤ s ^ 6 := by
        calc r * τ * r ≤ s ^ 2 * s ^ 2 * s ^ 2 := by gcongr
          _ = s ^ 6 := by ring
      have b2 : r * τ * τ ≤ s ^ 6 := by
        calc r * τ * τ ≤ s ^ 2 * s ^ 2 * s ^ 2 := by gcongr
          _ = s ^ 6 := by ring
      have b3 : y ^ 2 * (τ * τ) ≤ s ^ 6 := by
        calc y ^ 2 * (τ * τ) ≤ s ^ 2 * (s ^ 2 * s ^ 2) := by gcongr
          _ = s ^ 6 := by ring
      have key : 0 ≤ (30 * s ^ 6 - 2 * (r * τ * r) - 4 * (r * τ * τ) - 24 * (y ^ 2 * (τ * τ))) * V ^ 2 +
          2 * (r * τ * V₁ - 4 * y * τ * V) ^ 2 := by
        have : 0 ≤ 30 * s ^ 6 - 2 * (r * τ * r) - 4 * (r * τ * τ) - 24 * (y ^ 2 * (τ * τ)) := by linarith
        positivity
      push_cast
      linarith [key]
  · intro x hx
    have := hfsq (t₀ - s ^ 2, x) ⟨⟨le_rfl, by simp; positivity⟩, hx⟩
    simp only [hPdef, hχ]; convert this using 1; ring
  · intro t ht
    have := hfsq (t, x₀ - s) ⟨ht, le_rfl, by linarith⟩
    simp only [hPdef, hχ]; convert this using 1; ring
  · intro t ht
    have := hfsq (t, x₀ + s) ⟨ht, by linarith, le_rfl⟩
    simp only [hPdef, hχ]; convert this using 1; ring

/-! ### All the derivatives, and the analyticity in `x` -/

/-- `j` steps of Bernstein's estimate, on closed squares whose radii decrease by `s`. -/
theorem abs_iterate_dx_le {R : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hf : ∀ q ∈ closedBall p R, ∀ᶠ r in 𝓝 q, HeatAt f r)
    (hM : ∀ q ∈ closedBall p R, |f q| ≤ M) (j : ℕ) :
    ∀ q ∈ closedBall p (R - j * s), (∀ᶠ r in 𝓝 q, HeatAt (dx^[j] f) r) ∧ |dx^[j] f q| ≤ (4 / s) ^ j * M := by
  induction j with
  | zero => intro q hq; simp only [CharP.cast_eq_zero, zero_mul, sub_zero] at hq; exact ⟨hf q hq, by simpa using hM q hq⟩
  | succ j ih =>
    intro q hq
    have hsub : closedBall q s ⊆ closedBall p (R - j * s) := closedBall_subset_closedBall' (by
      rw [mem_closedBall] at hq; push_cast at hq; linarith)
    rw [Function.iterate_succ_apply']
    refine ⟨eventually_heatAt_dx (ih q (hsub (mem_closedBall_self hs.le))).1, ?_⟩
    refine (abs_dx_le hs hs1 (fun r hr => (ih r (hsub hr)).1) fun r hr => (ih r (hsub hr)).2).trans_eq ?_
    rw [pow_succ]; ring

/-- **The derivatives in `x` of a solution**: `|∂ₓⁿf| ≤ M (4n/δ)ⁿ` on the square of radius `δ`, if `|f| ≤ M` on that of radius `2δ`. -/
theorem abs_iterate_dx_le_pow {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hf : ∀ q ∈ closedBall p (2 * δ), ∀ᶠ r in 𝓝 q, HeatAt f r)
    (hM : ∀ q ∈ closedBall p (2 * δ), |f q| ≤ M) (n : ℕ) :
    ∀ q ∈ closedBall p δ, |dx^[n] f q| ≤ (4 * n / δ) ^ n * M := by
  rcases n.eq_zero_or_pos with rfl | hn
  · intro q hq; simpa using hM q (closedBall_subset_closedBall (by linarith) hq)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  intro q hq
  have h := (abs_iterate_dx_le (s := δ / n) (by positivity) ((div_le_self hδ.le hn1).trans hδ1) hf hM n q (by
    rwa [mul_div_cancel₀ _ hn'.ne', two_mul, add_sub_cancel_right])).2
  rwa [div_div_eq_mul_div] at h

/-- The derivatives of the function `x ↦ f(t, x)`. -/
theorem iteratedDeriv_slice {t : ℝ} {V : Set ℝ} (hV : IsOpen V) (hf : ∀ x ∈ V, ∀ᶠ r in 𝓝 (t, x), HeatAt f r) (n : ℕ) :
    ∀ x ∈ V, iteratedDeriv n (fun z => f (t, z)) x = dx^[n] f (t, x) ∧ ∀ᶠ r in 𝓝 (t, x), HeatAt (dx^[n] f) r := by
  induction n with
  | zero => intro x hx; exact ⟨by simp, hf x hx⟩
  | succ n ih =>
    intro x hx
    have h1 : iteratedDeriv n (fun z => f (t, z)) =ᶠ[𝓝 x] fun z => dx^[n] f (t, z) := by
      filter_upwards [hV.mem_nhds hx] with y hy using (ih y hy).1
    rw [iteratedDeriv_succ, h1.deriv_eq, Function.iterate_succ_apply']
    exact ⟨(hasDerivAt_dx ((heatAt_iff.1 (ih x hx).2.self_of_nhds).1.differentiableAt (by simp))).deriv,
      eventually_heatAt_dx (ih x hx).2⟩

theorem contDiffOn_slice {t : ℝ} {V : Set ℝ} (hf : ∀ x ∈ V, ∀ᶠ r in 𝓝 (t, x), HeatAt f r) :
    ContDiffOn ℝ ∞ (fun z => f (t, z)) V := fun x hx =>
  ((hf x hx).self_of_nhds.1.comp x (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt

/-- Bounds in `n!` on the derivatives make a function analytic. -/
theorem analyticAt_of_bound {g : ℝ → ℝ} {x₀ δ K A : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hg : ContDiffOn ℝ ∞ g (ball x₀ δ))
    (hb : ∀ n : ℕ, ∀ x ∈ ball x₀ δ, |iteratedDeriv n g x| ≤ K * A ^ n * n !) : AnalyticAt ℝ g x₀ := by
  set c : ℕ → ℝ := fun n => iteratedDeriv n g x₀ / n ! with hc
  have hx₀ : x₀ ∈ ball x₀ δ := mem_ball_self hδ
  have hcn : ∀ n, |c n| ≤ K * A ^ n := fun n => by
    have hn : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
    rw [hc]; simp only
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact hb n x₀ hx₀
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (hcn 0)
  set r : ℝ := min δ (1 / (2 * A)) with hr
  have hr0 : 0 < r := lt_min hδ (by positivity)
  have hrA : A * r ≤ 1 / 2 := by
    calc A * r ≤ A * (1 / (2 * A)) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  refine ⟨FormalMultilinearSeries.ofScalars ℝ c, ENNReal.ofReal r, ?_, ENNReal.ofReal_pos.2 hr0, ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ K (r := r.toNNReal) fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hr0.le, Real.norm_eq_abs]
    calc |c n| * r ^ n ≤ K * A ^ n * r ^ n := by gcongr; exact hcn n
      _ = K * (A * r) ^ n := by rw [mul_pow]; ring
      _ ≤ K * 1 := by gcongr; exact pow_le_one₀ (by positivity) (by linarith)
      _ = K := mul_one K
  · intro y hy
    have hyr : |y| < r := by
      rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy; exact hy
    have hAy : A * |y| ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hyr.le hA.le).trans hrA
    have e : (fun n : ℕ => FormalMultilinearSeries.ofScalars ℝ c n fun _ => y) = fun n => c n * y ^ n := by
      funext n; simp [mul_comm]
    rw [e]
    have hterm : ∀ n, ‖c n * y ^ n‖ ≤ K * (1 / 2) ^ n := fun n => by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |c n| * |y| ^ n ≤ K * A ^ n * |y| ^ n := by gcongr; exact hcn n
        _ = K * (A * |y|) ^ n := by rw [mul_pow]; ring
        _ ≤ K * (1 / 2) ^ n := by gcongr
    have hgeo : Summable fun n : ℕ => K * (1 / 2 : ℝ) ^ n := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left K
    have hsum := Summable.of_norm_bounded hgeo hterm
    rcases eq_or_ne y 0 with rfl | hy0
    · have h1 := hasSum_single (f := fun n => c n * (0 : ℝ) ^ n) 0 (fun n hn => by simp [hn])
      have h2 : c 0 * (0 : ℝ) ^ 0 = g (x₀ + 0) := by simp [hc]
      rwa [h2] at h1
    rw [hsum.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      ((tendsto_add_atTop_iff_nat 1).2 hgeo.tendsto_atTop_zero))
    have hsub : uIcc x₀ (x₀ + y) ⊆ ball x₀ δ := fun z hz => by
      have h1 := abs_sub_left_of_mem_uIcc hz
      rw [add_sub_cancel_left] at h1
      rw [mem_ball, Real.dist_eq]
      exact h1.trans_lt (hyr.trans_le (min_le_left _ _))
    have hne : x₀ ≠ x₀ + y := by simpa using hy0
    obtain ⟨x', hx', hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hne
      ((hg.mono hsub).of_le (by exact_mod_cast le_top))
    have hTs : taylorWithinEval g n (uIcc x₀ (x₀ + y)) x₀ (x₀ + y) = ∑ i ∈ Finset.range (n + 1), c i * y ^ i := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (s := uIcc x₀ (x₀ + y)) (uniqueDiffOn_Icc (inf_lt_sup.2 hne))
        (((hg x₀ hx₀).contDiffAt (ball_mem_nhds _ hδ)).of_le (by exact_mod_cast le_top)) left_mem_uIcc, add_sub_cancel_left,
        smul_eq_mul, hc]
      ring
    rw [hTs, add_sub_cancel_left] at hT
    rw [norm_sub_rev, hT, Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_pos (show (0 : ℝ) < (n + 1)! by exact_mod_cast (n + 1).factorial_pos),
      div_le_iff₀ (by exact_mod_cast (n + 1).factorial_pos)]
    calc |iteratedDeriv (n + 1) g x'| * |y| ^ (n + 1) ≤ K * A ^ (n + 1) * (n + 1)! * |y| ^ (n + 1) := by
          gcongr; exact hb _ _ (hsub (Ioo_subset_Icc_self hx'))
      _ = K * (A * |y|) ^ (n + 1) * (n + 1)! := by rw [mul_pow]; ring
      _ ≤ K * (1 / 2) ^ (n + 1) * (n + 1)! := by gcongr

/-- **A solution of class `C^∞` of the equation of heat, near `(t, x)`, is analytic in `x` at `(t, x)`.** -/
theorem analyticAt_slice {t x : ℝ} (hf : ∀ᶠ r in 𝓝 (t, x), HeatAt f r) : AnalyticAt ℝ (fun z => f (t, z)) x := by
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_nhds
  set δ := min 1 (ε / 3) with hδd
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδε : 2 * δ < ε := by have : δ ≤ ε / 3 := min_le_right _ _; linarith
  have hG : ∀ q ∈ closedBall (t, x) (2 * δ), ∀ᶠ r in 𝓝 q, HeatAt f r := fun q hq => hεf q (closedBall_subset_ball hδε hq)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (t, x) (2 * δ)).exists_bound_of_continuousOn (f := f)
    fun q hq => (hG q hq).self_of_nhds.1.continuousAt.continuousWithinAt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (t, x) (mem_closedBall_self (by positivity)))
  have hin : ∀ y ∈ ball x δ, (t, y) ∈ closedBall (t, x) δ := fun y hy => by
    rw [mem_closedBall, Prod.dist_eq, dist_self]
    exact max_le hδ.le (mem_ball.1 hy).le
  have hV : ∀ y ∈ ball x δ, ∀ᶠ r in 𝓝 (t, y), HeatAt f r := fun y hy =>
    hG _ (closedBall_subset_closedBall (by linarith) (hin y hy))
  refine analyticAt_of_bound (K := M) (A := 4 * Real.exp 1 / δ) hδ (by positivity) (contDiffOn_slice hV) fun n y hy => ?_
  rw [(iteratedDeriv_slice isOpen_ball hV n y hy).1]
  refine (abs_iterate_dx_le_pow hδ (min_le_left _ _) hG hM n _ (hin y hy)).trans ?_
  have hn : (n : ℝ) ^ n ≤ Real.exp 1 ^ n * n ! := by
    have := Real.pow_div_factorial_le_exp (x := n) (by positivity) n
    rwa [div_le_iff₀ (by exact_mod_cast n.factorial_pos), ← mul_one (n : ℝ), Real.exp_nat_mul, mul_one] at this
  calc (4 * n / δ) ^ n * M = (4 / δ) ^ n * (n : ℝ) ^ n * M := by rw [← mul_pow]; ring
    _ ≤ (4 / δ) ^ n * (Real.exp 1 ^ n * n !) * M := by gcongr
    _ = M * (4 * Real.exp 1 / δ) ^ n * n ! := by rw [mul_div_right_comm, mul_pow]; ring

/-- **What a solution is near one point of a horizontal segment determines it on the whole segment.** -/
theorem eqOn_slice {f g : ℝ × ℝ → ℝ} {t x₁ : ℝ} {J : Set ℝ} (hJ : IsPreconnected J)
    (hf : ∀ x ∈ J, ∀ᶠ r in 𝓝 (t, x), HeatAt f r) (hg : ∀ x ∈ J, ∀ᶠ r in 𝓝 (t, x), HeatAt g r)
    (hx₁ : x₁ ∈ J) (h : ∀ᶠ x in 𝓝 x₁, f (t, x) = g (t, x)) : ∀ x ∈ J, f (t, x) = g (t, x) :=
  AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun x hx => analyticAt_slice (hf x hx))
    (fun x hx => analyticAt_slice (hg x hx)) hJ hx₁ h

end Causal.HeatHorizontal
