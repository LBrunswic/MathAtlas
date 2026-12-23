import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Ring.GeomSum

/-!
# The radial functions of the Schwarzschild metric: `D`, `r₊`, the tortoise coordinate `r^*`, `F̃`

Programme target T-loc-schw-regions (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex`). **No label is marked**: § 4.1 has no
ledger row.

One real variable `r`, every `d ≥ 3` and `m > 0` (`[Fact (3 ≤ d)]`, `[Fact (0 < m)]`). No Lorentzian geometry.

* `D d m r = 1 - 2m/r^{d-2}`, `rPlus d m = (2m)^{1/(d-2)}` (`:641`). `rPlus_pow`: `r₊^{d-2} = 2m`; `D_eq`: the second form of `D`; sign of `D` on the two sides of `r₊`; `D′`,
  `D′(r₊) = (d-2)/r₊`.
* `inv_D_eq`: `1/D = (r₊/(d-2))/(r - r₊) + w` (`:728–732`), with `w` (`regW`) an explicit rational function, regular on `[0, ∞[`.
* `rStar d m c`: the tortoise coordinate (RStar2), normalised by `r^*(c) = 0`; `rStar_eq_integral`; `hasDerivAt_rStar`: derivative `1/D`; increasing from `]r₊, ∞[` onto `ℝ`
  (`strictMonoOn_rStar`,
  `bijOn_rStar`), decreasing on `]0, r₊[`; smooth. `rStar_three`: for `d = 3` it is (RStar), up to a constant.
* `rStarInt d m r = ∫_0^r 1/D` (`:1872`), negative and decreasing on `]0, r₊[`; `rStar_eq_rStarInt_add`: it differs from `rStar` by a constant there.
* `tildeF d m c`: the function `F̃` (`:739–745`), `F̃ = ± e^{(d-2) r^*/r₊}`, `F̃′ > 0` on `]0, ∞[`, the horizon included.

## SCOPE (disclosed)

* The paper says « analytic » of `w`, `W`, `r^*`, `F̃`. Here `w` is C^n for every `n`, `n = ω` included; `r^*` is C^∞ on `]0, ∞[ \ {r₊}`. The analyticity of `r^*`, `W` and
  `F̃` is not stated.
* The range of `F̃` and its inverse, which define `r(u, v)` on the maximal extension, are not here (T-loc-schwarzschild-plane).
* In Lean `D 0 = 1`, since `1/0 = 0`; the integrals do not see the value at one point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable (d : ℕ) (m : ℝ)

/-! ### `D` and `r₊` -/

/-- `D(r) = 1 - 2m/r^{d-2}`. -/
def D (r : ℝ) : ℝ := 1 - 2 * m / r ^ (d - 2)

/-- The radius of the horizon, `r₊ = (2m)^{1/(d-2)}`. -/
def rPlus : ℝ := (2 * m) ^ (1 / ((d : ℝ) - 2))

variable {d m}

section Basic

variable [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

omit hm in
theorem sub_two_ne_zero : d - 2 ≠ 0 := by have := hd.out; omega

omit hm in
theorem cast_sub_two : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
  have := hd.out
  rw [Nat.cast_sub (by omega)]; norm_num

omit hm in
theorem sub_two_pos : (0 : ℝ) < (d : ℝ) - 2 := by
  rw [← cast_sub_two]; exact_mod_cast Nat.pos_of_ne_zero sub_two_ne_zero

omit hd in
theorem rPlus_pos : 0 < rPlus d m := Real.rpow_pos_of_pos (mul_pos two_pos hm.out) _

theorem rPlus_pow : rPlus d m ^ (d - 2) = 2 * m := by
  have h := hm.out
  rw [rPlus, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), cast_sub_two, one_div, inv_mul_cancel₀ (sub_two_pos (d := d)).ne', Real.rpow_one]

omit hd hm in
theorem rPlus_three (m : ℝ) : rPlus 3 m = 2 * m := by
  unfold rPlus; norm_num

/-- `D(r) = 1 - r₊^{d-2}/r^{d-2}`. -/
theorem D_eq (r : ℝ) : D d m r = 1 - rPlus d m ^ (d - 2) / r ^ (d - 2) := by rw [rPlus_pow, D]

omit hd hm in
theorem D_three (m r : ℝ) : D 3 m r = 1 - 2 * m / r := by simp [D]

theorem D_rPlus : D d m (rPlus d m) = 0 := by
  rw [D_eq, div_self (pow_pos rPlus_pos _).ne', sub_self]

theorem D_pos_iff {r : ℝ} (hr : 0 < r) : 0 < D d m r ↔ rPlus d m < r := by
  rw [D_eq, sub_pos, div_lt_one (pow_pos hr _), pow_lt_pow_iff_left₀ rPlus_pos.le hr.le sub_two_ne_zero]

theorem D_neg_iff {r : ℝ} (hr : 0 < r) : D d m r < 0 ↔ r < rPlus d m := by
  rw [D_eq, sub_neg, one_lt_div (pow_pos hr _), pow_lt_pow_iff_left₀ hr.le rPlus_pos.le sub_two_ne_zero]

theorem D_ne_zero_iff {r : ℝ} (hr : 0 < r) : D d m r ≠ 0 ↔ r ≠ rPlus d m := by
  rw [ne_iff_lt_or_gt, ne_iff_lt_or_gt, D_neg_iff hr, D_pos_iff hr]

theorem D_pos {r : ℝ} (hr : rPlus d m < r) : 0 < D d m r := (D_pos_iff (rPlus_pos.trans hr)).2 hr

theorem D_neg {r : ℝ} (hr : 0 < r) (h : r < rPlus d m) : D d m r < 0 := (D_neg_iff hr).2 h

omit hd in
theorem D_lt_one {r : ℝ} (hr : 0 < r) : D d m r < 1 := by
  have := hm.out
  have : 0 < 2 * m / r ^ (d - 2) := by positivity
  unfold D; linarith

omit hd hm in
theorem contDiffOn_D (n : ℕ∞ω) : ContDiffOn ℝ n (D d m) {0}ᶜ :=
  contDiffOn_const.sub (contDiffOn_const.div (contDiffOn_id.pow _) fun _ hr ↦ pow_ne_zero _ hr)

omit hm in
/-- `D′(r) = 2m (d-2) r^{1-d}`. -/
theorem hasDerivAt_D {r : ℝ} (hr : 0 < r) : HasDerivAt (D d m) (2 * m * ((d : ℝ) - 2) / r ^ (d - 1)) r := by
  have h1 := ((hasDerivAt_pow (d - 2) r).inv (pow_pos hr _).ne').const_mul (2 * m) |>.const_sub 1
  have h2 : (fun x : ℝ ↦ 1 - 2 * m * (fun x ↦ x ^ (d - 2))⁻¹ x) = D d m := by
    funext x; simp [D, div_eq_mul_inv]
  rw [h2] at h1
  refine h1.congr_deriv ?_
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by have := hd.out; omega⟩
  have e1 : k + 3 - 2 = k + 1 := by omega
  have e2 : k + 3 - 1 = k + 2 := by omega
  simp only [e1, e2]
  push_cast
  have := hr.ne'
  field_simp
  ring

/-- **`D′(r₊) = (d-2)/r₊`.** -/
theorem hasDerivAt_D_rPlus : HasDerivAt (D d m) (((d : ℝ) - 2) / rPlus d m) (rPlus d m) := by
  refine (hasDerivAt_D rPlus_pos).congr_deriv ?_
  have h := rPlus_pos (d := d) (m := m)
  rw [← rPlus_pow (d := d) (m := m), show d - 1 = (d - 2) + 1 by have := hd.out; omega]
  field_simp
  ring

end Basic

/-! ### `1/D = (r₊/(d-2))/(r - r₊) + w` -/

variable (d m)

/-- `a = r₊/(d-2)`, the inverse of `D′(r₊)`. For `d = 3` it is `2m`. -/
def scale : ℝ := rPlus d m / ((d : ℝ) - 2)

/-- `S(r) = Σ_{i < d-2} r^i r₊^{d-3-i}`, so that `r^{d-2} - r₊^{d-2} = S(r) (r - r₊)`. -/
def geomS (r : ℝ) : ℝ := ∑ i ∈ Finset.range (d - 2), r ^ i * rPlus d m ^ (d - 2 - 1 - i)

/-- The numerator of `w`, a polynomial. -/
def numW (r : ℝ) : ℝ := ∑ i ∈ Finset.range (d - 2), r ^ i * ∑ j ∈ Finset.range (d - 2 - i), r ^ j * rPlus d m ^ (d - 2 - i - 1 - j)

/-- The regular part `w` of `1/D` (`:730`), as an explicit rational function without pole on `[0, ∞[`. -/
def regW (r : ℝ) : ℝ := numW d m r / (((d : ℝ) - 2) * geomS d m r)

variable {d m} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

theorem scale_pos : 0 < scale d m := div_pos rPlus_pos sub_two_pos

omit hd hm in
theorem scale_three (m : ℝ) : scale 3 m = 2 * m := by
  rw [scale, rPlus_three]; norm_num

omit hd hm in
theorem geomS_mul (r : ℝ) : geomS d m r * (r - rPlus d m) = r ^ (d - 2) - rPlus d m ^ (d - 2) := geom_sum₂_mul _ _ _

omit hm in
theorem numW_mul (r : ℝ) : numW d m r * (r - rPlus d m) = ((d : ℝ) - 2) * r ^ (d - 2) - rPlus d m * geomS d m r := by
  unfold numW geomS
  rw [Finset.sum_mul, Finset.mul_sum, ← cast_sub_two]
  have h1 : ((d - 2 : ℕ) : ℝ) * r ^ (d - 2) = ∑ _i ∈ Finset.range (d - 2), r ^ (d - 2) := by simp
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < d - 2 := Finset.mem_range.1 hi
  rw [mul_assoc, geom_sum₂_mul, mul_sub, ← pow_add, show i + (d - 2 - i) = d - 2 by omega]
  rw [show d - 2 - i = (d - 2 - 1 - i) + 1 by omega, pow_succ]
  ring

theorem geomS_pos {r : ℝ} (hr : 0 ≤ r) : 0 < geomS d m r := by
  have h := rPlus_pos (d := d) (m := m)
  refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero sub_two_ne_zero), by positivity⟩

omit hd hm in
theorem contDiff_geomS (n : ℕ∞ω) : ContDiff ℝ n (geomS d m) := by unfold geomS; fun_prop

omit hd hm in
theorem contDiff_numW (n : ℕ∞ω) : ContDiff ℝ n (numW d m) := by unfold numW; fun_prop

/-- `w` is C^n at every `r ≥ 0`, analytic included, the horizon and `0` included. -/
theorem contDiffAt_regW (n : ℕ∞ω) {r : ℝ} (hr : 0 ≤ r) : ContDiffAt ℝ n (regW d m) r :=
  (contDiff_numW n).contDiffAt.div (contDiffAt_const.mul (contDiff_geomS n).contDiffAt) (mul_pos sub_two_pos (geomS_pos hr)).ne'

theorem continuousOn_regW : ContinuousOn (regW d m) (Ici 0) := fun _ hr ↦ (contDiffAt_regW 0 hr).continuousAt.continuousWithinAt

/-- **`1/D(r) = (r₊/(d-2))/(r - r₊) + w(r)`** (`:728–732`), for `r > 0`, `r ≠ r₊`. -/
theorem inv_D_eq {r : ℝ} (hr : 0 < r) (hr' : r ≠ rPlus d m) : (D d m r)⁻¹ = scale d m / (r - rPlus d m) + regW d m r := by
  have h1 : r - rPlus d m ≠ 0 := sub_ne_zero.2 hr'
  have h2 := (geomS_pos (d := d) (m := m) hr.le).ne'
  have h3 := (sub_two_pos (d := d)).ne'
  have h4 : r ^ (d - 2) ≠ 0 := (pow_pos hr _).ne'
  have h5 := geomS_mul (d := d) (m := m) r
  have h6 := numW_mul (d := d) (m := m) r
  have h7 : D d m r = geomS d m r * (r - rPlus d m) / r ^ (d - 2) := by rw [h5, D_eq]; field_simp
  rw [h7, scale, regW, inv_div, div_div, div_add_div _ _ (mul_ne_zero h3 h1) (mul_ne_zero h3 h2), div_eq_div_iff (mul_ne_zero h2 h1) (mul_ne_zero (mul_ne_zero h3 h1) (mul_ne_zero h3 h2))]
  linear_combination (-(((d : ℝ) - 2) * geomS d m r * (r - rPlus d m))) * h6

/-! ### The tortoise coordinate -/

variable (d m) in
/-- `W(r) = ∫_c^r w - (r₊/(d-2)) log (c - r₊)` (`:735`): the regular part of `r^*`. -/
def bigW (c r : ℝ) : ℝ := (∫ s in c..r, regW d m s) - scale d m * Real.log (c - rPlus d m)

variable (d m) in
/-- **The tortoise coordinate** `r^*(r) = (r₊/(d-2)) log |r - r₊| + W(r)`, normalised by `r^*(c) = 0`. For `r > r₊` it is (RStar2), `∫_c^r 1/D` (`rStar_eq_integral`). The same formula
is used for `0 < r < r₊`, where it differs from `∫_0^r 1/D` by a constant (`rStar_eq_rStarInt_add`). `Real.log x` is `log |x|`. -/
def rStar (c r : ℝ) : ℝ := scale d m * Real.log (r - rPlus d m) + bigW d m c r

variable (d m) in
/-- `r^*_int(r) = ∫_0^r 1/D` (`:1872`). -/
def rStarInt (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, (D d m s)⁻¹

variable {c r : ℝ}

theorem hasDerivAt_bigW (hc : 0 ≤ c) (hr : 0 ≤ r) : HasDerivAt (bigW d m c) (regW d m r) r := by
  refine HasDerivAt.sub_const _ (intervalIntegral.integral_hasDerivAt_right ?_ ?_ (contDiffAt_regW 0 hr).continuousAt)
  · exact (continuousOn_regW.mono fun x hx ↦ le_trans (le_min hc hr) hx.1).intervalIntegrable
  · have h1 : ∀ᶠ x in 𝓝 r, ContinuousAt (regW d m) x := by
      have := (contDiffAt_regW (d := d) (m := m) 1 hr).eventually (by simp)
      exact this.mono fun x hx ↦ hx.continuousAt
    obtain ⟨u, hu, huo, hru⟩ := eventually_nhds_iff.1 h1
    exact ContinuousOn.stronglyMeasurableAtFilter huo (fun x hx ↦ (hu x hx).continuousWithinAt) r hru

/-- **`dr^*/dr = 1/D`**, on both sides of the horizon. -/
theorem hasDerivAt_rStar (hc : 0 ≤ c) (hr : 0 < r) (hr' : r ≠ rPlus d m) : HasDerivAt (rStar d m c) (D d m r)⁻¹ r := by
  have h1 := (((hasDerivAt_id r).sub_const (rPlus d m)).log (sub_ne_zero.2 hr')).const_mul (scale d m)
  refine (h1.add (hasDerivAt_bigW hc hr.le)).congr_deriv ?_
  rw [inv_D_eq hr hr', mul_one_div]
  rfl

omit hd hm in
theorem rStar_self : rStar d m c c = 0 := by simp [rStar, bigW]

theorem rStar_eq_integral (hc : rPlus d m < c) (hr : rPlus d m < r) : rStar d m c r = ∫ s in c..r, (D d m s)⁻¹ := by
  have h0 : ∀ s ∈ uIcc c r, rPlus d m < s := fun s hs ↦ (lt_min hc hr).trans_le hs.1
  have h1 := rPlus_pos (d := d) (m := m)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := rStar d m c) (fun s hs ↦ hasDerivAt_rStar (h1.trans hc).le (h1.trans (h0 s hs)) (h0 s hs).ne') ?_, rStar_self, sub_zero]
  refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
  have h2 := h0 s hs
  exact (((contDiffOn_D (d := d) (m := m) 0).contDiffAt (isOpen_compl_singleton.mem_nhds (h1.trans h2).ne')).continuousAt.inv₀ (D_pos h2).ne').continuousWithinAt

/-- Two normalisations differ by a constant. -/
theorem rStar_sub_rStar {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hr : 0 ≤ r) :
    rStar d m c r - rStar d m c' r = (∫ s in c..c', regW d m s) - scale d m * Real.log (c - rPlus d m) + scale d m * Real.log (c' - rPlus d m) := by
  have hi : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → IntervalIntegrable (regW d m) volume x y := fun hx hy ↦
    (continuousOn_regW.mono fun z hz ↦ le_trans (le_min hx hy) hz.1).intervalIntegrable
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi hc hc') (hi hc' hr)
  unfold rStar bigW
  linarith

omit hd hm in
theorem regW_three (m r : ℝ) : regW 3 m r = 1 := by
  simp [regW, numW, geomS]
  norm_num

/-- **`d = 3`**: the coordinate of (RStar), `r + 2m log (r/2m - 1)`, up to the normalisation; it is `rStar 3 m c` when it vanishes at `c`. -/
theorem rStar_three [Fact (3 ≤ 3)] (hc : 2 * m < c) (hr' : r ≠ 2 * m) :
    rStar 3 m c r = (r + 2 * m * Real.log (r / (2 * m) - 1)) - (c + 2 * m * Real.log (c / (2 * m) - 1)) := by
  have h0 : 0 < 2 * m := mul_pos two_pos hm.out
  have h1 : ∀ x, x ≠ 2 * m → Real.log (x / (2 * m) - 1) = Real.log (x - 2 * m) - Real.log (2 * m) := fun x hx ↦ by
    rw [← Real.log_div (sub_ne_zero.2 hx) h0.ne']; congr 1; rw [sub_div, div_self h0.ne']
  have h2 : ∫ s in c..r, regW 3 m s = r - c := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s _ ↦ regW_three m s]
    simp
  rw [h1 r hr', h1 c hc.ne', rStar, bigW, h2, scale_three, rPlus_three]
  ring

theorem strictMonoOn_rStar (hc : 0 ≤ c) : StrictMonoOn (rStar d m c) (Ioi (rPlus d m)) := by
  have h0 := rPlus_pos (d := d) (m := m)
  have h1 : ∀ r ∈ Ioi (rPlus d m), HasDerivAt (rStar d m c) (D d m r)⁻¹ r := fun r hr ↦ hasDerivAt_rStar hc (h0.trans hr) (ne_of_gt hr)
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) (fun r hr ↦ (h1 r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [interior_Ioi] at hr
  rw [(h1 r hr).deriv]
  exact inv_pos.2 (D_pos hr)

theorem strictAntiOn_rStar (hc : 0 ≤ c) : StrictAntiOn (rStar d m c) (Ioo 0 (rPlus d m)) := by
  have h1 : ∀ r ∈ Ioo 0 (rPlus d m), HasDerivAt (rStar d m c) (D d m r)⁻¹ r := fun r hr ↦ hasDerivAt_rStar hc hr.1 hr.2.ne
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun r hr ↦ (h1 r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [interior_Ioo] at hr
  rw [(h1 r hr).deriv]
  exact inv_lt_zero.2 (D_neg hr.1 hr.2)

/-- `r^* → -∞` at the horizon, from both sides. -/
theorem tendsto_rStar_rPlus (hc : 0 ≤ c) : Tendsto (rStar d m c) (𝓝[≠] (rPlus d m)) atBot := by
  have h1 : Tendsto (fun r ↦ r - rPlus d m) (𝓝[≠] (rPlus d m)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun r hr ↦ sub_ne_zero.2 hr⟩
    have : Tendsto (fun r ↦ r - rPlus d m) (𝓝 (rPlus d m)) (𝓝 (rPlus d m - rPlus d m)) := (continuous_id.sub continuous_const).tendsto _
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (Real.tendsto_log_nhdsNE_zero.comp h1).const_mul_atBot (scale_pos (d := d) (m := m))
  exact h2.atBot_add ((hasDerivAt_bigW hc rPlus_pos.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- `r^* → ∞` at infinity. -/
theorem tendsto_rStar_atTop (hc : 0 ≤ c) : Tendsto (rStar d m c) atTop atTop := by
  have h0 := rPlus_pos (d := d) (m := m)
  have h1 : ∀ r ∈ Ioi (rPlus d m), HasDerivAt (fun r ↦ rStar d m c r - r) ((D d m r)⁻¹ - 1) r := fun r hr ↦
    (hasDerivAt_rStar hc (h0.trans hr) (ne_of_gt hr)).sub (hasDerivAt_id r)
  have h2 : MonotoneOn (fun r ↦ rStar d m c r - r) (Ioi (rPlus d m)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun r hr ↦ (h1 r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (h1 r (interior_subset hr)).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
    have hr' := interior_subset hr
    rw [(h1 r hr').deriv, sub_nonneg]
    exact (one_le_inv₀ (D_pos hr')).2 (D_lt_one (h0.trans hr')).le
  refine tendsto_atTop_mono' _ (f₁ := fun r ↦ r + (rStar d m c (rPlus d m + 1) - (rPlus d m + 1))) ?_ (tendsto_atTop_add_const_right _ _ tendsto_id)
  filter_upwards [eventually_ge_atTop (rPlus d m + 1)] with r hr
  have h3 : rPlus d m < rPlus d m + 1 := lt_add_one _
  have := h2 (mem_Ioi.2 h3) (mem_Ioi.2 (h3.trans_le hr)) hr
  simp only at this
  linarith

/-- **`r^*` is a bijection of `]r₊, ∞[` on `ℝ`** (`:732`), increasing (`strictMonoOn_rStar`). -/
theorem bijOn_rStar (hc : 0 ≤ c) : BijOn (rStar d m c) (Ioi (rPlus d m)) univ := by
  refine ⟨fun _ _ ↦ mem_univ _, (strictMonoOn_rStar hc).injOn, ?_⟩
  have h0 := rPlus_pos (d := d) (m := m)
  have hcont : ContinuousOn (rStar d m c) (Ioi (rPlus d m)) := fun r hr ↦ (hasDerivAt_rStar hc (h0.trans hr) (ne_of_gt hr)).continuousAt.continuousWithinAt
  refine hcont.surjOn_of_tendsto ⟨rPlus d m + 1, by simp⟩ ?_ ?_
  · rw [tendsto_comp_coe_Ioi_atBot]
    exact (tendsto_rStar_rPlus hc).mono_left (nhdsWithin_mono _ fun x hx ↦ ne_of_gt hx)
  · rw [tendsto_comp_val_Ioi_atTop]
    exact tendsto_rStar_atTop hc

/-! ### The interior -/

theorem rStar_eq_rStarInt_add (hc : 0 ≤ c) (hr : 0 ≤ r) (hr' : r < rPlus d m) : rStar d m c r = rStarInt d m r + rStar d m c 0 := by
  have h2m := rPlus_pow (d := d) (m := m)
  have hcont : ContinuousOn (rStar d m c) (Icc 0 r) := fun s hs ↦ by
    have h1 : ContinuousAt (fun s ↦ scale d m * Real.log (s - rPlus d m)) s :=
      ((continuousAt_id.sub continuousAt_const).log (sub_ne_zero.2 (hs.2.trans_lt hr').ne)).const_mul _
    exact (h1.add (hasDerivAt_bigW hc hs.1).continuousAt).continuousWithinAt
  have hden : ∀ s ∈ Icc 0 r, s ^ (d - 2) - 2 * m ≠ 0 := fun s hs ↦ by
    rw [← h2m]; exact (sub_neg.2 (pow_lt_pow_left₀ (hs.2.trans_lt hr') hs.1 sub_two_ne_zero)).ne
  have hint : IntervalIntegrable (fun s ↦ (D d m s)⁻¹) volume 0 r := by
    have h1 : IntervalIntegrable (fun s ↦ s ^ (d - 2) / (s ^ (d - 2) - 2 * m)) volume 0 r := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hr]
      exact (continuousOn_id.pow _).div ((continuousOn_id.pow _).sub continuousOn_const) hden
    refine h1.congr fun s hs ↦ ?_
    rw [uIoc_of_le hr] at hs
    have h3 : s ^ (d - 2) ≠ 0 := (pow_pos hs.1 _).ne'
    simp only [D]
    rw [one_sub_div h3, inv_div]
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hcont (fun s hs ↦ hasDerivAt_rStar hc hs.1 (hs.2.trans hr').ne) hint
  rw [rStarInt, h1]; ring

theorem hasDerivAt_rStarInt (hr : 0 < r) (hr' : r < rPlus d m) : HasDerivAt (rStarInt d m) (D d m r)⁻¹ r := by
  refine ((hasDerivAt_rStar (c := 0) le_rfl hr hr'.ne).sub_const (rStar d m 0 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr hr'] with s hs
  rw [rStar_eq_rStarInt_add le_rfl hs.1.le hs.2]; ring

omit hd hm in
theorem rStarInt_zero : rStarInt d m 0 = 0 := by simp [rStarInt]

/-- `r^*_int` is continuous on `[0, r₊[`, so `r^*_int(r) → 0` as `r → 0`. -/
theorem continuousOn_rStarInt : ContinuousOn (rStarInt d m) (Ico 0 (rPlus d m)) := by
  have h1 : ContinuousOn (fun r ↦ rStar d m 0 r - rStar d m 0 0) (Ico 0 (rPlus d m)) := fun s hs ↦ by
    have h1 : ContinuousAt (fun s ↦ scale d m * Real.log (s - rPlus d m)) s :=
      ((continuousAt_id.sub continuousAt_const).log (sub_ne_zero.2 hs.2.ne)).const_mul _
    exact ((h1.add (hasDerivAt_bigW le_rfl hs.1).continuousAt).sub continuousAt_const).continuousWithinAt
  exact h1.congr fun s hs ↦ by simp only [rStar_eq_rStarInt_add le_rfl hs.1 hs.2]; ring

theorem strictAntiOn_rStarInt : StrictAntiOn (rStarInt d m) (Ico 0 (rPlus d m)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) continuousOn_rStarInt fun r hr ↦ ?_
  rw [interior_Ico] at hr
  rw [(hasDerivAt_rStarInt hr.1 hr.2).deriv]
  exact inv_lt_zero.2 (D_neg hr.1 hr.2)

theorem rStarInt_neg (hr : 0 < r) (hr' : r < rPlus d m) : rStarInt d m r < 0 := by
  simpa [rStarInt_zero] using strictAntiOn_rStarInt (d := d) (m := m) ⟨le_rfl, rPlus_pos⟩ ⟨hr.le, hr'⟩ hr

/-! ### Regularity -/

omit hd hm in
/-- A primitive of a C^∞ function on an open set is C^∞. -/
theorem contDiffOn_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (h : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf' : ContDiffOn ℝ ∞ f' s) :
    ContDiffOn ℝ ∞ f s :=
  (contDiffOn_infty_iff_deriv_of_isOpen hs).2 ⟨fun x hx ↦ (h x hx).differentiableAt.differentiableWithinAt, hf'.congr fun x hx ↦ (h x hx).deriv⟩

theorem contDiffAt_inv_D (n : ℕ∞ω) (hr : 0 < r) (hr' : r ≠ rPlus d m) : ContDiffAt ℝ n (fun r ↦ (D d m r)⁻¹) r :=
  ((contDiffOn_D n).contDiffAt (isOpen_compl_singleton.mem_nhds hr.ne')).inv ((D_ne_zero_iff hr).2 hr')

/-- **`r^*` is smooth** on `]0, ∞[ \ {r₊}`. -/
theorem contDiffOn_rStar (hc : 0 ≤ c) : ContDiffOn ℝ ∞ (rStar d m c) (Ioi 0 \ {rPlus d m}) :=
  contDiffOn_of_hasDerivAt (isOpen_Ioi.sdiff isClosed_singleton) (fun _ hx ↦ hasDerivAt_rStar hc hx.1 hx.2)
    fun _ hx ↦ (contDiffAt_inv_D _ hx.1 hx.2).contDiffWithinAt

/-! ### `F̃` -/

variable (d m) in
/-- `F̃(r) = (r - r₊) e^{(d-2) W(r)/r₊}` (`:739–741`), for every `r`. -/
def tildeF (c r : ℝ) : ℝ := (r - rPlus d m) * Real.exp (bigW d m c r / scale d m)

omit hd hm in
theorem exp_rStar [Fact (3 ≤ d)] [Fact (0 < m)] (hr : r ≠ rPlus d m) : Real.exp (rStar d m c r / scale d m) = |r - rPlus d m| * Real.exp (bigW d m c r / scale d m) := by
  have h := (scale_pos (d := d) (m := m)).ne'
  rw [rStar, add_div, mul_div_cancel_left₀ _ h, Real.exp_add, Real.exp_log_eq_abs (sub_ne_zero.2 hr)]

/-- `F = e^{(d-2) r^*/r₊}` outside the horizon. -/
theorem tildeF_eq_exp (hr : rPlus d m < r) : tildeF d m c r = Real.exp (rStar d m c r / scale d m) := by
  rw [exp_rStar hr.ne', abs_of_pos (sub_pos.2 hr), tildeF]

/-- Inside, `F̃ = -e^{(d-2) r^*/r₊}`. -/
theorem tildeF_eq_neg_exp (hr : r < rPlus d m) : tildeF d m c r = -Real.exp (rStar d m c r / scale d m) := by
  rw [exp_rStar hr.ne, abs_of_neg (sub_neg.2 hr), tildeF]; ring

/-- **`F̃′ > 0` on `]0, ∞[`** (`:743`), the horizon included: `F̃′(r) = ((d-2)/r₊) r^{d-2} S(r)⁻¹ e^{(d-2) W(r)/r₊}`, where `r^{d-2} - r₊^{d-2} = S(r) (r - r₊)`. -/
theorem hasDerivAt_tildeF (hc : 0 ≤ c) (hr : 0 ≤ r) :
    HasDerivAt (tildeF d m c) (r ^ (d - 2) / (scale d m * geomS d m r) * Real.exp (bigW d m c r / scale d m)) r := by
  have h1 := ((hasDerivAt_id r).sub_const (rPlus d m)).mul (((hasDerivAt_bigW (d := d) (m := m) hc hr).div_const (scale d m)).exp)
  refine h1.congr_deriv ?_
  have h2 := (geomS_pos (d := d) (m := m) hr).ne'
  have h3 := (sub_two_pos (d := d)).ne'
  have h4 := (scale_pos (d := d) (m := m)).ne'
  have h6 := numW_mul (d := d) (m := m) r
  have h7 : scale d m * ((d : ℝ) - 2) = rPlus d m := by unfold scale; field_simp
  have h8 : 1 + (r - rPlus d m) * (regW d m r / scale d m) = r ^ (d - 2) / (scale d m * geomS d m r) := by
    unfold regW
    field_simp
    linear_combination h6 + geomS d m r * h7
  rw [← h8]
  simp only [id]
  ring

theorem deriv_tildeF_pos (hc : 0 ≤ c) (hr : 0 < r) : 0 < deriv (tildeF d m c) r := by
  rw [(hasDerivAt_tildeF hc hr.le).deriv]
  exact mul_pos (div_pos (pow_pos hr _) (mul_pos scale_pos (geomS_pos hr.le))) (Real.exp_pos _)

end Schwarzschild
end Lorentz
