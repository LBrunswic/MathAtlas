import Lorentz.Schwarzschild

/-!
# The inverse of `F̃`: the radius on the maximal extension

Programme target T-loc-schwarzschild-plane (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 1. Source: Sbierski, arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex:680–752`).
**No label is marked**: § 4.1 has no ledger row.

One real variable, every `d ≥ 3` and `m > 0`; `r^*` is normalised by `r^*(c) = 0`, `c ≥ 0`.

* `kruskalBound d m c = r₊ e^{(d-2) W(0)/r₊}`, positive: the paper's `H` is `{uv < kruskalBound}` (`:748`); `F̃(0) = -kruskalBound`.
* **`bijOn_tildeF`**: `F̃` is a bijection of `]0, ∞[` on `]-kruskalBound, ∞[`, increasing (`strictMonoOn_tildeF`); smooth (`contDiffOn_tildeF`).
* `invTildeF`: its inverse; **smooth** (`contDiffOn_invTildeF`), with derivative `1/F̃′`.
* `tildeF_three`, `kruskalBound_three`: for `d = 3` and the normalisation (RStar), `F̃(r) = (r/2m - 1) e^{r/2m}` and the bound is `1`; `exists_normalisation_three`: some `c > 2m` gives it.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| `r^*` normalised by `c > r₊`, or by (RStar) for `d = 3` | ⚠ weakened: any `c ≥ 0` |

## SCOPE (disclosed)

* The paper says « analytic »; here smooth, C^∞.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable (d : ℕ) (m : ℝ)

/-- The bound of `uv` on the maximal extension: `r₊ e^{(d-2) W(0)/r₊}` (`:748`). -/
def kruskalBound (c : ℝ) : ℝ := rPlus d m * Real.exp (bigW d m c 0 / scale d m)

/-- The derivative of `F̃`, as an explicit function. -/
def dTildeF (c r : ℝ) : ℝ := r ^ (d - 2) / (scale d m * geomS d m r) * Real.exp (bigW d m c r / scale d m)

/-- **The inverse of `F̃ : ]0, ∞[ → ]-kruskalBound, ∞[`**. -/
def invTildeF (c x : ℝ) : ℝ := Function.invFunOn (tildeF d m c) (Ioi 0) x

variable {d m} {c r x : ℝ}

theorem tildeF_zero : tildeF d m c 0 = -kruskalBound d m c := by rw [tildeF, kruskalBound]; ring

section Main

variable [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

omit hd in
theorem kruskalBound_pos : 0 < kruskalBound d m c := mul_pos rPlus_pos (Real.exp_pos _)

omit hd hm in
theorem tildeF_rPlus : tildeF d m c (rPlus d m) = 0 := by simp [tildeF]

theorem dTildeF_pos (hr : 0 < r) : 0 < dTildeF d m c r := mul_pos (div_pos (pow_pos hr _) (mul_pos scale_pos (geomS_pos hr.le))) (Real.exp_pos _)

theorem hasDerivAt_tildeF' (hc : 0 ≤ c) (hr : 0 ≤ r) : HasDerivAt (tildeF d m c) (dTildeF d m c r) r := hasDerivAt_tildeF hc hr

theorem deriv_tildeF (hc : 0 ≤ c) (hr : 0 ≤ r) : deriv (tildeF d m c) r = dTildeF d m c r := (hasDerivAt_tildeF' hc hr).deriv

theorem strictMonoOn_tildeF (hc : 0 ≤ c) : StrictMonoOn (tildeF d m c) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun r hr ↦ (hasDerivAt_tildeF' hc hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [interior_Ici] at hr
  exact deriv_tildeF_pos hc hr

theorem tendsto_tildeF_atTop (hc : 0 ≤ c) : Tendsto (tildeF d m c) atTop atTop := by
  have h1 : Tendsto (fun r ↦ Real.exp (rStar d m c r / scale d m)) atTop atTop := Real.tendsto_exp_atTop.comp ((tendsto_rStar_atTop hc).atTop_div_const scale_pos)
  exact h1.congr' ((eventually_gt_atTop (rPlus d m)).mono fun r hr ↦ (tildeF_eq_exp hr).symm)

/-- **`F̃` is a bijection of `]0, ∞[` on `]-r₊ e^{(d-2) W(0)/r₊}, ∞[`** (`:741–746`). -/
theorem bijOn_tildeF (hc : 0 ≤ c) : BijOn (tildeF d m c) (Ioi 0) (Ioi (-kruskalBound d m c)) := by
  have h1 := strictMonoOn_tildeF (d := d) (m := m) hc
  refine ⟨fun r hr ↦ ?_, h1.injOn.mono Ioi_subset_Ici_self, fun x hx ↦ ?_⟩
  · rw [mem_Ioi, ← tildeF_zero]; exact h1 self_mem_Ici (mem_Ici.2 (le_of_lt hr)) hr
  · obtain ⟨b, hb0, hb⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((tendsto_tildeF_atTop (d := d) (m := m) hc).eventually_ge_atTop x)).exists
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hb0 (fun r hr ↦ (hasDerivAt_tildeF' (d := d) (m := m) hc hr.1).continuousAt.continuousWithinAt) ⟨by rw [tildeF_zero]; exact le_of_lt hx, hb⟩
    refine ⟨r, lt_of_le_of_ne hr.1 ?_, rfl⟩
    rintro rfl
    rw [mem_Ioi, tildeF_zero] at hx
    exact lt_irrefl _ hx

theorem invTildeF_pos (hc : 0 ≤ c) (hx : -kruskalBound d m c < x) : 0 < invTildeF d m c x := Function.invFunOn_mem ((bijOn_tildeF hc).surjOn hx)

theorem tildeF_invTildeF (hc : 0 ≤ c) (hx : -kruskalBound d m c < x) : tildeF d m c (invTildeF d m c x) = x := Function.invFunOn_eq ((bijOn_tildeF hc).surjOn hx)

theorem invTildeF_tildeF (hc : 0 ≤ c) (hr : 0 < r) : invTildeF d m c (tildeF d m c r) = r := by
  have h := (bijOn_tildeF (d := d) (m := m) hc).mapsTo hr
  exact (bijOn_tildeF hc).injOn (invTildeF_pos hc h) hr (tildeF_invTildeF hc h)

/-- `r > r₊` where `x > 0`, `r = r₊` at `x = 0`, `r < r₊` where `x < 0`. -/
theorem rPlus_lt_invTildeF_iff (hc : 0 ≤ c) (hx : -kruskalBound d m c < x) : (rPlus d m < invTildeF d m c x ↔ 0 < x) ∧ (invTildeF d m c x < rPlus d m ↔ x < 0) := by
  have h1 := strictMonoOn_tildeF (d := d) (m := m) hc
  have h2 := invTildeF_pos hc hx
  have h3 : rPlus d m ∈ Ici (0 : ℝ) := (rPlus_pos (d := d) (m := m)).le
  constructor
  · rw [← h1.lt_iff_lt h3 h2.le, tildeF_rPlus, tildeF_invTildeF hc hx]
  · rw [← h1.lt_iff_lt h2.le h3, tildeF_rPlus, tildeF_invTildeF hc hx]

theorem invTildeF_zero (hc : 0 ≤ c) : invTildeF d m c 0 = rPlus d m := by
  have h := invTildeF_tildeF (d := d) (m := m) hc (rPlus_pos (d := d) (m := m))
  rwa [tildeF_rPlus] at h

/-! ### Regularity -/

theorem contDiffOn_dTildeF (hc : 0 ≤ c) : ContDiffOn ℝ ∞ (dTildeF d m c) (Ioi 0) := by
  have h1 : ContDiffOn ℝ ∞ (bigW d m c) (Ioi 0) := contDiffOn_of_hasDerivAt isOpen_Ioi (fun r hr ↦ hasDerivAt_bigW hc (le_of_lt hr))
    fun r hr ↦ (contDiffAt_regW ∞ (le_of_lt hr)).contDiffWithinAt
  refine ContDiffOn.mul (ContDiffOn.div (by fun_prop) (contDiffOn_const.mul (contDiff_geomS ∞).contDiffOn) fun r hr ↦ ?_) (h1.div_const _).exp
  exact (mul_pos scale_pos (geomS_pos (le_of_lt hr))).ne'

/-- **`F̃` is smooth on `]0, ∞[`**, the horizon included. -/
theorem contDiffOn_tildeF (hc : 0 ≤ c) : ContDiffOn ℝ ∞ (tildeF d m c) (Ioi 0) :=
  contDiffOn_of_hasDerivAt isOpen_Ioi (fun _ hr ↦ hasDerivAt_tildeF' hc (le_of_lt hr)) (contDiffOn_dTildeF hc)

theorem continuousOn_invTildeF (hc : 0 ≤ c) : ContinuousOn (invTildeF d m c) (Ioi (-kruskalBound d m c)) := fun x hx ↦ by
  have h1 : StrictMonoOn (invTildeF d m c) (Ioi (-kruskalBound d m c)) := fun x hx y hy hxy ↦ by
    rw [← (strictMonoOn_tildeF (d := d) (m := m) hc).lt_iff_lt (invTildeF_pos (d := d) (m := m) hc hx).le (invTildeF_pos (d := d) (m := m) hc hy).le, tildeF_invTildeF hc hx, tildeF_invTildeF hc hy]
    exact hxy
  refine (h1.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hx) (mem_of_superset (Ioi_mem_nhds (invTildeF_pos (d := d) (m := m) hc hx)) fun r hr ↦ ?_)).continuousWithinAt
  exact ⟨tildeF d m c r, (bijOn_tildeF hc).mapsTo hr, invTildeF_tildeF hc hr⟩

theorem hasDerivAt_invTildeF (hc : 0 ≤ c) (hx : -kruskalBound d m c < x) : HasDerivAt (invTildeF d m c) (dTildeF d m c (invTildeF d m c x))⁻¹ x := by
  have h1 := invTildeF_pos hc hx
  refine (hasDerivAt_tildeF' hc h1.le).of_local_left_inverse ((continuousOn_invTildeF hc).continuousAt (Ioi_mem_nhds hx)) (dTildeF_pos h1).ne' ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using tildeF_invTildeF hc hy

/-- **The inverse of `F̃` is smooth**. -/
theorem contDiffOn_invTildeF (hc : 0 ≤ c) : ContDiffOn ℝ ∞ (invTildeF d m c) (Ioi (-kruskalBound d m c)) := by
  refine contDiffOn_infty.2 fun j ↦ ?_
  induction j with
  | zero => exact contDiffOn_zero.2 (continuousOn_invTildeF hc)
  | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℕ∞ω) = j + 1 from rfl]
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2 ⟨fun x hx ↦ (hasDerivAt_invTildeF hc hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h1 := ((contDiffOn_dTildeF (d := d) (m := m) hc).of_le (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)).comp ih fun x hx ↦ invTildeF_pos hc hx
    exact (h1.inv fun x hx ↦ (dTildeF_pos (invTildeF_pos (d := d) (m := m) hc hx)).ne').congr fun x hx ↦ (hasDerivAt_invTildeF hc hx).deriv

end Main

/-! ### Dimension `3 + 1` -/

section Three

variable [Fact (3 ≤ 3)] [hm : Fact (0 < m)]

/-- (RStar): `r^*(r) = r + 2m log(r/2m - 1)`, whose zero is `c`. -/
def IsPrintedNormalisation (m c : ℝ) : Prop := 2 * m < c ∧ c + 2 * m * Real.log (c / (2 * m) - 1) = 0

/-- The normalisation (RStar) is one of those of this file. -/
theorem exists_normalisation_three : ∃ c, IsPrintedNormalisation m c := by
  have h0 := hm.out
  obtain ⟨c, hc, h⟩ := (bijOn_rStar (d := 3) (m := m) (c := 2 * m + 1) (by linarith)).surjOn (mem_univ (-(2 * m + 1 + 2 * m * Real.log ((2 * m + 1) / (2 * m) - 1))))
  rw [mem_Ioi, rPlus_three] at hc
  refine ⟨c, hc, ?_⟩
  rw [rStar_three (by linarith) hc.ne'] at h
  linarith

omit [Fact (3 ≤ 3)] in
/-- **`F̃(r) = (r/2m - 1) e^{r/2m}`** for `d = 3` (`:688`), with the normalisation (RStar). -/
theorem tildeF_three (hc : IsPrintedNormalisation m c) (r : ℝ) : tildeF 3 m c r = (r / (2 * m) - 1) * Real.exp (r / (2 * m)) := by
  have h0 : 0 < 2 * m := mul_pos two_pos hm.out
  have h1 : bigW 3 m c r = r - 2 * m * Real.log (2 * m) := by
    have h2 : ∫ s in c..r, regW 3 m s = r - c := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s _ ↦ regW_three m s]; simp
    have h3 : Real.log (c / (2 * m) - 1) = Real.log (c - 2 * m) - Real.log (2 * m) := by
      rw [← Real.log_div (sub_pos.2 hc.1).ne' h0.ne']; congr 1; rw [sub_div, div_self h0.ne']
    have h4 := hc.2
    rw [h3] at h4
    rw [bigW, h2, scale_three, rPlus_three]
    linarith
  rw [tildeF, h1, scale_three, rPlus_three, sub_div, mul_div_cancel_left₀ _ h0.ne', Real.exp_sub, Real.exp_log h0, div_sub_one h0.ne']
  ring

omit [Fact (3 ≤ 3)] in
/-- For `d = 3`, `H = {uv < 1}` (`:671`). -/
theorem kruskalBound_three (hc : IsPrintedNormalisation m c) : kruskalBound 3 m c = 1 := by
  have h := tildeF_zero (d := 3) (m := m) (c := c)
  rw [tildeF_three hc] at h
  simp at h
  linarith

omit [Fact (3 ≤ 3)] in
/-- `F̃′(r) = (r/4m²) e^{r/2m}` for `d = 3` (`:693`). -/
theorem deriv_tildeF_three (hc : IsPrintedNormalisation m c) (r : ℝ) : deriv (tildeF 3 m c) r = r / (4 * m ^ 2) * Real.exp (r / (2 * m)) := by
  have h0 : 0 < m := hm.out
  rw [show tildeF 3 m c = fun r ↦ (r / (2 * m) - 1) * Real.exp (r / (2 * m)) from funext (tildeF_three hc)]
  have h1 := (((hasDerivAt_id r).div_const (2 * m)).sub_const 1).mul ((hasDerivAt_id r).div_const (2 * m)).exp
  refine h1.deriv.trans ?_
  simp only [id]
  field_simp
  ring

end Three

end Schwarzschild

end Lorentz
