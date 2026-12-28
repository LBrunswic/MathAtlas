import Causal.Remarks.BranchedMorphisms.Covering
import Causal.Remarks.SingularSmooth.Coordinates
import Causal.Port.BPrimeE0

/-!
# The double cover of `E₀ ∩ {τ > 0}` branched along a timelike geodesic

Programme target `T-loc-singular-two-lines` (layer 3, models `E₀` and `E_{4π}`). No label of ETT is certified; cited: `defi:causal_Ealpha`, `defi:causal_E0` — `ETT.tex:1336–1347`. The metric of `E₀` is that of DEC-150, `-2dτdr + dr² + r²dθ²`.

* `zeta : E₀ → ℂ`: continuous; for `τ > 0` it vanishes exactly on the geodesic `{z = τ}` (`zeta_eq_zero`); on `{Re z > 0}` it is the coordinate `x + iy` of the flat chart `c₀` (`planeCoord_c₀`). Its two terms use
  `θ²` and `arcsin (sin θ)`, which are continuous on the circle, so that it is defined through `θ = π`. On `{Re z < 0}` it has no geometric meaning; only its zeros matter. It does not vanish on the axis `{z = 0}`, where it is
  `τ`: a loop around the axis lifts to a loop, and the cover is trivial there.
* **`Dbl = {(p, w) | τ(p) > 0, w² = ζ(p)}`**, with `pr (p, w) = p`.
* `Dbl.sheet`: off `{w = 0}` the projection is a local homeomorphism. `Dbl.branch`: near `{w = 0}`, the chart `(p, w) ↦ (t(p), w|w|)` into `E_{4π}`, in its coordinates `(t, r e^{iθ/2})`; it reads the double cover
  `E_{4π} → E^{1,2}` as `pr` (`dev_branchMap`).
* `isConnected_univ`: four half-sheets, each the image of a convex set, all through one point of the branch line.
* `isCompact_preimage_pr`, `finite_fibre`: the projection is proper over `{τ > 0}`, with finite fibres.

## SCOPE (disclosed)

* The space is not identified with `(0, ∞) × ℂ`; it is homeomorphic to it by hand.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace Complex
open scoped Real

noncomputable section

namespace TwoLines

open E0 E0GX BPrimeE0 SingularSmooth BranchedMorphisms EAlphaGX

/-! ### The function -/

/-- **The square function** `ζ(τ, r e^{iθ}) = (τ + rθ²/2 - r) - i r arcsin(sin θ)`, `|θ| ≤ π`: on `{Re z > 0}` the spacelike coordinate `x + iy` of the flat chart. -/
def zeta (x : E0) : ℂ :=
  ⟨x.1 + ‖x.2‖ * Real.arccos (x.2.re / ‖x.2‖) ^ 2 / 2 - ‖x.2‖, -(‖x.2‖ * Real.arcsin (x.2.im / ‖x.2‖))⟩

theorem continuous_norm_mul {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : ∀ s, |f s| ≤ b) {l : ℂ → ℝ} (hl : Continuous l) :
    Continuous fun z : ℂ ↦ ‖z‖ * f (l z / ‖z‖) := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, norm_zero, zero_mul]
    refine squeeze_zero_norm (a := fun z : ℂ ↦ ‖z‖ * b) (fun z ↦ ?_) (by simpa using (continuous_norm (E := ℂ)).tendsto 0 |>.mul_const b)
    rw [Real.norm_eq_abs, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg z)
  · exact continuous_norm.continuousAt.mul (hf.continuousAt.comp (hl.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.2 hz)))

theorem continuous_zeta : Continuous zeta := by
  have h1 : Continuous fun z : ℂ ↦ ‖z‖ * Real.arccos (z.re / ‖z‖) ^ 2 :=
    continuous_norm_mul (f := fun s ↦ Real.arccos s ^ 2) (Real.continuous_arccos.pow 2) (b := π ^ 2)
      (fun s ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (Real.arccos_nonneg s) (Real.arccos_le_pi s) 2) continuous_re
  have h2 : Continuous fun z : ℂ ↦ ‖z‖ * Real.arcsin (z.im / ‖z‖) :=
    continuous_norm_mul (f := Real.arcsin) Real.continuous_arcsin (b := π / 2)
      (fun s ↦ abs_le.2 ⟨by linarith [Real.neg_pi_div_two_le_arcsin s], Real.arcsin_le_pi_div_two s⟩) continuous_im
  have h3 : zeta = fun x : E0 ↦ ((x.1 + ‖x.2‖ * Real.arccos (x.2.re / ‖x.2‖) ^ 2 / 2 - ‖x.2‖ : ℝ) : ℂ) +
      ((-(‖x.2‖ * Real.arcsin (x.2.im / ‖x.2‖)) : ℝ) : ℂ) * I := by
    funext x; apply Complex.ext <;> simp [zeta, -ofReal_pow]
  rw [h3]
  exact (continuous_ofReal.comp ((continuous_fst.add ((h1.comp continuous_snd).div_const 2)).sub continuous_snd.norm)).add
    ((continuous_ofReal.comp (h2.comp continuous_snd).neg).mul continuous_const)

/-- For `τ > 0`, `ζ = 0` exactly on the timelike line `{θ = 0, r = τ}`. -/
theorem zeta_eq_zero {x : E0} (hx : 0 < x.1) (h : zeta x = 0) : x.2 = x.1 := by
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp only [zeta, zero_re, zero_im] at h1 h2
  have h0 : x.2 ≠ 0 := by
    rintro h0
    rw [h0] at h1; simp at h1; linarith
  have hn : 0 < ‖x.2‖ := norm_pos_iff.2 h0
  have him : x.2.im = 0 := by
    have h3 : Real.arcsin (x.2.im / ‖x.2‖) = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 h2) with h3 | h3
      · exact absurd h3 hn.ne'
      · exact h3
    rcases div_eq_zero_iff.1 (Real.arcsin_eq_zero_iff.1 h3) with h3 | h3
    · exact h3
    · exact absurd h3 hn.ne'
  have hz : x.2 = (x.2.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hnr : ‖x.2‖ = |x.2.re| := by rw [hz, norm_real, Real.norm_eq_abs, ofReal_re]
  rcases lt_or_ge x.2.re 0 with hr | hr
  · rw [hnr, abs_of_neg hr, div_neg, div_self hr.ne, Real.arccos_neg, Real.arccos_one, sub_zero] at h1
    have h5 : (9 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_pos (neg_pos.2 hr) (sub_pos.2 h5)]
  · have hr' : 0 < x.2.re := lt_of_le_of_ne hr fun h3 ↦ h0 (by rw [hz, ← h3, ofReal_zero])
    rw [hnr, abs_of_pos hr', div_self hr'.ne', Real.arccos_one] at h1
    rw [hz]; congr 1; linarith

theorem zeta_self {t : ℝ} (ht : 0 < t) : zeta (t, (t : ℂ)) = 0 := by
  have h : |t| = t := abs_of_pos ht
  apply Complex.ext <;> simp [zeta, h, div_self ht.ne']

theorem zeta_axis (t : ℝ) : zeta (t, 0) = t := by
  apply Complex.ext <;> simp [zeta]

/-- **On `{Re z > 0}`, `ζ` is the spacelike coordinate of the flat chart.** -/
theorem planeCoord_c₀ {x : E0} (hx : 0 < x.2.re) : (planeCoord (c₀ x)).2 = zeta x := by
  have h0 : x.2 ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hn : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hang : angle y₀ x = arg x.2 := by simp [angle, y₀]
  have hc : c₀ x = nullToMink (2 * x.1 + rad x * arg x.2 ^ 2 - rad x, rad x, -(rad x * arg x.2)) := by
    change nullToMink (lift x (angle y₀ x)) = _
    rw [hang]; rfl
  have h1 : Real.arcsin (x.2.im / ‖x.2‖) = arg x.2 := (arg_of_re_nonneg hx.le).symm
  have h2 : Real.arccos (x.2.re / ‖x.2‖) ^ 2 = arg x.2 ^ 2 := by
    rw [← cos_arg h0, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (abs_arg_le_pi _), sq_abs]
  rw [hc, planeCoord_apply, nullToMink_apply]
  apply Complex.ext
  · simp [zeta, h2, rad, orthonormalBasisOneI, -ofReal_pow]; ring
  · simp [zeta, h1, rad, orthonormalBasisOneI, -ofReal_pow]

/-! ### The branched double cover -/

/-- **The double cover** of `E₀ ∩ {τ > 0}` branched along the timelike line `{θ = 0, r = τ}`. -/
def Dbl : Type := {x : E0 × ℂ // 0 < x.1.1 ∧ x.2 ^ 2 = zeta x.1}

instance : TopologicalSpace Dbl := inferInstanceAs (TopologicalSpace {x : E0 × ℂ // 0 < x.1.1 ∧ x.2 ^ 2 = zeta x.1})
instance : T2Space Dbl := inferInstanceAs (T2Space {x : E0 × ℂ // 0 < x.1.1 ∧ x.2 ^ 2 = zeta x.1})
instance : SecondCountableTopology Dbl := inferInstanceAs (SecondCountableTopology {x : E0 × ℂ // 0 < x.1.1 ∧ x.2 ^ 2 = zeta x.1})

namespace Dbl

/-- The projection to `E₀`. -/
def pr (x : Dbl) : E0 := x.1.1
/-- The square root. -/
def rt (x : Dbl) : ℂ := x.1.2

theorem continuous_val : Continuous (Subtype.val : Dbl → E0 × ℂ) := continuous_subtype_val
theorem continuous_pr : Continuous pr := continuous_fst.comp continuous_val
theorem continuous_rt : Continuous rt := continuous_snd.comp continuous_val
theorem pos (x : Dbl) : 0 < (pr x).1 := x.2.1
theorem sq (x : Dbl) : rt x ^ 2 = zeta (pr x) := x.2.2
theorem ext' {x y : Dbl} (h1 : pr x = pr y) (h2 : rt x = rt y) : x = y := Subtype.ext (Prod.ext h1 h2)

theorem isInducing_val : IsInducing (Subtype.val : Dbl → E0 × ℂ) := IsInducing.subtypeVal

/-- On the branch line `z = τ`. -/
theorem snd_eq_of_rt {x : Dbl} (h : rt x = 0) : (pr x).2 = (pr x).1 :=
  zeta_eq_zero x.pos (by rw [← x.sq, h]; simp)

theorem re_pos_of_rt {x : Dbl} (h : rt x = 0) : 0 < (pr x).2.re := by
  rw [snd_eq_of_rt h, ofReal_re]; exact x.pos

/-- A point from its two coordinates; `x₀` if they do not satisfy the equation. -/
def mk' (x₀ : Dbl) (p : E0) (w : ℂ) : Dbl := open Classical in if h : 0 < p.1 ∧ w ^ 2 = zeta p then ⟨(p, w), h⟩ else x₀

theorem val_mk' {x₀ : Dbl} {p : E0} {w : ℂ} (h : 0 < p.1 ∧ w ^ 2 = zeta p) : (mk' x₀ p w).1 = (p, w) := by
  unfold mk'; rw [dif_pos h]

theorem pr_mk' {x₀ : Dbl} {p : E0} {w : ℂ} (h : 0 < p.1 ∧ w ^ 2 = zeta p) : pr (mk' x₀ p w) = p := congrArg Prod.fst (val_mk' h)
theorem rt_mk' {x₀ : Dbl} {p : E0} {w : ℂ} (h : 0 < p.1 ∧ w ^ 2 = zeta p) : rt (mk' x₀ p w) = w := congrArg Prod.snd (val_mk' h)

theorem continuousOn_mk' {Y : Type*} [TopologicalSpace Y] {x₀ : Dbl} {p : Y → E0} {w : Y → ℂ} {S : Set Y} (hp : ContinuousOn p S) (hw : ContinuousOn w S)
    (h : ∀ y ∈ S, 0 < (p y).1 ∧ w y ^ 2 = zeta (p y)) : ContinuousOn (fun y ↦ mk' x₀ (p y) (w y)) S :=
  isInducing_val.continuousOn_iff.2 ((hp.prodMk hw).congr fun y hy ↦ val_mk' (h y hy))

/-! ### The sheets: `pr` off the branch line -/

/-- **The projection is a local homeomorphism off the branch line.** -/
def sheet (x₀ : Dbl) (h₀ : rt x₀ ≠ 0) : OpenPartialHomeomorph Dbl E0 where
  toFun := pr
  invFun p := mk' x₀ p (rt x₀ * (zeta p / rt x₀ ^ 2) ^ (2⁻¹ : ℂ))
  source := {x | 0 < (rt x / rt x₀).re}
  target := {p | 0 < p.1 ∧ zeta p / rt x₀ ^ 2 ∈ slitPlane}
  map_source' x hx := by
    refine ⟨x.pos, ?_⟩
    rw [← x.sq, ← div_pow, mem_slitPlane_iff]
    by_contra h
    push Not at h
    have hx' : 0 < (rt x / rt x₀).re := hx
    rw [pow_two, mul_re, mul_im] at h
    have : (rt x / rt x₀).im = 0 := by nlinarith [h.2]
    nlinarith [h.1]
  map_target' p hp := by
    have h1 : (rt x₀ * (zeta p / rt x₀ ^ 2) ^ (2⁻¹ : ℂ)) ^ 2 = zeta p := by
      have := cpow_nat_inv_pow (zeta p / rt x₀ ^ 2) two_ne_zero
      rw [mul_pow, show ((2⁻¹ : ℂ)) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, this]
      field_simp
    change 0 < (rt (mk' x₀ p _) / rt x₀).re
    rw [rt_mk' ⟨hp.1, h1⟩, mul_div_cancel_left₀ _ h₀]
    have h2 : zeta p / rt x₀ ^ 2 ≠ 0 := slitPlane_ne_zero hp.2
    rw [cpow_def_of_ne_zero h2, exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h3 := mem_slitPlane_iff_arg.1 hp.2
    have h4 := neg_pi_lt_arg (zeta p / rt x₀ ^ 2)
    have h5 := lt_of_le_of_ne (arg_le_pi (zeta p / rt x₀ ^ 2)) h3.1
    have h6 : (log (zeta p / rt x₀ ^ 2) * 2⁻¹).im = arg (zeta p / rt x₀ ^ 2) / 2 := by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, im_mul_ofReal, log_im]; ring
    rw [h6]
    constructor <;> linarith
  left_inv' x hx := by
    have hx' : 0 < (rt x / rt x₀).re := hx
    have h1 : rt x₀ * (zeta (pr x) / rt x₀ ^ 2) ^ (2⁻¹ : ℂ) = rt x := by
      rw [← x.sq, ← div_pow, show ((2⁻¹ : ℂ)) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, pow_cpow_nat_inv, mul_div_cancel₀ _ h₀]
      · norm_num
      · exact abs_arg_lt_pi_div_two_iff.2 (Or.inl hx') |> abs_lt.1 |>.1
      · exact (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx') |> abs_lt.1 |>.2).le
    rw [h1]
    exact ext' (pr_mk' ⟨x.pos, x.sq⟩) (rt_mk' ⟨x.pos, x.sq⟩)
  right_inv' p hp := by
    have h1 : (rt x₀ * (zeta p / rt x₀ ^ 2) ^ (2⁻¹ : ℂ)) ^ 2 = zeta p := by
      have := cpow_nat_inv_pow (zeta p / rt x₀ ^ 2) two_ne_zero
      rw [mul_pow, show ((2⁻¹ : ℂ)) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, this]
      field_simp
    exact pr_mk' ⟨hp.1, h1⟩
  open_source := isOpen_lt continuous_const (continuous_re.comp (continuous_rt.div_const _))
  open_target := (isOpen_lt continuous_const continuous_fst).inter (isOpen_slitPlane.preimage (continuous_zeta.div_const _))
  continuousOn_toFun := continuous_pr.continuousOn
  continuousOn_invFun := by
    refine continuousOn_mk' continuousOn_id ?_ fun p hp ↦ ⟨hp.1, ?_⟩
    · exact continuousOn_const.mul ((continuous_zeta.div_const _).continuousOn.cpow_const fun p hp ↦ hp.2)
    · have := cpow_nat_inv_pow (zeta p / rt x₀ ^ 2) two_ne_zero
      rw [mul_pow, show ((2⁻¹ : ℂ)) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, this]
      field_simp

theorem mem_sheet_source (x₀ : Dbl) (h₀ : rt x₀ ≠ 0) : x₀ ∈ (sheet x₀ h₀).source := by
  change 0 < (rt x₀ / rt x₀).re
  rw [div_self h₀]; simp

/-! ### The chart at the branch line, into `E_{4π}` -/

instance fact_four_pi : Fact ((0 : ℝ) < 4 * π) := ⟨by positivity⟩

theorem four_pi : 4 * π = ((2 : ℕ) : ℝ) * (2 * π) := by push_cast; ring

/-- The development of `E_{4π}` on `E^{1,2}`, branched along the line. -/
def dev (y : Massive (4 * π)) : Minkowski 2 := twoPiChart (cover four_pi y)

theorem continuous_dev : Continuous dev := by
  have h : Continuous twoPiChart := by
    rw [← continuousOn_univ, ← twoPiChart_source]; exact twoPiChart.continuousOn
  exact h.comp (continuous_cover four_pi)

/-- `dev` in the coordinates `(t, u)`: `(t, u²/|u|)`. -/
theorem planeCoord_dev (y : Massive (4 * π)) : planeCoord (dev y) = (y.1, coneCoord y.2 ^ 2 / ‖coneCoord y.2‖) := by
  rw [dev, ← massiveCoord_two_pi, massiveCoord_apply]
  refine Prod.ext rfl ?_
  change coneCoord (coverCone four_pi y.2) = _
  obtain ⟨p, hp⟩ := Cone.mk_surjective y.2
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective p.θ
  rw [← hp, coverCone_mk, coneCoord_mk, coneCoord_mk, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg p.r_nonneg]
  change (p.r : ℂ) * (AddCircle.toCircle (angMap four_pi p.θ) : ℂ) = _
  rw [← hs]
  change (p.r : ℂ) * (AddCircle.toCircle ((s : ℝ) : AddCircle (2 * π)) : ℂ) = (_ * (AddCircle.toCircle ((s : ℝ) : AddCircle (4 * π)) : ℂ)) ^ 2 / _
  rw [toCircle_coe, toCircle_coe, mul_pow, ← Complex.exp_nat_mul]
  rcases eq_or_ne p.r 0 with h | h
  · simp [h]
  · have h' : (p.r : ℂ) ≠ 0 := ofReal_ne_zero.2 h
    have h2 : (2 * π / (2 * π) * s : ℝ) * I = ((2 : ℕ) : ℂ) * ((2 * π / (4 * π) * s : ℝ) * I) := by
      have : (2 * π / (2 * π) * s : ℝ) = 2 * (2 * π / (4 * π) * s) := by field_simp; ring
      rw [this]; push_cast; ring
    rw [h2]; field_simp

theorem mem_c₀_source {p : E0} (h : 0 < p.2.re) : p ∈ c₀.source := mem_sector_y₀.2 (mem_slitPlane_iff.2 (Or.inl h))

/-- The angle halved: `u ↦ u/√|u|`, the square root of `u²/|u|`. -/
def half (u : ℂ) : ℂ := u / (√‖u‖ : ℝ)

theorem half_mul_norm (w : ℂ) : half (w * ‖w‖) = w := by
  rcases eq_or_ne w 0 with rfl | h
  · simp [half]
  · have h' : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    rw [half, norm_mul, norm_real, norm_norm, Real.sqrt_mul_self (norm_nonneg w), mul_div_cancel_right₀ _ h']

theorem half_sq (u : ℂ) : half u ^ 2 = u ^ 2 / ‖u‖ := by
  rw [half, div_pow, ← ofReal_pow, Real.sq_sqrt (norm_nonneg u)]

theorem half_mul_norm_half (u : ℂ) : half u * ‖half u‖ = u := by
  rcases eq_or_ne u 0 with rfl | h
  · simp [half]
  · have h1 : 0 < √‖u‖ := Real.sqrt_pos.2 (norm_pos_iff.2 h)
    have h2 : ‖half u‖ = √‖u‖ := by
      rw [half, norm_div, norm_real, Real.norm_of_nonneg h1.le, div_eq_iff h1.ne', Real.mul_self_sqrt (norm_nonneg u)]
    rw [h2, half, div_mul_cancel₀ _ (ofReal_ne_zero.2 h1.ne')]

theorem continuous_half : Continuous half := by
  refine continuous_iff_continuousAt.2 fun u ↦ ?_
  rcases eq_or_ne u 0 with rfl | h
  · rw [ContinuousAt, show half 0 = 0 by simp [half]]
    refine squeeze_zero_norm (a := fun u : ℂ ↦ √‖u‖) (fun u ↦ ?_) (by simpa [Function.comp_def] using (Real.continuous_sqrt.comp (continuous_norm (E := ℂ))).tendsto 0)
    rcases eq_or_ne u 0 with rfl | h
    · simp [half]
    · have h1 : 0 < √‖u‖ := Real.sqrt_pos.2 (norm_pos_iff.2 h)
      rw [half, norm_div, norm_real, Real.norm_of_nonneg h1.le, div_le_iff₀ h1, Real.mul_self_sqrt (norm_nonneg u)]
  · exact continuousAt_id.div (continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_norm)).continuousAt
      (ofReal_ne_zero.2 (Real.sqrt_pos.2 (norm_pos_iff.2 h)).ne')

/-- The branch chart, as a map. -/
def branchMap (x : Dbl) : Massive (4 * π) := (massiveCoord (4 * π)).symm ((c₀ (pr x)).1, rt x * ‖rt x‖)

theorem coneCoord_branchMap (x : Dbl) : coneCoord (branchMap x).2 = rt x * ‖rt x‖ :=
  congrArg Prod.snd ((massiveCoord (4 * π)).apply_symm_apply ((c₀ (pr x)).1, rt x * ‖rt x‖))

theorem fst_branchMap (x : Dbl) : (branchMap x).1 = (c₀ (pr x)).1 :=
  congrArg Prod.fst ((massiveCoord (4 * π)).apply_symm_apply ((c₀ (pr x)).1, rt x * ‖rt x‖))

/-- **The branch chart develops as the flat chart of `E₀`.** -/
theorem dev_branchMap {x : Dbl} (hx : 0 < (pr x).2.re) : dev (branchMap x) = c₀ (pr x) := by
  refine planeCoord.injective (Prod.ext ?_ ?_)
  · rw [planeCoord_dev, fst_branchMap]; rfl
  · rw [planeCoord_dev, planeCoord_c₀ hx, ← x.sq, coneCoord_branchMap, ← half_sq, half_mul_norm]

/-- The image of the branch chart. -/
def branchTarget : Set (Massive (4 * π)) := {y | dev y ∈ c₀.target ∧ 0 < (c₀.symm (dev y)).1 ∧ 0 < (c₀.symm (dev y)).2.re}

theorem half_mem {y : Massive (4 * π)} (hy : y ∈ branchTarget) :
    0 < (c₀.symm (dev y)).1 ∧ half (coneCoord y.2) ^ 2 = zeta (c₀.symm (dev y)) := by
  refine ⟨hy.2.1, ?_⟩
  rw [← planeCoord_c₀ hy.2.2, c₀.right_inv hy.1, planeCoord_dev, half_sq]

/-- **The chart of the double cover at its branch line**: `(p, w) ↦ (t(p), w|w|)`, into `E_{4π}`. -/
def branch (x₀ : Dbl) : OpenPartialHomeomorph Dbl (Massive (4 * π)) where
  toFun := branchMap
  invFun y := mk' x₀ (c₀.symm (dev y)) (half (coneCoord y.2))
  source := {x | 0 < (pr x).2.re}
  target := branchTarget
  map_source' x hx := by
    have h := mem_c₀_source hx
    change dev (branchMap x) ∈ c₀.target ∧ 0 < (c₀.symm (dev (branchMap x))).1 ∧ 0 < (c₀.symm (dev (branchMap x))).2.re
    rw [dev_branchMap hx, c₀.left_inv h]
    exact ⟨c₀.map_source h, x.pos, hx⟩
  map_target' y hy := by
    change 0 < (pr (mk' x₀ _ _)).2.re
    rw [pr_mk' (half_mem hy)]; exact hy.2.2
  left_inv' x hx := by
    have h1 : c₀.symm (dev (branchMap x)) = pr x := by rw [dev_branchMap hx, c₀.left_inv (mem_c₀_source hx)]
    rw [h1, coneCoord_branchMap, half_mul_norm]
    exact ext' (pr_mk' ⟨x.pos, x.sq⟩) (rt_mk' ⟨x.pos, x.sq⟩)
  right_inv' y hy := by
    refine (massiveCoord (4 * π)).injective (Prod.ext ?_ ?_)
    · change (branchMap _).1 = y.1
      rw [fst_branchMap, pr_mk' (half_mem hy), c₀.right_inv hy.1]
      exact congrArg Prod.fst (planeCoord_dev y)
    · change coneCoord (branchMap _).2 = coneCoord y.2
      rw [coneCoord_branchMap, rt_mk' (half_mem hy), half_mul_norm_half]
  open_source := isOpen_lt continuous_const (continuous_re.comp (continuous_snd.comp continuous_pr))
  open_target := by
    have h1 : branchTarget = dev ⁻¹' (c₀.symm.source ∩ c₀.symm ⁻¹' {p | 0 < p.1 ∧ 0 < p.2.re}) := rfl
    rw [h1]
    exact (c₀.symm.isOpen_inter_preimage ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_re.comp continuous_snd)))).preimage continuous_dev
  continuousOn_toFun := by
    refine (massiveCoord (4 * π)).symm.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact continuous_fst.comp_continuousOn (c₀.continuousOn.comp continuous_pr.continuousOn fun x hx ↦ mem_c₀_source hx)
    · exact (continuous_rt.mul (continuous_ofReal.comp continuous_rt.norm)).continuousOn
  continuousOn_invFun := continuousOn_mk' (c₀.symm.continuousOn.comp continuous_dev.continuousOn fun y hy ↦ hy.1)
    (continuous_half.comp (continuous_coneCoord.comp continuous_snd)).continuousOn fun y hy ↦ half_mem hy

/-! ### Connected -/

/-- The square root with non-negative real part, continuous on each closed half-plane. -/
def root (ε : ℝ) (z : ℂ) : ℂ := ⟨√((‖z‖ + z.re) / 2), ε * √((‖z‖ - z.re) / 2)⟩

theorem continuous_root (ε : ℝ) : Continuous (root ε) := by
  have h : root ε = fun z : ℂ ↦ ((√((‖z‖ + z.re) / 2) : ℝ) : ℂ) + ((ε * √((‖z‖ - z.re) / 2) : ℝ) : ℂ) * I := by
    funext z; apply Complex.ext <;> simp [root]
  rw [h]
  fun_prop

theorem root_sq {ε : ℝ} (hε : ε ^ 2 = 1) {z : ℂ} (hz : 0 ≤ ε * z.im) : root ε z ^ 2 = z := by
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := by have := (abs_le.1 (abs_re_le_norm z)).1; linarith
  have h2 : 0 ≤ (‖z‖ - z.re) / 2 := by have := (abs_le.1 (abs_re_le_norm z)).2; linarith
  have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h4 : √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2) = ε * z.im / 2 := by
    rw [← Real.sqrt_mul h1, Real.sqrt_eq_iff_mul_self_eq (mul_nonneg h1 h2) (by linarith)]
    linear_combination h3 / 4 - (z.im ^ 2 / 4) * hε
  rw [pow_two]
  apply Complex.ext
  · rw [mul_re]; simp only [root]
    have h5 := Real.mul_self_sqrt h1
    have h6 := Real.mul_self_sqrt h2
    linear_combination h5 - ε ^ 2 * h6 - (‖z‖ - z.re) / 2 * hε
  · rw [mul_im]; simp only [root]
    linear_combination 2 * ε * h4 + z.im * hε

/-- The point of the branch line at time `1`. -/
def bp : Dbl := ⟨(((1 : ℝ), ((1 : ℝ) : ℂ)), 0), by norm_num, by rw [zeta_self one_pos]; norm_num⟩

theorem isConnected_univ : IsConnected (univ : Set Dbl) := by
  -- four half-sheets, all through `bp`
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ δ : ℝ, δ ^ 2 = 1 → ∃ T : Set Dbl, IsPreconnected T ∧ bp ∈ T ∧
      ∀ x : Dbl, 0 ≤ ε * (zeta (pr x)).im → rt x = δ * root ε (zeta (pr x)) → x ∈ T := by
    intro ε hε δ hδ
    set H : Set E0 := {p | 0 < p.1 ∧ 0 ≤ -(ε * p.2.im)} with hH
    have hHc : Convex ℝ H := by
      refine (convex_halfSpace_gt (f := fun p : E0 ↦ p.1) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 0).inter
        (convex_halfSpace_ge (f := fun p : E0 ↦ -(ε * p.2.im)) ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩ 0)
      · simp only [Prod.snd_add, add_im]; ring
      · simp only [Prod.smul_snd, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, smul_eq_mul]; ring
    have him : ∀ p : E0, 0 ≤ ε * (zeta p).im ↔ 0 ≤ -(ε * p.2.im) := by
      intro p
      rcases eq_or_ne p.2 0 with h0 | h0
      · simp [zeta, h0]
      · have hn : 0 < ‖p.2‖ := norm_pos_iff.2 h0
        have h1 : ∀ s : ℝ, 0 ≤ -(ε * (‖p.2‖ * s)) ↔ 0 ≤ -(ε * s) := fun s ↦ by
          rw [show -(ε * (‖p.2‖ * s)) = ‖p.2‖ * -(ε * s) by ring, mul_nonneg_iff_of_pos_left hn]
        have h2 : ε * (zeta p).im = -(ε * (‖p.2‖ * Real.arcsin (p.2.im / ‖p.2‖))) := by simp [zeta]
        rw [h2, h1]
        rcases sq_eq_one_iff.1 hε with rfl | rfl
        · rw [one_mul, one_mul, neg_nonneg, neg_nonneg, Real.arcsin_nonpos, div_le_iff₀ hn, zero_mul]
        · rw [neg_one_mul, neg_one_mul, neg_neg, neg_neg, Real.arcsin_nonneg, le_div_iff₀ hn, zero_mul]
    let f : E0 → Dbl := fun p ↦ mk' bp p (δ * root ε (zeta p))
    have hf : ∀ p ∈ H, 0 < p.1 ∧ (δ * root ε (zeta p)) ^ 2 = zeta p := fun p hp ↦ ⟨hp.1, by
      rw [mul_pow, root_sq hε ((him p).2 hp.2), ← ofReal_pow, hδ, ofReal_one, one_mul]⟩
    refine ⟨f '' H, hHc.isPreconnected.image f (continuousOn_mk' continuousOn_id
      (continuous_const.mul ((continuous_root ε).comp continuous_zeta)).continuousOn hf), ?_, fun x hx hx' ↦ ?_⟩
    · have h1 : (((1 : ℝ), ((1 : ℝ) : ℂ)) : E0) ∈ H := ⟨one_pos, by simp⟩
      refine ⟨_, h1, ext' (pr_mk' (hf _ h1)) ((rt_mk' (hf _ h1)).trans ?_)⟩
      rw [zeta_self one_pos]
      change _ = (0 : ℂ)
      have : root ε 0 = 0 := by apply Complex.ext <;> simp [root]
      rw [this, mul_zero]
    · have h1 : pr x ∈ H := ⟨x.pos, (him _).1 hx⟩
      exact ⟨_, h1, ext' (pr_mk' (hf _ h1)) ((rt_mk' (hf _ h1)).trans hx'.symm)⟩
  choose T hT1 hT2 hT3 using key
  refine ⟨⟨bp, trivial⟩, isPreconnected_of_forall bp fun x _ ↦ ?_⟩
  obtain ⟨ε, hε, hx⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 ≤ ε * (zeta (pr x)).im := by
    rcases le_total 0 (zeta (pr x)).im with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have h1 : (rt x - root ε (zeta (pr x))) * (rt x + root ε (zeta (pr x))) = 0 := by
    linear_combination x.sq - root_sq hε hx
  obtain ⟨δ, hδ, hx'⟩ : ∃ δ : ℝ, δ ^ 2 = 1 ∧ rt x = δ * root ε (zeta (pr x)) := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact ⟨1, by norm_num, by push_cast; linear_combination h⟩
    · exact ⟨-1, by norm_num, by push_cast; linear_combination h⟩
  exact ⟨T ε hε δ hδ, subset_univ _, hT2 _ _ _ _, hT3 _ _ _ _ x hx hx', hT1 _ _ _ _⟩

instance : ConnectedSpace Dbl := connectedSpace_iff_univ.2 isConnected_univ

/-! ### Proper and finite -/

theorem isCompact_preimage_pr {K : Set E0} (hKV : K ⊆ {p | 0 < p.1}) (hK : IsCompact K) : IsCompact (pr ⁻¹' K) := by
  obtain ⟨R, hR⟩ := (hK.image continuous_zeta).isBounded.subset_closedBall (0 : ℂ)
  refine (show IsInducing fun x : Dbl ↦ ((pr x, rt x) : E0 × ℂ) from isInducing_val).isCompact_iff.2 ?_
  have h : (fun x : Dbl ↦ ((pr x, rt x) : E0 × ℂ)) '' (pr ⁻¹' K) = (K ×ˢ Metric.closedBall (0 : ℂ) (R + 1)) ∩ {q | q.2 ^ 2 = zeta q.1} := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨hx, ?_⟩, x.sq⟩
      have h1 : ‖rt x‖ ^ 2 ≤ R := by
        rw [← norm_pow, x.sq]; exact mem_closedBall_zero_iff.1 (hR ⟨_, hx, rfl⟩)
      refine mem_closedBall_zero_iff.2 (?_ : ‖rt x‖ ≤ R + 1)
      nlinarith [sq_nonneg (‖rt x‖ - 1), norm_nonneg (rt x)]
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨⟨q, hKV h1, h2⟩, h1, rfl⟩
  rw [h]
  exact (hK.prod (isCompact_closedBall _ _)).inter_right (isClosed_eq (continuous_snd.pow 2) (continuous_zeta.comp continuous_fst))

theorem finite_fibre (p : E0) : (pr ⁻¹' {p}).Finite := by
  have h : {w : ℂ | w ^ 2 = zeta p}.Finite := by
    rcases ({w : ℂ | w ^ 2 = zeta p}).eq_empty_or_nonempty with h | ⟨w, hw⟩
    · rw [h]; exact finite_empty
    · refine (Set.toFinite {w, -w}).subset fun v hv ↦ ?_
      exact sq_eq_sq_iff_eq_or_eq_neg.1 (show v ^ 2 = w ^ 2 from Eq.trans hv (Eq.symm hw))
  refine Set.Finite.of_finite_image (f := rt) (h.subset ?_) fun x hx y hy hxy ↦ ext' (Eq.trans hx (Eq.symm hy)) hxy
  rintro _ ⟨x, hx, rfl⟩
  have hx' : pr x = p := hx
  exact hx' ▸ x.sq

end Dbl

end TwoLines

end

end Causal
