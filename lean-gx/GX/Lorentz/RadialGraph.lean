import GX.Lorentz.SlicePush

/-!
# BBS § 7.2 and § 6.4, research: radial graphs, the `C¹` maximum, and the profile of a cap, in the static charts of `GX.SlicePush`

Target `T-bbs-s7-radial-graph` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N69 §§ 3–4). No ledger label is marked: this is a tool for
`bbscor:hs_sphere_lemma_surgery_key_spacetime` (`colI_v1.tex` l.3042) and
`bbsrem:defined_cauchy_surfaces_smooth` (l.2469–2474). **0 `sorry`**, standard axioms only.

> The level `{d = c}` is `{t = a_c(σ)}`, `a_c(σ) = arccos(cos c · cos σ)`. Its slope is `cos c sin σ /
> √(1 − cos²c cos²σ) < 1` […] Let `F` be a `C¹` minimum of `δ` and `a_c`: `F = a_c` for `σ ≤ σ₁`, `F =
> δ` for `σ ≥ σ₂`, `σ₂ < δ`, `|F′| < 1`. Since `a_c(σ) > σ`, also `F > σ` for `σ < δ`. (N69 § 3)

## Main declarations

(1) `G ∘ d(·, a)`, in a static chart about the line over `a` (`GX.SlicePush.IsStaticChart`):
* **`GX.RadialGraph.exists_ball_hasSlopeLT_radial_regular`**: `a` under a regular point, any base (so
  `AdSHemi 2`, any centre): one ball about `a` for all `G`; slope `< 1` at `y ≠ a` if `G` is `C¹`,
  `|G′| < 1` at `d(y, a)`, and at `a` if `G` is `C¹` at `0` with `G′(0) = 0`.
* **`GX.RadialGraph.exists_ball_hasSlopeLT_radial_singular`**: over `SphHemiCone α`, `a` the apex, at
  `y ≠ a`; `GX.RadialGraph.hasSlopeLT_radial_singular`: at each `y ≠ a` under the domain, no ball.
* `GX.RadialGraph.abs_comp_dist_sub_lt`: `G ∘ d(·, a)` is strict, `a` included, in any metric space.
* `GX.RadialGraph.fderiv_hemiDist_sq_le`: the distance of the hemisphere has slope `≤ 1` in the
  gnomonic coordinate, about any point `w₀`.

(2) `M_η`, `m_η`, explicit (`max(0, ·)²` is `C¹`):
* **`GX.RadialGraph.cmax`**, **`GX.RadialGraph.cmin`**: `contDiff_cmax`, `hasFDerivAt_cmax` with
  `softWeight_mem` (partial derivatives `a`, `1 − a`, `0 ≤ a ≤ 1`), `cmax_eq_max`, `cmax_mem`,
  `cmax_mono`, `abs_cmax_sub_lt` (strictness); the same with `cmin` (`cmin_eq_min` for
  `cmax_eq_max`). `cmax_le_add`: `M_η(s, t) ≤ s + η` if `t ≤ s + η`.
* **`GX.RadialGraph.HasSlopeLT.cmax`**, **`GX.RadialGraph.HasSlopeLT.cmin`**: slope `< 1` is kept.
  `GX.RadialGraph.HasSlopeLT.cmax_of_lt`: one function rough, the other of slope `< 1` and larger by
  more than `η`.
* `GX.RadialGraph.hasSlopeLT_of_graph`: the function of a `C¹` space-like graph has slope `< 1`.
* `GX.RadialGraph.HasSlopeLT.read`: slope `< 1`, given in some sector, is read in any sector that
  contains the point; `GX.RadialGraph.HasSlopeLT.neg`, `….congr`;
  `GX.RadialGraph.hasSlopeLT_of_sector`.

(3) **`GX.RadialGraph.levelAngle`** (`a_c`): `hasDerivAt_levelAngle`, `abs_deriv_levelAngle_lt` (all
  `σ ∈ ℝ`), `deriv_levelAngle_nonneg` (`0 ≤ σ ≤ π`), `lt_levelAngle` (`σ < π/2`), `level_iff`,
  `level_iff_abs`.

(4) **`GX.RadialGraph.exists_capProfile`**, as in the target; the general form is
  **`GX.RadialGraph.eventually_exists_isCapProfile`**: `σ₁ ∈ ]0, δ[` and `T < 1` are given, `c` is any
  small number, and `sin σ / sin F(σ) > T` on all of `[σ₁, π/2]`. `GX.RadialGraph.IsCapProfile`: the data.

Instances: `GX.RadialGraph.exists_capProfile_instance`, `…exists_radial_instance_regular` (`ũAdS₃`),
`…exists_radial_instance_singular` (a line point of cone angle `π`).

## Hypothesis checklist

| the target | here |
|---|---|
| (1) `G` `C¹`, `|G′| < 1` | ⚠ weakened: at the one value `d(y, a)` |
| (1) `y ≠ a` in a small ball | ✓; over the cone every `y ≠ a` under the domain |
| (1) at `a` regular, `G′(0) = 0` | ✓; `C¹` at `0` on both sides |
| (2) `M_η`, `C¹`, partial derivatives, `max`, bounds | ✓ `η > 0` |
| (2) strictness | ✓ at each pair of points, any metric space |
| (2) `HasSlopeLT` | ✓ at `(e z).2`, `z` in the domain of the chart |
| (3) `0 < c < π/2` | ✓ |
| (3) `a_c(σ) > σ` | ✓ for `σ < π/2`; at `σ = π/2` both sides are `π/2` |
| (3) the level | ✓ for `0 ≤ t ≤ π`, `|σ| < π/2`; see (a) |
| (4) `0 < δ < π/2`, `η₀` | ✓ any real `η₀` |

## SCOPE (disclosed)

* **(a) The level has two sheets.** `{cos t / cos σ = cos c}`, `|t| ≤ π`, is `|t| = a_c(σ)`: the graph of
  `a_c` and its mirror image in the past. The equality with the graph asks `t ≥ 0`
  (`GX.RadialGraph.level_past_sheet`).
* **(b) `HasSlopeLT` at a singular centre** is false for every function, no sector containing it
  (`GX.RadialGraph.hasSlopeLT_false_of_mem_sing`): there the statement is strictness,
  `GX.RadialGraph.abs_comp_dist_sub_lt`.
* **(c) `HasSlopeLT.read`, `.cmax`, `.cmin`** are at the foot of a point of the chart: a sector chart says
  nothing over the rest of the base.
* **(d) Not here**: the replacement of a graph in `M`, and the surfaces built from these graphs.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric
open GX.SlicePush GX.AdSCover GX.SingularChartStructure

namespace GX.RadialGraph

/-- `ℝ²`, the gnomonic coordinate plane of the hemisphere. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The distance to a point of the hemisphere, in the gnomonic coordinate -/

section Hemi

/-- The distance of the hemisphere to the point of gnomonic coordinate `w₀`, as a function of the
gnomonic coordinate `w`. -/
def hemiDist (w₀ w : 𝔼) : ℝ := dist (AdSHemi.of w) (AdSHemi.of w₀)

theorem hemiDist_self (w₀ : 𝔼) : hemiDist w₀ w₀ = 0 := dist_self _

theorem hemiDist_nonneg (w₀ w : 𝔼) : 0 ≤ hemiDist w₀ w := dist_nonneg

theorem hemiDist_le_pi (w₀ w : 𝔼) : hemiDist w₀ w ≤ Real.pi := adsSphDist_le_pi _ _

theorem continuous_hemiDist (w₀ : 𝔼) : Continuous (hemiDist w₀) := by
  have h : Continuous fun w : 𝔼 => (AdSHemi.of w : AdSHemi 2) := AdSHemi.coordHomeo.symm.continuous
  exact h.dist continuous_const

theorem cos_hemiDist (w₀ w : 𝔼) :
    Real.cos (hemiDist w₀ w) = (1 + inner ℝ w w₀) / (adsRad w * adsRad w₀) :=
  cos_adsSphDist _ _

/-- The Gram inequality behind « the distance has slope `≤ 1` ». -/
theorem gram_ineq (w w₀ v : 𝔼) :
    ((1 + ‖w‖ ^ 2) * inner ℝ w₀ v - (1 + inner ℝ w w₀) * inner ℝ w v) ^ 2 ≤
      ((1 + ‖w‖ ^ 2) * ‖v‖ ^ 2 - inner ℝ w v ^ 2) *
        ((1 + ‖w‖ ^ 2) * (1 + ‖w₀‖ ^ 2) - (1 + inner ℝ w w₀) ^ 2) := by
  set R := 1 + ‖w‖ ^ 2 with hR
  set N := 1 + inner ℝ w w₀ with hN
  set b := inner ℝ w v with hb
  have hR0 : 0 < R := by positivity
  set V : WithLp 2 (ℝ × 𝔼) := WithLp.toLp 2 (-b, R • v - b • w) with hV
  set Z : WithLp 2 (ℝ × 𝔼) := WithLp.toLp 2 (R - N, R • w₀ - N • w) with hZ
  have h := real_inner_mul_inner_self_le V Z
  have hww : inner ℝ w w = R - 1 := by rw [real_inner_self_eq_norm_sq]; linarith
  have e1 : inner ℝ V Z = R * (R * inner ℝ w₀ v - N * b) := by
    simp only [hV, hZ, WithLp.prod_inner_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hww, RCLike.inner_apply, conj_trivial]
    rw [real_inner_comm w₀ v, real_inner_comm w v, ← hb,
      show inner ℝ w w₀ = N - 1 by rw [hN]; ring]
    ring
  have e2 : inner ℝ V V = R * (R * ‖v‖ ^ 2 - b ^ 2) := by
    simp only [hV, WithLp.prod_inner_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hww, RCLike.inner_apply, conj_trivial]
    rw [real_inner_comm w v, ← hb, real_inner_self_eq_norm_sq]
    ring
  have e3 : inner ℝ Z Z = R * (R * (1 + ‖w₀‖ ^ 2) - N ^ 2) := by
    simp only [hZ, WithLp.prod_inner_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hww, RCLike.inner_apply, conj_trivial]
    rw [real_inner_comm w w₀, real_inner_self_eq_norm_sq,
      show inner ℝ w w₀ = N - 1 by rw [hN]; ring]
    ring
  rw [e1, e2, e3] at h
  have hR2 : 0 < R ^ 2 := by positivity
  nlinarith

/-- The Gram determinant of `(1, w)`, `(1, w₀)`. -/
theorem gram_eq (w w₀ : 𝔼) :
    (1 + ‖w‖ ^ 2) * (1 + ‖w₀‖ ^ 2) - (1 + inner ℝ w w₀) ^ 2 =
      ‖w - w₀‖ ^ 2 + (‖w - w₀‖ ^ 2 * ‖w₀‖ ^ 2 - inner ℝ (w - w₀) w₀ ^ 2) := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real]
  ring

theorem inner_sq_le (x y : 𝔼) : inner ℝ x y ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have := real_inner_mul_inner_self_le x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  nlinarith

theorem gram_pos {w w₀ : 𝔼} (h : w ≠ w₀) :
    0 < (1 + ‖w‖ ^ 2) * (1 + ‖w₀‖ ^ 2) - (1 + inner ℝ w w₀) ^ 2 := by
  rw [gram_eq]
  have h1 : 0 < ‖w - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have := inner_sq_le (w - w₀) w₀
  have : 0 < ‖w - w₀‖ ^ 2 := by positivity
  linarith

theorem sin_sq_hemiDist (w₀ w : 𝔼) :
    Real.sin (hemiDist w₀ w) ^ 2 * ((1 + ‖w‖ ^ 2) * (1 + ‖w₀‖ ^ 2)) =
      (1 + ‖w‖ ^ 2) * (1 + ‖w₀‖ ^ 2) - (1 + inner ℝ w w₀) ^ 2 := by
  rw [Real.sin_sq, cos_hemiDist, div_pow, mul_pow, adsRad_sq, adsRad_sq]
  have h1 : (1 + ‖w‖ ^ 2) ≠ 0 := by positivity
  have h2 : (1 + ‖w₀‖ ^ 2) ≠ 0 := by positivity
  field_simp

theorem sin_hemiDist_le (w₀ w : 𝔼) : Real.sin (hemiDist w₀ w) ≤ ‖w - w₀‖ := by
  have h := sin_sq_hemiDist w₀ w
  rw [gram_eq] at h
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  have h1 : 0 < (1 + ‖w‖ ^ 2) * (1 + ‖w₀‖ ^ 2) := by positivity
  have h2 : (1 + ‖w₀‖ ^ 2) ≤ (1 + ‖w‖ ^ 2) * (1 + ‖w₀‖ ^ 2) := by
    nlinarith [sq_nonneg ‖w‖, sq_nonneg ‖w₀‖, mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg ‖w₀‖)]
  refine le_of_mul_le_mul_right (a := (1 + ‖w‖ ^ 2) * (1 + ‖w₀‖ ^ 2)) ?_ h1
  rw [h]
  nlinarith [sq_nonneg (inner ℝ (w - w₀) w₀), sq_nonneg ‖w - w₀‖,
    mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖w - w₀‖)]

theorem contDiffAt_hemiDist {w₀ w : 𝔼} (h : w ≠ w₀) : ContDiffAt ℝ 1 (hemiDist w₀) w := by
  have hr : ContDiff ℝ 1 (adsRad (d := 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity
  have hq : ContDiffAt ℝ 1 (fun w => (1 + inner ℝ w w₀) / (adsRad w * adsRad w₀)) w :=
    (contDiffAt_const.add (contDiffAt_id.inner ℝ contDiffAt_const)).div
      (hr.contDiffAt.mul contDiffAt_const) (mul_pos (adsRad_pos _) (adsRad_pos _)).ne'
  have he : hemiDist w₀ = fun w => Real.arccos ((1 + inner ℝ w w₀) / (adsRad w * adsRad w₀)) := by
    funext x
    rw [← cos_hemiDist, Real.arccos_cos (hemiDist_nonneg _ _) (hemiDist_le_pi _ _)]
  have hs : Real.sin (hemiDist w₀ w) ^ 2 ≠ 0 := by
    intro h0
    have := sin_sq_hemiDist w₀ w
    rw [h0, zero_mul] at this
    linarith [gram_pos h]
  rw [Real.sin_sq, cos_hemiDist] at hs
  rw [he]
  refine ContDiffAt.comp (g := Real.arccos) w (Real.contDiffAt_arccos ?_ ?_) hq
  · intro h1; rw [h1] at hs; norm_num at hs
  · intro h1; rw [h1] at hs; norm_num at hs

/-- **The distance has slope `≤ 1`**, in the gnomonic coordinate. -/
theorem fderiv_hemiDist_sq_le {w₀ w : 𝔼} (h : w ≠ w₀) (v : 𝔼) :
    adsRad w ^ 2 * fderiv ℝ (hemiDist w₀) w v ^ 2 + inner ℝ w v ^ 2 / adsRad w ^ 2 ≤ ‖v‖ ^ 2 := by
  have hD := ((contDiffAt_hemiDist h).differentiableAt one_ne_zero).hasFDerivAt
  set ℓ := fderiv ℝ (hemiDist w₀) w
  have hr := adsRad_pos w
  have hr0 := adsRad_pos w₀
  have h1 := (hD.cos.mul (hasFDerivAt_adsRad w)).mul_const (adsRad w₀)
  have h2 : HasFDerivAt (fun w : 𝔼 => 1 + inner ℝ w w₀) (innerSL ℝ w₀) w := by
    have := (innerSL ℝ w₀).hasFDerivAt (x := w)
    refine (this.const_add 1).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp [real_inner_comm]
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    show Real.cos (hemiDist w₀ x) * adsRad x * adsRad w₀ = _
    rw [cos_hemiDist, mul_assoc]
    exact div_mul_cancel₀ _ (mul_pos (adsRad_pos _) (adsRad_pos _)).ne'))
  have h4 := congrArg (fun K : 𝔼 →L[ℝ] ℝ => K v) h3
  simp only [smul_apply, add_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, cos_hemiDist] at h4
  set N := 1 + inner ℝ w w₀
  set b := inner ℝ w v
  set s := Real.sin (hemiDist w₀ w)
  have h5 : adsRad w ^ 2 * (s * adsRad w * adsRad w₀ * ℓ v) =
      N * b - adsRad w ^ 2 * inner ℝ w₀ v := by
    rw [← h4]
    field_simp
    push_cast
    ring
  have hg := gram_ineq w w₀ v
  have hs := sin_sq_hemiDist w₀ w
  have hp := gram_pos h
  rw [← adsRad_sq w, ← adsRad_sq w₀] at hg hs hp
  set G := adsRad w ^ 2 * adsRad w₀ ^ 2 - N ^ 2
  have h6 : (adsRad w ^ 2 * ℓ v) ^ 2 * G = (adsRad w ^ 2 * inner ℝ w₀ v - N * b) ^ 2 := by
    rw [← hs]
    have := congrArg (fun t : ℝ => t ^ 2) h5
    linear_combination this
  rw [← h6] at hg
  have h7 := le_of_mul_le_mul_right hg hp
  have hR : 0 < adsRad w ^ 2 := by positivity
  rw [← le_sub_iff_add_le, ← mul_le_mul_iff_right₀ hR]
  calc _ = (adsRad w ^ 2 * ℓ v) ^ 2 := by ring
    _ ≤ _ := h7
    _ = _ := by
      change _ - b ^ 2 = _
      field_simp

/-- The metric of the hemisphere is definite: the covector `0` has slope `< 1`. -/
theorem slopeLT_zero (w : 𝔼) : SlopeLT w 0 := by
  intro v hv
  have hn : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
  have hR : 0 < adsRad w ^ 2 := by have := adsRad_pos w; positivity
  have := inner_sq_le w v
  simp only [zero_apply]
  rw [zero_pow two_ne_zero, mul_zero, zero_add, div_lt_iff₀ hR, adsRad_sq]
  nlinarith

/-- **Slope `< 1` is convex.** -/
theorem slopeLT_convex {w : 𝔼} {ℓ ℓ' : 𝔼 →L[ℝ] ℝ} (h : SlopeLT w ℓ) (h' : SlopeLT w ℓ') {a : ℝ}
    (h0 : 0 ≤ a) (h1 : a ≤ 1) : SlopeLT w (a • ℓ + (1 - a) • ℓ') := by
  intro v hv
  have k := h v hv
  have k' := h' v hv
  have hR : 0 < adsRad w ^ 2 := by have := adsRad_pos w; positivity
  simp only [add_apply, smul_apply, smul_eq_mul]
  have e : (a * ℓ v + (1 - a) * ℓ' v) ^ 2 ≤ a * ℓ v ^ 2 + (1 - a) * ℓ' v ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (ℓ v - ℓ' v))]
  have e' := mul_le_mul_of_nonneg_left e hR.le
  rcases h0.eq_or_lt with rfl | h0
  · simpa using k'
  · nlinarith [mul_lt_mul_of_pos_left k h0, mul_le_mul_of_nonneg_left k'.le (sub_nonneg.2 h1)]

theorem slopeLT_neg {w : 𝔼} {ℓ : 𝔼 →L[ℝ] ℝ} (h : SlopeLT w ℓ) : SlopeLT w (-ℓ) := by
  intro v hv
  simpa using h v hv

/-- A function of slope `≤ 1`, multiplied by `k`, `|k| < 1`, has slope `< 1`. -/
theorem slopeLT_smul_fderiv_hemiDist {w₀ w : 𝔼} (h : w ≠ w₀) {k : ℝ} (hk : |k| < 1) :
    SlopeLT w (k • fderiv ℝ (hemiDist w₀) w) := by
  intro v hv
  have h1 := fderiv_hemiDist_sq_le h v
  have h2 := slopeLT_zero w v hv
  simp only [zero_apply] at h2
  simp only [smul_apply, smul_eq_mul]
  have hk2 : k ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg k]
  set P := adsRad w ^ 2 * fderiv ℝ (hemiDist w₀) w v ^ 2 with hP
  have hP0 : 0 ≤ P := by positivity
  rw [show adsRad w ^ 2 * (k * fderiv ℝ (hemiDist w₀) w v) ^ 2 = k ^ 2 * P by rw [hP]; ring]
  nlinarith [sq_nonneg k]

/-- `G ∘ d` away from the centre: `C¹`, of slope `< 1`. -/
theorem contDiffAt_comp_hemiDist {w₀ w : 𝔼} (h : w ≠ w₀) {G : ℝ → ℝ}
    (hG : ContDiffAt ℝ 1 G (hemiDist w₀ w)) (hG' : |deriv G (hemiDist w₀ w)| < 1) :
    ContDiffAt ℝ 1 (fun w => G (hemiDist w₀ w)) w ∧
      SlopeLT w (fderiv ℝ (fun w => G (hemiDist w₀ w)) w) := by
  have hD := contDiffAt_hemiDist h
  refine ⟨hG.comp w hD, ?_⟩
  have h1 := (hG.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt w
    (hD.differentiableAt one_ne_zero).hasFDerivAt
  rw [show fderiv ℝ (fun w => G (hemiDist w₀ w)) w = _ from h1.fderiv]
  exact slopeLT_smul_fderiv_hemiDist h hG'

theorem norm_fderiv_hemiDist_le {w₀ w : 𝔼} (h : w ≠ w₀) : ‖fderiv ℝ (hemiDist w₀) w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 := fderiv_hemiDist_sq_le h v
  have h2 : 1 ≤ adsRad w ^ 2 := by rw [adsRad_sq]; nlinarith [sq_nonneg ‖w‖]
  have h3 : 0 ≤ inner ℝ w v ^ 2 / adsRad w ^ 2 := by positivity
  nlinarith [sq_nonneg (fderiv ℝ (hemiDist w₀) w v)]

theorem hemiDist_isBigO (w₀ : 𝔼) : hemiDist w₀ =O[𝓝 w₀] fun w => w - w₀ := by
  refine Asymptotics.IsBigO.of_bound (Real.pi / 2) ?_
  have h1 : ∀ᶠ w in 𝓝 w₀, hemiDist w₀ w < Real.pi / 2 :=
    (continuous_hemiDist w₀).continuousAt.eventually_lt continuousAt_const
      (by rw [hemiDist_self]; positivity)
  filter_upwards [h1] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (hemiDist_nonneg _ _)]
  have h2 := Real.mul_le_sin (hemiDist_nonneg w₀ w) hw.le
  have h3 := h2.trans (sin_hemiDist_le w₀ w)
  have hp := Real.pi_pos
  calc hemiDist w₀ w = Real.pi / 2 * (2 / Real.pi * hemiDist w₀ w) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem continuousAt_deriv {G : ℝ → ℝ} {x : ℝ} (hG : ContDiffAt ℝ 1 G x) :
    ContinuousAt (deriv G) x := by
  have : deriv G = fun y => fderiv ℝ G y 1 := by funext y; simp
  rw [this]
  exact (hG.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

/-- `G ∘ d` at the centre, `G′(0) = 0`: `C¹`, with derivative `0`. -/
theorem contDiffAt_comp_hemiDist_centre (w₀ : 𝔼) {G : ℝ → ℝ} (hG : ContDiffAt ℝ 1 G 0)
    (hG' : deriv G 0 = 0) :
    ContDiffAt ℝ 1 (fun w => G (hemiDist w₀ w)) w₀ ∧
      SlopeLT w₀ (fderiv ℝ (fun w => G (hemiDist w₀ w)) w₀) := by
  have hc := continuous_hemiDist w₀
  have hd0 : HasFDerivAt (fun w => G (hemiDist w₀ w)) (0 : 𝔼 →L[ℝ] ℝ) w₀ := by
    have h1 : HasDerivAt G 0 (hemiDist w₀ w₀) := by
      rw [hemiDist_self]
      have := (hG.differentiableAt one_ne_zero).hasDerivAt
      rwa [hG'] at this
    have h2 := (hasDerivAt_iff_isLittleO.1 h1).comp_tendsto hc.continuousAt
    rw [hasFDerivAt_iff_isLittleO]
    have h3 : (fun w => hemiDist w₀ w - hemiDist w₀ w₀) =O[𝓝 w₀] fun w => w - w₀ := by
      simpa [hemiDist_self] using hemiDist_isBigO w₀
    refine (h2.trans_isBigO h3).congr_left fun w => ?_
    simp
  refine ⟨?_, by rw [hd0.fderiv]; exact slopeLT_zero _⟩
  obtain ⟨O, hO, hOG⟩ := (hG.eventually (by simp)).exists_mem
  set f' : 𝔼 → (𝔼 →L[ℝ] ℝ) := fun w => deriv G (hemiDist w₀ w) • fderiv ℝ (hemiDist w₀) w with hf'
  have hf0 : f' w₀ = 0 := by simp [hf', hemiDist_self, hG']
  have hO' : hemiDist w₀ ⁻¹' O ∈ 𝓝 w₀ := hc.continuousAt (by rw [hemiDist_self]; exact hO)
  refine contDiffAt_one_iff.2 ⟨f', _, hO', fun w hw => ?_, fun w hw => ?_⟩
  · refine ContinuousAt.continuousWithinAt ?_
    have hdG : ContinuousAt (fun w => deriv G (hemiDist w₀ w)) w :=
      ContinuousAt.comp (f := hemiDist w₀) (continuousAt_deriv (hOG _ hw)) hc.continuousAt
    by_cases h : w = w₀
    · subst h
      rw [ContinuousAt, hf0]
      refine squeeze_zero_norm (a := fun x => |deriv G (hemiDist w x)|) (fun x => ?_) ?_
      · by_cases hx : x = w
        · subst hx; rw [hf0, norm_zero]; exact abs_nonneg _
        · rw [hf', norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (norm_fderiv_hemiDist_le hx)
      · have := hdG.abs
        rw [ContinuousAt, hemiDist_self, hG', abs_zero] at this
        exact this
    · exact hdG.smul ((contDiffAt_hemiDist h).continuousAt_fderiv one_ne_zero)
  · by_cases h : w = w₀
    · subst h; rw [hf0]; exact hd0
    · exact ((hOG _ hw).differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt w
        ((contDiffAt_hemiDist h).differentiableAt one_ne_zero).hasFDerivAt

end Hemi

/-! ## 2. Radial graphs in a static chart -/

section Radial

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼}
  {Γ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X} {i : X → AdSHemi 2}

/-- **Slope `< 1` is read at one point**, of one sector chart: it is an open condition. -/
theorem hasSlopeLT_of_sector (hsec : IsSector A e ν w₀ Γ U i) {g : X → ℝ} {y : X} (hy : y ∈ U)
    {u : 𝔼 → ℝ} (hu : ContDiffAt ℝ 1 u (i y).coord)
    (hs : SlopeLT (i y).coord (fderiv ℝ u (i y).coord))
    (hg : ∀ᶠ x in 𝓝 y, g x = u (i x).coord) : HasSlopeLT A e ν w₀ g y := by
  have h1 : ∀ᶠ w in 𝓝 (i y).coord, ContDiffAt ℝ 1 u w ∧ SlopeLT w (fderiv ℝ u w) :=
    (hu.eventually (by simp)).and
      ((continuousAt_id.prodMk (hu.continuousAt_fderiv one_ne_zero)) (isOpen_slopeLT.mem_nhds hs))
  obtain ⟨N, hN, hNo, hyN⟩ := _root_.eventually_nhds_iff.1 h1
  have hc : ContinuousAt (fun x => (i x).coord) y :=
    hsec.continuousOn.continuousAt (hsec.isOpen.mem_nhds hy)
  obtain ⟨V, hV, hVo, hyV⟩ := _root_.eventually_nhds_iff.1
    ((hc.eventually (hNo.mem_nhds hyN)).and hg)
  exact ⟨Γ, U ∩ V, i, hsec.mono (hsec.isOpen.inter hVo) inter_subset_left, ⟨hy, hyV⟩, u, N, hNo, hN,
    fun x hx => hV x hx.2⟩

/-- `HasSlopeLT` depends on the function near the point only. -/
theorem HasSlopeLT.congr {f g : X → ℝ} {y : X} (h : HasSlopeLT A e ν w₀ f y) (hfg : g =ᶠ[𝓝 y] f) :
    HasSlopeLT A e ν w₀ g y := by
  obtain ⟨Γ, U, i, hsec, hy, u, N, hN, hu, hf⟩ := h
  obtain ⟨h1, h2⟩ := hu _ (hf _ hy).1
  refine hasSlopeLT_of_sector hsec hy h1 h2 ?_
  filter_upwards [hfg, hsec.isOpen.mem_nhds hy] with x hx hxU
  rw [hx, (hf x hxU).2]

/-- **At a singular foot `HasSlopeLT` is false**, for every function: no sector contains the foot. -/
theorem hasSlopeLT_false_of_mem_sing {g : X → ℝ} {z : M} (hz : z ∈ e.source) (hzs : z ∈ A.sing) :
    ¬ HasSlopeLT A e ν w₀ g (e z).2 := by
  rintro ⟨Γ, U, i, hsec, hzU, -⟩
  exact hsec.notMem_sing hz hzU hzs

/-- **The function of a `C¹` space-like graph has slope `< 1`**, at a regular point: the converse of
`GX.SlicePush.HasSlopeLT.isGraphAt`. The hypothesis on `S` is the `C¹` clause of a space-like surface of
record at `z`. -/
theorem hasSlopeLT_of_graph [Causal.GeodesicSpace X] {a : X} (hchart : IsStaticChart A e a ν w₀)
    {S : Set M} {z : M} (hz : z ∈ e.source) (hzs : z ∉ A.sing) (hzS : z ∈ S)
    (hS : ∃ Q : Set M, IsOpen Q ∧ z ∈ Q ∧ ∃ T : Set M, A.IsSpacelikeC1 T ∧
      (S ∩ A.singᶜ) ∩ Q ⊆ T ∧ T ∩ Q ⊆ S ∩ A.singᶜ) {g : X → ℝ} {W : Set (ℝ × X)} (hW : W ∈ 𝓝 (e z))
    (hg : ∀ p ∈ W, e.symm p ∈ S ↔ p.1 = g p.2) : HasSlopeLT A e ν w₀ g (e z).2 := by
  obtain ⟨Q, hQ, hzQ, T, hT, h1, h2⟩ := hS
  obtain ⟨Γ, U, i, hsec, hzU⟩ := hchart.sector z hz hzs
  have h3 : A.IsSpacelikeC1 ((S ∩ Q) ∩ A.singᶜ) := IsSpacelikeC1.of_local fun w hw =>
    ⟨Q, hQ, hw.1.2, T, hT, fun v hv => h1 ⟨⟨hv.1.1.1, hv.1.2⟩, hv.2⟩,
      fun v hv => ⟨⟨(h2 hv).1, hv.2⟩, (h2 hv).2⟩⟩
  obtain ⟨u, N, P, -, hu, hP, hzP, -, hPS⟩ := exists_sector_graph hsec h3 hz hzU ⟨hzS, hzQ⟩
  obtain ⟨-, hzN, hzi⟩ := hPS _ hzP
  have hz1 := hzi.1 (by rw [e.left_inv hz]; exact ⟨hzS, hzQ⟩)
  obtain ⟨u1, u2⟩ := hu _ hzN
  refine hasSlopeLT_of_sector hsec hzU u1 u2 ?_
  have hc : ContinuousAt (fun x => ((u (i x).coord, x) : ℝ × X)) (e z).2 :=
    (ContinuousAt.comp (f := fun x => (i x).coord) u1.continuousAt
      (hsec.continuousOn.continuousAt (hsec.isOpen.mem_nhds hzU))).prodMk continuousAt_id
  have he : ((u (i (e z).2).coord, (e z).2) : ℝ × X) = e z := Prod.ext hz1.symm rfl
  have hPW : P ∩ W ∈ 𝓝 ((u (i (e z).2).coord, (e z).2) : ℝ × X) := by
    rw [he]; exact inter_mem (hP.mem_nhds hzP) hW
  filter_upwards [hc hPW] with x hx
  exact ((hg _ hx.2).1 ((hPS _ hx.1).2.2.2 rfl).1).symm

/-- **Slope `< 1` is read in any given sector chart**: `HasSlopeLT` says « in some sector »; over a
point of the chart, it can be read in every sector that contains the point. This is
`GX.SlicePush.exists_sector_graph` for the graph of `g`, moved up or down to meet the domain. -/
theorem HasSlopeLT.read {g : X → ℝ} {z : M} (h : HasSlopeLT A e ν w₀ g (e z).2) (hz : z ∈ e.source)
    (hsec : IsSector A e ν w₀ Γ U i) (hzU : (e z).2 ∈ U) :
    ∃ u : 𝔼 → ℝ, ContDiffAt ℝ 1 u (i (e z).2).coord ∧
      SlopeLT (i (e z).2).coord (fderiv ℝ u (i (e z).2).coord) ∧
      ∀ᶠ x in 𝓝 (e z).2, g x = u (i x).coord := by
  obtain ⟨Γ', U', i', hsec', hzU', u', N', hN', hu', hg'⟩ := h
  set c := (e z).1 - g (e z).2 with hc
  set S : Set M := {w | w ∈ e.source ∧ (e w).2 ∈ U' ∧ (e w).1 = g (e w).2 + c} with hS
  set P : Set (ℝ × X) := e.target ∩ Prod.snd ⁻¹' U' with hP
  have hPo : IsOpen P := e.open_target.inter (hsec'.isOpen.preimage continuous_snd)
  have h1 : A.IsSpacelikeC1 (S ∩ (e.source ∩ e ⁻¹' P)) := by
    refine isSpacelikeC1_of_sector_graph hsec' (u := fun w => u' w + c) hN' (fun w hw => ?_) hPo
      fun p hp => ⟨hp.2, (hg' _ hp.2).1, ?_⟩
    · refine ⟨(hu' w hw).1.add contDiffAt_const, ?_⟩
      rw [fderiv_add_const]; exact (hu' w hw).2
    · simp only [hS, mem_setOf_eq, e.right_inv hp.1, e.map_target hp.1, true_and]
      rw [(hg' _ hp.2).2]
      exact ⟨fun h => h.2, fun h => ⟨hp.2, h⟩⟩
  have h2 : S ∩ (e.source ∩ e ⁻¹' P) = S ∩ A.singᶜ := by
    ext w
    exact ⟨fun h => ⟨h.1, hsec'.notMem_sing h.1.1 h.1.2.1⟩,
      fun h => ⟨h.1, h.1.1, e.map_source h.1.1, h.1.2.1⟩⟩
  rw [h2] at h1
  have hzS : z ∈ S := ⟨hz, hzU', by rw [hc]; ring⟩
  obtain ⟨u, N, Q, -, hu, hQ, hzQ, hQt, hQS⟩ := exists_sector_graph hsec h1 hz hzU hzS
  have hgc : ContinuousAt g (e z).2 := by
    have h3 : ContinuousAt (fun x => u' (i' x).coord) (e z).2 :=
      ContinuousAt.comp (f := fun x => (i' x).coord) (hu' _ (hg' _ hzU').1).1.continuousAt
        (hsec'.continuousOn.continuousAt (hsec'.isOpen.mem_nhds hzU'))
    refine h3.congr ?_
    filter_upwards [hsec'.isOpen.mem_nhds hzU'] with x hx using (hg' x hx).2.symm
  have hgr : ContinuousAt (fun x => ((g x + c, x) : ℝ × X)) (e z).2 :=
    (hgc.add continuousAt_const).prodMk continuousAt_id
  have hez : ((g (e z).2 + c, (e z).2) : ℝ × X) = e z := Prod.ext (by simp [hc]) rfl
  obtain ⟨hu1, hu2⟩ := hu _ (hQS _ hzQ).2.1
  refine ⟨fun w => u w - c, hu1.sub contDiffAt_const, by rw [fderiv_sub_const]; exact hu2, ?_⟩
  have hQn : Q ∈ 𝓝 ((g (e z).2 + c, (e z).2) : ℝ × X) := by rw [hez]; exact hQ.mem_nhds hzQ
  filter_upwards [hgr hQn, hsec'.isOpen.mem_nhds hzU'] with x hx hxU
  have h4 : ((g x + c, x) : ℝ × X) ∈ Q := hx
  have h5 : e.symm (g x + c, x) ∈ S := by
    refine ⟨e.map_target (hQt h4), ?_⟩
    rw [e.right_inv (hQt h4)]
    exact ⟨hxU, rfl⟩
  have := ((hQS _ h4).2.2).1 h5
  simp only at this
  linarith

theorem HasSlopeLT.neg {g : X → ℝ} {y : X} (h : HasSlopeLT A e ν w₀ g y) :
    HasSlopeLT A e ν w₀ (fun x => -g x) y := by
  obtain ⟨Γ, U, i, hsec, hy, u, N, hN, hu, hg⟩ := h
  refine ⟨Γ, U, i, hsec, hy, fun w => -u w, N, hN, fun w hw => ⟨(hu w hw).1.neg, ?_⟩,
    fun x hx => ⟨(hg x hx).1, congrArg Neg.neg (hg x hx).2⟩⟩
  rw [fderiv_fun_neg]; exact slopeLT_neg (hu w hw).2

/-- **A radial graph has slope `< 1` off its centre**, in a sector chart which keeps the distance to
the centre. -/
theorem hasSlopeLT_radial_of_sector (hsec : IsSector A e ν w₀ Γ U i) {a : X}
    (ha : ∀ x ∈ U, dist x a = hemiDist w₀ (i x).coord) {y : X} (hy : y ∈ U) (hya : y ≠ a) {G : ℝ → ℝ}
    (hG : ContDiffAt ℝ 1 G (dist y a)) (hG' : |deriv G (dist y a)| < 1) :
    HasSlopeLT A e ν w₀ (fun x => G (dist x a)) y := by
  have hne : (i y).coord ≠ w₀ := fun h => hya (by
    rw [← dist_eq_zero, ha y hy, h, hemiDist_self])
  rw [ha y hy] at hG hG'
  obtain ⟨h1, h2⟩ := contDiffAt_comp_hemiDist hne hG hG'
  refine hasSlopeLT_of_sector hsec hy h1 h2 ?_
  filter_upwards [hsec.isOpen.mem_nhds hy] with x hx
  rw [ha x hx]

/-- **A radial graph flat at its centre has slope `< 1` at the centre**, if a sector contains it. -/
theorem hasSlopeLT_radial_centre_of_sector (hsec : IsSector A e ν w₀ Γ U i) {a : X}
    (ha : ∀ x ∈ U, dist x a = hemiDist w₀ (i x).coord) (haU : a ∈ U) {G : ℝ → ℝ}
    (hG : ContDiffAt ℝ 1 G 0) (hG' : deriv G 0 = 0) :
    HasSlopeLT A e ν w₀ (fun x => G (dist x a)) a := by
  have hc : (i a).coord = w₀ := by
    have h := ha a haU
    rw [dist_self] at h
    exact congrArg AdSHemi.coord (dist_eq_zero.1 h.symm)
  obtain ⟨h1, h2⟩ := contDiffAt_comp_hemiDist_centre w₀ hG hG'
  rw [← hc] at h1 h2
  refine hasSlopeLT_of_sector hsec haU (u := fun w => G (hemiDist w₀ w)) (by rw [← hc]; exact h1)
    (by rw [← hc]; exact h2) ?_
  filter_upwards [hsec.isOpen.mem_nhds haU] with x hx
  rw [ha x hx]

/-- **(1) at a regular centre.** In a static chart about the line over `a`, of any base `X`
(`AdSHemi 2` for the charts of `GX.SlicePush.exists_isStaticChart_regular`), if a point over `a` is
regular there is a ball about `a` on which `G ∘ d(·, a)` has slope `< 1` at each `y ≠ a` where `G` is
`C¹` with `|G′| < 1`, and at `a` if `G` is `C¹` with `G′(0) = 0`. The ball does not depend on `G`. -/
theorem exists_ball_hasSlopeLT_radial_regular [Causal.GeodesicSpace X] {a : X}
    (hchart : IsStaticChart A e a ν w₀) {z : M} (hz : z ∈ e.source) (hzs : z ∉ A.sing)
    (hza : (e z).2 = a) :
    ∃ ρ > 0, ∀ G : ℝ → ℝ,
      (∀ y ∈ ball a ρ, y ≠ a → ContDiffAt ℝ 1 G (dist y a) → |deriv G (dist y a)| < 1 →
        HasSlopeLT A e ν w₀ (fun x => G (dist x a)) y) ∧
      (ContDiffAt ℝ 1 G 0 → deriv G 0 = 0 → HasSlopeLT A e ν w₀ (fun x => G (dist x a)) a) := by
  obtain ⟨Γ, U, i, hsec, hU⟩ := hchart.sector z hz hzs
  rw [hza] at hU
  have hc : (i a).coord = w₀ := by
    have := hsec.norm_eq a hU
    rw [hchart.rad_centre, norm_eq_zero, sub_eq_zero] at this
    exact this
  have ha : ∀ x ∈ U, dist x a = hemiDist w₀ (i x).coord := fun x hx => by
    rw [← hsec.dist_eq x hx a hU, hemiDist, ← hc]
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hsec.isOpen a hU
  exact ⟨ρ, hρ, fun G => ⟨fun y hy hya hG hG' =>
      hasSlopeLT_radial_of_sector hsec ha (hb hy) hya hG hG',
    fun hG hG' => hasSlopeLT_radial_centre_of_sector hsec ha hU hG hG'⟩⟩

variable {α : ℝ} [Fact (0 < α)] {e' : OpenPartialHomeomorph M (ℝ × SphHemiCone α)}

omit [Fact (0 < α)] in
/-- A sector of a static chart over the cone keeps the distance to the apex. -/
theorem dist_apex_eq_hemiDist {U : Set (SphHemiCone α)} {i : SphHemiCone α → AdSHemi 2}
    (hsec : IsSector A e' (fun p => Real.tan (SphHemiCone.rad p)) 0 Γ U i) :
    ∀ x ∈ U, dist x SphHemiCone.apex = hemiDist 0 (i x).coord := fun x hx => by
  have h1 := hsec.norm_eq x hx
  rw [sub_zero] at h1
  have h0 := SphHemiCone.rad_nonneg x
  have h2 := SphHemiCone.rad_lt x
  have hcos : 0 < Real.cos (SphHemiCone.rad x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  have h3 : Real.cos (hemiDist 0 (i x).coord) = Real.cos (SphHemiCone.rad x) := by
    rw [cos_hemiDist, inner_zero_right, adsRad_zero, mul_one, add_zero, adsRad, h1, one_div,
      Real.inv_sqrt_one_add_tan_sq hcos]
  rw [dist_comm]
  exact (Real.injOn_cos ⟨hemiDist_nonneg _ _, hemiDist_le_pi _ _⟩
    ⟨h0, by linarith [Real.pi_pos]⟩ h3).symm

/-- **(1) over the spherical cone, at each point.** In a static chart of record over `SphHemiCone α`,
about the apex, `G ∘ d(·, apex)` has slope `< 1` at every `y ≠ apex` under the domain where `G` is
`C¹` with `|G′| < 1`. No ball is needed. -/
theorem hasSlopeLT_radial_singular
    (hchart : IsStaticChart A e' SphHemiCone.apex (fun p => Real.tan (SphHemiCone.rad p)) 0) {z : M}
    (hz : z ∈ e'.source) (hza : (e' z).2 ≠ SphHemiCone.apex) {G : ℝ → ℝ}
    (hG : ContDiffAt ℝ 1 G (dist (e' z).2 SphHemiCone.apex))
    (hG' : |deriv G (dist (e' z).2 SphHemiCone.apex)| < 1) :
    HasSlopeLT A e' (fun p => Real.tan (SphHemiCone.rad p)) 0
      (fun x => G (dist x SphHemiCone.apex)) (e' z).2 := by
  obtain ⟨Γ, U, i, hsec, hU⟩ := hchart.sector z hz fun hs => hza (hchart.snd_eq z hz hs)
  exact hasSlopeLT_radial_of_sector hsec (dist_apex_eq_hemiDist hsec) hU hza hG hG'

/-- **The base of a chart contains a ball** about the foot of each point. -/
theorem exists_ball_subset_snd {z : M} (hz : z ∈ e.source) :
    ∃ ρ > 0, ∀ y ∈ ball (e z).2 ρ, ∃ z' ∈ e.source, (e z').2 = y := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 e.open_target (e z) (e.map_source hz)
  refine ⟨ρ, hρ, fun y hy => ?_⟩
  have h : ((e z).1, y) ∈ e.target := hb (by
    rw [mem_ball, Prod.dist_eq, dist_self]; exact max_lt hρ hy)
  exact ⟨_, e.map_target h, by rw [e.right_inv h]⟩

/-- **(1) over the spherical cone, on a ball** about the apex, which does not depend on `G`. -/
theorem exists_ball_hasSlopeLT_radial_singular
    (hchart : IsStaticChart A e' SphHemiCone.apex (fun p => Real.tan (SphHemiCone.rad p)) 0) {z : M}
    (hz : z ∈ e'.source) (hza : (e' z).2 = SphHemiCone.apex) :
    ∃ ρ > 0, ∀ G : ℝ → ℝ, ∀ y ∈ ball (SphHemiCone.apex : SphHemiCone α) ρ, y ≠ SphHemiCone.apex →
      ContDiffAt ℝ 1 G (dist y SphHemiCone.apex) → |deriv G (dist y SphHemiCone.apex)| < 1 →
        HasSlopeLT A e' (fun p => Real.tan (SphHemiCone.rad p)) 0
          (fun x => G (dist x SphHemiCone.apex)) y := by
  obtain ⟨ρ, hρ, hb⟩ := exists_ball_subset_snd hz
  rw [hza] at hb
  refine ⟨ρ, hρ, fun G y hy hya hG hG' => ?_⟩
  obtain ⟨z', hz', rfl⟩ := hb y hy
  exact hasSlopeLT_radial_singular hchart hz' hya hG hG'

/-- **A radial graph is strict**, at the centre too, singular or not: `|G(d(y, a)) − G(d(y′, a))| <
d(y, y′)` on the ball of radius `R`, for `G` continuous on `[0, R[`, of slope `< 1` on `]0, R[`. -/
theorem abs_comp_dist_sub_lt {G : ℝ → ℝ} {R : ℝ} (hc : ContinuousOn G (Ico 0 R))
    (hd : ∀ s ∈ Ioo 0 R, DifferentiableAt ℝ G s ∧ |deriv G s| < 1) {a y y' : X} (hy : y ∈ ball a R)
    (hy' : y' ∈ ball a R) (hne : y ≠ y') : |G (dist y a) - G (dist y' a)| < dist y y' := by
  have key : ∀ s ∈ Ico 0 R, ∀ s' ∈ Ico 0 R, s < s' → |G s - G s'| < s' - s := by
    intro s hs s' hs' h
    obtain ⟨m, hm, hme⟩ := exists_deriv_eq_slope G h
      (hc.mono fun x hx => ⟨hs.1.trans hx.1, hx.2.trans_lt hs'.2⟩)
      fun x hx => (hd x ⟨hs.1.trans_lt hx.1, hx.2.trans hs'.2⟩).1.differentiableWithinAt
    have h1 := (hd m ⟨hs.1.trans_lt hm.1, hm.2.trans hs'.2⟩).2
    rwa [hme, abs_div, abs_of_pos (sub_pos.2 h), div_lt_one (sub_pos.2 h), abs_sub_comm] at h1
  have h1 := abs_dist_sub_le y y' a
  rcases lt_trichotomy (dist y a) (dist y' a) with h | h | h
  · refine (key _ ⟨dist_nonneg, hy⟩ _ ⟨dist_nonneg, hy'⟩ h).trans_le ?_
    linarith [neg_le_of_abs_le h1]
  · rw [h, sub_self, abs_zero]; exact dist_pos.2 hne
  · rw [abs_sub_comm]
    refine (key _ ⟨dist_nonneg, hy'⟩ _ ⟨dist_nonneg, hy⟩ h).trans_le ?_
    linarith [le_of_abs_le h1]

end Radial

/-! ## 3. The `C¹` maximum -/

section CMax

theorem hasDerivAt_max_sq (x : ℝ) : HasDerivAt (fun x : ℝ => max 0 x ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [max_eq_left (le_of_lt ht)]; ring
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    have h2 : (fun x : ℝ => x ^ 2) =o[𝓝 0] fun x : ℝ => x := by
      simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) one_lt_two
    refine (Asymptotics.IsBigO.trans_isLittleO (g := fun x : ℝ => x ^ 2) ?_ h2).congr_right
      fun t => (sub_zero t).symm
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simp only [max_self, smul_zero, sub_zero, Real.norm_eq_abs, one_mul, zero_pow two_ne_zero]
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    rcases le_total t 0 with h | h
    · rw [max_eq_left h]; nlinarith [sq_nonneg t]
    · rw [max_eq_right h]
  · rw [max_eq_right h.le]
    have := hasDerivAt_pow 2 x
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [max_eq_right (le_of_lt ht)]

/-- The `C¹` positive part: `0` for `x ≤ −η`, `(x + η)²/4η` for `|x| ≤ η`, `x` for `x ≥ η`. -/
def softPos (η x : ℝ) : ℝ := (max 0 (x + η) ^ 2 - max 0 (x - η) ^ 2) / (4 * η)

/-- The derivative of `softPos η`: `0`, `(x + η)/2η`, `1`. -/
def softWeight (η x : ℝ) : ℝ := (max 0 (x + η) - max 0 (x - η)) / (2 * η)

variable {η : ℝ}

theorem hasDerivAt_softPos (hη : 0 < η) (x : ℝ) : HasDerivAt (softPos η) (softWeight η x) x := by
  have h1 := (hasDerivAt_max_sq (x + η)).comp_add_const x η
  have h2 := (hasDerivAt_max_sq (x - η)).comp_sub_const x η
  refine ((h1.sub h2).div_const (4 * η)).congr_deriv ?_
  show _ = (max 0 (x + η) - max 0 (x - η)) / (2 * η)
  field_simp; ring

theorem continuous_softWeight (η : ℝ) : Continuous (softWeight η) := by
  unfold softWeight; fun_prop

theorem contDiff_softPos (hη : 0 < η) : ContDiff ℝ 1 (softPos η) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_softPos hη x).differentiableAt, ?_⟩
  rw [show deriv (softPos η) = softWeight η from funext fun x => (hasDerivAt_softPos hη x).deriv]
  exact continuous_softWeight η

theorem softWeight_mem (hη : 0 < η) (x : ℝ) : softWeight η x ∈ Icc (0 : ℝ) 1 := by
  have h2 : 0 < 2 * η := by positivity
  constructor
  · exact div_nonneg (sub_nonneg.2 (max_le_max le_rfl (by linarith))) h2.le
  · refine (div_le_one h2).2 ?_
    rcases le_total 0 (x + η) with h | h
    · rw [max_eq_right h]; linarith [le_max_right 0 (x - η)]
    · rw [max_eq_left h]; linarith [le_max_left 0 (x - η)]

theorem softPos_of_le (hη : 0 < η) {x : ℝ} (h : x ≤ -η) : softPos η x = 0 := by
  rw [softPos, max_eq_left (by linarith), max_eq_left (by linarith)]; simp

theorem softPos_of_ge (hη : 0 < η) {x : ℝ} (h : η ≤ x) : softPos η x = x := by
  rw [softPos, max_eq_right (by linarith), max_eq_right (by linarith)]; field_simp; ring

theorem softPos_of_abs_le {x : ℝ} (h : |x| ≤ η) : softPos η x = (x + η) ^ 2 / (4 * η) := by
  have := abs_le.1 h
  rw [softPos, max_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem softPos_mem (hη : 0 < η) (x : ℝ) : softPos η x ∈ Icc (max x 0) (max x 0 + η) := by
  rcases le_total x (-η) with h | h
  · rw [softPos_of_le hη h, max_eq_right (by linarith)]; exact ⟨le_rfl, by linarith⟩
  rcases le_total η x with h' | h'
  · rw [softPos_of_ge hη h', max_eq_left (by linarith)]; exact ⟨le_rfl, by linarith⟩
  rw [softPos_of_abs_le (abs_le.2 ⟨h, h'⟩)]
  have h4 : 0 < 4 * η := by positivity
  rw [mem_Icc, le_div_iff₀ h4, div_le_iff₀ h4]
  rcases le_total 0 x with h0 | h0
  · rw [max_eq_left h0]; constructor <;> nlinarith [sq_nonneg (x - η)]
  · rw [max_eq_right h0]; constructor <;> nlinarith [sq_nonneg (x + η)]

theorem monotone_softPos (hη : 0 < η) : Monotone (softPos η) :=
  monotone_of_hasDerivAt_nonneg (hasDerivAt_softPos hη) fun x => (softWeight_mem hη x).1

theorem monotone_sub_softPos (hη : 0 < η) : Monotone fun x => x - softPos η x :=
  monotone_of_hasDerivAt_nonneg (fun x => (hasDerivAt_id x).sub (hasDerivAt_softPos hη x))
    fun x => sub_nonneg.2 (softWeight_mem hη x).2

/-- **The `C¹` maximum** `M_η(s, t)`: `t`, `s`, or `t + (s − t + η)²/4η` for `|s − t| ≤ η`. -/
def cmax (η s t : ℝ) : ℝ := t + softPos η (s - t)

/-- **The `C¹` minimum**, `−M_η(−s, −t)`. -/
def cmin (η s t : ℝ) : ℝ := -cmax η (-s) (-t)

theorem contDiff_cmax (hη : 0 < η) : ContDiff ℝ 1 fun p : ℝ × ℝ => cmax η p.1 p.2 :=
  contDiff_snd.add ((contDiff_softPos hη).comp (contDiff_fst.sub contDiff_snd))

theorem contDiff_cmin (hη : 0 < η) : ContDiff ℝ 1 fun p : ℝ × ℝ => cmin η p.1 p.2 :=
  ((contDiff_cmax hη).comp (contDiff_fst.neg.prodMk contDiff_snd.neg)).neg

/-- **The partial derivatives of `M_η`** are `a` and `1 − a`, `a = softWeight η (s − t) ∈ [0, 1]`
(`softWeight_mem`). -/
theorem hasFDerivAt_cmax (hη : 0 < η) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => cmax η p.1 p.2)
      (softWeight η (p.1 - p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - softWeight η (p.1 - p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - p.2) (ContinuousLinearMap.fst ℝ ℝ ℝ -
    ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_fst.sub hasFDerivAt_snd
  refine (h1.add ((hasDerivAt_softPos hη _).comp_hasFDerivAt p h2)).congr_fderiv ?_
  module

/-- The partial derivatives of `m_η`, likewise. -/
theorem hasFDerivAt_cmin (hη : 0 < η) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => cmin η p.1 p.2)
      (softWeight η (p.2 - p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - softWeight η (p.2 - p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => -p) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).neg
  have h2 := (HasFDerivAt.comp p (hasFDerivAt_cmax hη (-p)) h1).neg
  refine h2.congr_fderiv ?_
  ext <;> simp [neg_add_eq_sub]

/-- `M_η = max` where the arguments differ by `η` or more. -/
theorem cmax_eq_max (hη : 0 < η) {s t : ℝ} (h : η ≤ |s - t|) : cmax η s t = max s t := by
  rcases le_total 0 (s - t) with h0 | h0
  · rw [abs_of_nonneg h0] at h
    rw [cmax, softPos_of_ge hη h, max_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos h0] at h
    rw [cmax, softPos_of_le hη (by linarith), max_eq_right (by linarith), add_zero]

/-- `max ≤ M_η ≤ max + η`. -/
theorem cmax_mem (hη : 0 < η) (s t : ℝ) : cmax η s t ∈ Icc (max s t) (max s t + η) := by
  have h := softPos_mem hη (s - t)
  have e : max s t = t + max (s - t) 0 := by rw [← max_add_add_left]; simp
  rw [e, cmax]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem cmin_eq_min (hη : 0 < η) {s t : ℝ} (h : η ≤ |s - t|) : cmin η s t = min s t := by
  rw [cmin, cmax_eq_max hη (by rwa [show -s - -t = -(s - t) by ring, abs_neg]), max_neg_neg, neg_neg]

/-- `min − η ≤ m_η ≤ min`. -/
theorem cmin_mem (hη : 0 < η) (s t : ℝ) : cmin η s t ∈ Icc (min s t - η) (min s t) := by
  have h := cmax_mem hη (-s) (-t)
  rw [max_neg_neg] at h
  exact ⟨by rw [cmin]; linarith [h.2], by rw [cmin]; linarith [h.1]⟩

theorem cmax_mono (hη : 0 < η) {s s' t t' : ℝ} (hs : s ≤ s') (ht : t ≤ t') :
    cmax η s t ≤ cmax η s' t' := by
  have h1 := monotone_softPos hη (sub_le_sub_right hs t)
  have h2 := monotone_sub_softPos hη (sub_le_sub_left ht s')
  simp only at h2
  simp only [cmax]
  linarith

theorem cmin_mono (hη : 0 < η) {s s' t t' : ℝ} (hs : s ≤ s') (ht : t ≤ t') :
    cmin η s t ≤ cmin η s' t' :=
  neg_le_neg (cmax_mono hη (neg_le_neg hs) (neg_le_neg ht))

/-- Where `t` exceeds `s` by at most `η`, `M_η` exceeds `s` by at most `η`. -/
theorem cmax_le_add (hη : 0 < η) {s t : ℝ} (h : t ≤ s + η) : cmax η s t ≤ s + η := by
  refine (cmax_mono hη le_rfl h).trans_eq ?_
  rw [cmax_eq_max hη (by rw [sub_add_cancel_left, abs_neg, abs_of_pos hη]), max_eq_right (by linarith)]

theorem cmax_add (η s t r : ℝ) : cmax η (s + r) (t + r) = cmax η s t + r := by
  rw [cmax, cmax, add_sub_add_right_eq_sub]; ring

/-- `M_η` is 1-Lipschitz for the maximum of the two differences. -/
theorem abs_cmax_sub_le (hη : 0 < η) (s t s' t' : ℝ) :
    |cmax η s t - cmax η s' t'| ≤ max |s - s'| |t - t'| := by
  set r := max |s - s'| |t - t'|
  have h1 := abs_le.1 (le_max_left |s - s'| |t - t'|)
  have h2 := abs_le.1 (le_max_right |s - s'| |t - t'|)
  have k1 := cmax_mono hη (show s ≤ s' + r by linarith [h1.2]) (show t ≤ t' + r by linarith [h2.2])
  have k2 := cmax_mono hη (show s' ≤ s + r by linarith [h1.1]) (show t' ≤ t + r by linarith [h2.1])
  rw [cmax_add] at k1 k2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_cmin_sub_le (hη : 0 < η) (s t s' t' : ℝ) :
    |cmin η s t - cmin η s' t'| ≤ max |s - s'| |t - t'| := by
  have h := abs_cmax_sub_le hη (-s) (-t) (-s') (-t')
  rwa [show -s - -s' = -(s - s') by ring, show -t - -t' = -(t - t') by ring, abs_neg, abs_neg,
    ← abs_neg, show -(cmax η (-s) (-t) - cmax η (-s') (-t')) = cmin η s t - cmin η s' t' by
      rw [cmin, cmin]; ring] at h

/-- **`M_η` keeps strictness.** -/
theorem abs_cmax_sub_lt (hη : 0 < η) {X : Type*} [MetricSpace X] {f g : X → ℝ} {y y' : X}
    (hf : |f y - f y'| < dist y y') (hg : |g y - g y'| < dist y y') :
    |cmax η (f y) (g y) - cmax η (f y') (g y')| < dist y y' :=
  (abs_cmax_sub_le hη _ _ _ _).trans_lt (max_lt hf hg)

/-- **`m_η` keeps strictness.** -/
theorem abs_cmin_sub_lt (hη : 0 < η) {X : Type*} [MetricSpace X] {f g : X → ℝ} {y y' : X}
    (hf : |f y - f y'| < dist y y') (hg : |g y - g y'| < dist y y') :
    |cmin η (f y) (g y) - cmin η (f y') (g y')| < dist y y' :=
  (abs_cmin_sub_le hη _ _ _ _).trans_lt (max_lt hf hg)

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼}

/-- **`M_η` keeps `HasSlopeLT`**, at the foot of each point of the chart: the second function is read
in the sector of the first, and slope `< 1` is convex. -/
theorem HasSlopeLT.cmax (hη : 0 < η) {f g : X → ℝ} {z : M} (hz : z ∈ e.source)
    (hf : HasSlopeLT A e ν w₀ f (e z).2) (hg : HasSlopeLT A e ν w₀ g (e z).2) :
    HasSlopeLT A e ν w₀ (fun x => cmax η (f x) (g x)) (e z).2 := by
  obtain ⟨Γ, U, i, hsec, hzU, u, N, hN, hu, hfu⟩ := hf
  obtain ⟨u', hu1, hu2, hgu⟩ := HasSlopeLT.read hg hz hsec hzU
  obtain ⟨h1, h2⟩ := hu _ (hfu _ hzU).1
  refine hasSlopeLT_of_sector hsec hzU
    (u := fun w => RadialGraph.cmax η (u w) (u' w)) ?_ ?_ ?_
  · exact (contDiff_cmax hη).contDiffAt.comp (i (e z).2).coord (h1.prodMk hu1)
  · have hd := HasFDerivAt.comp (i (e z).2).coord
      (hasFDerivAt_cmax hη (u (i (e z).2).coord, u' (i (e z).2).coord))
      ((h1.differentiableAt one_ne_zero).hasFDerivAt.prodMk
        (hu1.differentiableAt one_ne_zero).hasFDerivAt)
    have hw := softWeight_mem hη (u (i (e z).2).coord - u' (i (e z).2).coord)
    have := slopeLT_convex h2 hu2 hw.1 hw.2
    rw [show fderiv ℝ (fun w => RadialGraph.cmax η (u w) (u' w)) (i (e z).2).coord = _ from hd.fderiv]
    convert this using 1
    ext v
    simp
  · filter_upwards [hgu, hsec.isOpen.mem_nhds hzU] with x hx hxU
    rw [hx, (hfu x hxU).2]

/-- **Where the second function wins by more than `η`, `M_η` has its slope clause**, whatever the first
one, which may be rough: there `M_η(f, g) = g`. -/
theorem HasSlopeLT.cmax_of_lt (hη : 0 < η) {f g : X → ℝ} {y : X} (hf : ContinuousAt f y)
    (hg : HasSlopeLT A e ν w₀ g y) (hgc : ContinuousAt g y) (h : f y + η < g y) :
    HasSlopeLT A e ν w₀ (fun x => RadialGraph.cmax η (f x) (g x)) y := by
  refine HasSlopeLT.congr hg ?_
  filter_upwards [(hf.add continuousAt_const).eventually_lt hgc h] with x hx
  have hx : f x + η < g x := hx
  rw [cmax_eq_max hη (by rw [abs_of_nonpos (by linarith)]; linarith), max_eq_right (by linarith)]

/-- **`m_η` keeps `HasSlopeLT`.** -/
theorem HasSlopeLT.cmin (hη : 0 < η) {f g : X → ℝ} {z : M} (hz : z ∈ e.source)
    (hf : HasSlopeLT A e ν w₀ f (e z).2) (hg : HasSlopeLT A e ν w₀ g (e z).2) :
    HasSlopeLT A e ν w₀ (fun x => cmin η (f x) (g x)) (e z).2 :=
  HasSlopeLT.neg (HasSlopeLT.cmax hη hz (HasSlopeLT.neg hf) (HasSlopeLT.neg hg))

end CMax

/-! ## 4. The level `{cos t = cos c · cos σ}` -/

section Level

/-- **`a_c(σ) = arccos(cos c · cos σ)`**: the graph of the points at Lorentzian distance `c` from the
centre. -/
def levelAngle (c σ : ℝ) : ℝ := Real.arccos (Real.cos c * Real.cos σ)

theorem continuous_levelAngle : Continuous fun p : ℝ × ℝ => levelAngle p.1 p.2 := by
  unfold levelAngle; fun_prop

theorem levelAngle_zero {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ Real.pi) : levelAngle c 0 = c := by
  rw [levelAngle, Real.cos_zero, mul_one, Real.arccos_cos h0 h1]

theorem cos_levelAngle (c σ : ℝ) : Real.cos (levelAngle c σ) = Real.cos c * Real.cos σ := by
  have h := abs_le.1 (show |Real.cos c * Real.cos σ| ≤ 1 by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
  exact Real.cos_arccos h.1 h.2

theorem levelAngle_mem (c σ : ℝ) : levelAngle c σ ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

variable {c : ℝ}

theorem cos_mem (h0 : 0 < c) (h1 : c < Real.pi / 2) : 0 < Real.cos c ∧ Real.cos c < 1 := by
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩, ?_⟩
  rw [← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0

theorem level_sq_lt (h0 : 0 < c) (h1 : c < Real.pi / 2) (σ : ℝ) :
    (Real.cos c * Real.sin σ) ^ 2 < 1 - (Real.cos c * Real.cos σ) ^ 2 := by
  obtain ⟨h2, h3⟩ := cos_mem h0 h1
  have : (Real.cos c * Real.sin σ) ^ 2 + (Real.cos c * Real.cos σ) ^ 2 = Real.cos c ^ 2 := by
    linear_combination Real.cos c ^ 2 * Real.sin_sq_add_cos_sq σ
  nlinarith

/-- The derivative of `a_c`, at every `σ ∈ ℝ`. -/
theorem hasDerivAt_levelAngle (h0 : 0 < c) (h1 : c < Real.pi / 2) (σ : ℝ) :
    HasDerivAt (levelAngle c)
      (Real.cos c * Real.sin σ / √(1 - (Real.cos c * Real.cos σ) ^ 2)) σ := by
  have h := level_sq_lt h0 h1 σ
  have h3 : 0 < 1 - (Real.cos c * Real.cos σ) ^ 2 := (sq_nonneg _).trans_lt h
  have h4 := (Real.hasDerivAt_arccos (x := Real.cos c * Real.cos σ)
    (fun e => by rw [e] at h3; norm_num at h3) (fun e => by rw [e] at h3; norm_num at h3)).comp σ
    ((Real.hasDerivAt_cos σ).const_mul (Real.cos c))
  refine h4.congr_deriv ?_
  ring

theorem contDiff_levelAngle (h0 : 0 < c) (h1 : c < Real.pi / 2) : ContDiff ℝ 1 (levelAngle c) := by
  refine contDiff_iff_contDiffAt.2 fun σ => ?_
  have h3 : 0 < 1 - (Real.cos c * Real.cos σ) ^ 2 := (sq_nonneg _).trans_lt (level_sq_lt h0 h1 σ)
  exact ContDiffAt.comp (g := Real.arccos) σ (Real.contDiffAt_arccos
    (fun e => by rw [e] at h3; norm_num at h3) (fun e => by rw [e] at h3; norm_num at h3))
    (contDiff_const.mul Real.contDiff_cos).contDiffAt

/-- **`a_c` has slope `< 1`**, at every `σ ∈ ℝ`. -/
theorem abs_deriv_levelAngle_lt (h0 : 0 < c) (h1 : c < Real.pi / 2) (σ : ℝ) :
    |deriv (levelAngle c) σ| < 1 := by
  have h := level_sq_lt h0 h1 σ
  have h3 : 0 < 1 - (Real.cos c * Real.cos σ) ^ 2 := (sq_nonneg _).trans_lt h
  rw [(hasDerivAt_levelAngle h0 h1 σ).deriv, abs_div, abs_of_pos (Real.sqrt_pos.2 h3),
    div_lt_one (Real.sqrt_pos.2 h3)]
  exact Real.lt_sqrt_of_sq_lt (by rwa [sq_abs])

theorem deriv_levelAngle_nonneg (h0 : 0 < c) (h1 : c < Real.pi / 2) {σ : ℝ}
    (hσ : σ ∈ Icc 0 Real.pi) : 0 ≤ deriv (levelAngle c) σ := by
  rw [(hasDerivAt_levelAngle h0 h1 σ).deriv]
  exact div_nonneg (mul_nonneg (cos_mem h0 h1).1.le (Real.sin_nonneg_of_mem_Icc hσ))
    (Real.sqrt_nonneg _)

/-- `a_c` is flat at the centre. -/
theorem deriv_levelAngle_zero (h0 : 0 < c) (h1 : c < Real.pi / 2) : deriv (levelAngle c) 0 = 0 := by
  rw [(hasDerivAt_levelAngle h0 h1 0).deriv]; simp

/-- **`a_c(σ) > σ`**, for `σ < π/2` (equality at `π/2`): the graph is in the future of the centre. -/
theorem lt_levelAngle (h0 : 0 < c) (h1 : c < Real.pi / 2) {σ : ℝ} (hσ : σ < Real.pi / 2) :
    σ < levelAngle c σ := by
  rcases lt_or_ge σ 0 with h | h
  · exact h.trans_le (levelAngle_mem c σ).1
  obtain ⟨h2, h3⟩ := cos_mem h0 h1
  have h4 : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hσ⟩
  refine (Real.strictAntiOn_cos.lt_iff_gt (levelAngle_mem c σ) ⟨h, by linarith⟩).1 ?_
  rw [cos_levelAngle]
  nlinarith

theorem levelAngle_le_pi_div_two (h0 : 0 < c) (h1 : c < Real.pi / 2) {σ : ℝ}
    (hσ : |σ| ≤ Real.pi / 2) : levelAngle c σ ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.2 (mul_nonneg (cos_mem h0 h1).1.le
    (Real.cos_nonneg_of_mem_Icc (abs_le.1 hσ)))

/-- At `σ = π/2` the graph meets the cone. -/
theorem levelAngle_pi_div_two (c : ℝ) : levelAngle c (Real.pi / 2) = Real.pi / 2 := by
  rw [levelAngle, Real.cos_pi_div_two, mul_zero, Real.arccos_zero]

/-- **The graph `t = a_c(σ)` is `{cos t / cos σ = cos c}`, `0 ≤ t ≤ π`.** -/
theorem level_iff {t σ : ℝ} (ht : t ∈ Icc 0 Real.pi) (hσ : |σ| < Real.pi / 2) :
    Real.cos t / Real.cos σ = Real.cos c ↔ t = levelAngle c σ := by
  have h4 : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo (abs_lt.1 hσ)
  rw [div_eq_iff h4.ne', ← cos_levelAngle]
  exact Real.injOn_cos.eq_iff ht (levelAngle_mem c σ)

/-- **Without a sign for `t` the level has two sheets**: `{cos t / cos σ = cos c}` is `|t| = a_c(σ)`
for `|t| ≤ π`. -/
theorem level_iff_abs {t σ : ℝ} (ht : |t| ≤ Real.pi) (hσ : |σ| < Real.pi / 2) :
    Real.cos t / Real.cos σ = Real.cos c ↔ |t| = levelAngle c σ := by
  rw [← level_iff ⟨abs_nonneg t, ht⟩ hσ, Real.cos_abs]

/-- The point `t = −c`, `σ = 0` is on the level `{cos t / cos σ = cos c}` and not on the graph of
`a_c`. -/
theorem level_past_sheet (h0 : 0 < c) :
    Real.cos (-c) / Real.cos 0 = Real.cos c ∧ -c ≠ levelAngle c 0 := by
  refine ⟨by simp, fun h => ?_⟩
  linarith [(levelAngle_mem c 0).1]

end Level

/-! ## 5. The profile of a cap: `a_c` near the axis, constant further -/

section Profile

/-- **The profile of a cap**, `F : ℝ → ℝ`: `C¹`, of slope `< 1`, increasing for `σ ≥ 0`, equal to
`a_c` for `σ ≤ σ₁` and to `δ` for `σ ≥ σ₂`, at most `δ` (`σ ≥ 0`) and at most `a_c` (`σ ≤ π/2`), and
above the cone, `F(σ) > σ`, for `σ < δ`. -/
structure IsCapProfile (c δ σ₁ σ₂ : ℝ) (F : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 F
  abs_deriv_lt : ∀ σ, |deriv F σ| < 1
  deriv_nonneg : ∀ σ, 0 ≤ σ → 0 ≤ deriv F σ
  eq_level : ∀ σ ≤ σ₁, F σ = levelAngle c σ
  eq_const : ∀ σ, σ₂ ≤ σ → F σ = δ
  lt : ∀ σ < δ, σ < F σ
  le_const : ∀ σ, 0 ≤ σ → F σ ≤ δ
  le_level : ∀ σ ≤ Real.pi / 2, F σ ≤ levelAngle c σ

variable {c δ σ₁ η : ℝ}

theorem monotoneOn_levelAngle (h0 : 0 < c) (h1 : c < Real.pi / 2) :
    MonotoneOn (levelAngle c) (Icc 0 Real.pi) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (contDiff_levelAngle h0 h1).continuous.continuousOn
    ((contDiff_levelAngle h0 h1).differentiable one_ne_zero).differentiableOn fun σ hσ => ?_
  rw [interior_Icc] at hσ
  exact deriv_levelAngle_nonneg h0 h1 (Ioo_subset_Icc_self hσ)

/-- `m_η(a_c, δ)` between `σ₁` and `π/2`, continued by `a_c` and by `δ`. -/
def capFun (c δ σ₁ η σ : ℝ) : ℝ :=
  if σ ≤ σ₁ then levelAngle c σ else if σ < Real.pi / 2 then cmin η (levelAngle c σ) δ else δ

/-- The three inequalities which make `capFun` a cap profile, with `σ₂ = δ − 2η`. -/
theorem isCapProfile_capFun (h0 : 0 < c) (hδ : δ < Real.pi / 2) (hcδ : c < δ) (hη : 0 < η)
    (hσ₁ : 0 < σ₁) (k1 : levelAngle c σ₁ + η ≤ δ) (k2 : σ₁ < δ - 2 * η)
    (k3 : δ + η ≤ levelAngle c (δ - 2 * η)) :
    IsCapProfile c δ σ₁ (δ - 2 * η) (capFun c δ σ₁ η) := by
  have h1 : c < Real.pi / 2 := hcδ.trans hδ
  have hp := Real.pi_pos
  set F := capFun c δ σ₁ η with hF
  have hmono := monotoneOn_levelAngle h0 h1
  have hF1 : ∀ σ ≤ σ₁, F σ = levelAngle c σ := fun σ hσ => if_pos hσ
  -- on `]0, π/2[`, `F = m_η(a_c, δ)`
  have hF2 : ∀ σ, 0 < σ → σ < Real.pi / 2 → F σ = cmin η (levelAngle c σ) δ := fun σ h h' => by
    rcases le_or_gt σ σ₁ with h2 | h2
    · have h3 := hmono ⟨h.le, by linarith⟩ ⟨hσ₁.le, by linarith⟩ h2
      rw [hF1 σ h2, cmin_eq_min hη (by rw [abs_of_nonpos (by linarith)]; linarith),
        min_eq_left (by linarith)]
    · rw [hF, capFun, if_neg h2.not_ge, if_pos h']
  have hF3 : ∀ σ, δ - 2 * η ≤ σ → F σ = δ := fun σ hσ => by
    by_cases h : σ < Real.pi / 2
    · have h2 : δ + η ≤ levelAngle c σ :=
        k3.trans (hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hσ)
      rw [hF2 σ (by linarith) h, cmin_eq_min hη (by rw [abs_of_nonneg (by linarith)]; linarith),
        min_eq_right (by linarith)]
    · rw [hF, capFun, if_neg (by linarith), if_neg h]
  have hev1 : ∀ σ < σ₁, F =ᶠ[𝓝 σ] levelAngle c := fun σ hσ => by
    filter_upwards [Iio_mem_nhds hσ] with x hx using hF1 x (le_of_lt hx)
  have hev2 : ∀ σ, 0 < σ → σ < Real.pi / 2 → F =ᶠ[𝓝 σ] fun σ => cmin η (levelAngle c σ) δ :=
    fun σ h h' => by filter_upwards [Ioo_mem_nhds h h'] with x hx using hF2 x hx.1 hx.2
  have hev3 : ∀ σ, δ - 2 * η < σ → F =ᶠ[𝓝 σ] fun _ => δ := fun σ hσ => by
    filter_upwards [Ioi_mem_nhds hσ] with x hx using hF3 x (le_of_lt hx)
  have hC : ContDiff ℝ 1 fun σ => cmin η (levelAngle c σ) δ :=
    (contDiff_cmin hη).comp ((contDiff_levelAngle h0 h1).prodMk contDiff_const)
  have hder : ∀ σ, 0 < σ → σ < Real.pi / 2 → deriv F σ =
      softWeight η (δ - levelAngle c σ) * deriv (levelAngle c) σ := fun σ h h' => by
    rw [(hev2 σ h h').deriv_eq]
    have h2 := (((contDiff_levelAngle h0 h1).differentiable one_ne_zero) σ).hasDerivAt
    have h3 := (hasFDerivAt_cmin hη (levelAngle c σ, δ)).comp_hasDerivAt σ
      (h2.prodMk (hasDerivAt_const σ δ))
    rw [show deriv (fun σ => cmin η (levelAngle c σ) δ) σ = _ from h3.deriv]
    simp
  have hslope : ∀ σ, |deriv F σ| < 1 ∧ (0 ≤ σ → 0 ≤ deriv F σ) := fun σ => by
    rcases lt_or_ge σ σ₁ with h | h
    · rw [(hev1 σ h).deriv_eq]
      exact ⟨abs_deriv_levelAngle_lt h0 h1 σ,
        fun h2 => deriv_levelAngle_nonneg h0 h1 ⟨h2, by linarith⟩⟩
    by_cases h' : σ < Real.pi / 2
    · have hw := softWeight_mem hη (δ - levelAngle c σ)
      rw [hder σ (by linarith) h']
      refine ⟨?_, fun h2 => mul_nonneg hw.1 (deriv_levelAngle_nonneg h0 h1 ⟨h2, by linarith⟩)⟩
      rw [abs_mul, abs_of_nonneg hw.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans_lt (abs_deriv_levelAngle_lt h0 h1 σ)
    · rw [(hev3 σ (by linarith)).deriv_eq]; simp
  refine ⟨contDiff_iff_contDiffAt.2 fun σ => ?_, fun σ => (hslope σ).1, fun σ => (hslope σ).2, hF1,
    hF3, fun σ hσ => ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · rcases lt_or_ge σ σ₁ with h | h
    · exact (contDiff_levelAngle h0 h1).contDiffAt.congr_of_eventuallyEq (hev1 σ h)
    by_cases h' : σ < Real.pi / 2
    · exact hC.contDiffAt.congr_of_eventuallyEq (hev2 σ (by linarith) h')
    · exact contDiffAt_const.congr_of_eventuallyEq (hev3 σ (by linarith))
  · -- above the cone
    have h3 : σ < Real.pi / 2 := hσ.trans hδ
    have h2 := lt_levelAngle h0 h1 h3
    rcases le_or_gt σ σ₁ with h4 | h4
    · rw [hF1 σ h4]; exact h2
    rcases le_or_gt (δ - 2 * η) σ with h | h
    · rw [hF3 σ h]; exact hσ
    rw [hF2 σ (by linarith) h3]
    rcases le_total (levelAngle c σ) (δ - η) with h' | h'
    · rw [cmin_eq_min hη (by rw [abs_of_nonpos (by linarith)]; linarith), min_eq_left (by linarith)]
      exact h2
    · have h4 := (cmin_mem hη (levelAngle c σ) δ).1
      have h5 : δ - η ≤ min (levelAngle c σ) δ := le_min h' (by linarith)
      linarith
  · rcases le_or_gt σ σ₁ with h | h
    · rw [hF1 σ h]
      linarith [hmono ⟨hσ, by linarith⟩ ⟨hσ₁.le, by linarith⟩ h]
    by_cases h' : σ < Real.pi / 2
    · rw [hF2 σ (by linarith) h']; exact (cmin_mem hη _ _).2.trans (min_le_right _ _)
    · exact (hF3 σ (by linarith)).le
  · rcases le_or_gt σ σ₁ with h | h
    · exact (hF1 σ h).le
    rcases hσ.lt_or_eq with h' | rfl
    · rw [hF2 σ (by linarith) h']; exact (cmin_mem hη _ _).2.trans (min_le_left _ _)
    · rw [levelAngle_pi_div_two, hF3 _ (by linarith)]; exact hδ.le

/-- Along `a_c`, `sin σ / sin a_c(σ)` increases: a lower bound at `σ₁` holds further. -/
theorem lt_sin_div_of_le (h0 : 0 < c) (h1 : c < Real.pi / 2) {T σ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ : σ₁ ≤ σ) (hσ' : σ ≤ Real.pi / 2) (h : T * Real.sin (levelAngle c σ₁) < Real.sin σ₁) :
    T * Real.sin (levelAngle c σ) < Real.sin σ := by
  have hp := Real.pi_pos
  have s1 : 0 < Real.sin σ₁ := Real.sin_pos_of_pos_of_lt_pi hσ₁ (by linarith)
  have s2 : Real.sin σ₁ ≤ Real.sin σ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hσ' hσ
  have q1 := Real.sin_nonneg_of_mem_Icc (levelAngle_mem c σ₁)
  have q2 := Real.sin_nonneg_of_mem_Icc (levelAngle_mem c σ)
  rcases le_or_gt T 0 with hT | hT
  · nlinarith
  obtain ⟨c0, c1⟩ := cos_mem h0 h1
  have e : ∀ σ, Real.sin (levelAngle c σ) ^ 2 =
      1 - Real.cos c ^ 2 + Real.cos c ^ 2 * Real.sin σ ^ 2 := fun σ => by
    rw [Real.sin_sq, cos_levelAngle, mul_pow, Real.cos_sq' σ]; ring
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  have h2 := pow_lt_pow_left₀ h (mul_nonneg hT.le q1) two_ne_zero
  rw [mul_pow, e] at h2 ⊢
  have hs : Real.sin σ₁ ^ 2 ≤ Real.sin σ ^ 2 := pow_le_pow_left₀ s1.le s2 2
  have hc2 : Real.cos c ^ 2 < 1 := by nlinarith
  by_cases k : T ^ 2 * Real.cos c ^ 2 ≤ 1
  · nlinarith [mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 hs)]
  · exfalso
    have : 0 < T ^ 2 * (1 - Real.cos c ^ 2) := mul_pos (by positivity) (by linarith)
    nlinarith [mul_nonneg (le_of_lt (sub_pos.2 (not_le.1 k))) (sq_nonneg (Real.sin σ₁))]

/-- **(4), the general form.** Given `0 < σ₁ < δ < π/2` and `T < 1`, for every small `c > 0` there are
`σ₂ ∈ ]σ₁, δ[` and a cap profile `F`, with `sin σ / sin F(σ) > T` for all `σ ∈ [σ₁, π/2]`: where `F`
is not `a_c`, the direction from the centre is far from the axis. -/
theorem eventually_exists_isCapProfile {T : ℝ} (hσ₁ : 0 < σ₁) (hσδ : σ₁ < δ) (hδ : δ < Real.pi / 2)
    (hT : T < 1) : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c < δ ∧ ∃ σ₂ F, σ₁ < σ₂ ∧ σ₂ < δ ∧
      IsCapProfile c δ σ₁ σ₂ F ∧ ∀ σ ∈ Icc σ₁ (Real.pi / 2), T < Real.sin σ / Real.sin (F σ) := by
  have hp := Real.pi_pos
  have s1 : 0 < Real.sin σ₁ := Real.sin_pos_of_pos_of_lt_pi hσ₁ (by linarith)
  have hl : levelAngle 0 σ₁ = σ₁ := by
    rw [levelAngle, Real.cos_zero, one_mul, Real.arccos_cos hσ₁.le (by linarith)]
  have hc : Continuous fun c => levelAngle c σ₁ := by unfold levelAngle; fun_prop
  have e1 : ∀ᶠ c in 𝓝 (0 : ℝ), levelAngle c σ₁ < δ :=
    hc.continuousAt.eventually_lt continuousAt_const (by rwa [hl])
  have e2 : ∀ᶠ c in 𝓝 (0 : ℝ), T * Real.sin (levelAngle c σ₁) < Real.sin σ₁ :=
    (continuous_const.mul (Real.continuous_sin.comp hc)).continuousAt.eventually_lt
      continuousAt_const (by
        show T * Real.sin (levelAngle 0 σ₁) < Real.sin σ₁
        rw [hl]; exact mul_lt_of_lt_one_left s1 hT)
  have e3 : ∀ᶠ c in 𝓝 (0 : ℝ), c < δ := Iio_mem_nhds (hσ₁.trans hσδ)
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3,
    self_mem_nhdsWithin] with c k1 k2 k3 h0
  have h0 : 0 < c := h0
  have h1 : c < Real.pi / 2 := k3.trans hδ
  -- the width `η`
  have hd : Continuous fun η => levelAngle c (δ - 2 * η) := by unfold levelAngle; fun_prop
  have f1 : ∀ᶠ η in 𝓝 (0 : ℝ), levelAngle c σ₁ + η < δ :=
    (by fun_prop : Continuous fun η : ℝ => levelAngle c σ₁ + η).continuousAt.eventually_lt
      continuousAt_const (by simpa using k1)
  have f2 : ∀ᶠ η in 𝓝 (0 : ℝ), σ₁ < δ - 2 * η :=
    continuousAt_const.eventually_lt
      (by fun_prop : Continuous fun η : ℝ => δ - 2 * η).continuousAt (by simpa using hσδ)
  have f3 : ∀ᶠ η in 𝓝 (0 : ℝ), δ + η < levelAngle c (δ - 2 * η) :=
    (by fun_prop : Continuous fun η : ℝ => δ + η).continuousAt.eventually_lt hd.continuousAt
      (by simpa using lt_levelAngle h0 h1 hδ)
  have f4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), levelAngle c σ₁ + η < δ ∧ σ₁ < δ - 2 * η ∧
      δ + η < levelAngle c (δ - 2 * η) := nhdsWithin_le_nhds (f1.and (f2.and f3))
  obtain ⟨η, ⟨g1, g2, g3⟩, hη⟩ := (f4.and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  have hF := isCapProfile_capFun h0 hδ k3 hη hσ₁ g1.le g2 g3.le
  refine ⟨h0, k3, δ - 2 * η, _, g2, by linarith, hF, fun σ hσ => ?_⟩
  have hσ0 : 0 < σ := hσ₁.trans_le hσ.1
  have hle := hF.le_const σ hσ0.le
  have hle' := hF.le_level σ hσ.2
  have hpos : 0 < capFun c δ σ₁ η σ := by
    rcases lt_or_ge σ δ with h | h
    · exact hσ0.trans (hF.lt σ h)
    · rw [hF.eq_const σ (by linarith)]; linarith
  have hs : 0 < Real.sin (capFun c δ σ₁ η σ) := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)
  have hs' : Real.sin (capFun c δ σ₁ η σ) ≤ Real.sin (levelAngle c σ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (levelAngle_le_pi_div_two h0 h1 (abs_le.2 ⟨by linarith, hσ.2⟩)) hle'
  have h2 := lt_sin_div_of_le h0 h1 hσ₁ hσ.1 hσ.2 k2
  have h3 : 0 < Real.sin σ := Real.sin_pos_of_pos_of_lt_pi hσ0 (by linarith [hσ.2])
  rw [lt_div_iff₀ hs]
  rcases le_or_gt T 0 with h | h
  · nlinarith
  · exact (mul_le_mul_of_nonneg_left hs' h.le).trans_lt h2

/-- **(4), as in the target**: for `0 < δ < π/2` and any `η₀` there are `0 < c < δ`, `0 < σ₁ < σ₂ <
δ` and `F` of class `C¹`, `|F′| < 1`, `F = a_c` for `σ ≤ σ₁`, `F = δ` for `σ ≥ σ₂`, `F(σ) > σ` for `σ <
δ`, and `sin σ₁ / sin F(σ₁) > tanh η₀`. -/
theorem exists_capProfile {δ : ℝ} (h0 : 0 < δ) (hδ : δ < Real.pi / 2) (η₀ : ℝ) :
    ∃ (c σ₁ σ₂ : ℝ) (F : ℝ → ℝ), 0 < c ∧ c < δ ∧ 0 < σ₁ ∧ σ₁ < σ₂ ∧ σ₂ < δ ∧ ContDiff ℝ 1 F ∧
      (∀ σ, |deriv F σ| < 1) ∧ (∀ σ ≤ σ₁, F σ = levelAngle c σ) ∧ (∀ σ, σ₂ ≤ σ → F σ = δ) ∧
      (∀ σ < δ, σ < F σ) ∧ Real.tanh η₀ < Real.sin σ₁ / Real.sin (F σ₁) := by
  obtain ⟨c, hc, hcδ, σ₂, F, h1, h2, hF, h3⟩ := (eventually_exists_isCapProfile (half_pos h0)
    (half_lt_self h0) hδ (Real.tanh_lt_one η₀)).exists
  exact ⟨c, δ / 2, σ₂, F, hc, hcδ, half_pos h0, h1, h2, hF.contDiff, hF.abs_deriv_lt, hF.eq_level,
    hF.eq_const, hF.lt, h3 _ ⟨le_rfl, by linarith⟩⟩

/-- A cap profile is flat at `0`: its graph is of slope `< 1` at a regular centre too. -/
theorem IsCapProfile.deriv_zero {σ₂ : ℝ} {F : ℝ → ℝ} (h : IsCapProfile c δ σ₁ σ₂ F) (h0 : 0 < c)
    (h1 : c < Real.pi / 2) (hσ₁ : 0 < σ₁) : deriv F 0 = 0 := by
  have : F =ᶠ[𝓝 0] levelAngle c := by
    filter_upwards [Iio_mem_nhds hσ₁] with x hx using h.eq_level x (le_of_lt hx)
  rw [this.deriv_eq, deriv_levelAngle_zero h0 h1]

end Profile

/-! ## 6. Instances -/

section Instances

/-- **Instance of (4)**: `δ = 1`, `η₀ = 5`. -/
theorem exists_capProfile_instance :
    ∃ (c σ₁ σ₂ : ℝ) (F : ℝ → ℝ), 0 < c ∧ c < 1 ∧ σ₁ < σ₂ ∧ σ₂ < 1 ∧ IsCapProfile c 1 σ₁ σ₂ F ∧
      ∀ σ ∈ Icc σ₁ (Real.pi / 2), Real.tanh 5 < Real.sin σ / Real.sin (F σ) := by
  obtain ⟨c, hc, hcδ, σ₂, F, h1, h2, hF, h3⟩ := (eventually_exists_isCapProfile (δ := 1)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
    (Real.tanh_lt_one 5)).exists
  exact ⟨c, 1 / 2, σ₂, F, hc, hcδ, h1, h2, hF, h3⟩

/-- **Instance at a regular centre**, `ũAdS₃`, a chart over `AdSHemi 2` centred at `(e x).2`, `x = mk 0
0`: on one ball about the centre, the centre included, the graph of every cap profile, and its `C¹`
maximum with the flat graph `t = s`, have slope `< 1`. -/
theorem exists_radial_instance_regular :
    ∃ (e : OpenPartialHomeomorph (AdSCover 2) (ℝ × AdSHemi 2)) (ν : AdSHemi 2 → ℝ) (w₀ : 𝔼)
      (a : AdSHemi 2),
      a = (e (mk 0 0)).2 ∧ IsStaticChart adsCoverStructure e a ν w₀ ∧ ∃ ρ > 0, ∀ y ∈ ball a ρ,
        ∀ (c δ σ₁ σ₂ : ℝ) (F : ℝ → ℝ), 0 < c → c < Real.pi / 2 → 0 < σ₁ → IsCapProfile c δ σ₁ σ₂ F →
          HasSlopeLT adsCoverStructure e ν w₀ (fun x => F (dist x a)) y ∧
          ∀ η > 0, ∀ s : ℝ,
            HasSlopeLT adsCoverStructure e ν w₀ (fun x => cmax η (F (dist x a)) s) y := by
  have hns : (mk 0 0 : AdSCover 2) ∉ adsCoverStructure.sing := by simp
  obtain ⟨e, ν, w₀, hx, hchart, -⟩ := exists_isStaticChart_regular hns
  obtain ⟨ρ, hρ, hb⟩ := exists_ball_hasSlopeLT_radial_regular hchart hx hns rfl
  obtain ⟨ρ', hρ', hb'⟩ := exists_ball_subset_snd hx
  refine ⟨e, ν, w₀, _, rfl, hchart, min ρ ρ', lt_min hρ hρ', fun y hy c δ σ₁ σ₂ F h0 h1 hσ hF => ?_⟩
  have key : ∀ G : ℝ → ℝ, ContDiff ℝ 1 G → (∀ σ, |deriv G σ| < 1) → deriv G 0 = 0 →
      HasSlopeLT adsCoverStructure e ν w₀ (fun x => G (dist x (e (mk 0 0)).2)) y := by
    intro G hG hG' hG0
    by_cases hya : y = (e (mk 0 0)).2
    · rw [hya]; exact (hb G).2 hG.contDiffAt hG0
    · exact (hb G).1 y (ball_subset_ball (min_le_left _ _) hy) hya hG.contDiffAt (hG' _)
  have h2 := key F hF.contDiff hF.abs_deriv_lt (hF.deriv_zero h0 h1 hσ)
  refine ⟨h2, fun η hη s => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hb' y (ball_subset_ball (min_le_right _ _) hy)
  exact HasSlopeLT.cmax hη hz h2 (key (fun _ => s) contDiff_const (by simp) (by simp))

/-- **Instance at a singular centre**, a line point `x` of the elliptic model of cone angle `π` (a
Hausdorff particle structure), in a static chart over `SphHemiCone α` about the line of `x`: on a ball
about the apex, which contains other points, the graph of every cap profile, and its `C¹` maximum with
the flat graph `t = s`, have slope `< 1` off the apex. -/
theorem exists_radial_instance_singular :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (A : SingularKStructure (-1) M) (x : M)
      (α : ℝ) (_ : Fact (0 < α)) (e : OpenPartialHomeomorph M (ℝ × SphHemiCone α)),
      A.IsParticleStructure ∧ x ∈ A.sing ∧ x ∈ e.source ∧ e x = (0, SphHemiCone.apex) ∧
      IsStaticChart A e SphHemiCone.apex (fun p => Real.tan (SphHemiCone.rad p)) 0 ∧
      ∃ ρ > 0, (∃ y ∈ ball (SphHemiCone.apex : SphHemiCone α) ρ, y ≠ SphHemiCone.apex) ∧
        ∀ y ∈ ball (SphHemiCone.apex : SphHemiCone α) ρ, y ≠ SphHemiCone.apex →
        ∀ (c δ σ₁ σ₂ : ℝ) (F : ℝ → ℝ), IsCapProfile c δ σ₁ σ₂ F →
          HasSlopeLT A e (fun p => Real.tan (SphHemiCone.rad p)) 0
            (fun x => F (dist x SphHemiCone.apex)) y ∧
          ∀ η > 0, ∀ s : ℝ, HasSlopeLT A e (fun p => Real.tan (SphHemiCone.rad p)) 0
            (fun x => cmax η (F (dist x SphHemiCone.apex)) s) y := by
  obtain ⟨L, _, C, Δ, hA, -, N, T, x, -, ⟨-, hxs⟩, ⟨⟨⟨hT2, -, hB⟩, -⟩, -⟩, -⟩ :=
    exists_staticParticleCauchy_instance
  obtain ⟨α, hα, e, hx, hex, hchart, -, -⟩ := exists_isStaticChart_singular hB hxs
  obtain ⟨ρ, hρ, hb⟩ := exists_ball_subset_snd hx
  rw [hex] at hb
  refine ⟨N, inferInstance, hT2, _, x, α, hα, e, hB, hxs, hx, hex, hchart, ρ, hρ, ?_,
    fun y hy hya c δ σ₁ σ₂ F hF => ?_⟩
  · have hm : 0 < min (ρ / 2) 1 := lt_min (by linarith) one_pos
    let p : SphHemiConePoint α := ⟨min (ρ / 2) 1, 0, hm.le,
      (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])⟩
    have hr : dist SphHemiCone.apex (SphHemiCone.mk p) = min (ρ / 2) 1 := SphHemiCone.rad_mk p
    refine ⟨SphHemiCone.mk p, ?_, fun h => ?_⟩
    · rw [mem_ball, dist_comm, hr]; exact (min_le_left _ _).trans_lt (by linarith)
    · rw [h, dist_self] at hr; exact hm.ne hr
  · obtain ⟨z, hz, rfl⟩ := hb y hy
    have h2 := hasSlopeLT_radial_singular hchart hz hya hF.contDiff.contDiffAt (hF.abs_deriv_lt _)
    exact ⟨h2, fun η hη s => HasSlopeLT.cmax hη hz h2
      (hasSlopeLT_radial_singular hchart hz hya (G := fun _ => s) contDiffAt_const (by simp))⟩

end Instances

end GX.RadialGraph
