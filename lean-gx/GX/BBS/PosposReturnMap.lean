import GX.BBS.RP1Circles

/-!
# The return map of the pospos surgery: `R_λ = P_λ S` on `ℝP¹`, its thresholds and its dynamics

Research target `T-bbs-pospos-return-map` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N55 § 3, N56 § 4), piece (b) of T-bbs-pospos-surgery: the return-map lemma behind the last
sentence of `bbsrem:pospos` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2171), in pure
`SL(2,ℝ)` acting on `ℝP¹` (`GX.RP1`). No label is marked: `bbsrem:pospos` (marked in `GX.BBS.HSModelGamma`) claims the
surgered surface, which this file does not build. 0 `sorry`, standard axioms only.

> Cut along $L$, and glue back by a parabolic isometry fixing $x$ and $y$. [...] But if the
> surgery is performed in the negative way, with a sufficiently big parabolic element, the closed
> leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new foliation $\cF_{2}$ in the
> new singular surface joins the two boundary components of the de Sitter region, which is
> therefore causal. (l.2167–2171)

## Main declarations

Data: `ζ > 0`, `z₀ > 0`, `λ ∈ ℝ`; the affine point `GX.Pospos.pt z = [z : 1]` and
`GX.Pospos.inf = [1 : 0]`; `GX.Pospos.S ζ = diag(e^{−ζ/2}, e^{ζ/2})`;
`GX.Pospos.P z₀ λ = [[1 + λz₀, −λz₀²], [λ, 1 − λz₀]]`; `GX.Pospos.R ζ z₀ λ = P S`;
`GX.Pospos.E ζ z₀ = pt '' [z₀, e^ζ z₀]`; `GX.Pospos.quad` the fixed-point quadratic `f`.

* **Fixed points.** `GX.Pospos.R_smul_pt_eq_iff` (`R • pt z = pt z ↔ f z = 0`),
  `GX.Pospos.R_smul_inf_eq_iff` (`∞` fixed iff `λ = 0`); `GX.Pospos.eq_inf_or_pt`.
* **(1) Trace and type.** `GX.Pospos.trace_R`: `tr R_λ = 2 cosh(ζ/2) − 2λz₀ sinh(ζ/2)`;
  `GX.Pospos.isHyperbolic_R_iff`: `R_λ` hyperbolic iff `λz₀ < tanh(ζ/4)` or
  `λz₀ > coth(ζ/4)` (`coth` written `(tanh ·)⁻¹`); `GX.Pospos.discrim_quad`: the discriminant of
  `f` is `(1 − e^{−ζ})² (λ²z₀² − 2λz₀ coth(ζ/2) + 1)`.
* **`f > 0` on `[z₀, e^ζ z₀]` whenever `λz₀ < coth(ζ/4)`** (`GX.Pospos.quad_pos`,
  `GX.Pospos.smul_ne_of_mem_E`): below the upper threshold no fixed point lies in `E`.
* **(2) Destruction** (`GX.Pospos.destruction`), `λz₀ > coth(ζ/4)`: `R_λ` hyperbolic, exactly two
  fixed points `pt z₁`, `pt z₂` with `z₀ < z₁ < e^{ζ/2} z₀ < z₂ < e^ζ z₀`, and every `w ∉ E` has
  `n ≥ 1` with `R_λ^n • w ∈ E` and `m ≥ 1` with `(R_λ⁻¹)^m • w ∈ E`. The dynamics is read in the
  coordinate `φ = ℓ_{z₁}/ℓ_{z₂}` (`GX.Pospos.phi`), multiplied by `k = κ₁/κ₂` under `R_λ`
  (`GX.Pospos.phi_R_smul`), `κ₁κ₂ = 1` (`GX.Pospos.kappa_mul_kappa`), `|k| ≠ 1`.
* **(3) Survival** (`GX.Pospos.survival`), `λz₀ < tanh(ζ/4)` (every `λ ≤ 0` included): `R_λ`
  hyperbolic, exactly two fixed points, both outside `E`.
* **Instances** `ζ = z₀ = 1`: `GX.Pospos.posposReturn_five_instance` (`λ = 5 > coth(1/4)`: the two
  fixed points in `(1, e)`, the orbit of `∞` enters `E` both ways) and
  `GX.Pospos.posposReturn_neg_one_instance` (`λ = −1`: both fixed points outside `E`).

## Hypothesis checklist

| N56 § 4 / roadmap | here |
|---|---|
| `ζ > 0`, `z₀ > 0` | ✓ carried (`hζ`, `hz₀`); (1)'s trace formula and type hold for every `z₀` |
| `λz₀ > coth(ζ/4)` (destruction) | ✓ carried |
| `λz₀ < tanh(ζ/4)` (survival) | ✓ carried; « no fixed point in `E` » holds under the weaker `λz₀ < coth(ζ/4)` (⚠ weakened) |
| « `R^{−m}` » | read `(R_λ⁻¹)^m` |

## SCOPE (disclosed)

* **(a) Not here.** The surgered surface, the foliation `𝓕₂`, its leaves and the reading of the
  return map on it (T-bbs-pospos-regular, the assembly of T-bbs-pospos-surgery).
* **(b) The sign.** `λ` here is the opposite of that of the surgery `GX.PosposGlue.parab`
  (`GX.BBS.HSPosposLeafReturn`, SCOPE (b)), for which the printed « negative way » (l.2169) is `λ < 0`
  (DEC-388 (h)): here it is `λ > 0`.
* **(c) Nothing printed is asserted or refuted**: every claim of N56 § 4 is proved as stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.RP1Circles` only (no `Causal.*`, DEC-33).
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups

namespace GX

namespace Pospos

/-! ## 1. The affine coordinate, `S`, `P_λ`, `R_λ`, `E` -/

/-- The point of `ℝP¹` of affine coordinate `z`: the line of `(z, 1)`. -/
def pt (z : ℝ) : RP1 := RP1.mk ((z : ℂ) + Complex.I)

/-- The point `∞ = [1 : 0]` of `ℝP¹`. -/
def inf : RP1 := RP1.mk 1

/-- `S = diag(e^{−ζ/2}, e^{ζ/2})`, acting by `z ↦ e^{−ζ} z`. -/
def S (ζ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp (-(ζ / 2)), 0; 0, Real.exp (ζ / 2)], by
    simp [Matrix.det_fin_two, ← Real.exp_add]⟩

/-- The parabolic `P_λ = [[1 + λz₀, −λz₀²], [λ, 1 − λz₀]]`, fixing `z₀`, acting by
`w ↦ w + λ` in `w = 1/(z − z₀)`. -/
def P (z₀ l : ℝ) : SL(2, ℝ) :=
  ⟨!![1 + l * z₀, -(l * z₀ ^ 2); l, 1 - l * z₀], by
    simp [Matrix.det_fin_two]; ring⟩

/-- The return map `R_λ = P_λ S`. -/
def R (ζ z₀ l : ℝ) : SL(2, ℝ) := P z₀ l * S ζ

/-- `E`, the image in `ℝP¹` of `[z₀, e^ζ z₀]`. -/
def E (ζ z₀ : ℝ) : Set RP1 := pt '' Icc z₀ (Real.exp ζ * z₀)

/-- The fixed-point quadratic
`f(z) = λe^{−ζ} z² + ((1 − e^{−ζ}) − λz₀(1 + e^{−ζ})) z + λz₀²`. -/
def quad (ζ z₀ l z : ℝ) : ℝ :=
  l * Real.exp (-ζ) * z ^ 2 + ((1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ))) * z +
    l * z₀ ^ 2

/-! ## 2. Points of `ℝP¹` in the affine coordinate -/

/-- Two nonzero vectors give the same point of `ℝP¹` iff their cross product vanishes. -/
theorem mk_eq_mk_iff_cross {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    RP1.mk v = RP1.mk w ↔ v.re * w.im = v.im * w.re := by
  rw [RP1.mk_eq_mk_iff hv hw]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.mul_re, sub_zero]
    ring
  · intro h
    by_cases hre : v.re = 0
    · have him : v.im ≠ 0 := fun h' => hv (Complex.ext hre h')
      have hwre : w.re = 0 := by
        rw [hre, zero_mul] at h
        exact (mul_eq_zero.1 h.symm).resolve_left him
      refine ⟨w.im / v.im, Complex.ext ?_ ?_⟩
      · simp [hre, hwre]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        field_simp
    · refine ⟨w.re / v.re, Complex.ext ?_ ?_⟩
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        field_simp
        linarith

theorem pt_vec_ne_zero (z : ℝ) : ((z : ℂ) + Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

theorem pt_injective : Function.Injective pt := by
  intro z z' h
  rw [pt, pt, mk_eq_mk_iff_cross (pt_vec_ne_zero z) (pt_vec_ne_zero z')] at h
  simpa using h

theorem pt_ne_inf (z : ℝ) : pt z ≠ inf := by
  rw [pt, inf, Ne, mk_eq_mk_iff_cross (pt_vec_ne_zero z) one_ne_zero]
  simp

/-- Every point of `ℝP¹` is `∞` or has an affine coordinate. -/
theorem eq_inf_or_pt (w : RP1) : w = inf ∨ ∃ z, w = pt z := by
  rw [← RP1.mk_rep w]
  have hv := RP1.rep_ne_zero w
  set v := RP1.rep w
  by_cases him : v.im = 0
  · left
    rw [inf, mk_eq_mk_iff_cross hv one_ne_zero]
    simp [him]
  · right
    refine ⟨v.re / v.im, ?_⟩
    rw [pt, mk_eq_mk_iff_cross hv (pt_vec_ne_zero _)]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.I_im, zero_add, mul_one]
    field_simp

theorem pt_mem_E_iff {ζ z₀ z : ℝ} : pt z ∈ E ζ z₀ ↔ z ∈ Icc z₀ (Real.exp ζ * z₀) :=
  pt_injective.mem_set_image

theorem inf_notMem_E (ζ z₀ : ℝ) : inf ∉ E ζ z₀ := by
  rintro ⟨z, -, hz⟩
  exact pt_ne_inf z hz

/-! ## 3. The matrix of `R_λ` -/

theorem R_coe (ζ z₀ l : ℝ) : ((R ζ z₀ l : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![(1 + l * z₀) * Real.exp (-(ζ / 2)), -(l * z₀ ^ 2) * Real.exp (ζ / 2);
      l * Real.exp (-(ζ / 2)), (1 - l * z₀) * Real.exp (ζ / 2)] := by
  simp only [R, P, S, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_fin_two]
  simp

theorem slLin_R (ζ z₀ l : ℝ) (v : ℂ) : slLin (R ζ z₀ l) v =
    ⟨(1 + l * z₀) * Real.exp (-(ζ / 2)) * v.re - l * z₀ ^ 2 * Real.exp (ζ / 2) * v.im,
      l * Real.exp (-(ζ / 2)) * v.re + (1 - l * z₀) * Real.exp (ζ / 2) * v.im⟩ := by
  rw [slLin_apply, R_coe]
  apply Complex.ext
  · simp; ring
  · simp

/-- `e^{−ζ/2} e^{ζ/2} = 1`. -/
theorem exp_half_mul (ζ : ℝ) : Real.exp (-(ζ / 2)) * Real.exp (ζ / 2) = 1 := by
  rw [← Real.exp_add]; simp

theorem exp_neg_eq_sq (ζ : ℝ) : Real.exp (-ζ) = Real.exp (-(ζ / 2)) ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

theorem exp_eq_sq (ζ : ℝ) : Real.exp ζ = Real.exp (ζ / 2) ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

/-- `f(z) = (1 − e^{−ζ}) z + λ (z − z₀)(e^{−ζ} z − z₀)`. -/
theorem quad_eq (ζ z₀ l z : ℝ) :
    quad ζ z₀ l z = (1 - Real.exp (-ζ)) * z + l * (z - z₀) * (Real.exp (-ζ) * z - z₀) := by
  rw [quad]; ring

/-! ## 4. Fixed points -/

/-- **The finite fixed points of `R_λ` are the roots of `f`.** -/
theorem R_smul_pt_eq_iff (ζ z₀ l z : ℝ) : R ζ z₀ l • pt z = pt z ↔ quad ζ z₀ l z = 0 := by
  rw [pt, RP1.sl_smul_mk _ (pt_vec_ne_zero z),
    mk_eq_mk_iff_cross (slLin_ne_zero _ (pt_vec_ne_zero z)) (pt_vec_ne_zero z), slLin_R, quad]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
    Complex.ofReal_im, Complex.I_im, zero_add, mul_one]
  have hAB := exp_half_mul ζ
  have ha := exp_neg_eq_sq ζ
  have hA : 0 < Real.exp (-(ζ / 2)) := Real.exp_pos _
  set A := Real.exp (-(ζ / 2))
  set B := Real.exp (ζ / 2)
  set a := Real.exp (-ζ)
  constructor
  · intro h
    linear_combination (-A) * h + (l * z ^ 2 - (1 + l * z₀) * z) * ha
      - ((1 - l * z₀) * z + l * z₀ ^ 2) * hAB
  · intro h
    have : A * ((1 + l * z₀) * A * z - l * z₀ ^ 2 * B -
        z * (l * A * z + (1 - l * z₀) * B)) = 0 := by
      linear_combination (-1 : ℝ) * h + (l * z ^ 2 - (1 + l * z₀) * z) * ha
        - ((1 - l * z₀) * z + l * z₀ ^ 2) * hAB
    have := (mul_eq_zero.1 this).resolve_left hA.ne'
    linarith

/-- `∞` is fixed by `R_λ` iff `λ = 0`. -/
theorem R_smul_inf_eq_iff (ζ z₀ l : ℝ) : R ζ z₀ l • inf = inf ↔ l = 0 := by
  rw [inf, RP1.sl_smul_mk _ one_ne_zero,
    mk_eq_mk_iff_cross (slLin_ne_zero _ one_ne_zero) one_ne_zero, slLin_R]
  simp [(Real.exp_pos (-(ζ / 2))).ne']

/-! ## 5. The trace and the type of `R_λ` -/

/-- **(1) `tr R_λ = 2 cosh(ζ/2) − 2λz₀ sinh(ζ/2)`.** -/
theorem trace_R (ζ z₀ l : ℝ) : Matrix.trace ((R ζ z₀ l : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    2 * Real.cosh (ζ / 2) - 2 * (l * z₀) * Real.sinh (ζ / 2) := by
  rw [R_coe, Matrix.trace_fin_two, Real.cosh_eq, Real.sinh_eq]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- `tanh(ζ/4) = (1 − e^{−ζ/2})/(1 + e^{−ζ/2})`. -/
theorem tanh_quarter (ζ : ℝ) :
    Real.tanh (ζ / 4) = (1 - Real.exp (-(ζ / 2))) / (1 + Real.exp (-(ζ / 2))) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (-(ζ / 2)) = Real.exp (-(ζ / 4)) * Real.exp (-(ζ / 4)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (ζ / 4) * Real.exp (-(ζ / 4)) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-(ζ / 4))
  have hq := Real.exp_pos (ζ / 4)
  rw [h1]
  rw [div_div_div_cancel_right₀ (two_ne_zero)]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * Real.exp (-(ζ / 4))) * h2

theorem coth_quarter (ζ : ℝ) :
    (Real.tanh (ζ / 4))⁻¹ = (1 + Real.exp (-(ζ / 2))) / (1 - Real.exp (-(ζ / 2))) := by
  rw [tanh_quarter, inv_div]

theorem trace_R_eq (ζ z₀ l : ℝ) :
    Matrix.trace ((R ζ z₀ l : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 + l * z₀) * Real.exp (-(ζ / 2)) + (1 - l * z₀) * Real.exp (ζ / 2) := by
  rw [R_coe, Matrix.trace_fin_two]
  simp

theorem exp_neg_half_lt_one {ζ : ℝ} (hζ : 0 < ζ) : Real.exp (-(ζ / 2)) < 1 :=
  Real.exp_lt_one_iff.2 (by linarith)

/-- **(1) `R_λ` is hyperbolic iff `λz₀ < tanh(ζ/4)` or `λz₀ > coth(ζ/4)`.** -/
theorem isHyperbolic_R_iff {ζ : ℝ} (hζ : 0 < ζ) (z₀ l : ℝ) :
    PSL2.IsHyperbolic (pslMk (R ζ z₀ l)) ↔
      l * z₀ < Real.tanh (ζ / 4) ∨ (Real.tanh (ζ / 4))⁻¹ < l * z₀ := by
  rw [PSL2.IsHyperbolic, PSL2.trSq_mk, trace_R_eq, coth_quarter, tanh_quarter]
  have hAB := exp_half_mul ζ
  have hA : 0 < Real.exp (-(ζ / 2)) := Real.exp_pos _
  have hA1 := exp_neg_half_lt_one hζ
  set A := Real.exp (-(ζ / 2))
  set B := Real.exp (ζ / 2)
  set μ := l * z₀
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + A), div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - A)]
  set t := (1 + μ) * A + (1 - μ) * B with ht
  have e1 : A * (t - 2) = (1 - A) * ((1 - A) - μ * (1 + A)) := by
    rw [ht]; linear_combination (1 - μ) * hAB
  have e2 : A * (t + 2) = (1 + A) * ((1 + A) - μ * (1 - A)) := by
    rw [ht]; linear_combination (1 - μ) * hAB
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h1 : A * (t - 2) ≤ 0 := by
      rw [e1]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 0 ≤ A * (t + 2) := by
      rw [e2]; exact mul_nonneg (by linarith) (by linarith)
    have : t ≤ 2 := by nlinarith
    have : -2 ≤ t := by nlinarith
    nlinarith
  · rintro (h | h)
    · have : 0 < A * (t - 2) := by rw [e1]; exact mul_pos (by linarith) (by linarith)
      have : 2 < t := by nlinarith
      nlinarith
    · have : A * (t + 2) < 0 := by
        rw [e2]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have : t < -2 := by nlinarith
      nlinarith

/-- The discriminant of `f` (N56 § 4):
`(1 − e^{−ζ})² (λ²z₀² − 2λz₀ coth(ζ/2) + 1)`. -/
theorem discrim_quad {ζ : ℝ} (hζ : ζ ≠ 0) (z₀ l : ℝ) :
    discrim (l * Real.exp (-ζ)) ((1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ)))
        (l * z₀ ^ 2) =
      (1 - Real.exp (-ζ)) ^ 2 *
        ((l * z₀) ^ 2 - 2 * (l * z₀) * (Real.cosh (ζ / 2) / Real.sinh (ζ / 2)) + 1) := by
  have hs : Real.sinh (ζ / 2) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; intro h; apply hζ; linarith
  have hc : Real.cosh (ζ / 2) / Real.sinh (ζ / 2) =
      (1 + Real.exp (-ζ)) / (1 - Real.exp (-ζ)) := by
    have hAB := exp_half_mul ζ
    have ha := exp_neg_eq_sq ζ
    have hA : 0 < Real.exp (-(ζ / 2)) := Real.exp_pos _
    have hd : Real.exp (ζ / 2) - Real.exp (-(ζ / 2)) ≠ 0 := by
      intro h; apply hs; rw [Real.sinh_eq, h, zero_div]
    have hd' : 1 - Real.exp (-ζ) ≠ 0 := by
      intro h; apply hd
      have : Real.exp (-(ζ / 2)) * (Real.exp (ζ / 2) - Real.exp (-(ζ / 2))) = 0 := by
        linear_combination hAB + h + ha
      exact (mul_eq_zero.1 this).resolve_left hA.ne'
    rw [Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ two_ne_zero,
      div_eq_div_iff hd hd']
    linear_combination (-2 * Real.exp (ζ / 2)) * ha - 2 * Real.exp (-(ζ / 2)) * hAB
  have hd' : 1 - Real.exp (-ζ) ≠ 0 := by
    intro h
    have : Real.exp (-ζ) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hζ (by simpa using Real.exp_injective this)
  rw [hc, discrim]
  field_simp
  ring

/-- The discriminant of `f`, factored: `(1 − e^{−ζ}) X₁ X₂` with
`X₁ = (1 + q) λz₀ − (1 − q)`, `X₂ = (1 − q) λz₀ − (1 + q)`, `q = e^{−ζ/2}`. -/
theorem discrim_quad_eq_mul (ζ z₀ l : ℝ) :
    discrim (l * Real.exp (-ζ)) ((1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ)))
        (l * z₀ ^ 2) =
      (1 - Real.exp (-(ζ / 2)) ^ 2) *
        (((1 + Real.exp (-(ζ / 2))) * (l * z₀) - (1 - Real.exp (-(ζ / 2)))) *
          ((1 - Real.exp (-(ζ / 2))) * (l * z₀) - (1 + Real.exp (-(ζ / 2))))) := by
  rw [discrim, exp_neg_eq_sq]; ring

/-! ## 6. The quadratic on `E` -/

/-- **`f > 0` on `[z₀, e^ζ z₀]` as soon as `λz₀ < coth(ζ/4)`**: then no fixed point of `R_λ`
lies in `E`. -/
theorem quad_pos {ζ z₀ l z : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀)
    (hl : l * z₀ < (Real.tanh (ζ / 4))⁻¹) (hz : z ∈ Icc z₀ (Real.exp ζ * z₀)) :
    0 < quad ζ z₀ l z := by
  rw [coth_quarter] at hl
  rw [quad_eq, exp_neg_eq_sq]
  rw [exp_eq_sq] at hz
  have hAB := exp_half_mul ζ
  have hA : 0 < Real.exp (-(ζ / 2)) := Real.exp_pos _
  have hA1 := exp_neg_half_lt_one hζ
  set A := Real.exp (-(ζ / 2))
  set B := Real.exp (ζ / 2)
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < 1 - A)] at hl
  obtain ⟨h1, h2⟩ := hz
  have h3 : A ^ 2 * z ≤ z₀ := by
    have e : A ^ 2 * (B ^ 2 * z₀) = z₀ := by linear_combination (A * B + 1) * z₀ * hAB
    nlinarith [sq_nonneg A]
  have hzpos : 0 < z := by linarith
  have h4 : 0 < (1 - A ^ 2) * z := mul_pos (by nlinarith) hzpos
  rcases le_or_gt l 0 with hl0 | hl0
  · have : 0 ≤ l * (z - z₀) * (A ^ 2 * z - z₀) :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hl0 (by linarith))
        (by linarith)
    linarith
  · have key : (z - z₀) * (z₀ - A ^ 2 * z) ≤ (1 - A) ^ 2 * z₀ * z := by
      nlinarith [sq_nonneg (A * z - z₀)]
    have h5 := mul_le_mul_of_nonneg_left key hl0.le
    have h6 : l * z₀ * (1 - A) * ((1 - A) * z) < (1 + A) * ((1 - A) * z) :=
      mul_lt_mul_of_pos_right hl (mul_pos (by linarith) hzpos)
    nlinarith

theorem smul_ne_of_mem_E {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀)
    (hl : l * z₀ < (Real.tanh (ζ / 4))⁻¹) {w : RP1} (hw : w ∈ E ζ z₀) : R ζ z₀ l • w ≠ w := by
  obtain ⟨z, hz, rfl⟩ := hw
  rw [Ne, R_smul_pt_eq_iff]
  exact (quad_pos hζ hz₀ hl hz).ne'

/-- Three roots of `f` (with `λ ≠ 0`), two of them distinct: the third is one of them. -/
theorem eq_or_eq_of_quad_eq_zero {ζ z₀ l z₁ z₂ z : ℝ} (hl : l ≠ 0) (h12 : z₁ ≠ z₂)
    (h₁ : quad ζ z₀ l z₁ = 0) (h₂ : quad ζ z₀ l z₂ = 0) (h : quad ζ z₀ l z = 0) :
    z = z₁ ∨ z = z₂ := by
  by_contra hc
  push Not at hc
  rw [quad] at h₁ h₂ h
  have ha0 : l * Real.exp (-ζ) ≠ 0 := mul_ne_zero hl (Real.exp_pos _).ne'
  set a := Real.exp (-ζ)
  have e1 : l * a * (z + z₁) + ((1 - a) - l * z₀ * (1 + a)) = 0 := by
    have : (z - z₁) * (l * a * (z + z₁) + ((1 - a) - l * z₀ * (1 + a))) = 0 := by
      linear_combination h - h₁
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc.1)
  have e2 : l * a * (z₂ + z₁) + ((1 - a) - l * z₀ * (1 + a)) = 0 := by
    have : (z₂ - z₁) * (l * a * (z₂ + z₁) + ((1 - a) - l * z₀ * (1 + a))) = 0 := by
      linear_combination h₂ - h₁
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h12.symm)
  have : l * a * (z - z₂) = 0 := by linear_combination e1 - e2
  exact hc.2 (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha0))

/-! ## 7. A coordinate in which `R_λ` is linear -/

/-- The linear form `(x, y) ↦ x − r y`, vanishing on the line of `(r, 1)`. -/
def ell (r : ℝ) (v : ℂ) : ℝ := v.re - r * v.im

theorem ell_ofReal_mul (r c : ℝ) (v : ℂ) : ell r ((c : ℂ) * v) = c * ell r v := by
  simp only [ell, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero]
  ring

/-- The projective coordinate `φ = ℓ_{r₁} / ℓ_{r₂}` on `ℝP¹` (`(z − r₁)/(z − r₂)` at `pt z`). -/
def phi (r₁ r₂ : ℝ) (w : RP1) : ℝ := ell r₁ (RP1.rep w) / ell r₂ (RP1.rep w)

theorem phi_mk (r₁ r₂ : ℝ) {v : ℂ} (hv : v ≠ 0) :
    phi r₁ r₂ (RP1.mk v) = ell r₁ v / ell r₂ v := by
  obtain ⟨c, hc, h⟩ := RP1.exists_rep_mk hv
  rw [phi, h, ell_ofReal_mul, ell_ofReal_mul, mul_div_mul_left _ _ hc]

/-- The eigenvalue `κ_r = e^{−ζ/2}(1 + λz₀ − λr)` of `R_λ` on the eigenline of a root `r`. -/
def kappa (ζ z₀ l r : ℝ) : ℝ := Real.exp (-(ζ / 2)) * (1 + l * z₀ - l * r)

/-- At a root `r` of `f`, `ℓ_r ∘ R_λ = κ_r ℓ_r`. -/
theorem ell_slLin_R {ζ z₀ l r : ℝ} (hr : quad ζ z₀ l r = 0) (v : ℂ) :
    ell r (slLin (R ζ z₀ l) v) = kappa ζ z₀ l r * ell r v := by
  rw [slLin_R, ell, ell, kappa]
  rw [quad] at hr
  have hAB := exp_half_mul ζ
  have ha := exp_neg_eq_sq ζ
  set A := Real.exp (-(ζ / 2))
  set B := Real.exp (ζ / 2)
  set a := Real.exp (-ζ)
  dsimp only
  linear_combination (-v.im * B) * hr + (-v.im * r * (1 + l * z₀ - l * r) * A) * hAB +
    (-v.im * r * (1 + l * z₀ - l * r) * B) * ha

theorem phi_R_smul {ζ z₀ l r₁ r₂ : ℝ} (h₁ : quad ζ z₀ l r₁ = 0) (h₂ : quad ζ z₀ l r₂ = 0)
    (w : RP1) :
    phi r₁ r₂ (R ζ z₀ l • w) = kappa ζ z₀ l r₁ / kappa ζ z₀ l r₂ * phi r₁ r₂ w := by
  conv_lhs => rw [← RP1.mk_rep w]
  rw [RP1.sl_smul_mk _ (RP1.rep_ne_zero w), phi_mk _ _ (slLin_ne_zero _ (RP1.rep_ne_zero w)),
    ell_slLin_R h₁, ell_slLin_R h₂, mul_div_mul_comm, phi]

theorem phi_R_pow_smul {ζ z₀ l r₁ r₂ : ℝ} (h₁ : quad ζ z₀ l r₁ = 0) (h₂ : quad ζ z₀ l r₂ = 0)
    (n : ℕ) (w : RP1) :
    phi r₁ r₂ ((R ζ z₀ l ^ n) • w) =
      (kappa ζ z₀ l r₁ / kappa ζ z₀ l r₂) ^ n * phi r₁ r₂ w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, ih, phi_R_smul h₁ h₂, pow_succ]; ring

theorem phi_R_inv_smul {ζ z₀ l r₁ r₂ : ℝ} (h₁ : quad ζ z₀ l r₁ = 0) (h₂ : quad ζ z₀ l r₂ = 0)
    (hk : kappa ζ z₀ l r₁ / kappa ζ z₀ l r₂ ≠ 0) (w : RP1) :
    phi r₁ r₂ ((R ζ z₀ l)⁻¹ • w) = (kappa ζ z₀ l r₁ / kappa ζ z₀ l r₂)⁻¹ * phi r₁ r₂ w := by
  have := phi_R_smul h₁ h₂ ((R ζ z₀ l)⁻¹ • w)
  rw [smul_inv_smul] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

theorem phi_R_inv_pow_smul {ζ z₀ l r₁ r₂ : ℝ} (h₁ : quad ζ z₀ l r₁ = 0)
    (h₂ : quad ζ z₀ l r₂ = 0) (hk : kappa ζ z₀ l r₁ / kappa ζ z₀ l r₂ ≠ 0) (n : ℕ) (w : RP1) :
    phi r₁ r₂ (((R ζ z₀ l)⁻¹ ^ n) • w) =
      (kappa ζ z₀ l r₁ / kappa ζ z₀ l r₂)⁻¹ ^ n * phi r₁ r₂ w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, ih, phi_R_inv_smul h₁ h₂ hk, pow_succ]; ring

/-- `κ_{z₁} κ_{z₂} = det R_λ = 1` for two distinct roots. -/
theorem kappa_mul_kappa {ζ z₀ l z₁ z₂ : ℝ} (h12 : z₁ ≠ z₂) (h₁ : quad ζ z₀ l z₁ = 0)
    (h₂ : quad ζ z₀ l z₂ = 0) : kappa ζ z₀ l z₁ * kappa ζ z₀ l z₂ = 1 := by
  rw [quad] at h₁ h₂
  have hsub : z₁ - z₂ ≠ 0 := sub_ne_zero.2 h12
  have ha := exp_neg_eq_sq ζ
  set a := Real.exp (-ζ)
  have hs : l * a * (z₁ + z₂) + ((1 - a) - l * z₀ * (1 + a)) = 0 := by
    have : (z₁ - z₂) * (l * a * (z₁ + z₂) + ((1 - a) - l * z₀ * (1 + a))) = 0 := by
      linear_combination h₁ - h₂
    exact (mul_eq_zero.1 this).resolve_left hsub
  have hp : l * a * z₁ * z₂ - l * z₀ ^ 2 = 0 := by
    have : (z₁ - z₂) * (l * a * z₁ * z₂ - l * z₀ ^ 2) = 0 := by
      linear_combination z₂ * h₁ - z₁ * h₂
    exact (mul_eq_zero.1 this).resolve_left hsub
  rw [kappa, kappa]
  linear_combination (-(1 + l * z₀)) * hs + l * hp -
    ((1 + l * z₀ - l * z₁) * (1 + l * z₀ - l * z₂)) * ha

/-- Outside `E`, `φ` takes its values in `(α, β)`, `α = φ(z₀) > 0`, `β = φ(e^ζ z₀)`. -/
theorem phi_mem_Ioo_of_notMem_E {ζ z₀ z₁ z₂ : ℝ} (h₀₁ : z₀ < z₁) (h₁₂ : z₁ < z₂)
    (h₂ : z₂ < Real.exp ζ * z₀) {w : RP1} (hw : w ∉ E ζ z₀) :
    phi z₁ z₂ w ∈
      Ioo ((z₀ - z₁) / (z₀ - z₂)) ((Real.exp ζ * z₀ - z₁) / (Real.exp ζ * z₀ - z₂)) := by
  have hα1 : (z₀ - z₁) / (z₀ - z₂) < 1 := (div_lt_one_of_neg (by linarith)).2 (by linarith)
  have hβ1 : 1 < (Real.exp ζ * z₀ - z₁) / (Real.exp ζ * z₀ - z₂) :=
    (one_lt_div (by linarith)).2 (by linarith)
  rcases eq_inf_or_pt w with rfl | ⟨z, rfl⟩
  · rw [inf, phi_mk _ _ one_ne_zero]
    simp only [ell, Complex.one_re, Complex.one_im, mul_zero, sub_zero, div_one]
    exact ⟨hα1, hβ1⟩
  · rw [pt_mem_E_iff, mem_Icc, not_and_or, not_le, not_le] at hw
    rw [pt, phi_mk _ _ (pt_vec_ne_zero z)]
    simp only [ell, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.I_im, zero_add, mul_one]
    rcases hw with hz | hz
    · refine ⟨?_, ((div_lt_one_of_neg (by linarith)).2 (by linarith)).trans hβ1⟩
      have e1 : (z₀ - z₁) / (z₀ - z₂) = (z₁ - z₀) / (z₂ - z₀) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      have e2 : (z - z₁) / (z - z₂) = (z₁ - z) / (z₂ - z) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [e1, e2, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_pos (sub_pos.2 h₁₂) (sub_pos.2 hz)]
    · refine ⟨hα1.trans ((one_lt_div (by linarith)).2 (by linarith)), ?_⟩
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_pos (sub_pos.2 h₁₂) (sub_pos.2 hz)]

/-- A point of `(α, β)`, `α > 0`, leaves `(α, β)` under some positive power of a multiplier
`k` with `|k| ≠ 1`. -/
theorem exists_pow_mul_notMem_Ioo {k x α β : ℝ} (hα : 0 < α) (hk : |k| ≠ 1) (hx : x ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ k ^ n * x ∉ Ioo α β := by
  have hxp : 0 < |x| := abs_pos.2 hx
  rcases lt_or_gt_of_ne hk with hk | hk
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg k) hk
    have hpos : 0 < α / |x| := div_pos hα hxp
    obtain ⟨n, hn, hn1⟩ :=
      ((ht.eventually (Iio_mem_nhds hpos)).and (eventually_ge_atTop 1)).exists
    refine ⟨n, hn1, fun h => ?_⟩
    have h1 : |k ^ n * x| < α := by
      rw [abs_mul, abs_pow]
      rwa [lt_div_iff₀ hxp] at hn
    have := le_abs_self (k ^ n * x)
    linarith [h.1]
  · have ht := tendsto_pow_atTop_atTop_of_one_lt hk
    obtain ⟨n, hn, hn1⟩ :=
      ((ht.eventually (eventually_ge_atTop (β / |x|))).and (eventually_ge_atTop 1)).exists
    refine ⟨n, hn1, fun h => ?_⟩
    have h1 : β ≤ |k ^ n * x| := by
      rw [abs_mul, abs_pow]
      rwa [div_le_iff₀ hxp] at hn
    have hpos : 0 < k ^ n * x := by linarith [h.1]
    rw [abs_of_pos hpos] at h1
    linarith [h.2]


/-! ## 8. Destruction -/

/-- **(2) Destruction.** For `λz₀ > coth(ζ/4)`: `R_λ` is hyperbolic; it has exactly two fixed
points on `ℝP¹`, of affine coordinates `z₁ < e^{ζ/2} z₀ < z₂` in `(z₀, e^ζ z₀)`; and every point
outside `E` enters `E` under a positive power of `R_λ` and under a positive power of `R_λ⁻¹`. -/
theorem destruction {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀)
    (hl : (Real.tanh (ζ / 4))⁻¹ < l * z₀) :
    PSL2.IsHyperbolic (pslMk (R ζ z₀ l)) ∧
    ∃ z₁ z₂ : ℝ, z₀ < z₁ ∧ z₁ < Real.exp (ζ / 2) * z₀ ∧ Real.exp (ζ / 2) * z₀ < z₂ ∧
      z₂ < Real.exp ζ * z₀ ∧
      (∀ w : RP1, R ζ z₀ l • w = w ↔ w = pt z₁ ∨ w = pt z₂) ∧
      ∀ w ∉ E ζ z₀, (∃ n : ℕ, 1 ≤ n ∧ (R ζ z₀ l ^ n) • w ∈ E ζ z₀) ∧
        ∃ m : ℕ, 1 ≤ m ∧ ((R ζ z₀ l)⁻¹ ^ m) • w ∈ E ζ z₀ := by
  refine ⟨(isHyperbolic_R_iff hζ z₀ l).2 (Or.inr hl), ?_⟩
  have hAB := exp_half_mul ζ
  have hA : 0 < Real.exp (-(ζ / 2)) := Real.exp_pos _
  have hA1 := exp_neg_half_lt_one hζ
  have hB1 : 1 < Real.exp (ζ / 2) := Real.one_lt_exp_iff.2 (by linarith)
  have ha1 : Real.exp (-ζ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have haZ : Real.exp (-ζ) * (Real.exp ζ * z₀) = z₀ := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have hZ : Real.exp ζ * z₀ = Real.exp (ζ / 2) * (Real.exp (ζ / 2) * z₀) := by
    rw [exp_eq_sq]; ring
  rw [coth_quarter, div_lt_iff₀ (by linarith)] at hl
  set A := Real.exp (-(ζ / 2))
  set B := Real.exp (ζ / 2)
  have hμ : 1 < l * z₀ := by nlinarith
  have hl0 : 0 < l := by
    by_contra h
    push Not at h
    nlinarith
  set m := B * z₀ with hm
  have hm0 : z₀ < m := by rw [hm]; nlinarith
  have hmZ : m < Real.exp ζ * z₀ := by rw [hZ]; nlinarith
  -- the values of `f` at `z₀`, `m`, `e^ζ z₀`
  have f0 : 0 < quad ζ z₀ l z₀ := by
    rw [quad_eq, sub_self, mul_zero, zero_mul, add_zero]
    exact mul_pos (by linarith) hz₀
  have fZ : 0 < quad ζ z₀ l (Real.exp ζ * z₀) := by
    rw [quad_eq, haZ, sub_self, mul_zero, add_zero]
    exact mul_pos (by linarith) (by linarith)
  have fm : quad ζ z₀ l m < 0 := by
    have e : A * quad ζ z₀ l m = z₀ * (1 - A) * ((1 + A) - l * z₀ * (1 - A)) := by
      rw [quad_eq, exp_neg_eq_sq, hm]
      linear_combination ((1 - A ^ 2) * z₀ + l * z₀ ^ 2 * (A * A * B - (1 - A + A ^ 2))) * hAB
    have : A * quad ζ z₀ l m < 0 := by
      rw [e]; exact mul_neg_of_pos_of_neg (mul_pos hz₀ (by linarith)) (by linarith)
    nlinarith
  have hcont : Continuous fun z => quad ζ z₀ l z := by
    unfold quad; fun_prop
  obtain ⟨z₁, ⟨hz₁a, hz₁b⟩, hz₁⟩ :=
    intermediate_value_Ioo' hm0.le hcont.continuousOn (show (0 : ℝ) ∈ _ from ⟨fm, f0⟩)
  obtain ⟨z₂, ⟨hz₂a, hz₂b⟩, hz₂⟩ :=
    intermediate_value_Ioo hmZ.le hcont.continuousOn (show (0 : ℝ) ∈ _ from ⟨fm, fZ⟩)
  have h12 : z₁ < z₂ := hz₁b.trans hz₂a
  refine ⟨z₁, z₂, hz₁a, hz₁b, hz₂a, hz₂b, fun w => ?_, ?_⟩
  · rcases eq_inf_or_pt w with rfl | ⟨z, rfl⟩
    · rw [R_smul_inf_eq_iff]
      simp only [hl0.ne', false_iff, not_or]
      exact ⟨(pt_ne_inf z₁).symm, (pt_ne_inf z₂).symm⟩
    · rw [R_smul_pt_eq_iff, pt_injective.eq_iff, pt_injective.eq_iff]
      constructor
      · exact eq_or_eq_of_quad_eq_zero hl0.ne' h12.ne hz₁ hz₂
      · rintro (rfl | rfl) <;> assumption
  -- the dynamics, in the coordinate `φ = (z − z₁)/(z − z₂)`
  have hkk := kappa_mul_kappa h12.ne hz₁ hz₂
  have hκ2 : kappa ζ z₀ l z₂ ≠ 0 := by
    intro h; rw [h, mul_zero] at hkk; exact zero_ne_one hkk
  have hk0 : kappa ζ z₀ l z₁ / kappa ζ z₀ l z₂ ≠ 0 :=
    div_ne_zero (left_ne_zero_of_mul_eq_one hkk) hκ2
  have hk1 : |kappa ζ z₀ l z₁ / kappa ζ z₀ l z₂| ≠ 1 := by
    intro h
    rcases (abs_eq zero_le_one).1 h with h | h
    · rw [div_eq_one_iff_eq hκ2] at h
      have e : A * l * (z₂ - z₁) = 0 := by
        simp only [kappa] at h; linear_combination h
      exact (mul_pos (mul_pos hA hl0) (by linarith)).ne' e
    · rw [div_eq_iff hκ2] at h
      rw [h] at hkk
      nlinarith [mul_self_nonneg (kappa ζ z₀ l z₂)]
  have hk1' : |(kappa ζ z₀ l z₁ / kappa ζ z₀ l z₂)⁻¹| ≠ 1 := by
    rw [abs_inv, Ne, inv_eq_one]; exact hk1
  have hα : 0 < (z₀ - z₁) / (z₀ - z₂) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  intro w hw
  have hx := phi_mem_Ioo_of_notMem_E hz₁a h12 hz₂b hw
  have hx0 : phi z₁ z₂ w ≠ 0 := (hα.trans hx.1).ne'
  constructor
  · obtain ⟨n, hn, hnI⟩ := exists_pow_mul_notMem_Ioo
      (β := (Real.exp ζ * z₀ - z₁) / (Real.exp ζ * z₀ - z₂)) hα hk1 hx0
    refine ⟨n, hn, by_contra fun h => hnI ?_⟩
    have := phi_mem_Ioo_of_notMem_E hz₁a h12 hz₂b h
    rwa [phi_R_pow_smul hz₁ hz₂] at this
  · obtain ⟨n, hn, hnI⟩ := exists_pow_mul_notMem_Ioo
      (β := (Real.exp ζ * z₀ - z₁) / (Real.exp ζ * z₀ - z₂)) hα hk1' hx0
    refine ⟨n, hn, by_contra fun h => hnI ?_⟩
    have := phi_mem_Ioo_of_notMem_E hz₁a h12 hz₂b h
    rwa [phi_R_inv_pow_smul hz₁ hz₂ hk0] at this

/-! ## 9. Survival -/

/-- **(3) Survival.** For `λz₀ < tanh(ζ/4)` (every `λ ≤ 0` included): `R_λ` is hyperbolic and
has exactly two fixed points on `ℝP¹`, both outside `E`. -/
theorem survival {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀) (hl : l * z₀ < Real.tanh (ζ / 4)) :
    PSL2.IsHyperbolic (pslMk (R ζ z₀ l)) ∧
    ∃ w₁ w₂ : RP1, w₁ ≠ w₂ ∧ (∀ w : RP1, R ζ z₀ l • w = w ↔ w = w₁ ∨ w = w₂) ∧
      w₁ ∉ E ζ z₀ ∧ w₂ ∉ E ζ z₀ := by
  refine ⟨(isHyperbolic_R_iff hζ z₀ l).2 (Or.inl hl), ?_⟩
  have hD := discrim_quad_eq_mul ζ z₀ l
  have hA : 0 < Real.exp (-(ζ / 2)) := Real.exp_pos _
  have hA1 := exp_neg_half_lt_one hζ
  have ha1 : Real.exp (-ζ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hcoth : l * z₀ < (Real.tanh (ζ / 4))⁻¹ := by
    rw [tanh_quarter, lt_div_iff₀ (by linarith)] at hl
    rw [coth_quarter, lt_div_iff₀ (by linarith)]
    nlinarith
  have hnot : ∀ w : RP1, R ζ z₀ l • w = w → w ∉ E ζ z₀ := fun w hw hE =>
    smul_ne_of_mem_E hζ hz₀ hcoth hE hw
  by_cases hl0 : l = 0
  · subst hl0
    have hfix : ∀ w : RP1, R ζ z₀ 0 • w = w ↔ w = pt 0 ∨ w = inf := by
      intro w
      rcases eq_inf_or_pt w with rfl | ⟨z, rfl⟩
      · simp [R_smul_inf_eq_iff]
      · rw [R_smul_pt_eq_iff, pt_injective.eq_iff]
        simp only [pt_ne_inf, or_false]
        rw [quad]
        constructor
        · intro h
          have : (1 - Real.exp (-ζ)) * z = 0 := by linear_combination h
          exact (mul_eq_zero.1 this).resolve_left (by linarith)
        · rintro rfl; ring
    exact ⟨pt 0, inf, pt_ne_inf 0, hfix, hnot _ ((hfix _).2 (Or.inl rfl)),
      hnot _ ((hfix _).2 (Or.inr rfl))⟩
  · rw [tanh_quarter, lt_div_iff₀ (by linarith)] at hl
    have hla : l * Real.exp (-ζ) ≠ 0 := mul_ne_zero hl0 (Real.exp_pos _).ne'
    have hDpos : 0 < discrim (l * Real.exp (-ζ))
        ((1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ))) (l * z₀ ^ 2) := by
      rw [hD]
      refine mul_pos (by nlinarith) (mul_pos_of_neg_of_neg (by linarith) ?_)
      nlinarith
    set D := discrim (l * Real.exp (-ζ))
        ((1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ))) (l * z₀ ^ 2)
    set b := (1 - Real.exp (-ζ)) - l * z₀ * (1 + Real.exp (-ζ))
    have hs : D = √D * √D := (Real.mul_self_sqrt hDpos.le).symm
    have hs0 : 0 < √D := Real.sqrt_pos.2 hDpos
    have hq : ∀ z, quad ζ z₀ l z = l * Real.exp (-ζ) * (z * z) + b * z + l * z₀ ^ 2 := by
      intro z; rw [quad]; ring
    have hfix : ∀ w : RP1, R ζ z₀ l • w = w ↔
        w = pt ((-b + √D) / (2 * (l * Real.exp (-ζ)))) ∨
          w = pt ((-b - √D) / (2 * (l * Real.exp (-ζ)))) := by
      intro w
      rcases eq_inf_or_pt w with rfl | ⟨z, rfl⟩
      · rw [R_smul_inf_eq_iff]
        simp only [hl0, false_iff, not_or]
        exact ⟨(pt_ne_inf _).symm, (pt_ne_inf _).symm⟩
      · rw [R_smul_pt_eq_iff, pt_injective.eq_iff, pt_injective.eq_iff, hq]
        exact quadratic_eq_zero_iff hla hs z
    refine ⟨_, _, ?_, hfix, hnot _ ((hfix _).2 (Or.inl rfl)), hnot _ ((hfix _).2 (Or.inr rfl))⟩
    rw [Ne, pt_injective.eq_iff, div_left_inj' (mul_ne_zero two_ne_zero hla)]
    intro h
    linarith

/-! ## 10. The instances `ζ = z₀ = 1`, `λ = 5` and `λ = −1` -/

/-- `coth(1/4) < 5`: `e^{1/2} > 3/2`, so `q = e^{−1/2} < 2/3` and `(1 + q)/(1 − q) < 5`. -/
theorem coth_quarter_one_lt_five : (Real.tanh (1 / 4))⁻¹ < 5 * 1 := by
  have h := coth_quarter 1
  rw [show (1 : ℝ) / 4 = 1 / 4 from rfl] at h
  rw [h]
  have hAB := exp_half_mul 1
  have hB : 1 / 2 + 1 < Real.exp (1 / 2) := Real.add_one_lt_exp (by norm_num)
  have hA : 0 < Real.exp (-(1 / 2)) := Real.exp_pos _
  have hA23 : Real.exp (-(1 / 2)) < 2 / 3 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- `−1 < tanh(1/4)`. -/
theorem neg_one_lt_tanh_quarter_one : -1 * 1 < Real.tanh (1 / 4) := by
  rw [tanh_quarter]
  have hA : 0 < Real.exp (-(1 / 2)) := Real.exp_pos _
  have hA1 := exp_neg_half_lt_one (ζ := 1) one_pos
  have : 0 < (1 - Real.exp (-(1 / 2))) / (1 + Real.exp (-(1 / 2))) :=
    div_pos (by linarith) (by linarith)
  linarith

/-- **The instance `ζ = z₀ = 1`, `λ = 5`** (`5 > coth(1/4) ≈ 4.08`): `R_5` is hyperbolic, its two
fixed points have affine coordinates in `(1, e)`, and the orbit of `∞` enters `E = [1, e]` both
forwards and backwards. (N56 § 4 computes the roots `1.328` and `2.046`.) -/
theorem posposReturn_five_instance :
    PSL2.IsHyperbolic (pslMk (R 1 1 5)) ∧
    ∃ z₁ z₂ : ℝ, 1 < z₁ ∧ z₁ < z₂ ∧ z₂ < Real.exp 1 ∧
      (∀ w : RP1, R 1 1 5 • w = w ↔ w = pt z₁ ∨ w = pt z₂) ∧
      (∃ n : ℕ, 1 ≤ n ∧ (R 1 1 5 ^ n) • inf ∈ E 1 1) ∧
      ∃ m : ℕ, 1 ≤ m ∧ ((R 1 1 5)⁻¹ ^ m) • inf ∈ E 1 1 := by
  obtain ⟨hhyp, z₁, z₂, h1, h2, h3, h4, hfix, hdyn⟩ :=
    destruction one_pos one_pos coth_quarter_one_lt_five
  rw [mul_one] at h4
  exact ⟨hhyp, z₁, z₂, h1, h2.trans h3, h4, hfix, hdyn inf (inf_notMem_E 1 1)⟩

/-- **The instance `ζ = z₀ = 1`, `λ = −1`**: `R_{−1}` is hyperbolic and its two fixed points lie
outside `E`. -/
theorem posposReturn_neg_one_instance :
    PSL2.IsHyperbolic (pslMk (R 1 1 (-1))) ∧
    ∃ w₁ w₂ : RP1, w₁ ≠ w₂ ∧ (∀ w : RP1, R 1 1 (-1) • w = w ↔ w = w₁ ∨ w = w₂) ∧
      w₁ ∉ E 1 1 ∧ w₂ ∉ E 1 1 :=
  survival one_pos one_pos neg_one_lt_tanh_quarter_one

end Pospos

end GX
