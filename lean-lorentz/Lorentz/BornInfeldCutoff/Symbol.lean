import Lorentz.BornInfeldGHDs.Theorems

/-!
# The principal symbol of the Born–Infeld equation, cut off

Programme target T-loc-born-infeld-cutoff (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, Remark 3.58, `:738–751`.

Write `p₀ = ∂_{x⁰}Φ`, `p₁ = ∂_{x¹}Φ`.

* `biSymbol p`: the principal symbol `g̃⁻¹` printed at `:740–744`; `det_biSymbol`: its determinant, `-1 - p₁² + p₀²`; `det_biSymbol_null`: `-1 - 4 ∂_η Φ ∂_ξ Φ` (`:745`).
* `biForm_not_isLorentzForm`: there is a `dΦ` at which the metric (3.9) is not Lorentzian, so (3.40) is not manifestly hyperbolic (`:739`).
* `cutSymbol p`: the same matrix with `ψ p₀²`, `ψ p₁²`, `ψ p₀ p₁` in place of `p₀²`, `p₁²`, `p₀ p₁`, `ψ = cutWeight (p₀² - p₁²)` smooth, `0 ≤ ψ ≤ 1`, `ψ(y) = 1` for `y ≤ 1/2`, `ψ(y) = 0` for `y ≥ 3/4`. Outside
  the region `{det g̃⁻¹ ≥ -1/2} = {p₀² ≥ p₁² + 1/2}` it is `g̃⁻¹` (`cutSymbol_eq`, `det_biSymbol_ge_iff`). Its determinant is negative for every `p` (`det_cutSymbol_neg`).
* `cutG`: the metric whose inverse matrix is `cutSymbol` (`cutG_inv`). It is smooth (`contDiff_cutG`), a Lorentz form for all `dΦ` (`cutG_isLorentzForm`), subluminal (`cutG_isSubluminal`).
* `isSolution_cutG_iff`: the solutions of the changed equation are the smooth functions with `∑ cutSymbol^{μν} ∂_μ ∂_ν Φ = 0`: every solution is hyperbolic.

**Why it is Lorentzian and subluminal.** `cutG` is a positive multiple of `m + ψ dΦ ⊗ dΦ`. Its determinant is `-(1 - ψ(y) y)`, `y = p₀² - p₁²`, up to a positive factor, and `ψ(y) y < 1`. And
`m(v, v) ≤ m(v, v) + ψ (dΦ v)²`.

## Hypothesis checklist

| paper | here |
|---|---|
| `g̃⁻¹`, `c = 1` | ✓ as printed |
| the region of the change | ✓ `{det g̃⁻¹ ≥ -1/2}`; the symbol is unchanged on the rest |
| « Lorentz-metric valued for all `dΦ` », « subluminal » (`:102`) | ✓ |

## SCOPE (disclosed)

* The remark says that the symbol can be changed; `cutSymbol` is one way. The change is made where `(∂₀Φ)² - (∂₁Φ)² > 1/2`, which is inside the region of the remark.
* The coefficients depend on `dΦ` only, as those of (3.40).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear.BornInfeld

/-- The dual of the plane, `dΦ`. -/
local notation "Cov" => (ℝ × ℝ) →L[ℝ] ℝ

/-- `(∂₀Φ)² - (∂₁Φ)²`. -/
def gradSq (p : Cov) : ℝ := p (1, 0) ^ 2 - p (0, 1) ^ 2

theorem contDiff_gradSq : ContDiff ℝ ∞ gradSq :=
  ((contDiff_id.clm_apply contDiff_const).pow 2).sub ((contDiff_id.clm_apply contDiff_const).pow 2)

/-! ### The printed symbol -/

/-- **The principal symbol `g̃⁻¹`** of (3.40), as printed (`ghd_02_19.tex:740–744`). -/
def biSymbol (p : Cov) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 + p (0, 1) ^ 2), p (1, 0) * p (0, 1); p (1, 0) * p (0, 1), 1 - p (1, 0) ^ 2]

/-- **`det g̃⁻¹ = -1 - (∂₁Φ)² + (∂₀Φ)²`** (`ghd_02_19.tex:745`). -/
theorem det_biSymbol (p : Cov) : (biSymbol p).det = -1 - p (0, 1) ^ 2 + p (1, 0) ^ 2 := by
  rw [biSymbol, Matrix.det_fin_two_of]; ring

/-- **`det g̃⁻¹ = -1 - 4 ∂_η Φ ∂_ξ Φ`** (`ghd_02_19.tex:745`), `ξ = x¹ - x⁰`, `η = x¹ + x⁰`, so `∂_η = (∂₀ + ∂₁)/2`, `∂_ξ = (∂₁ - ∂₀)/2`. -/
theorem det_biSymbol_null (p : Cov) : (biSymbol p).det = -1 - 4 * p (1 / 2, 1 / 2) * p (-(1 / 2), 1 / 2) := by
  have h1 : p (1 / 2, 1 / 2) = 1 / 2 * p (1, 0) + 1 / 2 * p (0, 1) := by
    rw [show ((1 / 2, 1 / 2) : ℝ × ℝ) = (1 / 2 : ℝ) • (1, 0) + (1 / 2 : ℝ) • (0, 1) by simp, map_add, map_smul, map_smul]; rfl
  have h2 : p (-(1 / 2), 1 / 2) = -(1 / 2) * p (1, 0) + 1 / 2 * p (0, 1) := by
    rw [show ((-(1 / 2), 1 / 2) : ℝ × ℝ) = (-(1 / 2) : ℝ) • (1, 0) + (1 / 2 : ℝ) • (0, 1) by simp, map_add, map_smul, map_smul]; rfl
  rw [det_biSymbol, h1, h2]; ring

/-- « Not manifestly hyperbolic » (`ghd_02_19.tex:739`): the metric (3.9) is not Lorentzian at `dΦ = dx⁰`. -/
theorem biForm_not_isLorentzForm (a : ℝ) : ¬ IsLorentzForm (biForm 1 a (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  rw [biForm_isLorentzForm_iff one_ne_zero]; simp

/-- The region of the change, in the two forms of `ghd_02_19.tex:750`. -/
theorem det_biSymbol_ge_iff (p : Cov) : -(1 / 2) ≤ (biSymbol p).det ↔ p (0, 1) ^ 2 + 1 / 2 ≤ p (1, 0) ^ 2 := by
  rw [det_biSymbol]; constructor <;> intro h <;> linarith

/-- `g̃⁻¹` is the inverse of the metric (3.9) times `1 + (∂₁Φ)² - (∂₀Φ)²` (`ghd_02_19.tex:739`). -/
theorem biSymbol_eq (p : Cov) (hN : 1 - p (1, 0) ^ 2 + p (0, 1) ^ 2 ≠ 0) :
    biSymbol p = (1 + p (0, 1) ^ 2 - p (1, 0) ^ 2) • biInv 1 ![p (1, 0), p (0, 1)] := by
  have hN' : 1 + p (0, 1) ^ 2 - p (1, 0) ^ 2 ≠ 0 := fun h ↦ hN (by linarith)
  ext i j
  simp only [biInv, Matrix.smul_apply, Matrix.of_apply, one_add_minkInv one_ne_zero, smul_eq_mul]
  rw [show 1 - ![p (1, 0), p (0, 1)] 0 ^ 2 + ![p (1, 0), p (0, 1)] 1 ^ 2 = 1 + p (0, 1) ^ 2 - p (1, 0) ^ 2 by simp; ring]
  fin_cases i <;> fin_cases j <;> simp [biSymbol, minkInv, Fin.sum_univ_two] <;> field_simp <;> ring

/-! ### The cut-off -/

/-- `1` for `y ≤ 1/2`, `0` for `y ≥ 3/4`. -/
def cutWeight (y : ℝ) : ℝ := Real.smoothTransition (3 - 4 * y)

theorem contDiff_cutWeight : ContDiff ℝ ∞ cutWeight := Real.smoothTransition.contDiff.comp (by fun_prop)

theorem cutWeight_nonneg (y : ℝ) : 0 ≤ cutWeight y := Real.smoothTransition.nonneg _

theorem cutWeight_le_one (y : ℝ) : cutWeight y ≤ 1 := Real.smoothTransition.le_one _

theorem cutWeight_eq_one {y : ℝ} (h : y ≤ 1 / 2) : cutWeight y = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem cutWeight_eq_zero {y : ℝ} (h : 3 / 4 ≤ y) : cutWeight y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `1 - ψ(y) y > 0`. -/
theorem cutWeight_mul_lt (y : ℝ) : 0 < 1 - cutWeight y * y := by
  rcases le_or_gt (3 / 4) y with h | h
  · rw [cutWeight_eq_zero h]; norm_num
  rcases le_or_gt y 0 with h0 | h0
  · nlinarith [mul_nonneg (cutWeight_nonneg y) (neg_nonneg.2 h0)]
  · nlinarith [mul_le_mul_of_nonneg_right (cutWeight_le_one y) h0.le]

/-- The factor `1 + ψ (∂₁Φ)² - ψ (∂₀Φ)²`. -/
def cutN (p : Cov) : ℝ := 1 - cutWeight (gradSq p) * gradSq p

theorem cutN_pos (p : Cov) : 0 < cutN p := cutWeight_mul_lt _

theorem contDiff_cutN : ContDiff ℝ ∞ cutN := contDiff_const.sub ((contDiff_cutWeight.comp contDiff_gradSq).mul contDiff_gradSq)

/-- **The symbol, cut off.** -/
def cutSymbol (p : Cov) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 + cutWeight (gradSq p) * p (0, 1) ^ 2), cutWeight (gradSq p) * (p (1, 0) * p (0, 1));
    cutWeight (gradSq p) * (p (1, 0) * p (0, 1)), 1 - cutWeight (gradSq p) * p (1, 0) ^ 2]

/-- **The symbol is unchanged outside `{det g̃⁻¹ ≥ -1/2}`.** -/
theorem cutSymbol_eq {p : Cov} (h : (biSymbol p).det < -(1 / 2)) : cutSymbol p = biSymbol p := by
  have h1 : gradSq p ≤ 1 / 2 := by rw [det_biSymbol] at h; unfold gradSq; linarith
  rw [cutSymbol, biSymbol, cutWeight_eq_one h1]; simp only [one_mul]

/-- **The determinant is negative for every `dΦ`.** -/
theorem det_cutSymbol_neg (p : Cov) : (cutSymbol p).det < 0 := by
  have h : (cutSymbol p).det = -cutN p := by rw [cutSymbol, Matrix.det_fin_two_of, cutN, gradSq]; ring
  rw [h]; exact neg_neg_of_pos (cutN_pos p)

/-- `m + ψ dΦ ⊗ dΦ`. -/
def cutB (p : Cov) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := minkowskiForm ℝ + cutWeight (gradSq p) • p.smulRight p

theorem cutB_apply (p : Cov) (v w : ℝ × ℝ) : cutB p v w = -(v.1 * w.1) + v.2 * w.2 + cutWeight (gradSq p) * (p v * p w) := by
  simp [cutB]; ring

/-- **The metric `g(dΦ)` of the changed equation**: the inverse of `cutSymbol`, `(1 - ψ y)⁻¹ (m + ψ dΦ ⊗ dΦ)`, `y = (∂₀Φ)² - (∂₁Φ)²`. -/
def cutG (_ : ℝ) (p : Cov) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := (cutN p)⁻¹ • cutB p

theorem cutG_apply (a : ℝ) (p : Cov) (v w : ℝ × ℝ) : cutG a p v w = (cutN p)⁻¹ * cutB p v w := rfl

/-- **`cutG` is smooth.** -/
theorem contDiff_cutG : ContDiff ℝ ∞ (fun q : ℝ × Cov ↦ cutG q.1 q.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : Cov ↦ p.smulRight p) := contDiff_id.smulRight contDiff_id
  have h2 : ContDiff ℝ ∞ cutB := contDiff_const.add ((contDiff_cutWeight.comp contDiff_gradSq).smul h1)
  exact ((contDiff_cutN.inv fun p ↦ (cutN_pos p).ne').smul h2).comp contDiff_snd

/-- A positive multiple of a Lorentz form is one. -/
theorem _root_.Lorentz.IsLorentzForm.pos_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsLorentzForm B)
    {r : ℝ} (hr : 0 < r) : IsLorentzForm (r • B) := by
  obtain ⟨t, h1, h2⟩ := hB.signature
  exact ⟨fun v w ↦ congrArg (r * ·) (hB.symm v w), t, mul_neg_of_pos_of_neg hr h1, fun v hv hv0 ↦
    mul_pos hr (h2 v ((mul_eq_zero.1 hv).resolve_left hr.ne') hv0)⟩

/-- **`cutG` is Lorentz metric valued**: for every `dΦ`. -/
theorem cutG_isLorentzForm (a : ℝ) (p : Cov) : IsLorentzForm (cutG a p) := by
  refine IsLorentzForm.pos_smul ?_ (inv_pos.2 (cutN_pos p))
  rw [isLorentzForm_iff_det_neg fun v w ↦ by rw [cutB_apply, cutB_apply]; ring]
  have h : cutB p (1, 0) (1, 0) * cutB p (0, 1) (0, 1) - cutB p (1, 0) (0, 1) ^ 2 = -cutN p := by
    simp only [cutB_apply, cutN, gradSq]; ring
  rw [h]; exact neg_neg_of_pos (cutN_pos p)

/-- **`cutG` is subluminal** (`ghd_02_19.tex:102`). -/
theorem cutG_isSubluminal : IsSubluminal cutG := fun a p _ v _ h ↦ by
  rw [cutG_apply] at h
  have h1 : cutB p v v ≤ 0 := by
    by_contra hn; exact absurd (mul_pos (inv_pos.2 (cutN_pos p)) (not_le.1 hn)) (not_lt.2 h)
  rw [cutB_apply] at h1
  have h2 := mul_nonneg (cutWeight_nonneg (gradSq p)) (mul_self_nonneg (p v))
  simp only [minkowskiForm_apply, RCLike.inner_apply, conj_trivial]
  linarith

/-- **The inverse matrix of `cutG` is `cutSymbol`.** -/
theorem cutG_inv (a : ℝ) (p : Cov) :
    (Matrix.of fun i j ↦ cutG a p (Basis.finTwoProd ℝ i) (Basis.finTwoProd ℝ j))⁻¹ = cutSymbol p := by
  refine Matrix.inv_eq_right_inv ?_
  have hN := (cutN_pos p).ne'
  have e : cutN p = 1 - cutWeight (gradSq p) * (p (1, 0) ^ 2 - p (0, 1) ^ 2) := rfl
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, cutG_apply, cutB_apply, cutSymbol]
  generalize cutWeight (gradSq p) = ψ at e
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> rw [e] <;> ring

/-- Where the symbol is unchanged, `cutG` is (3.9) times `(1 + (∂₁Φ)² - (∂₀Φ)²)⁻¹`. -/
theorem cutG_eq {a : ℝ} {p : Cov} (h : gradSq p ≤ 1 / 2) : cutG a p = (1 - gradSq p)⁻¹ • biForm 1 a p := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  change (cutN p)⁻¹ * cutB p v w = (1 - gradSq p)⁻¹ * biForm 1 a p v w
  rw [cutN, cutB_apply, biForm_apply, cutWeight_eq_one h]; ring

/-- **The changed equation written out**: its solutions on `U` are the smooth functions with
`-(1 + ψ Φ_x²) Φ_tt + 2 ψ Φ_t Φ_x Φ_tx + (1 - ψ Φ_t²) Φ_xx = 0`, `ψ = cutWeight (Φ_t² - Φ_x²)`, `t = x⁰`, `x = x¹`. Hyperbolicity is no condition. -/
theorem isSolution_cutG_iff {U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} : IsSolution cutG (fun _ _ ↦ 0) U Φ ↔ ContDiffOn ℝ ∞ Φ U ∧
    ∀ x ∈ U, -(1 + cutWeight (gradSq (fderiv ℝ Φ x)) * fderiv ℝ Φ x (0, 1) ^ 2) * fderiv ℝ (fderiv ℝ Φ) x (1, 0) (1, 0) +
      2 * (cutWeight (gradSq (fderiv ℝ Φ x)) * (fderiv ℝ Φ x (1, 0) * fderiv ℝ Φ x (0, 1))) * fderiv ℝ (fderiv ℝ Φ) x (1, 0) (0, 1) +
      (1 - cutWeight (gradSq (fderiv ℝ Φ x)) * fderiv ℝ Φ x (1, 0) ^ 2) * fderiv ℝ (fderiv ℝ Φ) x (0, 1) (0, 1) = 0 := by
  rw [isSolution_iff_coordinates (Basis.finTwoProd ℝ)]
  refine and_congr_right fun hΦ ↦ (and_iff_right fun _ _ ↦ cutG_isLorentzForm _ _).trans (forall₂_congr fun x hx ↦ ?_)
  have hC := hΦ.contDiffAt (U.isOpen.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ Φ) x := (hC.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ Φ) x (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ Φ) x (1, 0) (0, 1) :=
    (hC.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) _ _
  have e : ∀ v w : ℝ × ℝ, fderiv ℝ (fun y ↦ fderiv ℝ Φ y w) x v = fderiv ℝ (fderiv ℝ Φ) x v w := fun v w ↦ by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [cutG_inv]
  simp only [e, Fin.sum_univ_two, cutSymbol, Basis.finTwoProd_zero, Basis.finTwoProd_one, hsymm]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Eq.congr_left ?_
  ring

end Lorentz.Quasilinear.BornInfeld
