import Lorentz.NoUGHD.Plane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# An equation in the plane, and the map `sinh`

Programme target T-loc-quasilinear-no-ughd-closed (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
A tool for `Lorentz.NoUGHDLine`; no statement of a paper.

The plane is `ℂ`, `z = x + iy`. The equation is `g^{μν}(u) ∂_μ ∂_ν u = F(u, du)` with `g(u)(v, w) = Re (e^{-2iu} v w)` (`lineG`) and `F(u, du) = -8 du(e) du(ie)`,
`e = e^{iu}` (`lineF`). In the orthonormal frame `(e, ie)` it reads `D²u(e, e) - D²u(ie, ie) = -8 du(e) du(ie)`. `g` is `spiralG` a quarter turn further.

`lineMap (θ, s) = sinh (s + iθ)`. `lineBand δ`, `0 < δ < π/2`: the region `-π/2 < θ < h_δ(s)`, `h_δ(s)` = `π/2 + s` cut at `δ` and at `π - δ` (`lineHeight`), a
1-Lipschitz function with `h_δ(s) + h_δ(-s) = π`. On it `sinh` is injective (`injOn_lineMap`) and `cosh` is in the slit plane (`cosh_mem_slitPlane`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

/-! ### The equation -/

/-- `g(u, du)(v, w) = Re (e^{-2iu} v w)` on `ℂ = ℝ²`; `g(0, ·) = dx² - dy²`. It is `spiralG` a quarter turn further (`lineG_apply`). -/
def lineG (a : ℝ) (p : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := spiralG (a + Real.pi / 2) p

@[simp] theorem lineG_apply (a : ℝ) (p : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    lineG a p v w = (Complex.exp (-(2 * a * Complex.I)) * v * w).re := by
  rw [lineG, spiralG_apply, show -(2 * ((a + Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -(2 * a * Complex.I) - Real.pi * Complex.I by
    push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, neg_mul, neg_mul, Complex.neg_re, neg_neg]

theorem contDiff_lineG : ContDiff ℝ ∞ (fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ lineG p.1 p.2) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ Complex.exp (-(2 * ((p.1 + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ ((p.1 + Real.pi / 2 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.add contDiff_const)
    exact ((contDiff_const.mul h1).mul contDiff_const).neg.cexp
  unfold lineG spiralG
  exact ((contDiff_const (c := ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM)).clm_comp
    ((contDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)).clm_comp ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp h))).neg

/-- `lineG` is Lorentz metric valued. -/
theorem lineG_isLorentzForm (a : ℝ) (p : ℂ →L[ℝ] ℝ) : IsLorentzForm (lineG a p) := spiralG_isLorentzForm _ _

/-- The right side: `F(u, du) = -8 du(e) du(ie)`, `e = e^{iu}`; `(e, ie)` is an orthonormal frame of `g(u)`, `e` spacelike, `ie` timelike. -/
def lineF (a : ℝ) (p : ℂ →L[ℝ] ℝ) : ℝ := -8 * (p (Complex.exp (a * Complex.I)) * p (Complex.exp (a * Complex.I) * Complex.I))

theorem contDiff_lineF : ContDiff ℝ ∞ (fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ lineF p.1 p.2) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ Complex.exp ((p.1 : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  exact contDiff_const.mul ((contDiff_snd.clm_apply h1).mul (contDiff_snd.clm_apply (h1.mul contDiff_const)))

theorem lineF_zero (a : ℝ) : lineF a 0 = 0 := by simp [lineF]

/-- **The equation is subluminal for no flat Lorentzian metric `m`** (`ghd_02_19.tex:102`). -/
theorem lineG_not_subluminal {m : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hm : IsLorentzForm m) :
    ∃ (a : ℝ) (p : ℂ →L[ℝ] ℝ) (v : ℂ), v ≠ 0 ∧ lineG a p v v ≤ 0 ∧ 0 < m v v := by
  obtain ⟨a, p, v, h⟩ := spiralG_not_subluminal hm
  exact ⟨a - Real.pi / 2, p, v, by rwa [lineG, sub_add_cancel]⟩

/-- **The equation is superluminal for no flat Lorentzian metric `m`** (`:102`). -/
theorem lineG_not_superluminal {m : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hm : IsLorentzForm m) :
    ∃ (a : ℝ) (p : ℂ →L[ℝ] ℝ) (v : ℂ), v ≠ 0 ∧ m v v ≤ 0 ∧ 0 < lineG a p v v := by
  obtain ⟨a, p, v, h⟩ := spiralG_not_superluminal hm
  exact ⟨a - Real.pi / 2, p, v, by rwa [lineG, sub_add_cancel]⟩

/-- The trace of `Im (c v w)` for `g(a)` is `2 Im (c e^{2ia})`. -/
theorem formTrace_lineG (a : ℝ) (p : ℂ →L[ℝ] ℝ) (c : ℂ) {T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hT : ∀ v w, T v w = (c * v * w).im) :
    formTrace (lineG a p) T = 2 * (c * Complex.exp (2 * a * Complex.I)).im := by
  have hr : ∀ v, raise (lineG a p) T v = -Complex.I * c * Complex.exp (2 * a * Complex.I) * v := fun v ↦ by
    refine (eq_raise (lineG_isLorentzForm _ _).isInvertible fun w ↦ ?_).symm
    rw [lineG_apply, hT, show Complex.exp (-(2 * a * Complex.I)) * (-Complex.I * c * Complex.exp (2 * a * Complex.I) * v) * w =
      (Complex.exp (-(2 * a * Complex.I)) * Complex.exp (2 * a * Complex.I)) * (-Complex.I * (c * v * w)) by ring, ← Complex.exp_add]
    simp
  rw [formTrace, LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hr, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -Complex.I * c * Complex.exp (2 * a * Complex.I) * 1 = -Complex.I * (c * Complex.exp (2 * a * Complex.I)) by ring,
    show -Complex.I * c * Complex.exp (2 * a * Complex.I) * Complex.I = -(Complex.I * Complex.I) * (c * Complex.exp (2 * a * Complex.I)) by ring,
    Complex.I_mul_I]
  simp
  ring

/-- For `p = Im (c ·)`, `F(a, p) = -4 Im (c² e^{2ia})`. -/
theorem lineF_im (a : ℝ) (c : ℂ) {p : ℂ →L[ℝ] ℝ} (hp : ∀ v, p v = (c * v).im) :
    lineF a p = -4 * (c ^ 2 * Complex.exp (2 * a * Complex.I)).im := by
  rw [lineF, hp, hp, show c ^ 2 * Complex.exp (2 * a * Complex.I) = (c * Complex.exp (a * Complex.I)) * (c * Complex.exp (a * Complex.I)) by
    rw [show 2 * (a : ℂ) * Complex.I = a * Complex.I + a * Complex.I by ring, Complex.exp_add]; ring, ← mul_assoc c]
  set d := c * Complex.exp (a * Complex.I)
  simp [Complex.mul_im]
  ring

/-! ### The map -/

/-- `(θ, s) ↦ s + iθ`. -/
def lineLog (p : ℝ × ℝ) : ℂ := ⟨p.2, p.1⟩

/-- `lineLog` as a linear equivalence. -/
def lineLogL : (ℝ × ℝ) ≃L[ℝ] ℂ := LinearEquiv.toContinuousLinearEquiv
  { toFun := lineLog
    map_add' := fun p q ↦ by apply Complex.ext <;> simp [lineLog]
    map_smul' := fun c p ↦ by apply Complex.ext <;> simp [lineLog]
    invFun := fun z ↦ (z.im, z.re)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

@[simp] theorem lineLogL_apply (p : ℝ × ℝ) : lineLogL p = lineLog p := rfl

/-- `(θ, s) ↦ sinh (s + iθ)`; the line `{θ = 0}` goes to the real line. -/
def lineMap (p : ℝ × ℝ) : ℂ := Complex.sinh (lineLog p)

theorem lineMap_eq (p : ℝ × ℝ) : lineMap p = ⟨Real.sinh p.2 * Real.cos p.1, Real.cosh p.2 * Real.sin p.1⟩ := by
  have e : lineLog p = (p.2 : ℂ) + (p.1 : ℂ) * Complex.I := by apply Complex.ext <;> simp [lineLog]
  rw [lineMap, e, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

theorem cosh_lineLog (p : ℝ × ℝ) : Complex.cosh (lineLog p) = ⟨Real.cosh p.2 * Real.cos p.1, Real.sinh p.2 * Real.sin p.1⟩ := by
  have e : lineLog p = (p.2 : ℂ) + (p.1 : ℂ) * Complex.I := by apply Complex.ext <;> simp [lineLog]
  rw [e, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

theorem hasFDerivAt_lineMap (p : ℝ × ℝ) :
    HasFDerivAt lineMap ((ContinuousLinearMap.mul ℝ ℂ (Complex.cosh (lineLog p))) ∘L (lineLogL : (ℝ × ℝ) →L[ℝ] ℂ)) p := by
  have h2 : HasFDerivAt Complex.sinh (ContinuousLinearMap.mul ℝ ℂ (Complex.cosh (lineLog p))) (lineLog p) :=
    ((Complex.hasDerivAt_sinh _).hasFDerivAt.restrictScalars ℝ).congr_fderiv (by ext v; simp [mul_comm])
  exact h2.comp p (lineLogL.hasFDerivAt (x := p))

theorem contDiff_lineMap : ContDiff ℝ ∞ lineMap :=
  (Complex.contDiff_sinh (n := ∞)).restrict_scalars ℝ |>.comp (lineLogL.contDiff (n := ∞))

theorem map_nhds_lineMap {p : ℝ × ℝ} (h : Complex.cosh (lineLog p) ≠ 0) : map lineMap (𝓝 p) = 𝓝 (lineMap p) := by
  have h1 : map lineLogL (𝓝 p) = 𝓝 (lineLog p) := lineLogL.toHomeomorph.map_nhds_eq p
  have h2 : map Complex.sinh (𝓝 (lineLog p)) = 𝓝 (lineMap p) := (Complex.hasStrictDerivAt_sinh _).map_nhds_eq h
  rw [← h2, ← h1, map_map]
  rfl

/-! ### The region -/

/-- The upper edge: `π/2 + s` cut at `δ` and at `π - δ`. -/
def lineHeight (δ s : ℝ) : ℝ := max δ (min (Real.pi - δ) (Real.pi / 2 + s))

theorem continuous_lineHeight (δ : ℝ) : Continuous (lineHeight δ) := by unfold lineHeight; fun_prop

theorem lineHeight_le_add (δ s s' : ℝ) : lineHeight δ s ≤ lineHeight δ s' + |s - s'| := by
  have h0 := abs_nonneg (s - s')
  have h1 := le_abs_self (s - s')
  unfold lineHeight
  rcases max_choice δ (min (Real.pi - δ) (Real.pi / 2 + s)) with h | h
  · rw [h]; linarith [le_max_left δ (min (Real.pi - δ) (Real.pi / 2 + s'))]
  · rw [h]
    have h2 := le_max_right δ (min (Real.pi - δ) (Real.pi / 2 + s'))
    rcases min_choice (Real.pi - δ) (Real.pi / 2 + s') with h3 | h3
    · rw [h3] at h2 ⊢; linarith [min_le_left (Real.pi - δ) (Real.pi / 2 + s)]
    · rw [h3] at h2 ⊢; linarith [min_le_right (Real.pi - δ) (Real.pi / 2 + s)]

theorem le_lineHeight (δ s : ℝ) : δ ≤ lineHeight δ s := le_max_left _ _

theorem lineHeight_add_neg {δ : ℝ} (h : δ < Real.pi / 2) (s : ℝ) : lineHeight δ s + lineHeight δ (-s) = Real.pi := by
  unfold lineHeight
  rcases le_total s (-(Real.pi / 2 - δ)) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rcases le_total s (Real.pi / 2 - δ) with h2 | h2
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]; ring

theorem lineHeight_of_le {δ s : ℝ} (h : δ < Real.pi / 2) (hs : Real.pi / 2 - δ ≤ s) : lineHeight δ s = Real.pi - δ := by
  unfold lineHeight; rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The region `{-π/2 < θ < h_δ(s)}` of the `(θ, s)` plane. -/
def lineBand (δ : ℝ) : Opens (ℝ × ℝ) := ⟨{p | -(Real.pi / 2) < p.1 ∧ p.1 < lineHeight δ p.2},
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst ((continuous_lineHeight δ).comp continuous_snd))⟩

theorem mem_lineBand {δ : ℝ} {p : ℝ × ℝ} : p ∈ lineBand δ ↔ -(Real.pi / 2) < p.1 ∧ p.1 < lineHeight δ p.2 := Iff.rfl

theorem zero_mem_lineBand {δ : ℝ} (h : 0 < δ) (s : ℝ) : ((0, s) : ℝ × ℝ) ∈ lineBand δ :=
  ⟨by linarith [Real.pi_pos], h.trans_le (le_lineHeight _ _)⟩

section Region

variable {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi / 2)
include h0 h1

theorem lineHeight_lt_pi (s : ℝ) : lineHeight δ s < Real.pi := by
  linarith [lineHeight_add_neg h1 s, le_lineHeight δ (-s)]

/-- `cosh` of the region is in the slit plane. -/
theorem cosh_mem_slitPlane {p : ℝ × ℝ} (hp : p ∈ lineBand δ) : Complex.cosh (lineLog p) ∈ Complex.slitPlane := by
  have hpi := Real.pi_pos
  have h2 := lineHeight_lt_pi h0 h1 p.2
  rw [cosh_lineLog, Complex.mem_slitPlane_iff]
  rcases lt_or_ge p.1 (Real.pi / 2) with h | h
  · exact .inl (mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo ⟨hp.1, h⟩))
  · refine .inr (mul_pos (Real.sinh_pos_iff.2 ?_) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (hp.2.trans h2))).ne'
    by_contra hs
    have h3 : p.1 < lineHeight δ p.2 := hp.2
    have h4 : lineHeight δ p.2 ≤ Real.pi / 2 :=
      max_le h1.le ((min_le_right _ _).trans (by linarith))
    linarith

theorem cosh_ne_zero {p : ℝ × ℝ} (hp : p ∈ lineBand δ) : Complex.cosh (lineLog p) ≠ 0 :=
  Complex.slitPlane_ne_zero (cosh_mem_slitPlane h0 h1 hp)

/-- `lineMap` is injective on the region: `sinh ζ = sinh ζ'` asks `ζ' = ζ + 2πik` or `ζ + ζ' = (2k + 1)πi`, and `h(s) + h(-s) = π`. -/
theorem injOn_lineMap : InjOn lineMap (lineBand δ) := by
  intro p hp q hq hpq
  have hpi := Real.pi_pos
  have hp2 := lineHeight_lt_pi h0 h1 p.2
  have hq2 := lineHeight_lt_pi h0 h1 q.2
  have hp1 : -(Real.pi / 2) < p.1 ∧ p.1 < lineHeight δ p.2 := hp
  have hq1 : -(Real.pi / 2) < q.1 ∧ q.1 < lineHeight δ q.2 := hq
  have e : Complex.sin (lineLog p * Complex.I) = Complex.sin (lineLog q * Complex.I) := by
    rw [Complex.sin_mul_I, Complex.sin_mul_I]; exact congrArg (· * Complex.I) hpq
  obtain ⟨k, hk | hk⟩ := Complex.sin_eq_sin_iff.1 e
  · have a1 := congrArg Complex.re hk
    have a2 := congrArg Complex.im hk
    simp [lineLog] at a1 a2
    have b1 : (k : ℝ) < 1 := by nlinarith
    have b2 : (-1 : ℝ) < k := by nlinarith
    have b3 : k = 0 := by
      have c1 : k < 1 := by exact_mod_cast b1
      have c2 : -1 < k := by exact_mod_cast b2
      omega
    rw [b3] at a1
    simp at a1
    exact Prod.ext a1.symm a2.symm
  · have a1 := congrArg Complex.re hk
    have a2 := congrArg Complex.im hk
    simp [lineLog] at a1 a2
    have a3 := lineHeight_add_neg h1 p.2
    rw [a2] at hq1
    have b1 : (k : ℝ) < 0 := by nlinarith
    have b2 : (-1 : ℝ) < k := by nlinarith
    have c1 : k < 0 := by exact_mod_cast b1
    have c2 : -1 < k := by exact_mod_cast b2
    omega

end Region

end Quasilinear

end Lorentz
