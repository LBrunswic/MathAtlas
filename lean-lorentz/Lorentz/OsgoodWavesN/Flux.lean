import Lorentz.QuasilinearNesting
import Lorentz.Hypersurface.Linear
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The density `√|det B| B⁻¹` of a Lorentzian form, in every dimension

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.** Linear algebra on a space `E` of finite dimension.

* `formDet B`: the determinant of the matrix of `B` in the basis `Module.finBasis ℝ E`. Another basis multiplies it by a positive constant, which does not depend on `B`, so the equation does not change.
* **`fluxOp B : (E →L[ℝ] ℝ) →L[ℝ] E`**, `β ↦ √|det B| B⁻¹ β`: the matrix `√|g| g^{ij}`, from the covectors to the vectors. In dimension 2 it is `RoughWaves.fluxForm`, up to the constant.
* `fluxOp_comp`: for the form `B(S ·, S ·)`, `α(S fluxOp(β ∘ S)) = |det S| α(fluxOp B β)`. So the equation does not depend on the chart.
* `fluxOp_neg`: `l(fluxOp l) < 0` if `l` is positive on the closed future cone. `fluxOp_pos`: `b(fluxOp b) > 0` if `b ≠ 0` is zero on a time-like vector.
* `contDiffAt_fluxOp`: `fluxOp` is of class `C¹` in `B`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodWavesN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant of the matrix of the form `B`, in the basis `Module.finBasis ℝ E`. -/
def formDet (B : E →L[ℝ] E →L[ℝ] ℝ) : ℝ := (Matrix.of fun i j ↦ B (finBasis ℝ E i) (finBasis ℝ E j)).det

/-- **`β ↦ √|det B| B⁻¹ β`**: the matrix `√|g| g^{ij}`, from the covectors to the vectors. -/
def fluxOp (B : E →L[ℝ] E →L[ℝ] ℝ) : (E →L[ℝ] ℝ) →L[ℝ] E := √|formDet B| • B.inverse

theorem formDet_eq (B : E →L[ℝ] E →L[ℝ] ℝ) : formDet B = (LinearMap.BilinForm.toMatrix (finBasis ℝ E) B.toBilinForm).det := by
  rw [formDet]; congr 1; ext i j; simp [LinearMap.BilinForm.toMatrix_apply]

theorem formDet_comp (B : E →L[ℝ] E →L[ℝ] ℝ) (S : E →L[ℝ] E) : formDet (B.bilinearComp S S) = S.det ^ 2 * formDet B := by
  have h : (B.bilinearComp S S).toBilinForm = B.toBilinForm.comp (S : E →ₗ[ℝ] E) (S : E →ₗ[ℝ] E) := rfl
  rw [formDet_eq, formDet_eq, h, LinearMap.BilinForm.toMatrix_comp (finBasis ℝ E) (finBasis ℝ E), Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix]
  change LinearMap.det _ * _ * LinearMap.det _ = LinearMap.det _ ^ 2 * _
  ring

theorem formDet_ne_zero {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) : formDet B ≠ 0 := by
  rw [formDet_eq]
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (finBasis ℝ E)).1 ?_
  refine ⟨fun v hv ↦ hB.eq_zero_of_forall hv, fun v hv ↦ hB.eq_zero_of_forall fun w ↦ (hB.symm v w).trans (hv w)⟩

theorem sqrt_formDet_pos {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) : 0 < √|formDet B| := Real.sqrt_pos.2 (abs_pos.2 (formDet_ne_zero hB))

/-- The vector of a covector. -/
theorem exists_flux {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) (β : E →L[ℝ] ℝ) : ∃ v, B v = β ∧ fluxOp B β = √|formDet B| • v := by
  obtain ⟨v, rfl⟩ := hB.isInvertible.bijective.2 β
  refine ⟨v, rfl, ?_⟩
  rw [fluxOp, smul_apply, hB.isInvertible.inverse_apply_eq.2 rfl]

theorem fluxOp_symm {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) (α β : E →L[ℝ] ℝ) : α (fluxOp B β) = β (fluxOp B α) := by
  obtain ⟨v, rfl, hv⟩ := exists_flux hB β
  obtain ⟨w, rfl, hw⟩ := exists_flux hB α
  rw [hv, hw, map_smul, map_smul, hB.symm]

/-- **The density in other coordinates.** -/
theorem fluxOp_comp {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) {S : E →L[ℝ] E} (hS : S.IsInvertible) (α β : E →L[ℝ] ℝ) :
    (α ∘L S) (fluxOp (B.bilinearComp S S) (β ∘L S)) = |S.det| * α (fluxOp B β) := by
  obtain ⟨v, rfl, hv⟩ := exists_flux hB β
  obtain ⟨w, rfl⟩ := hS.bijective.2 v
  have hinj : Function.Injective (B.bilinearComp S S) := (injective_iff_map_eq_zero _).2 fun z hz ↦ by
    have h1 : S z = 0 := hB.eq_zero_of_forall fun y ↦ by
      obtain ⟨y', rfl⟩ := hS.bijective.2 y
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L y') hz
    exact hS.bijective.1 (h1.trans (map_zero S).symm)
  have hinv : (B.bilinearComp S S).IsInvertible := by
    have hd : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
      exact Subspace.dual_finrank_eq.symm
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (B.bilinearComp S S : E →ₗ[ℝ] E →L[ℝ] ℝ) hinj hd).toContinuousLinearEquiv, by ext v w; rfl⟩
  have h2 : (B.bilinearComp S S).inverse (B (S w) ∘L S) = w := hinv.inverse_apply_eq.2 rfl
  rw [hv, fluxOp, smul_apply, h2, formDet_comp, abs_mul, abs_of_nonneg (sq_nonneg S.det), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

/-- **A covector which is positive on the closed future cone is time-like.** -/
theorem fluxOp_neg {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) {T : E} (hT : B T T < 0) {l : E →L[ℝ] ℝ} (hl : ∀ z : E, z ≠ 0 → B z z ≤ 0 → B T z < 0 → 0 < l z) : l (fluxOp B l) < 0 := by
  obtain ⟨m, rfl, hm⟩ := exists_flux hB l
  rw [hm, map_smul, smul_eq_mul]
  refine mul_neg_of_pos_of_neg (sqrt_formDet_pos hB) ?_
  have hT0 : T ≠ 0 := by rintro rfl; simp at hT
  have h1 : 0 < B m T := hl T hT0 hT.le hT
  have hpos : ∀ z, B m z = 0 → z ≠ 0 → 0 < B z z := fun z hz hz0 ↦ by
    by_contra hc
    rcases lt_trichotomy (B T z) 0 with h2 | h2 | h2
    · exact (hl z hz0 (not_lt.1 hc) h2).ne' hz
    · exact hc (hB.pos_of_orthogonal hT h2 hz0)
    · have h3 := hl (-z) (neg_ne_zero.2 hz0) (by simpa using not_lt.1 hc) (by simpa using h2)
      rw [map_neg, hz, neg_zero] at h3
      exact lt_irrefl _ h3
  by_contra hc
  rcases (not_lt.1 hc).eq_or_lt with h2 | h2
  · refine (hpos m h2.symm ?_).ne' h2.symm
    rintro rfl; simp at h1
  · set a := B m T / B m m with ha
    have h3 : B m (T - a • m) = 0 := by rw [map_sub, map_smul, smul_eq_mul, ha, div_mul_cancel₀ _ h2.ne', sub_self]
    have h4 : 0 ≤ B (T - a • m) (T - a • m) := by
      rcases eq_or_ne (T - a • m) 0 with h5 | h5
      · rw [h5]; simp
      · exact (hpos _ h3 h5).le
    have h5 : B T T = B (T - a • m) (T - a • m) + a ^ 2 * B m m := by
      have h6 : B (T - a • m) m = 0 := by rw [hB.symm]; exact h3
      have h7 : T = (T - a • m) + a • m := by abel
      conv_lhs => rw [h7]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h3, h6]
      ring
    have h6 := mul_nonneg (sq_nonneg a) h2.le
    linarith

/-- **A covector which vanishes on a time-like vector is space-like.** -/
theorem fluxOp_pos {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) {T : E} (hT : B T T < 0) {b : E →L[ℝ] ℝ} (hb : b T = 0) (hb0 : b ≠ 0) : 0 < b (fluxOp B b) := by
  obtain ⟨m, rfl, hm⟩ := exists_flux hB b
  rw [hm, map_smul, smul_eq_mul]
  refine mul_pos (sqrt_formDet_pos hB) (hB.pos_of_orthogonal hT ((hB.symm T m).trans hb) ?_)
  rintro rfl; exact hb0 (map_zero B)

theorem contDiff_formDet : ContDiff ℝ 1 (formDet : (E →L[ℝ] E →L[ℝ] ℝ) → ℝ) := by
  unfold formDet
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ (contDiff_prod fun i _ ↦ ?_)
  exact (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const

theorem contDiffAt_fluxOp {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) : ContDiffAt ℝ 1 (fluxOp : (E →L[ℝ] E →L[ℝ] ℝ) → _) B := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact (ContDiffAt.sqrt (contDiff_formDet.contDiffAt.abs (formDet_ne_zero hB)) (abs_pos.2 (formDet_ne_zero hB)).ne').smul hB.isInvertible.contDiffAt_map_inverse

theorem continuousOn_fluxOp {G : E → E →L[ℝ] E →L[ℝ] ℝ} {W : Set E} (hG : ContinuousOn G W) (hL : ∀ x ∈ W, IsLorentzForm (G x)) : ContinuousOn (fun x ↦ fluxOp (G x)) W :=
  fun x hx ↦ (contDiffAt_fluxOp (hL x hx)).continuousAt.comp_continuousWithinAt (hG x hx)

end Lorentz.OsgoodWavesN
