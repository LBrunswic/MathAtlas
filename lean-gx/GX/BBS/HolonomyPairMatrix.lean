import GX.BBS.AdSGeneralGeodesic
import GX.BBS.AdSLocTrans
import GX.BBS.PSL2NormalForms

/-!
# `ℝ^{2,2}` as the `2 × 2` matrices: the action of `SL(2, ℝ) × SL(2, ℝ)` in `G₋₁`, the null vector of a pair of points of `ℝP¹`, attracting points in `PSL(2, ℝ)`

Target `T-bbs-s7-pp-holonomy` (`roadmap/roadmap.toml`, kind `research`; `papers/bbs/NOTES-3+1.md` N74 § 1), first of two
files; the second is `GX.BBS.HolonomyPair`. Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.3189–3206. No ledger label is
marked. 0 `sorry`, standard axioms only.

> The pair $(h_l,h_r):\pi_1(S)\rightarrow PSL(2,\mathbb R)\times PSL(2,\mathbb R)$ induces an isometric action of
> $\pi_1(S)$ on $AdS_3$. (l.3190–3194)

## Main declarations

* **Points of `ℝP¹`** as vectors of `ℝ²`: `GX.planeDet`, the cyclic order `GX.cyclicDet`, the action `GX.slVec`.
  `GX.IsAttractingVec g ξ`: `ξ` spans the attracting fixed point `x⁺(g)`; it exists for a hyperbolic `g`
  (`GX.exists_isAttracting`), is unique (`GX.IsAttractingVec.exists_smul`), and an eigenvector of a hyperbolic element is its
  attracting point or that of its inverse (`GX.isAttracting_or_of_eigen`).
* **The matrices**: `GX.kMat : ℝ^{2,2} ≃ M₂(ℝ)`, `F₋₁ = det` (`GX.det_kMat`); `GX.adsLR A B = (x ↦ A x B⁻¹)` is in `G₋₁`
  (**`GX.adsLR_mem_kGroup`**, `GX.adsLRHom`), the time orientation by a formula of its own:
  **`GX.kTime_nonneg_iff`**, a causal tangent vector `v` at `p` is future iff `det(p z, v z) ≥ 0` for every `z ∈ ℝ²`.
  `diag(e^{ζ/2}, e^{−ζ/2})` on both sides is `γ_ζ = adsBTZGamma ζ` (`GX.adsLR_slDiag`).
* **The null vectors**: `GX.kNull ξ η`, the matrix of image `ξ` and kernel `η`;
  `B₋₁(λ(ξ, η), λ(ξ', η')) = ½ det(ξ, ξ') det(η, η')` (`GX.kPolar_kNull`), `GX.adsLR_kNull`, `GX.exists_eq_kNull`.

## SCOPE (disclosed)

* Algebra only. That `G₋₁ = SL(2, ℝ) × SL(2, ℝ) / ±1` is not claimed: one inclusion is proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups Matrix

namespace GX

/-! ## 1. Vectors of the plane, the cyclic order of three lines, attracting lines -/

/-- `det(ξ, η)`, for two vectors of `ℝ²`. -/
def planeDet (ξ η : Fin 2 → ℝ) : ℝ := ξ 0 * η 1 - ξ 1 * η 0

/-- **The cyclic order of three points of `ℝP¹`**, given by `ξ`, `η`, `ζ` in `ℝ²`:
`det(ξ, η) det(η, ζ) det(ζ, ξ)`. Its sign does not change when a vector is multiplied by a non-zero number. It is
`0` iff two of the three points are equal, and otherwise it says which of the two cyclic orders they are in. -/
def cyclicDet (ξ η ζ : Fin 2 → ℝ) : ℝ := planeDet ξ η * planeDet η ζ * planeDet ζ ξ

/-- `A ξ`. -/
def slVec (A : SL(2, ℝ)) (ξ : Fin 2 → ℝ) : Fin 2 → ℝ := (A : Matrix (Fin 2) (Fin 2) ℝ).mulVec ξ

theorem slVec_zero_eq (A : SL(2, ℝ)) (ξ : Fin 2 → ℝ) :
    slVec A ξ 0 = (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * ξ 0 + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * ξ 1 := by
  simp [slVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem slVec_one_eq (A : SL(2, ℝ)) (ξ : Fin 2 → ℝ) :
    slVec A ξ 1 = (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * ξ 0 + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * ξ 1 := by
  simp [slVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem slVec_mul (A B : SL(2, ℝ)) (ξ : Fin 2 → ℝ) : slVec (A * B) ξ = slVec A (slVec B ξ) := by
  rw [slVec, slVec, slVec, Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]

@[simp] theorem slVec_one (ξ : Fin 2 → ℝ) : slVec 1 ξ = ξ := by simp [slVec]

theorem slVec_neg (A : SL(2, ℝ)) (ξ : Fin 2 → ℝ) : slVec (-A) ξ = -slVec A ξ := by
  simp [slVec, Matrix.neg_mulVec]

theorem slVec_smul (A : SL(2, ℝ)) (r : ℝ) (ξ : Fin 2 → ℝ) : slVec A (r • ξ) = r • slVec A ξ := by
  simp [slVec, Matrix.mulVec_smul]

theorem slVec_inv_slVec (A : SL(2, ℝ)) (ξ : Fin 2 → ℝ) : slVec A⁻¹ (slVec A ξ) = ξ := by
  rw [← slVec_mul, inv_mul_cancel, slVec_one]

theorem slVec_slVec_inv (A : SL(2, ℝ)) (ξ : Fin 2 → ℝ) : slVec A (slVec A⁻¹ ξ) = ξ := by
  rw [← slVec_mul, mul_inv_cancel, slVec_one]

theorem slVec_ne_zero (A : SL(2, ℝ)) {ξ : Fin 2 → ℝ} (h : ξ ≠ 0) : slVec A ξ ≠ 0 := fun h0 => h <| by
  rw [← slVec_inv_slVec A ξ, h0]; simp [slVec]

theorem sl_det_entries (A : SL(2, ℝ)) : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
    (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact A.2

theorem planeDet_slVec (A : SL(2, ℝ)) (ξ η : Fin 2 → ℝ) :
    planeDet (slVec A ξ) (slVec A η) = planeDet ξ η := by
  simp only [planeDet, slVec_zero_eq, slVec_one_eq]
  linear_combination (ξ 0 * η 1 - ξ 1 * η 0) * sl_det_entries A

theorem cyclicDet_slVec (A : SL(2, ℝ)) (ξ η ζ : Fin 2 → ℝ) :
    cyclicDet (slVec A ξ) (slVec A η) (slVec A ζ) = cyclicDet ξ η ζ := by
  simp only [cyclicDet, planeDet_slVec]

@[simp] theorem planeDet_self (ξ : Fin 2 → ℝ) : planeDet ξ ξ = 0 := by simp only [planeDet]; ring

theorem planeDet_swap (ξ η : Fin 2 → ℝ) : planeDet η ξ = -planeDet ξ η := by simp only [planeDet]; ring

theorem planeDet_smul_left (r : ℝ) (ξ η : Fin 2 → ℝ) : planeDet (r • ξ) η = r * planeDet ξ η := by
  simp only [planeDet, Pi.smul_apply, smul_eq_mul]; ring

theorem planeDet_smul_right (r : ℝ) (ξ η : Fin 2 → ℝ) : planeDet ξ (r • η) = r * planeDet ξ η := by
  simp only [planeDet, Pi.smul_apply, smul_eq_mul]; ring

/-- The relation of Ptolemy. -/
theorem planeDet_ptolemy (a b c d : Fin 2 → ℝ) : planeDet a c * planeDet b d =
    planeDet a b * planeDet c d + planeDet b c * planeDet a d := by
  simp only [planeDet]; ring

/-- Two vectors with `det(ξ, η) = 0` are proportional. -/
theorem exists_eq_smul_of_planeDet_eq_zero {ξ η : Fin 2 → ℝ} (hξ : ξ ≠ 0) (h : planeDet ξ η = 0) :
    ∃ r : ℝ, η = r • ξ := by
  simp only [planeDet] at h
  by_cases h0 : ξ 0 = 0
  · have h1 : ξ 1 ≠ 0 := fun h1 => hξ (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨η 1 / ξ 1, ?_⟩
    have : η 0 = 0 := by
      rw [h0] at h; have : ξ 1 * η 0 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left h1
    ext i; fin_cases i
    · simp [h0, this]
    · simp [h1]
  · refine ⟨η 0 / ξ 0, ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp; linarith

/-- A vector in a basis. -/
theorem planeDet_smul_eq (p q ξ : Fin 2 → ℝ) :
    planeDet p q • ξ = planeDet ξ q • p + planeDet p ξ • q := by
  ext i; fin_cases i <;> simp [planeDet] <;> ring

/-- Two lifts of one element of `PSL(2, ℝ)` are equal or opposite. -/
theorem eq_or_eq_neg_of_pslMk_eq {A B : SL(2, ℝ)} (h : pslMk A = pslMk B) : B = A ∨ B = -A := by
  obtain ⟨r, hr, hr'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (pslMk_eq_pslMk_iff.1 h)
  have hr2 : r ^ 2 = 1 := by simpa using hr
  have hB : (B : Matrix (Fin 2) (Fin 2) ℝ) = r • (A : Matrix (Fin 2) (Fin 2) ℝ) := by
    have : B = A * (A⁻¹ * B) := by group
    rw [this, Matrix.SpecialLinearGroup.coe_mul, ← hr']
    ext i j
    simp [Matrix.scalar_apply, mul_comm]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.1 (hr2.trans (one_pow 2).symm)) with rfl | rfl
  · left; ext i j; rw [hB]; simp
  · right; ext i j; rw [hB]; simp

/-- **`ξ ≠ 0` spans the attracting fixed point `x⁺(g)` in `ℝP¹` of the hyperbolic `g ∈ PSL(2, ℝ)`**: for a
lift of `g` it is an eigenvector of an eigenvalue `> 1`. -/
def IsAttractingVec (g : PSL(2, ℝ)) (ξ : Fin 2 → ℝ) : Prop :=
  ξ ≠ 0 ∧ ∃ (A : SL(2, ℝ)) (l : ℝ), pslMk A = g ∧ 1 < l ∧ slVec A ξ = l • ξ

theorem IsAttractingVec.smul {g : PSL(2, ℝ)} {ξ : Fin 2 → ℝ} (h : IsAttractingVec g ξ) {r : ℝ} (hr : r ≠ 0) :
    IsAttractingVec g (r • ξ) := by
  obtain ⟨h0, A, l, hA, hl, he⟩ := h
  exact ⟨smul_ne_zero hr h0, A, l, hA, hl, by rw [slVec_smul, he, smul_comm]⟩

/-- The eigenvalues of two independent eigenvectors have product `1`. -/
theorem eigen_mul_eq_one {A : SL(2, ℝ)} {ξ η : Fin 2 → ℝ} {l m : ℝ} (hξ : slVec A ξ = l • ξ)
    (hη : slVec A η = m • η) (h : planeDet ξ η ≠ 0) : l * m = 1 := by
  have := planeDet_slVec A ξ η
  rw [hξ, hη, planeDet_smul_left, planeDet_smul_right] at this
  have : (l * m - 1) * planeDet ξ η = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_right h]

/-- The attracting point is unique. -/
theorem IsAttractingVec.planeDet_eq_zero {g : PSL(2, ℝ)} {ξ η : Fin 2 → ℝ} (h : IsAttractingVec g ξ)
    (h' : IsAttractingVec g η) : planeDet ξ η = 0 := by
  obtain ⟨-, A, l, hA, hl, he⟩ := h
  obtain ⟨-, B, m, hB, hm, he'⟩ := h'
  by_contra h
  rcases eq_or_eq_neg_of_pslMk_eq (hA.trans hB.symm) with rfl | rfl
  · nlinarith [eigen_mul_eq_one he he' h]
  · have : slVec A η = (-m) • η := by
      rw [slVec_neg] at he'; rw [neg_smul, ← he', neg_neg]
    nlinarith [eigen_mul_eq_one he this h]

theorem IsAttractingVec.exists_smul {g : PSL(2, ℝ)} {ξ η : Fin 2 → ℝ} (h : IsAttractingVec g ξ)
    (h' : IsAttractingVec g η) : ∃ r : ℝ, r ≠ 0 ∧ η = r • ξ := by
  obtain ⟨r, hr⟩ := exists_eq_smul_of_planeDet_eq_zero h.1 (h.planeDet_eq_zero h')
  exact ⟨r, fun h0 => h'.1 (by rw [hr, h0, zero_smul]), hr⟩

theorem IsAttractingVec.conj {g : PSL(2, ℝ)} {ξ : Fin 2 → ℝ} (h : IsAttractingVec g ξ) (P : SL(2, ℝ)) :
    IsAttractingVec (pslMk P * g * (pslMk P)⁻¹) (slVec P ξ) := by
  obtain ⟨h0, A, l, rfl, hl, he⟩ := h
  refine ⟨slVec_ne_zero P h0, P * A * P⁻¹, l, pslMk_conj P A, hl, ?_⟩
  rw [slVec_mul, slVec_mul, slVec_inv_slVec, he, slVec_smul]

/-- The two fixed points of `g` are distinct. -/
theorem IsAttractingVec.planeDet_ne_zero {g : PSL(2, ℝ)} {ξ η : Fin 2 → ℝ} (h : IsAttractingVec g ξ)
    (h' : IsAttractingVec g⁻¹ η) : planeDet ξ η ≠ 0 := by
  obtain ⟨h0, A, l, hA, hl, he⟩ := h
  obtain ⟨h0', B, m, hB, hm, he'⟩ := h'
  intro h
  obtain ⟨r, rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h0 h
  have hr : r ≠ 0 := fun h => h0' (by rw [h, zero_smul])
  have hB' : pslMk A⁻¹ = pslMk B := by rw [hB, ← hA]; rfl
  have he2 : slVec B ξ = m • ξ := by
    rw [slVec_smul, smul_comm] at he'; exact smul_right_injective _ hr he'
  have h3 : slVec A⁻¹ ξ = l⁻¹ • ξ := by
    rw [eq_inv_smul_iff₀ (by positivity), ← slVec_smul, ← he, slVec_inv_slVec]
  have h4 : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
  have h5 : 0 < l⁻¹ := by positivity
  rcases eq_or_eq_neg_of_pslMk_eq hB' with h | h
  · rw [h, h3] at he2
    have := smul_left_injective ℝ h0 he2; linarith
  · rw [h, slVec_neg, h3, ← neg_smul] at he2
    have := smul_left_injective ℝ h0 he2; linarith

theorem sl_cayley (A : SL(2, ℝ)) (ξ : Fin 2 → ℝ) : slVec A (slVec A ξ) =
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) • slVec A ξ - ξ := by
  have := sl_det_entries A
  ext i; fin_cases i
  · simp only [Fin.zero_eta, slVec_zero_eq, slVec_one_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.trace_fin_two]
    linear_combination (-ξ 0) * this
  · simp only [Fin.mk_one, slVec_zero_eq, slVec_one_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.trace_fin_two]
    linear_combination (-ξ 1) * this

/-- An eigenvector of a hyperbolic element is its attracting point or that of its inverse. -/
theorem isAttracting_or_of_eigen {A : SL(2, ℝ)} (hA : PSL2.IsHyperbolic (pslMk A)) {ξ : Fin 2 → ℝ} {l : ℝ}
    (hξ : ξ ≠ 0) (h : slVec A ξ = l • ξ) : IsAttractingVec (pslMk A) ξ ∨ IsAttractingVec (pslMk A)⁻¹ ξ := by
  have hc := sl_cayley A ξ
  rw [h, slVec_smul, h, smul_smul, smul_smul] at hc
  have hl : l * l = Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) * l - 1 := by
    have : (l * l - Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) * l + 1) • ξ = 0 := by
      rw [add_smul, sub_smul, hc, one_smul]; abel
    linarith [(smul_eq_zero.1 this).resolve_right hξ]
  have ht : 4 < Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := hA
  set t := Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)
  have hl0 : l ≠ 0 := by rintro rfl; linarith
  have hinv : slVec A⁻¹ ξ = l⁻¹ • ξ := by
    rw [eq_inv_smul_iff₀ hl0, ← slVec_smul, ← h, slVec_inv_slVec]
  have hneg : ∀ B : SL(2, ℝ), slVec (-B) ξ = -slVec B ξ := fun B => slVec_neg B ξ
  have ht' : t * l = l ^ 2 + 1 := by linarith
  have hsq : l ^ 2 ≠ 1 := fun h1 => by
    have : t ^ 2 * l ^ 2 = 4 := by rw [← mul_pow, ht', h1]; norm_num
    rw [h1] at this; linarith
  rcases lt_or_gt_of_ne hsq with h1 | h1
  · right
    have h2 : 1 < |l⁻¹| := by
      rw [abs_inv]; exact (one_lt_inv₀ (abs_pos.2 hl0)).2 (by rw [← sq_lt_one_iff_abs_lt_one]; exact h1)
    rcases lt_abs.1 h2 with h2 | h2
    · exact ⟨hξ, A⁻¹, _, rfl, h2, hinv⟩
    · exact ⟨hξ, -A⁻¹, _, pslMk_neg _, h2, by rw [hneg, hinv, neg_smul]⟩
  · left
    have h2 : 1 < |l| := by rw [← one_lt_sq_iff_one_lt_abs]; exact h1
    rcases lt_abs.1 h2 with h2 | h2
    · exact ⟨hξ, A, _, rfl, h2, h⟩
    · exact ⟨hξ, -A, _, pslMk_neg _, h2, by rw [hneg, h, neg_smul]⟩

theorem slVec_slDiag_zero (l : ℝˣ) : slVec (slDiag l) ![1, 0] = (l : ℝ) • ![1, 0] := by
  ext i; fin_cases i <;> simp [slVec_zero_eq, slVec_one_eq, slDiag]

theorem exists_isAttracting {g : PSL(2, ℝ)} (hg : PSL2.IsHyperbolic g) : ∃ ξ, IsAttractingVec g ξ := by
  obtain ⟨l, hl, -, c, rfl⟩ := hg.exists_conj_slDiag
  obtain ⟨P, rfl⟩ := pslMk_surjective c
  exact ⟨_, IsAttractingVec.conj ⟨by simp, slDiag l, l, rfl, hl, slVec_slDiag_zero l⟩ P⟩

theorem isHyperbolic_inv {g : PSL(2, ℝ)} (hg : PSL2.IsHyperbolic g) : PSL2.IsHyperbolic g⁻¹ := by
  obtain ⟨A, rfl⟩ := pslMk_surjective g
  change 4 < Matrix.trace ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ^ 2
  rw [sl_trace_inv]; exact hg

/-- The translation length: `tr² = (l + l⁻¹)²` for the eigenvalue `l > 1`. -/
theorem trSq_eq_of_eigen {A : SL(2, ℝ)} {ξ : Fin 2 → ℝ} {l : ℝ} (hξ : ξ ≠ 0) (hl : l ≠ 0)
    (h : slVec A ξ = l • ξ) : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) = l + l⁻¹ := by
  have hc := sl_cayley A ξ
  rw [h, slVec_smul, h, smul_smul, smul_smul] at hc
  have h1 : l * l = Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) * l - 1 := by
    have : (l * l - Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) * l + 1) • ξ = 0 := by
      rw [add_smul, sub_smul, hc, one_smul]; abel
    linarith [(smul_eq_zero.1 this).resolve_right hξ]
  field_simp; linarith

/-! ## 2. `ℝ^{2,2}` as the `2 × 2` matrices, and the action of `SL(2, ℝ) × SL(2, ℝ)` -/

/-- **`ℝ^{2,2}` as the space of `2 × 2` matrices**: `(x₀, (t, y)) ↦ [[x₀ + y₁, −t − y₂], [t − y₂, x₀ − y₁]]`.
The form `F₋₁` is the determinant (`GX.det_kMat`). -/
def kMat : KAmb 2 ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun p := !![p.1 + p.2.2 0, -p.2.1 - p.2.2 1; p.2.1 - p.2.2 1, p.1 - p.2.2 0]
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  invFun m := ((m 0 0 + m 1 1) / 2, ((m 1 0 - m 0 1) / 2, !₂[(m 0 0 - m 1 1) / 2, -(m 0 1 + m 1 0) / 2]))
  left_inv p := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    ext i; fin_cases i <;> simp
  right_inv m := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp] theorem kMat_00 (p : KAmb 2) : kMat p 0 0 = p.1 + p.2.2 0 := rfl
@[simp] theorem kMat_01 (p : KAmb 2) : kMat p 0 1 = -p.2.1 - p.2.2 1 := rfl
@[simp] theorem kMat_10 (p : KAmb 2) : kMat p 1 0 = p.2.1 - p.2.2 1 := rfl
@[simp] theorem kMat_11 (p : KAmb 2) : kMat p 1 1 = p.1 - p.2.2 0 := rfl

theorem kPolar_neg_one_eq (p q : KAmb 2) : kPolar (-1) p q =
    p.1 * q.1 + p.2.1 * q.2.1 - p.2.2 0 * q.2.2 0 - p.2.2 1 * q.2.2 1 := by
  simp only [kPolar, Causal.Flat.minkB, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial]
  ring

theorem kForm_neg_one_eq (p : KAmb 2) : kForm (-1) p =
    p.1 ^ 2 + p.2.1 ^ 2 - p.2.2 0 ^ 2 - p.2.2 1 ^ 2 := by
  simp only [kForm, Causal.Flat.minkQ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  ring

theorem det_kMat (p : KAmb 2) : (kMat p).det = kForm (-1) p := by
  rw [Matrix.det_fin_two, kForm_neg_one_eq]; simp only [kMat_00, kMat_01, kMat_10, kMat_11]; ring

/-- `x ↦ A x B⁻¹` on matrices. -/
def matLR (A B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun x := (A : Matrix (Fin 2) (Fin 2) ℝ) * x * ((B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r x := by simp
  invFun x := ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * x * (B : Matrix (Fin 2) (Fin 2) ℝ)
  left_inv x := by
    have h1 : ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : ((B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc _ = ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * A * x *
          (((B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * B) := by simp only [mul_assoc]
      _ = x := by rw [h1, h2, one_mul, mul_one]
  right_inv x := by
    have h1 : (A : Matrix (Fin 2) (Fin 2) ℝ) * ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : (B : Matrix (Fin 2) (Fin 2) ℝ) * ((B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc _ = (A : Matrix (Fin 2) (Fin 2) ℝ) * ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * x *
          ((B : Matrix (Fin 2) (Fin 2) ℝ) * ((B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) := by
          simp only [mul_assoc]
      _ = x := by rw [h1, h2, one_mul, mul_one]

theorem matLR_apply (A B : SL(2, ℝ)) (x : Matrix (Fin 2) (Fin 2) ℝ) : matLR A B x =
    (A : Matrix (Fin 2) (Fin 2) ℝ) * x * ((B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := rfl

theorem det_mulRight_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (LinearMap.mulRight ℝ B) = B.det ^ 2 := by
  have h := LinearMap.det_pi (R := ℝ) (M := Fin 2 → ℝ) (fun _ : Fin 2 => Matrix.mulVecLin Bᵀ)
  have e : (LinearMap.pi fun i : Fin 2 => (Matrix.mulVecLin Bᵀ).comp (LinearMap.proj i)) =
      LinearMap.mulRight ℝ B := by
    refine LinearMap.ext fun x => ?_
    ext i j
    change Matrix.mulVec Bᵀ (x i) j = ((show Matrix (Fin 2) (Fin 2) ℝ from x) * B) i j
    rw [Matrix.mulVec_transpose]; rfl
  have h2 : LinearMap.det (Matrix.mulVecLin Bᵀ) = B.det := by
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin', Matrix.det_transpose]
  rw [← e]
  refine h.trans ?_
  rw [Finset.prod_const, h2]; simp

theorem det_mulLeft_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) :
    LinearMap.det (LinearMap.mulLeft ℝ B) = B.det ^ 2 := by
  have e : LinearMap.mulLeft ℝ B = ((Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ :
      Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ).comp (LinearMap.mulRight ℝ Bᵀ)).comp
      ((Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).symm :
        Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
    refine LinearMap.ext fun x => ?_
    simp [Matrix.transpose_mul]
  rw [e]
  refine (LinearMap.det_conj (LinearMap.mulRight ℝ Bᵀ) (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ)).trans ?_
  rw [det_mulRight_fin_two, Matrix.det_transpose]

theorem det_matLR (A B : SL(2, ℝ)) :
    LinearMap.det (matLR A B : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  have e : (matLR A B : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) =
      (LinearMap.mulRight ℝ ((B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)).comp
        (LinearMap.mulLeft ℝ (A : Matrix (Fin 2) (Fin 2) ℝ)) := LinearMap.ext fun _ => rfl
  rw [e, LinearMap.det_comp, det_mulRight_fin_two, det_mulLeft_fin_two, A.2, (B⁻¹).2]; norm_num

/-- `x ↦ A x B⁻¹` on `ℝ^{2,2}`. -/
def adsLR (A B : SL(2, ℝ)) : KAmb 2 ≃ₗ[ℝ] KAmb 2 := (kMat.trans (matLR A B)).trans kMat.symm

theorem kMat_adsLR (A B : SL(2, ℝ)) (p : KAmb 2) : kMat (adsLR A B p) =
    (A : Matrix (Fin 2) (Fin 2) ℝ) * kMat p * ((B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [adsLR, matLR_apply]

theorem kForm_adsLR (A B : SL(2, ℝ)) (p : KAmb 2) : kForm (-1) (adsLR A B p) = kForm (-1) p := by
  rw [← det_kMat, ← det_kMat, kMat_adsLR, Matrix.det_mul, Matrix.det_mul, A.2, (B⁻¹).2]; ring

theorem quad_nonneg {X Y Z : ℝ} (hd : Y ^ 2 ≤ 4 * (X * Z)) (hs : 0 ≤ X + Z) (u w : ℝ) :
    0 ≤ X * u ^ 2 + Y * (u * w) + Z * w ^ 2 := by
  have hXZ : 0 ≤ X * Z := by nlinarith [sq_nonneg Y]
  have hX : 0 ≤ X := by
    by_contra h; push Not at h
    have : X * Z < 0 := mul_neg_of_neg_of_pos h (by linarith)
    linarith
  have hZ : 0 ≤ Z := by
    by_contra h; push Not at h
    have : X * Z < 0 := mul_neg_of_pos_of_neg (by linarith) h
    linarith
  rcases hX.eq_or_lt with h0 | h0
  · have hY : Y = 0 := by
      rw [← h0] at hd
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    rw [← h0, hY]; have := mul_nonneg hZ (sq_nonneg w); linarith
  · have h1 : 4 * (X * (X * u ^ 2 + Y * (u * w) + Z * w ^ 2)) =
        (2 * X * u + Y * w) ^ 2 + (4 * (X * Z) - Y ^ 2) * w ^ 2 := by ring
    have h2 := mul_nonneg (sub_nonneg.2 hd) (sq_nonneg w)
    have h3 : 0 ≤ X * (X * u ^ 2 + Y * (u * w) + Z * w ^ 2) := by
      linarith [sq_nonneg (2 * X * u + Y * w)]
    exact nonneg_of_mul_nonneg_right h3 h0

/-- **The time orientation in matrices**: for a causal tangent vector `v` at `p ∈ X₋₁`, `kTime ≥ 0` iff
`det(p z, v z) ≥ 0` for every `z ∈ ℝ²`. -/
theorem kTime_nonneg_iff {p v : KAmb 2} (hp : p ∈ kModel (-1) 2) (hv : kPolar (-1) p v = 0)
    (hm : kMetric (-1) v ≤ 0) : 0 ≤ kTime (-1) p v ↔
      ∀ z, 0 ≤ planeDet ((kMat p).mulVec z) ((kMat v).mulVec z) := by
  have hp' : kForm (-1) p = 1 := hp
  rw [kForm_neg_one_eq] at hp'
  rw [kPolar_neg_one_eq] at hv
  have hm' : 0 ≤ kForm (-1) v := by rw [← kappa_mul_kMetric (by norm_num)]; linarith
  rw [kForm_neg_one_eq] at hm'
  have hT : kTime (-1) p v = p.1 * v.2.1 - v.1 * p.2.1 := by simp [kTime]
  rw [hT]
  have hd : ∀ z, planeDet ((kMat p).mulVec z) ((kMat v).mulVec z) =
      ((p.1 + p.2.2 0) * (v.2.1 - v.2.2 1) - (p.2.1 - p.2.2 1) * (v.1 + v.2.2 0)) * z 0 ^ 2 +
      ((p.1 + p.2.2 0) * (v.1 - v.2.2 0) + (-p.2.1 - p.2.2 1) * (v.2.1 - v.2.2 1) -
        (p.2.1 - p.2.2 1) * (-v.2.1 - v.2.2 1) - (p.1 - p.2.2 0) * (v.1 + v.2.2 0)) * (z 0 * z 1) +
      ((-p.2.1 - p.2.2 1) * (v.1 - v.2.2 0) - (p.1 - p.2.2 0) * (-v.2.1 - v.2.2 1)) * z 1 ^ 2 := by
    intro z
    simp only [planeDet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, kMat_00, kMat_01, kMat_10, kMat_11]
    ring
  set a := p.1; set b := p.2.1; set c := p.2.2 0; set e := p.2.2 1
  set a' := v.1; set b' := v.2.1; set c' := v.2.2 0; set e' := v.2.2 1
  set X := (a + c) * (b' - e') - (b - e) * (a' + c')
  set Y := (a + c) * (a' - c') + (-b - e) * (b' - e') - (b - e) * (-b' - e') - (a - c) * (a' + c')
  set Z := (-b - e) * (a' - c') - (a - c) * (-b' - e')
  have hdisc : 4 * (X * Z) - Y ^ 2 = 4 * (a' ^ 2 + b' ^ 2 - c' ^ 2 - e' ^ 2) := by
    have h1 : 4 * (X * Z) - Y ^ 2 = 4 * ((a ^ 2 + b ^ 2 - c ^ 2 - e ^ 2) *
        (a' ^ 2 + b' ^ 2 - c' ^ 2 - e' ^ 2)) - 4 * (a * a' + b * b' - c * c' - e * e') ^ 2 := by
      simp only [X, Y, Z]; ring
    rw [h1, hp', hv]; ring
  have hXZ : 0 ≤ X * Z := by nlinarith [sq_nonneg Y]
  have hS : X + Z = 2 * (a * b' - a' * b) + 2 * (e * c' - c * e') := by simp only [X, Z]; ring
  -- `(a b' − a' b)² ≥ (e c' − c e')²`
  have hK : (e * c' - c * e') ^ 2 + (a' ^ 2 + b' ^ 2) ≤ (a * b' - a' * b) ^ 2 := by
    have h1 : (a * b' - a' * b) ^ 2 + (c * c' + e * e') ^ 2 = (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2) := by
      rw [← show a * a' + b * b' = c * c' + e * e' by linarith]; ring
    have h2 : (e * c' - c * e') ^ 2 + (c * c' + e * e') ^ 2 = (c ^ 2 + e ^ 2) * (c' ^ 2 + e' ^ 2) := by ring
    have h3 : a ^ 2 + b ^ 2 = 1 + (c ^ 2 + e ^ 2) := by linarith
    rw [h3] at h1
    nlinarith [mul_nonneg (add_nonneg (sq_nonneg c) (sq_nonneg e)) hm']
  have hq : ∀ u w : ℝ, 0 ≤ X + Z → 0 ≤ X * u ^ 2 + Y * (u * w) + Z * w ^ 2 :=
    fun u w h => quad_nonneg (by linarith) h u w
  clear_value X Y Z
  constructor
  · intro h z
    rw [hd]
    refine hq _ _ ?_
    rw [hS]
    have := abs_le_of_sq_le_sq' (a := e * c' - c * e') (b := a * b' - a' * b)
      (by linarith [sq_nonneg a', sq_nonneg b']) h
    linarith [this.1]
  · intro h
    have h0 := h ![1, 0]
    have h1 := h ![0, 1]
    rw [hd] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, mul_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h0 h1
    by_contra hneg
    push Not at hneg
    have := abs_le_of_sq_le_sq' (a := e * c' - c * e') (b := -(a * b' - a' * b))
      (by rw [neg_sq]; linarith [sq_nonneg a', sq_nonneg b']) (by linarith)
    have h3 : 0 ≤ (a * b' - a' * b) + (e * c' - c * e') := by linarith
    have h4 : e * c' - c * e' = -(a * b' - a' * b) := by linarith [this.2]
    rw [h4, neg_sq] at hK
    have ha : a' = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg a', sq_nonneg b'] : a' ^ 2 = 0)
    have hb : b' = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg a', sq_nonneg b'] : b' ^ 2 = 0)
    rw [ha, hb] at hneg; simp at hneg

theorem adsLR_mem_kGroup (A B : SL(2, ℝ)) : adsLR A B ∈ kGroup (-1) 2 := by
  have hF := kForm_adsLR A B
  have hM : ∀ v, kMetric (-1) (adsLR A B v) = kMetric (-1) v := fun v => by
    have h1 := kappa_mul_kMetric (κ := -1) (by norm_num) (adsLR A B v)
    have h2 := kappa_mul_kMetric (κ := -1) (by norm_num) v
    rw [hF] at h1; linarith
  have hP := kPolar_map (g := (adsLR A B : KAmb 2 →ₗ[ℝ] KAmb 2)) hF
  refine ⟨hF, fun p _ v _ => hM v, ?_, fun p hp v hv hf => ?_⟩
  · have e : (adsLR A B : KAmb 2 →ₗ[ℝ] KAmb 2) = ((kMat.symm : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] KAmb 2).comp
        (matLR A B : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)).comp
        (kMat.symm.symm : KAmb 2 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := LinearMap.ext fun _ => rfl
    rw [e]; exact (LinearMap.det_conj _ kMat.symm).trans (det_matLR A B)
  · refine ⟨by rw [hM]; exact hf.1, ?_⟩
    have hp' : adsLR A B p ∈ kModel (-1) 2 := by change kForm _ _ = 1; rw [hF]; exact hp
    have hv' : kPolar (-1) (adsLR A B p) (adsLR A B v) = 0 := (hP p v).trans hv
    rw [kTime_nonneg_iff hp' hv' (by rw [hM]; exact hf.1)]
    intro z
    have h := (kTime_nonneg_iff hp hv hf.1).1 hf.2 (slVec B⁻¹ z)
    rw [← planeDet_slVec A] at h
    simp only [slVec, Matrix.mulVec_mulVec] at h
    rw [kMat_adsLR, kMat_adsLR, mul_assoc, mul_assoc]
    exact h

theorem adsLR_mul (A B A' B' : SL(2, ℝ)) (p : KAmb 2) :
    adsLR (A * A') (B * B') p = adsLR A B (adsLR A' B' p) := by
  apply kMat.injective
  rw [kMat_adsLR, kMat_adsLR, kMat_adsLR, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  simp only [mul_assoc]

/-- **`SL(2, ℝ) × SL(2, ℝ) → G₋₁`**, `(A, B) ↦ (x ↦ A x B⁻¹)`, the isometric action of l.3190–3194. -/
def adsLRHom : SL(2, ℝ) × SL(2, ℝ) →* kGroup (-1) 2 where
  toFun g := ⟨adsLR g.1 g.2, adsLR_mem_kGroup g.1 g.2⟩
  map_one' := kGroup_ext fun p => kMat.injective <| by
    change kMat (adsLR 1 1 p) = kMat p
    rw [kMat_adsLR]; simp
  map_mul' g h := kGroup_ext fun p => adsLR_mul g.1 g.2 h.1 h.2 p

@[simp] theorem adsLRHom_apply (g : SL(2, ℝ) × SL(2, ℝ)) (p : KAmb 2) :
    (adsLRHom g : KAmb 2 ≃ₗ[ℝ] KAmb 2) p = adsLR g.1 g.2 p := rfl

theorem adsLR_neg_left (A B : SL(2, ℝ)) (p : KAmb 2) : adsLR (-A) B p = -adsLR A B p := by
  apply kMat.injective; rw [map_neg, kMat_adsLR, kMat_adsLR]; simp

theorem adsLR_neg_right (A B : SL(2, ℝ)) (p : KAmb 2) : adsLR A (-B) p = -adsLR A B p := by
  apply kMat.injective
  rw [map_neg, kMat_adsLR, kMat_adsLR, show (-B)⁻¹ = -B⁻¹ by
    rw [inv_eq_iff_mul_eq_one]; simp]
  simp

/-! ## 3. The null vector of a pair of points of `ℝP¹` -/

/-- **The null vector of the pair `(ξ, η)`** of the boundary `ℝP¹ × ℝP¹` of `AdS₃`: the matrix of rank one with
image `ξ` and kernel `η`. -/
def kNull (ξ η : Fin 2 → ℝ) : KAmb 2 := kMat.symm (Matrix.vecMulVec ξ ![η 1, -η 0])

theorem kMat_kNull (ξ η : Fin 2 → ℝ) : kMat (kNull ξ η) = Matrix.vecMulVec ξ ![η 1, -η 0] := by
  simp [kNull]

theorem kNull_coord (ξ η : Fin 2 → ℝ) : (kNull ξ η).1 = (ξ 0 * η 1 - ξ 1 * η 0) / 2 ∧
    (kNull ξ η).2.1 = (ξ 1 * η 1 + ξ 0 * η 0) / 2 ∧ (kNull ξ η).2.2 0 = (ξ 0 * η 1 + ξ 1 * η 0) / 2 ∧
    (kNull ξ η).2.2 1 = (ξ 0 * η 0 - ξ 1 * η 1) / 2 := by
  have h00 := congrFun (congrFun (kMat_kNull ξ η) 0) 0
  have h01 := congrFun (congrFun (kMat_kNull ξ η) 0) 1
  have h10 := congrFun (congrFun (kMat_kNull ξ η) 1) 0
  have h11 := congrFun (congrFun (kMat_kNull ξ η) 1) 1
  simp only [kMat_00, kMat_01, kMat_10, kMat_11, Matrix.vecMulVec_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00 h01 h10 h11
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `B₋₁(λ(ξ, η), λ(ξ', η')) = ½ det(ξ, ξ') det(η, η')`. -/
theorem kPolar_kNull (ξ η ξ' η' : Fin 2 → ℝ) :
    kPolar (-1) (kNull ξ η) (kNull ξ' η') = planeDet ξ ξ' * planeDet η η' / 2 := by
  obtain ⟨a, b, c, d⟩ := kNull_coord ξ η
  obtain ⟨a', b', c', d'⟩ := kNull_coord ξ' η'
  rw [kPolar_neg_one_eq, a, b, c, d, a', b', c', d']; simp only [planeDet]; ring

theorem kForm_kNull (ξ η : Fin 2 → ℝ) : kForm (-1) (kNull ξ η) = 0 := by
  obtain ⟨a, b, c, d⟩ := kNull_coord ξ η
  rw [kForm_neg_one_eq, a, b, c, d]; ring

theorem kNull_smul_left (r : ℝ) (ξ η : Fin 2 → ℝ) : kNull (r • ξ) η = r • kNull ξ η := by
  apply kMat.injective; rw [map_smul, kMat_kNull, kMat_kNull, Matrix.smul_vecMulVec]

theorem kNull_smul_right (r : ℝ) (ξ η : Fin 2 → ℝ) : kNull ξ (r • η) = r • kNull ξ η := by
  apply kMat.injective; rw [map_smul, kMat_kNull, kMat_kNull, ← Matrix.vecMulVec_smul]
  congr 1; ext i; fin_cases i <;> simp

/-- The action on the null vectors is the action on the pairs. -/
theorem adsLR_kNull (A B : SL(2, ℝ)) (ξ η : Fin 2 → ℝ) :
    adsLR A B (kNull ξ η) = kNull (slVec A ξ) (slVec B η) := by
  apply kMat.injective
  rw [kMat_adsLR, kMat_kNull, kMat_kNull, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  ext i; fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, slVec_zero_eq, slVec_one_eq] <;> ring

theorem kNull_ne_zero {ξ η : Fin 2 → ℝ} (hξ : ξ ≠ 0) (hη : η ≠ 0) : kNull ξ η ≠ 0 := by
  intro h
  have h' : Matrix.vecMulVec ξ ![η 1, -η 0] = 0 := by rw [← kMat_kNull, h, map_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hη
  simp only [Pi.zero_apply] at hi hj
  have h0 := congrFun (congrFun h' i) 0
  have h1 := congrFun (congrFun h' i) 1
  simp only [Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at h0 h1
  fin_cases j
  · exact mul_ne_zero hi hj (by simpa using h1)
  · exact mul_ne_zero hi hj (by simpa using h0)

/-- `|ξ_i| |η_j| ≤ 2 ‖λ(ξ, η)‖`. -/
theorem abs_mul_abs_le_norm_kNull (ξ η : Fin 2 → ℝ) (i j : Fin 2) :
    |ξ i| * |η j| ≤ 2 * ‖kNull ξ η‖ := by
  obtain ⟨a, b, c, d⟩ := kNull_coord ξ η
  set p := kNull ξ η
  have h1 : |p.1| ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have h3 : |p.2.1| ≤ ‖p‖ := (norm_fst_le p.2).trans h2
  have h4 : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans h2
  have h5 : ∀ k, |p.2.2 k| ≤ ‖p‖ := fun k => (PiLp.norm_apply_le p.2.2 k).trans h4
  have h50 := h5 0
  have h51 := h5 1
  rw [← abs_mul]
  have key : ∀ x y : ℝ, |x| ≤ ‖p‖ → |y| ≤ ‖p‖ → |x + y| ≤ 2 * ‖p‖ ∧ |x - y| ≤ 2 * ‖p‖ := fun x y hx hy =>
    ⟨(abs_add_le x y).trans (by linarith), (abs_sub x y).trans (by linarith)⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [show ξ 0 * η 0 = p.2.1 + p.2.2 1 by rw [b, d]; ring]; exact (key _ _ h3 h51).1
  · rw [show ξ 0 * η 1 = p.1 + p.2.2 0 by rw [a, c]; ring]; exact (key _ _ h1 h50).1
  · rw [show ξ 1 * η 0 = p.2.2 0 - p.1 by rw [a, c]; ring]; exact (key _ _ h50 h1).2
  · rw [show ξ 1 * η 1 = p.2.1 - p.2.2 1 by rw [b, d]; ring]; exact (key _ _ h3 h51).2

theorem continuous_kNull : Continuous fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => kNull z.1 z.2 := by
  have h : Continuous (kMat.symm : Matrix (Fin 2) (Fin 2) ℝ → KAmb 2) :=
    LinearMap.continuous_of_finiteDimensional (kMat.symm : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] KAmb 2)
  refine h.comp (continuous_matrix fun i j => ?_)
  fin_cases j <;> simp [Matrix.vecMulVec_apply] <;> fun_prop

/-- Every null vector is over a pair. -/
theorem exists_eq_kNull {p : KAmb 2} (h : kForm (-1) p = 0) (h0 : p ≠ 0) :
    ∃ ξ η : Fin 2 → ℝ, ξ ≠ 0 ∧ η ≠ 0 ∧ p = kNull ξ η := by
  have hd : (kMat p).det = 0 := by rw [det_kMat, h]
  rw [Matrix.det_fin_two] at hd
  set m := kMat p with hm
  have hm0 : m ≠ 0 := fun h => h0 (kMat.injective (by rw [← hm, h, map_zero]))
  have key : ∀ ξ η : Fin 2 → ℝ, m = Matrix.vecMulVec ξ ![η 1, -η 0] →
      ξ ≠ 0 ∧ η ≠ 0 ∧ p = kNull ξ η := fun ξ η h => by
    refine ⟨fun h1 => hm0 ?_, fun h1 => hm0 ?_, kMat.injective (by rw [kMat_kNull, ← h])⟩
    · rw [h, h1]; ext i j; simp [Matrix.vecMulVec_apply]
    · rw [h, h1]; ext i j; fin_cases j <;> simp [Matrix.vecMulVec_apply]
  by_cases hc : m 0 0 = 0 ∧ m 0 1 = 0
  · refine ⟨![0, 1], ![-m 1 1, m 1 0], key _ _ ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, hc.1, hc.2]
  · by_cases h00 : m 0 0 = 0
    · have h01 : m 0 1 ≠ 0 := fun h => hc ⟨h00, h⟩
      have h10 : m 1 0 = 0 := by
        rw [h00, zero_mul, zero_sub, neg_eq_zero] at hd; exact (mul_eq_zero.1 hd).resolve_left h01
      refine ⟨![m 0 1, m 1 1], ![-1, 0], key _ _ ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, h00, h10]
    · refine ⟨![m 0 0, m 1 0], ![-m 0 1 / m 0 0, 1], key _ _ ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply] <;> field_simp
      linarith

/-! ## 4. The diagonal matrices and the boost of record -/

/-- **`diag(e^{ζ/2}, e^{−ζ/2})` on both sides is the `γ_ζ` of record.** -/
theorem adsLR_slDiag (ζ : ℝ) (l : ℝˣ) (hl : (l : ℝ) = Real.exp (ζ / 2)) (p : KAmb 2) :
    adsLR (slDiag l) (slDiag l) p = (adsBTZGamma ζ : KAmb 2 ≃ₗ[ℝ] KAmb 2) p := by
  apply kMat.injective
  have h1 : Real.exp ζ = (l : ℝ) * l := by rw [hl, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (-ζ) = (l : ℝ)⁻¹ * (l : ℝ)⁻¹ := by
    rw [hl, ← Real.exp_neg, ← Real.exp_add]; ring_nf
  have h3 : (l : ℝ) * (l : ℝ)⁻¹ = 1 := mul_inv_cancel₀ l.ne_zero
  have h4 : (((slDiag l)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![(l : ℝ)⁻¹, 0; 0, l] := by
    rw [Matrix.SpecialLinearGroup.coe_inv]; simp [slDiag, Matrix.adjugate_fin_two]
  have h5 : ((slDiag l : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![(l : ℝ), 0; 0, (l : ℝ)⁻¹] := by
    simp [slDiag]
  rw [kMat_adsLR, adsBTZGamma_apply, h4, h5]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, kMat_00, kMat_01, kMat_10, kMat_11,
      PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Real.cosh_eq, Real.sinh_eq,
      h1, h2] <;> simp
  · linear_combination (p.1 + p.2.2 0) * h3
  · ring
  · ring
  · linear_combination (p.1 - p.2.2 0) * h3

end GX
