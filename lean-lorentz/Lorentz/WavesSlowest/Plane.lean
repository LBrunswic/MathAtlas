import Lorentz.WavesSlowest.Reduction
import Lorentz.FlowChart.Straighten
import Lorentz.BornInfeld.Solution

/-!
# Dimension `1 + 1`: null coordinates, and the solutions of R4

Target `T-lor-waves-slowest` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`.

* `exists_null_partner`, `exists_null_basis`, `eq_smul_of_orthogonal`: null vectors in dimension two; the orthogonal of a null line is this line.
* **`boxIn_eq_zero_of_null`**: if `dξ` is null and not `0`, `□ξ = 0`. The Hessian of `ξ` has the gradient in its kernel, and its trace in a null basis is `0`. (It is the conformal covariance
  of `□` in dimension two.)
* `exists_null_field`, `exists_null_coordinate`: a null field as regular as `g`, by the formula for the roots of a quadratic equation; the second coordinate of its flow chart (`exists_isFlowChart`).
* **`hasSolutionAcross_of_finrank_two`**: the solutions of R4 exist at each point of a surface, for each null vector.

## Hypothesis checklist

| R4 | here |
|---|---|
| `g` smooth | ⚠ weakened: class `C^{m+1}`, `1 ≤ m ≤ ∞` |
| `X`, `a` smooth | ⚠ weakened: class `C^m` |
| smooth solutions | ✓ and more: class `C^k`, `2 ≤ k ≤ m + 1`, so `C^∞` for `m = ∞` |
| any dimension | ✗ dimension `2` |

## SCOPE (disclosed)

* For solutions of class `C²` the metric is asked `C²`, not `C¹`: the null coordinates have the regularity of `g`. The converse needs `C¹` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Null vectors in dimension two -/

section Algebra

variable {b : E →L[ℝ] E →L[ℝ] ℝ} {n n' : E}

omit [FiniteDimensional ℝ E] in
/-- A null vector `n ≠ 0` has a null partner, `b(n, n') = 1`. -/
theorem exists_null_partner (hb : b.IsInvertible) (hs : ∀ v w, b v w = b w v) (hn : n ≠ 0) (hnn : b n n = 0) : ∃ n', b n' n' = 0 ∧ b n n' = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, b n w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hn (hb.injective ((ContinuousLinearMap.ext hcon).trans (map_zero b).symm))
  set w' := (b n w)⁻¹ • w with hw'
  have h1 : b n w' = 1 := by simp [hw', hw]
  refine ⟨w' - (b w' w' / 2) • n, ?_, ?_⟩
  · simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hnn, h1, hs w' n]
    ring
  · simp only [map_sub, map_smul, smul_eq_mul, hnn, h1]
    ring

omit [FiniteDimensional ℝ E] in
/-- Two null vectors with `b(n, n') = 1` are a basis, in dimension two. -/
theorem exists_null_basis (hdim : finrank ℝ E = 2) (hs : ∀ v w, b v w = b w v) (hnn : b n n = 0) (hnn' : b n' n' = 0) (h : b n n' = 1) :
    ∃ e : Basis (Fin 2) ℝ E, e 0 = n ∧ e 1 = n' := by
  have hli : LinearIndependent ℝ ![n, n'] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
    have h1 := congrArg (b n) hst
    have h2 := congrArg (b n') hst
    simp only [map_add, map_smul, smul_eq_mul, hnn, hnn', h, hs n' n, map_zero, mul_zero, mul_one, zero_add, add_zero] at h1 h2
    exact ⟨h2, h1⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]), ?_, ?_⟩ <;> simp

omit [FiniteDimensional ℝ E] in
/-- **In dimension two the orthogonal of a null line is this line.** -/
theorem eq_smul_of_orthogonal (hdim : finrank ℝ E = 2) (hb : b.IsInvertible) (hs : ∀ v w, b v w = b w v) (hn : n ≠ 0) (hnn : b n n = 0) {v : E}
    (hv : b v n = 0) : ∃ c : ℝ, v = c • n := by
  obtain ⟨n', h1, h2⟩ := exists_null_partner hb hs hn hnn
  obtain ⟨e, h3, h4⟩ := exists_null_basis hdim hs hnn h1 h2
  have h5 := e.sum_repr v
  rw [Fin.sum_univ_two, h3, h4] at h5
  rw [← h5] at hv ⊢
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hnn, hs n' n, h2, mul_zero, mul_one, zero_add] at hv
  exact ⟨e.repr v 0, by rw [hv, zero_smul, add_zero]⟩

end Algebra

/-! ### `□ξ = 0` if `dξ` is null -/

/-- **In dimension two, a function whose differential is null, and not `0`, is a solution of `□ξ = 0`.** `B` is of class `C¹` and `ξ` of class `C²`. -/
theorem boxIn_eq_zero_of_null (hdim : finrank ℝ E = 2) {B : E → E →L[ℝ] E →L[ℝ] ℝ} {ξ : E → ℝ} {y : E} (hB : ContDiffAt ℝ 1 B y)
    (hs : ∀ᶠ z in 𝓝 y, ∀ v w, B z v w = B z w v) (hb : (B y).IsInvertible) (hξ : ContDiffAt ℝ 2 ξ y) (hξ0 : fderiv ℝ ξ y ≠ 0)
    (hnull : ∀ᶠ z in 𝓝 y, dProd B ξ ξ z = 0) : boxIn B ξ y = 0 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinv : ∀ᶠ z in 𝓝 y, (B z).IsInvertible := by
    obtain ⟨A, hA⟩ := hb
    exact hB.continuousAt.eventually (hA ▸ A.nhds)
  have hξ' : DifferentiableAt ℝ (fderiv ℝ ξ) y := (hξ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hBd : DifferentiableAt ℝ B y := hB.differentiableAt one_ne_zero
  -- the gradient
  set G : E → E := fun z ↦ (B z).inverse (fderiv ℝ ξ z) with hG
  have hGd : DifferentiableAt ℝ G y :=
    (DifferentiableAt.comp y ((hb.contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)).differentiableAt one_ne_zero) hBd).clm_apply hξ'
  have hBG : ∀ᶠ z in 𝓝 y, ∀ w, B z (G z) w = fderiv ℝ ξ z w := hinv.mono fun z hz w ↦ by rw [hG, hz.self_apply_inverse]
  have hGG : ∀ᶠ z in 𝓝 y, B z (G z) (G z) = 0 := by
    filter_upwards [hBG, hnull] with z h1 h2
    rw [h1]; exact h2
  have hBG0 := hBG.self_of_nhds
  have hsy := hs.self_of_nhds
  have hG0 : G y ≠ 0 := fun h ↦ hξ0 (ContinuousLinearMap.ext fun w ↦ by rw [← hBG0 w, h, map_zero])
  -- the derivatives of the two identities
  have e1 : ∀ v w, fderiv ℝ B y v (G y) w + B y (fderiv ℝ G y v) w = fderiv ℝ (fderiv ℝ ξ) y v w := fun v w ↦ by
    have h1 := (hBd.hasFDerivAt.clm_apply hGd.hasFDerivAt).clm_apply (hasFDerivAt_const w y)
    have h2 := hξ'.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (hBG.mono fun z hz ↦ hz w))
    have h4 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h3
    simp at h4
    linarith
  have e2 : ∀ v, fderiv ℝ B y v (G y) (G y) + 2 * B y (fderiv ℝ G y v) (G y) = 0 := fun v ↦ by
    have h1 := (hBd.hasFDerivAt.clm_apply hGd.hasFDerivAt).clm_apply hGd.hasFDerivAt
    have h2 : HasFDerivAt (fun z ↦ B z (G z) (G z)) (0 : E →L[ℝ] ℝ) y := (hasFDerivAt_const 0 y).congr_of_eventuallyEq hGG
    have h4 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (h1.unique h2)
    simp [hsy (G y) (fderiv ℝ G y v)] at h4
    linarith
  -- the Hessian has the gradient in its kernel
  set T := fderiv ℝ (fderiv ℝ ξ) y - (compL ℝ E E ℝ (fderiv ℝ ξ y)) ∘L christoffel B y with hT
  have hTa : ∀ v w, T v w = fderiv ℝ (fderiv ℝ ξ) y v w - fderiv ℝ ξ y (christoffel B y v w) := fun _ _ ↦ rfl
  have hTs : ∀ v w, T v w = T w v := fun v w ↦ by
    rw [hTa, hTa, christoffel_symm hBd hs v w, (hξ.isSymmSndFDerivAt (by simp)) v w]
  have hTG : ∀ v, T v (G y) = 0 := fun v ↦ by
    have h1 := christoffel_koszul hb v (G y) (G y)
    rw [hTa, ← hBG0, hsy (G y), h1]
    linear_combination -(e1 v (G y)) + (1 / 2 : ℝ) * e2 v
  obtain ⟨n', h1, h2⟩ := exists_null_partner hb hsy hG0 hGG.self_of_nhds
  obtain ⟨e, h3, h4⟩ := exists_null_basis hdim hsy hGG.self_of_nhds h1 h2
  exact formTrace_eq_zero_of_null hb hsy e (by rw [h3]; exact hGG.self_of_nhds) (by rw [h4]; exact h1) (by rw [h3, hTs]; exact hTG _)
    (by rw [h3]; exact hTG _)

/-! ### Null coordinates -/

omit [FiniteDimensional ℝ E] in
/-- **A null field** with a given value at one point, as regular as the metric. -/
theorem exists_null_field {k : ℕ∞ω} {B : E → E →L[ℝ] E →L[ℝ] ℝ} {q n : E} (hB : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ k B z)
    (hs : ∀ᶠ z in 𝓝 q, ∀ v w, B z v w = B z w v) (hb : (B q).IsInvertible) (hn : n ≠ 0) (hnn : B q n n = 0) :
    ∃ N : E → E, N q = n ∧ ∀ᶠ z in 𝓝 q, ContDiffAt ℝ k N z ∧ B z (N z) (N z) = 0 := by
  obtain ⟨w, -, hw⟩ := exists_null_partner hb hs.self_of_nhds hn hnn
  set R : E → ℝ := fun z ↦ (B z n w) ^ 2 - B z w w * B z n n with hR
  have hc : ∀ v v' : E, ContinuousAt (fun z ↦ B z v v') q := fun v v' ↦
    ((hB.self_of_nhds.continuousAt).clm_apply continuousAt_const).clm_apply continuousAt_const
  have hRc : ContinuousAt R q := ((hc n w).pow 2).sub ((hc w w).mul (hc n n))
  have hRq : R q = 1 := by simp [hR, hw, hnn]
  have h1 : ∀ᶠ z in 𝓝 q, 0 < R z := hRc.eventually_const_lt (by rw [hRq]; exact one_pos)
  have h2 : ∀ᶠ z in 𝓝 q, 0 < B z n w := (hc n w).eventually_const_lt (by simp only [hw]; exact one_pos)
  refine ⟨fun z ↦ n + (-(B z n n) / (B z n w + Real.sqrt (R z))) • w, by simp [hnn], ?_⟩
  filter_upwards [hB, hs, h1, h2] with z hBz hsz hRz hz
  have hcz : ∀ v v' : E, ContDiffAt ℝ k (fun z ↦ B z v v') z := fun v v' ↦ (hBz.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hpos : 0 < B z n w + Real.sqrt (R z) := add_pos_of_pos_of_nonneg hz (Real.sqrt_nonneg _)
  constructor
  · have h3 : ContDiffAt ℝ k R z := ((hcz n w).pow 2).sub ((hcz w w).mul (hcz n n))
    exact contDiffAt_const.add ((((hcz n n).neg).div ((hcz n w).add (h3.sqrt hRz.ne')) hpos.ne').smul contDiffAt_const)
  · have h3 : Real.sqrt (R z) ^ 2 = (B z n w) ^ 2 - B z w w * B z n n := Real.sq_sqrt hRz.le
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsz w n]
    field_simp
    linear_combination (B z n n) * h3

/-- **A null coordinate**: a function with a null differential, given at `q`. In dimension two it satisfies `□ξ = 0`. -/
theorem exists_null_coordinate (hdim : finrank ℝ E = 2) {m : ℕ∞} (hm : m ≠ 0) {B : E → E →L[ℝ] E →L[ℝ] ℝ} {q n : E} (hB : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ (m + 1) B z)
    (hs : ∀ᶠ z in 𝓝 q, ∀ v w, B z v w = B z w v) (hb : (B q).IsInvertible) (hn : n ≠ 0) (hnn : B q n n = 0) :
    ∃ ξ : E → ℝ, ξ q = 0 ∧ fderiv ℝ ξ q = B q n ∧ ∀ᶠ z in 𝓝 q, ContDiffAt ℝ (m + 1) ξ z ∧ dProd B ξ ξ z = 0 ∧ boxIn B ξ z = 0 := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm1 : (m + 1 : ℕ∞) ≠ 0 := by simp
  have hcast : ((m + 1 : ℕ∞) : ℕ∞ω) = (m : ℕ∞ω) + 1 := by push_cast; rfl
  have h2 : (2 : ℕ∞ω) ≤ (m : ℕ∞ω) + 1 := by
    have h : (1 : ℕ∞) ≤ m := Order.one_le_iff_ne_zero.2 hm
    have h' : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast h
    calc (2 : ℕ∞ω) = 1 + 1 := by norm_num
      _ ≤ (m : ℕ∞ω) + 1 := by gcongr
  have hm0 : (m : ℕ∞ω) + 1 ≠ 0 := fun h ↦ by rw [h] at h2; simp at h2
  obtain ⟨N, hNq, hN⟩ := exists_null_field hB hs hb hn hnn
  obtain ⟨W, hW, hWo, hqW⟩ := mem_nhds_iff.1 hN
  have hT : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ((m + 1 : ℕ∞) : ℕ∞ω) (fun x ↦ (⟨x, N x⟩ : TangentBundle 𝓘(ℝ, E) E)) W := by
    refine contMDiffOn_vectorSpace_iff_contDiffOn.2 fun z hz ↦ ?_
    rw [hcast]
    exact (hW hz).1.contDiffWithinAt
  obtain ⟨Δ, ε, φ, hφ, -⟩ := exists_isFlowChart (E := E) (M := E) (d := 1) (by rw [hdim]) hm1 hWo hT hqW (by rw [hNq]; exact hn) (N := univ) univ_mem
  -- the second coordinate of the flow chart
  let pr : CoordSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj 1
  set ζ : E → ℝ := fun y ↦ pr (φ y) with hζ
  have hζC : ∀ y ∈ φ.source, ContDiffAt ℝ (m + 1) ζ y := fun y hy ↦ by
    have h1 := (contMDiffOn_iff_contDiffOn.1 hφ.contMDiffOn).contDiffAt (φ.open_source.mem_nhds hy)
    rw [hcast] at h1
    exact pr.contDiff.contDiffAt.comp y h1
  have hsymm : ∀ y ∈ φ.source, HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ y)) (φ y) := fun y hy ↦ by
    have h1 := (contMDiffOn_iff_contDiffOn.1 hφ.contMDiffOn_symm).contDiffAt (φ.open_target.mem_nhds (φ.map_source hy))
    exact (h1.differentiableAt (by rw [hcast]; exact hm0)).hasFDerivAt
  have hζd : ∀ y ∈ φ.source, ∀ v, fderiv ℝ ζ y (fderiv ℝ φ.symm (φ y) v) = pr v := fun y hy v ↦ by
    have h1 : HasFDerivAt ζ (fderiv ℝ ζ y) (φ.symm (φ y)) := by
      rw [φ.left_inv hy]; exact ((hζC y hy).differentiableAt hm0).hasFDerivAt
    have h3 := h1.comp (φ y) (hsymm y hy)
    have h4 : ζ ∘ φ.symm =ᶠ[𝓝 (φ y)] pr := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hy)] with x hx
      simp only [hζ, Function.comp_apply, φ.right_inv hx]
    exact congrArg (fun L : CoordSpace 1 →L[ℝ] ℝ ↦ L v) (h3.unique (pr.hasFDerivAt.congr_of_eventuallyEq h4))
  have hfield : ∀ y ∈ φ.source, fderiv ℝ φ.symm (φ y) (stdVec 0) = N y := fun y hy ↦ by
    have h1 := hφ.field (φ y) (φ.map_source hy)
    unfold chartVector at h1
    rw [mfderiv_eq_fderiv] at h1
    exact h1.trans (congrArg N (φ.left_inv hy))
  have hζN : ∀ y ∈ φ.source, fderiv ℝ ζ y (N y) = 0 := fun y hy ↦ by
    rw [← hfield y hy, hζd y hy]; simp [pr]
  have hζ0 : ∀ y ∈ φ.source, fderiv ℝ ζ y ≠ 0 := fun y hy h ↦ by
    have h1 := hζd y hy (stdVec 1)
    rw [h] at h1
    simp [pr] at h1
  have hqs : q ∈ φ.source := hφ.mem_source
  -- the normalisation at `q`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (B q).inverse (fderiv ℝ ζ q) = c • n := by
    refine eq_smul_of_orthogonal hdim hb hs.self_of_nhds hn hnn ?_
    rw [hb.self_apply_inverse, ← hNq]
    exact hζN q hqs
  have hc' : fderiv ℝ ζ q = c • B q n := by rw [← hb.self_apply_inverse (fderiv ℝ ζ q), hc, map_smul]
  have hc0 : c ≠ 0 := fun h ↦ hζ0 q hqs (by rw [hc', h, zero_smul])
  have hd : ∀ y ∈ φ.source, fderiv ℝ (fun y ↦ c⁻¹ * ζ y) y = c⁻¹ • fderiv ℝ ζ y := fun y hy ↦
    fderiv_const_mul ((hζC y hy).differentiableAt hm0) c⁻¹
  have hinv : ∀ᶠ z in 𝓝 q, (B z).IsInvertible := by
    obtain ⟨A, hA⟩ := hb
    exact hB.self_of_nhds.continuousAt.eventually (hA ▸ A.nhds)
  have hN0 : ∀ᶠ z in 𝓝 q, N z ≠ 0 := hN.self_of_nhds.1.continuousAt.eventually_ne (by rw [hNq]; exact hn)
  have hnull : ∀ᶠ z in 𝓝 q, dProd B (fun y ↦ c⁻¹ * ζ y) (fun y ↦ c⁻¹ * ζ y) z = 0 := by
    filter_upwards [hinv, hN0, hN, hs, φ.open_source.mem_nhds hqs] with z z1 z2 z3 z4 z5
    obtain ⟨c', h1⟩ := eq_smul_of_orthogonal (v := (B z).inverse (fderiv ℝ (fun y ↦ c⁻¹ * ζ y) z)) hdim z1 z4 z2 z3.2 (by
      rw [z1.self_apply_inverse, hd z z5, smul_apply, hζN z z5, smul_zero])
    rw [dProd, h1, map_smul, hd z z5, smul_apply, hζN z z5, smul_zero, smul_zero]
  refine ⟨fun y ↦ c⁻¹ * ζ y, ?_, ?_, ?_⟩
  · simp [hζ, hφ.centred]
  · rw [hd q hqs, hc', smul_smul, inv_mul_cancel₀ hc0, one_smul]
  · filter_upwards [hinv, hB, hs.eventually_nhds, φ.open_source.mem_nhds hqs, hnull.eventually_nhds] with z z1 z2 z3 z4 z5
    have h3 : ContDiffAt ℝ (m + 1) (fun y ↦ c⁻¹ * ζ y) z := contDiffAt_const.mul (hζC z z4)
    refine ⟨h3, z5.self_of_nhds, boxIn_eq_zero_of_null hdim (z2.of_le le_add_self) z3 z1 (h3.of_le h2) ?_ z5⟩
    rw [hd z z4]
    exact smul_ne_zero (inv_ne_zero hc0) (hζ0 z z4)

/-! ### Dimension `1 + 1` -/

section Main

variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] {g : Metric E M}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {a : M → ℝ} {k : ℕ∞ω} {m : ℕ∞}

omit [FiniteDimensional ℝ E] in
/-- A field of class `C^m`, read in a chart. -/
theorem contDiffAt_chartField (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))) (p : M) {y : E}
    (hy : y ∈ (chartAt E p).target) : ContDiffAt ℝ m (chartField X p) y := by
  haveI : IsManifold 𝓘(ℝ, E) ((m : ℕ∞ω) + 1) M := .of_le (n := ∞) (by exact_mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, E) m M := .of_le (n := ∞) (by exact_mod_cast le_top)
  set e := chartAt E p with he_def
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ((m : ℕ∞ω) + 1) M := IsManifold.chart_mem_maximalAtlas p
  have hen : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) m M := IsManifold.chart_mem_maximalAtlas p
  have h2 := (contMDiffOn_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin le_rfl e.open_source.uniqueMDiffOn
  have h3 := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp_contMDiffOn
    ((h2.comp (hX.contMDiffOn (s := e.source)) fun r hr ↦ hr).comp (contMDiffOn_symm_of_mem_maximalAtlas hen) fun y hy ↦ e.map_target hy)
  refine (h3.contDiffOn.congr fun y hy ↦ ?_).contDiffAt (e.open_target.mem_nhds hy)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) (X (e.symm y)) = mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e e.source (e.symm y) (X (e.symm y))
  rw [mfderivWithin_of_isOpen e.open_source (e.map_target hy)]

/-- **In dimension `1 + 1` the solutions of R4 exist**, for `g` of class `C^{m+1}`, `X` and `a` of class `C^m`, `1 ≤ m ≤ ∞`, and solutions of class `C^k`, `2 ≤ k ≤ m + 1`: at each
point, for each null vector `n ≠ 0`, the homogeneous equation has a solution which starts on a hypersurface of conormal `g(n, ·)`. -/
theorem hasSolutionAcross_of_finrank_two (hdim : finrank ℝ E = 2) (hk : 2 ≤ k) (hkm : k ≤ m + 1) (hg : g.IsCkMetric (m + 1))
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))) (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m a) (p : M)
    {n : TangentSpace 𝓘(ℝ, E) p} (hn : n ≠ 0) (hnn : g.val p n n = 0) : HasSolutionAcross g X a k p (g.val p n) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm : m ≠ 0 := by
    rintro rfl
    have h1 := hk.trans hkm
    norm_num at h1
  have hm0 : (m : ℕ∞ω) + 1 ≠ 0 := fun h ↦ by rw [h] at hkm; have := hk.trans hkm; simp at this
  have hmle : (m : ℕ∞ω) ≤ m + 1 := le_self_add
  haveI : IsManifold 𝓘(ℝ, E) m M := .of_le (n := ∞) (by exact_mod_cast le_top)
  set e := chartAt E p with he
  set q := e p with hq
  set B := g.coordIn e with hB
  have hps : p ∈ e.source := mem_chart_source E p
  have hqt : q ∈ e.target := e.map_source hps
  have hc1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas p
  have hBC : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ (m + 1) B y := by
    filter_upwards [e.open_target.mem_nhds hqt] with y hy
    exact hg.contDiffAt_coordIn (k := ∞) (by exact_mod_cast le_top) (IsManifold.chart_mem_maximalAtlas p) hy
  have hs : ∀ᶠ y in 𝓝 q, ∀ v w, B y v w = B y w v := Eventually.of_forall fun y ↦ g.coordIn_symm e y
  have hb : (B q).IsInvertible := g.isInvertible_coordIn hc1 hqt
  -- the vector `n` in the chart, and its partner
  set n₁ : E := Causal.chartCoord p ⟨p, n⟩ with hn₁
  have hval : ∀ v w : TangentSpace 𝓘(ℝ, E) p, g.val p v w = B q (Causal.chartCoord p ⟨p, v⟩) (Causal.chartCoord p ⟨p, w⟩) := g.val_eq_coordIn hc1 hps
  have hn₁0 : n₁ ≠ 0 := fun h ↦ hn ((Causal.chartCoord_eq_zero (p := ⟨p, n⟩) hps).1 h)
  have hn₁n : B q n₁ n₁ = 0 := by rw [← hval]; exact hnn
  obtain ⟨n₂, hn₂n, h12⟩ := exists_null_partner hb hs.self_of_nhds hn₁0 hn₁n
  have hn₂0 : n₂ ≠ 0 := fun h ↦ by rw [h, map_zero] at h12; exact zero_ne_one h12
  obtain ⟨ξ, hξq, hξd, hξ⟩ := exists_null_coordinate hdim hm hBC hs hb hn₁0 hn₁n
  obtain ⟨η, hηq, hηd, hη⟩ := exists_null_coordinate hdim hm hBC hs hb hn₂0 hn₂n
  have h21 : B q n₂ n₁ = 1 := by rw [hs.self_of_nhds]; exact h12
  -- `(ξ, η)` is a chart near `q`
  have hbij : Function.Bijective ((fderiv ℝ ξ q).prod (fderiv ℝ η q)) := by
    have hsurj : Function.Surjective ((fderiv ℝ ξ q).prod (fderiv ℝ η q)) := fun z ↦
      ⟨z.1 • n₂ + z.2 • n₁, Prod.ext (by simp [hξd, h12, hn₁n]) (by simp [hηd, h21, hn₂n])⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (((fderiv ℝ ξ q).prod (fderiv ℝ η q) : E →L[ℝ] ℝ × ℝ) : E →ₗ[ℝ] ℝ × ℝ)) (by simp [hdim])).2 hsurj, hsurj⟩
  set A : E ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2) with hA
  have hA' : (A : E →L[ℝ] ℝ × ℝ) = (fderiv ℝ ξ q).prod (fderiv ℝ η q) := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hPC : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ (m + 1) (fun y ↦ (ξ y, η y)) y := by
    filter_upwards [hξ, hη] with y h1 h2 using h1.1.prodMk h2.1
  have hPd : HasStrictFDerivAt (fun y ↦ (ξ y, η y)) (A : E →L[ℝ] ℝ × ℝ) q := by
    rw [hA']
    exact (hξ.self_of_nhds.1.hasStrictFDerivAt hm0).prodMk (hη.self_of_nhds.1.hasStrictFDerivAt hm0)
  set Φ := hPd.toOpenPartialHomeomorph _ with hΦ
  have hΦc : (Φ : E → ℝ × ℝ) = fun y ↦ (ξ y, η y) := hPd.toOpenPartialHomeomorph_coe
  have hqΦ : q ∈ Φ.source := hPd.mem_toOpenPartialHomeomorph_source
  have hΦq : Φ q = 0 := by rw [hΦc]; exact Prod.ext hξq hηq
  have h0Φ : (0 : ℝ × ℝ) ∈ Φ.target := hΦq ▸ Φ.map_source hqΦ
  have hΦs : Φ.symm 0 = q := by rw [← hΦq]; exact Φ.left_inv hqΦ
  have hΦt : Tendsto Φ.symm (𝓝 0) (𝓝 q) := by have := Φ.continuousAt_symm h0Φ; rwa [ContinuousAt, hΦs] at this
  have hΦi : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ (m + 1) Φ.symm z := by
    have h1 : ∀ᶠ y in 𝓝 q, fderiv ℝ (fun y ↦ (ξ y, η y)) y ∈ range ((↑) : (E ≃L[ℝ] ℝ × ℝ) → E →L[ℝ] ℝ × ℝ) := by
      have h2 : ContinuousAt (fderiv ℝ (fun y ↦ (ξ y, η y))) q := (hPC.self_of_nhds.fderiv_right (m := m) le_rfl).continuousAt
      refine h2.eventually ?_
      rw [hPd.hasFDerivAt.fderiv]
      exact A.nhds
    filter_upwards [hΦt.eventually h1, hΦt.eventually hPC, Φ.open_target.mem_nhds h0Φ] with z ⟨A', h3⟩ h4 h5
    refine Φ.contDiffAt_symm (f₀' := A') h5 ?_ (by rw [hΦc]; exact h4)
    rw [hΦc, h3]
    exact (h4.differentiableAt hm0).hasFDerivAt
  -- the coefficients
  have hinv : ∀ᶠ y in 𝓝 q, (B y).IsInvertible := by
    filter_upwards [e.open_target.mem_nhds hqt] with y hy using g.isInvertible_coordIn hc1 hy
  have hDC : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ m (dProd B ξ η) y := by
    filter_upwards [hξ, hη, hBC, hinv] with y h1 h2 h3 h4
    exact (h1.1.fderiv_right (m := m) le_rfl).clm_apply (((h4.contDiffAt_map_inverse (n := m)).comp y (h3.of_le hmle)).clm_apply
      (h2.1.fderiv_right (m := m) le_rfl))
  have hDq : dProd B ξ η q = 1 := by
    have h1 : (B q).inverse (B q n₂) = n₂ := hb.inverse_apply_eq.2 rfl
    rw [dProd, hηd, h1, hξd, h12]
  have hD0 : ∀ᶠ y in 𝓝 q, dProd B ξ η y ≠ 0 := hDC.self_of_nhds.continuousAt.eventually_ne (by rw [hDq]; exact one_ne_zero)
  have hXC : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ m (chartField X p) y := by
    filter_upwards [e.open_target.mem_nhds hqt] with y hy using contDiffAt_chartField hX p hy
  have haC : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ m (fun y ↦ a (e.symm y)) y := by
    filter_upwards [e.open_target.mem_nhds hqt] with y hy
    exact Metric.contDiffAt_comp_symm (IsManifold.chart_mem_maximalAtlas p) hy (ha _)
  have key : ∀ F : E → ℝ, (∀ᶠ y in 𝓝 q, ContDiffAt ℝ m F y) → ∃ α : ℝ × ℝ → ℝ, (∀ᶠ z in 𝓝 0, ContDiffAt ℝ m α z) ∧
      ∀ᶠ y in 𝓝 q, F y = -(2 * dProd B ξ η y * α (ξ y, η y)) := fun F hF ↦ by
    refine ⟨fun z ↦ -(F (Φ.symm z)) / (2 * dProd B ξ η (Φ.symm z)), ?_, ?_⟩
    · filter_upwards [hΦt.eventually hF, hΦt.eventually hDC, hΦt.eventually hD0, hΦi] with z z1 z2 z3 z4
      exact ((z1.comp z (z4.of_le hmle)).neg).div (contDiffAt_const.mul (z2.comp z (z4.of_le hmle))) (mul_ne_zero two_ne_zero z3)
    · filter_upwards [hD0, Φ.open_source.mem_nhds hqΦ] with y h1 h2
      have h3 : Φ.symm (ξ y, η y) = y := by have := Φ.left_inv h2; rwa [hΦc] at this
      simp only [h3]
      field_simp
  obtain ⟨α, hα, eα⟩ := key (fun y ↦ fderiv ℝ ξ y (chartField X p y)) (by
    filter_upwards [hξ, hXC] with y h1 h2 using (h1.1.fderiv_right (m := m) le_rfl).clm_apply h2)
  obtain ⟨β, hβ, eβ⟩ := key (fun y ↦ fderiv ℝ η y (chartField X p y)) (by
    filter_upwards [hη, hXC] with y h1 h2 using (h1.1.fderiv_right (m := m) le_rfl).clm_apply h2)
  obtain ⟨γ, hγ, eγ⟩ := key _ haC
  obtain ⟨r, hr, hball⟩ := _root_.Metric.eventually_nhds_iff_ball.1 (hα.and (hβ.and hγ))
  refine hasSolutionAcross_of_pair (ξ := ξ) (η := η) (α := α) (β := β) (γ := γ) (hg.of_le le_add_self) hk hkm (hξ.mono fun y h ↦ h.1.of_le hkm)
    (hη.mono fun y h ↦ h.1.of_le hkm) hξq hηq hbij.2 (hξ.mono fun y h ↦ h.2.1) (hη.mono fun y h ↦ h.2.1) hr
    (fun z hz ↦ (hball z hz).1.contDiffWithinAt) (fun z hz ↦ (hball z hz).2.1.contDiffWithinAt) (fun z hz ↦ (hball z hz).2.2.contDiffWithinAt)
    ?_ ?_ eγ fun z ↦ ?_
  · filter_upwards [hξ, eα] with y h1 h2
    rw [h1.2.2, zero_add]; exact h2
  · filter_upwards [hη, eβ] with y h1 h2
    rw [h1.2.2, zero_add]; exact h2
  · rw [hval]
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (Causal.chartCoord p ⟨p, z⟩)) hξd.symm

end Main

end Lorentz
