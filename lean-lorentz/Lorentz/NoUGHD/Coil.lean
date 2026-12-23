import Lorentz.NoUGHD.Conformal
import Lorentz.NoUGHD.Plane

/-!
# The equation of the logarithmic spiral in every dimension, and its solutions

Programme target T-loc-quasilinear-no-ughd (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.** A tool for
`Lorentz.NoUGHD.Dimension`.

`V ≃ ℂ × X`, `X` an inner product space; `P : V → ℂ` the projection. The equation is `g^{μν}(u, du) ∂_μ ∂_ν u = 0`,
`g(a, p) = χ(|p|² e^a) spiralG(a) + 3 (π/6)² e^a |dy|²` (`coilG`), `|p|` the norm of `p` on the plane, `χ = coilCut` smooth, positive, `χ(s) = s` for
`s ≥ e^{-2π}`. It is smooth and Lorentz metric valued for all `(a, p)`: `contDiff_coilG`, `coilG_isLorentzForm`.

A branch `u` of the polar angle of `P(v)` is a solution (`coilU_equation`): `D²u` has only components in the plane, where it is trace-free. There `|du|² = 1/r²`, so
`g(u, du) = e^u (r⁻² spiralG(u) + 3 (π/6)² |dy|²)`; the choice of the factors makes it conformal to Minkowski's metric in the variables `(t, x, y)`
(`field_coilU`), so its causality is known. A plain product `spiralG(u) + |dy|²` solves the same equation but is not conformally flat.

`coilG_not_subluminal`, `coilG_not_superluminal`: for no flat Lorentzian metric is the equation subluminal or superluminal.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

/-! ### A cut-off -/

/-- Smooth, positive, equal to `s` for `s ≥ e^{-2π}`. -/
def coilCut (s : ℝ) : ℝ :=
  s * Real.smoothTransition (s * Real.exp (2 * Real.pi)) + (1 - Real.smoothTransition (s * Real.exp (2 * Real.pi)))

theorem contDiff_coilCut : ContDiff ℝ ∞ coilCut := by
  have h : ContDiff ℝ ∞ fun s : ℝ ↦ Real.smoothTransition (s * Real.exp (2 * Real.pi)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.mul contDiff_const)
  exact (contDiff_id.mul h).add (contDiff_const.sub h)

theorem coilCut_pos (s : ℝ) : 0 < coilCut s := by
  have he := Real.exp_pos (2 * Real.pi)
  unfold coilCut
  rcases le_or_gt s 0 with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs he.le)]; norm_num
  · have h0 := Real.smoothTransition.pos_of_pos (mul_pos hs he)
    have h1 := Real.smoothTransition.le_one (s * Real.exp (2 * Real.pi))
    nlinarith [mul_pos hs h0]

theorem coilCut_eq {s : ℝ} (hs : Real.exp (-(2 * Real.pi)) ≤ s) : coilCut s = s := by
  have h : 1 ≤ s * Real.exp (2 * Real.pi) := by
    have := mul_le_mul_of_nonneg_right hs (Real.exp_pos (2 * Real.pi)).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  rw [coilCut, Real.smoothTransition.one_of_one_le h]; ring

/-! ### The equation -/

section Equation

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type v} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (L : V ≃L[ℝ] ℂ × X)

/-- The component in the plane. -/
def coilP : V →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ X ∘L (L : V →L[ℝ] ℂ × X)

/-- The other components. -/
def coilY : V →L[ℝ] X := ContinuousLinearMap.snd ℝ ℂ X ∘L (L : V →L[ℝ] ℂ × X)

theorem coilP_apply (v : V) : coilP L v = (L v).1 := rfl

theorem coilY_apply (v : V) : coilY L v = (L v).2 := rfl

/-- The square of the norm of `p` on the plane: `p(∂₁)² + p(∂₂)²`. -/
def coilSq (p : V →L[ℝ] ℝ) : ℝ := p (L.symm (1, 0)) ^ 2 + p (L.symm (Complex.I, 0)) ^ 2

/-- The pull-back of a form by `P`, as a function of the form. -/
def pullForm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (P : A →L[ℝ] B) (b : B →L[ℝ] B →L[ℝ] ℝ) : A →L[ℝ] A →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ A B ℝ).flip P ∘L (b ∘L P)

@[simp] theorem pullForm_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (P : A →L[ℝ] B) (b : B →L[ℝ] B →L[ℝ] ℝ) (v w : A) : pullForm P b v w = b (P v) (P w) := rfl

theorem contDiff_pullForm {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (P : A →L[ℝ] B) : ContDiff ℝ ∞ (pullForm P) := by
  have h1 : ContDiff ℝ ∞ fun b : B →L[ℝ] B →L[ℝ] ℝ ↦ b ∘L P := contDiff_id.clm_comp contDiff_const
  exact (contDiff_const (c := (ContinuousLinearMap.compL ℝ A B ℝ).flip P)).clm_comp h1

theorem contDiff_spiralG_zero : ContDiff ℝ ∞ fun a : ℝ ↦ spiralG a 0 := by
  have h : ContDiff ℝ ∞ fun a : ℝ ↦ Complex.exp (-(2 * (a : ℂ) * Complex.I)) :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).neg.cexp
  unfold spiralG
  exact ((contDiff_const (c := ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM)).clm_comp
    ((contDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)).clm_comp ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp h))).neg

/-- **The metric**: `g(a, p) = χ(|p|² e^a) spiralG(a) + 3 (π/6)² e^a |dy|²` on `V = ℂ × X`, `|p|` the norm of `p` on the plane. -/
def coilG (a : ℝ) (p : V →L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  coilCut (coilSq L p * Real.exp a) • pullForm (coilP L) (spiralG a 0) +
    (3 * (Real.pi / 6) ^ 2 * Real.exp a) • pullForm (coilY L) (innerForm X)

theorem coilG_apply (a : ℝ) (p : V →L[ℝ] ℝ) (v w : V) : coilG L a p v w =
    coilCut (coilSq L p * Real.exp a) * spiralG a 0 (L v).1 (L w).1 + 3 * (Real.pi / 6) ^ 2 * Real.exp a * inner ℝ (L v).2 (L w).2 := rfl

theorem contDiff_coilG : ContDiff ℝ ∞ (fun q : ℝ × (V →L[ℝ] ℝ) ↦ coilG L q.1 q.2) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × (V →L[ℝ] ℝ) ↦ coilSq L q.2 := by
    have h : ∀ v : V, ContDiff ℝ ∞ fun q : ℝ × (V →L[ℝ] ℝ) ↦ q.2 v := fun v ↦ contDiff_snd.clm_apply contDiff_const
    exact ((h _).pow 2).add ((h _).pow 2)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × (V →L[ℝ] ℝ) ↦ Real.exp q.1 := contDiff_fst.exp
  have h4 : ContDiff ℝ ∞ fun a : ℝ ↦ pullForm (coilP L) (spiralG a 0) := (contDiff_pullForm (coilP L)).comp contDiff_spiralG_zero
  have h5 : ContDiff ℝ ∞ fun q : ℝ × (V →L[ℝ] ℝ) ↦ coilCut (coilSq L q.2 * Real.exp q.1) := contDiff_coilCut.comp (h1.mul h2)
  have h6 : ContDiff ℝ ∞ fun q : ℝ × (V →L[ℝ] ℝ) ↦ 3 * (Real.pi / 6) ^ 2 * Real.exp q.1 := contDiff_const.mul h2
  exact (h5.smul (h4.comp contDiff_fst)).add (h6.smul contDiff_const)

/-- `g` is Lorentz metric valued. -/
theorem coilG_isLorentzForm (a : ℝ) (p : V →L[ℝ] ℝ) : IsLorentzForm (coilG L a p) := by
  have hc := coilCut_pos (coilSq L p * Real.exp a)
  have hk : 0 < 3 * (Real.pi / 6) ^ 2 * Real.exp a := by positivity
  have hs := spiralG_isLorentzForm a 0
  obtain ⟨t, h1, h2⟩ := hs.signature
  refine ⟨fun v w ↦ by rw [coilG_apply, coilG_apply, hs.symm, real_inner_comm], L.symm (t, 0), ?_, fun v hv hv0 ↦ ?_⟩
  · rw [coilG_apply, L.apply_symm_apply]
    simp only [inner_zero_left, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg hc h1
  · rw [coilG_apply, L.apply_symm_apply] at hv
    simp only [inner_zero_left, mul_zero, add_zero] at hv
    have hv := (mul_eq_zero.1 hv).resolve_left hc.ne'
    rw [coilG_apply]
    have h3 : 0 ≤ inner ℝ (L v).2 (L v).2 := real_inner_self_nonneg
    by_cases h0 : (L v).1 = 0
    · have h4 : (L v).2 ≠ 0 := fun h ↦ hv0 (L.injective (by rw [map_zero]; exact Prod.ext h0 h))
      rw [h0]
      simpa using mul_pos hk (real_inner_self_pos.2 h4)
    · exact add_pos_of_pos_of_nonneg (mul_pos hc (h2 _ hv h0)) (mul_nonneg hk.le h3)

/-- **The equation is subluminal for no flat Lorentzian metric `m`.** -/
theorem coilG_not_subluminal {m : V →L[ℝ] V →L[ℝ] ℝ} (hm : IsLorentzForm m) :
    ∃ (a : ℝ) (p : V →L[ℝ] ℝ) (v : V), v ≠ 0 ∧ coilG L a p v v ≤ 0 ∧ 0 < m v v := by
  obtain ⟨t, -, hpos⟩ := hm.signature
  obtain ⟨z, hz0, hz⟩ : ∃ z : ℂ, z ≠ 0 ∧ m t (L.symm (z, 0)) = 0 := by
    let f : ℂ →L[ℝ] ℝ := m t ∘L (L.symm : ℂ × X →L[ℝ] V) ∘L ContinuousLinearMap.inl ℝ ℂ X
    exact exists_ne_zero_apply_eq_zero f
  have hv0 : L.symm (z, 0) ≠ 0 := fun h ↦ hz0 (congrArg Prod.fst (L.symm.injective (h.trans (map_zero L.symm).symm)))
  refine ⟨z.arg, 0, L.symm (z, 0), hv0, ?_, hpos _ hz hv0⟩
  rw [coilG_apply, L.apply_symm_apply, spiralG_arg]
  simp only [inner_zero_left, mul_zero, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (coilCut_pos _).le (neg_nonpos.2 (sq_nonneg _))

/-- **The equation is superluminal for no flat Lorentzian metric `m`.** -/
theorem coilG_not_superluminal {m : V →L[ℝ] V →L[ℝ] ℝ} (hm : IsLorentzForm m) :
    ∃ (a : ℝ) (p : V →L[ℝ] ℝ) (v : V), v ≠ 0 ∧ m v v ≤ 0 ∧ 0 < coilG L a p v v := by
  obtain ⟨t, ht, -⟩ := hm.signature
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht
  refine ⟨(L t).1.arg - Real.pi / 2, 0, t, ht0, ht.le, ?_⟩
  rw [coilG_apply, spiralG_arg_sub]
  have hk : 0 < 3 * (Real.pi / 6) ^ 2 * Real.exp ((L t).1.arg - Real.pi / 2) := by positivity
  have hc := coilCut_pos (coilSq L (0 : V →L[ℝ] ℝ) * Real.exp ((L t).1.arg - Real.pi / 2))
  by_cases h0 : (L t).1 = 0
  · have h4 : (L t).2 ≠ 0 := fun h ↦ ht0 (L.injective (by rw [map_zero]; exact Prod.ext h0 h))
    exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (sq_nonneg _)) (mul_pos hk (real_inner_self_pos.2 h4))
  · exact add_pos_of_pos_of_nonneg (mul_pos hc (pow_pos (norm_pos_iff.2 h0) 2)) (mul_nonneg hk.le real_inner_self_nonneg)

/-! ### The solution -/

/-- The angle, as a function on `V`. -/
def coilU (a b : ℝ) (v : V) : ℝ := spiralU a b (coilP L v)

variable {a b : ℝ} (h : b ≤ a + 4) {q : ℝ × ℝ} (hq : q ∈ band ℝ a b) {z : V} (hz : coilP L z = spiralMap q)
include h hq hz

theorem coilU_contDiffAt : ContDiffAt ℝ ∞ (coilU L a b) z :=
  ContDiffAt.comp (g := spiralU a b) z (by rw [hz]; exact spiralU_contDiffAt h hq) (coilP L).contDiff.contDiffAt

theorem coilU_fderiv_eventuallyEq :
    fderiv ℝ (coilU L a b) =ᶠ[𝓝 z] fun v ↦ fderiv ℝ (spiralU a b) (coilP L v) ∘L coilP L := by
  have h1 : ∀ᶠ v in 𝓝 z, coilP L v ∈ spiralDom a b :=
    (coilP L).continuous.continuousAt.eventually ((spiralDom a b).isOpen.mem_nhds (by rw [hz]; exact ⟨q, hq, rfl⟩))
  filter_upwards [h1] with v hv
  obtain ⟨r, hr, hrv⟩ := hv
  have h2 : DifferentiableAt ℝ (spiralU a b) (coilP L v) := by
    rw [← hrv]; exact (spiralU_contDiffAt h hr).differentiableAt (by simp)
  exact (h2.hasFDerivAt.comp v (coilP L).hasFDerivAt).fderiv

theorem coilU_fderiv_fderiv (v w : V) : fderiv ℝ (fderiv ℝ (coilU L a b)) z v w =
    fderiv ℝ (fderiv ℝ (spiralU a b)) (spiralMap q) (coilP L v) (coilP L w) := by
  rw [(coilU_fderiv_eventuallyEq L h hq hz).fderiv_eq]
  have h1 : HasFDerivAt (fderiv ℝ (spiralU a b)) (fderiv ℝ (fderiv ℝ (spiralU a b)) (spiralMap q)) (coilP L z) := by
    rw [hz]
    exact (((spiralU_contDiffAt h hq).fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fun v ↦ fderiv ℝ (spiralU a b) (coilP L v)) _ z := h1.comp z (coilP L).hasFDerivAt
  have h3 := ((ContinuousLinearMap.compL ℝ V ℂ ℝ).flip (coilP L)).hasFDerivAt.comp z h2
  have h4 : fderiv ℝ (fun v ↦ fderiv ℝ (spiralU a b) (coilP L v) ∘L coilP L) z = _ := h3.fderiv
  rw [h4]
  rfl

theorem coilU_apply : coilU L a b z = (spiralLog q).im := by rw [coilU, hz, spiralU_map h hq]

/-- `|du|² = 1/r²`. -/
theorem coilSq_coilU : coilSq L (fderiv ℝ (coilU L a b) z) = (Complex.normSq (spiralMap q))⁻¹ := by
  have e : ∀ c : ℂ, coilP L (L.symm (c, 0)) = c := fun c ↦ by rw [coilP_apply, L.apply_symm_apply]
  rw [coilSq, (coilU_fderiv_eventuallyEq L h hq hz).self_of_nhds]
  beta_reduce
  rw [hz, (spiralU_fderiv_eventuallyEq h hq).self_of_nhds]
  simp only [ContinuousLinearMap.comp_apply, e, ContinuousLinearMap.mul_apply', Complex.imCLM_apply, mul_one]
  rw [← Complex.normSq_inv, Complex.normSq_apply]
  simp
  ring

theorem coilU_cut (hb : b ≤ 4) :
    coilCut (coilSq L (fderiv ℝ (coilU L a b) z) * Real.exp (coilU L a b z)) * Complex.normSq (spiralMap q) = Real.exp (spiralLog q).im := by
  have h0 : 0 < Complex.normSq (spiralMap q) := Complex.normSq_pos.2 (Complex.exp_ne_zero _)
  have e : Complex.normSq (spiralMap q) = Real.exp (2 * (spiralLog q).re) := by
    rw [Complex.normSq_eq_norm_sq, spiralMap, Complex.norm_exp, ← Real.exp_nat_mul]; norm_num
  rw [coilSq_coilU L h hq hz, coilU_apply L h hq hz, coilCut_eq]
  · field_simp
  · rw [e, ← Real.exp_neg, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : q.1 < b := hq.2
    simp only [spiralLog]
    nlinarith [Real.pi_pos]

/-- The metric of the solution: conformal to `-dt² + dx² + |dy|²`. -/
theorem field_coilU (hb : b ≤ 4) {v w : V} {v' w' : ℝ × ℝ} (hv : coilP L v = spiralMap q * spiralLog v')
    (hw : coilP L w = spiralMap q * spiralLog w') : field (coilG L) (coilU L a b) z v w =
      3 * (Real.pi / 6) ^ 2 * Real.exp (spiralLog q).im * (minkowskiForm ℝ v' w' + inner ℝ (L v).2 (L w).2) := by
  have h1 := coilU_cut L h hq hz hb
  have h2 := field_spiral h hq (spiralLog v') (spiralLog w')
  change spiralG (spiralU a b (spiralMap q)) 0 _ _ = _ at h2
  rw [spiralU_map h hq] at h2
  change coilG L (coilU L a b z) (fderiv ℝ (coilU L a b) z) v w = _
  rw [coilG_apply]
  rw [← coilP_apply, ← coilP_apply, hv, hw, ← h1]
  nth_rewrite 2 [coilU_apply L h hq hz]
  rw [h2, coilU_apply L h hq hz, ← mul_neg, spiralLog_mul_re]
  rw [coilU_apply L h hq hz] at h1
  linear_combination (3 * (Real.pi / 6) ^ 2 * inner ℝ (L v).2 (L w).2) * (-h1)

/-- **The angle solves `g^{μν}(u, du) ∂_μ ∂_ν u = 0`.** -/
theorem coilU_equation [FiniteDimensional ℝ V] :
    formTrace (field (coilG L) (coilU L a b) z) (fderiv ℝ (fderiv ℝ (coilU L a b)) z) = 0 := by
  set c := coilCut (coilSq L (fderiv ℝ (coilU L a b) z) * Real.exp (coilU L a b z)) with hc
  have hc0 : c ≠ 0 := (coilCut_pos _).ne'
  set T := fderiv ℝ (fderiv ℝ (spiralU a b)) (spiralMap q) with hT
  have e0 : field spiralG (spiralU a b) (spiralMap q) = spiralG (coilU L a b z) 0 := by
    rw [coilU_apply L h hq hz, ← spiralU_map h hq]; rfl
  set R := raise (field spiralG (spiralU a b) (spiralMap q)) T with hR
  have hr : ∀ v, raise (field (coilG L) (coilU L a b) z) (fderiv ℝ (fderiv ℝ (coilU L a b)) z) v = L.symm (c⁻¹ • R (coilP L v), 0) := fun v ↦ by
    refine (eq_raise (coilG_isLorentzForm L _ _).isInvertible fun w ↦ ?_).symm
    rw [coilG_apply, L.apply_symm_apply, coilU_fderiv_fderiv L h hq hz, ← hT, ← hc,
      ← raise_spec (spiralG_isLorentzForm _ _).isInvertible (b := field spiralG (spiralU a b) (spiralMap q)) T, ← hR, e0]
    simp only [map_smul, smul_apply, smul_eq_mul, inner_zero_left, mul_zero, add_zero, coilP_apply]
    field_simp
  have e1 : (raise (field (coilG L) (coilU L a b) z) (fderiv ℝ (fderiv ℝ (coilU L a b)) z) : V →ₗ[ℝ] V) =
      ((L.symm : ℂ × X →ₗ[ℝ] V) ∘ₗ LinearMap.inl ℝ ℂ X) ∘ₗ ((c⁻¹ • (R : ℂ →ₗ[ℝ] ℂ)) ∘ₗ (coilP L : V →ₗ[ℝ] ℂ)) := by
    ext v; exact hr v
  haveI : FiniteDimensional ℝ (ℂ × X) := L.toLinearEquiv.finiteDimensional
  rw [formTrace, e1, LinearMap.trace_comp_comm']
  have e2 : ((c⁻¹ • (R : ℂ →ₗ[ℝ] ℂ)) ∘ₗ (coilP L : V →ₗ[ℝ] ℂ)) ∘ₗ ((L.symm : ℂ × X →ₗ[ℝ] V) ∘ₗ LinearMap.inl ℝ ℂ X) = c⁻¹ • (R : ℂ →ₗ[ℝ] ℂ) := by
    refine LinearMap.ext fun x ↦ ?_
    change c⁻¹ • R (L (L.symm (x, 0))).1 = c⁻¹ • R x
    rw [L.apply_symm_apply]
  rw [e2, map_smul]
  have := spiralU_equation h hq
  rw [formTrace] at this
  rw [hR, hT, this, smul_zero]

end Equation

end Quasilinear

end Lorentz
