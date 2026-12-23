import Lorentz.Constraints.Development

/-!
# Initial data that satisfy the vacuum constraint equations, and data that do not

Target T-lor-constraints (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 6: tests. No label is marked.

* `flatData_satisfiesVacuumConstraints`: the flat data `(F, ⟨·, ·⟩, 0)` satisfy them.
* `hyperboloidData_satisfiesVacuumConstraints`: so do **the data of the unit hyperboloid** of Minkowski space, for which `k̄ = ḡ ≠ 0`
  (`hyperboloidData_second`). `hyperboloid_scalarCurvature`: then `R̄ = -d(d-1)`, the value for hyperbolic space: a test of the signs.
* `flatDataWith k`: the data `(F, ⟨·, ·⟩, k)`. `flatDataWith_satisfies_iff`: the constraints are
  `(tr k)² = |k|²` and `div k = d tr k` for the usual derivatives.
* `umbilicData_satisfies_iff`: **`(F, ⟨·, ·⟩, c ⟨·, ·⟩)` satisfies them if and only if `c = 0` or `d ≤ 1`**: the first equation fails.
  `umbilicData_not_isGHD`: so it has no vacuum development.
* `shearData_hamiltonian`, `shearData_not_satisfies`: `k = ⟨a, x⟩ ⟨b, ·⟩ ⟨b, ·⟩`, `a ⟂ b`, satisfies the first equation and not the second.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none printed: these are instances | `F` a Euclidean space of finite dimension `d`, `d = 0` included unless it is said |

## SCOPE (disclosed)

* The data of the hyperboloid are not shown to have a globally hyperbolic development.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The flat data `(F, ⟨·, ·⟩, 0)` satisfy the vacuum constraint equations.** -/
theorem flatData_satisfiesVacuumConstraints : (flatData F).SatisfiesVacuumConstraints := (minkowski_isGHD F).satisfiesVacuumConstraints

/-! ### The hyperboloid -/

/-- **The data `(ḡ, k̄)` of the unit hyperboloid** `{t² - |x|² = 1, t > 0}` of Minkowski space. -/
def hyperboloidData : InitialData F (hyperboloidLevel F ∞ (by simp)).Carrier :=
  (hyperboloidLevel_isSpacelikeHypersurface (F := F) (m := ∞) (by simp)).initialData (minkowskiTime F) (minkowski_isCkMetric F ∞)
    (hyperboloidLevel F ∞ (by simp)).contMDiff_val

variable {F}

/-- `k̄ = ḡ` for the hyperboloid. -/
theorem hyperboloidData_second (p : (hyperboloidLevel F ∞ (by simp)).Carrier) (v w : TangentSpace 𝓘(ℝ, F) p) :
    (hyperboloidData F).second p v w = (hyperboloidData F).metric.inner p v w := hyperboloid_secondFundamentalForm p v w

/-- **The data of the hyperboloid satisfy the vacuum constraint equations**, with `k̄ = ḡ ≠ 0`. -/
theorem hyperboloidData_satisfiesVacuumConstraints : (hyperboloidData F).SatisfiesVacuumConstraints :=
  (hyperboloidLevel_isSpacelikeHypersurface (F := F) (m := ∞) (by simp)).satisfiesVacuumConstraints_initialData (minkowskiTime F)
    (minkowski_isCkMetric F ∞) (hyperboloidLevel F ∞ (by simp)).contMDiff_val (isRicciFlat_minkowski F)

/-- **The scalar curvature of the unit hyperboloid is `-d(d-1)`**, that of hyperbolic space. -/
theorem hyperboloid_scalarCurvature (p : (hyperboloidLevel F ∞ (by simp)).Carrier) :
    (hyperboloidData F).scalarCurvature p = -(finrank ℝ F * (finrank ℝ F - 1)) := by
  have h1 : formAt (hyperboloidData F).second p = formAt (hyperboloidData F).metric.inner p := by
    ext v w; exact hyperboloidData_second p v w
  have hi := InitialData.isInvertible_inner (D := hyperboloidData F) p
  have h2 := hyperboloidData_satisfiesVacuumConstraints.hamiltonian p
  rw [InitialData.normSq, InitialData.trace, h1, formTrace_self hi, formNormSq_self hi ((hyperboloidData F).metric.symm p)] at h2
  linarith

/-! ### Data on a flat space -/

/-- The data `(F, ⟨·, ·⟩, k)`. -/
def flatDataWith (k : F → F →L[ℝ] F →L[ℝ] ℝ) (hk : ContDiff ℝ ∞ k) (hs : ∀ x v w, k x v w = k x w v) : InitialData F F where
  metric := (flatData F).metric
  second := k
  second_symm := hs
  contMDiff_second := contMDiff_form hk

section FlatWith

variable {k : F → F →L[ℝ] F →L[ℝ] ℝ} (hk : ContDiff ℝ ∞ k) (hs : ∀ x v w, k x v w = k x w v)

omit [FiniteDimensional ℝ F] in
private theorem formIn_model (T : F → F →L[ℝ] F →L[ℝ] ℝ) (x : F) : formIn (K := F) (Sig := F) T (chartAt F x) = T := by
  funext y
  have h : Metric.dsymm (OpenPartialHomeomorph.refl F) y = .id ℝ F := mfderiv_id
  rw [chartAt_self_eq, formIn, h]; rfl

theorem isInvertible_innerForm : (innerForm F).IsInvertible :=
  isInvertible_of_pos fun _ hv ↦ real_inner_self_pos.2 hv

theorem raise_innerForm (l : F →L[ℝ] ℝ) (b : F) :
    raise (innerForm F) (l.smulRight (innerForm F b)) = l.smulRight b := by
  ext v
  refine (eq_raise isInvertible_innerForm fun w ↦ ?_).symm
  simp only [ContinuousLinearMap.smulRight_apply, map_smul, smul_apply, innerForm_apply]

theorem flatData_inner (x : F) : formAt (K := F) (flatData F).metric.inner x = innerForm F := by
  ext v w; exact flatData_metric F x v w

private theorem flat_metricIn (x : F) : (flatDataWith k hk hs).metricIn (chartAt F x) = fun _ ↦ innerForm F := by
  rw [InitialData.metricIn, formIn_model]
  exact funext flatData_inner

omit [FiniteDimensional ℝ F] in
private theorem flat_christoffel : christoffel (fun _ : F ↦ innerForm F) = fun _ ↦ 0 :=
  funext fun _ ↦ christoffel_of_eventuallyEq_const (B₀ := innerForm F) .rfl

theorem flatDataWith_scalarCurvature (x : F) : (flatDataWith k hk hs).scalarCurvature x = 0 := by
  rw [InitialData.scalarCurvature, flat_metricIn, scalarCurvIn, flat_christoffel, curvature_of_eventuallyEq_zero .rfl]
  have h1 : (ricciTrace (0 : F →L[ℝ] F →L[ℝ] F →L[ℝ] F)).toContinuousBilinearMap = 0 := by
    ext v w
    exact map_zero (LinearMap.trace ℝ F)
  rw [h1, formTrace_zero]

theorem flatDataWith_trace (x : F) : (flatDataWith k hk hs).trace x = formTrace (innerForm F) (k x) := by
  rw [InitialData.trace]
  change formTrace (formAt (flatData F).metric.inner x) _ = _
  rw [flatData_inner]; rfl

theorem flatDataWith_normSq (x : F) : (flatDataWith k hk hs).normSq x = formNormSq (innerForm F) (k x) := by
  rw [InitialData.normSq]
  change formNormSq (formAt (flatData F).metric.inner x) _ = _
  rw [flatData_inner]; rfl

/-- The divergence for the flat metric: `tr ((u, v) ↦ D_u k(v, w))`. -/
theorem flatDataWith_divergence (x w : F) : (flatDataWith k hk hs).divergence x w =
    formTrace (innerForm F) (((ContinuousLinearMap.compL ℝ F (F →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ w))) ∘L fderiv ℝ k x) := by
  change divIn (K := F) ((flatDataWith k hk hs).metricIn (chartAt F x)) (formIn (K := F) (Sig := F) k (chartAt F x)) (chartAt F x x) w = _
  rw [flat_metricIn, formIn_model, divIn_apply]
  congr 1
  ext u v
  rw [covDerivSlot_apply, covDerivForm_apply, flat_christoffel]
  simp

theorem flatDataWith_dTrace (x w : F) : (flatDataWith k hk hs).dTrace x w = fderiv ℝ (fun y ↦ formTrace (innerForm F) (k y)) x w := by
  have h1 : (flatDataWith k hk hs).trace = fun y ↦ formTrace (innerForm F) (k y) := funext (flatDataWith_trace hk hs)
  rw [InitialData.dTrace, h1, mfderiv_eq_fderiv]; rfl

/-- **The constraint equations for `(F, ⟨·, ·⟩, k)`**: `(tr k)² = |k|²` and `Σ_i D_i k(e_i, w) = D_w (tr k)`. -/
theorem flatDataWith_satisfies_iff : (flatDataWith k hk hs).SatisfiesVacuumConstraints ↔
    (∀ x, formTrace (innerForm F) (k x) ^ 2 = formNormSq (innerForm F) (k x)) ∧
      ∀ x w, formTrace (innerForm F) (((ContinuousLinearMap.compL ℝ F (F →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ w))) ∘L
        fderiv ℝ k x) = fderiv ℝ (fun y ↦ formTrace (innerForm F) (k y)) x w := by
  constructor
  · refine fun h ↦ ⟨fun x ↦ ?_, fun x w ↦ ?_⟩
    · have := h.hamiltonian x
      rw [flatDataWith_scalarCurvature, flatDataWith_trace, flatDataWith_normSq] at this
      linarith
    · have := h.momentum x w
      rw [flatDataWith_divergence, flatDataWith_dTrace] at this
      exact sub_eq_zero.1 this
  · refine fun h ↦ ⟨fun x ↦ ?_, fun x w ↦ ?_⟩
    · rw [flatDataWith_scalarCurvature, flatDataWith_trace, flatDataWith_normSq, h.1]; ring
    · rw [flatDataWith_divergence, flatDataWith_dTrace]
      exact sub_eq_zero.2 (h.2 x w)

end FlatWith

/-! ### Data that do not satisfy the constraints -/

variable (F) in
/-- **The data `(F, ⟨·, ·⟩, c ⟨·, ·⟩)`.** -/
def umbilicData (c : ℝ) : InitialData F F :=
  flatDataWith (fun _ ↦ c • innerForm F) contDiff_const fun _ v w ↦ congrArg (c * ·) (real_inner_comm w v)

/-- **The data `(F, ⟨·, ·⟩, c ⟨·, ·⟩)` satisfy the vacuum constraint equations if and only if `c = 0` or `d ≤ 1`.** -/
theorem umbilicData_satisfies_iff (c : ℝ) : (umbilicData F c).SatisfiesVacuumConstraints ↔ c = 0 ∨ finrank ℝ F ≤ 1 := by
  have hi := isInvertible_innerForm (F := F)
  have h1 : formTrace (innerForm F) (c • innerForm F) = c * finrank ℝ F := by rw [formTrace_smul, formTrace_self hi]
  have h2 : formNormSq (innerForm F) (c • innerForm F) = c ^ 2 * finrank ℝ F := by
    rw [formNormSq_smul, formNormSq_self hi fun v w ↦ real_inner_comm w v]
  rw [umbilicData, flatDataWith_satisfies_iff]
  simp only [h1, h2, fderiv_fun_const]
  constructor
  · rintro ⟨h, -⟩
    have h3 := h 0
    by_contra! hn
    have h4 : (1 : ℝ) < finrank ℝ F := by exact_mod_cast hn.2
    have h5 : 0 < c ^ 2 := (sq_pos_of_ne_zero hn.1)
    nlinarith [mul_pos h5 (mul_pos (zero_lt_one.trans h4) (sub_pos.2 h4))]
  · refine fun h ↦ ⟨fun _ ↦ ?_, fun x w ↦ by simp⟩
    rcases h with rfl | h
    · simp
    · interval_cases finrank ℝ F <;> simp

/-- **Data that do not satisfy the constraints exist**, in every dimension `d ≥ 2`, and have no vacuum development. -/
theorem umbilicData_not_isGHD {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {c : ℝ} (hc : c ≠ 0)
    (hd : 2 ≤ finrank ℝ F) {M : Type u} [TopologicalSpace M] (s : (vacuumPreGeometry E).Str M) (ι : F → M) :
    ¬ IsGHD (umbilicData F c) s ι := fun h ↦ by
  rcases (umbilicData_satisfies_iff c).1 h.satisfiesVacuumConstraints with h | h
  · exact hc h
  · omega

/-- **The data `(F, ⟨·, ·⟩, ⟨a, x⟩ ⟨b, ·⟩ ⟨b, ·⟩)`.** -/
def shearData (a b : F) : InitialData F F :=
  flatDataWith (fun x ↦ (inner ℝ a x) • (innerForm F b).smulRight (innerForm F b))
    ((innerForm F a).contDiff.smul contDiff_const) fun x v w ↦ by
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerForm_apply, smul_eq_mul]; ring

theorem formTrace_rankOne (l : F →L[ℝ] ℝ) (b : F) : formTrace (innerForm F) (l.smulRight (innerForm F b)) = l b := by
  rw [formTrace, raise_innerForm]
  exact LinearMap.trace_smulRight (l : F →ₗ[ℝ] ℝ) b

/-- **The first constraint equation holds for `k = ⟨a, x⟩ ⟨b, ·⟩ ⟨b, ·⟩`.** -/
theorem shearData_hamiltonian (a b x : F) :
    (shearData a b).scalarCurvature x - (shearData a b).normSq x + (shearData a b).trace x ^ 2 = 0 := by
  have h1 : formNormSq (innerForm F) ((innerForm F b).smulRight (innerForm F b)) = inner ℝ b b ^ 2 := by
    rw [formNormSq_of_symm fun v w ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerForm_apply, smul_eq_mul]; ring, raise_innerForm]
    have h2 : (((innerForm F b).smulRight b : F →L[ℝ] F) : F →ₗ[ℝ] F) ∘ₗ (((innerForm F b).smulRight b : F →L[ℝ] F) : F →ₗ[ℝ] F) =
        ((inner ℝ b b • innerForm F b : F →L[ℝ] ℝ) : F →ₗ[ℝ] ℝ).smulRight b := by
      ext v
      change inner ℝ b (inner ℝ b v • b) • b = (inner ℝ b b * inner ℝ b v) • b
      rw [real_inner_smul_right, mul_comm]
    rw [h2, LinearMap.trace_smulRight]
    change inner ℝ b b * inner ℝ b b = _
    ring
  rw [shearData, flatDataWith_scalarCurvature, flatDataWith_trace, flatDataWith_normSq, formTrace_smul, formNormSq_smul, h1,
    formTrace_rankOne]
  change 0 - _ + (_ * inner ℝ b b) ^ 2 = 0
  ring

/-- **The second constraint equation fails** for `k = ⟨a, x⟩ ⟨b, ·⟩ ⟨b, ·⟩`, `a ⟂ b`, both nonzero: `div k = 0` and
`d(tr k) = |b|² ⟨a, ·⟩`. -/
theorem shearData_not_satisfies {a b : F} (hab : inner ℝ a b = 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ (shearData a b).SatisfiesVacuumConstraints := by
  intro h
  have h1 := (flatDataWith_satisfies_iff _ _).1 h |>.2 0 a
  have h2 : HasFDerivAt (fun x : F ↦ (inner ℝ a x) • (innerForm F b).smulRight (innerForm F b))
      ((innerForm F a).smulRight ((innerForm F b).smulRight (innerForm F b))) 0 := (innerForm F a).hasFDerivAt.smul_const _
  have h3 : HasFDerivAt (fun x : F ↦ formTrace (innerForm F) ((inner ℝ a x) • (innerForm F b).smulRight (innerForm F b)))
      ((innerForm F a).smulRight (inner ℝ b b)) 0 := by
    refine ((innerForm F a).hasFDerivAt.smul_const (inner ℝ b b)).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    change formTrace _ _ = inner ℝ a x • inner ℝ b b
    rw [formTrace_smul, formTrace_rankOne]; rfl
  rw [h2.fderiv, h3.fderiv] at h1
  have h4 : (ContinuousLinearMap.compL ℝ F (F →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ a)) ∘L
      ((innerForm F a).smulRight ((innerForm F b).smulRight (innerForm F b))) = 0 := by
    ext u v
    simp [real_inner_comm a b, hab]
  rw [h4, formTrace_zero] at h1
  have h5 : inner ℝ a a * inner ℝ b b = (0 : ℝ) := h1.symm
  rcases mul_eq_zero.1 h5 with h | h
  · exact ha (inner_self_eq_zero.1 h)
  · exact hb (inner_self_eq_zero.1 h)

end Lorentz
