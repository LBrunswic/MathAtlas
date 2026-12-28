import Lorentz.OdeDependence.Names
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The variational equation, stationary points, linear fields

`f` is a vector field of class `C¹` on an open subset `U` of a real Banach space, and `flow f U` its
maximal flow (`ODE.flow`, module `Causal.OdeDependence.Flow`).

## Main results

* `ODE.hasDerivAt_fderiv_flow`: the variational equation. For `J t = D_x Φ (t, x)`,
  `t ↦ J t h` has derivative `f' (Φ (t, x)) (J t h)`, and `J 0 = 1` (`ODE.fderiv_flow_zero`). It
  holds for `f` of class `C¹`, where `J` itself is only continuous in `x`.
* `ODE.hasStrictFDerivAt_flow`: the total derivative, `(s, h) ↦ s • f (Φ (t, x)) + J t h`.
* `ODE.flow_eq_of_eq_zero`, `ODE.fderiv_flow_of_eq_zero`: at a zero `x₀` of `f` the flow is defined
  for all times and constant, and `D_x Φ (t, x₀) = exp (t • f' x₀)`.
* `ODE.flow_clm`: the flow of a continuous linear map `A` is `(t, x) ↦ exp (t • A) x`, on the whole
  of `ℝ × E`.
* `ODE.mem_flowDomain_sq`, `ODE.flow_sq`: for `f x = x ^ 2` on `ℝ` the domain is `{t * x < 1}` and
  the flow `x / (1 - t * x)`. The solutions blow up in finite time, and the domain sees it.

## SCOPE (disclosed)

Target T-lor-ode-dependence (no paper, no label). The derivative of `t ↦ J t` is stated for each
vector `h`, not for the operator norm.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Metric Filter Topology ContinuousMap
open scoped ContDiff

universe u

namespace ODE

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : E → E} {U : Set E}

/-- The derivative in the initial point of the solutions on `[0, 1]`, and its integral equation. -/
theorem exists_fderiv_family (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {p : ℝ × E}
    (hp : p ∈ flowDomain f U) :
    ∃ D : E →L[ℝ] C(Icc (0 : ℝ) 1, E),
      (∀ τ : Icc (0 : ℝ) 1, HasFDerivAt (fun y => flow f U (τ * p.1, y))
        (ContinuousMap.evalCLM ℝ τ ∘L D) p.2) ∧
      ∀ (h : E) (τ : Icc (0 : ℝ) 1), D h τ = h + p.1 • ∫ σ in (0 : ℝ)..τ,
        fderiv ℝ f (iccExt ⟨fun σ : Icc (0 : ℝ) 1 => flow f U (σ * p.1, p.2),
          (isUnitCurve_flow hU hf hp).continuousOn.restrict⟩ σ) (iccExt (D h) σ) := by
  obtain ⟨u, hu⟩ := id hp
  obtain ⟨ψ, hψ, hψ'⟩ := hu.exists_family (n := 1) one_ne_zero hU hf
  set γ₀ : C(Icc (0 : ℝ) 1, E) := ⟨fun σ : Icc (0 : ℝ) 1 => flow f U (σ * p.1, p.2),
    (isUnitCurve_flow hU hf hp).continuousOn.restrict⟩ with hγ₀
  have hev : ∀ᶠ y in 𝓝 p.2, (∀ t, ψ (p.1, y) t ∈ U) ∧ flowResidual f ((p.1, y), ψ (p.1, y)) = 0 :=
    (show ContinuousAt (fun y : E => (p.1, y)) p.2 by fun_prop).eventually hψ'
  have hflow : ∀ y, (∀ t, ψ (p.1, y) t ∈ U) ∧ flowResidual f ((p.1, y), ψ (p.1, y)) = 0 →
      ∀ τ : Icc (0 : ℝ) 1, flow f U (τ * p.1, y) = ψ (p.1, y) τ := fun y hy τ => by
    rw [← iccExt_coe]
    exact (isUnitCurve_of_flowResidual hf.continuousOn hy.1 hy.2).flow_mul_eq hU hf τ.2
  have hψγ : ψ p = γ₀ := by
    ext τ
    exact (hflow p.2 hev.self_of_nhds τ).symm
  have hD0 : HasFDerivAt ψ (fderiv ℝ ψ p) p :=
    (hψ.differentiableAt one_ne_zero).hasFDerivAt
  set D : E →L[ℝ] C(Icc (0 : ℝ) 1, E) := fderiv ℝ ψ p ∘L .inr ℝ ℝ E with hDdef
  have hD : HasFDerivAt (fun y => ψ (p.1, y)) D p.2 :=
    hD0.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  refine ⟨D, fun τ => ?_, fun h τ => ?_⟩
  · refine HasFDerivAt.congr_of_eventuallyEq
      ((ContinuousMap.evalCLM ℝ τ).hasFDerivAt.comp p.2 hD) ?_
    filter_upwards [hev] with y hy
    exact hflow y hy τ
  · have hmem : ∀ t, γ₀ t ∈ U := fun t => (isUnitCurve_flow hU hf hp).mem t t.2
    have hN : HasFDerivAt (nemytskii f) (applyCLM (nemytskii (fderiv ℝ f) γ₀)) (ψ (p.1, p.2)) := by
      rw [show ψ (p.1, p.2) = γ₀ from hψγ]
      exact hasFDerivAt_nemytskii hU hf hmem
    have h1 := (primitiveCLM (E := E)).hasFDerivAt.comp p.2 (hN.comp p.2 hD)
    have h2 := (hD.sub (ContinuousLinearMap.const (M := E) ℝ
      (Icc (0 : ℝ) 1)).hasFDerivAt).sub (h1.const_smul p.1)
    have h3 : HasFDerivAt (fun y => flowResidual f ((p.1, y), ψ (p.1, y)))
        (0 : E →L[ℝ] C(Icc (0 : ℝ) 1, E)) p.2 :=
      (hasFDerivAt_const _ _).congr_of_eventuallyEq (hev.mono fun y hy => hy.2)
    have h4 := congrArg (fun L => L h τ) (HasFDerivAt.unique h2 h3)
    have hext : iccExt (applyCLM (nemytskii (fderiv ℝ f) γ₀) (D h)) =
        fun σ => fderiv ℝ f (iccExt γ₀ σ) (iccExt (D h) σ) := by
      ext σ
      exact congrArg (fun L : E →L[ℝ] E => L (iccExt (D h) σ))
        (nemytskii_apply (hf.continuousOn_fderiv_of_isOpen hU le_rfl) hmem _)
    have h5 : D h τ - h - p.1 • primitiveCLM (applyCLM (nemytskii (fderiv ℝ f) γ₀) (D h)) τ = 0 :=
      h4
    rw [primitiveCLM_apply, hext] at h5
    rw [← sub_eq_zero, ← h5]
    abel

/-- The flow is differentiable in the initial point, on the whole of its domain. -/
theorem differentiableAt_flow_right (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {t : ℝ} {x : E}
    (hp : (t, x) ∈ flowDomain f U) : DifferentiableAt ℝ (fun y => flow f U (t, y)) x := by
  obtain ⟨D, hD, -⟩ := exists_fderiv_family hU hf hp
  simpa using (hD ⟨1, right_mem_Icc.2 zero_le_one⟩).differentiableAt

omit [CompleteSpace E] in
@[simp] theorem fderiv_flow_zero (x : E) :
    fderiv ℝ (fun y => flow f U (0, y)) x = ContinuousLinearMap.id ℝ E := by
  simp

/-- **The variational equation.** The derivative `J t` of the flow at time `t` in the initial point
satisfies `(J t h)' = f' (Φ (t, x)) (J t h)`. With `J 0 = 1` (`fderiv_flow_zero`) this determines
it. -/
theorem hasDerivAt_fderiv_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {t : ℝ} {x : E}
    (hp : (t, x) ∈ flowDomain f U) (h : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => flow f U (s, y)) x h)
      (fderiv ℝ f (flow f U (t, x)) (fderiv ℝ (fun y => flow f U (t, y)) x h)) t := by
  have hI : IsOpen {s : ℝ | (s, x) ∈ flowDomain f U} :=
    (isOpen_flowDomain hU hf).preimage (by fun_prop)
  refine hasDerivAt_of_forall_rescale
    (u := fun s => fderiv ℝ (fun y => flow f U (s, y)) x h)
    (w := fun s => fderiv ℝ f (flow f U (s, x)) (fderiv ℝ (fun y => flow f U (s, y)) x h)) hI
    (zero_mem_flowDomain.2 (mem_of_mem_flowDomain hp)) (fun s hs τ hτ => ?_) t hp
  obtain ⟨D, hD, hDeq⟩ := exists_fderiv_family hU hf hs
  set γ₀ : C(Icc (0 : ℝ) 1, E) := ⟨fun σ : Icc (0 : ℝ) 1 => flow f U (σ * s, x),
    (isUnitCurve_flow hU hf hs).continuousOn.restrict⟩ with hγ₀
  have hJ : ∀ τ ∈ Icc (0 : ℝ) 1, fderiv ℝ (fun y => flow f U (τ * s, y)) x h = iccExt (D h) τ := by
    intro τ hτ
    rw [iccExt_of_mem _ hτ, (hD ⟨τ, hτ⟩).fderiv]
    rfl
  have hγ : ∀ τ ∈ Icc (0 : ℝ) 1, iccExt γ₀ τ = flow f U (τ * s, x) := fun τ hτ => iccExt_of_mem _ hτ
  have hc : Continuous fun σ => fderiv ℝ f (iccExt γ₀ σ) (iccExt (D h) σ) :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous (continuous_iccExt γ₀)
      fun σ => (isUnitCurve_flow hU hf hs).mem _ (projIcc 0 1 zero_le_one σ).2).clm_apply
      (continuous_iccExt (D h))
  have h1 : HasDerivWithinAt (fun τ => h + s • ∫ σ in (0 : ℝ)..τ,
      fderiv ℝ f (iccExt γ₀ σ) (iccExt (D h) σ))
      (s • fderiv ℝ f (iccExt γ₀ τ) (iccExt (D h) τ)) (Icc 0 1) τ :=
    (((hc.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_smul s).const_add h).hasDerivWithinAt
  rw [hJ τ hτ, ← hγ τ hτ]
  refine h1.congr_of_mem (fun σ hσ => ?_) hτ
  rw [hJ σ hσ, iccExt_of_mem _ hσ]
  exact hDeq h ⟨σ, hσ⟩

/-- **The total derivative of the flow**: `(s, h) ↦ s • f (Φ (t, x)) + D_x Φ (t, x) h`. At `t = 0`
it is `(s, h) ↦ s • f x + h`. -/
theorem hasStrictFDerivAt_flow (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {t : ℝ} {x : E}
    (hp : (t, x) ∈ flowDomain f U) :
    HasStrictFDerivAt (flow f U)
      ((ContinuousLinearMap.toSpanSingleton ℝ (f (flow f U (t, x)))).coprod
        (fderiv ℝ (fun y => flow f U (t, y)) x)) (t, x) := by
  have h1 : HasStrictFDerivAt (flow f U) (fderiv ℝ (flow f U) (t, x)) (t, x) :=
    ((contDiffOn_flow (n := 1) one_ne_zero hU hf).contDiffAt
      ((isOpen_flowDomain hU hf).mem_nhds hp)).hasStrictFDerivAt one_ne_zero
  convert h1 using 1
  have h2' : HasFDerivAt (fun s => flow f U (s, x))
      (fderiv ℝ (flow f U) (t, x) ∘L .inl ℝ ℝ E) t :=
    HasFDerivAt.comp (g := flow f U) (f := fun s : ℝ => (s, x)) t h1.hasFDerivAt
      (hasFDerivAt_prodMk_left t x)
  have h2 := h2'.unique (hasDerivAt_flow hU hf hp).hasFDerivAt
  have h3' : HasFDerivAt (fun y => flow f U (t, y))
      (fderiv ℝ (flow f U) (t, x) ∘L .inr ℝ ℝ E) x :=
    h1.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  have h3 := h3'.fderiv
  ext
  · have := congrArg (fun L => L (1 : ℝ)) h2
    simpa using this.symm
  · have := congrArg (fun L => L ‹E›) h3
    simpa using this

/-! ### Stationary points -/

omit [CompleteSpace E] in
/-- At a zero of the field, the flow is defined for all times and constant. -/
theorem flow_eq_of_eq_zero (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (h0 : f x₀ = 0) (t : ℝ) : (t, x₀) ∈ flowDomain f U ∧ flow f U (t, x₀) = x₀ := by
  have hu : IsUnitCurve f U (t, x₀) fun _ => x₀ :=
    ⟨rfl, fun _ _ => hx₀, fun τ _ => by
      simpa [h0] using hasDerivWithinAt_const τ (Icc (0 : ℝ) 1) x₀⟩
  exact ⟨⟨_, hu⟩, hu.flow_eq hU hf⟩

/-- `t ↦ exp (t • A) x` solves `y' = A y`. -/
theorem hasDerivAt_exp_smul_apply (A : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) x) (A (NormedSpace.exp (t • A) x)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply (hasDerivAt_const t x)
  simpa using h

/-- **The derivative at a stationary point**: `D_x Φ (t, x₀) = exp (t • f' x₀)`, for all `t`. -/
theorem fderiv_flow_of_eq_zero (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {x₀ : E} (hx₀ : x₀ ∈ U)
    (h0 : f x₀ = 0) (t : ℝ) :
    fderiv ℝ (fun y => flow f U (t, y)) x₀ = NormedSpace.exp (t • fderiv ℝ f x₀) := by
  ext h
  have key := ODE_solution_unique_univ (v := fun _ y => fderiv ℝ f x₀ y) (s := fun _ => univ)
    (K := ‖fderiv ℝ f x₀‖₊) (t₀ := 0)
    (f := fun s => fderiv ℝ (fun y => flow f U (s, y)) x₀ h)
    (g := fun s => NormedSpace.exp (s • fderiv ℝ f x₀) h)
    (fun _ => (fderiv ℝ f x₀).lipschitz.lipschitzOnWith)
    (fun s => ⟨by
      have h1 := flow_eq_of_eq_zero hU hf hx₀ h0 s
      simpa only [h1.2] using hasDerivAt_fderiv_flow hU hf h1.1 h, mem_univ _⟩)
    (fun s => ⟨hasDerivAt_exp_smul_apply _ h s, mem_univ _⟩) (by simp)
  exact congrFun key t

/-! ### An instance: linear fields -/

/-- **The flow of a linear field is the exponential**, on the whole of `ℝ × E`. -/
theorem flow_clm (A : E →L[ℝ] E) (t : ℝ) (x : E) :
    (t, x) ∈ flowDomain A univ ∧ flow A univ (t, x) = NormedSpace.exp (t • A) x := by
  have h := flow_eq_of_isIntegralCurveOn (f := A) isOpen_univ A.contDiff.contDiffOn
    (γ := fun s : ℝ => NormedSpace.exp (s • A) x) ordConnected_univ (mem_univ 0)
    (fun s _ => (hasDerivAt_exp_smul_apply A x s).hasDerivWithinAt) (mapsTo_univ _ _) (mem_univ t)
  simpa using h

/-- So `(t, x) ↦ exp (t • A) x` is smooth. -/
theorem contDiff_exp_smul_apply (A : E →L[ℝ] E) :
    ContDiff ℝ ∞ fun p : ℝ × E => NormedSpace.exp (p.1 • A) p.2 := by
  have h := contDiffOn_flow (n := ⊤) (f := A) (U := univ) (by simp) isOpen_univ
    A.contDiff.contDiffOn
  have huniv : flowDomain A univ = univ := eq_univ_of_forall fun p => (flow_clm A p.1 p.2).1
  rw [huniv, contDiffOn_univ] at h
  have hflow : (fun p : ℝ × E => NormedSpace.exp (p.1 • A) p.2) = flow A univ :=
    funext fun p => (flow_clm A p.1 p.2).2.symm
  rwa [hflow]

/-! ### An instance: blow-up in finite time -/

/-- The solution of `y' = y ^ 2` from `x`, before the blow-up. -/
theorem isUnitCurve_sq {t x : ℝ} (h : t * x < 1) :
    IsUnitCurve (fun y : ℝ => y ^ 2) univ (t, x) fun τ => x / (1 - τ * (t * x)) := by
  refine ⟨by simp, fun _ _ => mem_univ _, fun τ hτ => ?_⟩
  have hpos : 0 < 1 - τ * (t * x) := by
    rcases le_total 0 (t * x) with h' | h'
    · nlinarith [mul_le_of_le_one_left h' hτ.2]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hτ.1 h']
  have h1 : HasDerivAt (fun τ : ℝ => 1 - τ * (t * x)) (-(t * x)) τ := by
    simpa using ((hasDerivAt_id τ).mul_const (t * x)).const_sub 1
  have h2 := (hasDerivAt_const τ x).div h1 hpos.ne'
  refine (h2.congr_deriv ?_).hasDerivWithinAt
  simp only [smul_eq_mul]
  field_simp
  ring

/-- The flow of `y' = y ^ 2` is `x / (1 - t * x)` on its domain. -/
theorem flow_sq {t x : ℝ} (h : t * x < 1) :
    flow (fun y : ℝ => y ^ 2) univ (t, x) = x / (1 - t * x) := by
  simpa using (isUnitCurve_sq h).flow_eq isOpen_univ (contDiff_id.pow 2).contDiffOn

/-- The domain of the flow of `y' = y ^ 2` stops at the blow-up time `1 / x`. -/
theorem mem_flowDomain_sq {t x : ℝ} :
    (t, x) ∈ flowDomain (fun y : ℝ => y ^ 2) univ ↔ t * x < 1 := by
  refine ⟨fun ⟨u, hu⟩ => ?_, fun h => ⟨_, isUnitCurve_sq h⟩⟩
  by_contra hlt
  have hc : 1 ≤ t * x := not_lt.1 hlt
  have hc0 : 0 < t * x := one_pos.trans_le hc
  set σ := 1 / (t * x) with hσ
  have hσ0 : 0 < σ := one_div_pos.2 hc0
  have hσ1 : σ ≤ 1 := (div_le_one hc0).2 hc
  have hσc : σ * (t * x) = 1 := one_div_mul_cancel hc0.ne'
  have hsub : Ico 0 σ ⊆ Icc (0 : ℝ) 1 := fun τ hτ => ⟨hτ.1, hτ.2.le.trans hσ1⟩
  have key : ∀ τ ∈ Ico 0 σ, u τ * (1 - τ * (t * x)) = x := by
    intro τ hτ
    have hτ1 : τ * (t * x) < 1 := by rw [← hσc]; exact mul_lt_mul_of_pos_right hτ.2 hc0
    have h1 : flow (fun y : ℝ => y ^ 2) univ (τ * t, x) = u τ :=
      hu.flow_mul_eq isOpen_univ (contDiff_id.pow 2).contDiffOn (hsub hτ)
    have h2 := flow_sq (t := τ * t) (x := x) (by rwa [mul_assoc])
    rw [← h1, h2, mul_assoc]
    exact div_mul_cancel₀ _ (by linarith)
  have hcont : ContinuousWithinAt (fun τ => u τ * (1 - τ * (t * x))) (Ico 0 σ) σ :=
    ((hu.continuousOn σ ⟨hσ0.le, hσ1⟩).mono hsub).mul
      (by fun_prop : Continuous fun τ : ℝ => 1 - τ * (t * x)).continuousWithinAt
  have := right_nhdsWithin_Ico_neBot hσ0
  have hlim := tendsto_nhds_unique (hcont.tendsto.congr'
    (eventually_mem_nhdsWithin.mono key)) tendsto_const_nhds
  rw [hσc, sub_self, mul_zero] at hlim
  rw [← hlim, mul_zero] at hc0
  exact lt_irrefl _ hc0

end ODE
