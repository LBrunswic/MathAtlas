import Lorentz.WavesSlowest.Order
import Lorentz.WavesSlowest.Goursat

/-!
# Solutions which are functions of two null functions

Target `T-lor-waves-slowest` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`.

If `dξ` and `dη` are null, `□ U(ξ, η) = 2 g⁻¹(dξ, dη) ∂₁∂₂U + ∂₁U □ξ + ∂₂U □η` (`boxIn_comp_pair`). So if `□ξ + X(ξ)`, `□η + X(η)` and `a` are `g⁻¹(dξ, dη)` times functions of `(ξ, η)`, the
equation for `u = U(ξ, η)` is the problem of Goursat, which is solved in `Goursat`.

* `boxIn`, `dProd`: `□` and `g⁻¹(dξ, dη)` for a field of forms on `E`; `formTrace_tensor`, `fderiv_comp_pair`, `boxIn_comp_pair`.
* `linearWaveAt_of_chart`: the equation at a point, from the equation in a chart.
* **`hasSolutionAcross_of_pair`**: the solution of R4, which starts on `{ξ = 0}`.

This replaces steps 2–4 of R4 where it applies: there is no error term to correct.

## SCOPE (disclosed)

* The functions `ξ`, `η` and the coefficients `α`, `β`, `γ` are hypotheses. They are constructed in `Plane` (dimension `1 + 1`, no condition) and in `Conformal`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Causal (mem_localEquation_iff zeroExt zeroExt_of_mem dAt)

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The chain rule for `□` -/

/-- **The trace of `ℓ ⊗ ℓ'`** is `b⁻¹(ℓ, ℓ')`. -/
theorem formTrace_tensor [FiniteDimensional ℝ E] (b : E →L[ℝ] E →L[ℝ] ℝ) (ℓ ℓ' : E →L[ℝ] ℝ) : formTrace b (ℓ.smulRight ℓ') = ℓ (b.inverse ℓ') := by
  have h1 : (raise b (ℓ.smulRight ℓ') : E →ₗ[ℝ] E) = LinearMap.smulRight (ℓ : E →ₗ[ℝ] ℝ) (b.inverse ℓ') := by
    ext v
    simp [raise]
  rw [formTrace, h1, LinearMap.trace_smulRight]
  rfl

/-- `□ f = b^{ij} (∂_i ∂_j f - Γ^k_{ij} ∂_k f)` for a field `B` of bilinear forms on `E`. -/
def boxIn (B : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (y : E) : ℝ :=
  formTrace (B y) (fderiv ℝ (fderiv ℝ f) y - (compL ℝ E E ℝ (fderiv ℝ f y)) ∘L christoffel B y)

/-- The product `b⁻¹(dξ, dη)` of the differentials. -/
def dProd (B : E → E →L[ℝ] E →L[ℝ] ℝ) (ξ η : E → ℝ) (y : E) : ℝ := fderiv ℝ ξ y ((B y).inverse (fderiv ℝ η y))

theorem inverse_comm [FiniteDimensional ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : b.IsInvertible) (hs : ∀ v w, b v w = b w v) (ℓ ℓ' : E →L[ℝ] ℝ) :
    ℓ (b.inverse ℓ') = ℓ' (b.inverse ℓ) := by
  have h1 : b (b.inverse ℓ) = ℓ := hb.self_apply_inverse ℓ
  have h2 : b (b.inverse ℓ') = ℓ' := hb.self_apply_inverse ℓ'
  conv_lhs => rw [← h1]
  conv_rhs => rw [← h2]
  exact hs _ _

/-- The differential of a function of `(ξ, η)`. -/
theorem fderiv_comp_pair {U : ℝ × ℝ → ℝ} {ξ η : E → ℝ} {y : E} (hU : DifferentiableAt ℝ U (ξ y, η y)) (hξ : DifferentiableAt ℝ ξ y)
    (hη : DifferentiableAt ℝ η y) : fderiv ℝ (fun z ↦ U (ξ z, η z)) y =
      fderiv ℝ U (ξ y, η y) (1, 0) • fderiv ℝ ξ y + fderiv ℝ U (ξ y, η y) (0, 1) • fderiv ℝ η y := by
  have h := hU.hasFDerivAt.comp y (hξ.hasFDerivAt.prodMk hη.hasFDerivAt)
  have h' : fderiv ℝ (fun z ↦ U (ξ z, η z)) y = (fderiv ℝ U (ξ y, η y)).comp ((fderiv ℝ ξ y).prod (fderiv ℝ η y)) := h.fderiv
  rw [h']
  ext v
  have h1 : ((fderiv ℝ ξ y v, fderiv ℝ η y v) : ℝ × ℝ) = fderiv ℝ ξ y v • (1, 0) + fderiv ℝ η y v • (0, 1) := by simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h1, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- **The chain rule for `□`**: if `dξ` and `dη` are null, `□ U(ξ, η) = 2 b⁻¹(dξ, dη) ∂₁∂₂U + ∂₁U □ξ + ∂₂U □η`. -/
theorem boxIn_comp_pair [FiniteDimensional ℝ E] {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : ℝ × ℝ → ℝ} {ξ η : E → ℝ} {y : E} (hb : (B y).IsInvertible)
    (hs : ∀ v w, B y v w = B y w v) (hU : ContDiffAt ℝ 2 U (ξ y, η y)) (hξ : ContDiffAt ℝ 2 ξ y) (hη : ContDiffAt ℝ 2 η y) (h1 : dProd B ξ ξ y = 0)
    (h2 : dProd B η η y = 0) : boxIn B (fun z ↦ U (ξ z, η z)) y = 2 * dProd B ξ η y * fderiv ℝ (fderiv ℝ U) (ξ y, η y) (1, 0) (0, 1) +
      fderiv ℝ U (ξ y, η y) (1, 0) * boxIn B ξ y + fderiv ℝ U (ξ y, η y) (0, 1) * boxIn B η y := by
  have hP : ContinuousAt (fun z ↦ (ξ z, η z)) y := hξ.continuousAt.prodMk hη.continuousAt
  have d1 : fderiv ℝ (fun z ↦ U (ξ z, η z)) =ᶠ[𝓝 y] fun z ↦
      fderiv ℝ U (ξ z, η z) (1, 0) • fderiv ℝ ξ z + fderiv ℝ U (ξ z, η z) (0, 1) • fderiv ℝ η z := by
    filter_upwards [hP.eventually (hU.eventually (by simp)), hξ.eventually (by simp), hη.eventually (by simp)] with z z1 z2 z3
    exact fderiv_comp_pair (z1.differentiableAt two_ne_zero) (z2.differentiableAt two_ne_zero) (z3.differentiableAt two_ne_zero)
  have dU : DifferentiableAt ℝ (fderiv ℝ U) (ξ y, η y) := (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dξ : DifferentiableAt ℝ (fderiv ℝ ξ) y := (hξ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dη : DifferentiableAt ℝ (fderiv ℝ η) y := (hη.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have dP := (hξ.differentiableAt two_ne_zero).hasFDerivAt.prodMk (hη.differentiableAt two_ne_zero).hasFDerivAt
  have hpart : ∀ e : ℝ × ℝ, HasFDerivAt (fun z ↦ fderiv ℝ U (ξ z, η z) e)
      (((fderiv ℝ (fderiv ℝ U) (ξ y, η y)).flip e).comp ((fderiv ℝ ξ y).prod (fderiv ℝ η y))) y := fun e ↦ by
    have h3 := (dU.hasFDerivAt.comp y dP).clm_apply (hasFDerivAt_const e y)
    refine h3.congr_fderiv ?_
    ext v; simp
  have hsym : fderiv ℝ (fderiv ℝ U) (ξ y, η y) (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ U) (ξ y, η y) (1, 0) (0, 1) := hU.isSymmSndFDerivAt (by simp) _ _
  have d2 := (((hpart (1, 0)).smul dξ.hasFDerivAt).add ((hpart (0, 1)).smul dη.hasFDerivAt)).fderiv
  have hdec : ∀ v, (fderiv ℝ ξ y v, fderiv ℝ η y v) = fderiv ℝ ξ y v • ((1, 0) : ℝ × ℝ) + fderiv ℝ η y v • (0, 1) := fun v ↦ by simp
  set D := fderiv ℝ (fderiv ℝ U) (ξ y, η y)
  set DU := fderiv ℝ U (ξ y, η y)
  have h3 : fderiv ℝ (fderiv ℝ fun z ↦ U (ξ z, η z)) y - (compL ℝ E E ℝ (fderiv ℝ (fun z ↦ U (ξ z, η z)) y)) ∘L christoffel B y =
      DU (1, 0) • (fderiv ℝ (fderiv ℝ ξ) y - (compL ℝ E E ℝ (fderiv ℝ ξ y)) ∘L christoffel B y) +
        DU (0, 1) • (fderiv ℝ (fderiv ℝ η) y - (compL ℝ E E ℝ (fderiv ℝ η y)) ∘L christoffel B y) +
          (D (1, 0) (1, 0) • (fderiv ℝ ξ y).smulRight (fderiv ℝ ξ y) + D (0, 1) (0, 1) • (fderiv ℝ η y).smulRight (fderiv ℝ η y) +
            D (1, 0) (0, 1) • ((fderiv ℝ ξ y).smulRight (fderiv ℝ η y) + (fderiv ℝ η y).smulRight (fderiv ℝ ξ y))) := by
    rw [d1.fderiv_eq, d1.self_of_nhds]
    refine Eq.trans (congrArg (fun T ↦ T - _) d2) ?_
    ext v w
    simp only [sub_apply, add_apply, smul_apply, smulRight_apply, ContinuousLinearMap.comp_apply, compL_apply, flip_apply, ContinuousLinearMap.prod_apply,
      smul_eq_mul, hdec, map_add, map_smul, hsym]
    ring
  have hc : dProd B η ξ y = dProd B ξ η y := inverse_comm hb hs _ _
  rw [boxIn, h3]
  simp only [formTrace_add, formTrace_smul, formTrace_tensor]
  change DU (1, 0) * boxIn B ξ y + DU (0, 1) * boxIn B η y + (D (1, 0) (1, 0) * dProd B ξ ξ y + D (0, 1) (0, 1) * dProd B η η y +
    D (1, 0) (0, 1) * (dProd B ξ η y + dProd B η ξ y)) = _
  rw [h1, h2, hc]
  ring

/-! ### Solutions which are functions of two null functions -/

variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- The field `X`, read in the chart at `p`. -/
def chartField (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (p : M) (y : E) : E :=
  Causal.chartCoord p ⟨(chartAt E p).symm y, X ((chartAt E p).symm y)⟩

variable [FiniteDimensional ℝ E] {g : Metric E M} {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {a h : M → ℝ} {k : ℕ∞ω}

/-- The equation at a point, from the equation in the chart at `p`. The converse of `LinearWaveAt.chart_eq`. -/
theorem linearWaveAt_of_chart [IsManifold 𝓘(ℝ, E) ∞ M] (hg : g.IsCkMetric 1) (hk : 2 ≤ k) (hk' : k ≤ ∞) {p x : M} (hx : x ∈ (chartAt E p).source) {F : E → ℝ}
    (hF : ContDiffAt ℝ k F (chartAt E p x)) (heq : boxIn (g.coordIn (chartAt E p)) F (chartAt E p x) +
      fderiv ℝ F (chartAt E p x) (chartField X p (chartAt E p x)) + a x * F (chartAt E p x) = h x) :
    LinearWaveAt g X a h k (fun z ↦ F (chartAt E p z)) x := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (by norm_cast)
  haveI : IsManifold 𝓘(ℝ, E) k M := .of_le (n := ∞) hk'
  set e := chartAt E p with he
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.target, e.symm y = x := ⟨e x, e.map_source hx, e.left_inv hx⟩
  rw [e.right_inv hy] at hF heq
  have hc : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas p
  have hF' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k (fun z ↦ F (e z)) (e.symm y) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k F (e (e.symm y)) := by rw [e.right_inv hy]; exact hF.contMDiffAt
    exact h1.comp _ (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx)
  have hev : (fun z ↦ F (e z)) ∘ e.symm =ᶠ[𝓝 y] F := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    simp only [Function.comp_apply, e.right_inv hz]
  have h2 : g.dAlembertIn e (fun z ↦ F (e z)) y = boxIn (g.coordIn e) F y := by
    rw [boxIn, ← hev.fderiv.fderiv_eq, ← hev.fderiv_eq]; rfl
  have h3 : dAt (fun z ↦ F (e z)) (⟨e.symm y, X (e.symm y)⟩ : TangentBundle 𝓘(ℝ, E) M) = fderiv ℝ F y (chartField X p y) := by
    rw [← hev.fderiv_eq, SymmetricHyperbolic.FormSystem.fderiv_comp_chart_symm p hy ((hF'.of_le hk).of_le (by norm_num))]
    have e1 := congrArg (fun L : E →L[ℝ] E ↦ L (X (e.symm y))) (SymmetricHyperbolic.FormSystem.symmD_comp_chartD p hy)
    exact (congrArg (fun z : E ↦ SymmetricHyperbolic.dMap (fun z ↦ F (e z)) (e.symm y) z) e1).symm
  refine ⟨hF', ?_⟩
  rw [Metric.dAlembert_eq hg hc hy (hF'.of_le hk), h2, h3]
  simp only [e.right_inv hy]
  exact heq

/-- The problem of Goursat with `f(x) = exp(-1/x)` for `x > 0`, for the class `C^k`, `2 ≤ k ≤ m + 1`. -/
theorem exists_goursat' {α β γ : ℝ × ℝ → ℝ} {m : ℕ∞} {r : ℝ} (hr : 0 < r) (hα : ContDiffOn ℝ m α (_root_.Metric.ball 0 r))
    (hβ : ContDiffOn ℝ m β (_root_.Metric.ball 0 r)) (hγ : ContDiffOn ℝ m γ (_root_.Metric.ball 0 r)) (hk : 2 ≤ k) (hkm : k ≤ m + 1) :
    ∃ (δ : ℝ) (U : ℝ × ℝ → ℝ), 0 < δ ∧ δ ≤ r ∧ ContDiffOn ℝ k U (_root_.Metric.ball 0 δ) ∧
      (∀ z ∈ _root_.Metric.ball (0 : ℝ × ℝ) δ, fderiv ℝ (fderiv ℝ U) z (1, 0) (0, 1) =
        α z * fderiv ℝ U z (1, 0) + β z * fderiv ℝ U z (0, 1) + γ z * U z) ∧
      (∀ z ∈ _root_.Metric.ball (0 : ℝ × ℝ) δ, z.1 ≤ 0 → U z = 0) ∧ ∀ x, (x, 0) ∈ _root_.Metric.ball (0 : ℝ × ℝ) δ → U (x, 0) = expNegInvGlue x := by
  have hm : m ≠ 0 := by
    rintro rfl
    have h1 := hk.trans hkm
    norm_num at h1
  obtain ⟨δ, U, h1, h2, h3, h4⟩ := Goursat.exists_goursat hm hr hα hβ hγ expNegInvGlue.contDiff fun x hx ↦ expNegInvGlue.zero_of_nonpos hx
  exact ⟨δ, U, h1, h2, h3.of_le hkm, h4⟩

/-- **Reduction to the problem of Goursat.** In the chart at `p`, let `ξ` and `η` be functions of class `C^k` with null differentials, `ξ(p) = η(p) = 0`, `(dξ, dη)` onto at `p`, and let
`□ξ + X(ξ)`, `□η + X(η)` and `a` be `-2 g⁻¹(dξ, dη)` times functions `α, β, γ` of `(ξ, η)`, of class `C^m`, `m ≥ 1`, `2 ≤ k ≤ m + 1`. Then the homogeneous equation has a solution of
class `C^k` near `p`, a function of `(ξ, η)`, which starts on `{ξ = 0}`. -/
theorem hasSolutionAcross_of_pair [IsManifold 𝓘(ℝ, E) ∞ M] (hg : g.IsCkMetric 1) {m : ℕ∞} (hk : 2 ≤ k) (hkm : k ≤ m + 1) {p : M} {ξ η : E → ℝ}
    (hξ : ∀ᶠ y in 𝓝 (chartAt E p p), ContDiffAt ℝ k ξ y) (hη : ∀ᶠ y in 𝓝 (chartAt E p p), ContDiffAt ℝ k η y) (hξ0 : ξ (chartAt E p p) = 0)
    (hη0 : η (chartAt E p p) = 0) (hsurj : Function.Surjective ((fderiv ℝ ξ (chartAt E p p)).prod (fderiv ℝ η (chartAt E p p))))
    (hnξ : ∀ᶠ y in 𝓝 (chartAt E p p), dProd (g.coordIn (chartAt E p)) ξ ξ y = 0) (hnη : ∀ᶠ y in 𝓝 (chartAt E p p), dProd (g.coordIn (chartAt E p)) η η y = 0)
    {α β γ : ℝ × ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hα : ContDiffOn ℝ m α (_root_.Metric.ball 0 r)) (hβ : ContDiffOn ℝ m β (_root_.Metric.ball 0 r))
    (hγ : ContDiffOn ℝ m γ (_root_.Metric.ball 0 r))
    (eξ : ∀ᶠ y in 𝓝 (chartAt E p p), boxIn (g.coordIn (chartAt E p)) ξ y + fderiv ℝ ξ y (chartField X p y) =
      -(2 * dProd (g.coordIn (chartAt E p)) ξ η y * α (ξ y, η y)))
    (eη : ∀ᶠ y in 𝓝 (chartAt E p p), boxIn (g.coordIn (chartAt E p)) η y + fderiv ℝ η y (chartField X p y) =
      -(2 * dProd (g.coordIn (chartAt E p)) ξ η y * β (ξ y, η y)))
    (ea : ∀ᶠ y in 𝓝 (chartAt E p p), a ((chartAt E p).symm y) = -(2 * dProd (g.coordIn (chartAt E p)) ξ η y * γ (ξ y, η y)))
    {σ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ} (hσ : ∀ z, σ z = fderiv ℝ ξ (chartAt E p p) (Causal.chartCoord p ⟨p, z⟩)) : HasSolutionAcross g X a k p σ := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (by norm_cast)
  have hk' : k ≤ ∞ := hkm.trans (by exact_mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, E) k M := .of_le (n := ∞) hk'
  have hk1 : k ≠ 0 := fun h ↦ by rw [h] at hk; simp at hk
  set e := chartAt E p with he
  set q := e p with hq
  set B := g.coordIn e with hB
  have hps : p ∈ e.source := mem_chart_source E p
  have hpq : e.symm q = p := e.left_inv hps
  have hP : ContinuousAt (fun y ↦ (ξ y, η y)) q := hξ.self_of_nhds.continuousAt.prodMk hη.self_of_nhds.continuousAt
  obtain ⟨δ, U, hδ, -, hUC, hUeq, hU0, hUf⟩ := exists_goursat' hr hα hβ hγ hk hkm
  have hball : ∀ᶠ y in 𝓝 q, (ξ y, η y) ∈ _root_.Metric.ball (0 : ℝ × ℝ) δ :=
    hP.eventually (_root_.Metric.isOpen_ball.mem_nhds (by simp only [hξ0, hη0]; exact _root_.Metric.mem_ball_self hδ))
  obtain ⟨N, hN, hNo, hqN⟩ := mem_nhds_iff.1 (hξ.and <| hη.and <| hnξ.and <| hnη.and <| eξ.and <| eη.and <| ea.and hball)
  have hUC' : ∀ z ∈ _root_.Metric.ball (0 : ℝ × ℝ) δ, ContDiffAt ℝ k U z := fun z hz ↦ hUC.contDiffAt (_root_.Metric.isOpen_ball.mem_nhds hz)
  have hc1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas p
  -- the equation of `U(ξ, η)`
  have hF : ∀ x ∈ e.source, e x ∈ N → LinearWaveAt g X a (fun _ ↦ 0) k (fun z ↦ U (ξ (e z), η (e z))) x := fun x hx hxN ↦ by
    obtain ⟨c1, c2, n1, n2, e1, e2, e3, hb⟩ := hN hxN
    refine linearWaveAt_of_chart hg hk hk' hx (F := fun y ↦ U (ξ y, η y)) ((hUC' _ hb).comp (e x) (c1.prodMk c2)) ?_
    have d1 : DifferentiableAt ℝ U (ξ (e x), η (e x)) := (hUC' _ hb).differentiableAt hk1
    rw [e.left_inv hx] at e3
    rw [boxIn_comp_pair (g.isInvertible_coordIn hc1 (e.map_source hx)) (g.coordIn_symm e _) ((hUC' _ hb).of_le hk) (c1.of_le hk) (c2.of_le hk) n1 n2,
      fderiv_comp_pair d1 (c1.differentiableAt hk1) (c2.differentiableAt hk1), hUeq _ hb]
    simp only [add_apply, smul_apply, smul_eq_mul]
    linear_combination fderiv ℝ U (ξ (e x), η (e x)) (1, 0) * e1 + fderiv ℝ U (ξ (e x), η (e x)) (0, 1) * e2 + U (ξ (e x), η (e x)) * e3
  have hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k (fun z ↦ ξ (e z)) p :=
    (hξ.self_of_nhds.contMDiffAt).comp p (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hps)
  refine ⟨⟨e.source ∩ e ⁻¹' N, e.isOpen_inter_preimage hNo⟩, fun z ↦ ξ (e z), fun z ↦ U (ξ (e z), η (e z)), ⟨hps, hqN⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine LinearWaveAt.congr g X a _ k _ _ x ?_ (hF x hx.1 hx.2)
    filter_upwards [(e.isOpen_inter_preimage hNo).mem_nhds hx] with z hz
    rw [zeroExt_of_mem (U := ⟨e.source ∩ e ⁻¹' N, e.isOpen_inter_preimage hNo⟩) hz]
  · intro z hz
    exact ((hN hz.2).1.continuousAt.comp (e.continuousAt hz.1)).continuousWithinAt
  · exact hφ.of_le ((by norm_num : (1 : ℕ∞ω) ≤ 2).trans hk)
  · intro z
    rw [hσ z]
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ξ (e p) := (hξ.self_of_nhds.differentiableAt hk1).mdifferentiableAt
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e p := (mdifferentiable_chart p).mdifferentiableAt hps
    have h3 := mfderiv_comp p h1 h2
    rw [mfderiv_eq_fderiv] at h3
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L z) h3
  · intro z hz
    refine hU0 _ (hN z.2.2).2.2.2.2.2.2.2 (le_of_lt ?_)
    simpa only [← hq, hξ0] using hz
  · intro H
    have ht : Tendsto e.symm (𝓝 q) (𝓝 p) := by have := e.continuousAt_symm (e.map_source hps); rwa [ContinuousAt, ← hq, hpq] at this
    have h1 : ∀ᶠ y in 𝓝 q, U (ξ y, η y) = 0 := by
      filter_upwards [ht.eventually H, hNo.mem_nhds hqN, e.open_target.mem_nhds (e.map_source hps)] with y hy hyN hyt
      have h2 := hy ⟨e.map_target hyt, by rwa [mem_preimage, e.right_inv hyt]⟩
      simpa only [e.right_inv hyt] using h2
    have h3 : HasStrictFDerivAt (fun y ↦ (ξ y, η y)) ((fderiv ℝ ξ q).prod (fderiv ℝ η q)) q :=
      (hξ.self_of_nhds.hasStrictFDerivAt hk1).prodMk (hη.self_of_nhds.hasStrictFDerivAt hk1)
    haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
    have h4 := h3.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)
    have h5 : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), U z = 0 := by
      have h6 : ∀ᶠ z in map (fun y ↦ (ξ y, η y)) (𝓝 q), U z = 0 := h1
      rwa [h4, hξ0, hη0] at h6
    have hc : Tendsto (fun s : ℝ ↦ ((s, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, 0)) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ ((s, 0) : ℝ × ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨hs, hsb⟩, hs0⟩ := (((hc.eventually h5).and (hc.eventually (_root_.Metric.isOpen_ball.mem_nhds (_root_.Metric.mem_ball_self hδ)))).and
      self_mem_nhdsWithin).exists
    rw [hUf s hsb] at hs
    exact (expNegInvGlue.pos_of_pos hs0).ne' hs

end Lorentz
