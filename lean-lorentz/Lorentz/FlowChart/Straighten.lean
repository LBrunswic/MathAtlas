import Lorentz.OdeDependence
import Lorentz.C0ConeSandwich.Chart
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# The straightening of a non-zero vector field on a manifold

Target T-loc-c0-flow-chart (`programme/roadmap.toml`; layer 3, model C0). No label is marked here, and there is no metric.

Sbierski 1507.00601, Proposition 2.8 (i), quotes « a standard result - see for example Theorem 17.13 in \cite{LeeSmooth} »
(`InexSchwarzschild2.tex:335`). Proved here, for a field of class C^n, `n : ℕ∞`, `n ≠ 0`, on a manifold of class C^{n+1}:

* `flowBox d Δ ε`, the box `(-Δ, Δ) × (-ε, ε)^d` of `ℝ^{d+1}`; `flowPoint s y`, the point `(s, y)`;
* `IsFlowChart T n Δ ε p φ`: `φ` is a chart of class C^n from an open neighbourhood `U = φ.source` of `p` onto that box,
  centred at `p`, in which `T` is `∂/∂x₀`;
* `exists_isFlowChart`: **the straightening**. Where `T p ≠ 0` there is one, with `U` in a given neighbourhood of `p`;
* `IsFlowChart.narrow`: `ε` can be made smaller with the same `Δ`;
* `flowOrbit`, the lines `(-Δ, Δ) × {y}` of the chart; `IsFlowChart.isMIntegralCurveOn`, `IsFlowChart.exists_eq_flowPoint`:
  they are the integral curves of `T` in `U`, and every integral curve of `T` in `U` runs in one of them.

## SCOPE (disclosed)

* `E` is finite-dimensional, of dimension `d + 1`, `d ≥ 0`. No boundary. Hausdorff and second countable are not used.
* A field of class C^n on a manifold of class C^{n+1} has a chart of class C^n, not C^{n+1}: for `n = ∞` no difference.
* The analytic case is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ## 1. The box `(-Δ, Δ) × (-ε, ε)^d` -/

/-- The box `(-Δ, Δ) × (-ε, ε)^d` of `ℝ^{d+1}`. -/
def flowBox (d : ℕ) (Δ ε : ℝ) : Opens (CoordSpace d) where
  carrier := {x | x 0 ∈ Ioo (-Δ) Δ ∧ ∀ i : Fin d, x i.succ ∈ Ioo (-ε) ε}
  is_open' := by
    simp only [setOf_and, setOf_forall]
    exact (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : CoordSpace d ↦ x 0)).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (by fun_prop : Continuous fun x : CoordSpace d ↦ x i.succ))

@[simp] theorem mem_flowBox {d : ℕ} {Δ ε : ℝ} {x : CoordSpace d} :
    x ∈ flowBox d Δ ε ↔ x 0 ∈ Ioo (-Δ) Δ ∧ ∀ i : Fin d, x i.succ ∈ Ioo (-ε) ε := Iff.rfl

theorem flowBox_self (d : ℕ) (ε : ℝ) : flowBox d ε ε = coordBox d ε := by
  ext x
  exact (Fin.forall_fin_succ (P := fun μ ↦ x μ ∈ Ioo (-ε) ε)).symm

theorem zero_mem_flowBox {d : ℕ} {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) : (0 : CoordSpace d) ∈ flowBox d Δ ε :=
  ⟨by simpa using hΔ, fun i ↦ by simpa using hε⟩

theorem flowBox_mono {d : ℕ} {Δ Δ' ε ε' : ℝ} (hΔ : Δ ≤ Δ') (hε : ε ≤ ε') : flowBox d Δ ε ≤ flowBox d Δ' ε' :=
  fun _ hx ↦ ⟨⟨by linarith [hx.1.1], hx.1.2.trans_le hΔ⟩, fun i ↦ ⟨by linarith [(hx.2 i).1], (hx.2 i).2.trans_le hε⟩⟩

theorem convex_flowBox (d : ℕ) (Δ ε : ℝ) : Convex ℝ (flowBox d Δ ε : Set (CoordSpace d)) := by
  have h : (flowBox d Δ ε : Set (CoordSpace d)) = (EuclideanSpace.proj 0 : CoordSpace d →L[ℝ] ℝ) ⁻¹' Ioo (-Δ) Δ ∩
      ⋂ i : Fin d, (EuclideanSpace.proj i.succ : CoordSpace d →L[ℝ] ℝ) ⁻¹' Ioo (-ε) ε := by
    ext x; simp [flowBox]
  rw [h]
  exact ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj 0 : CoordSpace d →L[ℝ] ℝ).toLinearMap).inter
    (convex_iInter fun i ↦ (convex_Ioo _ _).linear_preimage (EuclideanSpace.proj i.succ : CoordSpace d →L[ℝ] ℝ).toLinearMap)

/-- The point `(s, y)` of `ℝ × ℝ^d`. -/
def flowPoint {d : ℕ} (s : ℝ) (y : Fin d → ℝ) : CoordSpace d := WithLp.toLp 2 (Fin.cons s y)

@[simp] theorem flowPoint_zero {d : ℕ} (s : ℝ) (y : Fin d → ℝ) : flowPoint s y 0 = s := rfl

@[simp] theorem flowPoint_succ {d : ℕ} (s : ℝ) (y : Fin d → ℝ) (i : Fin d) : flowPoint s y i.succ = y i := rfl

theorem flowPoint_mem {d : ℕ} {Δ ε s : ℝ} {y : Fin d → ℝ} (hs : s ∈ Ioo (-Δ) Δ) (hy : ∀ i, y i ∈ Ioo (-ε) ε) :
    flowPoint s y ∈ flowBox d Δ ε := ⟨hs, hy⟩

theorem flowPoint_self {d : ℕ} (x : CoordSpace d) : flowPoint (x 0) (fun i ↦ x i.succ) = x := by
  ext μ; induction μ using Fin.cases <;> rfl

@[simp] theorem flowPoint_zero_zero {d : ℕ} : flowPoint 0 (fun _ : Fin d ↦ (0 : ℝ)) = 0 := by
  ext μ; induction μ using Fin.cases <;> simp

theorem flowPoint_add {d : ℕ} (s t : ℝ) (y : Fin d → ℝ) : flowPoint (s + t) y = flowPoint s y + t • stdVec 0 := by
  ext μ; induction μ using Fin.cases <;> simp [Fin.succ_ne_zero]

/-! ## 2. Flow charts -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-- **A flow chart** for the vector field `T`, centred at `p` (Sbierski 1507.00601, Proposition 2.8 (i)): a chart `φ` of
class C^n from an open neighbourhood `φ.source` of `p` onto the box `(-Δ, Δ) × (-ε, ε)^d`, with `φ(p) = 0`, in which `T` is
the coordinate field `∂/∂x₀`. -/
structure IsFlowChart {d : ℕ} (T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (n : ℕ∞ω) (Δ ε : ℝ) (p : M)
    (φ : OpenPartialHomeomorph M (CoordSpace d)) : Prop where
  pos_time : 0 < Δ
  pos_space : 0 < ε
  target_eq : φ.target = flowBox d Δ ε
  mem_source : p ∈ φ.source
  centred : φ p = 0
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) n φ φ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n φ.symm φ.target
  /-- `∂/∂x₀ = T` at every point of the domain. -/
  field : ∀ x ∈ φ.target, chartVector (E := E) φ x (stdVec 0) = T (φ.symm x)

/-- The **orbit** `(-Δ, Δ) × {y}` of a flow chart, as a subset of `M`. -/
def flowOrbit {d : ℕ} (φ : OpenPartialHomeomorph M (CoordSpace d)) (Δ : ℝ) (y : Fin d → ℝ) : Set M :=
  (fun s ↦ φ.symm (flowPoint s y)) '' Ioo (-Δ) Δ

namespace IsFlowChart

variable {d : ℕ} {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {n : ℕ∞ω} {Δ ε : ℝ} {p : M}
  {φ : OpenPartialHomeomorph M (CoordSpace d)}

theorem mem_target (h : IsFlowChart T n Δ ε p φ) {x : CoordSpace d} : x ∈ φ.target ↔ x ∈ flowBox d Δ ε := by
  rw [h.target_eq]; rfl

theorem symm_zero (h : IsFlowChart T n Δ ε p φ) : φ.symm 0 = p := by
  rw [← h.centred, φ.left_inv h.mem_source]

/-- On a manifold modelled on `ℝ^{d+1}` a flow chart is in the maximal atlas. -/
theorem mem_maximalAtlas {N : Type v} [TopologicalSpace N] [ChartedSpace (CoordSpace d) N]
    [IsManifold 𝓘(ℝ, CoordSpace d) n N] {T : ∀ x : N, TangentSpace 𝓘(ℝ, CoordSpace d) x} {p : N}
    {φ : OpenPartialHomeomorph N (CoordSpace d)} (h : IsFlowChart T n Δ ε p φ) :
    φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordSpace d) n N :=
  mem_maximalAtlas_of_contMDiffOn h.contMDiffOn h.contMDiffOn_symm

/-- The components of `T` in the chart are `(1, 0, …, 0)`: `dφ(T) = e₀`. -/
theorem mfderiv_apply (h : IsFlowChart T n Δ ε p φ) (hn : n ≠ 0) {q : M} (hq : q ∈ φ.source) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) φ q (T q) : CoordSpace d) = stdVec 0 := by
  have h1 : ∀ x ∈ φ.target, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) φ (φ.symm x) (T (φ.symm x)) : CoordSpace d) =
      stdVec 0 := by
    intro x hx
    have h2 := ((h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds (φ.map_target hx))).mdifferentiableAt hn).hasMFDerivAt
    have h3 := ((h.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hx)).mdifferentiableAt hn).hasMFDerivAt
    have h4 := HasMFDerivAt.comp x h2 h3
    have h5 : HasMFDerivAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, CoordSpace d) (φ ∘ φ.symm) x (ContinuousLinearMap.id ℝ (CoordSpace d)) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, CoordSpace d)) x).congr_of_eventuallyEq
        (by filter_upwards [φ.open_target.mem_nhds hx] with z hz using φ.right_inv hz)
    rw [← h.field x hx]
    exact congrArg (fun L : CoordSpace d →L[ℝ] CoordSpace d ↦ L (stdVec 0)) (hasMFDerivAt_unique h4 h5)
  have h2 := h1 _ (φ.map_source hq)
  rwa [φ.left_inv hq] at h2

/-- **The box can be made narrower**, with the same `Δ` and the same coordinates. -/
theorem narrow (h : IsFlowChart T n Δ ε p φ) {ε' : ℝ} (hε' : 0 < ε') (hle : ε' ≤ ε) :
    ∃ φ' : OpenPartialHomeomorph M (CoordSpace d), IsFlowChart T n Δ ε' p φ' ∧ φ'.source ⊆ φ.source ∧
      (∀ q, φ' q = φ q) ∧ ∀ x, φ'.symm x = φ.symm x := by
  set φ' := (φ.symm.restrOpen (flowBox d Δ ε') (flowBox d Δ ε').isOpen).symm with hφ'
  have hsub := flowBox_mono (d := d) (le_refl Δ) hle
  have ht : φ'.target = flowBox d Δ ε' := by
    change φ.target ∩ _ = _
    rw [h.target_eq]
    exact inter_eq_right.2 hsub
  have ht' : φ'.target ⊆ φ.target := inter_subset_left
  have hs' : φ'.source ⊆ φ.source := fun q hq ↦ by
    have h1 := φ'.map_source hq
    have h2 := φ.map_target (ht' h1)
    rwa [show φ.symm (φ' q) = q from φ'.left_inv hq] at h2
  have h0 : (0 : CoordSpace d) ∈ φ'.target := by rw [ht]; exact zero_mem_flowBox h.pos_time hε'
  refine ⟨φ', ⟨h.pos_time, hε', ht, ?_, h.centred, h.contMDiffOn.mono hs', h.contMDiffOn_symm.mono ht', fun x hx ↦
    h.field x (ht' hx)⟩, hs', fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h1 := φ'.map_target h0
  rwa [show φ'.symm 0 = p from h.symm_zero] at h1

/-- **The lines `(-Δ, Δ) × {y}` of a flow chart are integral curves of `T`.** -/
theorem isMIntegralCurveOn (h : IsFlowChart T n Δ ε p φ) (hn : n ≠ 0) {y : Fin d → ℝ} (hy : ∀ i, y i ∈ Ioo (-ε) ε) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) (fun s ↦ φ.symm (flowPoint s y)) T (Ioo (-Δ) Δ) := by
  intro s hs
  have hx : flowPoint s y ∈ φ.target := h.mem_target.2 (flowPoint_mem hs hy)
  have h1 := ((h.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hx)).mdifferentiableAt hn).hasMFDerivAt
  have h2 : HasDerivAt (fun s ↦ flowPoint s y) (stdVec 0) s := by
    have h3 : (fun s ↦ flowPoint s y) = fun s ↦ flowPoint 0 y + s • stdVec 0 := by
      ext1 s; rw [← flowPoint_add, zero_add]
    rw [h3]
    simpa using ((hasDerivAt_id s).smul_const (stdVec 0 : CoordSpace d)).const_add (flowPoint 0 y)
  have h3 := (HasMFDerivAt.comp s h1 h2.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := Ioo (-Δ) Δ)
  refine h3.congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  change mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) φ.symm (flowPoint s y) (ContinuousLinearMap.toSpanSingleton ℝ (stdVec 0) (1 : ℝ)) =
    (1 : ℝ) • (T (φ.symm (flowPoint s y)) : E)
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, one_smul]
  exact h.field _ hx

/-- **Every integral curve of `T` in the domain of a flow chart runs in one orbit of the chart**, at unit speed in `x₀`. -/
theorem exists_eq_flowPoint (h : IsFlowChart T n Δ ε p φ) (hn : n ≠ 0) {γ : ℝ → M} {J : Set ℝ} (hJ : J.OrdConnected)
    (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ T J) (hγU : MapsTo γ J φ.source) (hne : J.Nonempty) :
    ∃ (c : ℝ) (y : Fin d → ℝ), (∀ i, y i ∈ Ioo (-ε) ε) ∧
      ∀ s ∈ J, s + c ∈ Ioo (-Δ) Δ ∧ γ s = φ.symm (flowPoint (s + c) y) := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hd : ∀ s ∈ J, HasDerivWithinAt (fun s ↦ φ (γ s) - s • stdVec 0) 0 J s := by
    intro s hs
    have h1 := ((h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds (hγU hs))).mdifferentiableAt hn).hasMFDerivAt
    let D : E →L[ℝ] CoordSpace d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) φ (γ s)
    let v : E := T (γ s)
    have h2 : HasFDerivWithinAt (fun s ↦ φ (γ s)) (D ∘L ((1 : ℝ →L[ℝ] ℝ).smulRight v)) J s :=
      (h1.comp_hasMFDerivWithinAt s (hγ s hs)).hasFDerivWithinAt
    have h3 : HasDerivWithinAt (fun s ↦ φ (γ s)) (stdVec 0) J s := by
      refine h2.hasDerivWithinAt.congr_deriv ?_
      change D ((1 : ℝ) • v) = _
      rw [one_smul]
      exact h.mfderiv_apply hn (hγU hs)
    exact (h3.sub ((hasDerivWithinAt_id s J).smul_const (stdVec 0 : CoordSpace d))).congr_deriv (by simp)
  have hc : ∀ s ∈ J, φ (γ s) - s • stdVec 0 = φ (γ s₀) - s₀ • stdVec 0 := fun s hs ↦
    hJ.convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun s hs ↦ (hd s hs).differentiableWithinAt)
      (fun s hs ↦ by
        by_cases hu : UniqueDiffWithinAt ℝ J s
        · refine (hd s hs).hasFDerivWithinAt.fderivWithin hu |>.trans ?_
          ext; simp
        · exact fderivWithin_zero_of_not_uniqueDiffWithinAt hu) hs hs₀
  have hx : ∀ s ∈ J, φ (γ s) = flowPoint (s + (φ (γ s₀) 0 - s₀)) (fun i ↦ φ (γ s₀) i.succ) := by
    intro s hs
    have h1 : φ (γ s) = φ (γ s₀) + (s - s₀) • stdVec 0 := by
      rw [sub_smul, ← sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 (hc s hs))]
      abel
    rw [h1, show s + (φ (γ s₀) 0 - s₀) = φ (γ s₀) 0 + (s - s₀) by ring, flowPoint_add, flowPoint_self]
  have hb : ∀ s ∈ J, φ (γ s) ∈ flowBox d Δ ε := fun s hs ↦ h.mem_target.1 (φ.map_source (hγU hs))
  refine ⟨φ (γ s₀) 0 - s₀, fun i ↦ φ (γ s₀) i.succ, (hb s₀ hs₀).2, fun s hs ↦ ⟨?_, ?_⟩⟩
  · have := (hb s hs).1
    rwa [hx s hs] at this
  · rw [← hx s hs, φ.left_inv (hγU hs)]

end IsFlowChart

/-! ## 3. The straightening -/

/-- **A chart from a local parametrisation.** `G` is of class C^n on an open set `O ∋ 0` of `ℝ^{d+1}` with values in the model
space, `G(0)` is the coordinate of `p` and `G'(0)` is invertible: on a small box `(-ε, ε)^{d+1}`, `ψ⁻¹ ∘ G` is the inverse
of a chart of class C^n centred at `p`, `ψ` the preferred chart at `p`. -/
theorem exists_chart_of_parametrisation [FiniteDimensional ℝ E] {d : ℕ} {n : ℕ∞ω} (hn : n ≠ 0)
    [IsManifold 𝓘(ℝ, E) n M] {p : M} {O : Set (CoordSpace d)} (hO : IsOpen O) (h0 : (0 : CoordSpace d) ∈ O)
    {G : CoordSpace d → E} (hG : ContDiffOn ℝ n G O) (hG0 : G 0 = chartAt E p p) (L : CoordSpace d ≃L[ℝ] E)
    (hL : HasFDerivAt G (L : CoordSpace d →L[ℝ] E) 0) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)), 0 < ε ∧ φ.target = coordBox d ε ∧ φ.source ⊆ N ∧
      p ∈ φ.source ∧ φ p = 0 ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) n φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n φ.symm φ.target ∧
      ∀ x ∈ φ.target, x ∈ O ∧ G x ∈ (chartAt E p).target ∧ φ.symm =ᶠ[𝓝 x] fun x ↦ (chartAt E p).symm (G x) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set ψ := chartAt E p with hψ
  have hψn : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := IsManifold.chart_mem_maximalAtlas p
  have hpψ : p ∈ ψ.source := mem_chart_source E p
  have hGn : ∀ x ∈ O, ContDiffAt ℝ n G x := fun x hx ↦ hG.contDiffAt (hO.mem_nhds hx)
  set Ψ := (hGn 0 h0).toOpenPartialHomeomorph G hL hn with hΨ
  have hΨ0 : (0 : CoordSpace d) ∈ Ψ.source := (hGn 0 h0).mem_toOpenPartialHomeomorph_source hL hn
  have hGc : ContinuousAt G 0 := (hGn 0 h0).continuousAt
  have hDc : ContinuousAt (fderiv ℝ G) 0 :=
    (hG.continuousOn_fderiv_of_isOpen hO (ENat.one_le_iff_ne_zero_withTop.2 hn)).continuousAt (hO.mem_nhds h0)
  have hS : ∀ᶠ x in 𝓝 (0 : CoordSpace d), x ∈ Ψ.source ∧ G x ∈ ψ.target ∧ ψ.symm (G x) ∈ N ∧
      fderiv ℝ G x ∈ range ((↑) : (CoordSpace d ≃L[ℝ] E) → CoordSpace d →L[ℝ] E) ∧ x ∈ O := by
    have h2 := hGc.preimage_mem_nhds (ψ.open_target.mem_nhds (hG0 ▸ ψ.map_source hpψ))
    have h3 : ContinuousAt (fun x ↦ ψ.symm (G x)) 0 :=
      ContinuousAt.comp_of_eq (g := ψ.symm) (ψ.continuousAt_symm (ψ.map_source hpψ)) hGc hG0
    have h4 := h3.preimage_mem_nhds (by rwa [hG0, ψ.left_inv hpψ])
    have h5 := hDc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds (hL.fderiv ▸ mem_range_self L))
    filter_upwards [Ψ.open_source.mem_nhds hΨ0, h2, h4, h5, hO.mem_nhds h0] with x a b c e f using ⟨a, b, c, e, f⟩
  obtain ⟨ε, hε, hbox⟩ := exists_coordBox_subset hS
  have hbox : ∀ x ∈ coordBox d ε, _ := fun x hx ↦ hbox hx
  set Φ := (Ψ.restrOpen (coordBox d ε) (coordBox d ε).isOpen).trans ψ.symm with hΦ
  have hΦs : Φ.source = coordBox d ε := by
    ext x
    simp only [hΦ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.symm_source]
    exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨(hbox x h).1, h⟩, (hbox x h).2.1⟩⟩
  have hΦv : ∀ x, Φ x = ψ.symm (G x) := fun x ↦ rfl
  have h0b : (0 : CoordSpace d) ∈ coordBox d ε := zero_mem_coordBox hε
  have hΦ0 : Φ 0 = p := by rw [hΦv, hG0, ψ.left_inv hpψ]
  have hsrc : ∀ {x}, x ∈ coordBox d ε → Φ x ∈ Φ.target := fun hx ↦ Φ.map_source (hΦs ▸ hx)
  have hmem : ∀ {x}, x ∈ Φ.source → x ∈ coordBox d ε := fun {x} hx ↦ by rw [← SetLike.mem_coe, ← hΦs]; exact hx
  refine ⟨ε, Φ.symm, hε, hΦs, fun q hq ↦ ?_, ?_, ?_, fun q hq ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 := (hbox _ (hmem (Φ.map_target hq))).2.2.1
    rwa [← hΦv, Φ.right_inv hq] at h1
  · have := hsrc h0b
    rwa [hΦ0] at this
  · have := Φ.left_inv (hΦs ▸ h0b : (0 : CoordSpace d) ∈ Φ.source)
    rwa [hΦ0] at this
  · have hq' : q ∈ Φ.target := hq
    have hx : Φ.symm q ∈ coordBox d ε := hmem (Φ.map_target hq')
    have hqψ : q ∈ ψ.source := by
      rw [← Φ.right_inv hq', hΦv]; exact ψ.map_target (hbox _ hx).2.1
    have hψq : ψ q = G (Φ.symm q) := by
      conv_lhs => rw [← Φ.right_inv hq', hΦv]
      exact ψ.right_inv (hbox _ hx).2.1
    obtain ⟨D, hD⟩ := (hbox _ hx).2.2.2.1
    have hGx := hGn _ (hbox _ hx).2.2.2.2
    have hsy : Ψ.symm (ψ q) = Φ.symm q := by rw [hψq]; exact Ψ.left_inv (hbox _ hx).1
    have h1 : ContDiffAt ℝ n Ψ.symm (ψ q) := by
      refine Ψ.contDiffAt_symm (f₀' := D) ?_ ?_ ?_
      · rw [hψq]; exact Ψ.map_source (hbox _ hx).1
      · rw [hsy, hD]; exact (hGx.differentiableAt hn).hasFDerivAt
      · rw [hsy]; exact hGx
    exact (ContMDiffAt.comp q h1.contMDiffAt (contMDiffAt_of_mem_maximalAtlas hψn hqψ)).contMDiffWithinAt
  · have hx := hmem hx
    exact (ContMDiffAt.comp x (contMDiffAt_symm_of_mem_maximalAtlas hψn (hbox x hx).2.1)
      (hGn x (hbox x hx).2.2.2.2).contMDiffAt).contMDiffWithinAt
  · exact ⟨(hbox x (hmem hx)).2.2.2.2, (hbox x (hmem hx)).2.1, Eventually.of_forall fun x ↦ rfl⟩

/-- **The straightening of a non-zero vector field on a manifold** (« Theorem 17.13 in \cite{LeeSmooth} »). `T` is a vector
field of class C^n, `n : ℕ∞`, `n ≠ 0`, on an open set `W` of a manifold of class C^{n+1} and of dimension `d + 1`, and
`T(p) ≠ 0`: some chart of class C^n, from a neighbourhood of `p` as small as wished onto a box `(-Δ, Δ) × (-ε, ε)^d`, is centred at
`p` and carries `T` to `∂/∂x₀`. -/
theorem exists_isFlowChart [FiniteDimensional ℝ E] {d : ℕ} (hd : Module.finrank ℝ E = d + 1) {n : ℕ∞} (hn : n ≠ 0)
    [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) (n + 1) M] {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {W : Set M} (hW : IsOpen W)
    (hT : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)) W) {p : M} (hp : p ∈ W)
    (hTp : T p ≠ 0) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (Δ ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)), IsFlowChart T n Δ ε p φ ∧ φ.source ⊆ N := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := (n : ℕ∞ω) + 1) le_self_add
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  set e := chartAt E p with he_def
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ((n : ℕ∞ω) + 1) M := IsManifold.chart_mem_maximalAtlas p
  have he1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas p
  have hen : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := IsManifold.chart_mem_maximalAtlas p
  have hpe : p ∈ e.source := mem_chart_source E p
  -- the field read in the chart
  set U : Set E := e.target ∩ e.symm ⁻¹' W with hU_def
  have hU : IsOpen U := e.isOpen_inter_preimage_symm hW
  set f : E → E := fun y ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) (T (e.symm y)) with hf_def
  have hf : ContDiffOn ℝ n f U := by
    have h2 := (contMDiffOn_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin le_rfl e.open_source.uniqueMDiffOn
    have h3 := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp_contMDiffOn
      ((h2.comp (hT.mono inter_subset_left) fun r (hr : r ∈ W ∩ e.source) ↦ hr.2).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hen).mono (inter_subset_left : U ⊆ e.target))
        fun y hy ↦ ⟨hy.2, e.map_target hy.1⟩)
    refine h3.contDiffOn.congr fun y hy ↦ ?_
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) (T (e.symm y)) =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e e.source (e.symm y) (T (e.symm y))
    rw [mfderivWithin_of_isOpen e.open_source (e.map_target hy.1)]
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  -- `T` is recovered from `f`
  have hback : ∀ y ∈ e.target, Metric.dsymm e y (f y) = T (e.symm y) := fun y hy ↦ by
    have h1 := (Metric.mdifferentiable_of_mem_maximalAtlas he1).symm_comp_deriv (e.map_target hy)
    rw [e.right_inv hy] at h1
    exact congrArg (fun L : E →L[ℝ] E ↦ L (T (e.symm y))) h1
  have hyt : e p ∈ e.target := e.map_source hpe
  have hyU : e p ∈ U := ⟨hyt, by rw [mem_preimage, e.left_inv hpe]; exact hp⟩
  have hfp : f (e p) ≠ 0 := fun h0 ↦ by
    have h1 := hback _ hyt
    rw [h0, map_zero, e.left_inv hpe] at h1
    exact hTp h1.symm
  -- a linear isomorphism that carries `e₀` to the value of the field
  obtain ⟨L, hL⟩ : ∃ L : CoordSpace d ≃L[ℝ] E, L (stdVec 0) = f (e p) := by
    let L₀ : CoordSpace d ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hd])
    have h1 : L₀ (stdVec 0) ≠ 0 := (map_ne_zero_iff L₀ L₀.injective).2 fun h ↦ by
      have := congrArg (fun x : CoordSpace d ↦ x 0) h
      simp at this
    obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) h1 hfp
    exact ⟨L₀.trans A, hA⟩
  -- the flow from the slice `L({x₀ = 0})`
  let pr : CoordSpace d →L[ℝ] ℝ := EuclideanSpace.proj 0
  let S : CoordSpace d →L[ℝ] E := (L : CoordSpace d →L[ℝ] E) - pr.smulRight (f (e p))
  let A : CoordSpace d → ℝ × E := fun x ↦ (pr x, e p + S x)
  let G : CoordSpace d → E := fun x ↦ ODE.flow f U (A x)
  have hA : ContDiff ℝ n A := pr.contDiff.prodMk (contDiff_const.add S.contDiff)
  set O : Set (CoordSpace d) := A ⁻¹' ODE.flowDomain f U with hO_def
  have hO : IsOpen O := (ODE.isOpen_flowDomain hU hf1).preimage hA.continuous
  have hA0 : A 0 = (0, e p) := by simp [A]
  have h0O : (0 : CoordSpace d) ∈ O := by
    rw [hO_def, mem_preimage, hA0]; exact ODE.zero_mem_flowDomain.2 hyU
  have hG : ContDiffOn ℝ n G O := (ODE.contDiffOn_flow hn hU hf).comp hA.contDiffOn fun x hx ↦ hx
  have hG0 : G 0 = e p := by simp only [G, hA0, ODE.flow_zero]
  have hSe : S (stdVec 0) = 0 := by simp [S, pr, hL]
  have hGL : HasFDerivAt G (L : CoordSpace d →L[ℝ] E) 0 := by
    have h1 := (ODE.hasStrictFDerivAt_flow hU hf1 (ODE.zero_mem_flowDomain.2 hyU)).hasFDerivAt
    have h2 : HasFDerivAt A (pr.prod S) 0 := pr.hasFDerivAt.prodMk (S.hasFDerivAt.const_add _)
    rw [← hA0] at h1
    refine (h1.comp 0 h2).congr_fderiv ?_
    ext1 v
    simp [S]
    rw [hA0, ODE.flow_zero]
    abel
  -- along `x₀`, `G` is the flow
  have hline : ∀ x ∈ O, fderiv ℝ G x (stdVec 0) = f (G x) := by
    intro x hx
    have h1 : HasFDerivAt G (fderiv ℝ G x) x := ((hG.contDiffAt (hO.mem_nhds hx)).differentiableAt hn').hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ x + (s - pr x) • (stdVec 0 : CoordSpace d)) (stdVec 0) (pr x) := by
      simpa using (((hasDerivAt_id (pr x)).sub_const (pr x)).smul_const (stdVec 0 : CoordSpace d)).const_add x
    have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (l := G) (pr x) h1 h2 (by simp)
    have h4 : G ∘ (fun s : ℝ ↦ x + (s - pr x) • (stdVec 0 : CoordSpace d)) = fun s ↦ ODE.flow f U (s, e p + S x) := by
      ext1 s
      have h5 : pr (stdVec 0) = 1 := by simp [pr]
      change ODE.flow f U (pr _, e p + S _) = _
      rw [map_add, map_smul, h5, map_add, map_smul, hSe]
      simp
    rw [h4] at h3
    exact h3.unique (ODE.hasDerivAt_flow hU hf1 (hx : (pr x, e p + S x) ∈ _))
  obtain ⟨ε, φ, hε, ht, hsN, hps, hp0, hφ, hφs, hφG⟩ :=
    exists_chart_of_parametrisation (n := (n : ℕ∞ω)) hn' hO h0O hG hG0 L hGL hN
  refine ⟨ε, ε, φ, ⟨hε, hε, by rw [ht, flowBox_self], hps, hp0, hφ, hφs, fun x hx ↦ ?_⟩, hsN⟩
  obtain ⟨hxO, hxe, hev⟩ := hφG x hx
  have h1 := (contMDiffAt_symm_of_mem_maximalAtlas he1 hxe).mdifferentiableAt one_ne_zero
  have h2 : HasFDerivAt G (fderiv ℝ G x) x := ((hG.contDiffAt (hO.mem_nhds hxO)).differentiableAt hn').hasFDerivAt
  have h3 := (HasMFDerivAt.comp x h1.hasMFDerivAt h2.hasMFDerivAt).congr_of_eventuallyEq hev
  have h4 : (chartVector (E := E) φ x (stdVec 0) : E) = Metric.dsymm e (G x) (fderiv ℝ G x (stdVec 0)) :=
    congrArg (fun L : CoordSpace d →L[ℝ] E ↦ L (stdVec 0)) h3.mfderiv
  have h5 : φ.symm x = e.symm (G x) := hev.self_of_nhds
  rw [hline x hxO, hback _ hxe] at h4
  rw [h5]
  exact h4

end Lorentz
