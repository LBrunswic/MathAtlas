import Lorentz.Constraints.Calculus
import Lorentz.InitialData

/-!
# The vacuum constraint equations of initial data `(ḡ, k̄)`

Target T-lor-constraints (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 3. No label is marked. Source: Sbierski,
*On the existence of a maximal Cauchy development* (arXiv:1309.7591), `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:353–358`:

> \emph{Initial data} \((\overline{M},\bar{g},\bar{k})\) for the vacuum Einstein equations consists of a connected \(d\)-dimensional
> Riemannian manifold \((\overline{M},\bar{g})\) together with a symmetric \(2\)-covariant tensor field \(\bar{k}\) on
> \(\overline{M}\) that satisfy the \emph{constraint equations}:
> \(\bar{R} - |\bar{k}|^2 + (\tr{\bar{k}})^2 =0\), \(\bar{\nabla}^i \bar{k}_{ij} - \bar{\nabla}_j\tr{\bar{k}} =0\),
> where \(\bar{R}\) denotes the scalar curvature and \(\bar{\nabla}\) denotes the Levi-Civita connection on \(\overline{M}\).

* `formIn T e`: the coefficients in the chart `e` of a field `T` of bilinear forms on the tangent spaces.
* `InitialData.scalarCurvature`: `R̄`. `InitialData.trace`: `tr k̄`. `InitialData.normSq`: `|k̄|²`. `InitialData.divergence`:
  `w ↦ ∇̄^i k̄_{ij} w^j`. The trace and the norm are algebraic on `T_x Sig`; `R̄` and the divergence are computed in the preferred chart
  at `x`.
* `scalarCurvature_eq_chart`, `trace_eq_chart`, `normSq_eq_chart`, `divergence_eq_chart`, `dTrace_eq_chart`: **their values in
  every chart** of the smooth atlas, so they do not depend on the chart. `dTrace_apply`: `d(tr k̄)(w) = tr (∇̄_w k̄)`.
* `InitialData.SatisfiesVacuumConstraints`: **the two constraint equations, as printed**.
* `InitialData.neg`, `satisfiesVacuumConstraints_neg_iff`: they are invariant under `k̄ ↦ -k̄`. The paper gives no sign for the second
  fundamental form, and none is needed.

## Conventions

`R̄` is the trace of `Ric(v, w) = tr (u ↦ R(u, v)w)`, positive on round spheres (by hand); it is `-d(d-1)` for the unit hyperboloid
(`hyperboloid_scalarCurvature`, `Constraints/Examples.lean`). `|k̄|² = k̄_{ij} k̄^{ij}` and `tr k̄ = k̄_i^i`. The paper gives no
convention for the sign of `R̄`. With the other sign the data of the hyperboloid, `d ≥ 2`, induced by Minkowski's metric, would not satisfy
the first equation.

## Hypothesis checklist

| paper | here |
|---|---|
| `ḡ`, `k̄` smooth | ✓ carried by `InitialData` |
| `M̄` connected | not used here; asked in `Constraints/Development.lean` |
| dimension `d ≥ 1` | not used here |

## SCOPE (disclosed)

* `scalarCurvature`, `divergence` and `dTrace` are meant on a manifold of class C^∞ with `K` of finite dimension, as in the theorems on
  charts.
* No connection is defined on `Sig`: `∇̄` is written with the Christoffel map of a chart.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe v w

variable {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type v} [TopologicalSpace Sig] [ChartedSpace K Sig]

/-! ### Fields of bilinear forms in charts -/

section Forms

variable (T : ∀ x : Sig, TangentSpace 𝓘(ℝ, K) x →L[ℝ] TangentSpace 𝓘(ℝ, K) x →L[ℝ] ℝ)

/-- The form `T_x`, on the model space. -/
def formAt (x : Sig) : K →L[ℝ] K →L[ℝ] ℝ := T x

/-- The **coefficients in the chart `e`** of a field `T` of bilinear forms, a function on the model space, meaningful on `e.target`. For
a Lorentzian metric this is `Metric.coordIn`. -/
def formIn (e : OpenPartialHomeomorph Sig K) (y : K) : K →L[ℝ] K →L[ℝ] ℝ :=
  (formAt T (e.symm y)).bilinearComp (Metric.dsymm e y) (Metric.dsymm e y)

theorem formIn_apply (e : OpenPartialHomeomorph Sig K) (y v w : K) :
    formIn T e y v w = formAt T (e.symm y) (Metric.dsymm e y v) (Metric.dsymm e y w) := rfl

variable {T} {e e' : OpenPartialHomeomorph Sig K}

/-- `T` at a point of a chart, through its coefficients. -/
theorem apply_eq_formIn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig) {x : Sig} (hx : x ∈ e.source)
    (v w : K) : formAt T x v w = formIn T e (e x) (Metric.dchart e x v) (Metric.dchart e x w) := by
  have h' : ∀ u : K, Metric.dsymm e (e x) (Metric.dchart e x u) = u := fun u ↦
    congrArg (fun L : K →L[ℝ] K ↦ L u) (Metric.dsymm_comp_dchart he hx)
  rw [formIn_apply, h', h', e.left_inv hx]

/-- **The change of charts** of the coefficients: `T_e = φ^* T_{e'}` for `φ = e' ∘ e⁻¹`, near a point. -/
theorem formIn_eventuallyEq (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig) {y : K} (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source) :
    formIn T e =ᶠ[𝓝 y] pullField (formIn T e') fun z ↦ e' (e.symm z) := by
  filter_upwards [e.open_target.mem_nhds hy, (e.symm.continuousAt hy).preimage_mem_nhds (e'.open_source.mem_nhds hy')] with z hz hz'
  ext v w
  rw [pullField_apply, Metric.fderiv_change he he' hz hz', formIn_apply, apply_eq_formIn (T := T) he' hz']
  rfl

variable [IsManifold 𝓘(ℝ, K) 1 Sig]

set_option backward.isDefEq.respectTransparency false in
/-- In a preferred chart, the coefficients are those of the trivialisation of the bundle of bilinear forms. -/
theorem formIn_chartAt (x₀ : Sig) {y : K} (hy : y ∈ (chartAt K x₀).target) : formIn T (chartAt K x₀) y =
    (trivializationAt (K →L[ℝ] K →L[ℝ] ℝ) (fun x : Sig ↦ TangentSpace 𝓘(ℝ, K) x →L[ℝ] TangentSpace 𝓘(ℝ, K) x →L[ℝ] ℝ) x₀
      ⟨(chartAt K x₀).symm y, T ((chartAt K x₀).symm y)⟩).2 := by
  have hx : (chartAt K x₀).symm y ∈ (chartAt K x₀).source := (chartAt K x₀).map_target hy
  have h := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, K)) hx
  have h2 : (extChartAt 𝓘(ℝ, K) x₀) ((chartAt K x₀).symm y) = y := by
    simp [(chartAt K x₀).right_inv hy]
  rw [h2] at h
  ext v w
  rw [formIn_apply]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  have hb : (chartAt K x₀).symm y ∈ (trivializationAt (K →L[ℝ] ℝ)
      (fun x : Sig ↦ TangentSpace 𝓘(ℝ, K) x →L[ℝ] ℝ) x₀).baseSet := by
    simpa using hx
  have hD : ∀ u : K, (trivializationAt K (TangentSpace 𝓘(ℝ, K)) x₀).symm
      ((chartAt K x₀).symm y) u = Metric.dsymm (chartAt K x₀) y u := by
    intro u
    have := congrArg (fun L ↦ L u) h
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, mfld_simps] at this
    exact this
  simp
  rw [Trivialization.linearMapAt_apply, if_pos hb, hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply, Trivialization.symmL_apply]
  rw [hD, hD]
  simp only [formAt]
  simp
  try rfl

/-- The coefficients of a C^n field are C^n in every chart of the C^{n+1} atlas. -/
theorem contDiffAt_formIn {n k : ℕ∞ω} (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, K) k Sig]
    (h : ContMDiff 𝓘(ℝ, K) (𝓘(ℝ, K).prod 𝓘(ℝ, K →L[ℝ] K →L[ℝ] ℝ)) n (fun x ↦ TotalSpace.mk' (K →L[ℝ] K →L[ℝ] ℝ)
      (E := fun x : Sig ↦ TangentSpace 𝓘(ℝ, K) x →L[ℝ] TangentSpace 𝓘(ℝ, K) x →L[ℝ] ℝ) x (T x)))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) k Sig) {y : K} (hy : y ∈ e.target) : ContDiffAt ℝ n (formIn T e) y := by
  have hn : n ≤ k := le_self_add.trans hk
  have h1 : 1 ≤ k := le_add_self.trans hk
  haveI : IsManifold 𝓘(ℝ, K) n Sig := .of_le hn
  set x := e.symm y with hxy
  have hx : e.symm y ∈ (chartAt K x).source := mem_chart_source K x
  have hc : chartAt K x ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) k Sig := IsManifold.chart_mem_maximalAtlas x
  have hφ := Metric.contDiffAt_change he hc hy hx
  have h2 : ContDiffAt ℝ n (formIn T (chartAt K x)) (chartAt K x x) := by
    have h3 := (contMDiffAt_section x).1 (h x)
    have h4 : ContMDiffAt 𝓘(ℝ, K) 𝓘(ℝ, K) n (chartAt K x).symm (chartAt K x x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_target K x)
    refine (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq (f := (chartAt K x).symm) h3 h4
      ((chartAt K x).left_inv (mem_chart_source K x)))).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt K x).open_target.mem_nhds (mem_chart_target K x)] with z hz
    exact formIn_chartAt x hz
  refine ContDiffAt.congr_of_eventuallyEq ?_ (formIn_eventuallyEq
    (IsManifold.maximalAtlas_subset_of_le h1 he) (IsManifold.maximalAtlas_subset_of_le h1 hc) hy hx)
  exact contDiffAt_pullField h2 (hφ.of_le hk)

end Forms

/-! ### The tensors of initial data -/

namespace InitialData

variable [IsManifold 𝓘(ℝ, K) 1 Sig] (D : InitialData K Sig)

/-- The coefficients of `ḡ` in the chart `e`. -/
def metricIn (e : OpenPartialHomeomorph Sig K) : K → K →L[ℝ] K →L[ℝ] ℝ := formIn D.metric.inner e

/-- The coefficients of `k̄` in the chart `e`. -/
def secondIn (e : OpenPartialHomeomorph Sig K) : K → K →L[ℝ] K →L[ℝ] ℝ := formIn D.second e

/-- **The trace** `tr k̄ = k̄_i^i`, for `ḡ`. -/
def trace (x : Sig) : ℝ := formTrace (formAt D.metric.inner x) (formAt D.second x)

/-- **The square of the norm** `|k̄|² = k̄_{ij} k̄^{ij}`, for `ḡ`. -/
def normSq (x : Sig) : ℝ := formNormSq (formAt D.metric.inner x) (formAt D.second x)

section Defs

variable [FiniteDimensional ℝ K]

/-- **The scalar curvature** `R̄` of `ḡ` at `x`: the trace of its Ricci tensor, with the conventions of `Ricci/Curvature`. It is computed in
the preferred chart at `x`; `scalarCurvature_eq_chart` gives it in every chart. -/
def scalarCurvature (x : Sig) : ℝ := scalarCurvIn (D.metricIn (chartAt K x)) (chartAt K x x)

/-- **The divergence** `w ↦ ∇̄^i k̄_{ij} w^j` of `k̄` at `x`, for the Levi-Civita connection of `ḡ`. It is computed in the preferred chart at
`x`; `divergence_eq_chart` gives it in every chart. -/
def divergence (x : Sig) : TangentSpace 𝓘(ℝ, K) x →ₗ[ℝ] ℝ :=
  divIn (K := K) (D.metricIn (chartAt K x)) (D.secondIn (chartAt K x)) (chartAt K x x)

/-- **The differential of the trace**, `w ↦ (∇̄_j tr k̄) w^j`, at `x`. -/
def dTrace (x : Sig) : TangentSpace 𝓘(ℝ, K) x →L[ℝ] ℝ := mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ) D.trace x

/-- **The vacuum constraint equations** (Sbierski 1309.7591, `Maximal_GHD2.tex:354–357`), as printed: `R̄ - |k̄|² + (tr k̄)² = 0` and
`∇̄^i k̄_{ij} - ∇̄_j tr k̄ = 0`, the second on every tangent vector `w^j`. -/
structure SatisfiesVacuumConstraints : Prop where
  /-- The Hamiltonian constraint. -/
  hamiltonian : ∀ x, D.scalarCurvature x - D.normSq x + D.trace x ^ 2 = 0
  /-- The momentum constraint. -/
  momentum : ∀ (x : Sig) (w : TangentSpace 𝓘(ℝ, K) x), D.divergence x w - D.dTrace x w = 0

/-- Data with the same fields satisfy the constraints together. -/
theorem SatisfiesVacuumConstraints.congr {D D' : InitialData K Sig} (h : D.SatisfiesVacuumConstraints)
    (h₁ : ∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x), D.metric.inner x v w = D'.metric.inner x v w)
    (h₂ : ∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x), D.second x v w = D'.second x v w) : D'.SatisfiesVacuumConstraints := by
  have e₁ : D.metric.inner = D'.metric.inner := funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext (h₁ x v)
  have e₂ : D.second = D'.second := funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext (h₂ x v)
  have t : D.trace = D'.trace := by unfold trace; rw [e₁, e₂]
  refine ⟨fun x ↦ ?_, fun x w ↦ ?_⟩
  · have h3 := h.hamiltonian x
    unfold scalarCurvature normSq metricIn at h3 ⊢
    rw [← t, ← e₁, ← e₂]; exact h3
  · have h3 := h.momentum x w
    unfold divergence metricIn secondIn dTrace at h3 ⊢
    rw [← t, ← e₁, ← e₂]; exact h3

end Defs

/-! ### The coefficients of `ḡ` and `k̄` -/

section Coefficients

variable {D} {e e' : OpenPartialHomeomorph Sig K}

theorem metricIn_symm (e : OpenPartialHomeomorph Sig K) (y v w : K) : D.metricIn e y v w = D.metricIn e y w v :=
  D.metric.symm (e.symm y) _ _

theorem secondIn_symm (e : OpenPartialHomeomorph Sig K) (y v w : K) : D.secondIn e y v w = D.secondIn e y w v :=
  D.second_symm (e.symm y) _ _

theorem contDiffAt_metricIn [IsManifold 𝓘(ℝ, K) ∞ Sig] (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) ∞ Sig) {y : K}
    (hy : y ∈ e.target) : ContDiffAt ℝ ∞ (D.metricIn e) y := contDiffAt_formIn (by rfl) D.metric.contMDiff he hy

theorem contDiffAt_secondIn [IsManifold 𝓘(ℝ, K) ∞ Sig] (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) ∞ Sig) {y : K}
    (hy : y ∈ e.target) : ContDiffAt ℝ ∞ (D.secondIn e) y := contDiffAt_formIn (by rfl) D.contMDiff_second he hy

variable [FiniteDimensional ℝ K]

theorem isInvertible_inner (x : Sig) : (formAt D.metric.inner x).IsInvertible :=
  isInvertible_of_pos fun v hv ↦ D.metric.pos x v hv

theorem isInvertible_metricIn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig) {y : K} (hy : y ∈ e.target) :
    (D.metricIn e y).IsInvertible :=
  isInvertible_of_pos fun _ hv ↦ D.metric.pos (e.symm y) _ fun h0 ↦
    hv ((Metric.isInvertible_dsymm he hy).injective (h0.trans (map_zero _).symm))

theorem eventually_isInvertible_metricIn (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig) {y : K} (hy : y ∈ e.target) :
    ∀ᶠ z in 𝓝 y, (D.metricIn e z).IsInvertible := by
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  exact isInvertible_metricIn he hz

end Coefficients

/-! ### Independence of the chart -/

section Chart

variable {D} [FiniteDimensional ℝ K] {e : OpenPartialHomeomorph Sig K} {x : Sig}

/-- **The trace in any chart.** -/
theorem trace_eq_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig) (hx : x ∈ e.source) :
    D.trace x = formTrace (D.metricIn e (e x)) (D.secondIn e (e x)) :=
  formTrace_pullback (Metric.isInvertible_dchart he hx).bijective (isInvertible_inner x)
    (isInvertible_metricIn he (e.map_source hx)) (apply_eq_formIn he hx) (apply_eq_formIn he hx)

/-- **The norm in any chart.** -/
theorem normSq_eq_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig) (hx : x ∈ e.source) :
    D.normSq x = formNormSq (D.metricIn e (e x)) (D.secondIn e (e x)) :=
  formNormSq_pullback (Metric.isInvertible_dchart he hx).bijective (isInvertible_inner x)
    (isInvertible_metricIn he (e.map_source hx)) (apply_eq_formIn he hx) (apply_eq_formIn he hx)

variable [IsManifold 𝓘(ℝ, K) ∞ Sig]

private theorem h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

private theorem h1i : (1 : ℕ∞ω) ≤ ∞ := show ((1 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

omit [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- The derivative of the change of charts `e ∘ c⁻¹`, `c` the preferred chart at `x`, is `de`. -/
private theorem fderiv_change_chartAt (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig) (hx : x ∈ e.source) :
    fderiv ℝ (fun z ↦ e ((chartAt K x).symm z)) (chartAt K x x) = Metric.dchart e x := by
  have hc : chartAt K x ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig := IsManifold.chart_mem_maximalAtlas x
  have hs : (chartAt K x).symm (chartAt K x x) = x := (chartAt K x).left_inv (mem_chart_source K x)
  have h1 := Metric.dsymm_comp_dchart hc (mem_chart_source K x)
  rw [Metric.dchart_chartAt, ContinuousLinearMap.comp_id] at h1
  rw [Metric.fderiv_change hc he (mem_chart_target K x) (by rwa [hs]), h1, ContinuousLinearMap.comp_id, hs]

/-- **The scalar curvature in any chart**: it does not depend on the chart. -/
theorem scalarCurvature_eq_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) ∞ Sig) (hx : x ∈ e.source) :
    D.scalarCurvature x = scalarCurvIn (D.metricIn e) (e x) := by
  have he1 := IsManifold.maximalAtlas_subset_of_le h1i he
  have hc : chartAt K x ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) ∞ Sig := IsManifold.chart_mem_maximalAtlas x
  have hc1 := IsManifold.maximalAtlas_subset_of_le h1i hc
  have hs : (chartAt K x).symm (chartAt K x x) = x := (chartAt K x).left_inv (mem_chart_source K x)
  have ht := mem_chart_target K x
  have h := scalarCurvIn_pullback (B' := D.metricIn e) (φ := fun z ↦ e ((chartAt K x).symm z))
    ((Metric.contDiffAt_change hc he ht (by rwa [hs])).of_le h2i)
    (by rw [fderiv_change_chartAt he1 hx]; exact (Metric.isInvertible_dchart he1 hx).bijective)
    (formIn_eventuallyEq hc1 he1 ht (by rwa [hs])) ((contDiffAt_metricIn hc ht).of_le h2i)
    (by rw [hs]; exact (contDiffAt_metricIn he (e.map_source hx)).of_le h2i) (D.metricIn_symm e)
    (eventually_isInvertible_metricIn hc1 ht) (by rw [hs]; exact eventually_isInvertible_metricIn he1 (e.map_source hx))
  rw [hs] at h
  exact h

/-- **The divergence in any chart**: it does not depend on the chart. -/
theorem divergence_eq_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) ∞ Sig) (hx : x ∈ e.source) (w : TangentSpace 𝓘(ℝ, K) x) :
    D.divergence x w = divIn (D.metricIn e) (D.secondIn e) (e x) (Metric.dchart e x w) := by
  have he1 := IsManifold.maximalAtlas_subset_of_le h1i he
  have hc : chartAt K x ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) ∞ Sig := IsManifold.chart_mem_maximalAtlas x
  have hc1 := IsManifold.maximalAtlas_subset_of_le h1i hc
  have hs : (chartAt K x).symm (chartAt K x x) = x := (chartAt K x).left_inv (mem_chart_source K x)
  have ht := mem_chart_target K x
  have h := divIn_pullback (B' := D.metricIn e) (k' := D.secondIn e) (φ := fun z ↦ e ((chartAt K x).symm z))
    ((Metric.contDiffAt_change hc he ht (by rwa [hs])).of_le h2i)
    (by rw [fderiv_change_chartAt he1 hx]; exact (Metric.isInvertible_dchart he1 hx).bijective)
    (formIn_eventuallyEq hc1 he1 ht (by rwa [hs])) ((contDiffAt_metricIn hc ht).of_le h2i)
    (by rw [hs]; exact (contDiffAt_metricIn he (e.map_source hx)).of_le h2i) (D.metricIn_symm e)
    (eventually_isInvertible_metricIn hc1 ht) (by rw [hs]; exact eventually_isInvertible_metricIn he1 (e.map_source hx))
    (by rw [hs]; exact (contDiffAt_secondIn he (e.map_source hx)).differentiableAt (by simp))
    (formIn_eventuallyEq (T := D.second) hc1 he1 ht (by rwa [hs])) w
  rw [fderiv_change_chartAt he1 hx, hs] at h
  exact h

/-- **The differential of the trace in any chart.** -/
theorem dTrace_eq_chart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) ∞ Sig) (hx : x ∈ e.source)
    (w : TangentSpace 𝓘(ℝ, K) x) : D.dTrace x w =
      fderiv ℝ (fun y ↦ formTrace (D.metricIn e y) (D.secondIn e y)) (e x) (Metric.dchart e x w) := by
  have he1 := IsManifold.maximalAtlas_subset_of_le h1i he
  have h1 := (hasFDerivAt_formTrace ((D.contDiffAt_metricIn he (e.map_source hx)).of_le h1i)
    (.of_forall (D.metricIn_symm e)) (eventually_isInvertible_metricIn he1 (e.map_source hx))
    ((D.contDiffAt_secondIn he (e.map_source hx)).differentiableAt (by simp))).1
  have h2 := h1.hasFDerivAt.hasMFDerivAt.comp x ((Metric.mdifferentiable_of_mem_maximalAtlas he1).mdifferentiableAt hx).hasMFDerivAt
  have h3 : D.trace =ᶠ[𝓝 x] (fun y ↦ formTrace (D.metricIn e y) (D.secondIn e y)) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact trace_eq_chart he1 hy
  rw [dTrace, (h2.congr_of_eventuallyEq h3).mfderiv]
  rfl

/-- **`d(tr k̄)(w) = tr (∇̄_w k̄)`**, in any chart. -/
theorem dTrace_apply (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) ∞ Sig) (hx : x ∈ e.source)
    (w : TangentSpace 𝓘(ℝ, K) x) : D.dTrace x w =
      formTrace (D.metricIn e (e x)) (covDerivForm (christoffel (D.metricIn e)) (D.secondIn e) (e x) (Metric.dchart e x w)) := by
  rw [dTrace_eq_chart he hx]
  exact (hasFDerivAt_formTrace ((D.contDiffAt_metricIn he (e.map_source hx)).of_le h1i)
    (.of_forall (D.metricIn_symm e)) (eventually_isInvertible_metricIn (IsManifold.maximalAtlas_subset_of_le h1i he)
      (e.map_source hx)) ((D.contDiffAt_secondIn he (e.map_source hx)).differentiableAt (by simp))).2 _

/-- **The constraint equations in a chart**: data satisfy them exactly when, at each point, they hold in one chart (hence in all). -/
theorem satisfiesVacuumConstraints_iff_chart (c : Sig → OpenPartialHomeomorph Sig K)
    (hc : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) ∞ Sig) (hx : ∀ x, x ∈ (c x).source) : D.SatisfiesVacuumConstraints ↔
      ∀ x, (scalarCurvIn (D.metricIn (c x)) (c x x) - formNormSq (D.metricIn (c x) (c x x)) (D.secondIn (c x) (c x x)) +
        formTrace (D.metricIn (c x) (c x x)) (D.secondIn (c x) (c x x)) ^ 2 = 0) ∧
        ∀ w, divIn (D.metricIn (c x)) (D.secondIn (c x)) (c x x) w -
          fderiv ℝ (fun y ↦ formTrace (D.metricIn (c x) y) (D.secondIn (c x) y)) (c x x) w = 0 := by
  have h1 := fun x ↦ IsManifold.maximalAtlas_subset_of_le h1i (hc x)
  constructor
  · intro h x
    have a := h.hamiltonian x
    rw [scalarCurvature_eq_chart (hc x) (hx x), normSq_eq_chart (h1 x) (hx x), trace_eq_chart (h1 x) (hx x)] at a
    refine ⟨a, fun w ↦ ?_⟩
    obtain ⟨v, rfl⟩ := (Metric.isInvertible_dchart (h1 x) (hx x)).surjective w
    have b := h.momentum x v
    rw [divergence_eq_chart (hc x) (hx x), dTrace_eq_chart (hc x) (hx x)] at b
    exact b
  · refine fun h ↦ ⟨fun x ↦ ?_, fun x w ↦ ?_⟩
    · rw [scalarCurvature_eq_chart (hc x) (hx x), normSq_eq_chart (h1 x) (hx x), trace_eq_chart (h1 x) (hx x)]
      exact (h x).1
    · rw [divergence_eq_chart (hc x) (hx x), dTrace_eq_chart (hc x) (hx x)]
      exact (h x).2 _

end Chart

/-! ### The sign of `k̄` -/

section Neg

/-- The data `(ḡ, -k̄)`. -/
def neg : InitialData K Sig where
  metric := D.metric
  second x := -D.second x
  second_symm x v w := congrArg Neg.neg (D.second_symm x v w)
  contMDiff_second := D.contMDiff_second.neg_section

variable [FiniteDimensional ℝ K]

omit [FiniteDimensional ℝ K] in
theorem neg_trace (x : Sig) : D.neg.trace x = -D.trace x := formTrace_neg _ _

omit [FiniteDimensional ℝ K] in
theorem neg_normSq (x : Sig) : D.neg.normSq x = D.normSq x := formNormSq_neg _ _

theorem neg_scalarCurvature (x : Sig) : D.neg.scalarCurvature x = D.scalarCurvature x := rfl

theorem neg_divergence (x : Sig) (w : TangentSpace 𝓘(ℝ, K) x) : D.neg.divergence x w = -D.divergence x w := by
  exact divIn_neg (K := K) _ (D.secondIn (chartAt K x)) _ w

omit [FiniteDimensional ℝ K] in
theorem neg_dTrace (x : Sig) : D.neg.dTrace x = -D.dTrace x := by
  have h1 : D.neg.trace = -D.trace := funext fun x ↦ D.neg_trace x
  rw [dTrace, h1, mfderiv_neg]; rfl

variable {D}

/-- **The constraint equations are invariant under `k̄ ↦ -k̄`**, so the sign of the second fundamental form does not matter. -/
theorem satisfiesVacuumConstraints_neg_iff : D.neg.SatisfiesVacuumConstraints ↔ D.SatisfiesVacuumConstraints := by
  have key : ∀ D : InitialData K Sig, D.SatisfiesVacuumConstraints → D.neg.SatisfiesVacuumConstraints := fun D h ↦ by
    refine ⟨fun x ↦ ?_, fun x w ↦ ?_⟩
    · rw [neg_trace, neg_normSq, neg_scalarCurvature, neg_sq]; exact h.hamiltonian x
    · have h1 : D.neg.dTrace x w = -D.dTrace x w := congrArg (fun L : K →L[ℝ] ℝ ↦ L w) (D.neg_dTrace x)
      rw [neg_divergence, h1]
      linarith [h.momentum x w]
  refine ⟨fun h ↦ (key _ h).congr (fun _ _ _ ↦ rfl) fun x v w ↦ ?_, key D⟩
  exact neg_neg _

end Neg

end InitialData

end Lorentz
