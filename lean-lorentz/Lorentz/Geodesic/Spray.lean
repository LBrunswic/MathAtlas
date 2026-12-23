import Lorentz.Geodesic.Christoffel
import Lorentz.MetricRegularity
import Lorentz.OdeDependence

/-!
# The geodesic spray of a Lorentzian metric in a chart, and its flow

For a chart `e`, `Metric.coordIn e` are the coefficients of `g`; the Christoffel map, the spray and
the geodesic flow are those of this field of bilinear forms.

* `Metric.IsStrong`: the flat map `T_x M → T_x' M` is invertible at every point. It is an instance
  when `E` is finite-dimensional, and it holds for `ℝ × F`, `F` a Hilbert space.
* `Metric.IsCkMetric.contDiffAt_coordIn`: the coefficients of a C^n metric are C^n in every chart of
  the C^{n+1} atlas.
* `Metric.christoffelIn`, with `christoffelIn_koszul`, `eq_christoffelIn_iff`, `christoffelIn_symm`,
  `contDiffOn_christoffelIn` and the change of charts `christoffelIn_change`.
* `Metric.sprayIn e`, the field `(x, v) ↦ (v, -Γ_x(v, v))` on `e.target ×ˢ univ`, and
  `contDiffOn_sprayIn`.
* `Metric.geodesicFlowIn e`, its maximal flow, a function of `(t, (x, v))`:
  `contDiffOn_geodesicFlowIn` (C^{n-1} jointly, on an open domain),
  `geodesicFlowIn_smul` (homogeneity: `γ_{x,cv}(t) = γ_{x,v}(ct)`) and
  `geodesicFlowDomainIn_mem_nhds` (near the zero section the flow is defined up to any time, so the
  exponential map is `(x, v) ↦ (geodesicFlowIn e (1, (x, v))).1` there).

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `E` finite-dimensional | ⚠ weakened: `g.IsStrong` (an instance in finite dimension) |
| `g.IsCkMetric n`, `n ≥ 2`, on a C^{n+1} manifold | ⚠ weakened to C¹ on C² for the algebra; ✓ carried for the regularity, as `m + 1 ≤ n`, `m ≠ 0`, for a conclusion of class C^m |

## SCOPE (disclosed)

* `christoffelIn e`, `sprayIn e` are junk values outside `e.target`; every statement is on it.
* The regularity of the flow is in `ℕ∞` (finite or `∞`), as in `ODE.contDiffOn_flow`; the analytic
  case is not treated.
* The spray is not put on the tangent bundle: see the root module `Geodesic.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

/-! ### Strong metrics -/

/-- The metric is **strong**: at every point the flat map `v ↦ g(v, ·)`, from the tangent space to
its dual, is invertible. Automatic in finite dimension (`isStrong_of_finiteDimensional`); in
infinite dimension this is what gives a vector `Γ(v, w)` from the Koszul formula. -/
class IsStrong (g : Metric E M) : Prop where
  isInvertible : ∀ x : M, (g.form x).IsInvertible

theorem form_injective (g : Metric E M) (x : M) : Function.Injective (g.form x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra h0
  obtain ⟨t, -, ht⟩ := g.signature x
  have h1 : g.val x t v = 0 := by
    rw [g.symm]; exact congrArg (fun L : E →L[ℝ] ℝ ↦ L t) hv
  have h2 : g.val x v v = 0 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hv
  exact (ht v h1 h0).ne' h2

/-- In finite dimension every metric is strong. -/
instance isStrong_of_finiteDimensional [FiniteDimensional ℝ E] (g : Metric E M) : g.IsStrong := by
  refine ⟨fun x ↦ ?_⟩
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (g.form x : E →ₗ[ℝ] E →L[ℝ] ℝ)
    (g.form_injective x) hdim).toContinuousLinearEquiv, by ext; rfl⟩

/-- The model space of a strong metric is complete, being isomorphic to its dual. -/
theorem IsStrong.completeSpace (g : Metric E M) [hg : g.IsStrong] [Nonempty M] :
    CompleteSpace E := by
  obtain ⟨e, -⟩ := hg.isInvertible (Classical.arbitrary M)
  have h : IsUniformEmbedding e.toLinearEquiv.toEquiv := e.isUniformEmbedding
  exact (completeSpace_congr h).2 (inferInstanceAs (CompleteSpace (E →L[ℝ] ℝ)))

theorem IsStrong.completeSpace_of_mem (g : Metric E M) [g.IsStrong] {e : OpenPartialHomeomorph M E}
    {y : E} (_ : y ∈ e.target) : CompleteSpace E :=
  haveI : Nonempty M := ⟨e.symm y⟩
  IsStrong.completeSpace g

/-! ### The coefficients in a chart -/

variable (g : Metric E M) {e e' : OpenPartialHomeomorph M E}

theorem coordIn_symm (e : OpenPartialHomeomorph M E) (y v w : E) :
    g.coordIn e y v w = g.coordIn e y w v :=
  g.symm (e.symm y) (dsymm e y v) (dsymm e y w)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The derivative at `x` of a chart, an endomorphism of the model space. The inverse of `dsymm`. -/
def dchart (e : OpenPartialHomeomorph M E) (x : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem dsymm_comp_dchart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M}
    (hx : x ∈ e.source) : dsymm e (e x) ∘L dchart e x = .id ℝ E :=
  (mdifferentiable_of_mem_maximalAtlas he).symm_comp_deriv hx

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem dchart_comp_dsymm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {y : E}
    (hy : y ∈ e.target) : dchart e (e.symm y) ∘L dsymm e y = .id ℝ E :=
  (mdifferentiable_of_mem_maximalAtlas he).comp_symm_deriv hy

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The derivative of the inverse of a chart is invertible. -/
theorem isInvertible_dsymm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {y : E}
    (hy : y ∈ e.target) : (dsymm e y).IsInvertible := by
  have h1 := dsymm_comp_dchart he (e.map_target hy)
  rw [e.right_inv hy] at h1
  exact .of_inverse h1 (dchart_comp_dsymm he hy)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem isInvertible_dchart (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M}
    (hx : x ∈ e.source) : (dchart e x).IsInvertible := by
  have h1 := dchart_comp_dsymm he (e.map_source hx)
  rw [e.left_inv hx] at h1
  exact .of_inverse h1 (dsymm_comp_dchart he hx)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The derivative of a change of charts. -/
theorem fderiv_change (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) :
    fderiv ℝ (fun z ↦ e' (e.symm z)) y = dchart e' (e.symm y) ∘L dsymm e y := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp (I'' := 𝓘(ℝ, E)) y (g := e') (f := e.symm)
    ((mdifferentiable_of_mem_maximalAtlas he').mdifferentiableAt hy')
    ((mdifferentiable_of_mem_maximalAtlas he).mdifferentiableAt_symm hy)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The derivative of a change of charts is invertible. -/
theorem isInvertible_fderiv_change (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) : (fderiv ℝ (fun z ↦ e' (e.symm z)) y).IsInvertible := by
  rw [fderiv_change he he' hy hy']
  exact (isInvertible_dchart he' hy').comp (isInvertible_dsymm he hy)

theorem isInvertible_coordIn [hg : g.IsStrong] (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {y : E} (hy : y ∈ e.target) : (g.coordIn e y).IsInvertible := by
  obtain ⟨A, hA⟩ := isInvertible_dsymm he hy
  obtain ⟨G, hG⟩ := hg.isInvertible (e.symm y)
  refine ⟨(A.trans G).trans (A.symm.arrowCongr (.refl ℝ ℝ)), ?_⟩
  ext v w
  rw [coordIn, ← hA, ← hG]
  rfl

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem contDiffAt_change {k : ℕ∞ω} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) : ContDiffAt ℝ k (fun z ↦ e' (e.symm z)) y :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas he' hy').comp y
    (contMDiffAt_symm_of_mem_maximalAtlas he hy))

/-- `coordIn_eq_pullback`, near a point. -/
theorem coordIn_eventuallyEq_pullback (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) :
    g.coordIn e =ᶠ[𝓝 y] fun z ↦ (g.coordIn e' (e' (e.symm z))).bilinearComp
      (fderiv ℝ (fun z ↦ e' (e.symm z)) z) (fderiv ℝ (fun z ↦ e' (e.symm z)) z) := by
  filter_upwards [e.open_target.mem_nhds hy,
    (e.symm.continuousAt hy).preimage_mem_nhds (e'.open_source.mem_nhds hy')] with z hz hz'
  exact g.coordIn_eq_pullback he he' hz hz'

variable {g} in
/-- The coefficients of a C^n metric are C^n in every chart of the C^{n+1} atlas. -/
theorem IsCkMetric.contDiffAt_coordIn {n k : ℕ∞ω} (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M]
    (h : g.IsCkMetric n) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) {y : E}
    (hy : y ∈ e.target) : ContDiffAt ℝ n (g.coordIn e) y := by
  have hn : n ≤ k := le_self_add.trans hk
  have h1 : 1 ≤ k := le_add_self.trans hk
  haveI : IsManifold 𝓘(ℝ, E) n M := .of_le hn
  set x := e.symm y
  have hx : e.symm y ∈ (chartAt E x).source := mem_chart_source E x
  have hc : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M := IsManifold.chart_mem_maximalAtlas x
  have hφ := contDiffAt_change he hc hy hx
  have h2 : ContDiffAt ℝ n (g.coordIn (chartAt E x)) (chartAt E x (e.symm y)) :=
    (h.contDiffAt_coord x).congr_of_eventuallyEq (g.coordIn_chartAt_eventuallyEq x)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (g.coordIn_eventuallyEq_pullback
    (IsManifold.maximalAtlas_subset_of_le h1 he) (IsManifold.maximalAtlas_subset_of_le h1 hc) hy hx)
  exact contDiff_bilinearComp_self.contDiffAt.comp y
    (f := fun z ↦ (g.coordIn (chartAt E x) (chartAt E x (e.symm z)),
      fderiv ℝ (fun z ↦ chartAt E x (e.symm z)) z))
    ((h2.comp y (f := fun z ↦ chartAt E x (e.symm z)) (hφ.of_le hn)).prodMk (hφ.fderiv_right hk))

variable {g} in
theorem IsCkMetric.differentiableAt_coordIn [IsManifold 𝓘(ℝ, E) 2 M] (h : g.IsCkMetric 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {y : E} (hy : y ∈ e.target) :
    DifferentiableAt ℝ (g.coordIn e) y :=
  (h.contDiffAt_coordIn (by norm_num) he hy).differentiableAt one_ne_zero

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem mem_atlas_one_of_two (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
  IsManifold.maximalAtlas_subset_of_le (by norm_num) he

/-! ### The Christoffel map -/

/-- The **Christoffel map** `Γ_y(v, w)` of the metric in the chart `e`, characterised by the Koszul
identity (`eq_christoffelIn_iff`). -/
def christoffelIn (e : OpenPartialHomeomorph M E) : E → E →L[ℝ] E →L[ℝ] E :=
  christoffel (g.coordIn e)

variable {g} [hs : g.IsStrong]

/-- **The Koszul identity** in a chart. -/
theorem christoffelIn_koszul (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {y : E}
    (hy : y ∈ e.target) (v w u : E) :
    g.coordIn e y (g.christoffelIn e y v w) u =
      1 / 2 * (fderiv ℝ (g.coordIn e) y v w u + fderiv ℝ (g.coordIn e) y w v u -
        fderiv ℝ (g.coordIn e) y u v w) :=
  christoffel_koszul (g.isInvertible_coordIn he hy) v w u

/-- `Γ(v, w)` is the only vector satisfying the Koszul identity. -/
theorem eq_christoffelIn_iff (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {y : E}
    (hy : y ∈ e.target) (v w z : E) :
    z = g.christoffelIn e y v w ↔ ∀ u, g.coordIn e y z u =
      1 / 2 * (fderiv ℝ (g.coordIn e) y v w u + fderiv ℝ (g.coordIn e) y w v u -
        fderiv ℝ (g.coordIn e) y u v w) :=
  eq_christoffel_iff (g.isInvertible_coordIn he hy) v w z

omit hs in
/-- The Christoffel map is symmetric. -/
theorem christoffelIn_symm [IsManifold 𝓘(ℝ, E) 2 M] (h : g.IsCkMetric 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {y : E} (hy : y ∈ e.target) (v w : E) :
    g.christoffelIn e y v w = g.christoffelIn e y w v :=
  christoffel_symm (h.differentiableAt_coordIn he hy) (.of_forall fun z ↦ g.coordIn_symm e z) v w

/-- The Christoffel map of a C^n metric is C^m, `m + 1 ≤ n`, on the target of the chart. -/
theorem contDiffOn_christoffelIn {m n k : ℕ∞ω} (hmn : m + 1 ≤ n) (hk : n + 1 ≤ k)
    [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) :
    ContDiffOn ℝ m (g.christoffelIn e) e.target := fun _ hy ↦
  haveI := IsStrong.completeSpace_of_mem g hy
  (contDiffAt_christoffel hmn (h.contDiffAt_coordIn hk he hy) (g.isInvertible_coordIn
    (IsManifold.maximalAtlas_subset_of_le (le_add_self.trans hk) he) hy)).contDiffWithinAt

/-- **The change of charts of the Christoffel map**: with `φ = e' ∘ e⁻¹`,
`Dφ(Γ(v, w)) = D²φ(v, w) + Γ'(Dφ v, Dφ w)`. -/
theorem christoffelIn_change [IsManifold 𝓘(ℝ, E) 2 M] (h : g.IsCkMetric 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) (v w : E) :
    fderiv ℝ (fun z ↦ e' (e.symm z)) y (g.christoffelIn e y v w) =
      fderiv ℝ (fderiv ℝ fun z ↦ e' (e.symm z)) y v w +
        g.christoffelIn e' (e' (e.symm y)) (fderiv ℝ (fun z ↦ e' (e.symm z)) y v)
          (fderiv ℝ (fun z ↦ e' (e.symm z)) y w) := by
  have h1 := mem_atlas_one_of_two he
  have h1' := mem_atlas_one_of_two he'
  exact christoffel_pullback (φ := fun z ↦ e' (e.symm z)) (contDiffAt_change he he' hy hy')
    (h.differentiableAt_coordIn he' (e'.map_source hy')) (g.coordIn_symm e' _)
    (g.coordIn_eventuallyEq_pullback h1 h1' hy hy') (g.isInvertible_coordIn h1 hy)
    (g.isInvertible_coordIn h1' (e'.map_source hy'))
    (isInvertible_fderiv_change h1 h1' hy hy').surjective v w

/-! ### The spray and its flow -/

variable (g) in
/-- The **geodesic spray** in the chart `e`: the vector field `(x, v) ↦ (v, -Γ_x(v, v))`, on
`e.target ×ˢ univ`. -/
def sprayIn (e : OpenPartialHomeomorph M E) : E × E → E × E := spray (g.coordIn e)

omit hs in
theorem sprayIn_apply (p : E × E) :
    g.sprayIn e p = (p.2, -g.christoffelIn e p.1 p.2 p.2) := rfl

omit [NormedSpace ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] in
theorem isOpen_sprayDomain (e : OpenPartialHomeomorph M E) :
    IsOpen (e.target ×ˢ (univ : Set E)) := e.open_target.prod isOpen_univ

/-- The spray of a C^n metric is C^m, `m + 1 ≤ n`. -/
theorem contDiffOn_sprayIn {m n k : ℕ∞ω} (hmn : m + 1 ≤ n) (hk : n + 1 ≤ k)
    [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) :
    ContDiffOn ℝ m (g.sprayIn e) (e.target ×ˢ univ) := fun _ hp ↦
  haveI := IsStrong.completeSpace_of_mem g hp.1
  (contDiffAt_spray hmn (h.contDiffAt_coordIn hk he hp.1) (g.isInvertible_coordIn
    (IsManifold.maximalAtlas_subset_of_le (le_add_self.trans hk) he) hp.1)).contDiffWithinAt

variable (g) in
/-- The `(t, (x, v))` such that the geodesic of initial position `x` and velocity `v` stays in the
chart `e` up to the time `t`. -/
def geodesicFlowDomainIn (e : OpenPartialHomeomorph M E) : Set (ℝ × E × E) :=
  ODE.flowDomain (g.sprayIn e) (e.target ×ˢ univ)

variable (g) in
/-- The maximal **geodesic flow in the chart** `e`: position and velocity at the time `t` of the
geodesic of initial position `x` and velocity `v`, as a function of `(t, (x, v))`. -/
def geodesicFlowIn (e : OpenPartialHomeomorph M E) : ℝ × E × E → E × E :=
  ODE.flow (g.sprayIn e) (e.target ×ˢ univ)

section Flow

variable [IsManifold 𝓘(ℝ, E) 3 M]

/-- The spray of a C² metric is C¹. -/
theorem contDiffOn_one_sprayIn (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) :
    ContDiffOn ℝ 1 (g.sprayIn e) (e.target ×ˢ univ) :=
  contDiffOn_sprayIn (by norm_num) (by norm_num) h he

theorem isOpen_geodesicFlowDomainIn (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) : IsOpen (g.geodesicFlowDomainIn e) :=
  isOpen_iff_mem_nhds.2 fun _ hp ↦
    haveI := IsStrong.completeSpace_of_mem g (ODE.mem_of_mem_flowDomain hp).1
    (ODE.isOpen_flowDomain (isOpen_sprayDomain e) (contDiffOn_one_sprayIn h he)).mem_nhds hp

omit hs [IsManifold 𝓘(ℝ, E) 3 M] in
/-- **Smooth dependence on the initial data**: the geodesic flow of a C^n metric is C^m,
`m + 1 ≤ n`, jointly in the time, the position and the velocity, on its whole domain. -/
theorem contDiffOn_geodesicFlowIn [g.IsStrong] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω}
    (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) :
    ContDiffOn ℝ m (g.geodesicFlowIn e) (g.geodesicFlowDomainIn e) := fun p hp ↦
  haveI := IsStrong.completeSpace_of_mem g (ODE.mem_of_mem_flowDomain hp).1
  ODE.contDiffOn_flow hm (isOpen_sprayDomain e) (contDiffOn_sprayIn hmn hk h he) p hp

/-- `t ↦ geodesicFlowIn e (t, p)` is an integral curve of the spray. -/
theorem isIntegralCurveOn_geodesicFlowIn (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) (p : E × E) :
    IsIntegralCurveOn (fun t ↦ g.geodesicFlowIn e (t, p)) (fun _ ↦ g.sprayIn e)
      {t | (t, p) ∈ g.geodesicFlowDomainIn e} := fun t ht ↦
  haveI := IsStrong.completeSpace_of_mem g (ODE.mem_of_mem_flowDomain ht).1
  ODE.isIntegralCurveOn_flow (isOpen_sprayDomain e) (contDiffOn_one_sprayIn h he) p t ht

/-- **Homogeneity**: `γ_{x,cv}(t) = γ_{x,v}(ct)`, and the velocities differ by the factor `c`. -/
theorem geodesicFlowIn_smul (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {c t : ℝ} {x v : E}
    (ht : (c * t, x, v) ∈ g.geodesicFlowDomainIn e) :
    (t, x, c • v) ∈ g.geodesicFlowDomainIn e ∧
      g.geodesicFlowIn e (t, x, c • v) =
        ((g.geodesicFlowIn e (c * t, x, v)).1, c • (g.geodesicFlowIn e (c * t, x, v)).2) :=
  ODE.flow_map (isOpen_sprayDomain e) (contDiffOn_one_sprayIn h he) (isOpen_sprayDomain e)
    (contDiffOn_one_sprayIn h he)
    ((ContinuousLinearMap.fst ℝ E E).prod (c • ContinuousLinearMap.snd ℝ E E))
    (fun _ hp ↦ ⟨hp.1, mem_univ _⟩) (fun p _ ↦ spray_smul c p) ht

/-- The geodesics of zero velocity are constant. -/
theorem geodesicFlowIn_zero (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {x : E} (hx : x ∈ e.target) (t : ℝ) :
    (t, x, 0) ∈ g.geodesicFlowDomainIn e ∧ g.geodesicFlowIn e (t, x, 0) = (x, 0) :=
  haveI := IsStrong.completeSpace_of_mem g hx
  ODE.flow_eq_of_eq_zero (isOpen_sprayDomain e) (contDiffOn_one_sprayIn h he)
    ⟨hx, mem_univ _⟩ (spray_zero x) t

/-- **Near the zero section the geodesic flow is defined up to any given time**, the time `1` of the
exponential map in particular. -/
theorem geodesicFlowDomainIn_mem_nhds (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {x : E} (hx : x ∈ e.target) (t : ℝ) :
    {p : E × E | (t, p) ∈ g.geodesicFlowDomainIn e} ∈ 𝓝 (x, 0) :=
  ((isOpen_geodesicFlowDomainIn h he).preimage (by fun_prop : Continuous fun p : E × E ↦ (t, p)))
    |>.mem_nhds (geodesicFlowIn_zero h he hx t).1

omit hs [IsManifold 𝓘(ℝ, E) 3 M] in
/-- **Existence, uniqueness and smooth dependence near a point.** For a C^n metric and
`m + 1 ≤ n`, `m ≠ 0`: near `(x₀, v₀)` the geodesics exist on a common interval `(-ε, ε)`, are C^m
functions of `(t, x, v)`, and are the only ones, on any interval containing `0`. -/
theorem exists_localGeodesicFlow [g.IsStrong] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω}
    (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) {x₀ : E} (hx₀ : x₀ ∈ e.target) (v₀ : E) :
    ∃ ε > (0 : ℝ), ∃ V : Set (E × E), IsOpen V ∧ (x₀, v₀) ∈ V ∧ V ⊆ e.target ×ˢ univ ∧
      ∃ Φ : ℝ × E × E → E × E,
        (∀ p ∈ V, Φ (0, p) = p) ∧
        (∀ t ∈ Ioo (-ε) ε, ∀ p ∈ V, Φ (t, p) ∈ e.target ×ˢ univ ∧
          HasDerivAt (fun s ↦ Φ (s, p)) (g.sprayIn e (Φ (t, p))) t) ∧
        ContDiffOn ℝ m Φ (Ioo (-ε) ε ×ˢ V) ∧
        ∀ p ∈ V, ∀ (J : Set ℝ) (c : ℝ → E × E), J.OrdConnected → 0 ∈ J → c 0 = p →
          IsIntegralCurveOn c (fun _ ↦ g.sprayIn e) J → MapsTo c J (e.target ×ˢ univ) →
          EqOn c (fun t ↦ Φ (t, p)) J :=
  haveI := IsStrong.completeSpace_of_mem g hx₀
  (contDiffOn_sprayIn hmn hk h he).exists_localFlow hm (isOpen_sprayDomain e) ⟨hx₀, mem_univ _⟩

end Flow

end Metric

/-! ### Minkowski space over a Hilbert space is strong -/

/-- Minkowski space `ℝ × F` is strong when `F` is complete, of any dimension. -/
instance minkowski_isStrong (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] : (minkowski F).IsStrong := by
  refine ⟨fun x ↦ ?_⟩
  have hform : (minkowski F).form x = minkowskiForm F := rfl
  rw [hform]
  have hinj : Function.Injective (minkowskiForm F) := hform ▸ (minkowski F).form_injective x
  have hsurj : Function.Surjective (minkowskiForm F) := by
    intro L
    refine ⟨(-L (1, 0), (InnerProductSpace.toDual ℝ F).symm (L ∘L .inr ℝ ℝ F)), ?_⟩
    ext w
    · simp
    · simp
  exact ⟨ContinuousLinearEquiv.ofBijective (minkowskiForm F) (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj), by ext <;> rfl⟩

end Lorentz
