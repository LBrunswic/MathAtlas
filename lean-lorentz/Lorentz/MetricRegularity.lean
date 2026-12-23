import Lorentz.MetricCausality
import Lorentz.Minkowski
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The regularity classes of a metric are sound; time orientations with the same cones

* `Metric.coordIn e`: the coefficients of a metric in any chart `e`, the pull-back by `e⁻¹`. In a
  preferred chart it is `Metric.coord` (`Metric.coordIn_chartAt`), and two charts are related by the
  derivative of their change (`Metric.coordIn_eq_pullback`).
* `Metric.isLocallyLipschitz_iff_forall_chart`: on a C² manifold `Metric.IsLocallyLipschitz` holds
  if and only if the coefficients are locally Lipschitz at every point of the target of every chart
  of the C² maximal atlas. `Metric.isLocallyLipschitz_of_cover`: one such chart near each point is
  enough.
* `Metric.IsCkMetric.isLocallyLipschitz`: a C¹ metric is locally Lipschitz.
* `TimeOrientation.precausality_congr`, `TimeOrientation.precausality_eq_of_val_field_neg`: two time
  orientations with the same future causal vectors, equivalently with `g(T, T') < 0` everywhere,
  have the same precausality. `TimeOrientation.precausality_eq_iff`: in finite dimension the converse
  holds. `TimeOrientation.precausality_eq_or_eq_dual`: on a connected manifold a second orientation
  gives the same precausality or the dual one.
* `ChartDependence.exists_c1_chart_not_lipschitz`: the first statement fails for the charts of the
  C¹ maximal atlas.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| a C² manifold, for the Lipschitz statements | ✓ carried; needed (`ChartDependence`) |
| `E` finite-dimensional | ⚠ weakened: used only for the converse `precausality_eq_iff` |
| the metric is C¹, for `IsCkMetric.isLocallyLipschitz` | ✓ carried |
| the manifold is connected, for `precausality_eq_or_eq_dual` | ⚠ weakened: preconnected |

## SCOPE (disclosed)

* `Metric.coordIn e` is a junk value outside `e.target`; every statement is on the target.
* C² charts are used; C^{1,1} ones would do and are not treated.
* `[FiniteDimensional ℝ E]` is assumed only by `TimeOrientation.exists_local_time` and the converse
  `precausality_eq_iff` (with `precausality_eq_iff_isFutureCausal`).
  The proof uses the compactness of the unit sphere of `E`; that the converse fails without it is
  not claimed.
* The time-orientation statements ask for a C¹ manifold and a continuous metric only.
* The counterexample is about a chart of the C¹ maximal atlas of `ℝ`, not about a second
  `ChartedSpace` structure having it as a preferred chart: `IsLocallyLipschitz` asks for a C²
  structure, so it cannot be stated there.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Relation Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ## Functions Lipschitz near a point -/

section LipAt

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]

private theorem lip_congr {f f' : X → Y} {x : X} (h : f' =ᶠ[𝓝 x] f)
    (hf : ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s) : ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K f' s := by
  obtain ⟨K, s, hs, hK⟩ := hf
  refine ⟨K, s ∩ {z | f' z = f z}, inter_mem hs h, fun a ha b hb ↦ ?_⟩
  rw [ha.2, hb.2]
  exact hK ha.1 hb.1

private theorem lip_comp {G : Y → Z} {f : X → Y} {x : X}
    (hG : ∃ K, ∃ s ∈ 𝓝 (f x), LipschitzOnWith K G s)
    (hf : ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s) :
    ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K (fun z ↦ G (f z)) s := by
  obtain ⟨K, s, hs, hK⟩ := hG
  obtain ⟨L, t, ht, hL⟩ := hf
  have hc : ContinuousAt f x := hL.continuousOn.continuousAt ht
  exact ⟨K * L, t ∩ f ⁻¹' s, inter_mem ht (hc hs),
    hK.comp (hL.mono inter_subset_left) fun a ha ↦ ha.2⟩

private theorem lip_prodMk {f : X → Y} {f' : X → Z} {x : X}
    (hf : ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s)
    (hf' : ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K f' s) :
    ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K (fun z ↦ (f z, f' z)) s := by
  obtain ⟨K, s, hs, hK⟩ := hf
  obtain ⟨L, t, ht, hL⟩ := hf'
  exact ⟨max K L, s ∩ t, inter_mem hs ht,
    (hK.mono inter_subset_left).prodMk (hL.mono inter_subset_right)⟩

/-- On an open set, mathlib's `LocallyLipschitzOn` is the pointwise condition with full
neighbourhoods, the one in which `Metric.IsLocallyLipschitz` is stated. -/
theorem locallyLipschitzOn_iff_of_isOpen {f : X → Y} {s : Set X} (hs : IsOpen s) :
    LocallyLipschitzOn s f ↔ ∀ x ∈ s, ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t := by
  refine forall₂_congr fun x hx ↦ ?_
  rw [hs.nhdsWithin_eq hx]

/-- `B, L ↦ B(L ·, L ·)` is smooth. -/
theorem contDiff_bilinearComp_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) ↦ p.1.bilinearComp p.2 p.2) := by
  have hflip : ContDiff ℝ n (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B.flip) := by
    change ContDiff ℝ n (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ)
    exact LinearIsometryEquiv.contDiff _
  exact hflip.comp ((hflip.comp (contDiff_fst.clm_comp contDiff_snd)).clm_comp contDiff_snd)

end LipAt

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable (g : Metric E M)

/-! ## The coefficients in an arbitrary chart -/

/-- The derivative at `y` of the inverse of a chart, an endomorphism of the model space
(`T_{e⁻¹ y} M` is `E` for mathlib). -/
def dsymm (e : OpenPartialHomeomorph M E) (y : E) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y

/-- The form `g_x`, on the model space. -/
def form (x : M) : E →L[ℝ] E →L[ℝ] ℝ := g.val x

/-- The **coefficients of the metric in the chart `e`**: the pull-back of `g` by `e⁻¹`, a function
on the model space with values in bilinear forms, meaningful on `e.target`. -/
def coordIn (e : OpenPartialHomeomorph M E) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (g.form (e.symm y)).bilinearComp (dsymm e y) (dsymm e y)

theorem coordIn_apply (e : OpenPartialHomeomorph M E) (y v w : E) :
    g.coordIn e y v w = g.val (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y w) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- In a preferred chart, `coordIn` is the package's `coord`. -/
theorem coordIn_chartAt (x₀ : M) {y : E} (hy : y ∈ (chartAt E x₀).target) :
    g.coordIn (chartAt E x₀) y = g.coord x₀ y := by
  have hx : (chartAt E x₀).symm y ∈ (chartAt E x₀).source := (chartAt E x₀).map_target hy
  have h := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hx
  have h2 : (extChartAt 𝓘(ℝ, E) x₀) ((chartAt E x₀).symm y) = y := by
    simp [(chartAt E x₀).right_inv hy]
  rw [h2] at h
  ext v w
  rw [coordIn_apply]
  simp only [coord, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  have hb : (chartAt E x₀).symm y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀).baseSet := by
    simpa using hx
  have hD : ∀ u : E, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm
      ((chartAt E x₀).symm y) u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm y u := by
    intro u
    have := congrArg (fun L ↦ L u) h
    simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, mfld_simps] at this
    exact this
  simp
  rw [Trivialization.linearMapAt_apply, if_pos hb, hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivialization.symmL_apply]
  rw [hD, hD]
  simp

/-- The change of charts of the coefficients: `g_e = φ^* g_{e'}` for `φ = e' ∘ e⁻¹`. -/
theorem coordIn_eq_pullback {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source) :
    g.coordIn e y = (g.coordIn e' (e' (e.symm y))).bilinearComp
      (fderiv ℝ (fun z ↦ e' (e.symm z)) y) (fderiv ℝ (fun z ↦ e' (e.symm z)) y) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e' (e.symm y) :=
    (contMDiffAt_of_mem_maximalAtlas he' hy').mdifferentiableAt one_ne_zero
  have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e'.symm (e' (e.symm y)) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he' (e'.map_source hy')).mdifferentiableAt one_ne_zero
  have hev : (e.symm : E → M) =ᶠ[𝓝 y] e'.symm ∘ fun z ↦ e' (e.symm z) := by
    filter_upwards [(e.symm.continuousAt hy).preimage_mem_nhds (e'.open_source.mem_nhds hy')]
      with z hz
    exact (e'.left_inv hz).symm
  have hD : dsymm e y = (dsymm e' (e' (e.symm y))).comp (fderiv ℝ (fun z ↦ e' (e.symm z)) y) := by
    have := hev.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    have h4 := mfderiv_comp (I'' := 𝓘(ℝ, E)) y (g := e'.symm) (f := fun z ↦ e' (e.symm z)) h3
      (h2.comp y h1)
    rw [← mfderiv_eq_fderiv]
    exact this.trans h4
  have hb : g.form (e'.symm (e' (e.symm y))) = g.form (e.symm y) := by rw [e'.left_inv hy']
  rw [coordIn, coordIn, hb, hD]
  rfl

/-- On a C² manifold the coefficients are Lipschitz near a point in one chart if they are in
another. -/
theorem coordIn_lipschitz_transfer {e e' : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {y : E} (hy : y ∈ e.target)
    (hy' : e.symm y ∈ e'.source)
    (h : ∃ K, ∃ s ∈ 𝓝 (e' (e.symm y)), LipschitzOnWith K (g.coordIn e') s) :
    ∃ K, ∃ s ∈ 𝓝 y, LipschitzOnWith K (g.coordIn e) s := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hφ : ContDiffAt ℝ 2 (fun z ↦ e' (e.symm z)) y :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas he' hy').comp y
      (contMDiffAt_symm_of_mem_maximalAtlas he hy))
  have hφ' : ContDiffAt ℝ 1 (fderiv ℝ (fun z ↦ e' (e.symm z))) y :=
    hφ.fderiv_right (by norm_num)
  refine lip_congr (f := fun z ↦ (g.coordIn e' (e' (e.symm z))).bilinearComp
      (fderiv ℝ (fun z ↦ e' (e.symm z)) z) (fderiv ℝ (fun z ↦ e' (e.symm z)) z)) ?_ ?_
  · filter_upwards [e.open_target.mem_nhds hy,
      (e.symm.continuousAt hy).preimage_mem_nhds (e'.open_source.mem_nhds hy')] with z hz hz'
    exact g.coordIn_eq_pullback (IsManifold.maximalAtlas_subset_of_le h12 he)
      (IsManifold.maximalAtlas_subset_of_le h12 he') hz hz'
  · exact lip_comp
      (f := fun z ↦ (g.coordIn e' (e' (e.symm z)), fderiv ℝ (fun z ↦ e' (e.symm z)) z))
      contDiff_bilinearComp_self.contDiffAt.exists_lipschitzOnWith
      (lip_prodMk (lip_comp h (hφ.of_le h12).exists_lipschitzOnWith) hφ'.exists_lipschitzOnWith)

/-! ## Independence of the chart -/

theorem coordIn_chartAt_eventuallyEq (x₀ : M) :
    g.coordIn (chartAt E x₀) =ᶠ[𝓝 (chartAt E x₀ x₀)] g.coord x₀ := by
  filter_upwards [(chartAt E x₀).open_target.mem_nhds (mem_chart_target E x₀)] with y hy
  exact g.coordIn_chartAt x₀ hy

/-- To be locally Lipschitz it is enough to be so near each point in **some** chart of the C²
structure. -/
theorem isLocallyLipschitz_of_cover [IsManifold 𝓘(ℝ, E) 2 M]
    (h : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M, x ∈ e.source ∧
      ∃ K, ∃ s ∈ 𝓝 (e x), LipschitzOnWith K (g.coordIn e) s) : g.IsLocallyLipschitz := by
  intro x₀
  obtain ⟨e, he, hx, hL⟩ := h x₀
  refine lip_congr (g.coordIn_chartAt_eventuallyEq x₀).symm ?_
  have hl := (chartAt E x₀).left_inv (mem_chart_source E x₀)
  refine g.coordIn_lipschitz_transfer (IsManifold.chart_mem_maximalAtlas x₀) he
    (mem_chart_target E x₀) (by rwa [hl]) (by rwa [hl])

/-- **`IsLocallyLipschitz` does not depend on the chart**: on a C² manifold it holds if and only if
the coefficients read in every chart of the C² maximal atlas are locally Lipschitz on the whole
target of the chart. -/
theorem isLocallyLipschitz_iff_forall_chart [IsManifold 𝓘(ℝ, E) 2 M] :
    g.IsLocallyLipschitz ↔ ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M,
      ∀ y ∈ e.target, ∃ K, ∃ s ∈ 𝓝 y, LipschitzOnWith K (g.coordIn e) s := by
  refine ⟨fun h e he y hy ↦ ?_, fun h ↦ g.isLocallyLipschitz_of_cover fun x ↦
    ⟨chartAt E x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source E x,
      h _ (IsManifold.chart_mem_maximalAtlas x) _ (mem_chart_target E x)⟩⟩
  exact g.coordIn_lipschitz_transfer he (IsManifold.chart_mem_maximalAtlas (e.symm y)) hy
    (mem_chart_source E _) (lip_congr (g.coordIn_chartAt_eventuallyEq _) (h (e.symm y)))

/-- The same with mathlib's `LocallyLipschitzOn`. -/
theorem isLocallyLipschitz_iff_locallyLipschitzOn [IsManifold 𝓘(ℝ, E) 2 M] :
    g.IsLocallyLipschitz ↔ ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M,
      LocallyLipschitzOn e.target (g.coordIn e) := by
  rw [isLocallyLipschitz_iff_forall_chart]
  exact forall₂_congr fun e _ ↦ (locallyLipschitzOn_iff_of_isOpen e.open_target).symm

/-! ## C¹ metrics are locally Lipschitz -/

variable {g}

/-- The coefficients of a C^n metric in the preferred chart at `x₀` are C^n at its centre, on a
C^n manifold. -/
theorem IsCkMetric.contDiffAt_coord {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] (h : g.IsCkMetric n)
    (x₀ : M) : ContDiffAt ℝ n (g.coord x₀) (chartAt E x₀ x₀) := by
  have h1 := (contMDiffAt_section x₀).1 (h x₀)
  have hl := (chartAt E x₀).left_inv (mem_chart_source E x₀)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (chartAt E x₀).symm (chartAt E x₀ x₀) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀)
      (mem_chart_target E x₀)
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq (f := (chartAt E x₀).symm) h1 h2 hl)

/-- A **C¹ metric is locally Lipschitz**. -/
theorem IsCkMetric.isLocallyLipschitz [IsManifold 𝓘(ℝ, E) 2 M] (h : g.IsCkMetric 1) :
    g.IsLocallyLipschitz :=
  fun x₀ ↦ (h.contDiffAt_coord x₀).exists_lipschitzOnWith

/-- A C^n metric, `n ≥ 1`, is locally Lipschitz. -/
theorem IsCkMetric.isLocallyLipschitz_of_one_le [IsManifold 𝓘(ℝ, E) 2 M] {n : ℕ∞ω}
    (hn : 1 ≤ n) (h : g.IsCkMetric n) : g.IsLocallyLipschitz :=
  (h.of_le hn).isLocallyLipschitz

/-! ## The coefficients at a point of the chart -/

variable (g)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem mdifferentiable_of_mem_maximalAtlas {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
  ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero,
    (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero⟩

/-- The metric at a point of a chart, through the coefficients and the derivative of the chart. -/
theorem val_eq_coordIn {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : M} (hx : x ∈ e.source)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.val x v w = g.coordIn e (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x w) := by
  have h := (mdifferentiable_of_mem_maximalAtlas he).symm_comp_deriv hx
  have h' : ∀ u : TangentSpace 𝓘(ℝ, E) x,
      dsymm e (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x u) = u := fun u ↦ congrArg (fun L ↦ L u) h
  have hb : g.form (e.symm (e x)) = g.form x := by rw [e.left_inv hx]
  rw [coordIn, hb]
  change _ = g.form x (dsymm e (e x) _) (dsymm e (e x) _)
  rw [h', h']
  rfl

/-- The coefficients of a (continuous) metric are continuous at the centre of a preferred chart. -/
theorem continuousAt_coordIn_chartAt (x₀ : M) :
    ContinuousAt (g.coordIn (chartAt E x₀)) (chartAt E x₀ x₀) := by
  haveI : IsManifold 𝓘(ℝ, E) 0 M := .of_le (n := 1) (by norm_num)
  exact ((g.isCkMetric_zero.contDiffAt_coord x₀).continuousAt).congr
    (g.coordIn_chartAt_eventuallyEq x₀).symm

end Metric

/-! ## Two time orientations of one metric -/

namespace TimeOrientation

variable {g : Metric E M} (τ τ' : TimeOrientation g)

/-- The orienting field read in the preferred chart at `x₀`. -/
def fieldIn (x₀ x : M) : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x (τ.field x)

set_option backward.isDefEq.respectTransparency false in
theorem continuousAt_fieldIn (x₀ : M) : ContinuousAt (τ.fieldIn x₀) x₀ := by
  have h := (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).2 τ.continuous_field
  have h1 := ((contMDiffAt_section x₀).1 (h x₀)).continuousAt
  refine h1.congr ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  have h2 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) hx
  have h3 := congrArg (fun L ↦ L (τ.field x)) h2
  have hb : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by simpa using hx
  simp only [Trivialization.continuousLinearMapAt_apply] at h3
  rw [Trivialization.linearMapAt_apply, if_pos hb] at h3
  exact h3

/-- The product of two orienting fields is continuous. -/
theorem continuous_val_field_field : Continuous fun x ↦ g.val x (τ.field x) (τ'.field x) :=
  τ.continuous_val_field.comp τ'.continuous_field

variable {τ τ'}

/-- Two orienting fields in one cone at `x` have the same future causal vectors at `x`. -/
theorem isFutureCausal_of_val_field_neg {x : M} (h : g.val x (τ.field x) (τ'.field x) < 0)
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : τ.IsFutureCausal v) : τ'.IsFutureCausal v := by
  refine ⟨hv.1, ?_⟩
  by_contra hn
  have hpos : 0 < g.val x (τ'.field x) v :=
    lt_of_le_of_ne (not_lt.1 hn) (Ne.symm (τ'.val_field_ne_zero hv.1))
  set a := g.val x (τ'.field x) v with ha
  set b := -g.val x (τ.field x) v with hb
  have hb0 : 0 < b := neg_pos.2 hv.2
  have hT := τ.timelike x
  have hT' := τ'.timelike x
  unfold Metric.IsTimelike at hT hT'
  have hu : g.IsTimelike (a • τ.field x + b • τ'.field x) := by
    have : g.val x (a • τ.field x + b • τ'.field x) (a • τ.field x + b • τ'.field x) =
        a ^ 2 * g.val x (τ.field x) (τ.field x) + 2 * (a * b) * g.val x (τ.field x) (τ'.field x)
          + b ^ 2 * g.val x (τ'.field x) (τ'.field x) := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        g.symm x (τ'.field x) (τ.field x)]
      ring
    unfold Metric.IsTimelike
    rw [this]
    nlinarith [mul_pos hpos hb0, pow_pos hpos 2, pow_pos hb0 2,
      mul_neg_of_pos_of_neg (pow_pos hpos 2) hT, mul_neg_of_pos_of_neg (pow_pos hb0 2) hT',
      mul_neg_of_pos_of_neg (mul_pos hpos hb0) h]
  have ho : g.val x (a • τ.field x + b • τ'.field x) v = 0 := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← ha]
    rw [hb]; ring
  exact absurd (hu.pos_of_orthogonal ho hv.1.1) (not_lt.2 hv.1.2)

variable (τ τ')

/-- **Same future cones, by the fields**: two time orientations have the same future-directed causal
vectors if and only if `g(T, T') < 0` everywhere. -/
theorem isFutureCausal_iff_iff_val_field_neg :
    (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v ↔ τ'.IsFutureCausal v) ↔
      ∀ x, g.val x (τ.field x) (τ'.field x) < 0 := by
  refine ⟨fun h x ↦ ((h x _).2 (τ'.isFutureTimelike_field x).isFutureCausal).2, fun h x v ↦
    ⟨isFutureCausal_of_val_field_neg (h x), isFutureCausal_of_val_field_neg ?_⟩⟩
  rw [g.symm]
  exact h x

variable {τ τ'}

/-- **Two time orientations with the same future cones have the same precausality.** -/
theorem precausality_congr
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v ↔ τ'.IsFutureCausal v) :
    τ.precausality = τ'.precausality := by
  have ht : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      τ.IsFutureTimelike v ↔ τ'.IsFutureTimelike v := fun x v ↦
    ⟨fun hv ↦ ⟨hv.1, ((h x v).1 hv.isFutureCausal).2⟩,
      fun hv ↦ ⟨hv.1, ((h x v).2 hv.isFutureCausal).2⟩⟩
  have hc : τ.CausalStep = τ'.CausalStep := by
    funext U x y
    exact propext (exists_congr fun γ ↦
      ⟨fun a ↦ ⟨a.1, a.2, fun t ht ↦ (h _ _).1 (a.3 t ht), a.4, a.5⟩,
        fun a ↦ ⟨a.1, a.2, fun t ht ↦ (h _ _).2 (a.3 t ht), a.4, a.5⟩⟩)
  have hl : τ.TimelikeStep = τ'.TimelikeStep := by
    funext U x y
    exact propext (exists_congr fun γ ↦
      ⟨fun a ↦ ⟨a.1, a.2, fun t h' ↦ (ht _ _).1 (a.3 t h'), a.4, a.5⟩,
        fun a ↦ ⟨a.1, a.2, fun t h' ↦ (ht _ _).2 (a.3 t h'), a.4, a.5⟩⟩)
  ext U x y
  · simp only [precausality, hc]
  · simp only [precausality, hl]

/-- The convenient sufficient form: `g(T, T') < 0` everywhere. -/
theorem precausality_eq_of_val_field_neg
    (h : ∀ x, g.val x (τ.field x) (τ'.field x) < 0) : τ.precausality = τ'.precausality :=
  precausality_congr ((isFutureCausal_iff_iff_val_field_neg τ τ').2 h)

/-! ### The opposite orientation -/

theorem reverse_isFutureCausal_iff {x : M} {v : TangentSpace 𝓘(ℝ, E) x} :
    τ.reverse.IsFutureCausal v ↔ τ.IsFutureCausal (-v) := by
  simp [IsFutureCausal, Metric.IsCausalVector, reverse]

theorem reverse_isFutureTimelike_iff {x : M} {v : TangentSpace 𝓘(ℝ, E) x} :
    τ.reverse.IsFutureTimelike v ↔ τ.IsFutureTimelike (-v) := by
  simp [IsFutureTimelike, Metric.IsTimelike, reverse]

variable (τ τ')

/-- **On a connected manifold a metric has at most two causalities**: a second time orientation
gives the precausality of the first or its dual. -/
theorem precausality_eq_or_eq_dual [PreconnectedSpace M] :
    τ'.precausality = τ.precausality ∨ τ'.precausality = τ.precausality.dual := by
  have hne : ∀ x, g.val x (τ.field x) (τ'.field x) ≠ 0 :=
    fun x ↦ τ.val_field_ne_zero (τ'.isFutureTimelike_field x).isFutureCausal.1
  by_cases h : ∀ x, g.val x (τ.field x) (τ'.field x) < 0
  · exact Or.inl (precausality_eq_of_val_field_neg h).symm
  · right
    push Not at h
    obtain ⟨a, ha⟩ := h
    rw [← reverse_precausality]
    refine (precausality_eq_of_val_field_neg fun x ↦ ?_).symm
    have hx : 0 < g.val x (τ.field x) (τ'.field x) := by
      by_contra hx
      obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge (continuous_val_field_field τ τ')
        ⟨x, not_lt.1 hx⟩ ⟨a, ha⟩
      exact hne c hc
    simpa [reverse] using hx

/-! ### The converse: the precausality determines the cones -/

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A function whose derivative is positive on the velocities of an arc increases along it. -/
theorem IsArc.lt_of_mfderiv_pos {P : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop} {U : Opens M}
    {f : M → ℝ} (hf : ∀ x ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hP : ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) x, P v →
      (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v)
    {γ : ℝ → M} {x y : M} (h : IsArc P U γ x y) : f x < f y := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (f ∘ γ)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t) (Lorentz.velocity (E := E) γ t)) (Icc 0 1) t := by
    intro t ht
    have h1 := (hf _ (h.mem t ht)).hasMFDerivAt.comp_hasMFDerivWithinAt t
      ((h.contMDiffOn t ht).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    let L : ℝ →L[ℝ] ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (γ t)).comp
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t)
    have h2 : HasFDerivWithinAt (f ∘ γ) L (Icc 0 1) t :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
    exact h2.hasDerivWithinAt
  have hm : StrictMonoOn (f ∘ γ) (Icc 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    exact hP _ (h.mem t (interior_subset ht)) _ (h.velocity t (interior_subset ht))
  have := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  simpa [h.source, h.target] using this

/-- From every point starts a future-directed timelike arc, in every neighbourhood. In particular
`≪` is never empty near a point. -/
theorem exists_timelikeStep {U : Opens M} {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ y, τ.TimelikeStep U x₀ y := by
  set e := chartAt E x₀ with he
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas x₀
  have hs : x₀ ∈ e.source := mem_chart_source E x₀
  have hl : e.symm (e x₀) = x₀ := e.left_inv hs
  have hy₀ : e x₀ ∈ e.target := mem_chart_target E x₀
  set w := τ.fieldIn x₀ x₀ with hw
  have hcs : ContinuousAt e.symm (e x₀) := e.symm.continuousAt hy₀
  have hB := g.continuousAt_coordIn_chartAt x₀
  have hF : ContinuousAt (fun y ↦ τ.fieldIn x₀ (e.symm y)) (e x₀) :=
    ContinuousAt.comp_of_eq (τ.continuousAt_fieldIn x₀) hcs hl
  have hneg : g.coordIn e (e x₀) w w < 0 := by
    have := τ.timelike x₀
    rwa [Metric.IsTimelike, g.val_eq_coordIn hea hs] at this
  have h1 : ∀ᶠ y in 𝓝 (e x₀), g.coordIn e y w w < 0 :=
    ((hB.clm_apply continuousAt_const).clm_apply continuousAt_const).eventually_lt
      continuousAt_const hneg
  have h2 : ∀ᶠ y in 𝓝 (e x₀), g.coordIn e y (τ.fieldIn x₀ (e.symm y)) w < 0 := by
    refine ((hB.clm_apply hF).clm_apply continuousAt_const).eventually_lt continuousAt_const ?_
    change g.coordIn e (e x₀) (τ.fieldIn x₀ (e.symm (e x₀))) w < 0
    rw [hl]
    exact hneg
  have h3 : ∀ᶠ y in 𝓝 (e x₀), y ∈ e.target := e.open_target.mem_nhds hy₀
  have h4 : ∀ᶠ y in 𝓝 (e x₀), e.symm y ∈ U :=
    hcs.preimage_mem_nhds (by rw [hl]; exact U.2.mem_nhds hx₀)
  obtain ⟨r, hr, hball⟩ := _root_.Metric.eventually_nhds_iff_ball.1 ((h1.and h2).and (h3.and h4))
  set ε := r / (‖w‖ + 1) with hε
  have hw0 : 0 < ‖w‖ + 1 := by positivity
  have hε0 : 0 < ε := div_pos hr hw0
  set c : ℝ → E := fun t ↦ e x₀ + t • (ε • w) with hc
  have hcball : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball (e x₀) r := by
    intro t ht
    rw [mem_ball_iff_norm, hc, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg hε0.le]
    have : ε * (‖w‖ + 1) = r := div_mul_cancel₀ _ hw0.ne'
    nlinarith [mul_nonneg hε0.le (norm_nonneg w), ht.2, ht.1]
  have hcd : ∀ t, HasDerivAt c (ε • w) t := fun t ↦ by
    have := ((hasDerivAt_id t).smul_const (ε • w)).const_add (e x₀)
    rw [one_smul] at this
    exact this
  have hcs1 : ContDiff ℝ 1 c := contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨e.symm (c 1), fun t ↦ e.symm (c t), ?_, fun t ht ↦ (hball _ (hcball t ht)).2.2,
    fun t ht ↦ ?_, by simp [hc, hl], rfl⟩
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hea).comp hcs1.contMDiff.contMDiffOn
      fun t ht ↦ (hball _ (hcball t ht)).2.1
  · obtain ⟨⟨hb1, hb2⟩, hb3, -⟩ := hball _ (hcball t ht)
    have hv : Lorentz.velocity (E := E) (fun t ↦ e.symm (c t)) t =
        Metric.dsymm e (c t) (ε • w) := by
      have h3 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) t
        (g := e.symm) (f := c) (s := Icc 0 1)
        ((contMDiffAt_symm_of_mem_maximalAtlas hea hb3).mdifferentiableAt one_ne_zero)
        (hcs1.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt
        ((uniqueDiffOn_Icc one_pos).uniqueMDiffOn t ht)
      have h4 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc 0 1) t (1 : ℝ) = ε • w := by
        rw [mfderivWithin_eq_fderivWithin]
        exact (hcd t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc one_pos) t ht)
      have h5 := congrArg (fun L ↦ L (1 : ℝ)) h3
      exact h5.trans (congrArg (Metric.dsymm e (c t)) h4)
    have hz : e.symm (c t) ∈ e.source := e.map_target hb3
    have hT : Metric.dsymm e (c t) (τ.fieldIn x₀ (e.symm (c t))) = τ.field (e.symm (c t)) := by
      have h6 := congrArg (fun L ↦ L (τ.field (e.symm (c t))))
        ((Metric.mdifferentiable_of_mem_maximalAtlas hea).symm_comp_deriv hz)
      rw [e.right_inv hb3] at h6
      exact h6
    refine ⟨?_, ?_⟩
    · rw [Metric.IsTimelike, hv]
      change g.coordIn e (c t) (ε • w) (ε • w) < 0
      simp only [map_smul, smul_apply, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hε0 (mul_neg_of_pos_of_neg hε0 hb1)
    · rw [hv, ← hT]
      change g.coordIn e (c t) (τ.fieldIn x₀ (e.symm (c t))) (ε • w) < 0
      simp only [map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hε0 hb2

/-- **A local time function**, for a continuous metric in finite dimension: near `x₀` some function,
linear in the chart at `x₀`, has positive derivative on every future-directed causal vector. The
dimension is used through the compactness of the unit sphere. -/
theorem exists_local_time [FiniteDimensional ℝ E] (x₀ : M) :
    ∃ f : M → ℝ, ∀ᶠ x in 𝓝 x₀, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v →
        (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v := by
  set e := chartAt E x₀ with he
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas x₀
  have hs : x₀ ∈ e.source := mem_chart_source E x₀
  set ℓ : E →L[ℝ] ℝ := -g.coordIn e (e x₀) (τ.fieldIn x₀ x₀) with hℓ
  have hB : ContinuousAt (fun x ↦ g.coordIn e (e x)) x₀ :=
    (g.continuousAt_coordIn_chartAt x₀).comp (e.continuousAt hs)
  have hinv : ∀ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x₀ (Metric.dsymm e (e x₀) u) = u := by
    intro u
    have h := (Metric.mdifferentiable_of_mem_maximalAtlas hea).comp_symm_deriv (e.map_source hs)
    rw [e.left_inv hs] at h
    exact congrArg (fun L ↦ L u) h
  have key : ∀ᶠ x in 𝓝 x₀, ∀ u ∈ Metric.sphere (0 : E) 1,
      g.coordIn e (e x) u u ≤ 0 → g.coordIn e (e x) (τ.fieldIn x₀ x) u ≤ 0 → 0 < ℓ u := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have hB' : ContinuousAt (fun z : M × E ↦ g.coordIn e (e z.1)) (x₀, u) :=
      ContinuousAt.comp_of_eq (g := fun x ↦ g.coordIn e (e x)) hB continuousAt_fst rfl
    have hF' : ContinuousAt (fun z : M × E ↦ τ.fieldIn x₀ z.1) (x₀, u) :=
      ContinuousAt.comp_of_eq (τ.continuousAt_fieldIn x₀) continuousAt_fst rfl
    have c1 := (hB'.clm_apply continuousAt_snd).clm_apply continuousAt_snd
    have c2 := (hB'.clm_apply hF').clm_apply continuousAt_snd
    by_cases h1 : 0 < g.coordIn e (e x₀) u u
    · filter_upwards [continuousAt_const.eventually_lt c1 h1] with z hz h
      exact absurd hz (not_lt.2 h)
    by_cases h2 : 0 < g.coordIn e (e x₀) (τ.fieldIn x₀ x₀) u
    · filter_upwards [continuousAt_const.eventually_lt c2 h2] with z hz _ h
      exact absurd hz (not_lt.2 h)
    have hne : g.coordIn e (e x₀) (τ.fieldIn x₀ x₀) u ≠ 0 := by
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      set v : TangentSpace 𝓘(ℝ, E) x₀ := Metric.dsymm e (e x₀) u with hv
      have hv1 : g.val x₀ v v = g.coordIn e (e x₀) u u := by
        rw [g.val_eq_coordIn hea hs, hv, hinv]
      have hv2 : g.val x₀ (τ.field x₀) v = g.coordIn e (e x₀) (τ.fieldIn x₀ x₀) u := by
        rw [g.val_eq_coordIn hea hs, hv, hinv]; rfl
      rw [← hv2]
      refine τ.val_field_ne_zero ⟨fun h ↦ hu0 ?_, by rw [hv1]; exact not_lt.1 h1⟩
      rw [← hinv u, ← hv, h]
      exact map_zero _
    have h3 : 0 < ℓ u := by
      have := lt_of_le_of_ne (not_lt.1 h2) hne
      simpa [hℓ] using this
    have c3 : ContinuousAt (fun z : M × E ↦ ℓ z.2) (x₀, u) :=
      ℓ.continuous.continuousAt.comp continuousAt_snd
    filter_upwards [continuousAt_const.eventually_lt c3 h3] with z hz _ _
    exact hz
  refine ⟨fun x ↦ ℓ (e x), ?_⟩
  filter_upwards [key, e.open_source.mem_nhds hs] with x hx hxs
  have hed : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e x :=
    (contMDiffAt_of_mem_maximalAtlas hea hxs).mdifferentiableAt one_ne_zero
  have hℓd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℓ (e x) :=
    ℓ.differentiableAt.mdifferentiableAt
  refine ⟨hℓd.comp x hed, fun v hv ↦ ?_⟩
  have hD : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x ↦ ℓ (e x)) x v =
      ℓ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) := by
    have h := mfderiv_comp x hℓd hed
    rw [mfderiv_eq_fderiv, ℓ.fderiv] at h
    exact congrArg (fun L ↦ L v) h
  rw [hD]
  set u : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v with hu
  have hu1 : g.coordIn e (e x) u u ≤ 0 := by
    have := hv.1.2; rwa [g.val_eq_coordIn hea hxs] at this
  have hu2 : g.coordIn e (e x) (τ.fieldIn x₀ x) u < 0 := by
    have := hv.2; rwa [g.val_eq_coordIn hea hxs] at this
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 fun h ↦ by rw [h] at hu2; simp at hu2
  have h := hx (‖u‖⁻¹ • u) (by simp [norm_smul, hu0.ne']) ?_ ?_
  · rw [map_smul, smul_eq_mul] at h
    exact (pos_iff_pos_of_mul_pos h).1 (inv_pos.2 hu0)
  · simp only [map_smul, smul_apply, smul_eq_mul]
    have := inv_pos.2 hu0
    exact mul_nonpos_of_nonneg_of_nonpos this.le (mul_nonpos_of_nonneg_of_nonpos this.le hu1)
  · simp only [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hu0).le hu2.le

/-- **The converse, in finite dimension: the precausality determines the future cones.** Two time
orientations have the same precausality if and only if `g(T, T') < 0` everywhere. Already the
chronological relations on small open sets decide it. -/
theorem precausality_eq_iff [FiniteDimensional ℝ E] :
    τ.precausality = τ'.precausality ↔ ∀ x, g.val x (τ.field x) (τ'.field x) < 0 := by
  refine ⟨fun h x₀ ↦ ?_, precausality_eq_of_val_field_neg⟩
  by_contra hn
  have hpos : 0 < g.val x₀ (τ.field x₀) (τ'.field x₀) :=
    lt_of_le_of_ne (not_lt.1 hn)
      (Ne.symm (τ.val_field_ne_zero (τ'.isFutureTimelike_field x₀).isFutureCausal.1))
  obtain ⟨f, hf⟩ := τ.exists_local_time x₀
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1
    (hf.and (continuousAt_const.eventually_lt (continuous_val_field_field τ τ').continuousAt hpos))
  let U : Opens M := ⟨V, hVo⟩
  have hup : ∀ {a b}, TransGen (τ.TimelikeStep U) a b → f a < f b := by
    have h1 : ∀ {a b}, τ.TimelikeStep U a b → f a < f b := fun ⟨γ, hγ⟩ ↦
      hγ.lt_of_mfderiv_pos (fun x hx ↦ (hV x hx).1.1)
        fun x hx v hv ↦ (hV x hx).1.2 v hv.isFutureCausal
    intro a b hab
    induction hab with
    | single h => exact h1 h
    | tail _ h ih => exact ih.trans (h1 h)
  have hdown : ∀ {a b}, TransGen (τ'.TimelikeStep U) a b → f b < f a := by
    have h1 : ∀ {a b}, τ'.TimelikeStep U a b → f b < f a := fun ⟨γ, hγ⟩ ↦ by
      have := hγ.lt_of_mfderiv_pos (f := fun x ↦ -f x) (fun x hx ↦ (hV x hx).1.1.neg)
        fun x hx v hv ↦ ?_
      · exact neg_lt_neg_iff.1 this
      · have hr : τ.reverse.IsFutureCausal v :=
          isFutureCausal_of_val_field_neg (τ := τ') (τ' := τ.reverse)
            (by rw [g.symm]; simpa [reverse] using (hV x hx).2) hv.isFutureCausal
        have h2 := (hV x hx).1.2 (-v) (reverse_isFutureCausal_iff.1 hr)
        have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x ↦ -f x) x = -mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x :=
          mfderiv_neg
        rw [h3]
        exact h2.trans_eq (map_neg _ v)
    intro a b hab
    induction hab with
    | single h => exact h1 h
    | tail _ h ih => exact (h1 h).trans ih
  obtain ⟨y, hy⟩ := τ.exists_timelikeStep (U := U) hxV
  have hlt : τ.precausality.lt U x₀ y := TransGen.single hy
  have hlt' : τ'.precausality.lt U x₀ y := h ▸ hlt
  exact lt_asymm (hup hlt) (hdown hlt')

/-- The same with the cones: the precausality and the future-directed causal vectors determine each
other. -/
theorem precausality_eq_iff_isFutureCausal [FiniteDimensional ℝ E] :
    τ.precausality = τ'.precausality ↔
      ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v ↔ τ'.IsFutureCausal v := by
  rw [precausality_eq_iff, isFutureCausal_iff_iff_val_field_neg]

end TimeOrientation

/-! ## Minkowski space: the statements are not vacuous -/

section Minkowski

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Minkowski space is locally Lipschitz, through `IsCkMetric 1`. -/
theorem minkowski_isLocallyLipschitz : (minkowski F).IsLocallyLipschitz :=
  (minkowski_isCkMetric F 1).isLocallyLipschitz

/-- In every C² chart of `ℝ × F`, however curved, Minkowski's coefficients are locally Lipschitz. -/
theorem minkowski_locallyLipschitzOn_chart (e : OpenPartialHomeomorph (ℝ × F) (ℝ × F))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × F) 2 (ℝ × F)) :
    LocallyLipschitzOn e.target ((minkowski F).coordIn e) :=
  (minkowski F).isLocallyLipschitz_iff_locallyLipschitzOn.1 (minkowski_isLocallyLipschitz F) e he

variable {F}

/-- The time orientation of Minkowski space by the constant field `∂_t + w`, `|w| < 1`. -/
def minkowskiTilt (w : F) (hw : ‖w‖ < 1) : TimeOrientation (minkowski F) where
  field _ := ((1, w) : ℝ × F)
  continuous_field :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × F)).symm.continuous.comp
      (f := fun x : ℝ × F ↦ ((x, (1, w)) : ModelProd (ℝ × F) (ℝ × F)))
      (continuous_id.prodMk continuous_const)
  timelike _ := by
    change minkowskiForm F (1, w) (1, w) < 0
    rw [minkowskiForm_apply, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg w]

/-- `∂_t` and `∂_t + w` orient Minkowski space by different fields and the same precausality. -/
theorem minkowskiTilt_precausality (w : F) (hw : ‖w‖ < 1) :
    (minkowskiTilt w hw).precausality = (minkowskiTime F).precausality :=
  TimeOrientation.precausality_eq_of_val_field_neg fun _ ↦ by
    change minkowskiForm F (1, w) (1, 0) < 0
    simp

theorem minkowskiTilt_field_ne {w : F} (hw : ‖w‖ < 1) (h0 : w ≠ 0) (x : ℝ × F) :
    (minkowskiTilt w hw).field x ≠ (minkowskiTime F).field x :=
  fun h ↦ h0 (congrArg Prod.snd (show ((1, w) : ℝ × F) = (1, 0) from h))

variable (F)

/-- The two orientations `∂_t` and `-∂_t` of Minkowski space have different precausalities. -/
theorem minkowskiTime_reverse_precausality_ne :
    (minkowskiTime F).reverse.precausality ≠ (minkowskiTime F).precausality := fun h ↦ by
  rw [TimeOrientation.reverse_precausality] at h
  have h1 : (minkowskiTime F).precausality.dual.lt ⊤ ((0 : ℝ), (0 : F)) (1, 0) := by
    rw [h]; exact minkowskiTime_zero_lt_one F
  exact minkowskiTime_not_one_le_zero F ((minkowskiTime F).causality.le_of_lt h1)

end Minkowski

/-! ## On a C¹ atlas the property depends on the chart -/

namespace ChartDependence

/-- The derivative `1 + √|t|` of the change of charts. -/
def bendDeriv (t : ℝ) : ℝ := 1 + √|t|

theorem continuous_bendDeriv : Continuous bendDeriv :=
  continuous_const.add (Real.continuous_sqrt.comp continuous_abs)

theorem one_le_bendDeriv (t : ℝ) : 1 ≤ bendDeriv t := by
  unfold bendDeriv; linarith [Real.sqrt_nonneg |t|]

/-- The C¹ diffeomorphism `x ↦ ∫₀ˣ (1 + √|t|) dt` of the line, `x + (2/3) x |x|^{1/2}`. -/
def bend (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, bendDeriv t

theorem hasDerivAt_bend (x : ℝ) : HasDerivAt bend (bendDeriv x) x :=
  (continuous_bendDeriv.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem contDiff_bend : ContDiff ℝ 1 bend := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_bend x).differentiableAt, ?_⟩
  rw [show deriv bend = bendDeriv from funext fun x ↦ (hasDerivAt_bend x).deriv]
  exact continuous_bendDeriv

theorem strictMono_bend : StrictMono bend :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_bend x).deriv]; linarith [one_le_bendDeriv x]

theorem surjective_bend : Function.Surjective bend := by
  have hm : Monotone fun x ↦ bend x - x :=
    monotone_of_deriv_nonneg (fun x ↦ ((hasDerivAt_bend x).sub (hasDerivAt_id x)).differentiableAt)
      fun x ↦ by
        have h : HasDerivAt (fun x ↦ bend x - x) (bendDeriv x - 1) x :=
          (hasDerivAt_bend x).sub (hasDerivAt_id' x)
        rw [h.deriv]
        linarith [one_le_bendDeriv x]
  have h0 : bend 0 = 0 := by simp [bend]
  refine contDiff_bend.continuous.surjective
    (tendsto_atTop_mono' _ ?_ tendsto_id) (tendsto_atBot_mono' _ ?_ tendsto_id)
  · filter_upwards [eventually_ge_atTop 0] with x hx
    have := hm hx
    simp only [h0] at this
    simp only [id]; linarith
  · filter_upwards [eventually_le_atBot 0] with x hx
    have := hm hx
    simp only [h0] at this
    simp only [id]; linarith

/-- `bend`, a homeomorphism of the line. -/
def bendHomeo : ℝ ≃ₜ ℝ :=
  (strictMono_bend.orderIsoOfSurjective bend surjective_bend).toHomeomorph

/-- The chart of the line whose inverse is `bend`. -/
def bendChart : OpenPartialHomeomorph ℝ ℝ := bendHomeo.symm.toOpenPartialHomeomorph

theorem contDiff_bendHomeo_symm : ContDiff ℝ 1 bendHomeo.symm :=
  bendHomeo.contDiff_symm_deriv (fun x ↦ (zero_lt_one.trans_le (one_le_bendDeriv x)).ne')
    hasDerivAt_bend contDiff_bend

theorem bendChart_mem : bendChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) 1 ℝ := by
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid, contDiffOn_univ, bendChart] using contDiff_bendHomeo_symm
  · have h : ContDiff ℝ 1 bendHomeo := contDiff_bend
    simpa [contDiffPregroupoid, contDiffOn_univ, bendChart] using h

/-- The metric `-dx²` of the line. -/
def lineMetric : Metric ℝ ℝ where
  val _ := -ContinuousLinearMap.mul ℝ ℝ
  symm _ v w := by
    change (-ContinuousLinearMap.mul ℝ ℝ) v w = (-ContinuousLinearMap.mul ℝ ℝ) w v
    simp [mul_comm]
  signature _ := by
    refine ⟨(1 : ℝ), ?_, fun v hv hv0 ↦ ?_⟩
    · change (-ContinuousLinearMap.mul ℝ ℝ) (1 : ℝ) (1 : ℝ) < 0
      simp
    · change (-ContinuousLinearMap.mul ℝ ℝ) (1 : ℝ) v = 0 at hv
      have h : ∀ r : ℝ, (-ContinuousLinearMap.mul ℝ ℝ) (1 : ℝ) r = 0 → r = 0 :=
        fun r hr ↦ by simpa using hr
      exact absurd (h v hv) hv0
  contMDiff_zero := contMDiff_const_form _ 0

theorem coordIn_bendChart (y : ℝ) :
    lineMetric.coordIn bendChart y (1 : ℝ) (1 : ℝ) = -bendDeriv y ^ 2 := by
  have h : Metric.dsymm bendChart y (1 : ℝ) = bendDeriv y := by
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) bend y (1 : ℝ) = _
    rw [mfderiv_eq_fderiv]
    exact (hasDerivAt_bend y).deriv
  change (-ContinuousLinearMap.mul ℝ ℝ) (Metric.dsymm bendChart y (1 : ℝ))
    (Metric.dsymm bendChart y (1 : ℝ)) = _
  rw [h]
  simp [sq]

theorem not_lipschitz_bendChart :
    ¬ ∃ K, ∃ s ∈ 𝓝 (0 : ℝ), LipschitzOnWith K (lineMetric.coordIn bendChart) s := by
  rintro ⟨K, s, hs, hK⟩
  have h1 : ∀ᶠ y : ℝ in 𝓝 0, (K : ℝ) * √|y| < 2 := by
    have : Continuous fun y : ℝ ↦ (K : ℝ) * √|y| :=
      continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
    exact this.continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨y, ⟨hy1, hys⟩, hy0⟩ := (((h1.and hs).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hy0 : 0 < y := hy0
  have h2 := hK.dist_le_mul y hys 0 (mem_of_mem_nhds hs)
  rw [dist_eq_norm, dist_zero_right, Real.norm_of_nonneg hy0.le] at h2
  have h3 := (lineMetric.coordIn bendChart y - lineMetric.coordIn bendChart 0).le_opNorm₂
    (1 : ℝ) (1 : ℝ)
  simp only [sub_apply, coordIn_bendChart, norm_one, mul_one] at h3
  have h4 : ‖-bendDeriv y ^ 2 - -bendDeriv 0 ^ 2‖ = 2 * √y + y := by
    have : -bendDeriv y ^ 2 - -bendDeriv 0 ^ 2 = -(2 * √y + y) := by
      simp only [bendDeriv, abs_of_pos hy0, abs_zero, Real.sqrt_zero]
      nlinarith [Real.sq_sqrt hy0.le]
    rw [this, norm_neg, Real.norm_of_nonneg (by positivity)]
  rw [h4] at h3
  rw [abs_of_pos hy0] at hy1
  have h5 := Real.sqrt_pos.2 hy0
  nlinarith [Real.sq_sqrt hy0.le, mul_lt_mul_of_pos_right hy1 h5]

/-- **C² charts are needed**: the analytic metric `-dx²` of the line is locally Lipschitz, and its
coefficients in some chart of the **C¹** maximal atlas are not Lipschitz near a point. So
`Metric.isLocallyLipschitz_iff_forall_chart` is false with the C¹ maximal atlas. -/
theorem exists_c1_chart_not_lipschitz :
    ∃ g : Metric ℝ ℝ, (∀ n, g.IsCkMetric n) ∧ g.IsLocallyLipschitz ∧
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) 1 ℝ, ∃ y ∈ e.target,
        ¬ ∃ K, ∃ s ∈ 𝓝 y, LipschitzOnWith K (g.coordIn e) s := by
  have h : ∀ n, lineMetric.IsCkMetric n := fun n ↦ contMDiff_const_form _ n
  exact ⟨lineMetric, h, (h 1).isLocallyLipschitz, bendChart, bendChart_mem, 0, mem_univ _,
    not_lipschitz_bendChart⟩

end ChartDependence

end Lorentz
