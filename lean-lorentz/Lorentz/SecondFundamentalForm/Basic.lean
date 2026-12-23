import Lorentz.SecondFundamentalForm.Calculus
import Lorentz.Hypersurface
import Lorentz.ExtendIsometry

/-!
# The second fundamental form of a spacelike hypersurface

Target T-lor-second-fundamental-form (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 2. No label is
marked. Served: `mghddef:globally_hyperbolic_development_ghd` (`Maximal_GHD2.tex:360`), its item 2:

> $\iota^*(k) = \bar{k}$, where $k$ denotes the second fundamental form of $\iota(\overline{M})$ in $M$ with respect to the
> future normal

* `Metric.IsSpacelikeHypersurface.secondFundamentalForm`: `ι^* k`, a field of bilinear forms on `S`.
* `secondFundamentalForm_symm`: it is symmetric.
* `secondFundamentalForm_eq_chart`: **its value in any charts of `S` and of `M`**, hence it does not depend on the chart.
* `secondFundamentalForm_eq_deriv_normal`: `k(v, w) = g(∇_v N, dι w)`.
* `contMDiff_secondFundamentalForm`: it is of class C^m for `g` of class C^{m+1} and `ι` of class C^{m+2}.

## The sign

**`k(v, w) = g(∇_v N, w) = - g(N, ∇_v w)`, `N` the future unit normal.** The paper does not give a sign: it says « the second
fundamental form with respect to the future normal », and its constraint equations (`:355–356`) are invariant under
`k̄ ↦ -k̄`. This is the convention with which `k > 0` where the hypersurface expands to the future: `k = ḡ` for the unit
hyperboloid of Minkowski space (`SecondFundamentalForm/Examples.lean`), and `∂_s ḡ = 2 k` in Gaussian coordinates
(`IsNormalMap.fderiv_time`). With the other sign the comparison theorems (`Natural`, `Converse`, `Uniqueness`) are the same
statements, since they compare two second fundamental forms with one convention.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g`, `ι` smooth | ⚠ weakened: `g` of class C¹ and `ι` of class C², on C² manifolds |
| `ι` an embedding | ⚠ weakened: `Metric.IsSpacelikeHypersurface`, an injective immersion |
| `M` time-oriented | ✓ carried, by the normal |
| `M`, `S` connected, Hausdorff, second countable; `d ≥ 1` | ⚠ weakened: not used; `d = 0` is allowed |
| `M` of finite dimension | ✓ carried |

## SCOPE (disclosed)

* The connection of `M` is not defined: `∇` is written with the Christoffel map of a chart (`covHess`).
* For `ι` not of class C² or `g` not of class C¹ the definition has no meaning.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type w'} [TopologicalSpace S] [ChartedSpace F S]
  {g : Metric E M} {ι : S → M}

/-- `ι : S → M` read in the charts `c` of `S` and `e` of `M`. -/
def readIn (c : OpenPartialHomeomorph S F) (e : OpenPartialHomeomorph M E) (ι : S → M) (z : F) : E := e (ι (c.symm z))

section Read

variable {c c' : OpenPartialHomeomorph S F} {e e' : OpenPartialHomeomorph M E} {x : S}

omit [NormedSpace ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [NormedSpace ℝ F] [ChartedSpace F S] in
theorem readIn_apply (hx : x ∈ c.source) : readIn c e ι (c x) = e (ι x) := by rw [readIn, c.left_inv hx]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem contDiffAt_readIn {k : ℕ∞ω} (hι : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) k ι x)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) k S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M)
    (hx : x ∈ c.source) (hx' : ι x ∈ e.source) : ContDiffAt ℝ k (readIn c e ι) (c x) := by
  refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq (g := e) (f := fun z ↦ ι (c.symm z))
    (contMDiffAt_of_mem_maximalAtlas he hx') (ContMDiffAt.comp_of_eq (g := ι) hι
      (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hx)) (c.left_inv hx)) ?_)
  rw [c.left_inv hx]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- `D(e ∘ ι ∘ c⁻¹)(dc v) = de (dι v)`. -/
theorem fderiv_readIn (hι : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι x)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hx : x ∈ c.source) (hx' : ι x ∈ e.source) (v : F) :
    fderiv ℝ (readIn c e ι) (c x) (Metric.dchart c x v) = Metric.dchart e (ι x) (diffAt E F ι x v) := by
  have h1 := ((Metric.mdifferentiable_of_mem_maximalAtlas hc).mdifferentiableAt hx).hasMFDerivAt
  have h3 : DifferentiableAt ℝ (readIn c e ι) (c x) := by
    have h2 := (Metric.mdifferentiable_of_mem_maximalAtlas hc).mdifferentiableAt_symm (c.map_source hx)
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp_of_eq (g := e) (y := ι x) (c x)
      ((Metric.mdifferentiable_of_mem_maximalAtlas he).mdifferentiableAt hx')
      (MDifferentiableAt.comp_of_eq (g := ι) (y := x) (c x) hι h2 (c.left_inv hx)) ?_)
    exact congrArg ι (c.left_inv hx)
  have h4 := h3.hasFDerivAt.hasMFDerivAt.comp x h1
  have h5 := ((Metric.mdifferentiable_of_mem_maximalAtlas he).mdifferentiableAt hx').hasMFDerivAt.comp x hι.hasMFDerivAt
  have h6 : (readIn c e ι ∘ c) =ᶠ[𝓝 x] e ∘ ι := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy
    exact readIn_apply hy
  exact congrArg (fun L : F →L[ℝ] E ↦ L v) (hasMFDerivAt_unique (h4.congr_of_eventuallyEq h6.symm) h5)

end Read

/-- The covariant second derivative of `ι` at `x`, read in the charts `c` and `e`. -/
def hessIn (g : Metric E M) (ι : S → M) (c : OpenPartialHomeomorph S F) (e : OpenPartialHomeomorph M E) (x : S) :
    F →L[ℝ] F →L[ℝ] E := covHess (g.coordIn e) (readIn c e ι) (c x)

namespace Metric.IsSpacelikeHypersurface

variable [FiniteDimensional ℝ E] (h : g.IsSpacelikeHypersurface F ι) (τ : TimeOrientation g)

/-- **The second fundamental form** `ι^* k` of a spacelike hypersurface `ι : S → M`, for the future unit normal `N`:
`k(v, w) = - g(N, ∇_v ∂_w ι)`, that is `g(∇_v N, dι w)` (`secondFundamentalForm_eq_deriv_normal`). The covariant derivative is
read in the preferred charts; `secondFundamentalForm_eq_chart` gives it in all of them. -/
def secondFundamentalForm (x : S) : TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ :=
  (-(ContinuousLinearMap.compL ℝ F E ℝ (g.form (ι x) (h.unitNormal τ x)) ∘L
    hessIn g ι (chartAt F x) (chartAt E (ι x)) x) : F →L[ℝ] F →L[ℝ] ℝ)

theorem secondFundamentalForm_apply (x : S) (v w : TangentSpace 𝓘(ℝ, F) x) :
    h.secondFundamentalForm τ x v w =
      -g.val (ι x) (h.unitNormal τ x) (hessIn g ι (chartAt F x) (chartAt E (ι x)) x v w) := rfl

/-- The normal is orthogonal to `dι`, read in a chart. -/
theorem coordIn_unitNormal {x : S} {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hx' : ι x ∈ e.source) (v : F) : g.coordIn e (e (ι x)) (dchart e (ι x) (h.unitNormal τ x))
      (dchart e (ι x) (diffAt E F ι x v)) = 0 :=
  (g.val_eq_coordIn he hx' _ _).symm.trans ((h.unitNormal_spec τ x).1 v)

section C2

variable [IsManifold 𝓘(ℝ, E) 2 M] [IsManifold 𝓘(ℝ, F) 2 S]

/-- **The second fundamental form in any charts**, `c` of `S` and `e` of `M`:
`k(v, w) = - g_e(de N, ∇_{dc v} ∂_{dc w} (e ∘ ι ∘ c⁻¹))`. It does not depend on the charts. -/
theorem secondFundamentalForm_eq_chart (hg : g.IsCkMetric 1) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι) {x : S}
    {c : OpenPartialHomeomorph S F} {e : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 2 S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hx : x ∈ c.source) (hx' : ι x ∈ e.source) (v w : TangentSpace 𝓘(ℝ, F) x) :
    h.secondFundamentalForm τ x v w = -g.coordIn e (e (ι x)) (dchart e (ι x) (h.unitNormal τ x))
      (hessIn g ι c e x (dchart c x v) (dchart c x w)) := by
  set c₀ := chartAt F x with hc₀
  set e₀ := chartAt E (ι x) with he₀
  have hc₀a : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 2 S := IsManifold.chart_mem_maximalAtlas x
  have he₀a : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas (ι x)
  have hx₀ : x ∈ c₀.source := mem_chart_source F x
  have hx₀' : ι x ∈ e₀.source := mem_chart_source E (ι x)
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_num
  have hc1 := IsManifold.maximalAtlas_subset_of_le h12 hc
  have he1 := mem_atlas_one_of_two he
  have hc₀1 := IsManifold.maximalAtlas_subset_of_le h12 hc₀a
  have he₀1 := mem_atlas_one_of_two he₀a
  have hιd := h.contMDiff.mdifferentiable one_ne_zero x
  -- the changes of charts
  let ψ : E → E := fun y ↦ e (e₀.symm y)
  let χ : F → F := fun z ↦ c (c₀.symm z)
  have hf₀ : ContDiffAt ℝ 2 (readIn c₀ e₀ ι) (c₀ x) := contDiffAt_readIn (hι x) hc₀a he₀a hx₀ hx₀'
  have hf : ContDiffAt ℝ 2 (readIn c e ι) (c x) := contDiffAt_readIn (hι x) hc he hx hx'
  have hy₀ : readIn c₀ e₀ ι (c₀ x) = e₀ (ι x) := readIn_apply hx₀
  have hy₀t : e₀ (ι x) ∈ e₀.target := e₀.map_source hx₀'
  have hy₀s : e₀.symm (e₀ (ι x)) ∈ e.source := by rwa [e₀.left_inv hx₀']
  have hψ : ContDiffAt ℝ 2 ψ (e₀ (ι x)) := contDiffAt_change he₀a he hy₀t hy₀s
  have hz₀t : c₀ x ∈ c₀.target := c₀.map_source hx₀
  have hz₀s : c₀.symm (c₀ x) ∈ c.source := by rwa [c₀.left_inv hx₀]
  have hχ : ContDiffAt ℝ 2 χ (c₀ x) := contDiffAt_change hc₀a hc hz₀t hz₀s
  have hψe : ψ (e₀ (ι x)) = e (ι x) := congrArg e (e₀.left_inv hx₀')
  have hχe : χ (c₀ x) = c x := congrArg c (c₀.left_inv hx₀)
  have hψy : e (e₀.symm (e₀ (ι x))) = ψ (e₀ (ι x)) := rfl
  -- their derivatives
  have hDψ : ∀ a, fderiv ℝ ψ (e₀ (ι x)) a = dchart e (ι x) a := fun a ↦ by
    have h1 := fderiv_change he₀1 he1 hy₀t hy₀s
    have h2 := dsymm_comp_dchart he₀1 hx₀'
    rw [he₀, dchart_chartAt (ι x), ContinuousLinearMap.comp_id, ← he₀] at h2
    change fderiv ℝ (fun y ↦ e (e₀.symm y)) (e₀ (ι x)) a = _
    rw [h1, h2, e₀.left_inv hx₀']; rfl
  have hDχ : ∀ a, fderiv ℝ χ (c₀ x) a = dchart c x a := fun a ↦ by
    have h1 := fderiv_change hc₀1 hc1 hz₀t hz₀s
    have h2 := dsymm_comp_dchart hc₀1 hx₀
    haveI : IsManifold 𝓘(ℝ, F) 1 S := .of_le h12
    rw [hc₀, dchart_chartAt x, ContinuousLinearMap.comp_id, ← hc₀] at h2
    change fderiv ℝ (fun y ↦ c (c₀.symm y)) (c₀ x) a = _
    rw [h1, h2, c₀.left_inv hx₀]; rfl
  have hchart : (ψ ∘ readIn c₀ e₀ ι) =ᶠ[𝓝 (c₀ x)] readIn c e ι ∘ χ := by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ ι y ∈ e₀.source :=
      (c.open_source.mem_nhds hx |> fun a ↦ Filter.Eventually.and a
        (hι.continuous.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds hx₀')))
    have h2 := (c₀.continuousAt_symm hz₀t)
    rw [ContinuousAt, c₀.left_inv hx₀] at h2
    filter_upwards [h2.eventually h1] with z hz
    change e (e₀.symm (e₀ (ι (c₀.symm z)))) = e (ι (c.symm (c (c₀.symm z))))
    rw [e₀.left_inv hz.2, c.left_inv hz.1]
  -- the metric
  have hev := g.coordIn_eventuallyEq_pullback he₀1 he1 hy₀t hy₀s
  have hev' : g.coordIn e₀ =ᶠ[𝓝 (e₀ (ι x))] pullField (g.coordIn e) ψ := hev
  have hBd : DifferentiableAt ℝ (g.coordIn e) (ψ (e₀ (ι x))) :=
    hg.differentiableAt_coordIn he (hψe ▸ e.map_source hx')
  have key : fderiv ℝ ψ (e₀ (ι x)) (hessIn g ι c₀ e₀ x v w) =
      hessIn g ι c e x (dchart c x v) (dchart c x w) + dchart e (ι x) (diffAt E F ι x
        (dsymm c (c x) (fderiv ℝ (fderiv ℝ χ) (c₀ x) v w))) := by
    have h1 := covHess_comp_left (B := g.coordIn e₀) (B' := g.coordIn e) (f := readIn c₀ e₀ ι) (z := c₀ x) (ψ := ψ)
      (by rwa [hy₀]) hf₀ (by rwa [hy₀]) (g.coordIn_symm e _) (by rw [hy₀]; exact hev'.self_of_nhds)
      (by rw [hy₀]; exact hev'.fderiv_eq) (by rw [hy₀]; exact g.isInvertible_coordIn he₀1 hy₀t)
      (by rw [hy₀, hψe]; exact g.isInvertible_coordIn he1 (e.map_source hx'))
      (by rw [hy₀]; exact (isInvertible_fderiv_change he₀1 he1 hy₀t hy₀s).surjective) v w
    rw [hy₀] at h1
    refine h1.trans ?_
    rw [covHess_congr hchart, covHess_comp_right (by rwa [hχe]) hχ, hDχ, hDχ, hχe]
    refine congrArg₂ _ rfl ?_
    rw [← fderiv_readIn hιd hc1 he1 hx hx']
    congr 1
    have h2 := dchart_comp_dsymm hc1 (c.map_source hx)
    rw [c.left_inv hx] at h2
    exact (congrArg (fun L : F →L[ℝ] F ↦ L (fderiv ℝ (fderiv ℝ χ) (c₀ x) v w)) h2).symm
  rw [secondFundamentalForm_apply]
  have h1 : g.val (ι x) (h.unitNormal τ x) (hessIn g ι c₀ e₀ x v w) =
      g.coordIn e (e (ι x)) (dchart e (ι x) (h.unitNormal τ x)) (dchart e (ι x) (hessIn g ι c₀ e₀ x v w)) :=
    g.val_eq_coordIn he1 hx' _ _
  rw [h1, ← hDψ (hessIn g ι c₀ e₀ x v w), key, map_add, h.coordIn_unitNormal τ he1 hx', add_zero]

omit [IsManifold 𝓘(ℝ, F) 2 S] in
/-- **The second fundamental form is symmetric.** -/
theorem secondFundamentalForm_symm [IsManifold 𝓘(ℝ, F) 2 S] (hg : g.IsCkMetric 1)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι) (x : S) (v w : TangentSpace 𝓘(ℝ, F) x) :
    h.secondFundamentalForm τ x v w = h.secondFundamentalForm τ x w v := by
  have he₀a : chartAt E (ι x) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas (ι x)
  rw [secondFundamentalForm_apply, secondFundamentalForm_apply]
  have h1 : hessIn g ι (chartAt F x) (chartAt E (ι x)) x v w = hessIn g ι (chartAt F x) (chartAt E (ι x)) x w v := by
    refine covHess_symm (contDiffAt_readIn (hι x) (IsManifold.chart_mem_maximalAtlas x) he₀a (mem_chart_source F x)
      (mem_chart_source E (ι x))) (hg.differentiableAt_coordIn he₀a ?_) (g.coordIn_symm _) v w
    rw [readIn_apply (mem_chart_source F x)]
    exact (chartAt E (ι x)).map_source (mem_chart_source E (ι x))
  rw [h1]

/-! ### The derivative of the normal -/

omit [IsManifold 𝓘(ℝ, E) 2 M] [IsManifold 𝓘(ℝ, F) 2 S] [FiniteDimensional ℝ E] in
/-- The derivative of a preferred chart is the change of coordinates of the tangent bundle. -/
theorem _root_.Lorentz.Metric.dchart_chartAt_eq_toCoord {p₀ p : M} (hp : p ∈ (chartAt E p₀).source) :
    Metric.dchart (chartAt E p₀) p = toCoord p₀ p := by
  unfold Metric.dchart
  rw [mfderiv_chartAt_eq_tangentCoordChange hp]
  rfl

/-- The future unit normal along `ι`, in the coordinates of `M` at `ι x₀`. -/
def normalCoord (x₀ y : S) : E := toCoord (ι x₀) (ι y) (h.unitNormal τ y)

omit [IsManifold 𝓘(ℝ, E) 2 M] [IsManifold 𝓘(ℝ, F) 2 S] in
theorem contMDiffAt_normalCoord [IsManifold 𝓘(ℝ, F) 1 S] {m n : ℕ∞ω} (hg : g.IsCkMetric m)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) n ι) (hmn : m + 1 ≤ n) (x₀ : S) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) m (h.normalCoord τ x₀) x₀ :=
  (contMDiffAt_totalSpace.1 (h.contMDiff_unitNormal τ hg hι hmn x₀)).2

/-- The **covariant derivative of the future unit normal** `v ↦ ∇_v N`, read in the preferred charts:
`DN(v) + Γ(dι v, N)`. -/
def covDerivNormal (x : S) : TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x) :=
  (fderiv ℝ (fun z ↦ h.normalCoord τ x ((chartAt F x).symm z)) (chartAt F x x) +
    ((g.christoffelIn (chartAt E (ι x)) (chartAt E (ι x) (ι x))).flip (h.unitNormal τ x)) ∘L diffAt E F ι x : F →L[ℝ] E)

omit [IsManifold 𝓘(ℝ, F) 2 S] in
/-- **`k(v, w) = g(∇_v N, dι w)`**, for the future unit normal `N`: the sign of `secondFundamentalForm`. -/
theorem secondFundamentalForm_eq_deriv_normal [IsManifold 𝓘(ℝ, F) 2 S] (hg : g.IsCkMetric 1)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι) (x : S) (v w : TangentSpace 𝓘(ℝ, F) x) :
    h.secondFundamentalForm τ x v w =
      g.val (ι x) (h.covDerivNormal τ x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x w) := by
  haveI : IsManifold 𝓘(ℝ, F) 1 S := .of_le (n := 2) (by norm_num)
  set c := chartAt F x with hc
  set e := chartAt E (ι x) with he
  have hca : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 2 S := IsManifold.chart_mem_maximalAtlas x
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas (ι x)
  have hc1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 2) hca
  have he1 := mem_atlas_one_of_two hea
  have hx : x ∈ c.source := mem_chart_source F x
  have hx' : ι x ∈ e.source := mem_chart_source E (ι x)
  have hy := readIn_apply (e := e) (ι := ι) hx
  let n : F → E := fun z ↦ h.normalCoord τ x (c.symm z)
  have hdc : dchart c x = .id ℝ F := dchart_chartAt x
  have hde : dchart e (ι x) = .id ℝ E := dchart_chartAt (ι x)
  have hform : ∀ a b : E, g.coordIn e (e (ι x)) a b = g.form (ι x) a b := fun a b ↦ by
    have h1 := g.val_eq_coordIn he1 hx' a b
    change _ = g.coordIn e (e (ι x)) (dchart e (ι x) a) (dchart e (ι x) b) at h1
    rw [hde] at h1; exact h1.symm
  have hn₀ : n (c x) = h.unitNormal τ x := by
    change h.normalCoord τ x (c.symm (c x)) = _
    rw [c.left_inv hx]
    unfold normalCoord
    rw [← dchart_chartAt_eq_toCoord hx', ← he, hde]; rfl
  have hnd : DifferentiableAt ℝ n (c x) := by
    refine (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq (g := h.normalCoord τ x)
      (h.contMDiffAt_normalCoord τ hg hι (by norm_num) x) ((contMDiffAt_symm_of_mem_maximalAtlas hc1
        (c.map_source hx))) (c.left_inv hx))).differentiableAt one_ne_zero
  have hD : ∀ w, fderiv ℝ (readIn c e ι) (c x) w = diffAt E F ι x w := fun w ↦ by
    have h1 := fderiv_readIn (h.contMDiff.mdifferentiable one_ne_zero x) hc1 he1 hx hx' w
    rw [hdc, hde] at h1; exact h1
  have ho : ∀ᶠ z in 𝓝 (c x), ∀ w, g.coordIn e (readIn c e ι z) (n z) (fderiv ℝ (readIn c e ι) z w) = 0 := by
    have h1 : ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ ι (c.symm z) ∈ e.source := by
      refine Filter.Eventually.and (c.open_target.mem_nhds (c.map_source hx)) ?_
      have h2 := c.continuousAt_symm (c.map_source hx)
      rw [ContinuousAt, c.left_inv hx] at h2
      exact h2.eventually (hι.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx'))
    filter_upwards [h1] with z hz w
    obtain ⟨y, hyc, rfl⟩ : ∃ y ∈ c.source, c y = z := ⟨c.symm z, c.map_target hz.1, c.right_inv hz.1⟩
    rw [c.left_inv hyc] at hz
    have h2 : dchart c y (dsymm c (c y) w) = w := by
      have h3 := dchart_comp_dsymm hc1 (c.map_source hyc)
      rw [c.left_inv hyc] at h3
      exact congrArg (fun L : F →L[ℝ] F ↦ L w) h3
    have h4 : n (c y) = dchart e (ι y) (h.unitNormal τ y) := by
      change h.normalCoord τ x (c.symm (c y)) = _
      rw [c.left_inv hyc, dchart_chartAt_eq_toCoord hz.2]; rfl
    rw [readIn_apply hyc, h4, ← h2, fderiv_readIn (h.contMDiff.mdifferentiable one_ne_zero y) hc1 he1 hyc hz.2]
    exact h.coordIn_unitNormal τ he1 hz.2 _
  have hB : DifferentiableAt ℝ (g.coordIn e) (readIn c e ι (c x)) := by
    rw [hy]; exact hg.differentiableAt_coordIn hea (e.map_source hx')
  have key := apply_deriv_normal hB (g.coordIn_symm e) (by rw [hy]; exact g.isInvertible_coordIn he1 (e.map_source hx'))
    (contDiffAt_readIn (hι x) hca hea hx hx') hnd ho v w
  rw [hy, hn₀, hD, hD, hform, hform] at key
  exact key.symm

end C2

/-! ### Regularity -/

/-- **The second fundamental form is a tensor field of class C^m** on `S`, for a metric of class C^{m+1} and `ι` of class
C^{m+2}. In particular `k̄` is smooth for smooth data. -/
theorem contMDiff_secondFundamentalForm {m k : ℕ∞ω} (hk : m + 1 + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M]
    [IsManifold 𝓘(ℝ, F) 1 S] [IsManifold 𝓘(ℝ, F) k S] (hg : g.IsCkMetric (m + 1)) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) (m + 1 + 1) ι) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) m
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x : S ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ) x
          (h.secondFundamentalForm τ x)) := by
  have h2k : (2 : ℕ∞ω) ≤ m + 1 + 1 := by
    rw [add_assoc, one_add_one_eq_two]; exact le_add_self
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (h2k.trans hk)
  haveI : IsManifold 𝓘(ℝ, F) 2 S := .of_le (h2k.trans hk)
  haveI : IsManifold 𝓘(ℝ, E) (m + 1 + 1) M := .of_le hk
  haveI : IsManifold 𝓘(ℝ, F) (m + 1 + 1) S := .of_le hk
  have hm : m ≤ m + 1 + 1 := le_self_add.trans le_self_add
  haveI : IsManifold 𝓘(ℝ, E) m M := .of_le hm
  haveI : IsManifold 𝓘(ℝ, F) m S := .of_le hm
  intro x₀
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set c := chartAt F x₀ with hc
  set e := chartAt E (ι x₀) with he
  have hck : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) (m + 1 + 1) S := IsManifold.chart_mem_maximalAtlas x₀
  have hek : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (m + 1 + 1) M := IsManifold.chart_mem_maximalAtlas (ι x₀)
  have hc2 := IsManifold.maximalAtlas_subset_of_le h2k hck
  have he2 := IsManifold.maximalAtlas_subset_of_le h2k hek
  have hx : x₀ ∈ c.source := mem_chart_source F x₀
  have hx' : ι x₀ ∈ e.source := mem_chart_source E (ι x₀)
  have hy := readIn_apply (e := e) (ι := ι) hx
  have hcm : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) m c x₀ :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le hm hck) hx
  have hem : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) m (fun y ↦ e (ι y)) x₀ :=
    ContMDiffAt.comp x₀ (contMDiffAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le hm hek) hx')
      ((hι x₀).of_le hm)
  have hBc : ContDiffAt ℝ (m + 1) (g.coordIn e) (e (ι x₀)) := hg.contDiffAt_coordIn le_rfl hek (e.map_source hx')
  have hf := contDiffAt_readIn (hι x₀) hck hek hx hx'
  -- the three factors
  have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) m (fun y ↦ g.coordIn e (e (ι y))) x₀ :=
    ContMDiffAt.comp (g := g.coordIn e) (f := fun y ↦ e (ι y)) x₀ (hBc.of_le le_self_add).contMDiffAt hem
  have h2 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) m (h.normalCoord τ x₀) x₀ :=
    h.contMDiffAt_normalCoord τ (hg.of_le le_self_add) (hι.of_le le_self_add) le_rfl x₀
  have h3 : ContDiffAt ℝ m (covHess (g.coordIn e) (readIn c e ι)) (c x₀) := by
    refine contDiffAt_covHess ?_ ?_ (hf)
    · rw [hy]; exact hBc
    · rw [hy]; exact g.isInvertible_coordIn (mem_atlas_one_of_two he2) (e.map_source hx')
  have h4 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] E) m (fun y ↦ covHess (g.coordIn e) (readIn c e ι) (c y)) x₀ :=
    ContMDiffAt.comp (g := covHess (g.coordIn e) (readIn c e ι)) x₀ h3.contMDiffAt hcm
  have h5 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) m (fun y ↦
      -(ContinuousLinearMap.compL ℝ F E ℝ (g.coordIn e (e (ι y)) (h.normalCoord τ x₀ y)) ∘L
        covHess (g.coordIn e) (readIn c e ι) (c y))) x₀ :=
    (((ContinuousLinearMap.compL ℝ F E ℝ).contDiff.contMDiff.contMDiffAt.comp x₀ (h1.clm_apply h2)).clm_comp h4).neg
  refine (contMDiffAt_section (F := F →L[ℝ] F →L[ℝ] ℝ)
    (E := fun x : S ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ) x₀).2 (h5.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_mem_source (E := E) (F := F) h.contMDiff.continuous x₀] with y hy'
  ext v w
  refine (trivializationAt_form_apply x₀ y hy'.1 _ v w).trans ?_
  have h6 := h.secondFundamentalForm_eq_chart τ (hg.of_le le_add_self) (hι.of_le h2k) hc2 he2 hy'.1 hy'.2
    (fromCoord (E := F) x₀ y v) (fromCoord (E := F) x₀ y w)
  have h7 : ∀ u : F, dchart c y (fromCoord x₀ y u) = u := fun u ↦ by
    rw [hc, dchart_chartAt_eq_toCoord hy'.1, toCoord_fromCoord hy'.1]
  rw [h7, h7, he, dchart_chartAt_eq_toCoord hy'.2] at h6
  exact h6

end Metric.IsSpacelikeHypersurface

end Lorentz
