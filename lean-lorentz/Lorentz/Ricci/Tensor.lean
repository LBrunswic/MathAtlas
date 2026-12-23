import Lorentz.Ricci.Curvature
import Lorentz.ExtendIsometry.Jets
import Lorentz.Exp

/-!
# The Riemann and Ricci tensors of a Lorentzian metric

Target T-lor-ricci (`programme/roadmap.toml`). No label is marked.

`g` is a strong metric of class C² (`Metric.IsStrong`, automatic in finite dimension) on a manifold of class C³.

* `Metric.curvatureIn e`: the curvature of the Christoffel map of `g` in the chart `e`, with the conventions of
  `Ricci/Curvature`: `R(u, v)w = ∇_u∇_v w - ∇_v∇_u w - ∇_[u,v] w` and `Ric(v, w) = tr (u ↦ R(u, v)w)`.
* `Metric.riemann g x`, `Metric.ricci g x`: **the tensors on `T_x M`**, defined in the preferred chart at `x`.
* `Metric.dchart_riemann`, `Metric.ricci_eq_curvatureIn`: **they do not depend on the chart**. In every chart of the C³ atlas they
  are the curvature of that chart and its trace.
* `Metric.IsIsometricOn.mfderiv_riemann`, `Metric.IsIsometricOn.ricci_mfderiv`: **naturality** under the maps of class C²,
  isometric on an open set, with `df` onto. In equal finite dimension `df` is onto (`ricci_mfderiv_of_finrank_eq`).
* `Metric.riemann_antisymm`, `Metric.riemann_bianchi`, `Metric.riemann_skew`, `Metric.ricci_symm`: the symmetries.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `g` of class C², `M` of class C³ | carried, in the theorems on the values of the tensors but not in the definitions |
| `E` finite-dimensional | weakened to `g.IsStrong` for the Riemann tensor, its naturality and that of the Ricci tensor; carried for `ricci_symm` |
| isometric maps of class C³ | weakened to C² (`contDiffAt_three_of_christoffel`: they are then C³) |
| isometric maps between manifolds of one dimension | weakened: `df` onto. It cannot be dropped: a surface in Minkowski space may be curved |

## SCOPE (disclosed)

* `riemann` and `ricci` are defined for every `Metric`; below C², or on a manifold that is not C³, they are junk values. In infinite
  dimension `ricci` is `0`, as `LinearMap.trace` is.
* That the tensors are continuous in `x` is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]

namespace Metric

/-! ### The definitions -/

/-- The **curvature of the metric in the chart `e`**, at the point `y` of `e.target`. -/
def curvatureIn (g : Metric E N) (e : OpenPartialHomeomorph N E) (y : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  curvature (g.christoffelIn e) y

/-- **The Riemann tensor** `(u, v, w) ↦ R(u, v)w` on `T_x M`, with `R(u, v)w = ∇_u∇_v w - ∇_v∇_u w - ∇_[u,v] w`. It is computed in
the preferred chart at `x`, whose derivative at `x` is the identity of mathlib's `T_x M` (`dchart_chartAt`); `dchart_riemann` gives
it in any chart. -/
def riemann (g : Metric E N) (x : N) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ]
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  g.curvatureIn (chartAt E x) (chartAt E x x)

/-- **The Ricci tensor** `Ric(v, w) = tr (u ↦ R(u, v)w)` on `T_x M` (`ricci_apply`). -/
def ricci (g : Metric E N) (x : N) : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
  ricciTrace (E := E) (g.riemann x)

theorem ricci_apply (g : Metric E N) (x : N) (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.ricci x v w = LinearMap.trace ℝ E (ricciEndo (E := E) (g.riemann x) v w) := rfl

variable {gN : Metric E N} {gM : Metric E' M} {f : N → M} {W : Opens N}
  {e : OpenPartialHomeomorph N E} {e' : OpenPartialHomeomorph M E'}

/-! ### Isometric maps read in charts -/

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] in
/-- The derivative of a map read in charts. -/
theorem fderiv_read_in_charts (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M) {y : E} (hy : y ∈ e.target)
    (hy' : f (e.symm y) ∈ e'.source) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f (e.symm y)) :
    letI D : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (e.symm y)
    fderiv ℝ (fun z ↦ e' (f (e.symm z))) y = dchart e' (f (e.symm y)) ∘L (D ∘L dsymm e y) := by
  have h1 := ((mdifferentiable_of_mem_maximalAtlas he).mdifferentiableAt_symm hy).hasMFDerivAt
  have h3 := ((mdifferentiable_of_mem_maximalAtlas he').mdifferentiableAt hy').hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') (fun z ↦ e' (f (e.symm z))) y _ :=
    h3.comp y (hf.hasMFDerivAt.comp y h1)
  rw [← mfderiv_eq_fderiv]
  exact h4.mfderiv

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] in
theorem contDiffAt_read_in_charts {k : ℕ∞ω} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k N)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') k M) {y : E} (hy : y ∈ e.target)
    (hy' : f (e.symm y) ∈ e'.source) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') k f (e.symm y)) :
    ContDiffAt ℝ k (fun z ↦ e' (f (e.symm z))) y :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas he' hy').comp y
    (hf.comp y (contMDiffAt_symm_of_mem_maximalAtlas he hy)))

namespace IsIsometricOn

variable [gN.IsStrong] [gM.IsStrong]

/-- **The change of the Christoffel map by an isometric map** of class C² with `df` onto, read in charts. -/
theorem christoffelIn_eq [IsManifold 𝓘(ℝ, E) 2 N] [IsManifold 𝓘(ℝ, E') 2 M] (h : gN.IsIsometricOn gM 2 W f)
    (hgN : gN.IsCkMetric 1) (hgM : gM.IsCkMetric 1)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 N) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 2 M) {y : E}
    (hy : y ∈ e.target) (hW : e.symm y ∈ W) (hy' : f (e.symm y) ∈ e'.source)
    (hs : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (e.symm y))) (v w : E) :
    fderiv ℝ (fun z ↦ e' (f (e.symm z))) y (gN.christoffelIn e y v w) =
      fderiv ℝ (fderiv ℝ fun z ↦ e' (f (e.symm z))) y v w +
        gM.christoffelIn e' (e' (f (e.symm y))) (fderiv ℝ (fun z ↦ e' (f (e.symm z))) y v)
          (fderiv ℝ (fun z ↦ e' (f (e.symm z))) y w) := by
  have he1 := mem_atlas_one_of_two he
  have he1' := mem_atlas_one_of_two he'
  have hfd := h.mdifferentiableAt two_ne_zero hW
  refine christoffel_pullback_of_differentiableAt (contDiffAt_read_in_charts he he' hy hy' (h.contMDiffAt hW))
    (hgN.differentiableAt_coordIn he hy) (hgM.differentiableAt_coordIn he' (e'.map_source hy'))
    (gM.coordIn_symm e' _) ?_ (gN.isInvertible_coordIn he1 hy) (gM.isInvertible_coordIn he1' (e'.map_source hy')) ?_ v w
  · have hc := e.continuousAt_symm hy
    filter_upwards [e.open_target.mem_nhds hy, hc.preimage_mem_nhds (W.isOpen.mem_nhds hW),
      hc.preimage_mem_nhds (hfd.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hy'))] with z hz1 hz2 hz3 a b
    rw [← h.pullCoordIn_eq hz2, pullCoordIn_eq_bilinearComp he1 he1' hz1 hz3 (h.mdifferentiableAt two_ne_zero hz2)]
    rfl
  · rw [fderiv_read_in_charts he1 he1' hy hy' hfd]
    exact (isInvertible_dchart he1' hy').surjective.comp (hs.comp (isInvertible_dsymm he1 hy).surjective)

variable [IsManifold 𝓘(ℝ, E) 3 N] [IsManifold 𝓘(ℝ, E') 3 M]

/-- **The curvature in charts is natural** under the isometric maps of class C² with `df` onto. -/
theorem curvatureIn_eq (h : gN.IsIsometricOn gM 2 W f) (hgN : gN.IsCkMetric 2) (hgM : gM.IsCkMetric 2)
    (hs : ∀ x ∈ W, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 N) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 3 M) {y : E}
    (hy : y ∈ e.target) (hW : e.symm y ∈ W) (hy' : f (e.symm y) ∈ e'.source) (u v w : E) :
    fderiv ℝ (fun z ↦ e' (f (e.symm z))) y (gN.curvatureIn e y u v w) =
      gM.curvatureIn e' (e' (f (e.symm y))) (fderiv ℝ (fun z ↦ e' (f (e.symm z))) y u)
        (fderiv ℝ (fun z ↦ e' (f (e.symm z))) y v) (fderiv ℝ (fun z ↦ e' (f (e.symm z))) y w) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (n := 3) (by norm_num)
  haveI : IsManifold 𝓘(ℝ, E') 2 M := .of_le (n := 3) (by norm_num)
  have he2 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 N := IsManifold.maximalAtlas_subset_of_le (by norm_num) he
  have he2' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 2 M := IsManifold.maximalAtlas_subset_of_le (by norm_num) he'
  have hΓ : ContDiffAt ℝ 1 (gN.christoffelIn e) y :=
    (contDiffOn_christoffelIn (n := 2) (k := 3) (by norm_num) (by norm_num) hgN he).contDiffAt (e.open_target.mem_nhds hy)
  have hΓ' : ContDiffAt ℝ 1 (gM.christoffelIn e') (e' (f (e.symm y))) :=
    (contDiffOn_christoffelIn (n := 2) (k := 3) (by norm_num) (by norm_num) hgM he').contDiffAt
      (e'.open_target.mem_nhds (e'.map_source hy'))
  refine curvature_pullback (φ := fun z ↦ e' (f (e.symm z)))
    (contDiffAt_read_in_charts he2 he2' hy hy' (h.contMDiffAt hW)) hΓ hΓ' ?_ u v w
  have hc := e.continuousAt_symm hy
  filter_upwards [e.open_target.mem_nhds hy, hc.preimage_mem_nhds (W.isOpen.mem_nhds hW),
    hc.preimage_mem_nhds ((h.mdifferentiableAt two_ne_zero hW).continuousAt.preimage_mem_nhds
      (e'.open_source.mem_nhds hy'))] with z hz1 hz2 hz3 a b
  exact h.christoffelIn_eq (hgN.of_le (by norm_num)) (hgM.of_le (by norm_num)) he2 he2' hz1 hz2 hz3 (hs _ hz2) a b

/-- The Riemann tensor at `x` and the curvature in any chart at `f x`, for an isometric map `f`. -/
theorem dchart_mfderiv_riemann (h : gN.IsIsometricOn gM 2 W f) (hgN : gN.IsCkMetric 2) (hgM : gM.IsCkMetric 2)
    (hs : ∀ x ∈ W, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x))
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 3 M) {x : N} (hx : x ∈ W) (hx' : f x ∈ e'.source)
    (u v w : TangentSpace 𝓘(ℝ, E) x) :
    dchart e' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (gN.riemann x u v w)) =
      gM.curvatureIn e' (e' (f x)) (dchart e' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u))
        (dchart e' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v)) (dchart e' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w)) := by
  have hc := mem_chart_source E x
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 N := IsManifold.chart_mem_maximalAtlas x
  have he1 : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N := IsManifold.chart_mem_maximalAtlas x
  have he1' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M := IsManifold.maximalAtlas_subset_of_le (by norm_num) he'
  have hsx : (chartAt E x).symm (chartAt E x x) = x := (chartAt E x).left_inv hc
  have h1 : dsymm (chartAt E x) (chartAt E x x) = .id ℝ E := by
    have := dsymm_comp_dchart he1 hc
    rwa [dchart_chartAt, comp_id] at this
  have h2 := h.curvatureIn_eq hgN hgM hs he he' ((chartAt E x).map_source hc) (by rwa [hsx]) (by rwa [hsx]) u v w
  let D : N → E →L[ℝ] E' := fun z ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f z
  have h3 : fderiv ℝ (fun z ↦ e' (f ((chartAt E x).symm z))) (chartAt E x x) = dchart e' (f x) ∘L D x := by
    have h4 : fderiv ℝ (fun z ↦ e' (f ((chartAt E x).symm z))) (chartAt E x x) =
        dchart e' (f ((chartAt E x).symm (chartAt E x x))) ∘L (D ((chartAt E x).symm (chartAt E x x)) ∘L
          dsymm (chartAt E x) (chartAt E x x)) :=
      fderiv_read_in_charts he1 he1' ((chartAt E x).map_source hc) (by rwa [hsx])
        (by rw [hsx]; exact h.mdifferentiableAt two_ne_zero hx)
    rw [h4, h1, comp_id, hsx]
  rw [h3, hsx] at h2
  exact h2

end IsIsometricOn

/-! ### Independence of the chart -/

section Chart

variable {g : Metric E N} [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 N]

/-- **The Riemann tensor does not depend on the chart**: in every chart `e` of the C³ atlas it is the curvature computed in `e`. -/
theorem dchart_riemann (hg : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 N) {x : N} (hx : x ∈ e.source)
    (u v w : TangentSpace 𝓘(ℝ, E) x) : dchart e x (g.riemann x u v w) =
      g.curvatureIn e (e x) (dchart e x u) (dchart e x v) (dchart e x w) := by
  have hid : ∀ (z : N) (a : TangentSpace 𝓘(ℝ, E) z), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : N → N) z a = a := fun z a ↦ by
    rw [mfderiv_id]; rfl
  have h : g.IsIsometricOn g 2 ⊤ id := ⟨contMDiff_id.contMDiffOn, fun z _ v w ↦ by rw [hid, hid]; rfl⟩
  have h1 := h.dchart_mfderiv_riemann hg hg (fun z _ a ↦ ⟨a, hid z a⟩) he (x := x) trivial hx u v w
  rw [hid, hid, hid, hid] at h1
  exact h1

/-- **The Ricci tensor does not depend on the chart.** -/
theorem ricci_eq_curvatureIn (hg : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 N) {x : N}
    (hx : x ∈ e.source) (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.ricci x v w = ricciTrace (g.curvatureIn e (e x)) (dchart e x v) (dchart e x w) :=
  (ricciTrace_pullback (isInvertible_dchart (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hx).bijective
    (dchart_riemann hg he hx) v w).symm

end Chart

/-! ### Naturality -/

namespace IsIsometricOn

variable [IsManifold 𝓘(ℝ, E) 3 N] [IsManifold 𝓘(ℝ, E') 3 M]

section Strong

variable [gN.IsStrong] [gM.IsStrong]

/-- **The Riemann tensor is natural**: `df(R(u, v)w) = R(df u, df v)(df w)` for `f` of class C², isometric on the open set `W`, with
`df` onto there. -/
theorem mfderiv_riemann (h : gN.IsIsometricOn gM 2 W f) (hgN : gN.IsCkMetric 2) (hgM : gM.IsCkMetric 2)
    (hs : ∀ x ∈ W, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)) {x : N} (hx : x ∈ W)
    (u v w : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (gN.riemann x u v w) = gM.riemann (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) := by
  have h1 := h.dchart_mfderiv_riemann hgN hgM hs (IsManifold.chart_mem_maximalAtlas (f x)) hx (mem_chart_source E' (f x)) u v w
  rw [dchart_chartAt] at h1
  exact h1

/-- **The Ricci tensor is natural**: `Ric(df v, df w) = Ric(v, w)` for `f` of class C², isometric on the open set `W`, with `df`
onto there. -/
theorem ricci_mfderiv (h : gN.IsIsometricOn gM 2 W f) (hgN : gN.IsCkMetric 2) (hgM : gM.IsCkMetric 2)
    (hs : ∀ x ∈ W, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)) {x : N} (hx : x ∈ W)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    gM.ricci (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) = gN.ricci x v w :=
  ricciTrace_pullback (E := E) (E' := E') (A := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) ⟨h.mfderiv_injective hx, hs x hx⟩
    (h.mfderiv_riemann hgN hgM hs hx) v w

end Strong

/-- **The Ricci tensor is natural** under the isometric maps of class C² between manifolds of the same finite dimension. -/
theorem ricci_mfderiv_of_finrank_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hd : Module.finrank ℝ E = Module.finrank ℝ E') (h : gN.IsIsometricOn gM 2 W f) (hgN : gN.IsCkMetric 2)
    (hgM : gM.IsCkMetric 2) {x : N} (hx : x ∈ W) (v w : TangentSpace 𝓘(ℝ, E) x) :
    gM.ricci (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) = gN.ricci x v w := by
  refine h.ricci_mfderiv hgN hgM (fun z hz ↦ ?_) hx v w
  let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f z
  have hA : Function.Injective (A : E →ₗ[ℝ] E') := h.mfderiv_injective hz
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hA

end IsIsometricOn

/-! ### The symmetries -/

section Symmetries

variable {g : Metric E N} {x : N}

theorem riemann_antisymm (u v w : TangentSpace 𝓘(ℝ, E) x) : g.riemann x u v w = -g.riemann x v u w :=
  curvature_antisymm (E := E) u v w

variable [IsManifold 𝓘(ℝ, E) 3 N]

private theorem coordIn_data (hg : g.IsCkMetric 2) (x : N) :
    ContDiffAt ℝ 2 (g.coordIn (chartAt E x)) (chartAt E x x) :=
  hg.contDiffAt_coordIn (k := 3) (by norm_num) (IsManifold.chart_mem_maximalAtlas x) (mem_chart_target E x)

variable [g.IsStrong]

omit [IsManifold 𝓘(ℝ, E) 3 N] in
private theorem eventually_isInvertible (g : Metric E N) [g.IsStrong] (x : N) :
    ∀ᶠ z in 𝓝 (chartAt E x x), (g.coordIn (chartAt E x) z).IsInvertible := by
  filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
  exact g.isInvertible_coordIn (IsManifold.chart_mem_maximalAtlas x) hz

private theorem differentiableAt_christoffelIn_chartAt (hg : g.IsCkMetric 2) (x : N) :
    DifferentiableAt ℝ (g.christoffelIn (chartAt E x)) (chartAt E x x) :=
  ((contDiffOn_christoffelIn (m := 1) (n := 2) (k := 3) (by norm_num) (by norm_num) hg
    (IsManifold.chart_mem_maximalAtlas x)).contDiffAt ((chartAt E x).open_target.mem_nhds
      (mem_chart_target E x))).differentiableAt one_ne_zero

/-- **The first Bianchi identity.** -/
theorem riemann_bianchi (hg : g.IsCkMetric 2) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    g.riemann x u v w + g.riemann x v w u + g.riemann x w u v = 0 := by
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (n := 3) (by norm_num)
  refine curvature_bianchi (E := E) (differentiableAt_christoffelIn_chartAt hg x) ?_ u v w
  filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz a b
  exact christoffelIn_symm (hg.of_le (by norm_num)) (IsManifold.chart_mem_maximalAtlas x) hz a b

/-- **`R(u, v)` is skew for the metric.** -/
theorem riemann_skew (hg : g.IsCkMetric 2) (u v w z : TangentSpace 𝓘(ℝ, E) x) :
    g.val x (g.riemann x u v w) z + g.val x w (g.riemann x u v z) = 0 := by
  have h1 : g.coordIn (chartAt E x) (chartAt E x x) = g.form x := by
    ext a b
    have h2 := g.val_eq_coordIn (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source E x) a b
    have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x : E →L[ℝ] E) = .id ℝ E := dchart_chartAt x
    exact ((congrArg (fun L : E →L[ℝ] E ↦ g.coordIn (chartAt E x) (chartAt E x x) (L a) (L b)) h3).symm).trans h2.symm
  have h4 := curvature_skew (coordIn_data hg x) (.of_forall fun z ↦ g.coordIn_symm _ z) (eventually_isInvertible g x)
    (differentiableAt_christoffelIn_chartAt hg x) u v w z
  rw [h1] at h4
  exact h4

omit [g.IsStrong] in
/-- **The Ricci tensor is symmetric.** -/
theorem ricci_symm [FiniteDimensional ℝ E] (hg : g.IsCkMetric 2) (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.ricci x v w = g.ricci x w v :=
  ricciTrace_symm (coordIn_data hg x) (.of_forall fun z ↦ g.coordIn_symm _ z) (eventually_isInvertible g x) v w

end Symmetries

end Metric

end Lorentz
