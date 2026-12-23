import Lorentz.SecondBianchi.Contraction
import Lorentz.Ricci.Class

/-!
# The covariant derivative of the Riemann tensor of a metric, and the Bianchi identities on the manifold

Target T-lor-second-bianchi (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). No label is marked.

`g` is a metric of class C³ on a manifold of class C⁴.

* `covCurvature_pullback`: `∇R` is natural under a C² map that carries the connection to the connection.
* `Metric.covRiemann g x`: **`(u, a, b, c) ↦ (∇_u R)(a, b)c` on `T_x M`**, defined in the preferred chart at `x`. `Metric.dchart_covRiemann`: it does not
  depend on the chart. `Metric.IsIsometricOn.mfderiv_covRiemann`: naturality under isometric maps.
* `Metric.covRiemann_second_bianchi`: **the second Bianchi identity.** `Metric.riemann_pair_symm`, `Metric.covRiemann_pair_symm`: the pair symmetry.
* `Metric.covRicci`, with the usual formula in any chart (`covRicci_eq_covDerivForm`); `Metric.divRiemann`;
  `Metric.divRiemann_eq`: **the contracted identity**; `Metric.divRiemann_eq_zero_of_isRicciFlat`: **it is `0` for a Ricci-flat metric.**
* `Metric.coordIn_chart_data`, `Metric.ricciTrace_eq_zero_of_isRicciFlat`: the hypotheses of the theorems in charts, for any chart of the C⁴ atlas.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g` of class C³, `M` of class C⁴ | carried; C² and C³ for `riemann_pair_symm` |
| `E` finite-dimensional | ⚠ weakened to `g.IsStrong` for what has no trace |
| isometric maps of class C⁴ | ⚠ weakened to C², with `df` onto |

## SCOPE (disclosed)

* `covRiemann` is defined for every `Metric`; below C³, or on a manifold that is not C⁴, it is a junk value. `covRicci` is `0` in infinite dimension, as
  `LinearMap.trace` is.
* `divRiemann` is built from tensors on `T_x M` and a trace that depends on no basis, so it does not depend on the chart; its value in another chart is
  not stated.
* That the tensors are continuous in `x`, and the Leibniz rule for vector fields on `M`, are not stated; the latter is `covDeriv_end_apply` in a chart.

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

/-- **`∇R` is natural**: a C² map `φ` that carries `Γ` to `Γ'` near `y`, both of class C², carries `∇R` to `∇R'`. -/
theorem covCurvature_pullback {Γ : E → E →L[ℝ] E →L[ℝ] E} {Γ' : E' → E' →L[ℝ] E' →L[ℝ] E'} {y : E} {φ : E → E'}
    (hφ : ContDiffAt ℝ 2 φ y) (hΓ : ContDiffAt ℝ 2 Γ y) (hΓ' : ContDiffAt ℝ 2 Γ' (φ y))
    (h : ∀ᶠ z in 𝓝 y, ∀ v w, fderiv ℝ φ z (Γ z v w) =
      fderiv ℝ (fderiv ℝ φ) z v w + Γ' (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)) (x u v w : E) :
    fderiv ℝ φ y (covCurvature Γ y x u v w) =
      covCurvature Γ' (φ y) (fderiv ℝ φ y x) (fderiv ℝ φ y u) (fderiv ℝ φ y v) (fderiv ℝ φ y w) := by
  have hR' : DifferentiableAt ℝ (curvature Γ') (φ y) :=
    (contDiffAt_curvature (m := 1) (by norm_num) hΓ').differentiableAt one_ne_zero
  have hc := hR'.hasFDerivAt.comp y (hφ.differentiableAt two_ne_zero).hasFDerivAt
  have hev : ∀ᶠ z in 𝓝 y, ∀ a b c, fderiv ℝ φ z (curvature Γ z a b c) =
      curvature Γ' (φ z) (fderiv ℝ φ z a) (fderiv ℝ φ z b) (fderiv ℝ φ z c) := by
    filter_upwards [hφ.eventually (by simp), hΓ.eventually (by simp), hφ.continuousAt.eventually (hΓ'.eventually (by simp)),
      h.eventually_nhds] with z h1 h2 h3 h4 a b c
    exact curvature_pullback h1 (h2.of_le (by norm_num)) (h3.of_le (by norm_num)) h4 a b c
  have key := covDeriv_intertwine (M := fderiv ℝ φ) (T := curvature Γ) (T' := fun z ↦ curvature Γ' (φ z)) (x := x) (W := Γ y x)
    (γ := Γ' (φ y) (fderiv ℝ φ y x)) ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((contDiffAt_curvature (m := 1) (by norm_num) hΓ).differentiableAt one_ne_zero) hc.differentiableAt hev
    (fun v ↦ (h.self_of_nhds x v).symm) u v w
  refine key.trans ?_
  have e : fderiv ℝ (fun z ↦ curvature Γ' (φ z)) y = fderiv ℝ (curvature Γ') (φ y) ∘L fderiv ℝ φ y := hc.fderiv
  rw [e]
  rfl

namespace Metric

/-! ### The definitions -/

/-- `∇R` of the metric in the chart `e`, at the point `y` of `e.target`. -/
def covCurvatureIn (g : Metric E N) (e : OpenPartialHomeomorph N E) (y : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  covCurvature (g.christoffelIn e) y

/-- **The covariant derivative of the Riemann tensor**, `(u, a, b, c) ↦ (∇_u R)(a, b)c` on `T_x M`. It is computed in the preferred chart at `x`;
`dchart_covRiemann` gives it in any chart. -/
def covRiemann (g : Metric E N) (x : N) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ]
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  g.covCurvatureIn (chartAt E x) (chartAt E x x)

/-- **The covariant derivative of the Ricci tensor**, `(∇_u Ric)(v, w) = tr (x ↦ (∇_u R)(x, v)w)`; `covRicci_eq_covDerivForm` is the usual
formula. -/
def covRicci (g : Metric E N) (x : N) (u : TangentSpace 𝓘(ℝ, E) x) :
    TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
  ricciTrace (E := E) (g.covRiemann x u)

variable {gN : Metric E N} {gM : Metric E' M} {f : N → M} {W : Opens N}
  {e : OpenPartialHomeomorph N E} {e' : OpenPartialHomeomorph M E'}

/-! ### Naturality, and independence of the chart -/

namespace IsIsometricOn

variable [gN.IsStrong] [gM.IsStrong] [IsManifold 𝓘(ℝ, E) 4 N] [IsManifold 𝓘(ℝ, E') 4 M]

/-- **`∇R` in charts is natural** under the isometric maps of class C² with `df` onto. -/
theorem covCurvatureIn_eq (h : gN.IsIsometricOn gM 2 W f) (hgN : gN.IsCkMetric 3) (hgM : gM.IsCkMetric 3)
    (hs : ∀ x ∈ W, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 4 N) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 4 M) {y : E}
    (hy : y ∈ e.target) (hW : e.symm y ∈ W) (hy' : f (e.symm y) ∈ e'.source) (x u v w : E) :
    fderiv ℝ (fun z ↦ e' (f (e.symm z))) y (gN.covCurvatureIn e y x u v w) =
      gM.covCurvatureIn e' (e' (f (e.symm y))) (fderiv ℝ (fun z ↦ e' (f (e.symm z))) y x) (fderiv ℝ (fun z ↦ e' (f (e.symm z))) y u)
        (fderiv ℝ (fun z ↦ e' (f (e.symm z))) y v) (fderiv ℝ (fun z ↦ e' (f (e.symm z))) y w) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (n := 4) (by norm_num)
  haveI : IsManifold 𝓘(ℝ, E') 2 M := .of_le (n := 4) (by norm_num)
  have he2 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 N := IsManifold.maximalAtlas_subset_of_le (by norm_num) he
  have he2' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 2 M := IsManifold.maximalAtlas_subset_of_le (by norm_num) he'
  have hΓ : ContDiffAt ℝ 2 (gN.christoffelIn e) y :=
    (contDiffOn_christoffelIn (n := 3) (k := 4) (by norm_num) (by norm_num) hgN he).contDiffAt (e.open_target.mem_nhds hy)
  have hΓ' : ContDiffAt ℝ 2 (gM.christoffelIn e') (e' (f (e.symm y))) :=
    (contDiffOn_christoffelIn (n := 3) (k := 4) (by norm_num) (by norm_num) hgM he').contDiffAt
      (e'.open_target.mem_nhds (e'.map_source hy'))
  refine covCurvature_pullback (φ := fun z ↦ e' (f (e.symm z)))
    (contDiffAt_read_in_charts he2 he2' hy hy' (h.contMDiffAt hW)) hΓ hΓ' ?_ x u v w
  have hc := e.continuousAt_symm hy
  filter_upwards [e.open_target.mem_nhds hy, hc.preimage_mem_nhds (W.isOpen.mem_nhds hW),
    hc.preimage_mem_nhds ((h.mdifferentiableAt two_ne_zero hW).continuousAt.preimage_mem_nhds
      (e'.open_source.mem_nhds hy'))] with z hz1 hz2 hz3 a b
  exact h.christoffelIn_eq (hgN.of_le (by norm_num)) (hgM.of_le (by norm_num)) he2 he2' hz1 hz2 hz3 (hs _ hz2) a b

/-- `∇R` at `x` and `∇R` in any chart at `f x`, for an isometric map `f`. -/
theorem dchart_mfderiv_covRiemann (h : gN.IsIsometricOn gM 2 W f) (hgN : gN.IsCkMetric 3) (hgM : gM.IsCkMetric 3)
    (hs : ∀ x ∈ W, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x))
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 4 M) {x : N} (hx : x ∈ W) (hx' : f x ∈ e'.source)
    (t u v w : TangentSpace 𝓘(ℝ, E) x) :
    dchart e' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (gN.covRiemann x t u v w)) =
      gM.covCurvatureIn e' (e' (f x)) (dchart e' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x t))
        (dchart e' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u))
        (dchart e' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v)) (dchart e' (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w)) := by
  have hc := mem_chart_source E x
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 4 N := IsManifold.chart_mem_maximalAtlas x
  have he1 : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N := IsManifold.chart_mem_maximalAtlas x
  have he1' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M := IsManifold.maximalAtlas_subset_of_le (by norm_num) he'
  have hsx : (chartAt E x).symm (chartAt E x x) = x := (chartAt E x).left_inv hc
  have h1 : dsymm (chartAt E x) (chartAt E x x) = .id ℝ E := by
    have := dsymm_comp_dchart he1 hc
    rwa [dchart_chartAt, comp_id] at this
  have h2 := h.covCurvatureIn_eq hgN hgM hs he he' ((chartAt E x).map_source hc) (by rwa [hsx]) (by rwa [hsx]) t u v w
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

/-- **`∇R` is natural**: `df((∇_t R)(u, v)w) = (∇_{df t} R)(df u, df v)(df w)` for `f` of class C², isometric on the open set `W`, with `df` onto there. -/
theorem mfderiv_covRiemann (h : gN.IsIsometricOn gM 2 W f) (hgN : gN.IsCkMetric 3) (hgM : gM.IsCkMetric 3)
    (hs : ∀ x ∈ W, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)) {x : N} (hx : x ∈ W)
    (t u v w : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (gN.covRiemann x t u v w) = gM.covRiemann (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x t)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) := by
  have h1 := h.dchart_mfderiv_covRiemann hgN hgM hs (IsManifold.chart_mem_maximalAtlas (f x)) hx (mem_chart_source E' (f x)) t u v w
  rw [dchart_chartAt] at h1
  exact h1

end IsIsometricOn

variable {g : Metric E N} {x : N}

section Chart

variable [g.IsStrong] [IsManifold 𝓘(ℝ, E) 4 N]

/-- **`∇R` does not depend on the chart**: in every chart `e` of the C⁴ atlas it is `∇R` computed in `e`. -/
theorem dchart_covRiemann (hg : g.IsCkMetric 3) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 4 N) (hx : x ∈ e.source)
    (t u v w : TangentSpace 𝓘(ℝ, E) x) : dchart e x (g.covRiemann x t u v w) =
      g.covCurvatureIn e (e x) (dchart e x t) (dchart e x u) (dchart e x v) (dchart e x w) := by
  have hid : ∀ (z : N) (a : TangentSpace 𝓘(ℝ, E) z), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : N → N) z a = a := fun z a ↦ by
    rw [mfderiv_id]; rfl
  have h : g.IsIsometricOn g 2 ⊤ id := ⟨contMDiff_id.contMDiffOn, fun z _ v w ↦ by rw [hid, hid]; rfl⟩
  have h1 := h.dchart_mfderiv_covRiemann hg hg (fun z _ a ↦ ⟨a, hid z a⟩) he (x := x) trivial hx t u v w
  rw [hid, hid, hid, hid, hid] at h1
  exact h1

/-- The data of the metric in a chart of the C⁴ atlas, as the theorems of `SecondBianchi.Tensor`, `SecondBianchi.Contraction` and
`SecondBianchi.Frame` take them. -/
theorem coordIn_chart_data (hg : g.IsCkMetric 3) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 4 N) {y : E} (hy : y ∈ e.target) :
    ContDiffAt ℝ 3 (g.coordIn e) y ∧ (∀ᶠ z in 𝓝 y, ∀ v w, g.coordIn e z v w = g.coordIn e z w v) ∧
      ∀ᶠ z in 𝓝 y, (g.coordIn e z).IsInvertible :=
  ⟨hg.contDiffAt_coordIn (k := 4) (by norm_num) he hy, .of_forall fun z ↦ g.coordIn_symm e z, by
    filter_upwards [e.open_target.mem_nhds hy] with z hz using
      g.isInvertible_coordIn (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hz⟩

/-- In a chart, the Ricci contraction of a Ricci-flat metric vanishes on the target. -/
theorem ricciTrace_eq_zero_of_isRicciFlat (h : IsRicciFlat N g) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 4 N) {y : E}
    (hy : y ∈ e.target) : ricciTrace (curvature (christoffel (g.coordIn e)) y) = 0 := by
  haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le (n := 4) (by norm_num)
  have he3 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 N := IsManifold.maximalAtlas_subset_of_le (by norm_num) he
  have hx := e.map_target hy
  have hs := (isInvertible_dchart (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hx).surjective
  ext v' w'
  obtain ⟨v, rfl⟩ := hs v'
  obtain ⟨w, rfl⟩ := hs w'
  have h1 := ricci_eq_curvatureIn h.isCkMetric he3 hx v w
  rw [h.ricci_eq_zero, e.right_inv hy] at h1
  exact h1.symm

end Chart

/-! ### The identities on the manifold -/

section Identities

variable [IsManifold 𝓘(ℝ, E) 3 N] in
/-- **The pair symmetry of the Riemann tensor**: `g(R(a, b)c, d) = g(R(c, d)a, b)`, for a metric of class C². -/
theorem riemann_pair_symm [g.IsStrong] (hg : g.IsCkMetric 2) (a b c d : TangentSpace 𝓘(ℝ, E) x) :
    g.val x (g.riemann x a b c) d = g.val x (g.riemann x c d a) b :=
  pair_symm_of_symmetries (E := E) (β := g.form x) (R := g.riemann x) (g.symm x) riemann_antisymm (riemann_bianchi hg) (riemann_skew hg) a b c d

variable [IsManifold 𝓘(ℝ, E) 4 N]

section Strong

variable [g.IsStrong]

private theorem christoffelIn_data (hg : g.IsCkMetric 3) (x : N) : ContDiffAt ℝ 2 (g.christoffelIn (chartAt E x)) (chartAt E x x) ∧
    ∀ᶠ z in 𝓝 (chartAt E x x), ∀ v w, g.christoffelIn (chartAt E x) z v w = g.christoffelIn (chartAt E x) z w v := by
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (n := 4) (by norm_num)
  have ht := (chartAt E x).open_target.mem_nhds (mem_chart_target E x)
  refine ⟨(contDiffOn_christoffelIn (n := 3) (k := 4) (by norm_num) (by norm_num) hg (IsManifold.chart_mem_maximalAtlas x)).contDiffAt ht, ?_⟩
  filter_upwards [ht] with z hz a b
  exact christoffelIn_symm (hg.of_le (by norm_num)) (IsManifold.chart_mem_maximalAtlas x) hz a b

/-- **The second Bianchi identity** for a metric of class C³ on a manifold of class C⁴:
`(∇_a R)(b, c)w + (∇_b R)(c, a)w + (∇_c R)(a, b)w = 0`. -/
theorem covRiemann_second_bianchi (hg : g.IsCkMetric 3) (a b c w : TangentSpace 𝓘(ℝ, E) x) :
    g.covRiemann x a b c w + g.covRiemann x b c a w + g.covRiemann x c a b w = 0 :=
  covCurvature_second_bianchi (E := E) (christoffelIn_data hg x).1 (christoffelIn_data hg x).2.self_of_nhds a b c w

theorem covRiemann_antisymm (hg : g.IsCkMetric 3) (u a b c : TangentSpace 𝓘(ℝ, E) x) :
    g.covRiemann x u a b c = -g.covRiemann x u b a c :=
  covCurvature_antisymm (E := E) (christoffelIn_data hg x).1 u a b c

omit [IsManifold 𝓘(ℝ, E) 4 N] in
private theorem coordIn_chartAt_eq_form (g : Metric E N) (x : N) : g.coordIn (chartAt E x) (chartAt E x x) = g.form x := by
  ext a b
  have h2 := g.val_eq_coordIn (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source E x) a b
  have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x : E →L[ℝ] E) = .id ℝ E := dchart_chartAt x
  exact ((congrArg (fun L : E →L[ℝ] E ↦ g.coordIn (chartAt E x) (chartAt E x x) (L a) (L b)) h3).symm).trans h2.symm

/-- **The pair symmetry of `∇R`.** -/
theorem covRiemann_pair_symm (hg : g.IsCkMetric 3) (u a b c d : TangentSpace 𝓘(ℝ, E) x) :
    g.val x (g.covRiemann x u a b c) d = g.val x (g.covRiemann x u c d a) b := by
  obtain ⟨h1, h2, h3⟩ := coordIn_chart_data hg (IsManifold.chart_mem_maximalAtlas x) (mem_chart_target E x)
  haveI : CompleteSpace E := IsStrong.completeSpace_of_mem g (mem_chart_target E x)
  have h := covCurvature_pair_symm h1 h2 h3 u a b c d
  rw [coordIn_chartAt_eq_form] at h
  exact h

end Strong

variable [FiniteDimensional ℝ E]

/-- `∇Ric` by the usual formula, in any chart: `(∇_u Ric)(v, w) = D_u Ric(v, w) - Ric(Γ(u, v), w) - Ric(v, Γ(u, w))`. -/
theorem covRicci_eq_covDerivForm (hg : g.IsCkMetric 3) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 4 N) (hx : x ∈ e.source)
    (u v w : TangentSpace 𝓘(ℝ, E) x) : g.covRicci x u v w =
      covDerivForm (g.christoffelIn e) (ricciForm (g.christoffelIn e)) (e x) (dchart e x u) (dchart e x v) (dchart e x w) := by
  haveI : g.IsStrong := isStrong_of_finiteDimensional g
  have hΓ : ContDiffAt ℝ 2 (g.christoffelIn e) (e x) :=
    (contDiffOn_christoffelIn (n := 3) (k := 4) (by norm_num) (by norm_num) hg he).contDiffAt (e.open_target.mem_nhds (e.map_source hx))
  rw [covDerivForm_ricciForm ((contDiffAt_curvature (m := 1) (by norm_num) hΓ).differentiableAt one_ne_zero)]
  exact (ricciTrace_pullback (isInvertible_dchart (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hx).bijective
    (dchart_covRiemann hg he hx u) v w).symm

/-- **The divergence of the Riemann tensor on its first pair**, `c ↦ g^{ik} (∇_{e_i} R)(e_k, j)c`. -/
def divRiemann (g : Metric E N) (x : N) (j : TangentSpace 𝓘(ℝ, E) x) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  metricTrace (E := E) (Z := E →L[ℝ] E) (g.form x) (fixThird (E := E) (g.covRiemann x) j)

omit [IsManifold 𝓘(ℝ, E) 4 N] in
theorem divRiemann_eq_divCurvature (g : Metric E N) (x : N) (j : TangentSpace 𝓘(ℝ, E) x) :
    g.divRiemann x j = divCurvature (g.coordIn (chartAt E x)) (chartAt E x x) j := by
  rw [divCurvature, coordIn_chartAt_eq_form]; rfl

/-- **The contracted second Bianchi identity**: `g(g^{ik} (∇_{e_i} R)(e_k, j)c, d) = (∇_d Ric)(c, j) - (∇_c Ric)(d, j)`, for every metric of class C³. -/
theorem divRiemann_eq (hg : g.IsCkMetric 3) (j c d : TangentSpace 𝓘(ℝ, E) x) :
    g.val x (g.divRiemann x j c) d = g.covRicci x d c j - g.covRicci x c d j := by
  haveI : g.IsStrong := isStrong_of_finiteDimensional g
  obtain ⟨h1, h2, h3⟩ := coordIn_chart_data hg (IsManifold.chart_mem_maximalAtlas x) (mem_chart_target E x)
  have h := divCurvature_eq h1 h2 h3 j c d
  have h4 := covRicci_eq_covDerivForm hg (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source E x)
  rw [dchart_chartAt] at h4
  rw [coordIn_chartAt_eq_form, ← divRiemann_eq_divCurvature] at h
  exact h.trans (congrArg₂ (· - ·) (h4 d c j).symm (h4 c d j).symm)

/-- `∇Ric = 0` for a Ricci-flat metric of class C³. -/
theorem covRicci_eq_zero_of_isRicciFlat (hg : g.IsCkMetric 3) (h : IsRicciFlat N g) (u : TangentSpace 𝓘(ℝ, E) x) : g.covRicci x u = 0 := by
  haveI : g.IsStrong := isStrong_of_finiteDimensional g
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 4 N := IsManifold.chart_mem_maximalAtlas x
  have h0 : ricciForm (g.christoffelIn (chartAt E x)) =ᶠ[𝓝 (chartAt E x x)] fun _ ↦ 0 := by
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    ext v w
    exact congrArg (fun T : E →ₗ[ℝ] E →ₗ[ℝ] ℝ ↦ T v w) (ricciTrace_eq_zero_of_isRicciFlat h he hz)
  refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  rw [covRicci_eq_covDerivForm hg he (mem_chart_source E x), covDerivForm_congr h0, covDerivForm_apply]
  simp

/-- **For a Ricci-flat metric of class C³ the divergence of the Riemann tensor on its first pair vanishes.** -/
theorem divRiemann_eq_zero_of_isRicciFlat (hg : g.IsCkMetric 3) (h : IsRicciFlat N g) (j : TangentSpace 𝓘(ℝ, E) x) : g.divRiemann x j = 0 := by
  haveI : g.IsStrong := isStrong_of_finiteDimensional g
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 4 N := IsManifold.chart_mem_maximalAtlas x
  obtain ⟨h1, h2, h3⟩ := coordIn_chart_data hg he (mem_chart_target E x)
  rw [divRiemann_eq_divCurvature]
  refine divCurvature_eq_zero h1 h2 h3 ?_ j
  filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz using ricciTrace_eq_zero_of_isRicciFlat h he hz

end Identities

end Metric

end Lorentz
