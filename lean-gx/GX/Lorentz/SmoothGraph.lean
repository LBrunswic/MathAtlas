import GX.Lorentz.GraphReplace
import GX.Lorentz.RadialGraph
import GX.Lorentz.StaticParticleCauchy

/-!
# BBS § 6 and § 7, tools: `C^∞` space-like surfaces of a singular κ-spacetime, `C^∞` graphs of slope `< 1`, the `C^∞` maximum and the caps

Target `T-bbs-s6-cauchy-smooth` (`roadmap/roadmap.toml`, paper `bbs`), the general part;
`GX/Lorentz/CauchySmoothing.lean` uses it for the remark of `colI_v1.tex` l.2469–2474. No ledger label is
marked. **0 `sorry`**, standard axioms only.

> … whose intersection with the regular part […] is a smooth embedded space-like surface. (l.2368–2369)

The definition of record reads « smooth » `C¹` (`GX.SingularChartStructure.IsSpacelikeC1`, DEC-257 (d)). Here
is the same clause with `C^∞`.

## Main declarations

* **`GX.SmoothGraph.IsSpacelikeSmooth A T`** (every κ): at each point of `T`, in every chart of the
  structure, `T` is locally the image of a `C^∞` topological embedding of an open set of `ℝ²`, with space-like
  tangent planes. `IsSmoothSpacelikeSurface A S`: closed, edgeless, locally acausal, and this on `S` off the
  singular lines; `isSmoothSpacelikeSurface_iff`: a space-like surface of record, `C^∞` off the lines.
* **It does not depend on the chart**: `isSpacelikeSmooth_of_exists_chart`, one chart at each point is
  enough. The chart changes are linear maps of `ℝ⁴`, elements of `G_κ` (`SmoothAtIn.image`, which gives also
  `isSpacelikeSmooth_image`, for the isomorphisms). `IsSpacelikeSmooth.of_local`: it is local.
* **`isSpacelikeSmooth_iff_graph`** (κ = −1): the same as « near each point, in an isometry onto an open set of
  `ũAdS₃`, the graph `θ = u(y)` of a `C^∞` function with space-like tangent planes ».
  `isSpacelikeSmooth_adsSlice`: the slices `θ = c`.
* `HasSmoothSlope A e ν w₀ g y`: `g` is `C^∞` of slope `< 1` near `y`, in a sector of a static chart.
  `HasSmoothSlope.read`: in every sector that contains the point, so that it does not depend on the sector;
  `hasSmoothSlope_of_graph`: the function of a `C^∞` space-like graph; `HasSmoothSlope.hasSlopeLT`.
* `smoothPos`, `smax`, `smin`: the `C^∞` positive part, maximum and minimum, with the bounds of
  `GX.RadialGraph.softPos`, `cmax`, `cmin`; `HasSmoothSlope.smax`, `.smin`, `.smax_of_lt`.
* `hasSmoothSlope_radial`, `hasSmoothSlope_radial_singular`: `G ∘ d(·, b)`, `G` constant near `0`, `|G′| < 1`;
  `exists_cap`: such a cap over a strict function, at any point of a compact set.
* `SmoothClausesAt A S z`: the clauses of a smooth space-like surface at one point;
  `smoothClausesAt_of_hasSmoothSlope`, `isSmoothSpacelikeSurface_of_clausesAt`.

## Hypothesis checklist

| the target | here |
|---|---|
| « embedded » | ✓ a topological embedding of an open `D ⊆ ℝ²`, with injective differential (it is definite) |
| « space-like » | ✓ the form of the model is positive definite on the tangent planes |
| « smooth » | ✓ `ContDiffOn ℝ ∞` |
| the regular part | ✓ `S ∩ A.singᶜ`; nothing on the tangent planes at the singular lines |

## SCOPE (disclosed)

* **(a) Copies.** The proofs of `exists_graph_of_isSpacelikeSmooth`, `isSpacelikeSmooth_graph`, the sector
  graphs, `of_local`, `image`, `read`, and of the bounds of `smax` are those of the strict `C¹` statements
  with the order changed. One step differs: `C^∞` at a point does not give `C^∞` near it, so the inverse
  function theorem is applied at every parameter.
* **(b) Not here**: a `C^∞` form of the cap profile of `GX.RadialGraph.exists_capProfile` (a level of the
  distance to a point of `ũAdS₃`, then a constant). At its centre `G` is not constant near `0`, which
  `hasSmoothSlope_radial` asks.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped ContDiff
open GX.SingularChartStructure GX.SlicePush GX.RadialGraph GX.AdSCover GX.GraphReplace

namespace GX.SmoothGraph

/-- `ℝ²`, the gnomonic coordinate plane of the hemisphere. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

theorem infty_ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp

/-! ## 1. `C^∞` space-like surfaces of the regular part -/

section Smooth

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : SingularKStructure κ M} {B : SingularKStructure κ N}

/-- **`T` is, near `x`, a `C^∞` embedded space-like surface, read in the chart `e`**: a neighbourhood
`V ⊆ e.source` of `x`, an open `D ⊆ ℝ²` and a map `f : ℝ² → ℝ⁴`, `C^∞` on `D`, a topological embedding on
`D`, with `f(D) = e(T ∩ V)`, whose differential is positive definite for the form of the model. -/
def SmoothAtIn (T : Set M) (e : OpenPartialHomeomorph M (kModel κ 2)) (x : M) : Prop :=
  ∃ V ∈ 𝓝 x, V ⊆ e.source ∧
    ∃ D : Set 𝔼, IsOpen D ∧ ∃ f : 𝔼 → KAmb 2,
      ContDiffOn ℝ ∞ f D ∧ Topology.IsEmbedding (D.restrict f) ∧
        f '' D = (fun y => ((e y : kModel κ 2) : KAmb 2)) '' (T ∩ V) ∧
        ∀ u ∈ D, ∀ v : 𝔼, v ≠ 0 → 0 < kMetric κ (fderiv ℝ f u v)

/-- **A `C^∞` embedded space-like surface of the regular part**: `SmoothAtIn` at each point of `T`, in every
chart of the structure there. It is `GX.SingularChartStructure.IsSpacelikeC1` with `C^∞` in the place of
`C¹`. One chart is enough: `isSpacelikeSmooth_of_exists_chart`. -/
def IsSpacelikeSmooth (A : SingularKStructure κ M) (T : Set M) : Prop :=
  ∀ x ∈ T, ∀ e ∈ A.atlas, x ∈ e.source → SmoothAtIn T e x

/-- **`C^∞` implies `C¹`**, the clause of record. -/
theorem IsSpacelikeSmooth.isSpacelikeC1 {T : Set M} (h : IsSpacelikeSmooth A T) : A.IsSpacelikeC1 T :=
  fun x hx e he hxe => by
    obtain ⟨V, hV, hVe, D, hD, f, hf, h1⟩ := h x hx e he hxe
    exact ⟨V, hV, hVe, D, hD, f, hf.of_le (by simp), h1⟩

/-- **A smooth space-like surface**: closed, edgeless, locally acausal (the clauses of record, l.2368), and
off the singular lines a `C^∞` embedded space-like surface. -/
def IsSmoothSpacelikeSurface (A : SingularKStructure κ M) (S : Set M) : Prop :=
  IsClosed S ∧ A.IsEdgeless S ∧ A.IsLocallyAcausal S ∧ IsSpacelikeSmooth A (S ∩ A.singᶜ)

/-- **It is a space-like surface of record, `C^∞` off the lines**, and nothing else. -/
theorem isSmoothSpacelikeSurface_iff {S : Set M} :
    IsSmoothSpacelikeSurface A S ↔ A.IsSpacelikeSurface S ∧ IsSpacelikeSmooth A (S ∩ A.singᶜ) :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.isSpacelikeC1⟩, h.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩⟩

/-- **The smooth space-like clause is local.** -/
theorem IsSpacelikeSmooth.of_local {S : Set M}
    (h : ∀ x ∈ S, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ S' : Set M, IsSpacelikeSmooth A S' ∧
      S ∩ O ⊆ S' ∧ S' ∩ O ⊆ S) : IsSpacelikeSmooth A S := by
  intro x hx e he hxe
  obtain ⟨O, hO, hxO, S', hS', h1, h2⟩ := h x hx
  obtain ⟨V, hV, hVe, D, hDo, f, hf, hemb, himg, hpos⟩ := hS' x (h1 ⟨hx, hxO⟩) e he hxe
  have hOe : IsOpen (e '' (e.source ∩ O)) := e.isOpen_image_source_inter hO
  obtain ⟨Ot, hOt, hOteq⟩ := isOpen_induced_iff.1 hOe
  have hfmem : ∀ u ∈ D, ∃ y ∈ S' ∩ V, (e y : KAmb 2) = f u := fun u hu => by
    have : f u ∈ f '' D := ⟨u, hu, rfl⟩
    rw [himg] at this
    obtain ⟨y, hy, hye⟩ := this
    exact ⟨y, hy, hye⟩
  have hOt_iff : ∀ y ∈ e.source, ((e y : KAmb 2) ∈ Ot ↔ y ∈ O) := fun y hy => by
    constructor
    · intro hyO
      have : e y ∈ Subtype.val ⁻¹' Ot := hyO
      rw [hOteq] at this
      obtain ⟨y₀, ⟨hy₀s, hy₀O⟩, hy₀e⟩ := this
      rw [e.injOn hy₀s hy hy₀e] at hy₀O
      exact hy₀O
    · intro hyO
      have : e y ∈ e '' (e.source ∩ O) := ⟨y, ⟨hy, hyO⟩, rfl⟩
      rw [← hOteq] at this
      exact this
  refine ⟨V ∩ O, inter_mem hV (hO.mem_nhds hxO), fun y hy => hVe hy.1, D ∩ f ⁻¹' Ot,
    hf.continuousOn.isOpen_inter_preimage hDo hOt, f, hf.mono inter_subset_left,
    hemb.comp (IsEmbedding.inclusion inter_subset_left), ?_, fun u hu => hpos u hu.1⟩
  ext z
  constructor
  · rintro ⟨u, ⟨huD, huO⟩, rfl⟩
    obtain ⟨y, ⟨hyS, hyV⟩, hye⟩ := hfmem u huD
    have hyO : y ∈ O := (hOt_iff y (hVe hyV)).1 (by rw [hye]; exact huO)
    exact ⟨y, ⟨h2 ⟨hyS, hyO⟩, hyV, hyO⟩, hye⟩
  · rintro ⟨y, ⟨hyS, hyV, hyO⟩, rfl⟩
    have : (e y : KAmb 2) ∈ f '' D := by
      rw [himg]; exact ⟨y, ⟨h1 ⟨hyS, hyO⟩, hyV⟩, rfl⟩
    obtain ⟨u, huD, hu⟩ := this
    refine ⟨u, ⟨huD, ?_⟩, hu⟩
    show f u ∈ Ot
    rw [hu]
    exact (hOt_iff y (hVe hyV)).2 hyO

/-- **The clause passes from one chart to any chart of an isomorphic structure**: the chart changes are
elements of `G_κ`, linear maps of `ℝ⁴`, so `C^∞`, which keep the form on the tangent vectors. -/
theorem SmoothAtIn.image {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ) {T : Set M}
    (hTU : T ⊆ ψ.source) {x : M} (hxT : x ∈ T) (hxr : x ∉ A.sing)
    {e : OpenPartialHomeomorph M (kModel κ 2)} (he : e ∈ A.atlas) (hxe : x ∈ e.source)
    (h : SmoothAtIn T e x) {e' : OpenPartialHomeomorph N (kModel κ 2)} (he' : e' ∈ B.atlas)
    (hxe' : ψ x ∈ e'.source) : SmoothAtIn (ψ '' T) e' (ψ x) := by
  have hxs := hTU hxT
  obtain ⟨g, hg⟩ := hψ.2 x hxs hxr e he hxe e' he' hxe'
  obtain ⟨V, hV, hVe, D, hDo, f, hf, hemb, himg, hpos⟩ := h
  have hW : {y | e' (ψ y) = g • e y} ∩ (ψ.source ∩ ψ ⁻¹' e'.source) ∈ 𝓝 x :=
    inter_mem hg ((ψ.continuousAt hxs).preimage_mem_nhds
      (e'.open_source.mem_nhds hxe') |> inter_mem (ψ.open_source.mem_nhds hxs))
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 hW
  have hO : IsOpen (e '' (e.source ∩ W)) := e.isOpen_image_source_inter hWo
  obtain ⟨Ot, hOt, hOteq⟩ := isOpen_induced_iff.1 hO
  set G := (g : KAmb 2 ≃ₗ[ℝ] KAmb 2).toContinuousLinearEquiv
  set D₁ := D ∩ f ⁻¹' Ot
  have hD₁ : IsOpen D₁ := hf.continuousOn.isOpen_inter_preimage hDo hOt
  have hfmem : ∀ u ∈ D, ∃ y ∈ T ∩ V, (e y : KAmb 2) = f u := fun u hu => by
    have : f u ∈ f '' D := ⟨u, hu, rfl⟩
    rw [himg] at this
    obtain ⟨y, hy, hye⟩ := this
    exact ⟨y, hy, hye⟩
  have hmod : ∀ u ∈ D, f u ∈ kModel κ 2 := fun u hu => by
    obtain ⟨y, -, hye⟩ := hfmem u hu
    rw [← hye]; exact (e y).2
  -- reading `f u ∈ Ot` back in `M`
  have hOt_iff : ∀ y ∈ e.source, ((e y : KAmb 2) ∈ Ot ↔ y ∈ W) := fun y hy => by
    constructor
    · intro hyO
      have : e y ∈ Subtype.val ⁻¹' Ot := hyO
      rw [hOteq] at this
      obtain ⟨y₀, ⟨hy₀s, hy₀W⟩, hy₀e⟩ := this
      rw [e.injOn hy₀s hy hy₀e] at hy₀W
      exact hy₀W
    · intro hyW
      have : e y ∈ e '' (e.source ∩ W) := ⟨y, ⟨hy, hyW⟩, rfl⟩
      rw [← hOteq] at this
      exact this
  have hgval : ∀ y ∈ W, (e' (ψ y) : KAmb 2) = G (e y : KAmb 2) := fun y hy => by
    rw [(hWsub hy).1]; rfl
  refine ⟨ψ '' (V ∩ W), ψ.image_mem_nhds hxs (inter_mem hV (hWo.mem_nhds hxW)), ?_, D₁, hD₁,
    fun u => G (f u), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hWsub hy.2).2.2
  · exact G.contDiff.comp_contDiffOn (hf.mono inter_subset_left)
  · exact G.toHomeomorph.isEmbedding.comp (hemb.comp (IsEmbedding.inclusion inter_subset_left))
  · ext z
    constructor
    · rintro ⟨u, ⟨huD, huO⟩, rfl⟩
      obtain ⟨y, ⟨hyT, hyV⟩, hye⟩ := hfmem u huD
      have hyW : y ∈ W := (hOt_iff y (hVe hyV)).1 (by rw [hye]; exact huO)
      refine ⟨ψ y, ⟨⟨y, hyT, rfl⟩, ⟨y, ⟨hyV, hyW⟩, rfl⟩⟩, ?_⟩
      show (e' (ψ y) : KAmb 2) = G (f u)
      rw [hgval y hyW, hye]
    · rintro ⟨_, ⟨⟨t, htT, rfl⟩, ⟨y, ⟨hyV, hyW⟩, hyt⟩⟩, rfl⟩
      have : y = t := ψ.injOn (hWsub hyW).2.1 (hTU htT) hyt
      subst this
      have : (e y : KAmb 2) ∈ (fun y => ((e y : kModel κ 2) : KAmb 2)) '' (T ∩ V) :=
        ⟨y, ⟨htT, hyV⟩, rfl⟩
      rw [← himg] at this
      obtain ⟨u, huD, hu⟩ := this
      refine ⟨u, ⟨huD, ?_⟩, ?_⟩
      · show f u ∈ Ot
        rw [hu]; exact (hOt_iff y (hVe hyV)).2 hyW
      · show G (f u) = (e' (ψ y) : KAmb 2)
        rw [hgval y hyW, hu]
  · intro u hu v hv
    have hdf : DifferentiableAt ℝ f u :=
      (hf.differentiableOn infty_ne).differentiableAt (hDo.mem_nhds hu.1)
    have hd : HasFDerivAt (fun u => G (f u)) ((G : KAmb 2 →L[ℝ] KAmb 2).comp (fderiv ℝ f u)) u :=
      (G : KAmb 2 →L[ℝ] KAmb 2).hasFDerivAt.comp u hdf.hasFDerivAt
    rw [hd.fderiv]
    have htan := kPolar_fderiv_eq_zero hDo (hf.differentiableOn infty_ne) hmod hu.1 v
    have := g.2.2.1 (f u) (hmod u hu.1) _ htan
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    show 0 < kMetric κ ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (fderiv ℝ f u v))
    rw [this]
    exact hpos u hu.1 v hv

theorem isSpacelikeSmooth_image {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ) {T : Set M}
    (hTU : T ⊆ ψ.source) (hTreg : T ⊆ A.singᶜ) (h : IsSpacelikeSmooth A T) :
    IsSpacelikeSmooth B (ψ '' T) := by
  rintro _ ⟨x, hxT, rfl⟩ e' he' hxe'
  obtain ⟨e, he, hxe⟩ := A.exists_chart (hTreg hxT)
  exact (h x hxT e he hxe).image hψ hTU hxT (hTreg hxT) he hxe he' hxe'

/-- **The notion does not depend on the chart**: it is enough to have the clause in one chart at each
point. -/
theorem isSpacelikeSmooth_of_exists_chart {T : Set M} (hT : T ⊆ A.singᶜ)
    (h : ∀ x ∈ T, ∃ e ∈ A.atlas, x ∈ e.source ∧ SmoothAtIn T e x) : IsSpacelikeSmooth A T := by
  intro x hx e' he' hxe'
  obtain ⟨e, he, hxe, hs⟩ := h x hx
  have := hs.image (B := A) A.isIso_refl (subset_univ T) hx (hT hx) he hxe he' hxe'
  rwa [show (OpenPartialHomeomorph.refl M : M → M) '' T = T from image_id T] at this

end Smooth

/-! ## 2. In `ũAdS₃`: the graphs of the `C^∞` functions of slope `< 1`, and conversely -/

section Ads

theorem contDiffAt_graphMap_infty {u : 𝔼 → ℝ} {y : 𝔼} (hu : ContDiffAt ℝ ∞ u y) :
    ContDiffAt ℝ ∞ (graphMap u) y := by
  have hr : ContDiff ℝ ∞ (adsRad (d := 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity
  show ContDiffAt ℝ ∞ (fun y => (adsRad y * Real.cos (u y), (adsRad y * Real.sin (u y), y))) y
  exact (hr.contDiffAt.mul hu.cos).prodMk ((hr.contDiffAt.mul hu.sin).prodMk contDiffAt_id)

theorem contDiffAt_angleNear_infty {θ₀ : ℝ} {w : AdSCover 2} (hw : |w.angle - θ₀| < Real.pi / 2) :
    ContDiffAt ℝ ∞ (angleNear θ₀) (adsCoverMap w) := by
  have h1 : ContDiff ℝ ∞ fun q : KAmb 2 => q.1 := contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : KAmb 2 => q.2.1 := contDiff_fst.comp contDiff_snd
  refine contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp _
    (((contDiff_const.mul h2).sub (contDiff_const.mul h1)).contDiffAt.div
      ((contDiff_const.mul h1).add (contDiff_const.mul h2)).contDiffAt ?_))
  rw [angleNear_den]
  exact (mul_pos (adsRad_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hw))).ne'

/-- **A `C^∞` space-like set of `ũAdS₃` is, near each of its points, the graph `θ = u(y)` of a `C^∞`
function of slope `< 1`** (`y` the gnomonic coordinate): the inverse function theorem for the `y`-part of
the parametrisation, whose differential is injective at every parameter. -/
theorem exists_graph_of_isSpacelikeSmooth {T : Set (AdSCover 2)}
    (hT : IsSpacelikeSmooth adsCoverStructure T) {z : AdSCover 2} (hz : z ∈ T) :
    ∃ (u : 𝔼 → ℝ) (N : Set 𝔼) (W : Set (AdSCover 2)), IsOpen N ∧ z.space ∈ N ∧ IsOpen W ∧ z ∈ W ∧
      (∀ y ∈ N, ContDiffAt ℝ ∞ u y ∧ SlopeLT y (fderiv ℝ u y)) ∧ u z.space = z.angle ∧
      ∀ w ∈ W, w.space ∈ N ∧ (w ∈ T ↔ w.angle = u w.space) := by
  -- restrict to angles within `π/2`
  set O : Set (AdSCover 2) := {w | |w.angle - z.angle| < Real.pi / 2} with hO
  have hOo : IsOpen O := isOpen_lt (continuous_angle.sub continuous_const).abs continuous_const
  have hzO : z ∈ O := by simp [hO, Real.pi_pos]
  have hTO : IsSpacelikeSmooth adsCoverStructure (T ∩ O) :=
    IsSpacelikeSmooth.of_local fun x hx => ⟨O, hOo, hx.2, T, hT, fun _ h => h.1.1, fun _ h => h⟩
  -- the chart is the covering map
  obtain ⟨h, hzh, hh⟩ := (isCoveringMap_adsCover (d := 2)).isLocalHomeomorph z
  have hhat : h ∈ adsCoverStructure.atlas := by
    show h ∈ (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2)
    rw [maximalAtlas_adsCover]
    intro x _
    refine ⟨1, Eventually.of_forall fun y => ?_⟩
    rw [one_smul, ← hh]; rfl
  obtain ⟨V, hV, hVh, D, hDo, F, hF, hemb, himg, hpos⟩ := hTO z ⟨hz, hzO⟩ h hhat hzh
  have himg' : F '' D = adsCoverMap '' (T ∩ O ∩ V) := by
    rw [himg, ← hh]; rfl
  have hmem : ∀ p ∈ D, ∃ w ∈ T ∩ O ∩ V, adsCoverMap w = F p := fun p hp => by
    have : F p ∈ F '' D := ⟨p, hp, rfl⟩
    rwa [himg'] at this
  obtain ⟨p₀, hp₀, hFp₀⟩ : adsCoverMap z ∈ F '' D := by
    rw [himg']; exact ⟨z, ⟨⟨hz, hzO⟩, mem_of_mem_nhds hV⟩, rfl⟩
  have hFat : ContDiffAt ℝ ∞ F p₀ := hF.contDiffAt (hDo.mem_nhds hp₀)
  set F' := fderiv ℝ F p₀ with hF'
  have hF'd : HasFDerivAt F F' p₀ := (hFat.differentiableAt infty_ne).hasFDerivAt
  let π : KAmb 2 →L[ℝ] 𝔼 := (ContinuousLinearMap.snd ℝ ℝ 𝔼).comp
    (ContinuousLinearMap.snd ℝ ℝ (Causal.Minkowski 2))
  have hπ : ∀ w : AdSCover 2, π (adsCoverMap w) = w.space := fun _ => rfl
  set P : 𝔼 → 𝔼 := fun p => π (F p) with hP
  have hPat : ContDiffAt ℝ ∞ P p₀ := π.contDiff.contDiffAt.comp p₀ hFat
  have hPD : ∀ p ∈ D, ContDiffAt ℝ ∞ P p := fun p hp =>
    π.contDiff.contDiffAt.comp p (hF.contDiffAt (hDo.mem_nhds hp))
  -- the differential of the `y`-part is invertible at every parameter
  have hinv : ∀ p ∈ D, ∃ P' : 𝔼 ≃L[ℝ] 𝔼, HasFDerivAt P (P' : 𝔼 →L[ℝ] 𝔼) p := by
    intro p hp
    have hinj : Function.Injective (π.comp (fderiv ℝ F p) : 𝔼 →ₗ[ℝ] 𝔼) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      by_contra hv0
      have h1 := hpos p hp v hv0
      have h2 : (fderiv ℝ F p v).2.2 = 0 := hv
      rw [kMetric, Causal.Flat.minkQ, h2, norm_zero] at h1
      nlinarith [sq_nonneg (fderiv ℝ F p v).1, sq_nonneg (fderiv ℝ F p v).2.1]
    refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
    exact π.hasFDerivAt.comp p
      ((hF.contDiffAt (hDo.mem_nhds hp)).differentiableAt infty_ne).hasFDerivAt
  obtain ⟨P', hP'd'⟩ := hinv p₀ hp₀
  set Ψ := hPat.toOpenPartialHomeomorph P hP'd' infty_ne with hΨ
  have hΨc : ∀ p, Ψ p = P p := fun p => by rw [hΨ, hPat.toOpenPartialHomeomorph_coe]
  have hp₀Ψ : p₀ ∈ Ψ.source := hPat.mem_toOpenPartialHomeomorph_source hP'd' infty_ne
  have hPp₀ : P p₀ = z.space := by rw [hP]; simp only [hFp₀, hπ]
  have hzΨ : z.space ∈ Ψ.target := by rw [← hPp₀, ← hΨc]; exact Ψ.map_source hp₀Ψ
  have hσ₀ : Ψ.symm z.space = p₀ := by rw [← hPp₀, ← hΨc]; exact Ψ.left_inv hp₀Ψ
  have hσD : ∀ y ∈ Ψ.target, Ψ.symm y ∈ D → ContDiffAt ℝ ∞ Ψ.symm y := fun y hy hyD => by
    obtain ⟨Q, hQ⟩ := hinv _ hyD
    exact Ψ.contDiffAt_symm hy (f₀' := Q) (hQ.congr_of_eventuallyEq (Eventually.of_forall hΨc))
      ((hPD _ hyD).congr_of_eventuallyEq (Eventually.of_forall hΨc))
  have hσat : ContDiffAt ℝ ∞ Ψ.symm z.space := hσD _ hzΨ (by rw [hσ₀]; exact hp₀)
  set u : 𝔼 → ℝ := fun y => angleNear z.angle (F (Ψ.symm y)) with hu
  -- the parametrisation over `y`
  have hkey : ∀ y ∈ Ψ.target, Ψ.symm y ∈ D → F (Ψ.symm y) = graphMap u y ∧
      ∃ w ∈ T ∩ O ∩ V, w.space = y ∧ w.angle = u y := by
    intro y hy hyD
    obtain ⟨w, hw, hwF⟩ := hmem _ hyD
    have h1 : w.space = y := by
      rw [← hπ, hwF]
      show P (Ψ.symm y) = y
      rw [← hΨc, Ψ.right_inv hy]
    have h2 : w.angle = u y := by
      rw [hu]; simp only [← hwF]
      exact (angleNear_adsCoverMap hw.1.2).symm
    refine ⟨?_, w, hw, h1, h2⟩
    rw [← hwF, graphMap, ← h2, ← h1]
    rfl
  have huD : ∀ y ∈ Ψ.target, Ψ.symm y ∈ D → ContDiffAt ℝ ∞ u y := fun y hy hyD => by
    obtain ⟨w, hw, hwF⟩ := hmem _ hyD
    refine ContDiffAt.comp (g := angleNear z.angle) y
      (by rw [← hwF]; exact contDiffAt_angleNear_infty hw.1.2) ?_
    exact (hF.contDiffAt (hDo.mem_nhds hyD)).comp y (hσD y hy hyD)
  have huat : ContDiffAt ℝ ∞ u z.space := huD _ hzΨ (by rw [hσ₀]; exact hp₀)
  have hyD : ∀ᶠ y in 𝓝 z.space, y ∈ Ψ.target ∧ Ψ.symm y ∈ D := by
    have h1 : ∀ᶠ y in 𝓝 z.space, y ∈ Ψ.target := Ψ.open_target.mem_nhds hzΨ
    have h2 : ∀ᶠ y in 𝓝 z.space, Ψ.symm y ∈ D :=
      hσat.continuousAt (by rw [hσ₀]; exact hDo.mem_nhds hp₀)
    exact h1.and h2
  -- the slope at `z.space`
  have hslope : SlopeLT z.space (fderiv ℝ u z.space) := by
    have hσ' : HasFDerivAt Ψ.symm (P'.symm : 𝔼 →L[ℝ] 𝔼) z.space := by
      refine Ψ.hasFDerivAt_symm hzΨ ?_
      rw [hσ₀]
      exact hP'd'.congr_of_eventuallyEq (Eventually.of_forall hΨc)
    have h1 : HasFDerivAt (fun y => F (Ψ.symm y)) (F'.comp (P'.symm : 𝔼 →L[ℝ] 𝔼)) z.space :=
      HasFDerivAt.comp z.space (by rw [hσ₀]; exact hF'd) hσ'
    have h2 := hasFDerivAt_graphMap (huat.differentiableAt infty_ne).hasFDerivAt
    have h3 := h1.unique (h2.congr_of_eventuallyEq (hyD.mono fun y hy => (hkey y hy.1 hy.2).1))
    intro v hv
    have h4 := hpos p₀ hp₀ (P'.symm v) (by simpa using hv)
    have h5 := congrArg (fun K : 𝔼 →L[ℝ] KAmb 2 => K v) h3
    simp only [ContinuousLinearMap.comp_apply] at h5
    have h6 : F' (P'.symm v) = graphDeriv (u z.space) z.space (fderiv ℝ u z.space) v := h5
    rw [← hF', h6, kMetric_graphDeriv] at h4
    linarith
  have hgood : ∀ᶠ y in 𝓝 z.space, ContDiffAt ℝ ∞ u y ∧ SlopeLT y (fderiv ℝ u y) := by
    refine (hyD.mono fun y hy => huD y hy.1 hy.2).and ?_
    have hc : ContinuousAt (fun y => (y, fderiv ℝ u y)) z.space :=
      continuousAt_id.prodMk (huat.continuousAt_fderiv infty_ne)
    exact hc (isOpen_slopeLT.mem_nhds hslope)
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 (hyD.and hgood)
  -- the embedding: points of `F(D)` near `F p₀` have parameters in `Ψ.source`
  obtain ⟨Ot, hOt, hOteq⟩ := hemb.isInducing.isOpen_iff.1
    (Ψ.open_source.preimage (continuous_subtype_val (p := (· ∈ D))))
  have hOt' : ∀ p ∈ D, F p ∈ Ot ↔ p ∈ Ψ.source := fun p hp => by
    have := congrArg (fun s => (⟨p, hp⟩ : D) ∈ s) hOteq
    simpa using this
  refine ⟨u, N, O ∩ interior V ∩ (space ⁻¹' N ∩ adsCoverMap ⁻¹' Ot), hNo, hzN,
    (hOo.inter isOpen_interior).inter ((hNo.preimage continuous_space).inter
      (hOt.preimage continuous_adsCoverMap)),
    ⟨⟨hzO, mem_interior_iff_mem_nhds.2 hV⟩, hzN, ?_⟩, fun y hy => (hN y hy).2, ?_, ?_⟩
  · show adsCoverMap z ∈ Ot
    rw [← hFp₀]; exact (hOt' _ hp₀).2 hp₀Ψ
  · rw [hu]; simp only [hσ₀, hFp₀]
    exact angleNear_adsCoverMap hzO
  · rintro w ⟨⟨hwO, hwV⟩, hwN, hwOt⟩
    refine ⟨hwN, fun hwT => ?_, fun hw => ?_⟩
    · obtain ⟨p, hp, hpw⟩ : adsCoverMap w ∈ F '' D := by
        rw [himg']; exact ⟨w, ⟨⟨hwT, hwO⟩, interior_subset hwV⟩, rfl⟩
      have hpΨ : p ∈ Ψ.source := (hOt' p hp).1 (by rw [hpw]; exact hwOt)
      have : Ψ.symm w.space = p := by
        have e : w.space = Ψ p := by rw [hΨc, hP]; simp only [hpw, hπ]
        rw [e, Ψ.left_inv hpΨ]
      rw [hu]; simp only [this, hpw]
      exact (angleNear_adsCoverMap hwO).symm
    · obtain ⟨⟨h1, h2⟩, -⟩ := hN _ hwN
      obtain ⟨-, w', hw', hs, ha⟩ := hkey _ h1 h2
      have : w = w' := ext_iff'.2 ⟨by rw [hw, ha], hs.symm⟩
      rw [this]; exact hw'.1.1

/-- **The graph of a `C^∞` function of slope `< 1` is a `C^∞` space-like set of `ũAdS₃`.** -/
theorem isSpacelikeSmooth_graph {u : 𝔼 → ℝ} {N : Set 𝔼} (hN : IsOpen N)
    (hu : ∀ y ∈ N, ContDiffAt ℝ ∞ u y ∧ SlopeLT y (fderiv ℝ u y)) :
    IsSpacelikeSmooth adsCoverStructure {w : AdSCover 2 | w.space ∈ N ∧ w.angle = u w.space} := by
  intro x hx e he hxe
  have he' : e ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact he
  obtain ⟨g, hg⟩ := he' x hxe
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.1 (hg.and (e.open_source.mem_nhds hxe))
  have hVe : ∀ y ∈ V, (e y : KAmb 2) =
      ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap y) := by
    intro y hy
    have h1 : adsCover y = g • e y := by simpa [chartAt_self_eq] using (hVsub hy).1
    have h2 := congrArg (fun q => g⁻¹ • q) h1
    simp only [inv_smul_smul] at h2
    exact (congrArg Subtype.val h2).symm
  set L : KAmb 2 →L[ℝ] KAmb 2 := LinearMap.toContinuousLinearMap
    (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2) with hL
  set f : 𝔼 → KAmb 2 := fun y => L (graphMap u y) with hf
  have huc : ContinuousOn u N := fun y hy => (hu y hy).1.continuousAt.continuousWithinAt
  have hmk : ContinuousOn (fun y : 𝔼 => (mk (u y) y : AdSCover 2)) N :=
    continuous_mk.comp_continuousOn (huc.prodMk continuousOn_id)
  set D := N ∩ (fun y : 𝔼 => (mk (u y) y : AdSCover 2)) ⁻¹' V with hD
  have hDo : IsOpen D := hmk.isOpen_inter_preimage hN hVo
  have hfC : ContDiffOn ℝ ∞ f D := fun y hy =>
    (L.contDiff.contDiffAt.comp y (contDiffAt_graphMap_infty (hu y hy.1).1)).contDiffWithinAt
  refine ⟨V, hVo.mem_nhds hxV, fun y hy => (hVsub hy).2, D, hDo, f, hfC, ?_, ?_, ?_⟩
  · have hinv : ∀ y, ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2)) (f y) = graphMap u y := by
      intro y
      show ((g * g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (graphMap u y) = _
      rw [mul_inv_cancel]; rfl
    have hback : Continuous fun q : KAmb 2 => (((g : KAmb 2 ≃ₗ[ℝ] KAmb 2)) q).2.2 :=
      continuous_snd.comp (continuous_snd.comp
        (LinearMap.continuous_of_finiteDimensional ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) :
          KAmb 2 →ₗ[ℝ] KAmb 2)))
    refine Topology.IsEmbedding.of_comp hfC.continuousOn.restrict hback ?_
    have : (fun q : KAmb 2 => (((g : KAmb 2 ≃ₗ[ℝ] KAmb 2)) q).2.2) ∘ D.restrict f =
        Subtype.val := by
      funext y
      show (((g : KAmb 2 ≃ₗ[ℝ] KAmb 2)) (f y)).2.2 = y
      rw [hinv]; rfl
    rw [this]
    exact Topology.IsEmbedding.subtypeVal
  · ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mk (u y) y, ⟨⟨hy.1, rfl⟩, hy.2⟩, hVe _ hy.2⟩
    · rintro ⟨w, ⟨⟨hwN, hw⟩, hwV⟩, rfl⟩
      have hw' : mk (u w.space) w.space = w := by rw [← hw]; rfl
      refine ⟨w.space, ⟨hwN, by show mk (u w.space) w.space ∈ V; rw [hw']; exact hwV⟩, ?_⟩
      show L (adsCoverMap (mk (u w.space) w.space)) = (e w : KAmb 2)
      rw [hw', hVe w hwV]; rfl
  · intro y hy v hv
    obtain ⟨h1, h2⟩ := hu y hy.1
    have hd := hasFDerivAt_graphMap (h1.differentiableAt infty_ne).hasFDerivAt
    have hfd : HasFDerivAt f (L.comp (graphDeriv (u y) y (fderiv ℝ u y))) y :=
      L.hasFDerivAt.comp y hd
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
    have hmem : ∀ y' ∈ N, graphMap u y' ∈ kModel (-1) 2 := fun y' _ => adsCoverMap_mem _
    have htan := kPolar_fderiv_eq_zero hN (fun y' hy' =>
      ((contDiffAt_graphMap_infty (hu y' hy').1).differentiableAt infty_ne).differentiableWithinAt)
      hmem hy.1 v
    rw [hd.fderiv] at htan
    have := (g⁻¹).2.2.1 _ (hmem y hy.1) _ htan
    rw [show L (graphDeriv (u y) y (fderiv ℝ u y) v) = ((g⁻¹ : kGroup (-1) 2) :
      KAmb 2 ≃ₗ[ℝ] KAmb 2) (graphDeriv (u y) y (fderiv ℝ u y) v) from rfl, this,
      kMetric_graphDeriv]
    linarith [h2 v hv]

/-- **Instance**: the slices `θ = c` of `ũAdS₃` are `C^∞` space-like surfaces. -/
theorem isSpacelikeSmooth_adsSlice (c : ℝ) : IsSpacelikeSmooth adsCoverStructure (adsSlice c) := by
  have h := isSpacelikeSmooth_graph (u := fun _ => c) isOpen_univ fun y _ =>
    ⟨contDiffAt_const, by simpa using slopeLT_zero y⟩
  rwa [show {w : AdSCover 2 | w.space ∈ univ ∧ w.angle = c} = adsSlice c by
    ext w; simp [adsSlice]] at h

end Ads

/-! ## 3. In a sector chart, and in the local copies of `ũAdS₃` -/

section Sector

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **The notion in the words of the geometer.** A set `T` of regular points is a `C^∞` space-like surface if
and only if, near each of its points, in some isometry `Γ` of an open set of `M` onto an open set of
`ũAdS₃ = {(θ, y) | θ ∈ ℝ, y ∈ ℝ²}`, of metric `|dy|² − ⟨y, dy⟩²/(1 + |y|²) − (1 + |y|²) dθ²`, `T` is the
graph `θ = u(y)` of a `C^∞` function `u` with space-like tangent planes (`SlopeLT`, by
`GX.SlicePush.kMetric_graphDeriv`). -/
theorem isSpacelikeSmooth_iff_graph {T : Set M} (hT : T ⊆ A.singᶜ) :
    IsSpacelikeSmooth A T ↔ ∀ x ∈ T, ∃ (Γ : OpenPartialHomeomorph M (AdSCover 2)) (u : 𝔼 → ℝ) (N : Set 𝔼),
      A.IsIso adsCoverStructure Γ ∧ x ∈ Γ.source ∧ IsOpen N ∧
      (∀ y ∈ N, ContDiffAt ℝ ∞ u y ∧ SlopeLT y (fderiv ℝ u y)) ∧
      ∀ᶠ z in 𝓝 x, (Γ z).space ∈ N ∧ (z ∈ T ↔ (Γ z).angle = u (Γ z).space) := by
  constructor
  · intro h x hx
    obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover (hT hx)
    have h1 : IsSpacelikeSmooth A (T ∩ Γ.source) := IsSpacelikeSmooth.of_local fun w hw =>
      ⟨Γ.source, Γ.open_source, hw.2, T, h, fun _ hv => hv.1.1, fun _ hv => hv⟩
    have h2 := isSpacelikeSmooth_image hΓ inter_subset_right (inter_subset_left.trans hT) h1
    obtain ⟨u, N, W, hN, -, hW, hxW, hu, -, hgr⟩ :=
      exists_graph_of_isSpacelikeSmooth h2 ⟨x, ⟨hx, hxΓ⟩, rfl⟩
    refine ⟨Γ, u, N, hΓ, hxΓ, hN, hu, ?_⟩
    filter_upwards [Γ.open_source.mem_nhds hxΓ,
      (Γ.continuousAt hxΓ).preimage_mem_nhds (hW.mem_nhds hxW)] with z hz hzW
    obtain ⟨k1, k2⟩ := hgr _ hzW
    refine ⟨k1, fun hzT => k2.1 ⟨z, ⟨hzT, hz⟩, rfl⟩, fun h => ?_⟩
    obtain ⟨w, hw, hwz⟩ := k2.2 h
    exact Γ.injOn hw.2 hz hwz ▸ hw.1
  · intro h
    refine IsSpacelikeSmooth.of_local fun x hx => ?_
    obtain ⟨Γ, u, N, hΓ, hxΓ, hN, hu, hev⟩ := h x hx
    obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem hev (Γ.open_source.mem_nhds hxΓ))
    have hOs : O ⊆ Γ.source := fun w hw => (hO hw).2
    have hΓO : IsOpen (Γ '' O) := Γ.isOpen_image_of_subset_source hOo hOs
    set G : Set (AdSCover 2) := {w | w.space ∈ N ∧ w.angle = u w.space} with hG
    have hGO : IsSpacelikeSmooth adsCoverStructure (G ∩ Γ '' O) := IsSpacelikeSmooth.of_local fun w hw =>
      ⟨Γ '' O, hΓO, hw.2, G, isSpacelikeSmooth_graph hN hu, fun _ hv => hv.1.1, fun _ hv => hv⟩
    have h3 := isSpacelikeSmooth_image hΓ.symm (T := G ∩ Γ '' O) (by
      rintro _ ⟨-, w, hw, rfl⟩; exact Γ.map_source (hOs hw)) (fun w _ => by simp) hGO
    have key : ∀ w ∈ O, (Γ w ∈ G ↔ w ∈ T) := fun w hw =>
      ⟨fun h => (hO hw).1.2.2 h.2, fun h => ⟨(hO hw).1.1, (hO hw).1.2.1 h⟩⟩
    refine ⟨O, hOo, hxO, _, h3, fun w hw => ⟨Γ w, ⟨(key w hw.2).2 hw.1, w, hw.2, rfl⟩,
      Γ.left_inv (hOs hw.2)⟩, ?_⟩
    rintro _ ⟨⟨_, ⟨hg, w', hw', rfl⟩, rfl⟩, -⟩
    show Γ.symm (Γ w') ∈ T
    rw [Γ.left_inv (hOs hw')]
    exact (key w' hw').1 hg

variable {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼}
  {Γ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X} {i : X → AdSHemi 2}

/-- **A `C^∞` space-like surface is a `C^∞` graph of slope `< 1` in every sector chart.** -/
theorem exists_sector_graph_smooth (h : IsSector A e ν w₀ Γ U i) {S : Set M}
    (hS : IsSpacelikeSmooth A (S ∩ A.singᶜ)) {z : M} (hz : z ∈ e.source) (hzU : (e z).2 ∈ U)
    (hzS : z ∈ S) :
    ∃ (u : 𝔼 → ℝ) (N : Set 𝔼) (P : Set (ℝ × X)), IsOpen N ∧
      (∀ y ∈ N, ContDiffAt ℝ ∞ u y ∧ SlopeLT y (fderiv ℝ u y)) ∧ IsOpen P ∧ e z ∈ P ∧
      P ⊆ e.target ∧ ∀ p ∈ P, p.2 ∈ U ∧ (i p.2).coord ∈ N ∧
        (e.symm p ∈ S ↔ p.1 = u (i p.2).coord) := by
  set O : Set M := e.source ∩ e ⁻¹' (Prod.snd ⁻¹' U) with hO
  have hOo : IsOpen O := e.isOpen_inter_preimage (h.isOpen.preimage continuous_snd)
  have hOs : O ⊆ Γ.source := fun w hw => (h.chart w hw.1 hw.2).1
  have hOr : O ⊆ A.singᶜ := fun w hw => h.notMem_sing hw.1 hw.2
  have hSO : IsSpacelikeSmooth A (S ∩ O) := IsSpacelikeSmooth.of_local fun w hw =>
    ⟨O, hOo, hw.2, _, hS, fun _ hv => ⟨hv.1.1, hOr hv.2⟩, fun _ hv => ⟨hv.1.1, hv.2⟩⟩
  have hT := isSpacelikeSmooth_image h.isIso (inter_subset_right.trans hOs)
    (inter_subset_right.trans hOr) hSO
  obtain ⟨u, N, W, hN, -, hW, hzW, hu, -, hgr⟩ :=
    exists_graph_of_isSpacelikeSmooth hT ⟨z, ⟨hzS, hz, hzU⟩, rfl⟩
  have hQo : IsOpen (e.target ∩ Prod.snd ⁻¹' U) :=
    e.open_target.inter (h.isOpen.preimage continuous_snd)
  have hQc : ContinuousOn (fun p : ℝ × X => (mk p.1 (i p.2).coord : AdSCover 2))
      (e.target ∩ Prod.snd ⁻¹' U) :=
    continuous_mk.comp_continuousOn (continuous_fst.continuousOn.prodMk
      (h.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2))
  refine ⟨u, N, _, hN, hu, hQc.isOpen_inter_preimage hQo hW, ⟨⟨e.map_source hz, hzU⟩, ?_⟩,
    fun p hp => hp.1.1, fun p hp => ?_⟩
  · show (mk (e z).1 (i (e z).2).coord : AdSCover 2) ∈ W
    rw [← (h.chart z hz hzU).2]; exact hzW
  · obtain ⟨⟨hpt, hpU⟩, hpW⟩ := hp
    have hpW' : (mk p.1 (i p.2).coord : AdSCover 2) ∈ W := hpW
    obtain ⟨hpN, hiff⟩ := hgr _ hpW'
    have hsO : e.symm p ∈ O := ⟨e.map_target hpt, by
      show (e (e.symm p)).2 ∈ U
      rw [e.right_inv hpt]; exact hpU⟩
    have hΓ : Γ (e.symm p) = mk p.1 (i p.2).coord := by
      rw [(h.chart _ hsO.1 hsO.2).2, e.right_inv hpt]
    refine ⟨hpU, hpN, ⟨fun hs => hiff.1 ⟨_, ⟨hs, hsO⟩, hΓ⟩, fun hs => ?_⟩⟩
    obtain ⟨w, hw, hwe⟩ := hiff.2 hs
    rw [← Γ.injOn (hOs hw.2) (hOs hsO) (hwe.trans hΓ.symm)]
    exact hw.1

/-- **Conversely**, a `C^∞` graph of slope `< 1` over an open part of a sector chart is a `C^∞` space-like
surface there. -/
theorem isSpacelikeSmooth_of_sector_graph (h : IsSector A e ν w₀ Γ U i) {S : Set M} {u : 𝔼 → ℝ}
    {N : Set 𝔼} {P : Set (ℝ × X)} (hN : IsOpen N)
    (hu : ∀ y ∈ N, ContDiffAt ℝ ∞ u y ∧ SlopeLT y (fderiv ℝ u y)) (hP : IsOpen P)
    (hS : ∀ p ∈ P, p.2 ∈ U ∧ (i p.2).coord ∈ N ∧ (e.symm p ∈ S ↔ p.1 = u (i p.2).coord)) :
    IsSpacelikeSmooth A (S ∩ (e.source ∩ e ⁻¹' P)) := by
  set O : Set M := e.source ∩ e ⁻¹' P with hO
  have hOo : IsOpen O := e.isOpen_inter_preimage hP
  have hOs : O ⊆ Γ.source := fun w hw => (h.chart w hw.1 (hS _ hw.2).1).1
  have hΓO : IsOpen (Γ '' O) := Γ.isOpen_image_of_subset_source hOo hOs
  set G : Set (AdSCover 2) := {w | w.space ∈ N ∧ w.angle = u w.space} with hG
  have hGO : IsSpacelikeSmooth adsCoverStructure (G ∩ Γ '' O) := IsSpacelikeSmooth.of_local fun w hw =>
    ⟨Γ '' O, hΓO, hw.2, G, isSpacelikeSmooth_graph hN hu, fun _ hv => hv.1.1, fun _ hv => hv⟩
  have hsub : G ∩ Γ '' O ⊆ Γ.symm.source := by
    rintro _ ⟨-, w, hw, rfl⟩
    exact Γ.map_source (hOs hw)
  have h3 := isSpacelikeSmooth_image h.isIso.symm hsub (fun w _ => by simp) hGO
  have heq : Γ.symm '' (G ∩ Γ '' O) = S ∩ O := by
    have key : ∀ w ∈ O, (Γ w ∈ G ↔ w ∈ S) := fun w hw => by
      obtain ⟨hU, hNw, hiff⟩ := hS _ hw.2
      rw [e.left_inv hw.1] at hiff
      rw [(h.chart w hw.1 hU).2, hiff]
      exact ⟨fun hh => hh.2, fun hh => ⟨hNw, hh⟩⟩
    ext w
    constructor
    · rintro ⟨_, ⟨hg, w', hw', rfl⟩, rfl⟩
      rw [Γ.left_inv (hOs hw')]
      exact ⟨(key w' hw').1 hg, hw'⟩
    · rintro ⟨hwS, hwO⟩
      exact ⟨Γ w, ⟨(key w hwO).2 hwS, w, hwO, rfl⟩, Γ.left_inv (hOs hwO)⟩
  rwa [heq] at h3

/-! ## 4. `C^∞` functions of slope `< 1` on the base of a static chart -/

/-- **`g` is `C^∞` of slope `< 1` near `y`**: `GX.SlicePush.HasSlopeLT` with `C^∞` in the place of `C¹`. -/
def HasSmoothSlope (A : SingularKStructure (-1) M) (e : OpenPartialHomeomorph M (ℝ × X)) (ν : X → ℝ)
    (w₀ : 𝔼) (g : X → ℝ) (y : X) : Prop :=
  ∃ Γ U i, IsSector A e ν w₀ Γ U i ∧ y ∈ U ∧ ∃ (u : 𝔼 → ℝ) (N : Set 𝔼), IsOpen N ∧
    (∀ w ∈ N, ContDiffAt ℝ ∞ u w ∧ SlopeLT w (fderiv ℝ u w)) ∧
    ∀ y' ∈ U, (i y').coord ∈ N ∧ g y' = u (i y').coord

theorem HasSmoothSlope.hasSlopeLT {g : X → ℝ} {y : X} (h : HasSmoothSlope A e ν w₀ g y) :
    HasSlopeLT A e ν w₀ g y := by
  obtain ⟨Γ, U, i, hsec, hy, u, N, hN, hu, hg⟩ := h
  exact ⟨Γ, U, i, hsec, hy, u, N, hN, fun w hw => ⟨(hu w hw).1.of_le (by simp), (hu w hw).2⟩, hg⟩

/-- **It is read in one sector chart**, for a function `C^∞` near the point, of slope `< 1` at it. -/
theorem hasSmoothSlope_of_sector (hsec : IsSector A e ν w₀ Γ U i) {g : X → ℝ} {y : X} (hy : y ∈ U)
    {u : 𝔼 → ℝ} (hu : ∀ᶠ w in 𝓝 (i y).coord, ContDiffAt ℝ ∞ u w)
    (hs : SlopeLT (i y).coord (fderiv ℝ u (i y).coord))
    (hg : ∀ᶠ x in 𝓝 y, g x = u (i x).coord) : HasSmoothSlope A e ν w₀ g y := by
  have h1 : ∀ᶠ w in 𝓝 (i y).coord, ContDiffAt ℝ ∞ u w ∧ SlopeLT w (fderiv ℝ u w) :=
    hu.and ((continuousAt_id.prodMk (hu.self_of_nhds.continuousAt_fderiv infty_ne))
      (isOpen_slopeLT.mem_nhds hs))
  obtain ⟨N, hN, hNo, hyN⟩ := _root_.eventually_nhds_iff.1 h1
  have hc : ContinuousAt (fun x => (i x).coord) y :=
    hsec.continuousOn.continuousAt (hsec.isOpen.mem_nhds hy)
  obtain ⟨V, hV, hVo, hyV⟩ := _root_.eventually_nhds_iff.1
    ((hc.eventually (hNo.mem_nhds hyN)).and hg)
  exact ⟨Γ, U ∩ V, i, hsec.mono (hsec.isOpen.inter hVo) inter_subset_left, ⟨hy, hyV⟩, u, N, hNo, hN,
    fun x hx => hV x hx.2⟩

theorem HasSmoothSlope.congr {f g : X → ℝ} {y : X} (h : HasSmoothSlope A e ν w₀ f y) (hfg : g =ᶠ[𝓝 y] f) :
    HasSmoothSlope A e ν w₀ g y := by
  obtain ⟨Γ, U, i, hsec, hy, u, N, hN, hu, hf⟩ := h
  refine hasSmoothSlope_of_sector hsec hy ?_ (hu _ (hf _ hy).1).2 ?_
  · filter_upwards [hN.mem_nhds (hf _ hy).1] with w hw using (hu w hw).1
  · filter_upwards [hfg, hsec.isOpen.mem_nhds hy] with x hx hxU
    rw [hx, (hf x hxU).2]

/-- **The function of a `C^∞` space-like graph is `C^∞` of slope `< 1`**, at a regular point. -/
theorem hasSmoothSlope_of_graph [Causal.GeodesicSpace X] {a : X} (hchart : IsStaticChart A e a ν w₀)
    {S : Set M} {z : M} (hz : z ∈ e.source) (hzs : z ∉ A.sing) (hzS : z ∈ S)
    (hS : ∃ Q : Set M, IsOpen Q ∧ z ∈ Q ∧ ∃ T : Set M, IsSpacelikeSmooth A T ∧
      (S ∩ A.singᶜ) ∩ Q ⊆ T ∧ T ∩ Q ⊆ S ∩ A.singᶜ) {g : X → ℝ} {W : Set (ℝ × X)} (hW : W ∈ 𝓝 (e z))
    (hg : ∀ p ∈ W, e.symm p ∈ S ↔ p.1 = g p.2) : HasSmoothSlope A e ν w₀ g (e z).2 := by
  obtain ⟨Q, hQ, hzQ, T, hT, h1, h2⟩ := hS
  obtain ⟨Γ, U, i, hsec, hzU⟩ := hchart.sector z hz hzs
  have h3 : IsSpacelikeSmooth A ((S ∩ Q) ∩ A.singᶜ) := IsSpacelikeSmooth.of_local fun w hw =>
    ⟨Q, hQ, hw.1.2, T, hT, fun v hv => h1 ⟨⟨hv.1.1.1, hv.1.2⟩, hv.2⟩,
      fun v hv => ⟨⟨(h2 hv).1, hv.2⟩, (h2 hv).2⟩⟩
  obtain ⟨u, N, P, hN, hu, hP, hzP, -, hPS⟩ := exists_sector_graph_smooth hsec h3 hz hzU ⟨hzS, hzQ⟩
  obtain ⟨-, hzN, hzi⟩ := hPS _ hzP
  have hz1 := hzi.1 (by rw [e.left_inv hz]; exact ⟨hzS, hzQ⟩)
  obtain ⟨u1, u2⟩ := hu _ hzN
  refine hasSmoothSlope_of_sector hsec hzU (by filter_upwards [hN.mem_nhds hzN] with w hw using (hu w hw).1) u2 ?_
  have hc : ContinuousAt (fun x => ((u (i x).coord, x) : ℝ × X)) (e z).2 :=
    (ContinuousAt.comp (f := fun x => (i x).coord) u1.continuousAt
      (hsec.continuousOn.continuousAt (hsec.isOpen.mem_nhds hzU))).prodMk continuousAt_id
  have he : ((u (i (e z).2).coord, (e z).2) : ℝ × X) = e z := Prod.ext hz1.symm rfl
  have hPW : P ∩ W ∈ 𝓝 ((u (i (e z).2).coord, (e z).2) : ℝ × X) := by
    rw [he]; exact inter_mem (hP.mem_nhds hzP) hW
  filter_upwards [hc hPW] with x hx
  exact ((hg _ hx.2).1 ((hPS _ hx.1).2.2.2 rfl).1).symm

/-- **It is read in any given sector chart** that contains the point: independence of the sector. -/
theorem HasSmoothSlope.read {g : X → ℝ} {z : M} (h : HasSmoothSlope A e ν w₀ g (e z).2) (hz : z ∈ e.source)
    (hsec : IsSector A e ν w₀ Γ U i) (hzU : (e z).2 ∈ U) :
    ∃ u : 𝔼 → ℝ, (∀ᶠ w in 𝓝 (i (e z).2).coord, ContDiffAt ℝ ∞ u w) ∧
      SlopeLT (i (e z).2).coord (fderiv ℝ u (i (e z).2).coord) ∧
      ∀ᶠ x in 𝓝 (e z).2, g x = u (i x).coord := by
  obtain ⟨Γ', U', i', hsec', hzU', u', N', hN', hu', hg'⟩ := h
  set c := (e z).1 - g (e z).2 with hc
  set S : Set M := {w | w ∈ e.source ∧ (e w).2 ∈ U' ∧ (e w).1 = g (e w).2 + c} with hS
  set P : Set (ℝ × X) := e.target ∩ Prod.snd ⁻¹' U' with hP
  have hPo : IsOpen P := e.open_target.inter (hsec'.isOpen.preimage continuous_snd)
  have h1 : IsSpacelikeSmooth A (S ∩ (e.source ∩ e ⁻¹' P)) := by
    refine isSpacelikeSmooth_of_sector_graph hsec' (u := fun w => u' w + c) hN' (fun w hw => ?_) hPo
      fun p hp => ⟨hp.2, (hg' _ hp.2).1, ?_⟩
    · refine ⟨(hu' w hw).1.add contDiffAt_const, ?_⟩
      rw [fderiv_add_const]; exact (hu' w hw).2
    · simp only [hS, mem_setOf_eq, e.right_inv hp.1, e.map_target hp.1, true_and]
      rw [(hg' _ hp.2).2]
      exact ⟨fun h => h.2, fun h => ⟨hp.2, h⟩⟩
  have h2 : S ∩ (e.source ∩ e ⁻¹' P) = S ∩ A.singᶜ := by
    ext w
    exact ⟨fun h => ⟨h.1, hsec'.notMem_sing h.1.1 h.1.2.1⟩,
      fun h => ⟨h.1, h.1.1, e.map_source h.1.1, h.1.2.1⟩⟩
  rw [h2] at h1
  have hzS : z ∈ S := ⟨hz, hzU', by rw [hc]; ring⟩
  obtain ⟨u, N, Q, hNo, hu, hQ, hzQ, hQt, hQS⟩ := exists_sector_graph_smooth hsec h1 hz hzU hzS
  have hgc : ContinuousAt g (e z).2 := by
    have h3 : ContinuousAt (fun x => u' (i' x).coord) (e z).2 :=
      ContinuousAt.comp (f := fun x => (i' x).coord) (hu' _ (hg' _ hzU').1).1.continuousAt
        (hsec'.continuousOn.continuousAt (hsec'.isOpen.mem_nhds hzU'))
    refine h3.congr ?_
    filter_upwards [hsec'.isOpen.mem_nhds hzU'] with x hx using (hg' x hx).2.symm
  have hgr : ContinuousAt (fun x => ((g x + c, x) : ℝ × X)) (e z).2 :=
    (hgc.add continuousAt_const).prodMk continuousAt_id
  have hez : ((g (e z).2 + c, (e z).2) : ℝ × X) = e z := Prod.ext (by simp [hc]) rfl
  obtain ⟨-, hu2⟩ := hu _ (hQS _ hzQ).2.1
  refine ⟨fun w => u w - c, by
    filter_upwards [hNo.mem_nhds (hQS _ hzQ).2.1] with w hw using (hu w hw).1.sub contDiffAt_const,
    by rw [fderiv_sub_const]; exact hu2, ?_⟩
  have hQn : Q ∈ 𝓝 ((g (e z).2 + c, (e z).2) : ℝ × X) := by rw [hez]; exact hQ.mem_nhds hzQ
  filter_upwards [hgr hQn, hsec'.isOpen.mem_nhds hzU'] with x hx hxU
  have h4 : ((g x + c, x) : ℝ × X) ∈ Q := hx
  have h5 : e.symm (g x + c, x) ∈ S := by
    refine ⟨e.map_target (hQt h4), ?_⟩
    rw [e.right_inv (hQt h4)]
    exact ⟨hxU, rfl⟩
  have := ((hQS _ h4).2.2).1 h5
  simp only at this
  linarith

theorem HasSmoothSlope.neg {g : X → ℝ} {y : X} (h : HasSmoothSlope A e ν w₀ g y) :
    HasSmoothSlope A e ν w₀ (fun x => -g x) y := by
  obtain ⟨Γ, U, i, hsec, hy, u, N, hN, hu, hg⟩ := h
  refine ⟨Γ, U, i, hsec, hy, fun w => -u w, N, hN, fun w hw => ⟨(hu w hw).1.neg, ?_⟩,
    fun x hx => ⟨(hg x hx).1, congrArg Neg.neg (hg x hx).2⟩⟩
  rw [fderiv_fun_neg]; exact slopeLT_neg (hu w hw).2

end Sector

/-! ## 5. The `C^∞` positive part, maximum and minimum -/

section Max

theorem smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h := (Real.smoothTransition.pos_denom x).ne'
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
    add_comm (expNegInvGlue (1 - x)), ← add_div, add_comm (expNegInvGlue (1 - x)), div_self h]

/-- The derivative of `smoothPos η`: `0` for `x ≤ −η`, `1` for `x ≥ η`, `C^∞`. -/
def smoothWeight (η x : ℝ) : ℝ := Real.smoothTransition ((x + η) / (2 * η))

/-- **The `C^∞` positive part**: `0` for `x ≤ −η`, `x` for `x ≥ η`. It has the bounds of
`GX.RadialGraph.softPos`, which is `C¹`. -/
def smoothPos (η x : ℝ) : ℝ := ∫ t in (-η)..x, smoothWeight η t

variable {η : ℝ}

theorem contDiff_smoothWeight (η : ℝ) : ContDiff ℝ ∞ (smoothWeight η) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

theorem hasDerivAt_smoothPos (η x : ℝ) : HasDerivAt (smoothPos η) (smoothWeight η x) x :=
  ((contDiff_smoothWeight η).continuous.integral_hasStrictDerivAt (-η) x).hasDerivAt

theorem contDiff_smoothPos (η : ℝ) : ContDiff ℝ ∞ (smoothPos η) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_smoothPos η x).differentiableAt, ?_⟩
  rw [show deriv (smoothPos η) = smoothWeight η from funext fun x => (hasDerivAt_smoothPos η x).deriv]
  exact contDiff_smoothWeight η

theorem smoothWeight_mem (η x : ℝ) : smoothWeight η x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem smoothWeight_of_le (hη : 0 < η) {x : ℝ} (h : x ≤ -η) : smoothWeight η x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem smoothWeight_of_ge (hη : 0 < η) {x : ℝ} (h : η ≤ x) : smoothWeight η x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem smoothWeight_neg (hη : 0 < η) (x : ℝ) : smoothWeight η (-x) = 1 - smoothWeight η x := by
  rw [smoothWeight, smoothWeight, ← smoothTransition_one_sub]
  congr 1
  field_simp; ring

theorem smoothPos_of_le (hη : 0 < η) {x : ℝ} (h : x ≤ -η) : smoothPos η x = 0 := by
  rw [smoothPos, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_ge h] at ht
    exact smoothWeight_of_le hη ht.2

theorem smoothPos_self (hη : 0 < η) : smoothPos η η = η := by
  have hc := (contDiff_smoothWeight η).continuous
  have h1 := intervalIntegral.integral_comp_neg (a := -η) (b := η) (smoothWeight η)
  rw [neg_neg] at h1
  simp only [smoothWeight_neg hη] at h1
  rw [intervalIntegral.integral_sub (by simp) (hc.intervalIntegrable _ _)] at h1
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  rw [smoothPos]; linarith

theorem smoothPos_of_ge (hη : 0 < η) {x : ℝ} (h : η ≤ x) : smoothPos η x = x := by
  have hc := (contDiff_smoothWeight η).continuous
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := MeasureTheory.volume) (-η) η)
    (hc.intervalIntegrable η x)
  have h2 : ∫ t in η..x, smoothWeight η t = x - η := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le h] at ht
      exact smoothWeight_of_ge hη ht.1
  have h3 := smoothPos_self hη
  rw [smoothPos] at h3 ⊢
  linarith

theorem smoothPos_mem (hη : 0 < η) (x : ℝ) : smoothPos η x ∈ Icc (max x 0) (max x 0 + η) := by
  have hm : Monotone (smoothPos η) :=
    monotone_of_hasDerivAt_nonneg (hasDerivAt_smoothPos η) fun x => (smoothWeight_mem η x).1
  have hm' : Monotone fun x => x - smoothPos η x :=
    monotone_of_hasDerivAt_nonneg (fun x => (hasDerivAt_id x).sub (hasDerivAt_smoothPos η x))
      fun x => sub_nonneg.2 (smoothWeight_mem η x).2
  rcases le_total η x with h | h
  · rw [smoothPos_of_ge hη h, max_eq_left (by linarith)]; exact ⟨le_rfl, by linarith⟩
  have h1 := hm h
  have h2 := hm' h
  have h3 := hm (min_le_left x (-η))
  rw [smoothPos_of_le hη (min_le_right _ _)] at h3
  simp only [smoothPos_self hη] at h1 h2
  exact ⟨max_le (by linarith) h3, by linarith [le_max_right x 0]⟩

theorem monotone_smoothPos : Monotone (smoothPos η) :=
  monotone_of_hasDerivAt_nonneg (hasDerivAt_smoothPos η) fun x => (smoothWeight_mem η x).1

theorem monotone_sub_smoothPos : Monotone fun x => x - smoothPos η x :=
  monotone_of_hasDerivAt_nonneg (fun x => (hasDerivAt_id x).sub (hasDerivAt_smoothPos η x))
    fun x => sub_nonneg.2 (smoothWeight_mem η x).2

/-- **The `C^∞` maximum** `M_η(s, t)`: `t` for `s ≤ t − η`, `s` for `s ≥ t + η`, and between `max` and `max + η`
in all cases (`smax_eq_max`, `smax_mem`). -/
def smax (η s t : ℝ) : ℝ := t + smoothPos η (s - t)

/-- **The `C^∞` minimum**, `−M_η(−s, −t)`. -/
def smin (η s t : ℝ) : ℝ := -smax η (-s) (-t)

theorem contDiff_smax : ContDiff ℝ ∞ fun p : ℝ × ℝ => smax η p.1 p.2 :=
  contDiff_snd.add ((contDiff_smoothPos η).comp (contDiff_fst.sub contDiff_snd))

theorem contDiff_smin : ContDiff ℝ ∞ fun p : ℝ × ℝ => smin η p.1 p.2 :=
  ((contDiff_smax (η := η)).comp (contDiff_fst.neg.prodMk contDiff_snd.neg)).neg

/-- **The partial derivatives of `M_η`** are `a` and `1 − a`, `a = smoothWeight η (s − t) ∈ [0, 1]`
(`smoothWeight_mem`). -/
theorem hasFDerivAt_smax (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => smax η p.1 p.2)
      (smoothWeight η (p.1 - p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - smoothWeight η (p.1 - p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.1 - p.2) (ContinuousLinearMap.fst ℝ ℝ ℝ -
    ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_fst.sub hasFDerivAt_snd
  refine (h1.add ((hasDerivAt_smoothPos η _).comp_hasFDerivAt p h2)).congr_fderiv ?_
  module

/-- The partial derivatives of `m_η`, likewise. -/
theorem hasFDerivAt_smin (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => smin η p.1 p.2)
      (smoothWeight η (p.2 - p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - smoothWeight η (p.2 - p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => -p) (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).neg
  have h2 := (HasFDerivAt.comp p (hasFDerivAt_smax (η := η) (-p)) h1).neg
  refine h2.congr_fderiv ?_
  ext <;> simp [neg_add_eq_sub]

/-- `M_η = max` where the arguments differ by `η` or more. -/
theorem smax_eq_max (hη : 0 < η) {s t : ℝ} (h : η ≤ |s - t|) : smax η s t = max s t := by
  rcases le_total 0 (s - t) with h0 | h0
  · rw [abs_of_nonneg h0] at h
    rw [smax, smoothPos_of_ge hη h, max_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos h0] at h
    rw [smax, smoothPos_of_le hη (by linarith), max_eq_right (by linarith), add_zero]

/-- `max ≤ M_η ≤ max + η`. -/
theorem smax_mem (hη : 0 < η) (s t : ℝ) : smax η s t ∈ Icc (max s t) (max s t + η) := by
  have h := smoothPos_mem hη (s - t)
  have e : max s t = t + max (s - t) 0 := by rw [← max_add_add_left]; simp
  rw [e, smax]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem smin_eq_min (hη : 0 < η) {s t : ℝ} (h : η ≤ |s - t|) : smin η s t = min s t := by
  rw [smin, smax_eq_max hη (by rwa [show -s - -t = -(s - t) by ring, abs_neg]), max_neg_neg, neg_neg]

/-- `min − η ≤ m_η ≤ min`. -/
theorem smin_mem (hη : 0 < η) (s t : ℝ) : smin η s t ∈ Icc (min s t - η) (min s t) := by
  have h := smax_mem hη (-s) (-t)
  rw [max_neg_neg] at h
  exact ⟨by rw [smin]; linarith [h.2], by rw [smin]; linarith [h.1]⟩

theorem smax_mono {s s' t t' : ℝ} (hs : s ≤ s') (ht : t ≤ t') :
    smax η s t ≤ smax η s' t' := by
  have h1 := monotone_smoothPos (η := η) (sub_le_sub_right hs t)
  have h2 := monotone_sub_smoothPos (η := η) (sub_le_sub_left ht s')
  simp only at h2
  simp only [smax]
  linarith

theorem smin_mono {s s' t t' : ℝ} (hs : s ≤ s') (ht : t ≤ t') :
    smin η s t ≤ smin η s' t' :=
  neg_le_neg (smax_mono (η := η) (neg_le_neg hs) (neg_le_neg ht))

/-- Where `t` exceeds `s` by at most `η`, `M_η` exceeds `s` by at most `η`. -/
theorem smax_le_add (hη : 0 < η) {s t : ℝ} (h : t ≤ s + η) : smax η s t ≤ s + η := by
  refine (smax_mono (η := η) le_rfl h).trans_eq ?_
  rw [smax_eq_max hη (by rw [sub_add_cancel_left, abs_neg, abs_of_pos hη]), max_eq_right (by linarith)]

theorem smax_add (η s t r : ℝ) : smax η (s + r) (t + r) = smax η s t + r := by
  rw [smax, smax, add_sub_add_right_eq_sub]; ring

/-- `M_η` is 1-Lipschitz for the maximum of the two differences. -/
theorem abs_smax_sub_le (s t s' t' : ℝ) :
    |smax η s t - smax η s' t'| ≤ max |s - s'| |t - t'| := by
  set r := max |s - s'| |t - t'|
  have h1 := abs_le.1 (le_max_left |s - s'| |t - t'|)
  have h2 := abs_le.1 (le_max_right |s - s'| |t - t'|)
  have k1 := smax_mono (η := η) (show s ≤ s' + r by linarith [h1.2]) (show t ≤ t' + r by linarith [h2.2])
  have k2 := smax_mono (η := η) (show s' ≤ s + r by linarith [h1.1]) (show t' ≤ t + r by linarith [h2.1])
  rw [smax_add] at k1 k2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_smin_sub_le (s t s' t' : ℝ) :
    |smin η s t - smin η s' t'| ≤ max |s - s'| |t - t'| := by
  have h := abs_smax_sub_le (η := η) (-s) (-t) (-s') (-t')
  rwa [show -s - -s' = -(s - s') by ring, show -t - -t' = -(t - t') by ring, abs_neg, abs_neg,
    ← abs_neg, show -(smax η (-s) (-t) - smax η (-s') (-t')) = smin η s t - smin η s' t' by
      rw [smin, smin]; ring] at h

/-- **`M_η` keeps strictness.** -/
theorem abs_smax_sub_lt {X : Type*} [MetricSpace X] {f g : X → ℝ} {y y' : X}
    (hf : |f y - f y'| < dist y y') (hg : |g y - g y'| < dist y y') :
    |smax η (f y) (g y) - smax η (f y') (g y')| < dist y y' :=
  (abs_smax_sub_le (η := η) _ _ _ _).trans_lt (max_lt hf hg)

/-- **`m_η` keeps strictness.** -/
theorem abs_smin_sub_lt {X : Type*} [MetricSpace X] {f g : X → ℝ} {y y' : X}
    (hf : |f y - f y'| < dist y y') (hg : |g y - g y'| < dist y y') :
    |smin η (f y) (g y) - smin η (f y') (g y')| < dist y y' :=
  (abs_smin_sub_le (η := η) _ _ _ _).trans_lt (max_lt hf hg)

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼}

/-- **`M_η` keeps `HasSmoothSlope`**, at the foot of each point of the chart: the second function is read
in the sector of the first, and slope `< 1` is convex. -/
theorem HasSmoothSlope.smax {f g : X → ℝ} {z : M} (hz : z ∈ e.source)
    (hf : HasSmoothSlope A e ν w₀ f (e z).2) (hg : HasSmoothSlope A e ν w₀ g (e z).2) :
    HasSmoothSlope A e ν w₀ (fun x => SmoothGraph.smax η (f x) (g x)) (e z).2 := by
  obtain ⟨Γ, U, i, hsec, hzU, u, N, hN, hu, hfu⟩ := hf
  obtain ⟨u', hu1, hu2, hgu⟩ := HasSmoothSlope.read hg hz hsec hzU
  obtain ⟨h1, h2⟩ := hu _ (hfu _ hzU).1
  refine hasSmoothSlope_of_sector hsec hzU
    (u := fun w => SmoothGraph.smax η (u w) (u' w)) ?_ ?_ ?_
  · filter_upwards [hu1, hN.mem_nhds (hfu _ hzU).1] with w hw hwN
    exact (contDiff_smax (η := η)).contDiffAt.comp w ((hu w hwN).1.prodMk hw)
  · have hd := HasFDerivAt.comp (i (e z).2).coord
      (hasFDerivAt_smax (η := η) (u (i (e z).2).coord, u' (i (e z).2).coord))
      ((h1.differentiableAt infty_ne).hasFDerivAt.prodMk
        (hu1.self_of_nhds.differentiableAt infty_ne).hasFDerivAt)
    have hw := smoothWeight_mem η (u (i (e z).2).coord - u' (i (e z).2).coord)
    have := slopeLT_convex h2 hu2 hw.1 hw.2
    rw [show fderiv ℝ (fun w => SmoothGraph.smax η (u w) (u' w)) (i (e z).2).coord = _ from hd.fderiv]
    convert this using 1
    ext v
    simp
  · filter_upwards [hgu, hsec.isOpen.mem_nhds hzU] with x hx hxU
    rw [hx, (hfu x hxU).2]

/-- **Where the second function wins by more than `η`, `M_η` has its slope clause**, whatever the first
one, which may be rough: there `M_η(f, g) = g`. -/
theorem HasSmoothSlope.smax_of_lt (hη : 0 < η) {f g : X → ℝ} {y : X} (hf : ContinuousAt f y)
    (hg : HasSmoothSlope A e ν w₀ g y) (hgc : ContinuousAt g y) (h : f y + η < g y) :
    HasSmoothSlope A e ν w₀ (fun x => SmoothGraph.smax η (f x) (g x)) y := by
  refine HasSmoothSlope.congr hg ?_
  filter_upwards [(hf.add continuousAt_const).eventually_lt hgc h] with x hx
  have hx : f x + η < g x := hx
  rw [smax_eq_max hη (by rw [abs_of_nonpos (by linarith)]; linarith), max_eq_right (by linarith)]

/-- **`m_η` keeps `HasSmoothSlope`.** -/
theorem HasSmoothSlope.smin {f g : X → ℝ} {z : M} (hz : z ∈ e.source)
    (hf : HasSmoothSlope A e ν w₀ f (e z).2) (hg : HasSmoothSlope A e ν w₀ g (e z).2) :
    HasSmoothSlope A e ν w₀ (fun x => SmoothGraph.smin η (f x) (g x)) (e z).2 :=
  HasSmoothSlope.neg (HasSmoothSlope.smax (η := η) hz (HasSmoothSlope.neg hf) (HasSmoothSlope.neg hg))

end Max

/-! ## 6. Radial graphs and caps -/

section Radial

theorem contDiffAt_hemiDist_infty {w₀ w : 𝔼} (h : w ≠ w₀) : ContDiffAt ℝ ∞ (hemiDist w₀) w := by
  have hr : ContDiff ℝ ∞ (adsRad (d := 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity
  have hq : ContDiffAt ℝ ∞ (fun w => (1 + inner ℝ w w₀) / (adsRad w * adsRad w₀)) w :=
    (contDiffAt_const.add (contDiffAt_id.inner ℝ contDiffAt_const)).div
      (hr.contDiffAt.mul contDiffAt_const) (mul_pos (adsRad_pos _) (adsRad_pos _)).ne'
  have he : hemiDist w₀ = fun w => Real.arccos ((1 + inner ℝ w w₀) / (adsRad w * adsRad w₀)) := by
    funext x
    rw [← cos_hemiDist, Real.arccos_cos (hemiDist_nonneg _ _) (hemiDist_le_pi _ _)]
  have hs : Real.sin (hemiDist w₀ w) ^ 2 ≠ 0 := by
    intro h0
    have := sin_sq_hemiDist w₀ w
    rw [h0, zero_mul] at this
    linarith [gram_pos h]
  rw [Real.sin_sq, cos_hemiDist] at hs
  rw [he]
  refine ContDiffAt.comp (g := Real.arccos) w (Real.contDiffAt_arccos ?_ ?_) hq
  · intro h1; rw [h1] at hs; norm_num at hs
  · intro h1; rw [h1] at hs; norm_num at hs

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ}
  {w₀ : 𝔼} {Γ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X} {i : X → AdSHemi 2}

/-- **A radial graph `G ∘ d(·, b)` in a sector chart that reads the distance to `b`** as the distance to the
point `b₀` of the hemisphere, off `b`: `C^∞` of slope `< 1` if `G` is `C^∞` with `|G′| < 1`. -/
theorem hasSmoothSlope_radial_of_sector (hsec : IsSector A e ν w₀ Γ U i) {b y : X} {b₀ : 𝔼}
    (ha : ∀ x ∈ U, dist x b = hemiDist b₀ (i x).coord) (hy : y ∈ U) (hyb : y ≠ b) {G : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hG' : |deriv G (dist y b)| < 1) :
    HasSmoothSlope A e ν w₀ (fun x => G (dist x b)) y := by
  have hne : (i y).coord ≠ b₀ := fun h => hyb (by rw [← dist_eq_zero, ha y hy, h, hemiDist_self])
  rw [ha y hy] at hG'
  refine hasSmoothSlope_of_sector hsec hy (u := fun w => G (hemiDist b₀ w)) ?_
    (contDiffAt_comp_hemiDist hne (hG.contDiffAt.of_le (by simp)) hG').2 ?_
  · filter_upwards [isOpen_ne.mem_nhds hne] with w hw
    exact hG.contDiffAt.comp w (contDiffAt_hemiDist_infty hw)
  · filter_upwards [hsec.isOpen.mem_nhds hy] with x hx
    rw [ha x hx]

/-- **A constant function is `C^∞` of slope `< 1`**, and so is a function which is constant near the point. -/
theorem hasSmoothSlope_of_eventually_const (hsec : IsSector A e ν w₀ Γ U i) {y : X} (hy : y ∈ U)
    {g : X → ℝ} {c : ℝ} (hg : ∀ᶠ x in 𝓝 y, g x = c) : HasSmoothSlope A e ν w₀ g y :=
  hasSmoothSlope_of_sector hsec hy (u := fun _ => c) (Eventually.of_forall fun _ => contDiffAt_const)
    (by simpa using slopeLT_zero (i y).coord) hg

/-- **A radial graph about any point `b` of a sector**, `b` being the centre of the chart or not, with `G`
constant near `0`: `C^∞` of slope `< 1` on the whole sector. -/
theorem hasSmoothSlope_radial (hsec : IsSector A e ν w₀ Γ U i) {b y : X} (hb : b ∈ U) (hy : y ∈ U)
    {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG' : ∀ s, |deriv G s| < 1) (hG0 : ∀ᶠ s in 𝓝 0, G s = G 0) :
    HasSmoothSlope A e ν w₀ (fun x => G (dist x b)) y := by
  by_cases hyb : y = b
  · subst hyb
    refine hasSmoothSlope_of_eventually_const hsec hy (c := G 0) ?_
    have : Tendsto (fun x => dist x y) (𝓝 y) (𝓝 0) := by
      have := (continuous_id.dist (continuous_const (y := y))).tendsto y
      rwa [id, dist_self] at this
    exact this.eventually hG0
  · exact hasSmoothSlope_radial_of_sector hsec (fun x hx => (hsec.dist_eq x hx b hb).symm) hy hyb hG (hG' _)

/-- **The same over the spherical cone, about the apex**, off the apex. -/
theorem hasSmoothSlope_radial_singular {α : ℝ} [Fact (0 < α)]
    {e' : OpenPartialHomeomorph M (ℝ × SphHemiCone α)}
    (hchart : IsStaticChart A e' SphHemiCone.apex (fun p => Real.tan (SphHemiCone.rad p)) 0) {z : M}
    (hz : z ∈ e'.source) (hza : (e' z).2 ≠ SphHemiCone.apex) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hG' : ∀ s, |deriv G s| < 1) :
    HasSmoothSlope A e' (fun p => Real.tan (SphHemiCone.rad p)) 0
      (fun x => G (dist x SphHemiCone.apex)) (e' z).2 := by
  obtain ⟨Γ, U, i, hsec, hU⟩ := hchart.sector z hz fun hs => hza (hchart.snd_eq z hz hs)
  exact hasSmoothSlope_radial_of_sector hsec (dist_apex_eq_hemiDist hsec) hU hza hG (hG' _)

/-- **A cap over a strict function, at any point `b` of a compact set `K`**: `G ∘ d(·, b)` is above `f`
at `b`, below `f + ε` on `K`, and below `f − μ` on `K` at distance `≥ ρ` from `b`; `G` is `C^∞`,
constant near `0`, of slope `< 1`. -/
theorem exists_cap {X : Type} [MetricSpace X] {f : X → ℝ} {K : Set X} (hK : IsCompact K)
    (hf : ∀ y ∈ K, ∀ y' ∈ K, y ≠ y' → |f y - f y'| < dist y y') {b : X} (hb : b ∈ K) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ᶠ s in 𝓝 0, G s = G 0) ∧ (∀ s, |deriv G s| < 1) ∧ f b < G 0 ∧
      (∀ y ∈ K, G (dist y b) ≤ f y + ε) ∧
      ∃ μ > 0, ∀ y ∈ K, ρ ≤ dist y b → G (dist y b) + μ ≤ f y := by
  set σ := min ρ (ε / 2) with hσ
  have hσ0 : 0 < σ := lt_min hρ (by linarith)
  have hfc : ContinuousOn f K := GX.GraphReplace.lipschitz_of_strict hf
  -- the room `m` off the ball of radius `σ`
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ y ∈ K, σ ≤ dist y b → f b - dist y b + m ≤ f y := by
    have hK' : IsCompact (K ∩ {y | σ ≤ dist y b}) :=
      hK.inter_right (isClosed_le continuous_const (by fun_prop))
    rcases (K ∩ {y | σ ≤ dist y b}).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy hd => absurd (show y ∈ K ∩ {y | σ ≤ dist y b} from ⟨hy, hd⟩)
        (by rw [h]; exact notMem_empty _)⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hK'.exists_isMinOn h (f := fun y => f y + dist y b)
      ((hfc.mono inter_subset_left).add (by fun_prop))
    have hne : y₀ ≠ b := fun h => by
      have : σ ≤ dist y₀ b := hy₀.2
      rw [h, dist_self] at this; linarith
    refine ⟨f y₀ + dist y₀ b - f b, by linarith [(abs_lt.1 (hf _ hy₀.1 _ hb hne)).1], fun y hy hd => ?_⟩
    have : f y₀ + dist y₀ b ≤ f y + dist y b := hmin (show y ∈ _ from ⟨hy, hd⟩)
    linarith
  obtain ⟨D, hD⟩ := hK.isBounded.subset_closedBall b
  have hD0 : 0 ≤ D := by have := hD hb; rwa [mem_closedBall, dist_self] at this
  set q := min (1 / 2) (m / (4 * (D + 1))) with hq
  have hq0 : 0 < q := lt_min (by norm_num) (by positivity)
  have hq1 : q ≤ 1 / 2 := min_le_left _ _
  have hqD : q * D ≤ m / 4 := by
    have h1 : q * (4 * (D + 1)) ≤ m := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  set h := min (ε / 2) (m / 4) with hh
  have hh0 : 0 < h := lt_min (by linarith) (by linarith)
  set r := m / 8 with hr
  have hr0 : 0 < r := by positivity
  have hder : ∀ s, HasDerivAt (fun s => f b + h - (1 - q) * smoothPos r (s - 2 * r))
      (-((1 - q) * smoothWeight r (s - 2 * r))) s := fun s => by
    have h1 := (hasDerivAt_smoothPos r (s - 2 * r)).comp_sub_const s (2 * r)
    simpa using (h1.const_mul (1 - q)).const_sub (f b + h)
  have hup : ∀ s, f b + h - (1 - q) * smoothPos r (s - 2 * r) ≤ f b + h := fun s => by
    have h1 := (smoothPos_mem hr0 (s - 2 * r)).1
    have h2 : 0 ≤ smoothPos r (s - 2 * r) := (le_max_right _ _).trans h1
    nlinarith
  have hfar : ∀ y ∈ K, σ ≤ dist y b →
      f b + h - (1 - q) * smoothPos r (dist y b - 2 * r) + m / 4 ≤ f y := fun y hy hd => by
    have h1 := (le_max_left _ _).trans (smoothPos_mem hr0 (dist y b - 2 * r)).1
    have h2 := hmK y hy hd
    have h3 : dist y b ≤ D := hD hy
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - q by linarith)
    have h5 : q * dist y b ≤ m / 4 := (mul_le_mul_of_nonneg_left h3 hq0.le).trans hqD
    have h6 : h ≤ m / 4 := min_le_right _ _
    nlinarith
  refine ⟨fun s => f b + h - (1 - q) * smoothPos r (s - 2 * r), ?_, ?_, fun s => ?_, ?_, fun y hy => ?_,
    m / 4, by positivity, fun y hy hd => hfar y hy ((min_le_left _ _).trans hd)⟩
  · exact contDiff_const.sub (contDiff_const.mul
      ((contDiff_smoothPos r).comp (contDiff_id.sub contDiff_const)))
  · filter_upwards [gt_mem_nhds hr0] with s hs
    rw [smoothPos_of_le hr0 (by linarith), smoothPos_of_le hr0 (by linarith)]
  · rw [(hder s).deriv, abs_neg]
    have h1 := smoothWeight_mem r (s - 2 * r)
    rw [abs_of_nonneg (mul_nonneg (by linarith) h1.1)]
    nlinarith [h1.1, h1.2]
  · simp only
    rw [smoothPos_of_le hr0 (by linarith)]; linarith
  · rcases le_or_gt σ (dist y b) with hd | hd
    · have := hfar y hy hd; simp only; linarith
    · have h1 := hup (dist y b)
      have h2 : f b ≤ f y + dist y b := by
        by_cases hyb : y = b
        · rw [hyb]; simp
        · linarith [(abs_lt.1 (hf _ hy _ hb hyb)).1]
      have h3 : dist y b < ε / 2 := hd.trans_le (min_le_right _ _)
      have h4 : h ≤ ε / 2 := min_le_left _ _
      simp only; linarith

end Radial

/-! ## 7. The clauses of a smooth space-like surface at one point -/

section Clauses

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **The clauses of a smooth space-like surface at one point**: those of record
(`GX.SlicePush.ClausesAt`), and, at a regular point, `S` agrees nearby with a `C^∞` space-like surface. -/
def SmoothClausesAt (A : SingularKStructure (-1) M) (S : Set M) (z : M) : Prop :=
  ClausesAt A S z ∧ (z ∉ A.sing → ∃ Q : Set M, IsOpen Q ∧ z ∈ Q ∧ ∃ T : Set M, IsSpacelikeSmooth A T ∧
    (S ∩ A.singᶜ) ∩ Q ⊆ T ∧ T ∩ Q ⊆ S ∩ A.singᶜ)

theorem isSmoothSpacelikeSurface_of_clausesAt {S : Set M} (hc : IsClosed S)
    (h : ∀ z ∈ S, SmoothClausesAt A S z) : IsSmoothSpacelikeSurface A S :=
  isSmoothSpacelikeSurface_iff.2 ⟨isSpacelikeSurface_of_clausesAt hc fun z hz => (h z hz).1,
    IsSpacelikeSmooth.of_local fun z hz => (h z hz.1).2 hz.2⟩

theorem smoothClausesAt_congr {S T U : Set M} (hU : IsOpen U) {z : M} (hz : z ∈ U)
    (h : ∀ w ∈ U, w ∈ S ↔ w ∈ T) (hT : SmoothClausesAt A T z) : SmoothClausesAt A S z := by
  refine ⟨SlicePushOffSeq.clausesAt_congr hU hz h hT.1, fun hs => ?_⟩
  obtain ⟨Q, hQ, hzQ, Θ, hΘ, h1, h2⟩ := hT.2 hs
  exact ⟨Q ∩ U, hQ.inter hU, ⟨hzQ, hz⟩, Θ, hΘ,
    fun w hw => h1 ⟨⟨(h w hw.2.2).1 hw.1.1, hw.1.2⟩, hw.2.1⟩,
    fun w hw => have := h2 ⟨hw.1, hw.2.1⟩; ⟨(h w hw.2.2).2 this.1, this.2⟩⟩

variable {C : Causal.Causality M} {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
  {e : OpenPartialHomeomorph M (ℝ × X)} {a₀ : X} {ν : X → ℝ} {w₀ : 𝔼} {g : X → ℝ} {T : Set M}

/-- **A graph which is `C^∞` of slope `< 1` at `y` has these clauses** at its point over `y`. -/
theorem smoothClausesAt_of_hasSmoothSlope (hchart : IsStaticChart A e a₀ ν w₀)
    (hC : C.toPrecausality = A.precausality) {W : Set (ℝ × X)} (hW : IsOpen W) (hWt : W ⊆ e.target)
    (hT : ∀ p ∈ W, e.symm p ∈ T ↔ p.1 = g p.2) {y : X} (hy : (g y, y) ∈ W)
    (h : HasSmoothSlope A e ν w₀ g y) : SmoothClausesAt A T (e.symm (g y, y)) := by
  refine ⟨clausesAt_of_hasSlopeLT hchart hC hW hWt hT hy h.hasSlopeLT, fun _ => ?_⟩
  obtain ⟨Γ, U, i, hsec, hyU, u, N, hN, hu, hg⟩ := h
  set P := W ∩ Prod.snd ⁻¹' U with hPdef
  have hP : IsOpen P := hW.inter (hsec.isOpen.preimage continuous_snd)
  have h1 := isSpacelikeSmooth_of_sector_graph hsec hN hu hP (S := T) fun p hp =>
    ⟨hp.2, (hg _ hp.2).1, by rw [hT p hp.1, (hg _ hp.2).2]⟩
  refine ⟨e.source ∩ e ⁻¹' P, e.isOpen_inter_preimage hP, ⟨e.map_target (hWt hy), ?_⟩, _, h1,
    fun w hw => ⟨hw.1.1, hw.2⟩, fun w hw => ⟨hw.1.1, hsec.notMem_sing hw.2.1 hw.2.2.2⟩⟩
  rw [mem_preimage, e.right_inv (hWt hy)]
  exact ⟨hy, hyU⟩

end Clauses

end GX.SmoothGraph
