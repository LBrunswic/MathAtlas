import Lorentz.VacuumReduced.NormalCoordinates
import Lorentz.Constraints.Development

/-!
# Local uniqueness for the vacuum Einstein equations

Target T-loc-vacuum-local-uniqueness (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), parts 1 and 2. No label is marked.
Source: Sbierski, arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:403–408`, Theorem 2.6, which the paper cites from
Choquet-Bruhat (1952):

> Given initial data for the vacuum Einstein equations, there exists a GHD, and for any two GHDs of the same initial data,
> there exists a CGHD.

* `Metric.IsSpacelikeHypersurface.exists_isometry_of_sameDataAt`: **two smooth Ricci-flat metrics that induce the same `(ḡ, k̄)` near `x` on two spacelike
  hypersurfaces `ι`, `ι'` are isometric near `ι x`**, by an isometry `f` that preserves the time orientation, with `f ∘ ι = ι'` near `x`.
  `exists_isometry_of_sameDataAt_of_isInducing`: `f ∘ ι = ι'` on the whole of `ι⁻¹(O)`, for `ι` a topological embedding.
  `eventually_sameDataAt_iff_exists_isometry`: with the converse.
* **`vacuumLocalUniqueness`**: `VacuumLocalUniqueness E K`. **`vacuumCommonDevelopment`**: `VacuumCommonDevelopment E K`, **the second half of Theorem 2.6**.
* `vacuum_dataLocalUniqueness`: the hypothesis `DataLocalUniqueness` of `Causal.CBG.InitialData`, for the vacuum developments of given data.
* `vacuumLocalTheory_iff_exists`: so Theorem 2.6 is equivalent to its first half, the existence of a development.

`f` is the map `exp(s N(y)) ↦ exp(s N'(y))`, `N`, `N'` the future unit normals. In these coordinates the two metrics are equal
(`pullField_normalExpIn_eventuallyEq`, `Lorentz/VacuumReduced/NormalCoordinates.lean`): that is where the vacuum equation is used, by a first order system
for the curvature in a frame parallel along the normal geodesics. No existence theorem is used and no gauge is solved for.

## Hypothesis checklist

| Theorem 2.6, second half | here |
|---|---|
| `Ric = 0`, smooth | ✓ carried |
| two GHDs of the same data `(ḡ, k̄)` | ✓ carried in `vacuumCommonDevelopment`; ⚠ weakened in the isometry near a point: no causality, the data equal near `x` only |
| `ι` an embedding | ⚠ weakened near a point: an injective C^∞ map with `ι^* g` positive definite; `IsInducing` where it is said |
| `M` Hausdorff | ✓ carried, for the exponential map |
| `M`, `M̄` connected | ✓ carried in `vacuumCommonDevelopment`; ⚠ weakened near a point: not used |
| the constraint equations | ⚠ weakened: not asked (they follow, `IsGHD.satisfiesVacuumConstraints`) |
| dimension `d + 1`, `d ≥ 1` | ⚠ weakened: `d = 0` is allowed |

## SCOPE (disclosed)

* The model space `E` is of finite dimension. `VacuumLocalUniqueness E K` can be written without this; it is not proved then.
* The first half of Theorem 2.6, that data satisfying the constraint equations have a development, is not proved.
* The open set `O` of the isometry depends on the two metrics; no domain of dependence is given.
* `Ric = 0` only: no cosmological constant and no matter.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w w'

/-! ### A map is isometric at a point if two parametrisations pull the metrics back to the same form -/

section Point

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M N : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N] {gM : Metric E M} {gN : Metric E N}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `G`, `G'` are maps from a normed space into charts `e` of `M` and `e'` of `N`, with `f ∘ G = G'` near `q`, and `G` is a submersion at `q`. If `G^* gM` and
`G'^* gN` are equal at `q`, then `f` is isometric at the point `m` of coordinates `G q`. -/
theorem Metric.val_mfderiv_of_pullField_eq {f : M → N} {m : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f m) {e : OpenPartialHomeomorph M E}
    {e' : OpenPartialHomeomorph N E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N)
    (hm : m ∈ e.source) (hfm : f m ∈ e'.source) {G G' : V → E} {q : V} (hG : G q = e m) (hGd : DifferentiableAt ℝ G q)
    (hGs : Function.Surjective (fderiv ℝ G q)) (hcomp : ∀ᶠ r in 𝓝 q, readIn e e' f (G r) = G' r)
    (hpull : pullField (gM.coordIn e) G q = pullField (gN.coordIn e') G' q) (v w : TangentSpace 𝓘(ℝ, E) m) :
    gN.val (f m) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f m v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f m w) = gM.val m v w := by
  have hψ : DifferentiableAt ℝ (readIn e e' f) (e m) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp_of_eq (g := e') (y := f m) (e m)
      ((mdifferentiable_of_mem_maximalAtlas he').mdifferentiableAt hfm) (MDifferentiableAt.comp_of_eq (g := f) (y := m) (e m) hf
        ((mdifferentiable_of_mem_maximalAtlas he).mdifferentiableAt_symm (e.map_source hm)) (e.left_inv hm)) ?_)
    rw [e.left_inv hm]
  have hG' : G' q = e' (f m) := by rw [← hcomp.self_of_nhds, hG, readIn_apply hm]
  have hD : fderiv ℝ G' q = fderiv ℝ (readIn e e' f) (e m) ∘L fderiv ℝ G q := by
    have h1 : (readIn e e' f ∘ G) =ᶠ[𝓝 q] G' := hcomp
    rw [← h1.fderiv_eq, fderiv_comp q (by rwa [hG]) hGd, hG]
  obtain ⟨a, ha⟩ := hGs (dchart e m v)
  obtain ⟨b, hb⟩ := hGs (dchart e m w)
  have k := congrArg (fun L : V →L[ℝ] V →L[ℝ] ℝ ↦ L a b) hpull
  simp only [pullField_apply, hD, ContinuousLinearMap.comp_apply, hG, hG', ha, hb] at k
  rw [fderiv_readIn hf he he' hm hfm, fderiv_readIn hf he he' hm hfm] at k
  exact (gN.val_eq_coordIn he' hfm _ _).trans (k.symm.trans (gM.val_eq_coordIn he hm v w).symm)

end Point

/-! ### The isometry from the data `(ḡ, k̄)` -/

section Data

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Type w'} [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ, F) ∞ S]
  {M N : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  {gM : Metric E M} {gN : Metric E N} {ι : S → M} {ι' : S → N}

namespace Metric.IsSpacelikeHypersurface

/-- **Two vacuum metrics with the same data `(ḡ, k̄)` near a point are isometric near it.** `gM` and `gN` are smooth and Ricci-flat, `ι : S → M` and
`ι' : S → N` are smooth spacelike hypersurfaces, and near `x` they have the same induced metric and the same second fundamental form for the future unit
normals. Then there are an open `O ∋ ι x` and a smooth isometric embedding `f` of `O` in `N` that preserves the time orientation, with `f ∘ ι = ι'` near `x`. -/
theorem exists_isometry_of_sameDataAt (h : gM.IsSpacelikeHypersurface F ι) (τM : TimeOrientation gM) (h' : gN.IsSpacelikeHypersurface F ι')
    (τN : TimeOrientation gN) (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞) (hRM : IsRicciFlat M gM) (hRN : IsRicciFlat N gN)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι') {x : S} (hdata : ∀ᶠ y in 𝓝 x, h.SameDataAt τM h' τN y) :
    ∃ (O : Opens M) (f : M → N), ι x ∈ O ∧ τM.IsMorOn τN ∞ O f ∧ InjOn f O ∧ ∀ᶠ y in 𝓝 x, ι y ∈ O ∧ f (ι y) = ι' y := by
  have h1i : (1 : ℕ∞ω) ≤ ∞ := by simp
  have hz : ∀ y, h.normalExp τM (0, y) = ι y := fun y ↦ (h.normalExp_zero τM hgM y).2
  have hz' : ∀ y, h'.normalExp τN (0, y) = ι' y := fun y ↦ (h'.normalExp_zero τN hgN y).2
  -- `Ψ`, `Ψ'` are the normal exponential maps near `(0, x)`, and `f = Ψ' ∘ Ψ⁻¹`
  obtain ⟨Ψ, hxΨ, hΨ⟩ := h.isLocalDiffeomorphAt_normalExp τM hgM hι x
  obtain ⟨Ψ', hxΨ', hΨ'⟩ := h'.isLocalDiffeomorphAt_normalExp τN hgN hι' x
  have hinv : ∀ p ∈ Ψ.source, Ψ.symm (h.normalExp τM p) = p := fun p hp ↦ by
    rw [hΨ hp]; exact Ψ.toOpenPartialHomeomorph.left_inv hp
  let f : M → N := fun m ↦ h'.normalExp τN (Ψ.symm m)
  have hf : ∀ p ∈ Ψ.source, f (h.normalExp τM p) = h'.normalExp τN p := fun p hp ↦ by simp only [f, hinv p hp]
  -- charts
  set c := chartAt F x with hcd
  set e := chartAt E (ι x) with hed
  set e' := chartAt E (ι' x) with hed'
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ S := IsManifold.chart_mem_maximalAtlas x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hx : x ∈ c.source := mem_chart_source F x
  have hxe : ι x ∈ e.source := mem_chart_source E _
  have hxe' : ι' x ∈ e'.source := mem_chart_source E _
  have hcc : Tendsto (fun p : ℝ × S ↦ (p.1, c p.2)) (𝓝 (0, x)) (𝓝 (0, c x)) :=
    (continuousAt_fst.prodMk (ContinuousAt.comp (g := c) (c.continuousAt hx) continuousAt_snd)).tendsto
  -- what holds at the points `p = (s, y)` near `(0, x)`; the last line is the vacuum equation
  have good : ∀ᶠ p in 𝓝 ((0 : ℝ), x), p ∈ Ψ.source ∧ p ∈ Ψ'.source ∧ p.2 ∈ c.source ∧ h.normalExp τM p ∈ e.source ∧ h'.normalExp τN p ∈ e'.source ∧
      DifferentiableAt ℝ (h.normalExpIn τM c e) (p.1, c p.2) ∧ (fderiv ℝ (h.normalExpIn τM c e) (p.1, c p.2)).IsInvertible ∧
      pullField (gM.coordIn e) (h.normalExpIn τM c e) (p.1, c p.2) = pullField (gN.coordIn e') (h'.normalExpIn τN c e') (p.1, c p.2) := by
    filter_upwards [Ψ.open_source.mem_nhds hxΨ, Ψ'.open_source.mem_nhds hxΨ', continuousAt_snd.eventually (c.open_source.mem_nhds hx),
      hcc.eventually (h.eventually_contDiffAt_normalExpIn τM hgM hι hc he hx hxe),
      hcc.eventually (h'.eventually_contDiffAt_normalExpIn τN hgN hι' hc he' hx hxe'),
      hcc.eventually (h.eventually_isInvertible_fderiv_normalExpIn τM hgM hι hc he hx hxe),
      hcc.eventually (pullField_normalExpIn_eventuallyEq h τM h' τN hgM hgN hRM hRN hι hι' hdata hc he he' hx hxe hxe')] with p a1 a2 a3 a4 a5 a6 a7
    have b1 := a4.2.2
    have b2 := a5.2.2
    simp only [c.left_inv a3] at b1 b2
    exact ⟨a1, a2, a3, b1, b2, a4.1.differentiableAt (by norm_num), a6, a7⟩
  -- the points `exp(p)`, `p` near `(0, x)`, are a neighbourhood of `ι x`
  have hιT : ι x ∈ Ψ.target := by rw [← hz, hΨ hxΨ]; exact Ψ.toOpenPartialHomeomorph.map_source hxΨ
  have hsx : Ψ.symm (ι x) = (0, x) := by rw [← hz]; exact hinv _ hxΨ
  have hsm : ∀ m ∈ Ψ.target, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) ∞ Ψ.symm m := fun m hm ↦
    (Ψ.symm.contMDiffOn m hm).contMDiffAt (Ψ.open_target.mem_nhds hm)
  have hback : Tendsto Ψ.symm (𝓝 (ι x)) (𝓝 (0, x)) := by
    have := (hsm _ hιT).continuousAt.tendsto; rwa [hsx] at this
  have hpt : ∀ m ∈ Ψ.target, m = h.normalExp τM (Ψ.symm m) ∧ Ψ.symm m ∈ Ψ.source := fun m hm ↦ by
    have h1 : Ψ.symm m ∈ Ψ.source := Ψ.toOpenPartialHomeomorph.map_target hm
    exact ⟨by rw [hΨ h1]; exact (Ψ.toOpenPartialHomeomorph.right_inv hm).symm, h1⟩
  -- `f` is smooth and isometric near `ι x`
  have hiso : ∀ᶠ m in 𝓝 (ι x), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f m ∧ ∀ v w : TangentSpace 𝓘(ℝ, E) m,
      gN.val (f m) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f m v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f m w) = gM.val m v w := by
    filter_upwards [hback.eventually good.eventually_nhds, Ψ.open_target.mem_nhds hιT] with m hm hmT
    obtain ⟨hmp, hp⟩ := hpt m hmT
    set p := Ψ.symm m with hpdef
    obtain ⟨-, a2, a3, a4, a5, a6, a7, a8⟩ := hm.self_of_nhds
    have hfm : f m = h'.normalExp τN p := rfl
    have hsf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f m := by
      refine ContMDiffAt.comp (g := h'.normalExp τN) m ?_ (hsm m hmT)
      exact ((Ψ'.contMDiffOn p a2).contMDiffAt (Ψ'.open_source.mem_nhds a2)).congr_of_eventuallyEq
        (eventually_of_mem (Ψ'.open_source.mem_nhds a2) hΨ')
    refine ⟨hsf, Metric.val_mfderiv_of_pullField_eq (hsf.mdifferentiableAt (by simp)) (IsManifold.maximalAtlas_subset_of_le h1i he)
      (IsManifold.maximalAtlas_subset_of_le h1i he') (by rw [hmp]; exact a4) (by rw [hfm]; exact a5) ?_ a6 a7.surjective ?_ a8⟩
    · simp only [normalExpIn, c.left_inv a3, ← hmp]
    · -- `(e' ∘ f ∘ e⁻¹) ∘ (e ∘ exp) = e' ∘ exp'`
      have hq : Tendsto (fun q : ℝ × F ↦ (q.1, c.symm q.2)) (𝓝 (p.1, c p.2)) (𝓝 p) := by
        have h1 : ContinuousAt (fun q : ℝ × F ↦ (q.1, c.symm q.2)) (p.1, c p.2) :=
          continuousAt_fst.prodMk (ContinuousAt.comp (g := c.symm) (c.continuousAt_symm (c.map_source a3)) continuousAt_snd)
        have := h1.tendsto
        simp only [c.left_inv a3] at this
        exact this
      filter_upwards [hq.eventually hm] with r hr
      change e' (f (e.symm (e (h.normalExp τM (r.1, c.symm r.2))))) = e' (h'.normalExp τN (r.1, c.symm r.2))
      rw [e.left_inv hr.2.2.2.1, hf _ hr.1]
  -- `df` maps the future to the future at `ι x`, since it maps `N` to `N'`; near `ι x` by continuity
  have hfut : ∀ᶠ m in 𝓝 (ι x), gN.val (f m) (τN.field (f m)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f m (τM.field m)) < 0 := by
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hiso
    have hjet := firstJetAgree_of_normalExp h τM h' τN hgM hgN hι hι' hdata hiso.self_of_nhds.1 (eventually_of_mem (Ψ.open_source.mem_nhds hxΨ) hf)
    exact ((τM.continuousOn_val_field_mfderiv τN hWo fun m hm ↦ ((hW m hm).1.of_le h1i).contMDiffWithinAt).continuousAt
      (hWo.mem_nhds hxW)).eventually_lt_const (hjet.isFutureTimelike _ rfl).2
  have hT : ∀ᶠ m in 𝓝 (ι x), m ∈ Ψ.target := Ψ.open_target.mem_nhds hιT
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hiso.and (hfut.and (hT.and
    (hback.eventually (Ψ'.open_source.mem_nhds hxΨ')))))
  refine ⟨⟨O, hOo⟩, f, hxO, ⟨⟨fun m hm ↦ (hO m hm).1.1.contMDiffWithinAt, fun m hm ↦ (hO m hm).1.2⟩, fun m hm ↦ (hO m hm).2.1⟩, ?_, ?_⟩
  · intro m hm m' hm' hmm
    obtain ⟨-, -, a1, a2⟩ := hO m hm
    obtain ⟨-, -, b1, b2⟩ := hO m' hm'
    have h1 : Ψ.symm m = Ψ.symm m' := Ψ'.injOn a2 b2 (by rw [← hΨ' a2, ← hΨ' b2]; exact hmm)
    rw [(hpt m a1).1, (hpt m' b1).1, h1]
  · have h1 : ∀ᶠ y in 𝓝 x, ((0 : ℝ), y) ∈ Ψ.source :=
      (by fun_prop : ContinuousAt (fun y : S ↦ ((0 : ℝ), y)) x).eventually (Ψ.open_source.mem_nhds hxΨ)
    filter_upwards [h1, hι.continuous.continuousAt.eventually (hOo.mem_nhds hxO)] with y hy hyO
    exact ⟨hyO, by rw [← hz y, hf _ hy, hz']⟩

/-- `exists_isometry_of_sameDataAt` for `ι` a topological embedding, or only inducing: `f (ι y) = ι' y` for every `y` with `ι y ∈ O`. -/
theorem exists_isometry_of_sameDataAt_of_isInducing (h : gM.IsSpacelikeHypersurface F ι) (τM : TimeOrientation gM)
    (h' : gN.IsSpacelikeHypersurface F ι') (τN : TimeOrientation gN) (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞) (hRM : IsRicciFlat M gM)
    (hRN : IsRicciFlat N gN) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι') (hιe : IsInducing ι) {x : S}
    (hdata : ∀ᶠ y in 𝓝 x, h.SameDataAt τM h' τN y) :
    ∃ (O : Opens M) (f : M → N), ι x ∈ O ∧ τM.IsMorOn τN ∞ O f ∧ InjOn f O ∧ ∀ y, ι y ∈ O → f (ι y) = ι' y := by
  obtain ⟨O, f, hxO, hf, hfi, heq⟩ := h.exists_isometry_of_sameDataAt τM h' τN hgM hgN hRM hRN hι hι' hdata
  rw [hιe.nhds_eq_comap, eventually_comap] at heq
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 heq
  exact ⟨O ⊓ ⟨W, hWo⟩, f, ⟨hxO, hxW⟩, hf.mono inf_le_left, hfi.mono inter_subset_left, fun y hy ↦ (hW _ hy.2 y rfl).2⟩

/-- **For vacuum metrics, `(ḡ, k̄)` near a point determines the metric near it up to isometry, and is determined by it**: the data of `ι` and `ι'` are equal
near `x` if and only if a local isometry that preserves the time orientation maps `ι` to `ι'` near `x`. -/
theorem eventually_sameDataAt_iff_exists_isometry (h : gM.IsSpacelikeHypersurface F ι) (τM : TimeOrientation gM)
    (h' : gN.IsSpacelikeHypersurface F ι') (τN : TimeOrientation gN) (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞) (hRM : IsRicciFlat M gM)
    (hRN : IsRicciFlat N gN) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι') {x : S} :
    (∀ᶠ y in 𝓝 x, h.SameDataAt τM h' τN y) ↔
      ∃ (O : Opens M) (f : M → N), ι x ∈ O ∧ τM.IsMorOn τN ∞ O f ∧ ∀ᶠ y in 𝓝 x, f (ι y) = ι' y := by
  constructor
  · intro hdata
    obtain ⟨O, f, h1, h2, -, h3⟩ := h.exists_isometry_of_sameDataAt τM h' τN hgM hgN hRM hRN hι hι' hdata
    exact ⟨O, f, h1, h2, h3.mono fun y hy ↦ hy.2⟩
  · rintro ⟨O, f, hxO, hf, heq⟩
    have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
    haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le h2i
    haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le h2i
    haveI : IsManifold 𝓘(ℝ, F) 2 S := .of_le h2i
    filter_upwards [heq.eventually_nhds, hι.continuous.continuousAt.eventually (O.isOpen.mem_nhds hxO)] with y hy hyO
    exact h.sameDataAt_of_isMorOn τM h' τN (hgM.of_le (by simp)) (hgN.of_le (by simp)) (hι.of_le h2i) (hι'.of_le h2i) h2i hf hyO
      (hy.mono fun _ hz ↦ hz.symm)

end Metric.IsSpacelikeHypersurface

end Data

/-! ### Theorem 2.6, second half -/

section Vacuum

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- **Local uniqueness for the vacuum equation**, `E` of finite dimension. The causal hypotheses of `LocalUniqueness` are not used. -/
theorem vacuumLocalUniqueness : VacuumLocalUniqueness.{u, w} E K := by
  refine localUniqueness_iff_ofData.2 ?_
  intro M N Sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ gM gN hgM hgN hRM hRN τM τN A B ι ι' h h' hdata x
  obtain ⟨O, f, h1, h2, -, h3⟩ := h.isSpacelikeHypersurface.exists_isometry_of_sameDataAt_of_isInducing τM h'.isSpacelikeHypersurface τN hgM hgN hRM hRN
    h.contMDiff h'.contMDiff h.isEmbedding.isInducing (x := x) (.of_forall hdata)
  exact ⟨O, f, h1, h2, h3⟩

variable [FiniteDimensional ℝ K]

/-- **Theorem 2.6 of Sbierski, second half** (`Maximal_GHD2.tex:403`; Choquet-Bruhat 1952): « for any two GHDs of the same initial data, there exists a
CGHD ». The dimensions of the model spaces are `d` and `d + 1`; this holds as soon as there is a development. -/
theorem vacuumCommonDevelopment (hK : finrank ℝ K + 1 = finrank ℝ E) : VacuumCommonDevelopment.{u, w} E K :=
  (vacuumCommonDevelopment_iff hK).2 vacuumLocalUniqueness

/-- The vacuum developments of given initial data `D = (Sig, ḡ, k̄)` have local uniqueness in the sense of `Causal.CBG.InitialData`: two of them have a common
Cauchy sub-development. -/
theorem vacuum_dataLocalUniqueness (hK : finrank ℝ K + 1 = finrank ℝ E) {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig]
    [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig] (D : InitialData K Sig) :
    Causal.CBG.DataLocalUniqueness (dataClass (E := E) (fun M _ _ _ g ↦ IsRicciFlat M g) D) :=
  dataClass_dataLocalUniqueness (vacuumCommonDevelopment hK)

/-- **Theorem 2.6 of Sbierski is equivalent to its first half**, that initial data satisfying the constraint equations have a development. That half is
not proved in this library. -/
theorem vacuumLocalTheory_iff_exists (hd : 1 ≤ finrank ℝ K) (hK : finrank ℝ K + 1 = finrank ℝ E) :
    VacuumLocalTheory.{u, w} E K ↔ VacuumDevelopmentExists.{u, w} E K :=
  (vacuumLocalTheory_iff hd hK).trans (and_iff_left (vacuumCommonDevelopment hK))

end Vacuum

end Lorentz
