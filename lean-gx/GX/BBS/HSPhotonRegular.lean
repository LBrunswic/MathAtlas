import GX.BBS.HSRegions
import GX.BBS.PhotonCircles

/-!
# BBS § 5 opening, research: a regular photon has an embedded line as neighbourhood in the photons, and the topology of the assembly needs no cited input

Target `T-bbs-photon-regular-local` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N56 § 1, toward the global photon statement). `papers/bbs/legacy/labeled/colI_v1.tex`
l.1866–1873. No label is marked: the § 5 opening carries no `\label`. Imports the strict
`GX.BBS.HSRegions` and `GX.BBS.PhotonCircles` only (no `Causal.*`, DEC-33).

> *Photons:* a photon is a point corresponding in every HS-chart to points in
> $\partial\HH^2_\pm$. Observe that a photon might be singular, *i.e.* corresponds to a light-like
> singularity (a massless particle or an extreme BTZ-like singularity). The set of photons, denoted
> $\mathcal{P}(\Sigma)$, or simply $\mathcal{P}$ in the non-ambiguous situations, is the disjoint
> union of a finite number of isolated points (extreme BTZ-like singularities or cuspidal
> singularities) and of a compact embedded one dimensional manifold, *i.e.* a finite union of
> circles. (l.1866–1873, line breaks dropped)

## Main declarations (all proved, 0 `sorry`, no axiom)

* **(1) A regular photon has a line chart.** `GX.SingularHSStructure.hasRealLineChart_photonPart`:
  in every `SingularHSStructure A` (no Hausdorffness, no compactness), a photon `x ∉ 𝒮` has an
  open `U ∋ x` and an embedding `f : ℝ → M` with `range f = U ∩ 𝒫` (`GX.HasRealLineChart`).
  Route: a chart `e` at `x`; on `e.source` the photons are `e⁻¹(∂ℍ²₊ ∪ ∂ℍ²₋)`
  (`…mem_photonPart_iff_of_mem_chart_source`: one chart suffices); `∂ℍ²₊`, `∂ℍ²₋` disjoint and
  closed, each `≃ₜ ℝP¹` (`rp1ToBdPlus`, `rp1ToBdMinus`); `RP1.proj` is an open embedding on any
  open interval of length `≤ 1` (`GX.RP1.isOpenEmbedding_proj_comp`, `GX.RP1.lineParam`).
* **(2) The topology of the assembly, no cited input.** `GX.photon_assembly_topology`: for `P`
  compact (in any topological space), each point of `P` isolated in `P` (`GX.IsIsolatedPt`) or with a
  line chart: the isolated points `F = GX.isolatedPts P` are finitely many
  (`GX.isolatedPts_finite`); `P ∖ F` is compact and relatively closed in `P`; each of its points
  has a line chart `U` with `U ∩ (P ∖ F) = U ∩ P`; `P ∖ F` has finitely many components, each
  relatively open (`GX.finite_connectedComponentIn`,
  `GX.exists_isOpen_inter_eq_connectedComponentIn`). `GX.photon_assembly_topology_of_isClosed`:
  the title's form (`P` closed in a compact space), with `P ∖ F` and its components closed.
  `GX.HasRealLineChart.nonisolated`: a point of an embedded line is not isolated.
* **(3) The regular structures.** `GX.SingularHSStructure.photonPart_dichotomy` (the hypothesis
  of (2) for `𝒫`) and `GX.SingularHSStructure.photonPart_regular_topology`: on a compact space,
  if no photon is singular, `𝒫` has no isolated point, a line chart at each point and finitely
  many components, each closed and relatively open; `…_of_sing_eq_empty`: the case `𝒮 = ∅`.
* **Instances.** `GX.photonPart_hs2_topology`: in `HS²` (`ofHSSurface (HS 2)`), `𝒫 = ∂ℍ²₊ ∪ ∂ℍ²₋`
  has no isolated point, a line chart at each point, and its components are exactly
  `{∂ℍ²₊, ∂ℍ²₋}`, two of them (`ncard = 2`). `GX.hs2_photon_lineChart_explicit`: (1) at
  `x₀ = rp1ToBdPlus (proj 0)`, with `U₀ = HS² ∖ (∂ℍ²₋ ∪ {rp1ToBdPlus (proj (1/2))})` and
  `f₀ s = rp1ToBdPlus (proj (arctan s / π))`, `range f₀ = U₀ ∩ 𝒫(HS²)`.

## Hypothesis checklist

| N56 § 1 / BBS | here |
|---|---|
| « closed connected positive causal HS-surface » (l.1861) | ⚠ weakened: (1) in every `SingularHSStructure`; (3) needs only a compact space and no singular photon |
| (2) « `P` closed in a compact T2 space » | ⚠ weakened: `P` compact suffices (no T2, no closedness); closedness only for « `P ∖ F` closed » |
| (2) « locally connected » | ⚠ weakened: not used; the line charts give the open components |
| (3) « `A.sing = ∅` » | ⚠ weakened: `Disjoint 𝒫 𝒮` |
| « finite union of circles » | not claimed (SCOPE (a)) |

## SCOPE (disclosed)

* **(a)** That each component of `𝒫 ∖ F` is a circle (a compact connected 1-manifold) is the
  classification of compact 1-manifolds, T-bbs-photon-global's input; not claimed. Neither is the
  local picture at a singular photon (T-bbs-photon-singular-local).
* **(b)** `GX.connectedComponentIn_isClosed_of_isClosed` repeats `GX.isClosed_connectedComponentIn_of_isClosed`
  of `GX.BTZ.LocalModel` (not imported: it would bring `Causal.*` along).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology Function Real

namespace GX

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- `x` is isolated in `P`: some neighbourhood of `x` meets `P` in `{x}` exactly. -/
def IsIsolatedPt (P : Set X) (x : X) : Prop := ∃ U ∈ 𝓝 x, U ∩ P = {x}

/-- `x` has a line chart in `P`: an open `U ∋ x` whose trace on `P` is the range of an embedding
of `ℝ`. -/
def HasRealLineChart (P : Set X) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f : ℝ → X, IsEmbedding f ∧ range f = U ∩ P

/-- The isolated points of `P`. -/
def isolatedPts (P : Set X) : Set X := {x | x ∈ P ∧ IsIsolatedPt P x}

theorem IsIsolatedPt.mem {P : Set X} {x : X} (h : IsIsolatedPt P x) : x ∈ P := by
  obtain ⟨U, -, hU⟩ := h
  have : x ∈ U ∩ P := by rw [hU]; rfl
  exact this.2

/-- **A point of an embedded line is not isolated** (only continuity and injectivity of the
embedding are used). -/
theorem HasRealLineChart.nonisolated {P : Set X} {x : X} (h : HasRealLineChart P x) :
    ¬ IsIsolatedPt P x := by
  rintro ⟨W, hW, hWP⟩
  obtain ⟨U, -, hxU, f, hf, hrange⟩ := h
  have hxP : x ∈ W ∩ P := by rw [hWP]; rfl
  have hxr : x ∈ range f := by rw [hrange]; exact ⟨hxU, hxP.2⟩
  obtain ⟨t, rfl⟩ := hxr
  have hpre : f ⁻¹' W ∈ 𝓝 t := hf.continuous.continuousAt.preimage_mem_nhds hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have ht' : t + ε / 2 ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have h1 : f (t + ε / 2) ∈ W ∩ P := by
    refine ⟨hball ht', ?_⟩
    have : f (t + ε / 2) ∈ range f := mem_range_self _
    rw [hrange] at this
    exact this.2
  rw [hWP] at h1
  have := hf.injective h1
  linarith

/-- A line chart at `x` is a line chart at every point of its trace. -/
theorem HasRealLineChart.of_mem {P : Set X} {U : Set X} (hU : IsOpen U) {f : ℝ → X}
    (hf : IsEmbedding f) (hr : range f = U ∩ P) {y : X} (hy : y ∈ U) :
    HasRealLineChart P y :=
  ⟨U, hU, hy, f, hf, hr⟩

variable {P : Set X}

/-- Under the dichotomy, the isolated points are relatively closed in `P`. -/
theorem isolatedPts_eq_inter_closure
    (H : ∀ x ∈ P, IsIsolatedPt P x ∨ HasRealLineChart P x) :
    isolatedPts P = P ∩ closure (isolatedPts P) := by
  refine Subset.antisymm (fun x hx => ⟨hx.1, subset_closure hx⟩) ?_
  rintro x ⟨hxP, hxc⟩
  rcases H x hxP with h | ⟨U, hU, hxU, f, hf, hr⟩
  · exact ⟨hxP, h⟩
  · obtain ⟨y, hyU, hyF⟩ := mem_closure_iff.1 hxc U hU hxU
    exact absurd hyF.2 (HasRealLineChart.of_mem hU hf hr hyU).nonisolated

/-- The non-isolated points are relatively closed in `P` (no hypothesis). -/
theorem diff_isolatedPts_eq_inter_closure :
    P \ isolatedPts P = P ∩ closure (P \ isolatedPts P) := by
  refine Subset.antisymm (fun x hx => ⟨hx.1, subset_closure hx⟩) ?_
  rintro x ⟨hxP, hxc⟩
  refine ⟨hxP, fun hxF => ?_⟩
  obtain ⟨U, hU, hUP⟩ := hxF.2
  obtain ⟨y, hyU, hyP, hyF⟩ := mem_closure_iff_nhds.1 hxc U hU
  have : y ∈ U ∩ P := ⟨hyU, hyP⟩
  rw [hUP, mem_singleton_iff] at this
  exact hyF (this ▸ hxF)

theorem isCompact_isolatedPts (hP : IsCompact P)
    (H : ∀ x ∈ P, IsIsolatedPt P x ∨ HasRealLineChart P x) : IsCompact (isolatedPts P) := by
  rw [isolatedPts_eq_inter_closure H]
  exact hP.inter_right isClosed_closure

/-- **The isolated points are finitely many** (`P` compact, every point isolated or on a line
chart). -/
theorem isolatedPts_finite (hP : IsCompact P)
    (H : ∀ x ∈ P, IsIsolatedPt P x ∨ HasRealLineChart P x) : (isolatedPts P).Finite := by
  classical
  let U : X → Set X := fun x => if h : IsIsolatedPt P x then h.choose else univ
  have hU : ∀ x ∈ isolatedPts P, U x ∈ 𝓝 x ∧ U x ∩ P = {x} := by
    intro x hx
    simp only [U, dif_pos hx.2]
    exact hx.2.choose_spec
  obtain ⟨t, ht, hcov⟩ := (isCompact_isolatedPts hP H).elim_nhds_subcover U
    (fun x hx => (hU x hx).1)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  have : y ∈ U x ∩ P := ⟨hyx, hy.1⟩
  rw [(hU x (ht x hxt)).2, mem_singleton_iff] at this
  exact this ▸ hxt

theorem isCompact_diff_isolatedPts (hP : IsCompact P) : IsCompact (P \ isolatedPts P) := by
  rw [diff_isolatedPts_eq_inter_closure]
  exact hP.inter_right isClosed_closure

theorem isClosed_diff_isolatedPts (hP : IsClosed P) : IsClosed (P \ isolatedPts P) := by
  rw [diff_isolatedPts_eq_inter_closure]
  exact hP.inter isClosed_closure

/-- **Every non-isolated point has a line chart whose trace on `P` avoids the isolated points.** -/
theorem hasRealLineChart_diff_isolatedPts
    (H : ∀ x ∈ P, IsIsolatedPt P x ∨ HasRealLineChart P x) {x : X}
    (hx : x ∈ P \ isolatedPts P) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (∃ f : ℝ → X, IsEmbedding f ∧ range f = U ∩ P) ∧
      U ∩ (P \ isolatedPts P) = U ∩ P := by
  rcases H x hx.1 with h | ⟨U, hU, hxU, f, hf, hr⟩
  · exact absurd ⟨hx.1, h⟩ hx.2
  refine ⟨U, hU, hxU, ⟨f, hf, hr⟩, Subset.antisymm (inter_subset_inter_right _ sdiff_subset) ?_⟩
  rintro y ⟨hyU, hyP⟩
  exact ⟨hyU, hyP, fun hyF => (HasRealLineChart.of_mem hU hf hr hyU).nonisolated hyF.2⟩

/-- The non-isolated points carry line charts of their own trace. -/
theorem hasRealLineChart_diff_isolatedPts'
    (H : ∀ x ∈ P, IsIsolatedPt P x ∨ HasRealLineChart P x) {x : X}
    (hx : x ∈ P \ isolatedPts P) : HasRealLineChart (P \ isolatedPts P) x := by
  obtain ⟨U, hU, hxU, ⟨f, hf, hr⟩, hUe⟩ := hasRealLineChart_diff_isolatedPts H hx
  exact ⟨U, hU, hxU, f, hf, hr.trans hUe.symm⟩

/-! ### A set locally a line: its components -/

variable {S : Set X}

/-- The trace of a line chart at `x` lies in the component of `x`. -/
theorem inter_subset_connectedComponentIn {U : Set X} {f : ℝ → X} (hf : IsEmbedding f)
    (hr : range f = U ∩ S) {x : X} (hx : x ∈ U ∩ S) :
    U ∩ S ⊆ connectedComponentIn S x := by
  rw [← hr] at hx ⊢
  exact (isPreconnected_range hf.continuous).subset_connectedComponentIn hx
    (hr ▸ inter_subset_right)

/-- **The components of a set locally a line are relatively open.** -/
theorem exists_isOpen_inter_eq_connectedComponentIn (hS : ∀ x ∈ S, HasRealLineChart S x)
    (x : X) : ∃ V : Set X, IsOpen V ∧ V ∩ S = connectedComponentIn S x := by
  classical
  let U : X → Set X := fun y => if h : HasRealLineChart S y then h.choose else ∅
  have hU : ∀ y ∈ S, IsOpen (U y) ∧ y ∈ U y ∧ U y ∩ S ⊆ connectedComponentIn S y := by
    intro y hy
    have h := hS y hy
    simp only [U, dif_pos h]
    obtain ⟨hUo, hyU, f, hf, hr⟩ := h.choose_spec
    exact ⟨hUo, hyU, inter_subset_connectedComponentIn hf hr ⟨hyU, hy⟩⟩
  refine ⟨⋃ y ∈ connectedComponentIn S x, U y, isOpen_biUnion fun y hy =>
    (hU y (connectedComponentIn_subset _ _ hy)).1, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz, hzS⟩
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
    rw [connectedComponentIn_eq hy]
    exact (hU y (connectedComponentIn_subset _ _ hy)).2.2 ⟨hzy, hzS⟩
  · intro y hy
    have hyS := connectedComponentIn_subset _ _ hy
    exact ⟨mem_iUnion₂.2 ⟨y, hy, (hU y hyS).2.1⟩, hyS⟩

/-- **A component of a closed set is closed** (no hypothesis beyond closedness). -/
theorem connectedComponentIn_isClosed_of_isClosed (hS : IsClosed S) (x : X) :
    IsClosed (connectedComponentIn S x) := by
  by_cases hx : x ∈ S
  · refine closure_subset_iff_isClosed.1 ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ _) hS)
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- **A compact set locally a line has finitely many components.** -/
theorem finite_connectedComponentIn (hc : IsCompact S) (hS : ∀ x ∈ S, HasRealLineChart S x) :
    {C : Set X | ∃ x ∈ S, C = connectedComponentIn S x}.Finite := by
  classical
  let U : X → Set X := fun y => if h : HasRealLineChart S y then h.choose else univ
  have hU : ∀ y ∈ S, U y ∈ 𝓝 y ∧ U y ∩ S ⊆ connectedComponentIn S y := by
    intro y hy
    have h := hS y hy
    simp only [U, dif_pos h]
    obtain ⟨hUo, hyU, f, hf, hr⟩ := h.choose_spec
    exact ⟨hUo.mem_nhds hyU, inter_subset_connectedComponentIn hf hr ⟨hyU, hy⟩⟩
  obtain ⟨t, ht, hcov⟩ := hc.elim_nhds_subcover U fun y hy => (hU y hy).1
  refine ((t.finite_toSet.image fun y => connectedComponentIn S y)).subset ?_
  rintro C ⟨x, hx, rfl⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  exact ⟨y, hyt, connectedComponentIn_eq ((hU y (ht y hyt)).2 ⟨hxy, hx⟩)⟩

/-- **The topology of the assembly** (N56 § 1, (2)): `P` compact, each of its points isolated in
`P` or on a line chart. The isolated points are finitely many; the rest, `P ∖ F`, is compact,
relatively closed in `P`, carries line charts whose trace on `P` already avoids `F`, and has
finitely many components, each relatively open in `P ∖ F`. -/
theorem photon_assembly_topology (hP : IsCompact P)
    (H : ∀ x ∈ P, IsIsolatedPt P x ∨ HasRealLineChart P x) :
    (isolatedPts P).Finite ∧ IsCompact (P \ isolatedPts P) ∧
      P \ isolatedPts P = P ∩ closure (P \ isolatedPts P) ∧
      (∀ x ∈ P \ isolatedPts P, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        (∃ f : ℝ → X, IsEmbedding f ∧ range f = U ∩ P) ∧
        U ∩ (P \ isolatedPts P) = U ∩ P) ∧
      {C : Set X | ∃ x ∈ P \ isolatedPts P,
        C = connectedComponentIn (P \ isolatedPts P) x}.Finite ∧
      ∀ x, ∃ V : Set X, IsOpen V ∧
        V ∩ (P \ isolatedPts P) = connectedComponentIn (P \ isolatedPts P) x :=
  ⟨isolatedPts_finite hP H, isCompact_diff_isolatedPts hP, diff_isolatedPts_eq_inter_closure,
    fun _ hx => hasRealLineChart_diff_isolatedPts H hx,
    finite_connectedComponentIn (isCompact_diff_isolatedPts hP)
      fun _ hx => hasRealLineChart_diff_isolatedPts' H hx,
    exists_isOpen_inter_eq_connectedComponentIn fun _ hx => hasRealLineChart_diff_isolatedPts' H hx⟩

/-- **The title's form**: `P` closed in a compact space (Hausdorffness is not used). Then
moreover `P ∖ F` and each of its components are closed. -/
theorem photon_assembly_topology_of_isClosed [CompactSpace X] (hP : IsClosed P)
    (H : ∀ x ∈ P, IsIsolatedPt P x ∨ HasRealLineChart P x) :
    (isolatedPts P).Finite ∧ IsClosed (P \ isolatedPts P) ∧
      {C : Set X | ∃ x ∈ P \ isolatedPts P,
        C = connectedComponentIn (P \ isolatedPts P) x}.Finite ∧
      ∀ x, IsClosed (connectedComponentIn (P \ isolatedPts P) x) ∧ ∃ V : Set X, IsOpen V ∧
        V ∩ (P \ isolatedPts P) = connectedComponentIn (P \ isolatedPts P) x := by
  obtain ⟨h1, -, -, -, h5, h6⟩ := photon_assembly_topology hP.isCompact H
  exact ⟨h1, isClosed_diff_isolatedPts hP, h5, fun x =>
    ⟨connectedComponentIn_isClosed_of_isClosed (isClosed_diff_isolatedPts hP) x, h6 x⟩⟩

end Topology

/-! ## 2. Short arcs of `ℝP¹` are embedded lines -/

namespace RP1

/-- `ℝP̃¹ → ℝP¹` is injective on an open interval of length `≤ 1`. -/
theorem injOn_proj_Ioo {t₀ δ : ℝ} (hδ : δ ≤ 1 / 2) : InjOn proj (Ioo (t₀ - δ) (t₀ + δ)) := by
  intro s hs t ht hst
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 hst
  have h1 : (n : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
  have h2 : (-1 : ℝ) < n := by linarith [hs.1, hs.2, ht.1, ht.2]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  have : n = 0 := by omega
  rw [hn, this, Int.cast_zero, add_zero]

/-- An open embedding `φ : ℝ → ℝ` with values in an interval of length `≤ 1`, followed by the
projection, is an open embedding `ℝ → ℝP¹`. -/
theorem isOpenEmbedding_proj_comp {φ : ℝ → ℝ} (hφ : IsOpenEmbedding φ) {t₀ δ : ℝ}
    (hδ : δ ≤ 1 / 2) (hr : range φ ⊆ Ioo (t₀ - δ) (t₀ + δ)) : IsOpenEmbedding (proj ∘ φ) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_proj.comp hφ.continuous)
    (fun a b hab => hφ.injective (injOn_proj_Ioo hδ (hr (mem_range_self a))
      (hr (mem_range_self b)) hab))
    (isOpenMap_proj.comp hφ.isOpenMap)

/-- The interval `(t₀ - δ, t₀ + δ)` parametrised by `ℝ`: `s ↦ t₀ + δ s / (1 + |s|)`. -/
def lineParam (t₀ δ s : ℝ) : ℝ := t₀ + δ * (orderIsoIooNegOneOne ℝ s : ℝ)

theorem isOpenEmbedding_lineParam {t₀ δ : ℝ} (hδ : 0 < δ) :
    IsOpenEmbedding (lineParam t₀ δ) := by
  have h0 : IsOpenEmbedding (fun s => (orderIsoIooNegOneOne ℝ s : ℝ)) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding
  have h1 : IsOpenEmbedding (fun u : ℝ => t₀ + δ * u) :=
    ((Homeomorph.mulLeft₀ δ hδ.ne').trans (Homeomorph.addLeft t₀)).isOpenEmbedding
  exact h1.comp h0

theorem range_lineParam {t₀ δ : ℝ} (hδ : 0 < δ) :
    range (lineParam t₀ δ) = Ioo (t₀ - δ) (t₀ + δ) := by
  have h1 : range (fun s => (orderIsoIooNegOneOne ℝ s : ℝ)) = Ioo (-1) 1 := by
    rw [show (fun s => (orderIsoIooNegOneOne ℝ s : ℝ)) =
      Subtype.val ∘ orderIsoIooNegOneOne ℝ from rfl, range_comp,
      (orderIsoIooNegOneOne ℝ).surjective.range_eq, image_univ, Subtype.range_coe]
  ext t
  simp only [lineParam, mem_range, mem_Ioo]
  constructor
  · rintro ⟨s, rfl⟩
    have := (orderIsoIooNegOneOne ℝ s).2
    constructor <;> nlinarith [this.1, this.2]
  · rintro ⟨h1', h2'⟩
    have : (t - t₀) / δ ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · rw [lt_div_iff₀ hδ]; linarith
      · rw [div_lt_iff₀ hδ]; linarith
    rw [← h1] at this
    obtain ⟨s, hs⟩ := this
    refine ⟨s, ?_⟩
    simp only at hs
    rw [hs]
    field_simp
    ring

theorem isOpenEmbedding_proj_lineParam {t₀ δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    IsOpenEmbedding (proj ∘ lineParam t₀ δ) :=
  isOpenEmbedding_proj_comp (isOpenEmbedding_lineParam hδ) hδ' (range_lineParam hδ).subset

end RP1

/-! ## 3. A regular photon has a line chart -/

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

theorem notMem_sing_of_mem_chart_source {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas)
    {y : M} (hy : y ∈ e.source) : y ∉ A.sing := by
  have : y ∈ support A.atlas := mem_support.2 ⟨e, he, hy⟩
  rw [A.support_eq] at this
  exact this

/-- **On the source of one chart, the photon part is read in that chart** (l.1866–1867, « in every
HS-chart »: one chart suffices). -/
theorem mem_photonPart_iff_of_mem_chart_source {e : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) {y : M} (hy : y ∈ e.source) :
    y ∈ A.photonPart ↔ e y ∈ HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus := by
  rw [mem_photonPart_iff_of_notMem_sing (notMem_sing_of_mem_chart_source he hy)]
  refine ⟨fun h => h e he hy, fun h e' he' hy' => ?_⟩
  rw [mem_union, HS.mem_piece_iff_region, HS.mem_piece_iff_region, A.region_chart_eq he he' hy hy']
  rwa [mem_union, HS.mem_piece_iff_region, HS.mem_piece_iff_region] at h

/-- The line chart at a regular photon read in a chart `e` in a piece `P` homeomorphic to
`ℝP¹`, the other photon piece `Q` closed and disjoint from it. -/
theorem hasRealLineChart_photonPart_of_piece {P Q : HSPiece} (H : RP1 ≃ₜ HS.piece 2 P)
    (hPQ : HS.piece 2 P ∪ HS.piece 2 Q = HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus)
    (hdisj : Disjoint (HS.piece 2 P) (HS.piece 2 Q)) (hQ : IsClosed (HS.piece 2 Q))
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) {x : M} (hx : x ∈ e.source)
    (hxP : e x ∈ HS.piece 2 P) : HasRealLineChart A.photonPart x := by
  set c : ℝ → HS 2 := fun t => (H (RP1.proj t) : HS 2)
  have hc : Continuous c := continuous_subtype_val.comp (H.continuous.comp RP1.continuous_proj)
  obtain ⟨t₀, ht₀⟩ := RP1.proj_surjective (H.symm ⟨e x, hxP⟩)
  have hct₀ : c t₀ = e x := by simp [c, ht₀]
  have hpre : c ⁻¹' e.target ∈ 𝓝 t₀ :=
    hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (hct₀ ▸ e.map_source hx))
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.1 hpre
  set δ := min δ' (1 / 2)
  have hδ : 0 < δ := lt_min hδ' (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ3 : δ ≤ δ' := min_le_left _ _
  have hIoo : Ioo (t₀ - δ) (t₀ + δ) ⊆ c ⁻¹' e.target := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hOE := RP1.isOpenEmbedding_proj_lineParam (t₀ := t₀) hδ hδ2
  set g : ℝ → HS 2 := fun s => c (RP1.lineParam t₀ δ s)
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp (H.isEmbedding.comp hOE.isEmbedding)
  have hgT : ∀ s, g s ∈ e.target := fun s =>
    hIoo ((RP1.range_lineParam hδ).subset (mem_range_self s))
  set O : Set (HS.piece 2 P) := H '' range (RP1.proj ∘ RP1.lineParam t₀ δ) with hO_def
  have hO : IsOpen O := H.isOpenMap _ hOE.isOpen_range
  obtain ⟨V₁, hV₁, hV₁O⟩ := isOpen_induced_iff.1 hO
  have hrg : range g = Subtype.val '' O := by
    rw [hO_def, ← range_comp, ← range_comp]; rfl
  have hVg : (V₁ ∩ (HS.piece 2 Q)ᶜ) ∩ (HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus) = range g := by
    rw [hrg, ← hV₁O, Subtype.image_preimage_coe, ← hPQ]
    ext σ
    simp only [mem_inter_iff, mem_compl_iff, mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
      · exact ⟨h3, h1⟩
      · exact absurd h3 h2
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, fun h => hdisj.ne_of_mem h1 h rfl⟩, Or.inl h1⟩
  have hV : IsOpen (V₁ ∩ (HS.piece 2 Q)ᶜ) := hV₁.inter hQ.isOpen_compl
  have hxr : e x ∈ range g := by
    obtain ⟨s, hs⟩ : t₀ ∈ range (RP1.lineParam t₀ δ) := by
      rw [RP1.range_lineParam hδ]; constructor <;> linarith
    exact ⟨s, by simp only [g, hs, hct₀]⟩
  have hxV : e x ∈ V₁ ∩ (HS.piece 2 Q)ᶜ := by
    rw [← hVg] at hxr; exact hxr.1
  refine ⟨e.source ∩ e ⁻¹' (V₁ ∩ (HS.piece 2 Q)ᶜ), e.isOpen_inter_preimage hV,
    ⟨hx, hxV⟩, fun s => e.symm (g s), ?_, ?_⟩
  · exact e.symm.isOpenEmbedding_restrict.isEmbedding.comp (hg.codRestrict _ hgT)
  · ext y
    constructor
    · rintro ⟨s, rfl⟩
      have hs := hgT s
      have hsrc : e.symm (g s) ∈ e.source := e.map_target hs
      have hgs : g s ∈ (V₁ ∩ (HS.piece 2 Q)ᶜ) ∩ (HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus) := by
        rw [hVg]; exact mem_range_self s
      refine ⟨⟨hsrc, ?_⟩, ?_⟩
      · rw [mem_preimage, e.right_inv hs]; exact hgs.1
      · rw [mem_photonPart_iff_of_mem_chart_source he hsrc, e.right_inv hs]; exact hgs.2
    · rintro ⟨⟨hy, hyV⟩, hph⟩
      have : e y ∈ range g := by
        rw [← hVg]; exact ⟨hyV, (mem_photonPart_iff_of_mem_chart_source he hy).1 hph⟩
      obtain ⟨s, hs⟩ := this
      exact ⟨s, by simp only [hs, e.left_inv hy]⟩

/-- **(1) A regular photon has a line chart** (N56 § 1): for `x ∉ 𝒮` a photon, an open `U ∋ x`
and an embedding `f : ℝ → M` with `range f = U ∩ 𝒫`. No Hausdorffness, no compactness. -/
theorem hasRealLineChart_photonPart {x : M} (hx : x ∉ A.sing) (hph : x ∈ A.photonPart) :
    HasRealLineChart A.photonPart x := by
  obtain ⟨e, he, hxe⟩ := A.exists_chart hx
  rcases (mem_photonPart_iff_of_mem_chart_source he hxe).1 hph with h | h
  · exact hasRealLineChart_photonPart_of_piece rp1ToBdPlus rfl
      (HS.pairwise_disjoint_piece (by decide)) HS.isClosed_bdMinus he hxe h
  · exact hasRealLineChart_photonPart_of_piece rp1ToBdMinus (union_comm _ _)
      (HS.pairwise_disjoint_piece (by decide)) HS.isClosed_bdPlus he hxe h

/-- **(3) The photons of a structure without singular photon satisfy the dichotomy of (2)** (every
point on a line chart; « `A.sing = ∅` » weakened to « no singular photon »). -/
theorem photonPart_dichotomy (hA : Disjoint A.photonPart A.sing) :
    ∀ x ∈ A.photonPart, IsIsolatedPt A.photonPart x ∨ HasRealLineChart A.photonPart x :=
  fun _ hx => Or.inr (hasRealLineChart_photonPart (hA.notMem_of_mem_left hx) hx)

/-- **(3) The regular assembly**: on a compact space, if no photon is singular, the photon part
has no isolated point, is a line near each of its points, and has finitely many components, each
closed and relatively open. -/
theorem photonPart_regular_topology [CompactSpace M] (hA : Disjoint A.photonPart A.sing) :
    isolatedPts A.photonPart = ∅ ∧
      (∀ x ∈ A.photonPart, HasRealLineChart A.photonPart x) ∧
      {C : Set M | ∃ x ∈ A.photonPart, C = connectedComponentIn A.photonPart x}.Finite ∧
      ∀ x, IsClosed (connectedComponentIn A.photonPart x) ∧ ∃ V : Set M, IsOpen V ∧
        V ∩ A.photonPart = connectedComponentIn A.photonPart x := by
  have hL : ∀ x ∈ A.photonPart, HasRealLineChart A.photonPart x :=
    fun _ hx => hasRealLineChart_photonPart (hA.notMem_of_mem_left hx) hx
  refine ⟨eq_empty_of_forall_notMem fun x hx => (hL x hx.1).nonisolated hx.2, hL,
    finite_connectedComponentIn A.isClosed_photonPart.isCompact hL, fun x =>
    ⟨connectedComponentIn_isClosed_of_isClosed A.isClosed_photonPart x,
      exists_isOpen_inter_eq_connectedComponentIn hL x⟩⟩

/-- **(3), the title's form** (`A.sing = ∅`). -/
theorem photonPart_regular_topology_of_sing_eq_empty [CompactSpace M] (hA : A.sing = ∅) :
    isolatedPts A.photonPart = ∅ ∧
      (∀ x ∈ A.photonPart, HasRealLineChart A.photonPart x) ∧
      {C : Set M | ∃ x ∈ A.photonPart, C = connectedComponentIn A.photonPart x}.Finite ∧
      ∀ x, IsClosed (connectedComponentIn A.photonPart x) ∧ ∃ V : Set M, IsOpen V ∧
        V ∩ A.photonPart = connectedComponentIn A.photonPart x :=
  photonPart_regular_topology (by rw [hA]; exact disjoint_empty _)

end SingularHSStructure

/-! ## 4. The instance `HS²` -/

/-- A piece homeomorphic to `ℝP¹`, closed and disjoint from a closed piece `Q`, is the component
in `P ∪ Q` of each of its points. -/
theorem connectedComponentIn_piece_union {P Q : HSPiece} (H : RP1 ≃ₜ HS.piece 2 P)
    (hP : IsClosed (HS.piece 2 P)) (hQ : IsClosed (HS.piece 2 Q))
    (hdisj : Disjoint (HS.piece 2 P) (HS.piece 2 Q)) {x : HS 2} (hx : x ∈ HS.piece 2 P) :
    connectedComponentIn (HS.piece 2 P ∪ HS.piece 2 Q) x = HS.piece 2 P := by
  have hxU : x ∈ HS.piece 2 P ∪ HS.piece 2 Q := Or.inl hx
  have hrange : range (fun t => (H (RP1.proj t) : HS 2)) = HS.piece 2 P := by
    ext σ
    constructor
    · rintro ⟨t, rfl⟩; exact (H _).2
    · intro hσ
      obtain ⟨t, ht⟩ := RP1.proj_surjective (H.symm ⟨σ, hσ⟩)
      exact ⟨t, by simp [ht]⟩
  refine Subset.antisymm ?_ ?_
  · rcases (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn)
      _ _ hP hQ (connectedComponentIn_subset _ _)
      (by rw [hdisj.inter_eq, inter_empty]) with h | h
    · exact h
    · exact absurd (h (mem_connectedComponentIn hxU)) (hdisj.notMem_of_mem_left hx)
  · have hx' : x ∈ range (fun t => (H (RP1.proj t) : HS 2)) := by rw [hrange]; exact hx
    have hsub : range (fun t => (H (RP1.proj t) : HS 2)) ⊆ HS.piece 2 P ∪ HS.piece 2 Q := by
      rw [hrange]; exact subset_union_left
    have := (isPreconnected_range (continuous_subtype_val.comp
      (H.continuous.comp RP1.continuous_proj))).subset_connectedComponentIn hx' hsub
    have hr' : range (Subtype.val ∘ ⇑H ∘ RP1.proj) = HS.piece 2 P := hrange
    rwa [hr'] at this

theorem piece_bdPlus_ne_bdMinus : HS.piece 2 .bdPlus ≠ HS.piece 2 .bdMinus := fun h => by
  have h1 : ((rp1ToBdPlus 1 : HS.piece 2 .bdPlus) : HS 2) ∈ HS.piece 2 .bdMinus :=
    h ▸ (rp1ToBdPlus 1).2
  exact (HS.pairwise_disjoint_piece (by decide : HSPiece.bdPlus ≠ .bdMinus)).notMem_of_mem_left
    (rp1ToBdPlus 1).2 h1

/-- **Instance (`HS²`)**: the photon part `∂ℍ²₊ ∪ ∂ℍ²₋` of `HS²` has no isolated point, a line
chart at each of its points, and exactly two components, `∂ℍ²₊` and `∂ℍ²₋`. -/
theorem photonPart_hs2_topology :
    isolatedPts (SingularHSStructure.ofHSSurface (HS 2)).photonPart = ∅ ∧
      (∀ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).photonPart,
        HasRealLineChart (SingularHSStructure.ofHSSurface (HS 2)).photonPart x) ∧
      {C : Set (HS 2) | ∃ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).photonPart,
        C = connectedComponentIn (SingularHSStructure.ofHSSurface (HS 2)).photonPart x} =
        {HS.piece 2 .bdPlus, HS.piece 2 .bdMinus} ∧
      {C : Set (HS 2) | ∃ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).photonPart,
        C = connectedComponentIn (SingularHSStructure.ofHSSurface (HS 2)).photonPart x}.ncard
        = 2 := by
  obtain ⟨h1, h2, -, -⟩ :=
    (SingularHSStructure.ofHSSurface (HS 2)).photonPart_regular_topology_of_sing_eq_empty rfl
  have hdisj := HS.pairwise_disjoint_piece (d := 2) (by decide : HSPiece.bdPlus ≠ .bdMinus)
  have hC : {C : Set (HS 2) | ∃ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).photonPart,
      C = connectedComponentIn (SingularHSStructure.ofHSSurface (HS 2)).photonPart x} =
      {HS.piece 2 .bdPlus, HS.piece 2 .bdMinus} := by
    rw [SingularHSStructure.photonPart_ofHSSurface_hs2]
    ext C
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl (connectedComponentIn_piece_union rp1ToBdPlus HS.isClosed_bdPlus
          HS.isClosed_bdMinus hdisj hx)
      · right
        rw [union_comm]
        exact connectedComponentIn_piece_union rp1ToBdMinus HS.isClosed_bdMinus
          HS.isClosed_bdPlus hdisj.symm hx
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl (rp1ToBdPlus 1).2, (connectedComponentIn_piece_union rp1ToBdPlus
          HS.isClosed_bdPlus HS.isClosed_bdMinus hdisj (rp1ToBdPlus 1).2).symm⟩
      · refine ⟨_, Or.inr (rp1ToBdMinus 1).2, ?_⟩
        rw [union_comm]
        exact (connectedComponentIn_piece_union rp1ToBdMinus HS.isClosed_bdMinus
          HS.isClosed_bdPlus hdisj.symm (rp1ToBdMinus 1).2).symm
  exact ⟨h1, h2, hC, by rw [hC, ncard_pair piece_bdPlus_ne_bdMinus]⟩



/-- `s ↦ arctan s / π`, an open embedding `ℝ → (−1/2, 1/2)`. -/
theorem isOpenEmbedding_arctan_div_pi : IsOpenEmbedding fun s : ℝ => Real.arctan s / π := by
  have h0 : IsOpenEmbedding Real.arctan :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  have h1 : IsOpenEmbedding (fun u : ℝ => π⁻¹ * u) :=
    (Homeomorph.mulLeft₀ π⁻¹ (inv_ne_zero Real.pi_pos.ne')).isOpenEmbedding
  have : (fun s : ℝ => Real.arctan s / π) = (fun u : ℝ => π⁻¹ * u) ∘ Real.arctan := by
    funext s; simp only [comp_apply]; rw [div_eq_inv_mul]
  rw [this]
  exact h1.comp h0

theorem arctan_div_pi_mem (s : ℝ) : Real.arctan s / π ∈ Ioo (0 - 1 / 2 : ℝ) (0 + 1 / 2) := by
  have h1 := Real.neg_pi_div_two_lt_arctan s
  have h2 := Real.arctan_lt_pi_div_two s
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

theorem proj_ne_proj_half {t : ℝ} (ht : t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    RP1.proj t ≠ RP1.proj (1 / 2) := fun h => by
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 h
  have h1 : (n : ℝ) < 0 := by linarith [ht.2]
  have h2 : (-1 : ℝ) < n := by linarith [ht.1]
  have h1' : n < 0 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  omega

/-- **Instance of (1) at a concrete photon of `HS²`**: at `x₀ = rp1ToBdPlus (proj 0) ∈ ∂ℍ²₊`, the
open set `U₀ = HS² ∖ (∂ℍ²₋ ∪ {rp1ToBdPlus (proj (1/2))})` and the embedding
`f₀ s = rp1ToBdPlus (proj (arctan s / π))` have `range f₀ = U₀ ∩ 𝒫(HS²)`. -/
theorem hs2_photon_lineChart_explicit :
    IsOpen (HS.piece 2 .bdMinus ∪ {(rp1ToBdPlus (RP1.proj (1 / 2)) : HS 2)})ᶜ ∧
      (rp1ToBdPlus (RP1.proj 0) : HS 2) ∈
        (HS.piece 2 .bdMinus ∪ {(rp1ToBdPlus (RP1.proj (1 / 2)) : HS 2)})ᶜ ∧
      IsEmbedding (fun s : ℝ => (rp1ToBdPlus (RP1.proj (Real.arctan s / π)) : HS 2)) ∧
      range (fun s : ℝ => (rp1ToBdPlus (RP1.proj (Real.arctan s / π)) : HS 2)) =
        (HS.piece 2 .bdMinus ∪ {(rp1ToBdPlus (RP1.proj (1 / 2)) : HS 2)})ᶜ ∩
          (SingularHSStructure.ofHSSurface (HS 2)).photonPart := by
  have hdisj := HS.pairwise_disjoint_piece (d := 2) (by decide : HSPiece.bdPlus ≠ .bdMinus)
  have hinj : Injective fun w : RP1 => (rp1ToBdPlus w : HS 2) :=
    Subtype.val_injective.comp rp1ToBdPlus.injective
  have hpt : ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      (rp1ToBdPlus (RP1.proj t) : HS 2) ∈
        (HS.piece 2 .bdMinus ∪ {(rp1ToBdPlus (RP1.proj (1 / 2)) : HS 2)})ᶜ := by
    intro t ht
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or]
    exact ⟨hdisj.notMem_of_mem_left (rp1ToBdPlus _).2,
      fun h => proj_ne_proj_half ht (hinj h)⟩
  have hmem : ∀ s : ℝ, Real.arctan s / π ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := fun s => by
    have := arctan_div_pi_mem s
    simpa using this
  refine ⟨(HS.isClosed_bdMinus.union isClosed_singleton).isOpen_compl,
    hpt 0 ⟨by norm_num, by norm_num⟩,
    IsEmbedding.subtypeVal.comp (rp1ToBdPlus.isEmbedding.comp
      (RP1.isOpenEmbedding_proj_comp isOpenEmbedding_arctan_div_pi (t₀ := 0) le_rfl
        (range_subset_iff.2 arctan_div_pi_mem)).isEmbedding), ?_⟩
  rw [SingularHSStructure.photonPart_ofHSSurface_hs2]
  ext σ
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨hpt _ (hmem s), Or.inl (rp1ToBdPlus _).2⟩
  · rintro ⟨hU, hP⟩
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hU
    have hσ : σ ∈ HS.piece 2 .bdPlus := hP.resolve_right hU.1
    obtain ⟨t, ht⟩ := RP1.proj_surjective (rp1ToBdPlus.symm ⟨σ, hσ⟩)
    set t' := t - round t with ht'_def
    have hpt' : RP1.proj t' = RP1.proj t :=
      RP1.proj_eq_proj_iff.2 ⟨-round t, by rw [ht'_def]; push_cast; ring⟩
    have hσt : (rp1ToBdPlus (RP1.proj t') : HS 2) = σ := by
      rw [hpt', ht]; simp
    have habs := abs_sub_round t
    rw [← ht'_def] at habs
    have hlt : t' ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
      rcases abs_le.1 habs with ⟨h1, h2⟩
      refine ⟨lt_of_le_of_ne h1 fun h => hU.2 ?_, lt_of_le_of_ne h2 fun h => hU.2 ?_⟩
      · rw [← hσt, ← h]
        congr 2
        exact RP1.proj_eq_proj_iff.2 ⟨-1, by push_cast; ring⟩
      · rw [← hσt, h]
    refine ⟨Real.tan (π * t'), ?_⟩
    have hπ := Real.pi_pos
    have h1 : -(π / 2) < π * t' := by nlinarith [hlt.1]
    have h2 : π * t' < π / 2 := by nlinarith [hlt.2]
    show (rp1ToBdPlus (RP1.proj (arctan (tan (π * t')) / π)) : HS 2) = σ
    rw [Real.arctan_tan h1 h2, mul_div_cancel_left₀ _ hπ.ne']
    exact hσt

end GX
