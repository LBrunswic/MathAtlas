import GX.BBS.HSHyphypNonPositive
import GX.BBS.HSPhotonGlobal
import GX.Topology.EndsFrontier

/-!
# The frontier of a region of a singular HS-surface: connected for a disc, two ends for an annulus

Target `T-bbs-region-frontier` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N62 § 4), HS part, on `GX.Topology.EndsFrontier`. **No label is marked**: these are
facts used in the first paragraph of the printed proof of `bbsprop:hyphyp`, not the proposition.
`papers/bbs/legacy/labeled/colI_v1.tex` l.2036 and l.2066–2070 (line breaks dropped):

> Every de Sitter region is homeomorphic to the  annulus, the disk or the sphere. (l.2036)
>
> If $T$ is a disk, we are done. Hence we can assume that $T$ is homeomorphic to the annulus.
> Inverting the time if necessary we also can assume that $H$ is a past hyperbolic component. Let
> $C'$ be the other connected boundary component of $T$, \textit{i.e.} its future boundary. If $C'$
> is an extreme BTZ-like singularity, the proposition is proved. Hence we are reduced to the case
> where $C'$ is a circle of photons. (l.2066–2070)

## Main declarations (all proved, 0 `sorry`)

Names in `GX.RegionFrontier`; `𝒫 = A.photonPart`; « disc » and « annulus » are
`GX.IsOpenDisk` and `GX.IsOpenAnnulus` (DEC-293); the ends `annulusEnds U` and
`componentsMeeting 𝒫 F` (the connected components of `𝒫` met by `F`) are those of
`GX.EndsFrontier`.
* **The frontier is in `𝒫`.** `IsRegion.frontier_subset`: for every region (de Sitter or hyperbolic)
  of a singular HS-surface. `frontier_hypCompletion_subset_photonPart`: for the completion `H̄`
  (l.1941–1942, DEC-314 (b)), open or not.
* **Any open set `U` with compact closure and `frontier U ⊆ 𝒫`.** `IsOpenDisk.frontier_photon`: a
  disc has a connected non-empty frontier, in one component of `𝒫`; `IsOpenDisk.frontier_eq`: a
  component of `𝒫` inside its frontier is the whole of it. `IsOpenAnnulus.frontier_photon`: an
  annulus has `frontier U = E ∪ E'`, the two ends, each in one component of `𝒫`;
  `IsOpenAnnulus.encard_le_two`: at most two components are met. `IsOpenAnnulus.other_boundary`:
  « the other connected boundary component ». `IsOpenAnnulus.ends_eq_pair`: an annulus that reaches
  two components of `𝒫` has exactly these as ends.
* **The regions of a compact singular HS-surface.** `IsRegion.disk`, `IsRegion.annulus`,
  `IsRegion.annulus_encard_le_two`; with the adjacency of DEC-314 (a)
  (`GX.PosposBothAssembly.IsAdjacentAlong`): `frontier_dsRegion_disk_eq`,
  `dsRegion_other_boundary` (l.2068), `dsRegion_ends_eq_pair`.
* **The completion.** `subset_frontier_hypCompletion`: the circle of adjacency is in `frontier H̄`
  (the cuspidal points added to `H` are isolated photons); `frontier_hypCompletion_disk_eq`: if `H̄`
  is an open disc, `frontier H̄` is the circle of adjacency.
* **Instances.** `hs2_hypPlus` (`ℍ²₊`, frontier `∂ℍ²₊`), `hs2_deSitter` (`dS²`, ends `∂ℍ²₊` and
  `∂ℍ²₋`), `hs2_adjacent`; `btz_disk_frontier` (a disc de Sitter region with a BTZ-like point);
  `extreme_ends` (an annulus de Sitter region with ends a circle of photons and an extreme BTZ-like
  point, and a disc `H̄ ≠ H`); `exists_suspension_types` (such circles exist).

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| « positive, causal singular HS-surface » (l.2058) | ⚠ weakened: `IsSingularHSSurface`; neither positivity nor causality is used |
| « closed (compact without boundary) connected » (l.1862) | ⚠ weakened: `CompactSpace` for the regions, not connected; compact closure for a general `U`; nothing compact for `frontier ⊆ 𝒫` |
| « $T$ is a disk », « homeomorphic to the annulus » | ✓ hypotheses, in the reading of DEC-293; that every region is one of them or a sphere (l.2036) is not claimed |
| « adjacent to a hyperbolic region $H$ along a circle of photons $C$ » (l.2059) | ⚠ weakened: DEC-314 (a), `IsAdjacentAlong`; the corollaries on `T` do not assume that `H` is a hyperbolic region (any set `H` will do), those on `H̄` do |
| « the other connected boundary component of $T$ » (l.2068) | ⚠ reading: the other end; it exists as a second component of the frontier unless `frontier T = C`, an alternative kept in the conclusion |
| « H̄ » | ✓ DEC-314 (b), `hypCompletion`; `H̄` open is part of `IsOpenDisk H̄`, a hypothesis |

## SCOPE (disclosed)

* **(a)** `dsRegion_other_boundary` keeps the case `frontier T = C`, both ends of `T` reaching the
  same circle `C`; for a general annulus it occurs (`GX.EndsFrontier.onePoint_ends_equal`).
  The text has what excludes it: a closed annulus around `C` with one hyperbolic side and one de
  Sitter side (l.1898–1908), asserted there without proof; if `frontier T = C`, that collar leaves
  `T` a single end, so `T` is not an annulus. (L.1888–1890 describes the boundary of a de Sitter
  region, circles of photons and finitely many points, but does not count the circles.) l.2068 omits
  only this deduction. Neither the collar nor the exclusion is proved here.
* **(b)** The other end `Z'` lies in a component of `𝒫`; that it is that whole component (a circle
  or an isolated photon) is not proved, except when a second component is known to be in the
  frontier (`IsOpenAnnulus.ends_eq_pair`, `dsRegion_ends_eq_pair`).
* **(c)** « *i.e.* its future boundary » (l.2068–2069) is not treated: no sign is attached to an
  end.
* **(d)** `bbsprop:hyphyp` and `bbsthm:thierry` are not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; the strict
`GX.BBS.HSHyphypNonPositive` and `GX.BBS.HSPhotonGlobal`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

namespace RegionFrontier

open GX.HyphypNonPositive GX.PosposBothAssembly EndsFrontier

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-! ## 1. The frontier of a region lies in the photon part -/

/-- A set disjoint from the three open parts is in the photon part. -/
theorem subset_photonPart {F : Set M} (h : ∀ b, Disjoint F (A.hypPart b))
    (h' : Disjoint F A.dsPart) : F ⊆ A.photonPart := by
  intro x hx
  rcases A.mem_parts x with hp | hp | hp | hp
  · exact absurd hp (Set.disjoint_left.1 (h true) hx)
  · exact absurd hp (Set.disjoint_left.1 (h false) hx)
  · exact absurd hp (Set.disjoint_left.1 h' hx)
  · exact hp

/-- **The frontier of a de Sitter region lies in the photon part**, on a locally connected space. -/
theorem frontier_dsRegion_subset_photonPart [LocallyConnectedSpace M] {T : Set M}
    (hT : T ∈ A.dsRegions) : frontier T ⊆ A.photonPart := by
  obtain ⟨x, -, rfl⟩ := hT
  refine subset_photonPart (fun b => ?_) (disjoint_frontier_connectedComponentIn A.isOpen_dsPart x)
  exact (((A.disjoint_hypPart_dsPart b).symm.mono_left
    (connectedComponentIn_subset _ _)).closure_left (A.isOpen_hypPart b)).mono_left
      frontier_subset_closure

/-- **The frontier of a hyperbolic region lies in the photon part**, on a locally connected space.
-/
theorem frontier_hypRegion_subset_photonPart [LocallyConnectedSpace M] {b : Bool} {H : Set M}
    (hH : H ∈ A.hypRegions b) : frontier H ⊆ A.photonPart := by
  obtain ⟨x, -, rfl⟩ := hH
  refine subset_photonPart (fun b' => ?_) ?_
  · by_cases hb : b' = b
    · subst hb
      exact disjoint_frontier_connectedComponentIn (A.isOpen_hypPart b') x
    · have hd : Disjoint (A.hypPart b) (A.hypPart b') := by
        cases b <;> cases b'
        · exact absurd rfl hb
        · exact A.disjoint_hypPart.symm
        · exact A.disjoint_hypPart
        · exact absurd rfl hb
      exact ((hd.mono_left (connectedComponentIn_subset _ _)).closure_left
        (A.isOpen_hypPart b')).mono_left frontier_subset_closure
  · exact (((A.disjoint_hypPart_dsPart b).mono_left
      (connectedComponentIn_subset _ _)).closure_left A.isOpen_dsPart).mono_left
        frontier_subset_closure

/-- Photons are not in a hyperbolic region. -/
theorem disjoint_photonPart_of_mem_hypRegions {b : Bool} {H : Set M} (hH : H ∈ A.hypRegions b) :
    Disjoint H A.photonPart := by
  obtain ⟨x, -, rfl⟩ := hH
  refine Set.disjoint_left.2 fun y hy hp => hp (Or.inl ?_)
  have := connectedComponentIn_subset _ _ hy
  cases b
  · exact Or.inr this
  · exact Or.inl this

/-- **The frontier of `H̄` lies in the photon part** (`H̄` the completion of l.1941–1942, DEC-314
(b)), `H̄` open or not. -/
theorem frontier_hypCompletion_subset_photonPart [LocallyConnectedSpace M] {b : Bool} {H : Set M}
    (hH : H ∈ A.hypRegions b) : frontier (hypCompletion A H) ⊆ A.photonPart :=
  (frontier_subset_of_subset_closure (A.isOpen_of_mem_hypRegions hH) (subset_hypCompletion H)
    (union_subset subset_closure fun _ hx => hx.1)).trans (frontier_hypRegion_subset_photonPart hH)

/-- The part of the photon part in the closure of a de Sitter region is in its frontier. -/
theorem subset_frontier_dsRegion [LocallyConnectedSpace M] {T Z : Set M} (hT : T ∈ A.dsRegions)
    (hZ : Z ⊆ A.photonPart) (hZT : Z ⊆ closure T) : Z ⊆ frontier T := by
  rw [(A.isOpen_of_mem_dsRegions hT).frontier_eq]
  exact fun x hx => ⟨hZT hx,
    Set.disjoint_right.1 (disjoint_photonPart_of_mem_dsRegions hT) (hZ hx)⟩

/-- The part of the photon part in the closure of a hyperbolic region is in its frontier. -/
theorem subset_frontier_hypRegion [LocallyConnectedSpace M] {b : Bool} {H Z : Set M}
    (hH : H ∈ A.hypRegions b) (hZ : Z ⊆ A.photonPart) (hZH : Z ⊆ closure H) : Z ⊆ frontier H := by
  rw [(A.isOpen_of_mem_hypRegions hH).frontier_eq]
  exact fun x hx => ⟨hZH hx,
    Set.disjoint_right.1 (disjoint_photonPart_of_mem_hypRegions hH) (hZ hx)⟩

/-! ## 2. Open discs and annuli whose frontier lies in the photon part -/

section General

variable [T2Space M] {U Z Z₁ Z₂ : Set M}

/-- **An open disc with frontier in the photon part**: the frontier is connected and non-empty, and
lies in one connected component of `𝒫`, the only one it meets. `U` need not be a region. -/
theorem IsOpenDisk.frontier_photon (hU : IsOpenDisk U) (hc : IsCompact (closure U))
    (hP : frontier U ⊆ A.photonPart) :
    IsConnected (frontier U) ∧ ∃ x ∈ A.photonPart,
      componentsMeeting A.photonPart (frontier U) = {connectedComponentIn A.photonPart x} ∧
        frontier U ⊆ connectedComponentIn A.photonPart x := by
  have h := isConnected_frontier_of_disk hU.1 hc hU.2
  obtain ⟨C, hC, hsub⟩ := exists_componentsMeeting_eq_singleton h hP
  obtain ⟨x, hx, rfl⟩ : C ∈ componentsMeeting A.photonPart (frontier U) := hC ▸ rfl
  exact ⟨h, x, hx.2, hC, hsub⟩

/-- **An open disc and a component of `𝒫`**: a connected component `Z` of `𝒫` contained in the
frontier of an open disc `U`, `frontier U ⊆ 𝒫`, is the whole frontier. -/
theorem IsOpenDisk.frontier_eq (hU : IsOpenDisk U) (hc : IsCompact (closure U))
    (hP : frontier U ⊆ A.photonPart)
    (hZ : ∃ x ∈ A.photonPart, Z = connectedComponentIn A.photonPart x) (hZU : Z ⊆ frontier U) :
    frontier U = Z :=
  eq_of_component_subset (isConnected_frontier_of_disk hU.1 hc hU.2).isPreconnected hP hZ hZU

/-- **An open annulus with frontier in the photon part**: `frontier U = E ∪ E'`, `E` and `E'` the
two ends, compact, connected and non-empty, each in one connected component of `𝒫`; the frontier
meets these components and no other (one if they are equal, two otherwise). `U` need not be a
region. -/
theorem IsOpenAnnulus.frontier_photon (hU : IsOpenAnnulus U) (hc : IsCompact (closure U))
    (hP : frontier U ⊆ A.photonPart) :
    ∃ E E' : Set M, annulusEnds U = {E, E'} ∧ IsCompact E ∧ IsConnected E ∧ IsCompact E' ∧
      IsConnected E' ∧ frontier U = E ∪ E' ∧ ∃ x ∈ A.photonPart, ∃ y ∈ A.photonPart,
        E ⊆ connectedComponentIn A.photonPart x ∧ E' ⊆ connectedComponentIn A.photonPart y ∧
        componentsMeeting A.photonPart (frontier U) =
          {connectedComponentIn A.photonPart x, connectedComponentIn A.photonPart y} := by
  obtain ⟨E, E', h1, h2, h3, h4, h5, h6⟩ := exists_annulus_ends hU.1 hc hU.2
  obtain ⟨C, hC, hEC⟩ :=
    exists_componentsMeeting_eq_singleton h3 (subset_union_left.trans (h6 ▸ hP))
  obtain ⟨D, hD, hED⟩ :=
    exists_componentsMeeting_eq_singleton h5 (subset_union_right.trans (h6 ▸ hP))
  obtain ⟨x, hx, rfl⟩ : C ∈ componentsMeeting A.photonPart E := hC ▸ rfl
  obtain ⟨y, hy, rfl⟩ : D ∈ componentsMeeting A.photonPart E' := hD ▸ rfl
  exact ⟨E, E', h1, h2, h3, h4, h5, h6, x, hx.2, y, hy.2, hEC, hED, by
    rw [h6, componentsMeeting_union, hC, hD, singleton_union]⟩

/-- **At most two components of `𝒫`** are met by the frontier of an open annulus. -/
theorem IsOpenAnnulus.encard_le_two (hU : IsOpenAnnulus U) (hc : IsCompact (closure U))
    (hP : frontier U ⊆ A.photonPart) :
    (componentsMeeting A.photonPart (frontier U)).encard ≤ 2 := by
  obtain ⟨E, E', -, -, -, -, -, -, x, -, y, -, -, -, h⟩ :=
    IsOpenAnnulus.frontier_photon hU hc hP
  rw [h]
  refine (encard_insert_le _ _).trans ?_
  rw [encard_singleton, one_add_one_eq_two]

/-- **« the other connected boundary component »** (l.2068), `U` an open annulus with frontier in
the photon part and `Z ⊆ frontier U` a connected component of `𝒫`. Either `frontier U = Z` (both
ends reach `Z`), or `Z` is one end of `U` and the other end `Z'` is compact, connected, non-empty,
disjoint from `Z`, with `frontier U = Z ∪ Z'`, and lies in a connected component of `𝒫` other than
`Z`. -/
theorem IsOpenAnnulus.other_boundary (hU : IsOpenAnnulus U) (hc : IsCompact (closure U))
    (hP : frontier U ⊆ A.photonPart)
    (hZ : ∃ x ∈ A.photonPart, Z = connectedComponentIn A.photonPart x) (hZU : Z ⊆ frontier U) :
    frontier U = Z ∨ ∃ Z' : Set M, annulusEnds U = {Z, Z'} ∧ IsCompact Z' ∧ IsConnected Z' ∧
      Disjoint Z Z' ∧ frontier U = Z ∪ Z' ∧
        ∃ x ∈ A.photonPart, Z' ⊆ connectedComponentIn A.photonPart x ∧
          connectedComponentIn A.photonPart x ≠ Z := by
  rcases frontier_eq_or_exists_other_end hU.1 hc hU.2 hP hZ hZU with h | ⟨Z', h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · obtain ⟨x, hx⟩ := h3.nonempty
    have hP' : Z' ⊆ A.photonPart := subset_union_right.trans (h5 ▸ hP)
    refine Or.inr ⟨Z', h1, h2, h3, h4, h5, x, hP' hx,
      h3.isPreconnected.subset_connectedComponentIn hx hP', fun he => ?_⟩
    exact Set.disjoint_left.1 h4 (he ▸ mem_connectedComponentIn (hP' hx)) hx

/-- **An annulus that reaches two components of `𝒫`**: if `Z₁ ≠ Z₂` are components of `𝒫` contained
in the frontier of an open annulus `U`, `frontier U ⊆ 𝒫`, they are its two ends, and
`frontier U = Z₁ ∪ Z₂`. -/
theorem IsOpenAnnulus.ends_eq_pair (hU : IsOpenAnnulus U) (hc : IsCompact (closure U))
    (hP : frontier U ⊆ A.photonPart)
    (hZ₁ : ∃ x ∈ A.photonPart, Z₁ = connectedComponentIn A.photonPart x)
    (hZ₂ : ∃ x ∈ A.photonPart, Z₂ = connectedComponentIn A.photonPart x) (hne : Z₁ ≠ Z₂)
    (h₁ : Z₁ ⊆ frontier U) (h₂ : Z₂ ⊆ frontier U) :
    annulusEnds U = {Z₁, Z₂} ∧ frontier U = Z₁ ∪ Z₂ ∧ Disjoint Z₁ Z₂ := by
  have hd : Disjoint Z₁ Z₂ := by
    refine Set.disjoint_left.2 fun z hz hz' => hne ?_
    obtain ⟨x, -, rfl⟩ := hZ₁
    obtain ⟨y, -, rfl⟩ := hZ₂
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
  obtain ⟨y, hy, hZy⟩ := id hZ₂
  have hy2 : y ∈ Z₂ := by rw [hZy]; exact mem_connectedComponentIn hy
  rcases IsOpenAnnulus.other_boundary hU hc hP hZ₁ h₁ with h | ⟨Z', h1, -, h3, -, h5, -⟩
  · exact absurd hy2 (Set.disjoint_left.1 hd (h ▸ h₂ hy2))
  · have hsub : Z₂ ⊆ Z' := fun z hz => by
      have := h₂ hz
      rw [h5] at this
      exact this.resolve_left (Set.disjoint_right.1 hd hz)
    have : Z' = Z₂ := eq_of_component_subset h3.isPreconnected
      (subset_union_right.trans (h5 ▸ hP)) hZ₂ hsub
    subst this
    exact ⟨h1, h5, hd⟩

end General

/-! ## 3. The regions of a compact singular HS-surface -/

section Regions

variable [CompactSpace M] {T H U Z : Set M}

/-- **The regions**: `U` is a de Sitter region or a hyperbolic region, of either sign. -/
def IsRegion (A : SingularHSStructure M) (U : Set M) : Prop :=
  U ∈ A.dsRegions ∨ ∃ b, U ∈ A.hypRegions b

omit [CompactSpace M] in
/-- **The frontier of every region of a singular HS-surface lies in the photon part.** -/
theorem IsRegion.frontier_subset (hA : IsSingularHSSurface M A) (hU : IsRegion A U) :
    frontier U ⊆ A.photonPart := by
  haveI := hA.1.locallyConnectedSpace
  rcases hU with hU | ⟨b, hU⟩
  · exact frontier_dsRegion_subset_photonPart hU
  · exact frontier_hypRegion_subset_photonPart hU

omit [CompactSpace M] in
/-- Photons in the closure of a region are in its frontier. -/
theorem IsRegion.subset_frontier (hA : IsSingularHSSurface M A) (hU : IsRegion A U)
    (hZ : Z ⊆ A.photonPart) (hZU : Z ⊆ closure U) : Z ⊆ frontier U := by
  haveI := hA.1.locallyConnectedSpace
  rcases hU with hU | ⟨b, hU⟩
  · exact subset_frontier_dsRegion hU hZ hZU
  · exact subset_frontier_hypRegion hU hZ hZU

/-- **A disc region** of a compact singular HS-surface: its frontier is connected and non-empty, and
lies in one connected component of `𝒫`, the only one it meets. -/
theorem IsRegion.disk (hA : IsSingularHSSurface M A) (hU : IsRegion A U) (hD : IsOpenDisk U) :
    IsConnected (frontier U) ∧ ∃ x ∈ A.photonPart,
      componentsMeeting A.photonPart (frontier U) = {connectedComponentIn A.photonPart x} ∧
        frontier U ⊆ connectedComponentIn A.photonPart x := by
  haveI := hA.1.t2Space
  exact IsOpenDisk.frontier_photon hD isClosed_closure.isCompact (hU.frontier_subset hA)

/-- **An annulus region** of a compact singular HS-surface: its frontier is the union of its two
ends, compact, connected and non-empty, each in one connected component of `𝒫`; it meets these
components and no other. -/
theorem IsRegion.annulus (hA : IsSingularHSSurface M A) (hU : IsRegion A U)
    (hR : IsOpenAnnulus U) :
    ∃ E E' : Set M, annulusEnds U = {E, E'} ∧ IsCompact E ∧ IsConnected E ∧ IsCompact E' ∧
      IsConnected E' ∧ frontier U = E ∪ E' ∧ ∃ x ∈ A.photonPart, ∃ y ∈ A.photonPart,
        E ⊆ connectedComponentIn A.photonPart x ∧ E' ⊆ connectedComponentIn A.photonPart y ∧
        componentsMeeting A.photonPart (frontier U) =
          {connectedComponentIn A.photonPart x, connectedComponentIn A.photonPart y} := by
  haveI := hA.1.t2Space
  exact IsOpenAnnulus.frontier_photon hR isClosed_closure.isCompact (hU.frontier_subset hA)

/-- **The frontier of an annulus region meets at most two connected components of `𝒫`.** -/
theorem IsRegion.annulus_encard_le_two (hA : IsSingularHSSurface M A) (hU : IsRegion A U)
    (hR : IsOpenAnnulus U) : (componentsMeeting A.photonPart (frontier U)).encard ≤ 2 := by
  haveI := hA.1.t2Space
  exact IsOpenAnnulus.encard_le_two hR isClosed_closure.isCompact (hU.frontier_subset hA)

omit [CompactSpace M] in
/-- A circle of adjacency (DEC-314 (a)) lies in the photon part. -/
theorem _root_.GX.PosposBothAssembly.IsAdjacentAlong.subset_photonPart
    (h : IsAdjacentAlong A T H Z) : Z ⊆ A.photonPart := by
  obtain ⟨x, -, rfl⟩ := h.component
  exact connectedComponentIn_subset _ _

/-- **A disc de Sitter region adjacent to `H` along `Z`** has frontier `Z`. -/
theorem frontier_dsRegion_disk_eq (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hD : IsOpenDisk T) (h : IsAdjacentAlong A T H Z) : frontier T = Z := by
  haveI := hA.1.t2Space
  have hR : IsRegion A T := Or.inl hT
  exact IsOpenDisk.frontier_eq hD isClosed_closure.isCompact (hR.frontier_subset hA) h.component
    (hR.subset_frontier hA h.subset_photonPart fun x hx => (h.subset hx).1)

/-- **l.2068, « Let $C'$ be the other connected boundary component of $T$ »**, for an annulus de
Sitter region `T` adjacent to `H` along a circle of photons `Z`, on a compact singular HS-surface.
Either `frontier T = Z`, or `Z` is one end of `T` and the other end `Z'` is compact, connected,
non-empty, disjoint from `Z`, with `frontier T = Z ∪ Z'`, and lies in a connected component of `𝒫`
other than `Z`. -/
theorem dsRegion_other_boundary (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hR : IsOpenAnnulus T) (h : IsAdjacentAlong A T H Z) :
    frontier T = Z ∨ ∃ Z' : Set M, annulusEnds T = {Z, Z'} ∧ IsCompact Z' ∧ IsConnected Z' ∧
      Disjoint Z Z' ∧ frontier T = Z ∪ Z' ∧
        ∃ x ∈ A.photonPart, Z' ⊆ connectedComponentIn A.photonPart x ∧
          connectedComponentIn A.photonPart x ≠ Z := by
  haveI := hA.1.t2Space
  have hT' : IsRegion A T := Or.inl hT
  exact IsOpenAnnulus.other_boundary hR isClosed_closure.isCompact (hT'.frontier_subset hA)
    h.component (hT'.subset_frontier hA h.subset_photonPart fun x hx => (h.subset hx).1)

/-- **An annulus de Sitter region adjacent along two different circles of photons**: they are its
two ends and its whole frontier. -/
theorem dsRegion_ends_eq_pair (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hR : IsOpenAnnulus T) {H₁ H₂ Z₁ Z₂ : Set M} (h₁ : IsAdjacentAlong A T H₁ Z₁)
    (h₂ : IsAdjacentAlong A T H₂ Z₂) (hne : Z₁ ≠ Z₂) :
    annulusEnds T = {Z₁, Z₂} ∧ frontier T = Z₁ ∪ Z₂ ∧ Disjoint Z₁ Z₂ := by
  haveI := hA.1.t2Space
  have hT' : IsRegion A T := Or.inl hT
  exact IsOpenAnnulus.ends_eq_pair hR isClosed_closure.isCompact (hT'.frontier_subset hA)
    h₁.component h₂.component hne
    (hT'.subset_frontier hA h₁.subset_photonPart fun x hx => (h₁.subset hx).1)
    (hT'.subset_frontier hA h₂.subset_photonPart fun x hx => (h₂.subset hx).1)

end Regions

/-! ## 4. The completion `H̄` -/

section Completion

variable {T H Z : Set M}

/-- A connected component of a set with a point isolated in the set is that point. -/
theorem component_eq_singleton_of_isolated [T1Space M] {P : Set M} {x y : M}
    (hy : y ∈ connectedComponentIn P x) (h : ∃ N ∈ 𝓝 y, N ∩ P = {y}) :
    connectedComponentIn P x = {y} := by
  obtain ⟨N, hN, hNP⟩ := h
  refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.2 hy)
  by_contra hzy
  obtain ⟨w, hw, hwN, hwy⟩ := isPreconnected_connectedComponentIn (F := P) (x := x)
    (interior N) {y}ᶜ isOpen_interior isOpen_compl_singleton
    (fun w _ => by
      by_cases hwy : w = y
      · exact Or.inl (hwy ▸ mem_interior_iff_mem_nhds.2 hN)
      · exact Or.inr hwy) ⟨y, hy, mem_interior_iff_mem_nhds.2 hN⟩ ⟨z, hz, hzy⟩
  have : w ∈ N ∩ P := ⟨interior_subset hwN, connectedComponentIn_subset _ _ hw⟩
  rw [hNP] at this
  exact hwy this

/-- **A circle of photons along which `H` is adjacent to `T` is in the frontier of `H̄`**: the
points added to `H` are isolated photons, so none is on it. -/
theorem subset_frontier_hypCompletion (hA : IsSingularHSSurface M A) {b : Bool}
    (hH : H ∈ A.hypRegions b) (h : IsAdjacentAlong A T H Z) :
    Z ⊆ frontier (hypCompletion A H) := by
  haveI := hA.1.t2Space
  have hZP := h.subset_photonPart
  have hdis : Disjoint Z (hypCompletion A H) := by
    refine Set.disjoint_left.2 fun x hx hxH => ?_
    rcases hxH with hxH | ⟨-, L, _, C, hC, b', hb'⟩
    · exact Set.disjoint_left.1 (disjoint_photonPart_of_mem_hypRegions hH) hxH (hZP hx)
    · have hiso := hC.photon_isolated_of_cuspExtreme ⟨b', Or.inl rfl⟩ hb'
      obtain ⟨z, -, hz⟩ := h.component
      have hZx : Z = {x} := by
        rw [hz]; exact component_eq_singleton_of_isolated (hz ▸ hx) hiso
      obtain ⟨φ⟩ := h.circle
      have h1 : φ.symm 1 = φ.symm (-1) :=
        Subtype.ext ((show _ ∈ ({x} : Set M) from hZx ▸ (φ.symm 1).2).trans
          (show _ ∈ ({x} : Set M) from hZx ▸ (φ.symm (-1)).2).symm)
      have h2 := congrArg (Subtype.val : Circle → ℂ) (φ.symm.injective h1)
      norm_num at h2
  intro x hx
  exact ⟨closure_mono (subset_hypCompletion H) (h.subset hx).2,
    fun hi => Set.disjoint_left.1 hdis hx (interior_subset hi)⟩

/-- **`H̄` a disc**: on a compact singular HS-surface, if `H̄` is an open disc and `H` is adjacent
to `T` along the circle of photons `Z`, then `frontier H̄ = Z`. -/
theorem frontier_hypCompletion_disk_eq [CompactSpace M] (hA : IsSingularHSSurface M A) {b : Bool}
    (hH : H ∈ A.hypRegions b) (hD : IsOpenDisk (hypCompletion A H))
    (h : IsAdjacentAlong A T H Z) : frontier (hypCompletion A H) = Z := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  exact IsOpenDisk.frontier_eq hD isClosed_closure.isCompact
    (frontier_hypCompletion_subset_photonPart hH) h.component
    (subset_frontier_hypCompletion hA hH h)

end Completion

/-! ## 5. Instances -/

section HS2

/-- The connected components of the photon part of `HS²` are `∂ℍ²₊` and `∂ℍ²₋`. -/
theorem hs2_component (P : HSPiece) (hP : P = .bdPlus ∨ P = .bdMinus) :
    ∃ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).photonPart, HS.piece 2 P =
      connectedComponentIn (SingularHSStructure.ofHSSurface (HS 2)).photonPart x := by
  have h := photonPart_hs2_topology.2.2.1
  have : HS.piece 2 P ∈ ({HS.piece 2 .bdPlus, HS.piece 2 .bdMinus} : Set (Set (HS 2))) := by
    rcases hP with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [← h] at this
  exact this

/-- `∂ℍ²₊ ≠ ∂ℍ²₋`. -/
theorem bdPlus_ne_bdMinus : HS.piece 2 .bdPlus ≠ HS.piece 2 .bdMinus := fun h => by
  obtain ⟨σ, hσ⟩ := HS.piece_nonempty (d := 2) (by norm_num) .bdPlus
  exact Set.disjoint_left.1 (HS.pairwise_disjoint_piece (by decide : HSPiece.bdPlus ≠ .bdMinus))
    hσ (h ▸ hσ)

/-- **Instance, a disc**: `ℍ²₊` in `HS²` is a disc region of a compact singular HS-surface, with
frontier `∂ℍ²₊`, one connected component of the photon part. -/
theorem hs2_hypPlus :
    IsSingularHSSurface (HS 2) (SingularHSStructure.ofHSSurface (HS 2)) ∧ CompactSpace (HS 2) ∧
      IsRegion (SingularHSStructure.ofHSSurface (HS 2)) (HS.piece 2 .hypPlus) ∧
      IsOpenDisk (HS.piece 2 .hypPlus) ∧ frontier (HS.piece 2 .hypPlus) = HS.piece 2 .bdPlus ∧
      componentsMeeting (SingularHSStructure.ofHSSurface (HS 2)).photonPart
        (frontier (HS.piece 2 .hypPlus)) = {HS.piece 2 .bdPlus} := by
  have hA := isSingularHSSurface_ofHSSurface (HS 2)
  have hR : IsRegion (SingularHSStructure.ofHSSurface (HS 2)) (HS.piece 2 .hypPlus) :=
    Or.inr ⟨true, by rw [SingularHSStructure.hypRegions_ofHSSurface_hs2]; rfl⟩
  have hD : IsOpenDisk (HS.piece 2 .hypPlus) :=
    ⟨HS.isOpen_hypPlus, ⟨HS.hypPlusHomeomorphPlane⟩⟩
  refine ⟨hA, inferInstance, hR, hD, HS.frontier_hypPlus, ?_⟩
  obtain ⟨-, x, hx, h1, h2⟩ := hR.disk hA hD
  obtain ⟨y, hy, hZ⟩ := hs2_component .bdPlus (Or.inl rfl)
  rw [h1, hZ]
  rw [HS.frontier_hypPlus, hZ] at h2
  rw [connectedComponentIn_eq (h2 (mem_connectedComponentIn hy))]

/-- **Instance, an annulus**: `dS²` in `HS²` is an annulus region of a compact singular HS-surface;
its two ends are `∂ℍ²₊` and `∂ℍ²₋`, disjoint, and `frontier dS² = ∂ℍ²₊ ∪ ∂ℍ²₋`; it meets two
connected components of the photon part. -/
theorem hs2_deSitter :
    IsSingularHSSurface (HS 2) (SingularHSStructure.ofHSSurface (HS 2)) ∧ CompactSpace (HS 2) ∧
      IsRegion (SingularHSStructure.ofHSSurface (HS 2)) (HS.piece 2 .deSitter) ∧
      IsOpenAnnulus (HS.piece 2 .deSitter) ∧
      annulusEnds (HS.piece 2 .deSitter) = {HS.piece 2 .bdPlus, HS.piece 2 .bdMinus} ∧
      frontier (HS.piece 2 .deSitter) = HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus ∧
      Disjoint (HS.piece 2 .bdPlus) (HS.piece 2 .bdMinus) ∧
      (componentsMeeting (SingularHSStructure.ofHSSurface (HS 2)).photonPart
        (frontier (HS.piece 2 .deSitter))).encard = 2 := by
  have hA := isSingularHSSurface_ofHSSurface (HS 2)
  have hR : IsRegion (SingularHSStructure.ofHSSurface (HS 2)) (HS.piece 2 .deSitter) :=
    Or.inl (by rw [SingularHSStructure.dsRegions_ofHSSurface_hs2]; rfl)
  have hO : IsOpenAnnulus (HS.piece 2 .deSitter) :=
    ⟨HS.isOpen_deSitter, ⟨HS.deSitterHomeomorphAnnulus⟩⟩
  have hsub : ∀ P : HSPiece, P = .bdPlus ∨ P = .bdMinus →
      HS.piece 2 P ⊆ frontier (HS.piece 2 .deSitter) := by
    intro P hP
    refine hR.subset_frontier hA ?_ fun σ hσ => HS.mem_closure_deSitter_of_notMem_hyp
      (fun h => ?_) fun h => ?_
    · rw [SingularHSStructure.photonPart_ofHSSurface_hs2]
      rcases hP with rfl | rfl
      · exact subset_union_left
      · exact subset_union_right
    · refine Set.disjoint_left.1 (HS.pairwise_disjoint_piece (?_ : P ≠ .hypPlus)) hσ h
      rcases hP with rfl | rfl <;> decide
    · refine Set.disjoint_left.1 (HS.pairwise_disjoint_piece (?_ : P ≠ .hypMinus)) hσ h
      rcases hP with rfl | rfl <;> decide
  obtain ⟨h1, h2, h3⟩ := IsOpenAnnulus.ends_eq_pair hO isClosed_closure.isCompact
    (hR.frontier_subset hA) (hs2_component .bdPlus (Or.inl rfl))
    (hs2_component .bdMinus (Or.inr rfl)) bdPlus_ne_bdMinus (hsub _ (Or.inl rfl))
    (hsub _ (Or.inr rfl))
  refine ⟨hA, inferInstance, hR, hO, h1, h2, h3, ?_⟩
  have h4 : componentsMeeting (SingularHSStructure.ofHSSurface (HS 2)).photonPart
      (frontier (HS.piece 2 .deSitter)) = {HS.piece 2 .bdPlus, HS.piece 2 .bdMinus} := by
    rw [← photonPart_hs2_topology.2.2.1]
    ext C
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ⟨?_, hx⟩, rfl⟩
      rw [h2, ← SingularHSStructure.photonPart_ofHSSurface_hs2]; exact hx
  rw [h4, encard_pair bdPlus_ne_bdMinus]

/-- **Instance of the adjacency** (DEC-314 (a)): in `HS²`, `dS²` is adjacent to `ℍ²₊` along `∂ℍ²₊`
and to `ℍ²₋` along `∂ℍ²₋`, two different circles of photons: the hypotheses of
`dsRegion_other_boundary` and `dsRegion_ends_eq_pair`. -/
theorem hs2_adjacent :
    HS.piece 2 .deSitter ∈ (SingularHSStructure.ofHSSurface (HS 2)).dsRegions ∧
      IsAdjacentAlong (SingularHSStructure.ofHSSurface (HS 2)) (HS.piece 2 .deSitter)
        (HS.piece 2 .hypPlus) (HS.piece 2 .bdPlus) ∧
      IsAdjacentAlong (SingularHSStructure.ofHSSurface (HS 2)) (HS.piece 2 .deSitter)
        (HS.piece 2 .hypMinus) (HS.piece 2 .bdMinus) ∧
      HS.piece 2 .bdPlus ≠ HS.piece 2 .bdMinus := by
  obtain ⟨-, -, -, -, -, h, -⟩ := hs2_deSitter
  have h1 : HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus ⊆ closure (HS.piece 2 .deSitter) :=
    h ▸ frontier_subset_closure
  refine ⟨by rw [SingularHSStructure.dsRegions_ofHSSurface_hs2]; rfl,
    ⟨hs2_component _ (Or.inl rfl), ⟨rp1ToBdPlus.symm⟩,
      subset_inter (subset_union_left.trans h1) ?_⟩,
    ⟨hs2_component _ (Or.inr rfl), ⟨rp1ToBdMinus.symm⟩,
      subset_inter (subset_union_right.trans h1) ?_⟩, bdPlus_ne_bdMinus⟩
  · rw [HS.closure_hypPlus]; exact subset_union_right
  · rw [HS.closure_hypMinus]; exact subset_union_right

end HS2

section Suspensions

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Instance, a disc de Sitter region**: the suspension `𝔢(L)` of a BTZ-like circle has a de
Sitter region `T` containing `p̄`, an open disc, adjacent to a hyperbolic region `H` along a
circle of photons `Z`, and `frontier T = Z`. `H` is the only hyperbolic region of sign `ε`. -/
theorem btz_disk_frontier (Δ : C.DevData) {ε : Bool}
    (hC : C.HasType (GammaLinkCircle.btzType ε)) :
    haveI := C.nonempty
    IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ CompactSpace (BiSusp L) ∧
      ∃ T H Z : Set (BiSusp L), T ∈ Δ.suspStructure.dsRegions ∧ BiSusp.north L ∈ T ∧
        IsOpenDisk T ∧ IsAdjacentAlong Δ.suspStructure T H Z ∧ frontier T = Z ∧
        Δ.suspStructure.hypRegions ε = {H} := by
  haveI := C.nonempty
  obtain ⟨-, -, T, H, Z, hyp, ⟨hH, -⟩, ⟨hD, hN, -⟩, -⟩ := btz_hyphyp Δ hC
  haveI := hyp.surface.compactSpace
  exact ⟨hyp.surface.isSingularHSSurface, inferInstance, T, H, Z, hyp.mem_dsRegions, hN, hD,
    hyp.adjacent, frontier_dsRegion_disk_eq hyp.surface.isSingularHSSurface hyp.mem_dsRegions hD
      hyp.adjacent, hH⟩

/-- **Instance on a surface with singularities**, the suspension `𝔢(L)` of an extreme BTZ-like
circle: its one de Sitter region `T` is an open annulus adjacent to its one hyperbolic region `H`
along a circle of photons `Z`; « the other boundary component » of `T` is the extreme BTZ-like point
`p̄`, `annulusEnds T = {Z, {p̄}}`. And `H̄ ≠ H` is an open disc with `frontier H̄ = Z`. -/
theorem extreme_ends (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    haveI := C.nonempty
    IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ CompactSpace (BiSusp L) ∧
      ∃ T H Z : Set (BiSusp L), T ∈ Δ.suspStructure.dsRegions ∧
        H ∈ Δ.suspStructure.hypRegions (!b) ∧ IsAdjacentAlong Δ.suspStructure T H Z ∧
        IsOpenAnnulus T ∧ annulusEnds T = {Z, {BiSusp.north L}} ∧
        frontier T = Z ∪ {BiSusp.north L} ∧ BiSusp.north L ∉ Z ∧
        Δ.suspStructure.IsExtremeBTZLikeAt (BiSusp.north L) ∧
        hypCompletion Δ.suspStructure H ≠ H ∧ IsOpenDisk (hypCompletion Δ.suspStructure H) ∧
        frontier (hypCompletion Δ.suspStructure H) = Z ∧
        Δ.suspStructure.dsRegions = {T} ∧ Δ.suspStructure.hypRegions (!b) = {H} ∧
        Δ.suspStructure.hypRegions b = ∅ := by
  haveI := C.nonempty
  obtain ⟨-, -, hcl, T, H, Z, hT, ⟨hH, hHb⟩, hadj, ⟨hN, hext, hfr⟩, -, hS, -, hbar, hD⟩ :=
    extreme_hyphyp Δ hC
  obtain ⟨G, -, -, hds, -, -⟩ := Δ.exists_extreme_parts hC
  have hA := hcl.isSingularHSSurface
  haveI := hcl.compactSpace
  have hTm : T ∈ Δ.suspStructure.dsRegions := by rw [hT]; rfl
  have hHm : H ∈ Δ.suspStructure.hypRegions (!b) := by rw [hH]; rfl
  have hTds : T = Δ.suspStructure.dsPart := by
    rw [← SingularHSStructure.sUnion_dsRegions, hT, sUnion_singleton]
  have φ : L ≃ₜ Circle := Classical.choice C.isCircle
  have hπ := Real.pi_pos
  have hann : IsOpenAnnulus T := by
    refine ⟨hA.isOpen_of_mem_dsRegions hTm, ?_⟩
    obtain ⟨f⟩ := nonempty_band_homeomorph (S := L) (a := 0) (b := Real.pi / 2) le_rfl
      (by linarith)
    have hp4 : (Real.pi / 4) ≠ 0 := by positivity
    have k : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) (Real.pi / 2) :=
      ((Homeomorph.mulLeft₀ (Real.pi / 4) hp4).trans (Homeomorph.addRight (Real.pi / 4))).subtype
        fun x => by
          simp only [mem_Ioo, Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀,
            Homeomorph.coe_addRight]
          constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> nlinarith
    rw [hTds, hds]
    exact ⟨((G.subtype (p := fun x => x ∈ G ⁻¹' {y | 0 < BiSusp.ht y ∧ BiSusp.ht y < Real.pi / 2})
      (q := fun y => y ∈ {y : BiSusp L | 0 < BiSusp.ht y ∧ BiSusp.ht y < Real.pi / 2})
        fun _ => Iff.rfl).trans f).trans (φ.prodCongr (k.symm.trans HS.iooNegOneOneHomeomorph))⟩
  have hfr' : frontier T = Z ∪ {BiSusp.north L} := by rw [hfr, insert_eq, union_comm]
  refine ⟨hA, inferInstance, T, H, Z, hTm, hHm, hadj, hann, ?_, hfr', hN, hext, ?_, hD,
    frontier_hypCompletion_disk_eq hA hHm hD hadj, hT, hH, hHb⟩
  · rcases dsRegion_other_boundary hA hTm hann hadj with h | ⟨Z', h1, -, -, h4, h5, -⟩
    · exact absurd (h ▸ hfr' ▸ Or.inr rfl : BiSusp.north L ∈ Z) hN
    · have : Z' = {BiSusp.north L} := by
        rw [hfr'] at h5
        ext y
        constructor
        · intro hy
          have : y ∈ Z ∪ {BiSusp.north L} := h5 ▸ Or.inr hy
          exact this.resolve_left (Set.disjoint_right.1 h4 hy)
        · rintro rfl
          have : BiSusp.north L ∈ Z ∪ Z' := h5 ▸ Or.inr rfl
          exact this.resolve_left hN
      rw [h1, this]
  · rw [hbar]
    exact fun h => hS (h ▸ mem_insert _ _)

/-- The hypotheses of `btz_disk_frontier` and of `extreme_ends` hold for some circles, for each
sign. -/
theorem exists_suspension_types (b : Bool) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (_ : C.DevData),
      C.HasType (GammaLinkCircle.btzType b)) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (_ : C.DevData),
      C.HasType (.extremeBTZ b) := by
  obtain ⟨L, _, C, Δ, hC, -⟩ := exists_btz_hyphyp b
  obtain ⟨L', _, C', Δ', hC', -⟩ := exists_extreme_hyphyp b
  exact ⟨⟨L, inferInstance, C, Δ, hC⟩, L', inferInstance, C', Δ', hC'⟩

end Suspensions

end RegionFrontier

end GX
