import GX.BBS.HSAnnulusSides
import GX.Lorentz.ThierryRealised
import GX.Lorentz.ThierryWhiteBlack

/-!
# The adjacency graph of the regions of a connected singular HS-surface is connected

Target `T-bbs-region-graph` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N63 § 1).
**No label is marked**: these are the counts of regions that the printed proof of `bbsthm:thierry`
uses, not the theorem. `papers/bbs/legacy/labeled/colI_v1.tex` l.2215–2228 (line breaks dropped):

> If the future hyperbolic region and the past hyperbolic region is not empty, there must be a de
> Sitter annulus connecting one past hyperbolic component to a future hyperbolic component. By
> Proposition \ref{pro.hyphyp} these hyperbolic components are disks: we are in the causally regular
> case. (l.2215–2217)
>
> Hence, the closure of each de Sitter component is a closed disk. It follows that there is only one
> past hyperbolic component (l.2221–2222)
>
> The remaining situations are the cases where $\Sigma$ has no de Sitter region, or no hyperbolic
> region. The former case corresponds obviously to the description (3) of Big Bang or Big Crunch
> (l.2226–2227)

## Main declarations (all proved, 0 `sorry`)

Names in `GX.RegionGraph`; `𝒫 = A.photonPart`; a region is `IsRegion` (de Sitter, or
hyperbolic of either sign); `Sides A Z b D H` (`GX.BBS.HSPhotonSides`): `D` and `H`, of sign `b`, are
the de Sitter and the hyperbolic side of `Z ⊆ 𝒫`; « component » is a member of
`nonisolatedComponents 𝒫`, except in (c), where it is a connected component of `𝒫`.
* **The graph is connected.** `region_mem_of_closed_under_sides`: a family `𝓕` that contains a region
  and, at every non-isolated photon, contains one side if and only if it contains the other, contains
  every region. `region_mem_of_closed_under_component_sides`: one condition per component.
  Through `regions_near` (the regions near any point, singular or not) and
  `exists_region_mem_closure`. `region_unique_of_isolated`: a region with isolated photons only in its
  closure is the only one.
* **(a)** `thierryBigBang_of_dsRegions_eq_empty`: no de Sitter region, exactly one hyperbolic region
  over both signs (case (3)). `dsRegions_eq_singleton_of_hypRegions_eq_empty`: no hyperbolic region,
  exactly one de Sitter region.
* **(b)** `hypRegion_unique_of_subsingleton`, `atMostOneHypRegion_of_subsingleton`: if the closure of
  every de Sitter region meets at most one component, at most one hyperbolic region over both signs;
  `star_of_subsingleton`: and if `H` is one, every de Sitter region has `H` on the other side of a
  component. `subsingleton_of_isOpenDisk`, `subsingleton_of_subset_component`: the hypothesis for a
  disc, and from the photons in the closure. `exists_dsRegion_between_signs` (l.2215–2216): with
  hyperbolic regions of both signs, one de Sitter region has sides of both signs.
* **(c)** `regions_of_two_disks`: `frontier T = C₁ ∪ C₂`, `H̄₁` and `H̄₂` discs; `T`, `H₁`, `H₂` are the
  only regions, and `H₁ = H₂ ↔ C₁ = C₂`. `regions_of_annulus_two_disks`: from `IsAdjacentAlong` and
  `T` an annulus. `regions_of_chain`: without discs or compactness. `hypRegions_of_sign_ne`:
  `hypRegions bᵢ = {Hᵢ}` if `b₁ ≠ b₂`.
* **Instances.** (a) `double_bigBang`, `exists_double_bigBang`, its twin `kite_dsRegions`; (b)
  `exists_extreme_star`, `exists_btz_star`; (c) `hs2_regions_of_two_disks`. **Not removable**:
  `hs2_not_subsingleton` (the hypothesis of (b)), `exists_two_disks_needed` (the discs of (c)),
  `exists_empty_not_thierryBigBang` (a point in (a)).

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| « closed (compact without boundary) » (l.1862) | ⚠ weakened: not assumed for the graph, (a), (b), `regions_of_chain`; `CompactSpace M` in `regions_of_two_disks`, `regions_of_annulus_two_disks`, `subsingleton_of_isOpenDisk` |
| « connected » (l.1862) | ⚠ weakened: `PreconnectedSpace M`; ✓ `ConnectedSpace M` in (a) and its twin, which need a point |
| « causal » (l.1862, l.2176), « no singularity of degree $\geq 4$ and no CCC » (l.1116) | ⚠ weakened: `∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x`, no photon of degree `≥ 4`, as in `GX.PhotonSides.component_sides`; the CCC clause is not used |
| « positive », « homeomorphic to the sphere » (l.2176) | ⚠ weakened: not assumed |
| « Sides A {x} b D H implies (D ∈ 𝓕 ↔ H ∈ 𝓕) at every non-isolated photon x » (roadmap) | ✓; nothing is asked at an isolated photon |
| « a non-empty family 𝓕 of regions » (roadmap) | ⚠ weakened: some member of `𝓕` is a region |
| (c) « C_i components » (roadmap) | ✓ connected components of `𝒫`; equivalent, for a set with two sides, to being in `nonisolatedComponents 𝒫` (`component_of_mem_nonisolatedComponents`, `mem_nonisolatedComponents_of_sides`) |
| (c) « H̄_i an open disc » (roadmap) | ✓ `IsOpenDisk (hypCompletion A Hᵢ)` (DEC-314 (b), (c)) |

## SCOPE (disclosed)

* **(a)** `bbsthm:thierry` is not proved here, and none of its cases is concluded except (3) in (a). That the
  de Sitter region of `exists_dsRegion_between_signs` is an annulus, and that the hyperbolic regions
  or their completions are discs, are not proved.
* **(b)** The hypothesis on degrees is not shown to be necessary, nor is compactness in (c).
* **(c)** In `regions_of_two_disks` the case `C₁ = C₂`, `H₁ = H₂` is allowed; no surface realising it is
  given, nor one excluded.
* **(d)** (b) is not applied to an annulus with one extreme BTZ-like end as such; the hypothesis is to
  be obtained from its frontier through `subsingleton_of_subset_component`, as in
  `exists_extreme_star`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through the
strict `GX` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology GX

namespace GX.RegionGraph

open GX.HyphypNonPositive GX.PosposBothAssembly GX.EndsFrontier GX.RegionFrontier GX.PhotonSides
  GX.AnnulusSides

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M}
  {T U U' H H₁ H₂ Z C₁ C₂ : Set M} {b b₁ b₂ : Bool}

/-! ## 1. Regions near a point -/

/-- A de Sitter region is not a hyperbolic region. -/
theorem ds_ne_hyp (hT : T ∈ A.dsRegions) (hH : H ∈ A.hypRegions b) : T ≠ H := by
  rintro rfl
  obtain ⟨w, hw⟩ := (A.isConnected_of_mem_hypRegions hH).nonempty
  exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) (hypRegions_subset hH hw)
    (dsRegions_subset hT hw)

/-- Two hyperbolic regions with a common point have the same sign and are equal. -/
theorem hyp_eq_of_mem (hH : H ∈ A.hypRegions b) {b' : Bool} {H' : Set M}
    (hH' : H' ∈ A.hypRegions b') {y : M} (hy : y ∈ H) (hy' : y ∈ H') : b = b' ∧ H = H' := by
  have h1 := hypRegions_subset hH hy
  have h2 := hypRegions_subset hH' hy'
  have hb : b = b' := by
    cases b <;> cases b'
    · rfl
    · exact absurd h1 (Set.disjoint_left.1 A.disjoint_hypPart h2)
    · exact absurd h2 (Set.disjoint_left.1 A.disjoint_hypPart h1)
    · rfl
  subst hb
  refine ⟨rfl, ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (A.pairwiseDisjoint_hypRegions b hH hH' hne) hy hy'

/-- **Two regions, de Sitter or hyperbolic of either sign, with a common point are equal.** -/
theorem region_eq_of_mem (hU : IsRegion A U) (hU' : IsRegion A U') {y : M} (hy : y ∈ U)
    (hy' : y ∈ U') : U = U' := by
  rcases hU with hU | ⟨b, hU⟩ <;> rcases hU' with hU' | ⟨b', hU'⟩
  · by_contra hne
    exact Set.disjoint_left.1 (A.pairwiseDisjoint_dsRegions hU hU' hne) hy hy'
  · exact absurd (dsRegions_subset hU hy)
      (Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b') (hypRegions_subset hU' hy'))
  · exact absurd (dsRegions_subset hU' hy')
      (Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) (hypRegions_subset hU hy))
  · exact (hyp_eq_of_mem hU hU' hy hy').2

/-- A region contains no photon. -/
theorem notMem_region_of_photon (hx : x ∈ A.photonPart) (hU : IsRegion A U) : x ∉ U := by
  rcases hU with hU | ⟨b, hU⟩
  · exact fun h => notMem_dsPart_of_photon hx (dsRegions_subset hU h)
  · exact fun h => notMem_hypAll_of_photon hx (hypPart_subset_hypAll b (hypRegions_subset hU h))

theorem region_isOpen (hA : IsSingularHSSurface M A) (hU : IsRegion A U) : IsOpen U := by
  rcases hU with hU | ⟨b, hU⟩
  · exact hA.isOpen_of_mem_dsRegions hU
  · exact hA.isOpen_of_mem_hypRegions hU

theorem region_nonempty (hU : IsRegion A U) : U.Nonempty := by
  rcases hU with hU | ⟨b, hU⟩
  · exact (A.isConnected_of_mem_dsRegions hU).nonempty
  · exact (A.isConnected_of_mem_hypRegions hU).nonempty

/-- A point which is not a photon, singular or not, is in a region. -/
theorem exists_region_of_notMem_photonPart (hx : x ∉ A.photonPart) : ∃ U, IsRegion A U ∧ x ∈ U := by
  rcases A.mem_parts x with h | h | h | h
  · exact ⟨_, Or.inr ⟨true, x, h, rfl⟩, mem_connectedComponentIn h⟩
  · exact ⟨_, Or.inr ⟨false, x, h, rfl⟩, mem_connectedComponentIn h⟩
  · exact ⟨_, Or.inl ⟨x, h, rfl⟩, mem_connectedComponentIn h⟩
  · exact absurd h hx

/-- **The regions near a point** `x`, regular or singular, of a singular HS-surface no photon of
which has degree `≥ 4`: `x` has an open neighbourhood `V` that meets one region only, with `x` in
its closure (`x` not a photon, or an isolated one), or `x` is a non-isolated photon with sides `D`,
`H` and `V` meets no region other than `D` and `H`. -/
theorem regions_near (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (x : M) :
    ∃ V, IsOpen V ∧ x ∈ V ∧
      ((∃ U, IsRegion A U ∧ x ∈ closure U ∧ ∀ U', IsRegion A U' → (V ∩ U').Nonempty → U' = U) ∨
        (x ∈ A.photonPart ∧ ¬ IsIsolatedPt A.photonPart x ∧ ∃ b D H, Sides A {x} b D H ∧
          ∀ U', IsRegion A U' → (V ∩ U').Nonempty → U' = D ∨ U' = H)) := by
  by_cases hx : x ∈ A.photonPart
  · by_cases hiso : IsIsolatedPt A.photonPart x
    · obtain ⟨-, b, -, h⟩ := isolated_photon_sides hA hx (not_highDegree_of_photon hhd hx) hiso
      obtain ⟨U, hU, hP⟩ : ∃ U, IsRegion A U ∧ PuncturedIn A x U := by
        rcases h with ⟨-, U, hU, hP⟩ | ⟨-, U, hU, hP⟩
        · exact ⟨U, Or.inr ⟨b, hU⟩, hP⟩
        · exact ⟨U, Or.inl hU, hP⟩
      obtain ⟨V, hV, hxV, -, hVU⟩ := hP.nhds
      refine ⟨V, hV, hxV, Or.inl ⟨U, hU, hP.mem_closure, ?_⟩⟩
      rintro U' hU' ⟨z, hzV, hzU⟩
      exact region_eq_of_mem hU' hU hzU
        (hVU ⟨hzV, fun h => notMem_region_of_photon hx hU' (h ▸ hzU)⟩)
    · obtain ⟨b, D, H, h⟩ := photon_sides hA hx (not_highDegree_of_photon hhd hx) hiso
      obtain ⟨W, hW, hxW, h1, h2⟩ := h.collar
      refine ⟨W, hW, hxW rfl, Or.inr ⟨hx, hiso, b, D, H, h, ?_⟩⟩
      rintro U' hU' ⟨z, hzW, hzU⟩
      rcases hU' with hU' | ⟨b', hU'⟩
      · exact Or.inl (region_eq_of_mem (Or.inl hU') (Or.inl h.mem_ds) hzU
          (h1 ⟨hzW, dsRegions_subset hU' hzU⟩))
      · exact Or.inr (region_eq_of_mem (Or.inr ⟨b', hU'⟩) (Or.inr ⟨b, h.mem_hyp⟩) hzU
          (h2 ⟨hzW, hypPart_subset_hypAll b' (hypRegions_subset hU' hzU)⟩))
  · obtain ⟨U, hU, hxU⟩ := exists_region_of_notMem_photonPart hx
    refine ⟨U, region_isOpen hA hU, hxU, Or.inl ⟨U, hU, subset_closure hxU, ?_⟩⟩
    rintro U' hU' ⟨z, hz, hz'⟩
    exact region_eq_of_mem hU' hU hz' hz

/-- **The closures of the regions cover the surface.** -/
theorem exists_region_mem_closure (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (x : M) :
    ∃ U, IsRegion A U ∧ x ∈ closure U := by
  obtain ⟨-, -, -, ⟨U, hU, h, -⟩ | ⟨-, -, b, D, H, h, -⟩⟩ := regions_near hA hhd x
  · exact ⟨U, hU, h⟩
  · exact ⟨D, Or.inl h.mem_ds, h.closure_ds rfl⟩

/-! ## 2. The graph of the regions is connected -/

/-- **The graph of the regions is connected** (N63 § 1): on a (pre)connected singular HS-surface no
photon of which has degree `≥ 4`, a family `𝓕` of sets that contains a region, and that contains the
de Sitter side of every non-isolated photon if and only if it contains the hyperbolic one, contains
every region, de Sitter or hyperbolic of either sign. Nothing is asked at an isolated photon, nor
that the members of `𝓕` be regions. -/
theorem region_mem_of_closed_under_sides [PreconnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) {𝓕 : Set (Set M)}
    (hne : ∃ U ∈ 𝓕, IsRegion A U)
    (h𝓕 : ∀ x ∈ A.photonPart, ¬ IsIsolatedPt A.photonPart x → ∀ b D H, Sides A {x} b D H →
      (D ∈ 𝓕 ↔ H ∈ 𝓕)) :
    ∀ U, IsRegion A U → U ∈ 𝓕 := by
  -- near each point the regions are all in `𝓕` or all outside
  have hloc : ∀ x, ∃ V, IsOpen V ∧ x ∈ V ∧ ((∀ U, IsRegion A U → (V ∩ U).Nonempty → U ∈ 𝓕) ∨
      ∀ U, IsRegion A U → (V ∩ U).Nonempty → U ∉ 𝓕) := by
    intro x
    obtain ⟨V, hV, hxV, ⟨U, -, -, h⟩ | ⟨hx, hiso, b, D, H, hS, h⟩⟩ := regions_near hA hhd x
    · refine ⟨V, hV, hxV, ?_⟩
      by_cases hU : U ∈ 𝓕
      · exact Or.inl fun U' h1 h2 => h U' h1 h2 ▸ hU
      · exact Or.inr fun U' h1 h2 => h U' h1 h2 ▸ hU
    · refine ⟨V, hV, hxV, ?_⟩
      have hDH := h𝓕 x hx hiso b D H hS
      by_cases hD : D ∈ 𝓕
      · exact Or.inl fun U' h1 h2 => by
          rcases h U' h1 h2 with rfl | rfl
          · exact hD
          · exact hDH.1 hD
      · exact Or.inr fun U' h1 h2 => by
          rcases h U' h1 h2 with rfl | rfl
          · exact hD
          · exact fun h' => hD (hDH.2 h')
  set X : Set M := {x | ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ U, IsRegion A U → (V ∩ U).Nonempty → U ∈ 𝓕}
  have hXo : IsOpen X := isOpen_iff_forall_mem_open.2 fun x ⟨V, hV, hxV, h⟩ =>
    ⟨V, fun y hy => ⟨V, hV, hy, h⟩, hV, hxV⟩
  have hXc : IsOpen Xᶜ := by
    refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    obtain ⟨V, hV, hxV, h | h⟩ := hloc x
    · exact absurd ⟨V, hV, hxV, h⟩ hx
    · refine ⟨V, ?_, hV, hxV⟩
      rintro y hyV ⟨V', hV', hyV', h'⟩
      obtain ⟨U, hU, hyU⟩ := exists_region_mem_closure hA hhd y
      obtain ⟨z, ⟨hzV, hzV'⟩, hzU⟩ := mem_closure_iff.1 hyU _ (hV.inter hV') ⟨hyV, hyV'⟩
      exact h U hU ⟨z, hzV, hzU⟩ (h' U hU ⟨z, hzV', hzU⟩)
  have hX : X.Nonempty := by
    obtain ⟨U, hU, hUR⟩ := hne
    obtain ⟨z, hz⟩ := region_nonempty hUR
    refine ⟨z, U, region_isOpen hA hUR, hz, ?_⟩
    rintro U' hU' ⟨w, hw, hw'⟩
    exact region_eq_of_mem hUR hU' hw hw' ▸ hU
  have hXu : X = univ := IsClopen.eq_univ ⟨⟨hXc⟩, hXo⟩ hX
  intro U hU
  obtain ⟨z, hz⟩ := region_nonempty hU
  obtain ⟨V, -, hzV, h⟩ := (hXu ▸ mem_univ z : z ∈ X)
  exact h U hU ⟨z, hzV, hz⟩

/-- **The same, with one condition for each component of the non-isolated photons** instead of one
for each photon: the form for families defined by adjacency along circles of photons. -/
theorem region_mem_of_closed_under_component_sides [PreconnectedSpace M]
    (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) {𝓕 : Set (Set M)}
    (hne : ∃ U ∈ 𝓕, IsRegion A U)
    (h𝓕 : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ b D H, Sides A Z b D H →
      (D ∈ 𝓕 ↔ H ∈ 𝓕)) :
    ∀ U, IsRegion A U → U ∈ 𝓕 := by
  refine region_mem_of_closed_under_sides hA hhd hne fun x hx hiso b D H h => ?_
  have hxS : x ∈ A.photonPart \ isolatedPts A.photonPart := ⟨hx, fun h' => hiso h'.2⟩
  have hZ : connectedComponentIn (A.photonPart \ isolatedPts A.photonPart) x ∈
      nonisolatedComponents A.photonPart := ⟨x, hxS, rfl⟩
  have hxZ := mem_connectedComponentIn hxS
  obtain ⟨b', D', H', h'⟩ := component_sides hA hhd hZ
  rw [← h.ds_unique D' h'.mem_ds ⟨x, rfl, h'.closure_ds hxZ⟩,
    ← (h.hyp_unique b' H' h'.mem_hyp ⟨x, rfl, h'.closure_hyp hxZ⟩).2]
  exact h𝓕 _ hZ b' D' H' h'

/-- **A region whose closure contains isolated photons only is the only region.** -/
theorem region_unique_of_isolated [PreconnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hU : IsRegion A U)
    (hiso : ∀ x ∈ A.photonPart, x ∈ closure U → IsIsolatedPt A.photonPart x) :
    ∀ U', IsRegion A U' → U' = U := by
  refine region_mem_of_closed_under_sides hA hhd (𝓕 := {U}) ⟨U, rfl, hU⟩ fun x hx hx' b D H h => ?_
  constructor
  · rintro rfl; exact absurd (hiso x hx (h.closure_ds rfl)) hx'
  · rintro rfl; exact absurd (hiso x hx (h.closure_hyp rfl)) hx'

/-! ## 3. (a) No region of one kind -/

/-- **(a) No de Sitter region: exactly one hyperbolic region, over both signs.** On a connected (so
non-empty) singular HS-surface no photon of which has degree `≥ 4`, without de Sitter region: case
(3) (l.2187–2189) as the predicate `ThierryBigBang` (one hyperbolic region, none of the other sign),
and the same count as one `∃!` over both signs. -/
theorem thierryBigBang_of_dsRegions_eq_empty [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hds : A.dsRegions = ∅) :
    A.ThierryBigBang ∧ ∃! H, ∃ b, H ∈ A.hypRegions b := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨H, hR, -⟩ := exists_region_mem_closure hA hhd x₀
  have hno : ∀ D, D ∉ A.dsRegions := fun D hD => by rw [hds] at hD; exact hD
  obtain ⟨b, hH⟩ := hR.resolve_left (hno H)
  have huniq := region_unique_of_isolated hA hhd hR fun x hx _ => by
    by_contra hx'
    obtain ⟨_, D, _, h⟩ := photon_sides hA hx (not_highDegree_of_photon hhd hx) hx'
    exact hno D h.mem_ds
  obtain ⟨w, hw⟩ := region_nonempty hR
  refine ⟨⟨b, hds, eq_empty_iff_forall_notMem.2 fun H' hH' => ?_, H,
    subset_antisymm (fun H' hH' => huniq H' (Or.inr ⟨b, hH'⟩)) (singleton_subset_iff.2 hH)⟩,
    H, ⟨b, hH⟩, fun H' ⟨b', hH'⟩ => huniq H' (Or.inr ⟨b', hH'⟩)⟩
  have he := huniq H' (Or.inr ⟨!b, hH'⟩)
  subst he
  have := (hyp_eq_of_mem hH hH' hw hw).1
  cases b <;> exact absurd this (by decide)

/-- **(a) needs a point**: the empty space is a singular HS-surface, preconnected, without photon,
hence without photon of degree `≥ 4`, and without region, de Sitter or hyperbolic. -/
theorem exists_empty_not_thierryBigBang :
    ∃ A : SingularHSStructure PEmpty.{1}, IsSingularHSSurface PEmpty A ∧
      PreconnectedSpace PEmpty.{1} ∧ A.photonPart = ∅ ∧ A.dsRegions = ∅ ∧
      (∀ b, A.hypRegions b = ∅) ∧ ¬ A.ThierryBigBang := by
  let A : SingularHSStructure PEmpty.{1} :=
    ⟨∅, ∅, fun _ h => absurd h (notMem_empty _), Subsingleton.elim _ _⟩
  have hhyp : ∀ b, A.hypRegions b = ∅ :=
    fun _ => eq_empty_iff_forall_notMem.2 fun _ ⟨x, _⟩ => x.elim
  refine ⟨A, ⟨⟨inferInstance, fun x => x.elim⟩, ?_, fun x => x.elim⟩, inferInstance,
    Subsingleton.elim _ _, eq_empty_iff_forall_notMem.2 fun _ ⟨x, _⟩ => x.elim, hhyp, ?_⟩
  · infer_instance
  · rintro ⟨b, -, -, V, hV⟩
    exact singleton_ne_empty V (hV.symm.trans (hhyp b))

/-- **The twin of (a): no hyperbolic region, exactly one de Sitter region** (the situation of
case (4), l.2191–2192; the count is stated neither there nor in `ThierryWhiteBlack`). -/
theorem dsRegions_eq_singleton_of_hypRegions_eq_empty [ConnectedSpace M]
    (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hhyp : ∀ b, A.hypRegions b = ∅) : ∃ D, A.dsRegions = {D} := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨D, hR, -⟩ := exists_region_mem_closure hA hhd x₀
  have hno : ∀ b H, H ∉ A.hypRegions b := fun b H hH => by rw [hhyp b] at hH; exact hH
  have hD := hR.resolve_right fun ⟨b, h⟩ => hno b D h
  have huniq := region_unique_of_isolated hA hhd hR fun x hx _ => by
    by_contra hx'
    obtain ⟨b, _, H, h⟩ := photon_sides hA hx (not_highDegree_of_photon hhd hx) hx'
    exact hno b H h.mem_hyp
  exact ⟨D, subset_antisymm (fun D' hD' => huniq D' (Or.inl hD')) (singleton_subset_iff.2 hD)⟩

/-! ## 4. (b) De Sitter regions with one circle of photons -/

/-- **(b), the star**: if the closure of every de Sitter region meets at most one component of the
non-isolated photons and `H` is a hyperbolic region of sign `b`, every de Sitter region is the de
Sitter side of a component whose hyperbolic side is `H`, and `H` is the only hyperbolic region, over
both signs. -/
theorem star_of_subsingleton [PreconnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h1 : ∀ T ∈ A.dsRegions,
      {Z ∈ nonisolatedComponents A.photonPart | (Z ∩ closure T).Nonempty}.Subsingleton)
    (hH : H ∈ A.hypRegions b) :
    (∀ T ∈ A.dsRegions, ∃ Z ∈ nonisolatedComponents A.photonPart, Sides A Z b T H) ∧
      ∀ b' H', H' ∈ A.hypRegions b' → b' = b ∧ H' = H := by
  have hZne : ∀ {Z}, Z ∈ nonisolatedComponents A.photonPart → Z.Nonempty := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, mem_connectedComponentIn hx⟩
  have hmeet : ∀ {Z b D H}, Z ∈ nonisolatedComponents A.photonPart → Sides A Z b D H →
      (Z ∩ closure D).Nonempty := fun hZ h => by
    obtain ⟨z, hz⟩ := hZne hZ; exact ⟨z, hz, h.closure_ds hz⟩
  have key := region_mem_of_closed_under_component_sides hA hhd
    (𝓕 := {U | U = H ∨ ∃ Z ∈ nonisolatedComponents A.photonPart, Sides A Z b U H})
    ⟨H, Or.inl rfl, Or.inr ⟨b, hH⟩⟩ fun Z hZ b' D H' h => ?_
  · have hhyp : ∀ b' H', H' ∈ A.hypRegions b' → H' = H := fun _ _ hH' =>
      (key _ (Or.inr ⟨_, hH'⟩)).resolve_right fun ⟨_, _, h⟩ => ds_ne_hyp h.mem_ds hH' rfl
    refine ⟨fun T hT => (key T (Or.inl hT)).resolve_left (ds_ne_hyp hT hH), fun b' H' hH' => ?_⟩
    have he := hhyp b' H' hH'
    subst he
    obtain ⟨w, hw⟩ := region_nonempty (Or.inr ⟨b', hH'⟩ : IsRegion A H')
    exact ⟨(hyp_eq_of_mem hH' hH hw hw).1, rfl⟩
  · constructor
    · rintro (hD | ⟨Z₀, hZ₀, h₀⟩)
      · exact absurd hD (ds_ne_hyp h.mem_ds hH)
      · have he : Z = Z₀ := h1 D h.mem_ds ⟨hZ, hmeet hZ h⟩ ⟨hZ₀, hmeet hZ₀ h₀⟩
        subst he
        obtain ⟨z, hz⟩ := hZne hZ
        exact Or.inl (h₀.hyp_unique b' H' h.mem_hyp ⟨z, hz, h.closure_hyp hz⟩).2
    · rintro (hH' | ⟨Z₀, hZ₀, h₀⟩)
      · subst hH'
        obtain ⟨w, hw⟩ := region_nonempty (Or.inr ⟨b, hH⟩ : IsRegion A H')
        obtain rfl := (hyp_eq_of_mem h.mem_hyp hH hw hw).1
        exact Or.inr ⟨Z, hZ, h⟩
      · exact absurd rfl (ds_ne_hyp h₀.mem_ds h.mem_hyp)

/-- **(b) At most one hyperbolic region, over both signs**, if the closure of every de Sitter region
meets at most one component of the non-isolated photons (l.2221–2222). -/
theorem hypRegion_unique_of_subsingleton [PreconnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h1 : ∀ T ∈ A.dsRegions,
      {Z ∈ nonisolatedComponents A.photonPart | (Z ∩ closure T).Nonempty}.Subsingleton) :
    ∀ b b' H H', H ∈ A.hypRegions b → H' ∈ A.hypRegions b' → b = b' ∧ H = H' :=
  fun _ _ _ _ hH hH' => (star_of_subsingleton hA hhd h1 hH').2 _ _ hH

/-- **(b), in the words of `bbsthm:thierry`**: at most one hyperbolic region of each sign
(l.2176–2177), and no future or no past hyperbolic region (l.2184). -/
theorem atMostOneHypRegion_of_subsingleton [PreconnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h1 : ∀ T ∈ A.dsRegions,
      {Z ∈ nonisolatedComponents A.photonPart | (Z ∩ closure T).Nonempty}.Subsingleton) :
    A.AtMostOneHypRegion ∧ (A.hypRegions true = ∅ ∨ A.hypRegions false = ∅) := by
  have h := hypRegion_unique_of_subsingleton hA hhd h1
  refine ⟨fun b H hH H' hH' => (h b b H H' hH hH').2, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨⟨H, hH⟩, H', hH'⟩ := hne
  exact absurd (h _ _ H H' hH hH').1 (by decide)

/-- **l.2215–2216, a de Sitter region between the two signs**: if there is a future and a past
hyperbolic region, some de Sitter region `T` is the de Sitter side of two components of the
non-isolated photons, one with a future and one with a past hyperbolic side. That `T` is an annulus
(l.2215) is not claimed. -/
theorem exists_dsRegion_between_signs [PreconnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hp : (A.hypRegions true).Nonempty) (hm : (A.hypRegions false).Nonempty) :
    ∃ T ∈ A.dsRegions, ∃ Zp ∈ nonisolatedComponents A.photonPart,
      ∃ Zm ∈ nonisolatedComponents A.photonPart, ∃ Hp Hm : Set M,
        Sides A Zp true T Hp ∧ Sides A Zm false T Hm := by
  by_contra hno
  obtain ⟨Hp, hHp⟩ := hp
  obtain ⟨Hm, hHm⟩ := hm
  have key := region_mem_of_closed_under_component_sides hA hhd
    (𝓕 := {U | U ∈ A.hypRegions true ∨
      ∃ Z ∈ nonisolatedComponents A.photonPart, ∃ H, Sides A Z true U H})
    ⟨Hp, Or.inl hHp, Or.inr ⟨true, hHp⟩⟩ fun Z hZ b' D H' h => ?_
  · rcases key Hm (Or.inr ⟨false, hHm⟩) with h | ⟨_, _, _, h⟩
    · obtain ⟨w, hw⟩ := region_nonempty (Or.inr ⟨true, h⟩ : IsRegion A Hm)
      exact absurd (hyp_eq_of_mem h hHm hw hw).1 (by decide)
    · exact ds_ne_hyp h.mem_ds hHm rfl
  · constructor
    · rintro (hD | ⟨Z₀, hZ₀, H₀, h₀⟩)
      · exact absurd rfl (ds_ne_hyp h.mem_ds hD)
      · cases b'
        · exact absurd ⟨D, h.mem_ds, Z₀, hZ₀, Z, hZ, H₀, H', h₀, h⟩ hno
        · exact Or.inl h.mem_hyp
    · rintro (hH' | ⟨_, _, _, h₀⟩)
      · obtain ⟨w, hw⟩ := region_nonempty (Or.inr ⟨true, hH'⟩ : IsRegion A H')
        obtain rfl := (hyp_eq_of_mem h.mem_hyp hH' hw hw).1
        exact Or.inr ⟨Z, hZ, H', h⟩
      · exact absurd rfl (ds_ne_hyp h₀.mem_ds h.mem_hyp)

/-- **A component of the non-isolated points of `P` is a connected component of `P`**, in a
T₁ space. -/
theorem component_of_mem_nonisolatedComponents [T1Space M] {P : Set M}
    (hZ : Z ∈ nonisolatedComponents P) : ∃ x ∈ P, Z = connectedComponentIn P x := by
  obtain ⟨x, hx, rfl⟩ := hZ
  refine ⟨x, hx.1, subset_antisymm (connectedComponentIn_mono x sdiff_subset) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx.1) fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hiso => ?_⟩
  have he := component_eq_singleton_of_isolated hy hiso.2
  have hxy : x = y := by
    have := mem_connectedComponentIn hx.1; rw [he] at this; exact this
  exact hx.2 (hxy ▸ hiso)

/-- **The hypothesis of (b), from the frontier**: if the non-isolated photons in the closure of `T`
lie in one connected component of the photons, `closure T` meets at most one component of the
non-isolated photons. -/
theorem subsingleton_of_subset_component [T1Space M] {K : Set M}
    (hK : ∃ y, K = connectedComponentIn A.photonPart y)
    (h : ∀ x ∈ A.photonPart, ¬ IsIsolatedPt A.photonPart x → x ∈ closure T → x ∈ K) :
    {Z ∈ nonisolatedComponents A.photonPart | (Z ∩ closure T).Nonempty}.Subsingleton := by
  obtain ⟨y, rfl⟩ := hK
  have key : ∀ Z ∈ nonisolatedComponents A.photonPart, (Z ∩ closure T).Nonempty →
      Z = connectedComponentIn A.photonPart y := by
    rintro Z hZ ⟨z, hz, hzT⟩
    have hzS : z ∈ A.photonPart \ isolatedPts A.photonPart := by
      obtain ⟨x, -, rfl⟩ := hZ; exact connectedComponentIn_subset _ _ hz
    have hzK := h z hzS.1 (fun h' => hzS.2 ⟨hzS.1, h'⟩) hzT
    obtain ⟨x, -, rfl⟩ := component_of_mem_nonisolatedComponents hZ
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzK).symm
  exact fun Z hZ Z' hZ' => (key Z hZ.1 hZ.2).trans (key Z' hZ'.1 hZ'.2).symm

/-- **The hypothesis of (b) for a disc**: on a compact singular HS-surface the closure of a region
which is an open disc meets at most one component of the non-isolated photons. -/
theorem subsingleton_of_isOpenDisk [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hT : IsRegion A T) (hD : IsOpenDisk T) :
    {Z ∈ nonisolatedComponents A.photonPart | (Z ∩ closure T).Nonempty}.Subsingleton := by
  haveI := hA.1.t2Space
  obtain ⟨-, y, -, -, hsub⟩ := hT.disk hA hD
  exact subsingleton_of_subset_component ⟨y, rfl⟩ fun x hx _ hxT =>
    hsub (hT.subset_frontier hA (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hxT) rfl)

/-! ## 5. (c) A chain of three regions -/

/-- **(c), without discs, annuli or compactness.** `T` is the de Sitter side of `C₁` and of `C₂`,
with hyperbolic sides `H₁` and `H₂`, and the non-isolated photons in the closures of `T`, `H₁`, `H₂`
are all in `C₁ ∪ C₂`. Then `T` is the only de Sitter region, and the hyperbolic regions are `H₁`, of
sign `b₁`, and `H₂`, of sign `b₂`. The statement allows `C₁ = C₂` (`exists_extreme_star`) and does
not exclude `H₁ = H₂` with `C₁ ≠ C₂`: it then gives one de Sitter and one hyperbolic region. No
instance of that second situation is given here. -/
theorem regions_of_chain [PreconnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h₁ : Sides A C₁ b₁ T H₁) (h₂ : Sides A C₂ b₂ T H₂)
    (hT : ∀ x ∈ A.photonPart, ¬ IsIsolatedPt A.photonPart x → x ∈ closure T → x ∈ C₁ ∪ C₂)
    (hH₁ : ∀ x ∈ A.photonPart, ¬ IsIsolatedPt A.photonPart x → x ∈ closure H₁ → x ∈ C₁ ∪ C₂)
    (hH₂ : ∀ x ∈ A.photonPart, ¬ IsIsolatedPt A.photonPart x → x ∈ closure H₂ → x ∈ C₁ ∪ C₂) :
    A.dsRegions = {T} ∧
      ∀ b H, H ∈ A.hypRegions b ↔ (b = b₁ ∧ H = H₁) ∨ (b = b₂ ∧ H = H₂) := by
  have key := region_mem_of_closed_under_sides hA hhd (𝓕 := {T, H₁, H₂})
    ⟨T, Or.inl rfl, Or.inl h₁.mem_ds⟩ fun x hx hiso b D H h => ?_
  · refine ⟨subset_antisymm (fun D hD => ?_) (singleton_subset_iff.2 h₁.mem_ds), fun b H => ⟨?_, ?_⟩⟩
    · rcases key D (Or.inl hD) with h | h | h
      · exact h
      · exact absurd h (ds_ne_hyp hD h₁.mem_hyp)
      · exact absurd h (ds_ne_hyp hD h₂.mem_hyp)
    · intro hH
      obtain ⟨w, hw⟩ := region_nonempty (Or.inr ⟨b, hH⟩ : IsRegion A H)
      rcases key H (Or.inr ⟨b, hH⟩) with h | h | h
      · exact absurd h.symm (ds_ne_hyp h₁.mem_ds hH)
      · exact Or.inl (hyp_eq_of_mem hH h₁.mem_hyp hw (h ▸ hw))
      · exact Or.inr (hyp_eq_of_mem hH h₂.mem_hyp hw (h ▸ hw))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h₁.mem_hyp
      · exact h₂.mem_hyp
  -- at a photon of `C₁ ∪ C₂` both sides are in the family
  have hmem : x ∈ C₁ ∪ C₂ → D ∈ ({T, H₁, H₂} : Set (Set M)) ∧ H ∈ ({T, H₁, H₂} : Set (Set M)) := by
    rintro (hx | hx)
    · exact ⟨Or.inl (h₁.ds_unique D h.mem_ds ⟨x, hx, h.closure_ds rfl⟩),
        Or.inr (Or.inl (h₁.hyp_unique b H h.mem_hyp ⟨x, hx, h.closure_hyp rfl⟩).2)⟩
    · exact ⟨Or.inl (h₂.ds_unique D h.mem_ds ⟨x, hx, h.closure_ds rfl⟩),
        Or.inr (Or.inr (h₂.hyp_unique b H h.mem_hyp ⟨x, hx, h.closure_hyp rfl⟩).2)⟩
  have hin : ∀ {U}, U ∈ ({T, H₁, H₂} : Set (Set M)) → x ∈ closure U → x ∈ C₁ ∪ C₂ := by
    rintro U (rfl | rfl | rfl) hU
    · exact hT x hx hiso hU
    · exact hH₁ x hx hiso hU
    · exact hH₂ x hx hiso hU
  exact ⟨fun hD => (hmem (hin hD (h.closure_ds rfl))).2,
    fun hH => (hmem (hin hH (h.closure_hyp rfl))).1⟩

/-- **A non-isolated photon in the closure of `H` is in the frontier of `H̄`**: `H̄` adds isolated
photons only. -/
theorem mem_frontier_hypCompletion (hH : H ∈ A.hypRegions b) (hx : x ∈ A.photonPart)
    (hiso : ¬ IsIsolatedPt A.photonPart x) (hxH : x ∈ closure H) :
    x ∈ frontier (hypCompletion A H) := by
  refine ⟨closure_mono (subset_hypCompletion H) hxH, fun hi => ?_⟩
  rcases interior_subset hi with h | ⟨-, L, _, C, hC, b', hb'⟩
  · exact notMem_region_of_photon hx (Or.inr ⟨b, hH⟩) h
  · exact hiso (hC.photon_isolated_of_cuspExtreme ⟨b', Or.inl rfl⟩ hb')

/-- **The photons of a set `Z` with two sides are not isolated.** -/
theorem not_isolated_of_sides (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) {D : Set M}
    (h : Sides A Z b D H) (hx : x ∈ A.photonPart) (hxZ : x ∈ Z) :
    ¬ IsIsolatedPt A.photonPart x := by
  intro hiso
  obtain ⟨-, b', -, h'⟩ := isolated_photon_sides hA hx (not_highDegree_of_photon hhd hx) hiso
  obtain ⟨U, hP⟩ : ∃ U, PuncturedIn A x U := by
    rcases h' with ⟨-, U, -, hP⟩ | ⟨-, U, -, hP⟩ <;> exact ⟨U, hP⟩
  exact ds_ne_hyp h.mem_ds h.mem_hyp ((hP.ds_unique D h.mem_ds (h.closure_ds hxZ)).trans
    (hP.hyp_unique b H h.mem_hyp (h.closure_hyp hxZ)).symm)

/-- **A connected component of the photons with two sides is a component of the non-isolated
photons**: in (c) the two readings of « component » agree. -/
theorem mem_nonisolatedComponents_of_sides (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) {D : Set M}
    (hZ : ∃ x ∈ A.photonPart, Z = connectedComponentIn A.photonPart x) (h : Sides A Z b D H) :
    Z ∈ nonisolatedComponents A.photonPart := by
  obtain ⟨x, hx, rfl⟩ := hZ
  have hsub : connectedComponentIn A.photonPart x ⊆ A.photonPart \ isolatedPts A.photonPart :=
    fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hi =>
      not_isolated_of_sides hA hhd h (connectedComponentIn_subset _ _ hy) hy hi.2⟩
  have hxx := mem_connectedComponentIn hx
  exact ⟨x, hsub hxx, subset_antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxx hsub)
    (connectedComponentIn_mono x sdiff_subset)⟩

/-- **If `H̄` is an open disc, its frontier is the component of photons `Z` that has `H` for its
hyperbolic side.** -/
theorem frontier_hypCompletion_eq_of_sides [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) {D : Set M}
    (hZ : ∃ x ∈ A.photonPart, Z = connectedComponentIn A.photonPart x) (h : Sides A Z b D H)
    (hD : IsOpenDisk (hypCompletion A H)) : frontier (hypCompletion A H) = Z := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  have hZP : Z ⊆ A.photonPart := by
    obtain ⟨x, -, rfl⟩ := hZ; exact connectedComponentIn_subset _ _
  exact IsOpenDisk.frontier_eq hD isClosed_closure.isCompact
    (frontier_hypCompletion_subset_photonPart h.mem_hyp) hZ fun x hx =>
      mem_frontier_hypCompletion h.mem_hyp (hZP hx) (not_isolated_of_sides hA hhd h (hZP hx) hx)
        (h.closure_hyp hx)

/-- **(c) A de Sitter region between two completed discs**: on a compact connected singular
HS-surface no photon of which has degree `≥ 4`, let `C₁`, `C₂` be connected components of the photons,
`T` the de Sitter side and `H₁`, `H₂` the hyperbolic sides of them, `frontier T = C₁ ∪ C₂`, and `H̄₁`,
`H̄₂` open discs (`H̄` the completion of l.1941–1942). Then `T` is the only de Sitter region, `H₁`, `H₂`
are the only hyperbolic regions, over both signs, and `H₁ = H₂` if and only if `C₁ = C₂`: two
different ends of `T` do not bound the same hyperbolic region, because `frontier H̄ᵢ = Cᵢ`.
`C₁ = C₂` is not excluded by the hypotheses. -/
theorem regions_of_two_disks [CompactSpace M] [PreconnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hC₁ : ∃ x ∈ A.photonPart, C₁ = connectedComponentIn A.photonPart x)
    (hC₂ : ∃ x ∈ A.photonPart, C₂ = connectedComponentIn A.photonPart x)
    (hT : frontier T = C₁ ∪ C₂) (h₁ : Sides A C₁ b₁ T H₁) (h₂ : Sides A C₂ b₂ T H₂)
    (hD₁ : IsOpenDisk (hypCompletion A H₁)) (hD₂ : IsOpenDisk (hypCompletion A H₂)) :
    A.dsRegions = {T} ∧
      (∀ b H, H ∈ A.hypRegions b ↔ (b = b₁ ∧ H = H₁) ∨ (b = b₂ ∧ H = H₂)) ∧
      (H₁ = H₂ ↔ C₁ = C₂) := by
  have hf₁ := frontier_hypCompletion_eq_of_sides hA hhd hC₁ h₁ hD₁
  have hf₂ := frontier_hypCompletion_eq_of_sides hA hhd hC₂ h₂ hD₂
  obtain ⟨k1, k2⟩ := regions_of_chain hA hhd h₁ h₂
    (fun x hx _ hxT => hT ▸ IsRegion.subset_frontier hA (Or.inl h₁.mem_ds)
      (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hxT) rfl)
    (fun x hx hiso hxH => Or.inl (hf₁ ▸ mem_frontier_hypCompletion h₁.mem_hyp hx hiso hxH))
    (fun x hx hiso hxH => Or.inr (hf₂ ▸ mem_frontier_hypCompletion h₂.mem_hyp hx hiso hxH))
  refine ⟨k1, k2, fun h => by rw [← hf₁, ← hf₂, h], fun h => ?_⟩
  subst h
  obtain ⟨x, hx, hC⟩ := hC₁
  have hxC : x ∈ C₁ := hC ▸ mem_connectedComponentIn hx
  exact (h₂.hyp_unique b₁ H₁ h₁.mem_hyp ⟨x, hxC, h₁.closure_hyp hxC⟩).2

/-- **(c), for an annulus `T` adjacent to two hyperbolic regions along two circles of photons**
(`IsAdjacentAlong`, DEC-314 (a)), `C₁ ≠ C₂`: the form of the first step of the printed proof
(l.2215–2217). `frontier T = C₁ ∪ C₂` is here a conclusion. -/
theorem regions_of_annulus_two_disks [CompactSpace M] [PreconnectedSpace M]
    (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hR : IsOpenAnnulus T) (hH₁ : H₁ ∈ A.hypRegions b₁) (hH₂ : H₂ ∈ A.hypRegions b₂)
    (h₁ : IsAdjacentAlong A T H₁ C₁) (h₂ : IsAdjacentAlong A T H₂ C₂) (hne : C₁ ≠ C₂)
    (hD₁ : IsOpenDisk (hypCompletion A H₁)) (hD₂ : IsOpenDisk (hypCompletion A H₂)) :
    A.dsRegions = {T} ∧
      (∀ b H, H ∈ A.hypRegions b ↔ (b = b₁ ∧ H = H₁) ∨ (b = b₂ ∧ H = H₂)) ∧
      H₁ ≠ H₂ ∧ frontier T = C₁ ∪ C₂ ∧ Disjoint C₁ C₂ := by
  obtain ⟨-, hf, hd⟩ := dsRegion_ends_eq_pair hA hT hR h₁ h₂ hne
  obtain ⟨k1, k2, k3⟩ := regions_of_two_disks hA hhd h₁.component h₂.component hf
    (sides_of_isAdjacentAlong hA hhd hT hH₁ h₁) (sides_of_isAdjacentAlong hA hhd hT hH₂ h₂) hD₁ hD₂
  exact ⟨k1, k2, fun h => hne (k3.1 h), hf, hd⟩

/-- **(c) with opposite signs**, the form of case (1) (l.2181–2182): one hyperbolic region of each
sign. -/
theorem hypRegions_of_sign_ne (hb : b₁ ≠ b₂)
    (h : ∀ b H, H ∈ A.hypRegions b ↔ (b = b₁ ∧ H = H₁) ∨ (b = b₂ ∧ H = H₂)) :
    A.hypRegions b₁ = {H₁} ∧ A.hypRegions b₂ = {H₂} := by
  constructor <;> ext H <;> rw [h, mem_singleton_iff]
  · simp [hb]
  · simp [hb.symm]

/-! ## 6. Instances -/

section Instances

/-- `HS²` is connected. -/
theorem connectedSpace_hs2 : ConnectedSpace (HS 2) :=
  hs2HomeomorphSph2.symm.surjective.connectedSpace hs2HomeomorphSph2.symm.continuous

/-- Without singular points `H̄ = H`. -/
theorem hypCompletion_eq_of_sing_empty (h : A.sing = ∅) : hypCompletion A H = H := by
  refine subset_antisymm ?_ (subset_hypCompletion H)
  rintro x (hx | ⟨-, L, _, C, hC, -⟩)
  · exact hx
  · exact absurd (h ▸ hC.mem_sing) (notMem_empty x)

/-- **Instance of (c) (`HS²`)**: every hypothesis of `regions_of_annulus_two_disks` and of
`regions_of_two_disks`, for `T = dS²`, `H₁ = ℍ²₊`, `H₂ = ℍ²₋`, with the conclusion. -/
theorem hs2_regions_of_two_disks :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    IsSingularHSSurface (HS 2) A ∧ CompactSpace (HS 2) ∧ ConnectedSpace (HS 2) ∧
      (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧
      HS.piece 2 .deSitter ∈ A.dsRegions ∧ IsOpenAnnulus (HS.piece 2 .deSitter) ∧
      HS.piece 2 .hypPlus ∈ A.hypRegions true ∧ HS.piece 2 .hypMinus ∈ A.hypRegions false ∧
      IsAdjacentAlong A (HS.piece 2 .deSitter) (HS.piece 2 .hypPlus) (HS.piece 2 .bdPlus) ∧
      IsAdjacentAlong A (HS.piece 2 .deSitter) (HS.piece 2 .hypMinus) (HS.piece 2 .bdMinus) ∧
      HS.piece 2 .bdPlus ≠ HS.piece 2 .bdMinus ∧
      IsOpenDisk (hypCompletion A (HS.piece 2 .hypPlus)) ∧
      IsOpenDisk (hypCompletion A (HS.piece 2 .hypMinus)) ∧
      frontier (HS.piece 2 .deSitter) = HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus ∧
      Sides A (HS.piece 2 .bdPlus) true (HS.piece 2 .deSitter) (HS.piece 2 .hypPlus) ∧
      Sides A (HS.piece 2 .bdMinus) false (HS.piece 2 .deSitter) (HS.piece 2 .hypMinus) ∧
      (A.dsRegions = {HS.piece 2 .deSitter} ∧
        (∀ b H, H ∈ A.hypRegions b ↔
          (b = true ∧ H = HS.piece 2 .hypPlus) ∨ (b = false ∧ H = HS.piece 2 .hypMinus)) ∧
        HS.piece 2 .hypPlus ≠ HS.piece 2 .hypMinus) := by
  intro A
  haveI := connectedSpace_hs2
  obtain ⟨hA, hcpt, hhd, hT, hR, h₁, -, -, hf, -⟩ := hs2_deSitter_other_boundary
  obtain ⟨-, -, h₂, hne⟩ := hs2_adjacent
  have s₁ := (hs2_sides true).2.2.2
  have s₂ := (hs2_sides false).2.2.2
  have hD₁ : IsOpenDisk (hypCompletion A (HS.piece 2 .hypPlus)) := by
    rw [hypCompletion_eq_of_sing_empty rfl]
    exact ⟨HS.isOpen_hypPlus, ⟨HS.hypPlusHomeomorphPlane⟩⟩
  have hD₂ : IsOpenDisk (hypCompletion A (HS.piece 2 .hypMinus)) := by
    rw [hypCompletion_eq_of_sing_empty rfl]
    exact ⟨isOpen_piece_hypPiece false, ⟨HS.hypMinusHomeomorphPlane⟩⟩
  obtain ⟨k1, k2, k3, -⟩ := regions_of_annulus_two_disks hA hhd hT hR s₁.mem_hyp s₂.mem_hyp h₁ h₂
    hne hD₁ hD₂
  exact ⟨hA, hcpt, inferInstance, hhd, hT, hR, s₁.mem_hyp, s₂.mem_hyp, h₁, h₂, hne, hD₁, hD₂, hf,
    s₁, s₂, k1, k2, k3⟩

/-- **The hypothesis of (b) is not removable**: on `HS²` it fails for `dS²`, and there are two
hyperbolic regions, one of each sign (also the hypotheses of `exists_dsRegion_between_signs`; the
others are in `hs2_regions_of_two_disks`). -/
theorem hs2_not_subsingleton :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    HS.piece 2 .deSitter ∈ A.dsRegions ∧
      ¬ {Z ∈ nonisolatedComponents A.photonPart |
        (Z ∩ closure (HS.piece 2 .deSitter)).Nonempty}.Subsingleton ∧
      (A.hypRegions true).Nonempty ∧ (A.hypRegions false).Nonempty := by
  intro A
  haveI := connectedSpace_hs2
  obtain ⟨hA, hhd, -, s₁⟩ := hs2_sides true
  obtain ⟨-, -, -, s₂⟩ := hs2_sides false
  refine ⟨s₁.mem_ds, fun h => ?_, ⟨_, s₁.mem_hyp⟩, ⟨_, s₂.mem_hyp⟩⟩
  have := hypRegion_unique_of_subsingleton hA hhd (fun T hT => by
    rw [SingularHSStructure.dsRegions_ofHSSurface_hs2, mem_singleton_iff] at hT
    subst hT; exact h) _ _ _ _ s₁.mem_hyp s₂.mem_hyp
  exact absurd this.1 (by decide)

open PosposGlue PosposCausal PosposBoth PosposBothComplete PosposComplete in
/-- **The discs of (c) are not removable**: on some compact, connected and causal
singular HS-surface every hypothesis of `regions_of_two_disks` holds, except that `H̄₁`, `H̄₂` are not
open discs, and `T` is not the only de Sitter region. The proof takes the completed double `S̄₂` of
`GX.BBS.HSPosposBothAssembly` at `ζ = 1`, `λ = -1`. Not in the statement: that surface is
`IsPositive` and not `IsPositiveGlue` (`Assembled.isPositive_iff`, `Assembled.isPositiveGlue_iff`), and
which of the two is « positive » (l.1862) is OQ-179, open; whether `T` is an annulus. Nothing is claimed
about `bbsthm:thierry`, whose surface is a sphere (l.2176). -/
theorem exists_two_disks_needed :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M),
      IsSingularHSSurface M A ∧ CompactSpace M ∧ ConnectedSpace M ∧ A.IsCausal ∧
      (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧
      ∃ T H₁ H₂ C₁ C₂ : Set M, IsAdjacentAlong A T H₁ C₁ ∧ IsAdjacentAlong A T H₂ C₂ ∧ C₁ ≠ C₂ ∧
        frontier T = C₁ ∪ C₂ ∧ Sides A C₁ true T H₁ ∧ Sides A C₂ false T H₂ ∧
        IsOpenAnnulus H₁ ∧ IsOpenAnnulus H₂ ∧
        ¬ IsOpenDisk (hypCompletion A H₁) ∧ ¬ IsOpenDisk (hypCompletion A H₂) ∧
        ∃ T' ∈ A.dsRegions, T' ≠ T := by
  obtain ⟨L, _, C, D, Ψ, -, h, hc, hs⟩ := exists_double_sides true
  haveI := h.compactSpace
  haveI := h.connectedSpace
  have hA := h.isSingularHSSurface
  have hcp := (hypCompletion_of_assembled h ((Sbar D one_pos).hypPart true)).symm
  have hcm := (hypCompletion_of_assembled h ((Sbar D one_pos).hypPart false)).symm
  obtain ⟨a₁, -⟩ := h.adjacent true
  obtain ⟨a₂, -⟩ := h.adjacent false
  obtain ⟨-, s₁, -, t₁⟩ := hs true
  obtain ⟨-, s₂, -, t₂⟩ := hs false
  have hann := fun b => (assembled_hyp_ends h b).1
  refine ⟨_, _, Sbar D one_pos, hA, h.compactSpace, h.connectedSpace, hc.2 rfl,
    not_highDegree_of_isCausal (hc.2 rfl), _, _, _, _, _, a₁, a₂, ?_, ?_, s₁, s₂, hann true,
    hann false, ?_, ?_, _, t₁.mem_ds, h.ds_ne.symm⟩
  · -- the two circles have photons of different signs
    intro he
    obtain ⟨x, hx, hC⟩ := a₁.component
    have hxC : x ∈ circ D one_pos Ψ true := hC ▸ mem_connectedComponentIn hx
    exact absurd (bdPart_sign_unique hx (s₁.sign hxC) (s₂.sign (he ▸ hxC))) (by decide)
  · have hR : IsRegion (Sbar D one_pos) (Ψ '' DI one_pos (cond true (-1) 1)) := Or.inl s₁.mem_ds
    refine subset_antisymm (fun x hx => ?_) (union_subset
      (hR.subset_frontier hA a₁.subset_photonPart s₁.closure_ds)
      (hR.subset_frontier hA a₂.subset_photonPart s₂.closure_ds))
    have hxP := hR.frontier_subset hA hx
    rw [(adjacent_spec h.isFullIso h.hasType).2] at hxP
    have hxT := frontier_subset_closure hx
    rcases hxP with hx' | hx' | hx'
    · exact hx'
    · exact absurd (t₁.ds_unique _ s₁.mem_ds ⟨x, hx', hxT⟩) h.ds_ne
    · exact absurd (t₂.ds_unique _ s₁.mem_ds ⟨x, hx', hxT⟩) h.ds_ne
  · rw [← hcp]; exact not_isOpenDisk_of_isOpenAnnulus (hann true)
  · rw [← hcm]; exact not_isOpenDisk_of_isOpenAnnulus (hann false)

/-- **Instance of (a)**: the hypotheses of `thierryBigBang_of_dsRegions_eq_empty`, and its
conclusion, for the double of every hyperbolic triangle (l.2232–2233). -/
theorem double_bigBang (t : HypTriangle) :
    IsSingularHSSurface t.HypDouble t.coneStructure.toHS ∧ ConnectedSpace t.HypDouble ∧
      (∀ x ∈ t.coneStructure.toHS.sing, x ∈ t.coneStructure.toHS.photonPart →
        ¬ t.coneStructure.toHS.HasHighDegreeAt x) ∧
      t.coneStructure.toHS.dsRegions = ∅ ∧
      t.coneStructure.toHS.ThierryBigBang ∧ ∃! H, ∃ b, H ∈ t.coneStructure.toHS.hypRegions b := by
  obtain ⟨hA, -, hc, -, -, -, -, h, -, -⟩ := t.double_thierryBigBang
  haveI : ConnectedSpace t.HypDouble := inferInstanceAs (ConnectedSpace Sph2)
  have hhd := not_highDegree_of_isCausal hc
  exact ⟨hA, inferInstance, hhd, h.1, thierryBigBang_of_dsRegions_eq_empty hA hhd h.1⟩

/-- **Instance of (a)**, the triangle being given: `α = (π/4, π/4, π/4)`. -/
theorem exists_double_bigBang : ∃ t : HypTriangle, t.α = (fun _ => Real.pi / 4) ∧
    IsSingularHSSurface t.HypDouble t.coneStructure.toHS ∧ ConnectedSpace t.HypDouble ∧
      (∀ x ∈ t.coneStructure.toHS.sing, x ∈ t.coneStructure.toHS.photonPart →
        ¬ t.coneStructure.toHS.HasHighDegreeAt x) ∧
      t.coneStructure.toHS.dsRegions = ∅ ∧
      t.coneStructure.toHS.ThierryBigBang ∧ ∃! H, ∃ b, H ∈ t.coneStructure.toHS.hypRegions b := by
  obtain ⟨t, ht⟩ := exists_hypTriangle_pi_div_four
  exact ⟨t, ht, double_bigBang t⟩

/-- **Instance of the twin of (a)**: the hypotheses of
`dsRegions_eq_singleton_of_hypRegions_eq_empty`, and its conclusion, for the double of the kite
(l.2233–2253, case (4)). It has no photon, so its one region also satisfies the hypothesis of
`region_unique_of_isolated`. -/
theorem kite_dsRegions :
    IsSingularHSSurface dsKite.DSDouble dsKiteDouble ∧
      ConnectedSpace dsKite.DSDouble ∧
      (∀ x ∈ dsKiteDouble.sing, x ∈ dsKiteDouble.photonPart →
        ¬ dsKiteDouble.HasHighDegreeAt x) ∧
      (∀ b, dsKiteDouble.hypRegions b = ∅) ∧
      dsKiteDouble.photonPart = ∅ ∧
      ∃ D, dsKiteDouble.dsRegions = {D} := by
  obtain ⟨hA, ⟨e⟩, hc, -, -, -, -, -, -, -, h1, h2, h3, -⟩ :=
    dsKiteDouble_thierryWhiteBlack
  haveI : ConnectedSpace dsKite.DSDouble :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have hhd := not_highDegree_of_isCausal hc
  have hhyp : ∀ b, dsKiteDouble.hypRegions b = ∅ := fun b => by
    cases b
    · exact h2
    · exact h1
  refine ⟨hA, inferInstance, hhd, hhyp, eq_empty_iff_forall_notMem.2 fun x hx => ?_,
    dsRegions_eq_singleton_of_hypRegions_eq_empty hA hhd hhyp⟩
  exact notMem_region_of_photon hx (Or.inl (h3 ▸ mem_singleton univ)) (mem_univ x)

/-- **Instance of (b), and of `regions_of_chain` with `C₁ = C₂`**: for each `b`, the suspension of a
circle of type `.extremeBTZ b`, as in `GX.AnnulusSides.exists_extreme_other_boundary`. There is one
component `Z` of the non-isolated photons that contains the non-isolated photons of the closures of
`T` and of `H`; `T` is the one de Sitter region, and `H`, of sign `!b`, the one hyperbolic region over
both signs. -/
theorem exists_extreme_star (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.extremeBTZ b) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      CompactSpace (BiSusp L) ∧ ConnectedSpace (BiSusp L) ∧
      (∀ x ∈ Δ.suspStructure.sing, x ∈ Δ.suspStructure.photonPart →
        ¬ Δ.suspStructure.HasHighDegreeAt x) ∧
      (∀ T ∈ Δ.suspStructure.dsRegions,
        {Z ∈ nonisolatedComponents Δ.suspStructure.photonPart |
          (Z ∩ closure T).Nonempty}.Subsingleton) ∧
      ∃ T H Z : Set (BiSusp L), Z ∈ nonisolatedComponents Δ.suspStructure.photonPart ∧
        Sides Δ.suspStructure Z (!b) T H ∧
        (∀ x ∈ Δ.suspStructure.photonPart, ¬ IsIsolatedPt Δ.suspStructure.photonPart x →
          (x ∈ closure T → x ∈ Z) ∧ (x ∈ closure H → x ∈ Z)) ∧
        Δ.suspStructure.dsRegions = {T} ∧
        ∀ b' H', H' ∈ Δ.suspStructure.hypRegions b' ↔ b' = (!b) ∧ H' = H := by
  obtain ⟨-, L, _, C, Δ, hC⟩ := exists_suspension_types b
  haveI := C.nonempty
  obtain ⟨-, -, hcl, -⟩ := extreme_hyphyp Δ hC
  obtain ⟨hA, hcpt, T, H, Z, hT, hH, hadj, -, -, hf, -, -, -, hD, hfH, hds, -⟩ := extreme_ends Δ hC
  haveI := hcl.connectedSpace
  haveI := hA.1.t2Space
  have hhd := not_highDegree_of_isCausal hcl.isCausal
  have hS := sides_of_isAdjacentAlong hA hhd hT hH hadj
  have hNi := Δ.isApexLink_north.photon_isolated_of_cuspExtreme ⟨b, Or.inr rfl⟩ hC
  have k1 : ∀ x ∈ Δ.suspStructure.photonPart, ¬ IsIsolatedPt Δ.suspStructure.photonPart x →
      x ∈ closure T → x ∈ Z := fun x hx hiso hxT => by
    have : x ∈ frontier T := IsRegion.subset_frontier hA (Or.inl hT)
      (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hxT) rfl
    rw [hf] at this
    exact this.resolve_right fun h => hiso (by rw [mem_singleton_iff.1 h]; exact hNi)
  have k2 : ∀ x ∈ Δ.suspStructure.photonPart, ¬ IsIsolatedPt Δ.suspStructure.photonPart x →
      x ∈ closure H → x ∈ Z := fun x hx hiso hxH =>
    hfH ▸ mem_frontier_hypCompletion hH hx hiso hxH
  obtain ⟨-, j2⟩ := regions_of_chain hA hhd hS hS (fun x h1 h2 h3 => Or.inl (k1 x h1 h2 h3))
    (fun x h1 h2 h3 => Or.inl (k2 x h1 h2 h3)) fun x h1 h2 h3 => Or.inl (k2 x h1 h2 h3)
  refine ⟨L, inferInstance, C, Δ, hC, hA, hcpt, inferInstance, hhd, fun T' hT' => ?_, T, H, Z,
    mem_nonisolatedComponents_of_sides hA hhd hadj.component hS, hS,
    fun x h1 h2 => ⟨k1 x h1 h2, k2 x h1 h2⟩, hds, fun b' H' => by rw [j2, or_self]⟩
  rw [hds, mem_singleton_iff] at hT'
  subst hT'
  obtain ⟨y, -, hy⟩ := hadj.component
  exact subsingleton_of_subset_component ⟨y, hy⟩ k1

/-- **Instance of (b) with two de Sitter regions**: for each `ε`, the suspension of a circle of type
`btzType ε`. Both de Sitter regions `U ≠ V` are open discs, each is the de Sitter side of a component
with hyperbolic side `H`, and `H` is the only hyperbolic region, over both signs. -/
theorem exists_btz_star (ε : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (GammaLinkCircle.btzType ε) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      CompactSpace (BiSusp L) ∧ ConnectedSpace (BiSusp L) ∧
      (∀ x ∈ Δ.suspStructure.sing, x ∈ Δ.suspStructure.photonPart →
        ¬ Δ.suspStructure.HasHighDegreeAt x) ∧
      (∀ T ∈ Δ.suspStructure.dsRegions, IsOpenDisk T ∧
        {Z ∈ nonisolatedComponents Δ.suspStructure.photonPart |
          (Z ∩ closure T).Nonempty}.Subsingleton) ∧
      ∃ H U V : Set (BiSusp L), Δ.suspStructure.dsRegions = {U, V} ∧ U ≠ V ∧
        H ∈ Δ.suspStructure.hypRegions ε ∧
        (∀ T ∈ Δ.suspStructure.dsRegions,
          ∃ Z ∈ nonisolatedComponents Δ.suspStructure.photonPart, Sides Δ.suspStructure Z ε T H) ∧
        ∀ b' H', H' ∈ Δ.suspStructure.hypRegions b' → b' = ε ∧ H' = H := by
  obtain ⟨⟨L, _, C, Δ, hC⟩, -⟩ := exists_suspension_types ε
  haveI := C.nonempty
  obtain ⟨hA, ⟨e⟩, hc, -, -, -, -, -, -, ⟨H, hH⟩, U, V, hUV, hd, hN, -, hU, hV, -⟩ :=
    Δ.btz_thierryHoles hC
  haveI : ConnectedSpace (BiSusp L) := e.symm.surjective.connectedSpace e.symm.continuous
  haveI : CompactSpace (BiSusp L) := e.symm.compactSpace
  have hhd := not_highDegree_of_isCausal hc
  have hdisk : ∀ T ∈ Δ.suspStructure.dsRegions, IsOpenDisk T := fun T hT => by
    rw [hUV] at hT
    rcases hT with rfl | rfl
    · exact hU
    · exact hV
  have h1 := fun T hT => subsingleton_of_isOpenDisk hA (Or.inl hT) (hdisk T hT)
  have hHm : H ∈ Δ.suspStructure.hypRegions ε := by rw [hH]; rfl
  exact ⟨L, inferInstance, C, Δ, hC, hA, inferInstance, inferInstance, hhd,
    fun T hT => ⟨hdisk T hT, h1 T hT⟩, H, U, V, hUV,
    fun h => Set.disjoint_left.1 hd hN (h ▸ hN), hHm, star_of_subsingleton hA hhd h1 hHm⟩

end Instances

end GX.RegionGraph
