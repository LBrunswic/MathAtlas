import GX.BBS.HSPhotonSides
import GX.BBS.HSRegionFrontier

/-!
# The two ends of an annular region of a singular HS-surface are two different components of the photons

Target `T-bbs-photon-sides` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N62 § 4),
the join of `GX.BBS.HSPhotonSides` (the sides of the photons) and
`GX.BBS.HSRegionFrontier` (the ends of a region). It removes the case `frontier T = C` which
the latter keeps (its SCOPE (a)). **No label is marked**: this is one sentence of the first paragraph
of the printed proof of `bbsprop:hyphyp`, not the proposition.
`papers/bbs/legacy/labeled/colI_v1.tex` l.2066–2070 (line breaks dropped):

> If $T$ is a disk, we are done. Hence we can assume that $T$ is homeomorphic to the annulus.
> Inverting the time if necessary we also can assume that $H$ is a past hyperbolic component. Let
> $C'$ be the other connected boundary component of $T$, \textit{i.e.} its future boundary. If $C'$ is
> an extreme BTZ-like singularity, the proposition is proved. Hence we are reduced to the case where
> $C'$ is a circle of photons.

## Main declarations (all proved, 0 `sorry`)

Names in `GX.AnnulusSides`; `𝒫 = A.photonPart`; « annulus » is `GX.IsOpenAnnulus` (DEC-293),
the ends are `annulusEnds` of `GX.EndsFrontier`, a region is `IsRegion` (de Sitter, or
hyperbolic of either sign). « No photon of degree `≥ 4` » is
`∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x`.
* **(1) One germ, one end.** `not_mem_both_ends`: point-set topology; if a set `S ⊇ U` has one germ at
  `x ∉ U` (`OneGerm`), the two ends of the annulus `U` do not both contain `x`. Near `x` the points of
  `S` are joined off the core circle of `U`.
* **(2)** `oneGerm_of_mem_closure`: at every photon without singularity of degree `≥ 4`, isolated or
  not, `dS²(Σ)`, `ℍ²₊(Σ)`, `ℍ²₋(Σ)` have one germ as soon as `x` is in their closure.
  `disjoint_annulusEnd`: the two ends of an annular region are disjoint. `not_both_ends_meet`: they do
  not both meet one connected set of photons in its closure, in particular one circle of photons.
  Neither uses compactness.
* **(3)** `component_subset_closure`: a component of `𝒫` that touches the closure of a region lies in it.
  `annulus_frontier`: on a compact surface the frontier of an annular region is the disjoint union of
  two components of `𝒫`, its two ends. `annulus_other_end`: given one of them.
  `dsRegion_other_boundary_component`, **l.2068**: for `T` an annular de Sitter region adjacent to `H`
  along the circle of photons `C`, `frontier T = C ⊔ C'`, where the other end `C'` is compact, connected,
  non-empty, and is one isolated extreme BTZ-like photon or the whole of another component of the
  non-isolated photons.
* **Instances.** `hs2_deSitter_other_boundary` (`dS²` in `HS²`, `C' = ∂ℍ²₋`);
  `exists_extreme_other_boundary b` (`C'` an extreme BTZ-like point); `assembled_hyp_ends` (the
  hyperbolic regions of the completed double of `GX.BBS.HSPosposBothAssembly`, annuli between two
  circles of photons through singularities of degree `2`).
  `assembled_ds_ends_of_annulus` is conditional and is not an instance (SCOPE (b)).

## Hypothesis checklist

| BBS | here |
|---|---|
| « positive, causal singular HS-surface » (l.2058), « closed connected » (l.1862) | ⚠ weakened: a compact singular HS-surface with no photon of degree `≥ 4`, the first clause of `IsCausal` at the photons; connectedness, positivity and the CCC clause are not used; compactness is not used in (1), (2) |
| « $T$ is homeomorphic to the annulus » | ✓ `IsOpenAnnulus T`, a hypothesis |
| « adjacent to a hyperbolic region $H$ along a circle of photons $C$ » (l.2059) | ✓ `IsAdjacentAlong A T H C` (DEC-314 (a)); that `H` is a hyperbolic region is not used |
| « the other connected boundary component » (l.2068) | ✓ `C'`, the other end, disjoint from `C` |
| « If $C'$ is an extreme BTZ-like singularity […]. Hence […] a circle of photons » | ✓ as the dichotomy, « circle » being « component of the non-isolated photons » (SCOPE (a)) |

## SCOPE (disclosed)

* **(a)** That a component of the non-isolated photons is homeomorphic to `Circle` is
  `GX.IsSingularHSSurface.photonPart_global`, under the named input of DEC-295. It is not used here.
* **(b)** The homeomorphism type of the de Sitter regions of the completed double is not determined
  (`GX.BBS.HSHyphypNonPositive` SCOPE (d)), so they are not an instance of (3);
  `assembled_ds_ends_of_annulus` says what (3) gives if they are annuli.
* **(c)** « *i.e.* its future boundary » (l.2068–2069) is not treated: no sign is attached to an end.
* **(d)** The hypothesis on degrees is not shown to be necessary. For a general annulus the two ends
  can be equal (`GX.EndsFrontier.onePoint_ends_equal`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through the
strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX.AnnulusSides

open GX.HyphypNonPositive GX.PosposBothAssembly EndsFrontier RegionFrontier PhotonSides

/-! ## 1. One germ, one end -/

/-- **The two ends of an annulus do not reach a common point `x` at which a set `S` has one germ**,
if the annulus `U ⊆ S` absorbs the connected subsets of `S` that meet it and `x ∉ U`: near `x` the
points of `S` are joined off the core circle of `U`, which separates its ends. -/
theorem not_mem_both_ends {X : Type*} [TopologicalSpace X] [T2Space X] {S U : Set X} {x : X}
    (hS : OneGerm S x) (hUS : U ⊆ S) (hxU : x ∉ U)
    (hU : ∀ K : Set X, IsPreconnected K → K ⊆ S → (K ∩ U).Nonempty → K ⊆ U)
    (e : U ≃ₜ Circle × ℝ) : ¬ (x ∈ annulusEnd e true ∧ x ∈ annulusEnd e false) := by
  rintro ⟨h1, h2⟩
  set j : Circle × ℝ → X := fun p => ((e.symm p : U) : X) with hj
  have hc : IsCompact (j '' (univ ×ˢ {0})) :=
    (isCompact_univ.prod isCompact_singleton).image (continuous_param e)
  have hx : x ∉ j '' (univ ×ˢ {0}) := by rintro ⟨p, -, rfl⟩; exact hxU (e.symm p).2
  obtain ⟨K, hK, hKS, V, hV, hVK⟩ := hS _ (hc.isClosed.isOpen_compl.mem_nhds hx)
  obtain ⟨_, hyV, p, hp, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 h1 0) V hV
  obtain ⟨_, hzV, q, hq, rfl⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 h2 0) V hV
  have hpK := hVK ⟨hyV, hUS (e.symm p).2⟩
  have hqK := hVK ⟨hzV, hUS (e.symm q).2⟩
  have hKU := hU K hK.isPreconnected (fun z hz => (hKS hz).2) ⟨_, hpK, (e.symm p).2⟩
  have hp' : 0 < p.2 := by simpa [endNhd, sgn] using hp
  have hq' : q.2 < 0 := by simpa [endNhd, sgn] using hq
  let g : K → ℝ := fun z => (e ⟨z, hKU z.2⟩).2
  have hg : Continuous g := continuous_snd.comp (e.continuous.comp (by fun_prop))
  haveI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 hK.isPreconnected
  have gp : g ⟨_, hpK⟩ = p.2 := by simp [g]
  have gq : g ⟨_, hqK⟩ = q.2 := by simp [g]
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hg ⟨⟨_, hqK⟩, (gq.trans_lt hq').le⟩
    ⟨⟨_, hpK⟩, (hp'.trans_eq gp.symm).le⟩
  exact (hKS z.2).1 ⟨e ⟨z, hKU z.2⟩, ⟨trivial, hz⟩, by simp [j]⟩

section Surface

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M} {T H U Z : Set M}

/-- **At every photon with no singularity of degree `≥ 4`, isolated or not, each of `dS²(Σ)`,
`ℍ²₊(Σ)`, `ℍ²₋(Σ)` that has `x` in its closure has one germ at `x`.** -/
theorem oneGerm_of_mem_closure (hA : IsSingularHSSurface M A) (hx : x ∈ A.photonPart)
    (hhd : ¬ A.HasHighDegreeAt x) :
    (x ∈ closure A.dsPart → OneGerm A.dsPart x) ∧
      ∀ b, x ∈ closure (A.hypPart b) → OneGerm (A.hypPart b) x := by
  -- a punctured neighbourhood in `S` keeps `x` out of the closure of a set disjoint from `S`
  have hsep : ∀ {S S' : Set M}, Disjoint S S' → x ∉ S' → (∃ V ∈ 𝓝 x, V \ {x} ⊆ S) →
      x ∉ closure S' := by
    rintro S S' hd hxS' ⟨V, hV, hVS⟩ hcl
    obtain ⟨z, hzV, hzS'⟩ := mem_closure_iff_nhds.1 hcl V hV
    exact Set.disjoint_left.1 hd (hVS ⟨hzV, fun h => hxS' (h ▸ hzS')⟩) hzS'
  have hxd := notMem_dsPart_of_photon hx
  have hxh : ∀ b, x ∉ A.hypPart b := fun b h => notMem_hypAll_of_photon hx (hypPart_subset_hypAll b h)
  have hbb : ∀ {b b' : Bool}, x ∈ bdPart A b → x ∈ closure (A.hypPart b') → b' = b := by
    intro b b' hb hcl
    by_contra hne
    obtain ⟨V, hV, hd⟩ := exists_nhds_disjoint_hypPart hb
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff_nhds.1 hcl V hV
    rw [Bool.eq_not_of_ne hne] at hz
    exact Set.disjoint_left.1 hd hzV hz
  by_cases hiso : IsIsolatedPt A.photonPart x
  · obtain ⟨hs, b, hb, h⟩ := isolated_photon_sides hA hx hhd hiso
    obtain ⟨L, _, C, hC⟩ := hA.hasApexLinks x hs
    rcases h with ⟨hT, -⟩ | ⟨hT, -⟩
    · obtain ⟨-, -, hg, hV⟩ := cuspidal_germ hC (hT L C hC)
      refine ⟨fun h => absurd h (hsep (A.disjoint_hypPart_dsPart b) hxd hV), fun b' h => ?_⟩
      rw [hbb hb h]; exact hg
    · obtain ⟨-, -, hg, hV⟩ := extremeBTZ_germ hC (hT L C hC)
      exact ⟨fun _ => hg, fun b' h =>
        absurd h (hsep (A.disjoint_hypPart_dsPart b').symm (hxh b') hV)⟩
  · obtain ⟨h1, h2⟩ := germs_of_photon hA hx hhd hiso
    obtain ⟨b, hb⟩ := exists_mem_bdPart hA hx
    refine ⟨fun _ => h1, fun b' h => ?_⟩
    rw [hbb hb h]
    exact h2.congr (exists_nhds_hypAll_eq hb)

/-- A photon of high degree is singular: the hypothesis of `GX.BBS.HSPhotonGlobal`, at every
photon. -/
theorem not_highDegree_of_photon
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hx : x ∈ A.photonPart) :
    ¬ A.HasHighDegreeAt x := fun h => by
  obtain ⟨L, _, C, hC, h'⟩ := h
  exact hhd x hC.mem_sing hx ⟨L, inferInstance, C, hC, h'⟩

/-! ## 2. The two ends of an annular region are disjoint -/

/-- **No photon is reached by both ends of an annular region**, de Sitter or hyperbolic, of a
singular HS-surface no photon of which has degree `≥ 4`. No compactness. -/
theorem disjoint_annulusEnd (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hU : IsRegion A U)
    (e : U ≃ₜ Circle × ℝ) : Disjoint (annulusEnd e true) (annulusEnd e false) := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  have hUo : IsOpen U := by
    rcases hU with hU | ⟨b, hU⟩
    · exact hA.isOpen_of_mem_dsRegions hU
    · exact hA.isOpen_of_mem_hypRegions hU
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  have hxf : x ∈ frontier U := by rw [frontier_eq_union_annulusEnd hUo e]; exact Or.inl h1
  have hx := hU.frontier_subset hA hxf
  obtain ⟨g1, g2⟩ := oneGerm_of_mem_closure hA hx (not_highDegree_of_photon hhd hx)
  have hxU : x ∉ U := fun h => hxf.2 (by rwa [hUo.interior_eq])
  have habs : ∀ {S : Set M} {y : M}, U = connectedComponentIn S y → ∀ K : Set M, IsPreconnected K →
      K ⊆ S → (K ∩ U).Nonempty → K ⊆ U := by
    rintro S y rfl K hK hKS ⟨w, hwK, hwU⟩
    rw [connectedComponentIn_eq hwU]
    exact hK.subset_connectedComponentIn hwK hKS
  rcases hU with hU | ⟨b, hU⟩
  · have hS := dsRegions_subset hU
    obtain ⟨y, -, hy⟩ := hU
    exact not_mem_both_ends (g1 (closure_mono hS hxf.1)) hS hxU (habs hy) e ⟨h1, h2⟩
  · have hS := hypRegions_subset hU
    obtain ⟨y, -, hy⟩ := hU
    exact not_mem_both_ends (g2 b (closure_mono hS hxf.1)) hS hxU (habs hy) e ⟨h1, h2⟩

/-- **The two ends of an annular region cannot both reach one connected set `Z` of photons contained
in its closure**, for instance one circle of photons: `Z` meets one end only. -/
theorem not_both_ends_meet (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hU : IsRegion A U)
    (hZ : IsPreconnected Z) (hZP : Z ⊆ A.photonPart) (hZU : Z ⊆ closure U)
    (e : U ≃ₜ Circle × ℝ) :
    ¬ ((Z ∩ annulusEnd e true).Nonempty ∧ (Z ∩ annulusEnd e false).Nonempty) := by
  haveI := hA.1.t2Space
  have hUo : IsOpen U := by
    rcases hU with hU | ⟨b, hU⟩
    · exact hA.isOpen_of_mem_dsRegions hU
    · exact hA.isOpen_of_mem_hypRegions hU
  rintro ⟨h1, h2⟩
  obtain ⟨x, -, hx1, hx2⟩ := (isPreconnected_closed_iff.1 hZ) _ _ (isClosed_limitSet e _)
    (isClosed_limitSet e _) ((hU.subset_frontier hA hZP hZU).trans
      (frontier_eq_union_annulusEnd hUo e).subset) h1 h2
  exact Set.disjoint_left.1 (disjoint_annulusEnd hA hhd hU e) hx1 hx2

/-! ## 3. The frontier of an annular region is two components of the photons -/

/-- **A component of the photons that touches a region lies in its closure.** -/
theorem component_subset_closure (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hU : IsRegion A U)
    (hx : x ∈ A.photonPart) (hxU : x ∈ closure U) :
    connectedComponentIn A.photonPart x ⊆ closure U := by
  haveI := hA.1.t2Space
  have hsub := connectedComponentIn_subset A.photonPart x
  by_cases hiso : ∃ y ∈ connectedComponentIn A.photonPart x, IsIsolatedPt A.photonPart y
  · obtain ⟨y, hy, h⟩ := hiso
    have he := component_eq_singleton_of_isolated hy h
    have hxy : x = y := by
      have := mem_connectedComponentIn hx; rw [he] at this; exact this
    rw [he, ← hxy]; exact singleton_subset_iff.2 hxU
  · push Not at hiso
    obtain ⟨b, D, H, h⟩ := sides_of_isPreconnected hA isPreconnected_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx⟩ hsub
      (fun y hy => not_highDegree_of_photon hhd (hsub hy)) hiso
    have hm : (connectedComponentIn A.photonPart x ∩ closure U).Nonempty :=
      ⟨x, mem_connectedComponentIn hx, hxU⟩
    rcases hU with hU | ⟨b', hU⟩
    · rw [h.ds_unique U hU hm]; exact h.closure_ds
    · rw [(h.hyp_unique b' U hU hm).2]; exact h.closure_hyp

/-- **The frontier of an annular region of a compact singular HS-surface with no photon of degree
`≥ 4` is the disjoint union of two different components of the photon part, its two ends.** -/
theorem annulus_frontier [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hU : IsRegion A U)
    (hR : IsOpenAnnulus U) :
    ∃ x ∈ A.photonPart, ∃ y ∈ A.photonPart,
      annulusEnds U = {connectedComponentIn A.photonPart x, connectedComponentIn A.photonPart y} ∧
      Disjoint (connectedComponentIn A.photonPart x) (connectedComponentIn A.photonPart y) ∧
      frontier U = connectedComponentIn A.photonPart x ∪ connectedComponentIn A.photonPart y := by
  haveI := hA.1.t2Space
  have hc : IsCompact (closure U) := isClosed_closure.isCompact
  obtain ⟨e⟩ := hR.2
  have hf := frontier_eq_union_annulusEnd hR.1 e
  have hP := hU.frontier_subset hA
  -- each end is a component
  have key : ∀ b, ∃ x ∈ A.photonPart, annulusEnd e b = connectedComponentIn A.photonPart x := by
    intro b
    have hE := isConnected_annulusEnd hc e b
    have hEf : annulusEnd e b ⊆ frontier U := by
      rw [hf]; cases b
      · exact subset_union_right
      · exact subset_union_left
    obtain ⟨x, hx⟩ := hE.nonempty
    have hxP := hP (hEf hx)
    have hEC := hE.isPreconnected.subset_connectedComponentIn hx (hEf.trans hP)
    have hCf : connectedComponentIn A.photonPart x ⊆ frontier U :=
      hU.subset_frontier hA (connectedComponentIn_subset _ _)
        (component_subset_closure hA hhd hU hxP (frontier_subset_closure (hEf hx)))
    refine ⟨x, hxP, subset_antisymm hEC fun z hz => ?_⟩
    by_contra hzE
    have hz' : z ∈ annulusEnd e (!b) := by
      have := hCf hz
      rw [hf] at this
      cases b
      · exact this.resolve_right hzE
      · exact this.resolve_left hzE
    refine not_both_ends_meet hA hhd hU isPreconnected_connectedComponentIn
      (connectedComponentIn_subset A.photonPart x) (hCf.trans frontier_subset_closure) e ?_
    cases b
    · exact ⟨⟨z, hz, hz'⟩, ⟨x, hEC hx, hx⟩⟩
    · exact ⟨⟨x, hEC hx, hx⟩, ⟨z, hz, hz'⟩⟩
  obtain ⟨x, hx, h1⟩ := key true
  obtain ⟨y, hy, h2⟩ := key false
  refine ⟨x, hx, y, hy, ?_, ?_, ?_⟩
  · rw [← h1, ← h2]; exact annulusEnds_eq e
  · rw [← h1, ← h2]; exact disjoint_annulusEnd hA hhd hU e
  · rw [← h1, ← h2]; exact hf

/-- **« the other boundary component »**: for a component `Z` of the photon part in the closure of an
annular region `U`, the ends of `U` are `Z` and a component `Z'` of the photon part, compact, connected,
disjoint from `Z`, and `frontier U = Z ∪ Z'`. -/
theorem annulus_other_end [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hU : IsRegion A U)
    (hR : IsOpenAnnulus U) (hZ : ∃ x ∈ A.photonPart, Z = connectedComponentIn A.photonPart x)
    (hZU : Z ⊆ closure U) :
    ∃ Z' : Set M, annulusEnds U = {Z, Z'} ∧ IsCompact Z' ∧ IsConnected Z' ∧ Disjoint Z Z' ∧
      frontier U = Z ∪ Z' ∧ ∃ y ∈ A.photonPart, Z' = connectedComponentIn A.photonPart y := by
  obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := annulus_frontier hA hhd hU hR
  obtain ⟨z, hz, rfl⟩ := hZ
  have hcl : ∀ w, IsCompact (connectedComponentIn A.photonPart w) := fun w =>
    (connectedComponentIn_isClosed_of_isClosed A.isClosed_photonPart w).isCompact
  have hcn : ∀ {w}, w ∈ A.photonPart → IsConnected (connectedComponentIn A.photonPart w) :=
    fun hw => isConnected_connectedComponentIn_iff.2 hw
  have hzf : z ∈ frontier U := hU.subset_frontier hA (connectedComponentIn_subset _ _) hZU
    (mem_connectedComponentIn hz)
  rw [h3] at hzf
  rcases hzf with h | h
  · rw [← connectedComponentIn_eq h]
    exact ⟨_, h1, hcl y, hcn hy, h2, h3, y, hy, rfl⟩
  · rw [← connectedComponentIn_eq h]
    exact ⟨_, h1.trans (pair_comm _ _), hcl x, hcn hx, h2.symm, h3.trans (union_comm _ _), x, hx, rfl⟩

/-- **l.2068, « Let $C'$ be the other connected boundary component of $T$ »**: on a compact singular
HS-surface with no photon of degree `≥ 4`, for an annular de Sitter region `T` adjacent to `H` along a
circle of photons `C` (DEC-314 (a)), `C` is one end of `T`, `frontier T = C ⊔ C'`, and the other end
`C'` is compact, connected, non-empty, and either one extreme BTZ-like point, isolated in the photons,
or the whole of another component of the non-isolated photons. -/
theorem dsRegion_other_boundary_component [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hR : IsOpenAnnulus T) {C : Set M} (h : IsAdjacentAlong A T H C) :
    ∃ C' : Set M, annulusEnds T = {C, C'} ∧ IsCompact C' ∧ IsConnected C' ∧ Disjoint C C' ∧
      frontier T = C ∪ C' ∧
        ((∃ x, C' = {x} ∧ IsIsolatedPt A.photonPart x ∧ A.IsExtremeBTZLikeAt x) ∨
          C' ∈ nonisolatedComponents A.photonPart) := by
  haveI := hA.1.t2Space
  obtain ⟨C', h1, h2, h3, h4, h5, y, hy, hC'⟩ := annulus_other_end hA hhd (Or.inl hT) hR h.component
    fun x hx => (h.subset hx).1
  refine ⟨C', h1, h2, h3, h4, h5, ?_⟩
  have hsub : C' ⊆ A.photonPart := hC' ▸ connectedComponentIn_subset _ _
  by_cases hiso : ∃ x ∈ C', IsIsolatedPt A.photonPart x
  · obtain ⟨x, hx, hxi⟩ := hiso
    refine Or.inl ⟨x, ?_, hxi, ?_⟩
    · rw [hC']; exact component_eq_singleton_of_isolated (hC' ▸ hx) hxi
    · have hxT : x ∈ closure T := frontier_subset_closure (h5 ▸ Or.inr hx)
      obtain ⟨hs, b, -, hk⟩ := isolated_photon_sides hA (hsub hx)
        (not_highDegree_of_photon hhd (hsub hx)) hxi
      obtain ⟨L, _, C₀, hC₀⟩ := hA.hasApexLinks x hs
      rcases hk with ⟨-, H', hH', hP⟩ | ⟨hT', -⟩
      · exfalso
        have he := hP.ds_unique T hT hxT
        obtain ⟨w, hw⟩ := A.isConnected_of_mem_hypRegions hH' |>.nonempty
        exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) (hypRegions_subset hH' hw)
          (dsRegions_subset hT (he ▸ hw))
      · exact ⟨L, inferInstance, C₀, hC₀, b, hT' L C₀ hC₀⟩
  · push Not at hiso
    have hyC : y ∈ C' := hC' ▸ mem_connectedComponentIn hy
    refine Or.inr ⟨y, ⟨hy, fun h' => hiso y hyC h'.2⟩, subset_antisymm ?_ ?_⟩
    · exact h3.isPreconnected.subset_connectedComponentIn hyC
        fun z hz => ⟨hsub hz, fun h' => hiso z hz h'.2⟩
    · rw [hC']; exact connectedComponentIn_mono y sdiff_subset

end Surface

/-! ## 4. Instances -/

section Instances

/-- **Instance (`dS²` in `HS²`)**: every hypothesis of `dsRegion_other_boundary_component` holds for
`T = dS²`, `H = ℍ²₊`, `C = ∂ℍ²₊`; its conclusion holds with `C' = ∂ℍ²₋`, a component of the
non-isolated photons. -/
theorem hs2_deSitter_other_boundary :
    IsSingularHSSurface (HS 2) (SingularHSStructure.ofHSSurface (HS 2)) ∧ CompactSpace (HS 2) ∧
      (∀ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).sing,
        x ∈ (SingularHSStructure.ofHSSurface (HS 2)).photonPart →
          ¬ (SingularHSStructure.ofHSSurface (HS 2)).HasHighDegreeAt x) ∧
      HS.piece 2 .deSitter ∈ (SingularHSStructure.ofHSSurface (HS 2)).dsRegions ∧
      IsOpenAnnulus (HS.piece 2 .deSitter) ∧
      IsAdjacentAlong (SingularHSStructure.ofHSSurface (HS 2)) (HS.piece 2 .deSitter)
        (HS.piece 2 .hypPlus) (HS.piece 2 .bdPlus) ∧
      annulusEnds (HS.piece 2 .deSitter) = {HS.piece 2 .bdPlus, HS.piece 2 .bdMinus} ∧
      Disjoint (HS.piece 2 .bdPlus) (HS.piece 2 .bdMinus) ∧
      frontier (HS.piece 2 .deSitter) = HS.piece 2 .bdPlus ∪ HS.piece 2 .bdMinus ∧
      HS.piece 2 .bdMinus ∈
        nonisolatedComponents (SingularHSStructure.ofHSSurface (HS 2)).photonPart := by
  obtain ⟨hA, hhd, hZ, -⟩ := hs2_sides false
  obtain ⟨hT, hadj, -, -⟩ := hs2_adjacent
  obtain ⟨-, -, -, hR, h1, h2, h3, -⟩ := hs2_deSitter
  exact ⟨hA, inferInstance, hhd, hT, hR, hadj, h1, h3, h2, hZ⟩

/-- **Instance (the other end is a point)**: for each `b`, the suspension of a circle of type
`.extremeBTZ b` satisfies every hypothesis of `dsRegion_other_boundary_component`, and there
`C' = {p̄}`, an isolated extreme BTZ-like photon. -/
theorem exists_extreme_other_boundary (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.extremeBTZ b) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      CompactSpace (BiSusp L) ∧
      (∀ x ∈ Δ.suspStructure.sing, x ∈ Δ.suspStructure.photonPart →
        ¬ Δ.suspStructure.HasHighDegreeAt x) ∧
      ∃ T H Z : Set (BiSusp L), T ∈ Δ.suspStructure.dsRegions ∧ IsOpenAnnulus T ∧
        IsAdjacentAlong Δ.suspStructure T H Z ∧
        annulusEnds T = {Z, {@BiSusp.north L C.nonempty}} ∧
        @BiSusp.north L C.nonempty ∉ Z ∧
        frontier T = Z ∪ {@BiSusp.north L C.nonempty} ∧
        IsIsolatedPt Δ.suspStructure.photonPart (@BiSusp.north L C.nonempty) ∧
        Δ.suspStructure.IsExtremeBTZLikeAt (@BiSusp.north L C.nonempty) := by
  obtain ⟨-, L, _, C, Δ, hC⟩ := exists_suspension_types b
  haveI := C.nonempty
  obtain ⟨hA, hcpt, T, H, Z, hT, -, hadj, hR, h1, h2, hN, hE, -⟩ := extreme_ends Δ hC
  refine ⟨L, inferInstance, C, Δ, hC, hA, hcpt, fun x hx _ => Δ.not_hasHighDegreeAt
    (by rw [GammaLinkCircle.hasType_iff.1 hC]; simp [LinkType.IsHighDegree]) x hx,
    T, H, Z, hT, hR, hadj, h1, hN, h2, ?_, hE⟩
  exact Δ.isApexLink_north.photon_isolated_of_cuspExtreme ⟨b, Or.inr rfl⟩ hC

section Double

open PosposGlue PosposCausal PosposBoth PosposBothComplete PosposComplete

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU}
  {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ} {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)}

/-- `circ b` and its image under the swap are different: their de Sitter sides `Ψ(D_I)`,
`Ψ(D_J)` are. -/
theorem circ_ne (h : Assembled D hζ l Ψ) (b : Bool) :
    circ D hζ Ψ b ≠ Tbar D hζ '' circ D hζ Ψ b := by
  intro he
  obtain ⟨h1, -, h3, h4⟩ := assembled_sides h b
  rw [← he] at h3 h4
  obtain ⟨-, h2, -, -⟩ := assembled_sides h b
  obtain ⟨x, hx⟩ : (circ D hζ Ψ b).Nonempty := by
    have : apex₁ D hζ b ∈ circ D hζ Ψ b ∩ (Sbar D hζ).sing := by rw [h1]; rfl
    exact ⟨_, this.1⟩
  have hDI : Ψ '' DI hζ l ∈ (Sbar D hζ).dsRegions := h2.mem_ds
  exact h.ds_ne (h4.ds_unique _ hDI ⟨x, hx, h2.closure_ds hx⟩)

/-- **Instance (the hyperbolic regions of the completed double)**: `ℍ²±(S̄₂)` is an annular region
whose two ends are `circ b` and its image under the swap, two circles of photons each through a
light-like singularity of degree `2` (`assembled_sides`, `Assembled.not_isBTZLike`); they are disjoint and make up its frontier. -/
theorem assembled_hyp_ends (h : Assembled D hζ l Ψ) (b : Bool) :
    IsOpenAnnulus ((Sbar D hζ).hypPart b) ∧
      annulusEnds ((Sbar D hζ).hypPart b) =
        {circ D hζ Ψ b, Tbar D hζ '' circ D hζ Ψ b} ∧
      Disjoint (circ D hζ Ψ b) (Tbar D hζ '' circ D hζ Ψ b) ∧
      frontier ((Sbar D hζ).hypPart b) = circ D hζ Ψ b ∪ Tbar D hζ '' circ D hζ Ψ b := by
  haveI := h.compactSpace
  have hA := h.isSingularHSSurface
  haveI := hA.1.t2Space
  have hR : IsOpenAnnulus ((Sbar D hζ).hypPart b) :=
    ⟨SingularHSStructure.isOpen_hypPart b, (h.hypRegions_eq b).2.2.2⟩
  have hU : IsRegion (Sbar D hζ) ((Sbar D hζ).hypPart b) :=
    Or.inr ⟨b, by rw [(h.hypRegions_eq b).1]; rfl⟩
  obtain ⟨a1, -, a2, -⟩ := h.adjacent b
  obtain ⟨h1, h2, h3⟩ := IsOpenAnnulus.ends_eq_pair hR isClosed_closure.isCompact
    (hU.frontier_subset hA) a1.component a2.component (circ_ne h b)
    (hU.subset_frontier hA a1.subset_photonPart fun x hx => (a1.subset hx).2)
    (hU.subset_frontier hA a2.subset_photonPart fun x hx => (a2.subset hx).2)
  exact ⟨hR, h1, h3, h2⟩

/-- **The de Sitter region `Ψ(D_I)` of the completed double**, if it is an open annulus (its
homeomorphism type is not determined, `GX.BBS.HSHyphypNonPositive` SCOPE (d)): its ends are the two
circles of photons `circ b` and `circ (!b)`, disjoint, and they make up its frontier. -/
theorem assembled_ds_ends_of_annulus (h : Assembled D hζ l Ψ)
    (hR : IsOpenAnnulus (Ψ '' DI hζ l)) (b : Bool) :
    annulusEnds (Ψ '' DI hζ l) = {circ D hζ Ψ b, circ D hζ Ψ !b} ∧
      Disjoint (circ D hζ Ψ b) (circ D hζ Ψ !b) ∧
      frontier (Ψ '' DI hζ l) = circ D hζ Ψ b ∪ circ D hζ Ψ !b := by
  haveI := h.compactSpace
  have hT : Ψ '' DI hζ l ∈ (Sbar D hζ).dsRegions := by rw [h.dsRegions_eq]; exact Or.inl rfl
  have hne : circ D hζ Ψ b ≠ circ D hζ Ψ !b := by
    intro he
    obtain ⟨h1, h2, -⟩ := assembled_sides h b
    obtain ⟨-, h2', -⟩ := assembled_sides h (!b)
    have hm : apex₁ D hζ b ∈ circ D hζ Ψ b ∩ (Sbar D hζ).sing := by rw [h1]; rfl
    have := bdPart_sign_unique (h.sing_subset hm.2) (h2.sign hm.1) (h2'.sign (he ▸ hm.1))
    cases b <;> exact absurd this (by decide)
  obtain ⟨h1, h2, h3⟩ := dsRegion_ends_eq_pair h.isSingularHSSurface hT hR (h.adjacent b).1
    (h.adjacent !b).1 hne
  exact ⟨h1, h3, h2⟩

end Double

end Instances

end GX.AnnulusSides
