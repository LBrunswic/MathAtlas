import GX.BBS.HSAnnulusSides
import GX.Topology.AnnulusFill

/-!
# An annular region of a singular HS-surface with an isolated photon in its closure is a disc once the photon is added

Target `T-bbs-annulus-fill` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N63 § 1), part (2), on `GX.Topology.AnnulusFill`. **No label is marked**: this is a step
of the printed proof of `bbsthm:thierry`, not the theorem.
`papers/bbs/legacy/labeled/colI_v1.tex` l.1941–1942, l.2184–2185 and l.2221:

> Let $\bar{H}$ be the open domain in $\Sigma$ comprising $H$ and all cuspidal singularities
> contained in the closure of $H$. (l.1941–1942)
>
> every de Sitter region is a either a disk containing a unique BTZ-like singularity, or a disk with
> an extreme BTZ-like singularity removed. (l.2184–2185)
>
> Hence, the closure of each de Sitter component is a closed disk. (l.2221)

## Main declarations (all proved, 0 `sorry`)

Names in `GX.HSAnnulusFill`; « annulus » and « disc » are `GX.IsOpenAnnulus` and
`GX.IsOpenDisk` (DEC-293); a region is `IsRegion` (de Sitter, or hyperbolic of either sign).
`A` is a singular HS-surface, `U`, `T`, `H` have compact closure.
* **(2)** `isOpenDisk_insert`: an annular region `U`, `x ∈ closure U` an isolated photon with no
  singularity of degree `≥ 4` at `x`: `insert x U` is an open disc.
* **de Sitter.** `dsAnnulus_fill`: an annular de Sitter region `T` and an extreme BTZ-like
  `x ∈ closure T`: `x ∉ T` and `insert x T` is an open disc. `isHoleRegion_of_annulus`: hence
  `A.IsHoleRegion T`, case (2) of `GX.BBS.HSThierryCases`, through its second alternative.
* **Hyperbolic.** `hypCompletion_isOpenDisk_iff`: for an annular hyperbolic region `H`, `H̄`
  (`GX.HyphypNonPositive.hypCompletion`, DEC-314 (b)) is an open disc if and only if `closure H` contains
  exactly one cuspidal point. `hypAnnulus_fill`: then `H̄ = insert x H`, `x ∉ H`.
* **Both ends at a point.** `two_isolated_sphere`: two different isolated photons in the closure of an
  annular region `U`, with no singularity of degree `≥ 4` at either: `closure U = insert y (insert x U)`
  is open and homeomorphic to `𝕊²`, and is the whole surface if that is connected.
* **The common step.** `IsPuncture U x`: `x ∉ U`, `x ∈ closure U`, `insert x U` open, and `x` is not in
  both ends of `U`. `isPuncture_of_extreme`, `isPuncture_of_cuspidal`, `isPuncture_of_isolated`;
  `IsPuncture.isOpenDisk`, `IsPuncture.sphere`.
* **Instances.** `exists_extreme_fill b`: the suspension of a circle of type `.extremeBTZ b`, for the
  de Sitter and the hyperbolic statement. `hs2_insert_not_isOpenDisk`: `dS²` in `HS²`, where no point
  added gives a disc (« isolated » is needed).

## Hypothesis checklist

| roadmap / BBS | here |
|---|---|
| « a compact singular HS-surface » | ⚠ weakened: a singular HS-surface, the closure of the one region compact |
| « no photon of degree `≥ 4` » | ⚠ weakened: `¬ A.HasHighDegreeAt x` at the point `x` only; none at an extreme BTZ-like or cuspidal point |
| « a region `U` that is an `IsOpenAnnulus` » | ✓ carried |
| « an isolated photon `x ∈ closure U` » | ✓ carried; `hs2_insert_not_isOpenDisk` for « isolated » |
| « exactly one cuspidal point in its closure » | ✓ carried, and necessary (`hypCompletion_isOpenDisk_iff`); « cuspidal » is `IsCuspidalAt`, the condition of `hypCompletion` |
| « positive », « causal », « homeomorphic to the sphere » (l.2176) | ⚠ weakened: not assumed |

## SCOPE (disclosed)

* **(a)** « closed disk » (l.2221): only `insert x T` is described, an open disc. The other end of `T` is
  not treated.
* **(b)** `two_isolated_sphere` has **no instance here on an HS-surface**: no annular region with two
  isolated photons in its closure is constructed in this file. Its topological content has one,
  `GX.AnnulusFill.onePoint_complex_ends`. A candidate, not formalized: the double of the
  triangle with vertices the photons `(1, 1, 0)`, `(−1, 1, 0)` and the de Sitter point `(0, 1, 1)`
  (coordinates `(t, x, y)`), whose sides are time-like. `GX.DSTriangle` does not cover it: its vertices
  satisfy `Q = 1`. If the region is a de Sitter one, on a compact surface no photon of which has degree `≥ 4`, it contains a
  closed causal curve or a singular point that is not BTZ-like (`GX.RegionShapes.exists_regionOver`).
  In `hypCompletion_isOpenDisk_iff` the case of two cuspidal points is excluded by
  the same argument.
* **(c)** That an annular region has an isolated photon in its closure is a hypothesis. The other
  possibility for an end, a component of the non-isolated photons, is in `GX.BBS.HSAnnulusSides`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through the
strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX.HSAnnulusFill

open GX.HyphypNonPositive GX.PosposBothAssembly GX.EndsFrontier GX.RegionFrontier GX.PhotonSides
  GX.AnnulusSides GX.AnnulusFill

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x y : M} {T H U : Set M}

/-! ## 1. The region filled at an isolated photon -/

/-- **A cuspidal singularity** (l.884–890): a point with a link at `p̄` of type `.cuspidal b`, of either
sign `b`; the condition of `GX.HyphypNonPositive.hypCompletion`. -/
def IsCuspidalAt (A : SingularHSStructure M) (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    ∃ b : Bool, C.HasType (.cuspidal b)

/-- `H̄ = H ∪ {x ∈ closure H, x cuspidal}` (l.1941–1942). -/
theorem mem_hypCompletion_iff : x ∈ hypCompletion A H ↔ x ∈ H ∨ x ∈ closure H ∧ IsCuspidalAt A x :=
  Iff.rfl

/-- The regions of a singular HS-surface are open. -/
theorem isOpen_of_isRegion (hA : IsSingularHSSurface M A) (hU : IsRegion A U) : IsOpen U := by
  rcases hU with hU | ⟨b, hU⟩
  · exact hA.isOpen_of_mem_dsRegions hU
  · exact hA.isOpen_of_mem_hypRegions hU

/-- No photon is in a region. -/
theorem notMem_of_isRegion (hU : IsRegion A U) (hx : x ∈ A.photonPart) : x ∉ U := fun h => by
  rcases hU with hU | ⟨b, hU⟩
  · exact notMem_dsPart_of_photon hx (dsRegions_subset hU h)
  · exact notMem_hypAll_of_photon hx
      (hypPart_subset_hypAll b (hypRegions_subset hU h))

/-- **`x` is a puncture of the region `U`**: `x ∉ U`, `U ∪ {x}` is open, `x ∈ closure U`, and no
parametrisation `U ≃ₜ Circle × ℝ` has `x` in both its ends. -/
structure IsPuncture (U : Set M) (x : M) : Prop where
  notMem : x ∉ U
  mem_closure : x ∈ closure U
  isOpen_insert : IsOpen (insert x U)
  not_both : ∀ e : U ≃ₜ Circle × ℝ, ¬ (x ∈ annulusEnd e true ∧ x ∈ annulusEnd e false)

/-- A point where a set `S` has one germ, and a component `U` of `S` that contains a punctured
neighbourhood of it: a puncture of `U`. -/
theorem isPuncture_of_germ [T2Space M] {S : Set M} {z : M} (hU : IsOpen U)
    (hUS : U = connectedComponentIn S z) (hg : OneGerm S x) (hP : PuncturedIn A x U)
    (hxU : x ∉ U) : IsPuncture U x where
  notMem := hxU
  mem_closure := hP.mem_closure
  isOpen_insert := by
    obtain ⟨V, hV, hxV, -, hVU⟩ := hP.nhds
    have : insert x U = V ∪ U := by
      ext w
      constructor
      · rintro (rfl | h)
        · exact Or.inl hxV
        · exact Or.inr h
      · rintro (h | h)
        · by_cases hw : w = x
          · exact Or.inl hw
          · exact Or.inr (hVU ⟨h, hw⟩)
        · exact Or.inr h
    rw [this]; exact hV.union hU
  not_both e := by
    subst hUS
    refine not_mem_both_ends hg (connectedComponentIn_subset _ _) hxU ?_ e
    rintro K hK hKS ⟨w, hwK, hwU⟩
    rw [connectedComponentIn_eq hwU]
    exact hK.subset_connectedComponentIn hwK hKS

/-- **An extreme BTZ-like point in the closure of a de Sitter region is a puncture of it.** In every
singular HS-surface; no compactness and no hypothesis on degrees. -/
theorem isPuncture_of_extreme (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hx : A.IsExtremeBTZLikeAt x) (hxT : x ∈ closure T) : IsPuncture T x := by
  haveI := hA.1.t2Space
  obtain ⟨L, _, C, hC, b, hb⟩ := hx
  obtain ⟨hp, -, hg, -⟩ := extremeBTZ_germ hC hb
  obtain ⟨-, D, -, hP⟩ := extremeBTZ_puncturedIn hC hb
  rw [← hP.ds_unique T hT hxT] at hP
  obtain ⟨z, -, hz⟩ := id hT
  exact isPuncture_of_germ (hA.isOpen_of_mem_dsRegions hT) hz hg hP
    (notMem_of_isRegion (Or.inl hT) hp)

/-- **A cuspidal point in the closure of a hyperbolic region is a puncture of it.** In every singular
HS-surface; no compactness and no hypothesis on degrees. -/
theorem isPuncture_of_cuspidal (hA : IsSingularHSSurface M A) {b : Bool} (hH : H ∈ A.hypRegions b)
    (hx : IsCuspidalAt A x) (hxH : x ∈ closure H) : IsPuncture H x := by
  haveI := hA.1.t2Space
  obtain ⟨L, _, C, hC, b', hb'⟩ := hx
  obtain ⟨hp, -, hg, -⟩ := cuspidal_germ hC hb'
  obtain ⟨-, H', hH', hP⟩ := cuspidal_puncturedIn hC hb'
  have he := hP.hyp_unique b H hH hxH
  subst he
  obtain ⟨z, -, hz⟩ := id hH'
  exact isPuncture_of_germ (hA.isOpen_of_mem_hypRegions hH) hz hg hP
    (notMem_of_isRegion (Or.inr ⟨b, hH⟩) hp)

/-- **An isolated photon with no singularity of degree `≥ 4` there is a puncture of every region that
has it in its closure.** -/
theorem isPuncture_of_isolated (hA : IsSingularHSSurface M A) (hU : IsRegion A U)
    (hx : x ∈ A.photonPart) (hhd : ¬ A.HasHighDegreeAt x) (hiso : IsIsolatedPt A.photonPart x)
    (hxU : x ∈ closure U) : IsPuncture U x := by
  obtain ⟨hs, b, -, h⟩ := isolated_photon_sides hA hx hhd hiso
  obtain ⟨L, _, C, hC⟩ := hA.hasApexLinks x hs
  rcases h with ⟨hT, H', hH', hP⟩ | ⟨hT, D, hD, hP⟩
  · have hUH : U = H' := by
      rcases hU with hU | ⟨b', hU⟩
      · exact hP.ds_unique U hU hxU
      · exact hP.hyp_unique b' U hU hxU
    subst hUH
    exact isPuncture_of_cuspidal hA hH' ⟨L, inferInstance, C, hC, b, hT L C hC⟩ hxU
  · have hUD : U = D := by
      rcases hU with hU | ⟨b', hU⟩
      · exact hP.ds_unique U hU hxU
      · exact hP.hyp_unique b' U hU hxU
    subst hUD
    exact isPuncture_of_extreme hA hD ⟨L, inferInstance, C, hC, b, hT L C hC⟩ hxU

/-- **An open annulus filled at a puncture is an open disc** (`closure U` compact). -/
theorem IsPuncture.isOpenDisk [T2Space M] (h : IsPuncture U x) (hc : IsCompact (closure U))
    (hR : IsOpenAnnulus U) : IsOpenDisk (insert x U) :=
  ⟨h.isOpen_insert, nonempty_plane_of_isOpen_insert hR.1 hc h.notMem h.mem_closure h.isOpen_insert
    hR.2.some (h.not_both _)⟩

/-- **An open annulus with two punctures** is `closure U ∖ {x, y}`, and `closure U` is a sphere. -/
theorem IsPuncture.sphere [T2Space M] (hx : IsPuncture U x) (hy : IsPuncture U y) (hxy : x ≠ y)
    (hc : IsCompact (closure U)) (hR : IsOpenAnnulus U) :
    closure U = insert y (insert x U) ∧ IsOpen (closure U) ∧
      Nonempty (closure U ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := hR.2
  have hf := frontier_eq_union_annulusEnd hR.1 e
  have key : ∀ {z : M}, IsPuncture U z → ∃ b, annulusEnd e b = {z} := fun {z} hz => by
    have hzf : z ∈ annulusEnd e true ∪ annulusEnd e false := by
      rw [← hf, hR.1.frontier_eq]; exact ⟨hz.mem_closure, hz.notMem⟩
    have hW : insert z U ∩ frontier U ⊆ {z} := by
      rw [hR.1.frontier_eq]
      rintro w ⟨hw | hw, hw'⟩
      · exact hw
      · exact (hw'.2 hw).elim
    rcases hzf with h | h
    · exact ⟨true, annulusEnd_eq_singleton hR.1 hc e h hz.isOpen_insert (mem_insert _ _) hW⟩
    · exact ⟨false, annulusEnd_eq_singleton hR.1 hc e h hz.isOpen_insert (mem_insert _ _) hW⟩
  obtain ⟨b, hb⟩ := key hx
  obtain ⟨b', hb'⟩ := key hy
  have hbb : b' = !b := by
    refine Bool.eq_not_of_ne fun h => hxy ?_
    rw [h, hb] at hb'
    exact singleton_injective hb'
  subst hbb
  obtain ⟨h1, h2⟩ := nonempty_sphere_of_annulusEnd hR.1 hc e hb hb' hxy
  refine ⟨h1, ?_, h2⟩
  have : closure U = insert x U ∪ insert y U := by
    rw [h1]; ext z; simp only [mem_union, mem_insert_iff]; tauto
  rw [this]; exact hx.isOpen_insert.union hy.isOpen_insert

/-! ## 2. The statements on a singular HS-surface -/

/-- `𝕊²` (`GX.Sph2`) as the unit sphere of `EuclideanSpace ℝ (Fin 3)`. -/
def sph2Homeomorph : Sph2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let f : Euc3 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((stdOrthonormalBasis ℝ Euc3).reindex (finCongr finrank_euc3)).repr
  { toFun := fun x => ⟨f x, mem_sphere_zero_iff_norm.2 (by
      rw [LinearIsometryEquiv.norm_map, norm_raySphere])⟩
    invFun := fun y => ⟨f.symm y, mem_sphere_zero_iff_norm.2 (by
      rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 y.2)⟩
    left_inv := fun x => Subtype.ext (f.symm_apply_apply x)
    right_inv := fun y => Subtype.ext (f.apply_symm_apply y)
    continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (f.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- **(2) An annular region with an isolated photon in its closure is a disc once the photon is
added**: `U` a de Sitter or hyperbolic region of a singular HS-surface, `U` an open annulus with compact
closure, `x ∈ closure U` an isolated photon with no singularity of degree `≥ 4` at `x`. -/
theorem isOpenDisk_insert (hA : IsSingularHSSurface M A) (hU : IsRegion A U) (hR : IsOpenAnnulus U)
    (hc : IsCompact (closure U)) (hx : x ∈ A.photonPart) (hhd : ¬ A.HasHighDegreeAt x)
    (hiso : IsIsolatedPt A.photonPart x) (hxU : x ∈ closure U) : IsOpenDisk (insert x U) :=
  haveI := hA.1.t2Space
  (isPuncture_of_isolated hA hU hx hhd hiso hxU).isOpenDisk hc hR

/-- **(2), de Sitter: « a disk with an extreme BTZ-like singularity removed »** (l.2185): for an
annular de Sitter region `T` with compact closure and an extreme BTZ-like point `x ∈ closure T`. No
hypothesis on degrees. -/
theorem dsAnnulus_fill (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hR : IsOpenAnnulus T) (hc : IsCompact (closure T)) (hx : A.IsExtremeBTZLikeAt x)
    (hxT : x ∈ closure T) : x ∉ T ∧ A.IsExtremeBTZLikeAt x ∧ IsOpenDisk (insert x T) := by
  haveI := hA.1.t2Space
  have h := isPuncture_of_extreme hA hT hx hxT
  exact ⟨h.notMem, hx, h.isOpenDisk hc hR⟩

/-- **(2), de Sitter, as `GX.SingularHSStructure.IsHoleRegion`**: an annular de Sitter region with
compact closure and an extreme BTZ-like point in its closure satisfies the second alternative of l.2185
(the proof gives that one). -/
theorem isHoleRegion_of_annulus (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hR : IsOpenAnnulus T) (hc : IsCompact (closure T))
    (hx : ∃ x ∈ closure T, A.IsExtremeBTZLikeAt x) :
    A.IsHoleRegion T :=
  let ⟨x, hxT, hx⟩ := hx
  Or.inr ⟨x, dsAnnulus_fill hA hT hR hc hx hxT⟩

/-- **(2), hyperbolic**: for an annular hyperbolic region `H` with compact closure, the completion `H̄`
(l.1941–1942) is an open disc if and only if exactly one point of `closure H` is cuspidal. No
hypothesis on degrees. -/
theorem hypCompletion_isOpenDisk_iff (hA : IsSingularHSSurface M A) {b : Bool}
    (hH : H ∈ A.hypRegions b) (hR : IsOpenAnnulus H) (hc : IsCompact (closure H)) :
    IsOpenDisk (hypCompletion A H) ↔ ∃! x, x ∈ closure H ∧ IsCuspidalAt A x := by
  haveI := hA.1.t2Space
  constructor
  · intro hD
    by_cases h0 : ∃ x, x ∈ closure H ∧ IsCuspidalAt A x
    · obtain ⟨x, hx⟩ := h0
      refine ⟨x, hx, fun y hy => ?_⟩
      by_contra hne
      have hpx := isPuncture_of_cuspidal hA hH hx.2 hx.1
      have hpy := isPuncture_of_cuspidal hA hH hy.2 hy.1
      obtain ⟨h1, -, -⟩ := hpx.sphere hpy (Ne.symm hne) hc hR
      have h2 : hypCompletion A H = closure H := by
        refine subset_antisymm (union_subset subset_closure fun z hz => hz.1) ?_
        rw [h1]
        rintro z (rfl | rfl | hz)
        · exact Or.inr hy
        · exact Or.inr hx
        · exact Or.inl hz
      rw [h2] at hD
      obtain ⟨g⟩ := hD.2
      haveI : CompactSpace (closure H) := isCompact_iff_compactSpace.1 hc
      haveI := g.compactSpace
      exact (not_compactSpace_iff.2 inferInstance : ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)))
        inferInstance
    · have : hypCompletion A H = H :=
        union_eq_left.2 fun z hz => (h0 ⟨z, hz⟩).elim
      rw [this] at hD
      exact (not_isOpenDisk_of_isOpenAnnulus hR hD).elim
  · rintro ⟨x, hx, hu⟩
    have : hypCompletion A H = insert x H := by
      ext z
      constructor
      · rintro (hz | hz)
        · exact Or.inr hz
        · exact Or.inl (hu z hz)
      · rintro (rfl | hz)
        · exact Or.inr hx
        · exact Or.inl hz
    rw [this]
    exact (isPuncture_of_cuspidal hA hH hx.2 hx.1).isOpenDisk hc hR

/-- **(2), hyperbolic, « exactly one cuspidal point in the closure »**: then `H̄ = H ∪ {x}`, an open disc,
and `x ∉ H`. -/
theorem hypAnnulus_fill (hA : IsSingularHSSurface M A) {b : Bool} (hH : H ∈ A.hypRegions b)
    (hR : IsOpenAnnulus H) (hc : IsCompact (closure H))
    (h1 : ∃! x, x ∈ closure H ∧ IsCuspidalAt A x) :
    IsOpenDisk (hypCompletion A H) ∧
      ∃ x, x ∉ H ∧ IsCuspidalAt A x ∧ hypCompletion A H = insert x H := by
  refine ⟨(hypCompletion_isOpenDisk_iff hA hH hR hc).2 h1, ?_⟩
  obtain ⟨x, hx, hu⟩ := h1
  refine ⟨x, (isPuncture_of_cuspidal hA hH hx.2 hx.1).notMem, hx.2, ?_⟩
  ext z
  constructor
  · rintro (hz | hz)
    · exact Or.inr hz
    · exact Or.inl (hu z hz)
  · rintro (rfl | hz)
    · exact Or.inr hx
    · exact Or.inl hz

/-- **Both ends at a point**: an annular region `U`, de Sitter or hyperbolic, with compact closure, and
two different isolated photons `x`, `y` in `closure U`, with no singularity of degree `≥ 4` there. Then
`closure U = U ∪ {x, y}` is open and homeomorphic to `𝕊²`; if the surface is connected, it is
`closure U`. No surface satisfying all these hypotheses is exhibited here (SCOPE (b)). -/
theorem two_isolated_sphere (hA : IsSingularHSSurface M A) (hU : IsRegion A U)
    (hR : IsOpenAnnulus U) (hc : IsCompact (closure U)) (hxy : x ≠ y)
    (hx : x ∈ A.photonPart) (hhdx : ¬ A.HasHighDegreeAt x) (hix : IsIsolatedPt A.photonPart x)
    (hxU : x ∈ closure U) (hy : y ∈ A.photonPart) (hhdy : ¬ A.HasHighDegreeAt y)
    (hiy : IsIsolatedPt A.photonPart y) (hyU : y ∈ closure U) :
    closure U = insert y (insert x U) ∧ IsOpen (closure U) ∧ Nonempty (closure U ≃ₜ Sph2) ∧
      (ConnectedSpace M → closure U = univ ∧ Nonempty (M ≃ₜ Sph2)) := by
  haveI := hA.1.t2Space
  obtain ⟨h1, h2, ⟨g⟩⟩ := (isPuncture_of_isolated hA hU hx hhdx hix hxU).sphere
    (isPuncture_of_isolated hA hU hy hhdy hiy hyU) hxy hc hR
  refine ⟨h1, h2, ⟨g.trans sph2Homeomorph.symm⟩, fun _ => ?_⟩
  have hu : closure U = univ := IsClopen.eq_univ ⟨isClosed_closure, h2⟩ ⟨x, hxU⟩
  exact ⟨hu, ⟨(((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr hu.symm)).trans g).trans
    sph2Homeomorph.symm⟩⟩

/-! ## 3. Instances -/

section Instances

/-- **Instance, of the de Sitter and of the hyperbolic statement**: for each `b`, the suspension of a
circle of type `.extremeBTZ b` is a compact singular HS-surface with no singularity of degree `≥ 4`. Its
one de Sitter region `T` is an open annulus, `p̄ ∈ closure T` is an isolated extreme BTZ-like photon, and
`T ∪ {p̄}` is an open disc. Its one hyperbolic region of sign `!b`, `H`, is an open annulus with exactly
one cuspidal point in its closure, `−p̄`, and `H̄ = H ∪ {−p̄}` is an open disc. -/
theorem exists_extreme_fill (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.extremeBTZ b) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      CompactSpace (BiSusp L) ∧ (∀ x, ¬ Δ.suspStructure.HasHighDegreeAt x) ∧
      ∃ T H : Set (BiSusp L),
        (Δ.suspStructure.dsRegions = {T} ∧ IsOpenAnnulus T ∧
          @BiSusp.north L C.nonempty ∈ closure T ∧
          @BiSusp.north L C.nonempty ∈ Δ.suspStructure.photonPart ∧
          IsIsolatedPt Δ.suspStructure.photonPart (@BiSusp.north L C.nonempty) ∧
          Δ.suspStructure.IsExtremeBTZLikeAt (@BiSusp.north L C.nonempty) ∧
          @BiSusp.north L C.nonempty ∉ T ∧ IsOpenDisk (insert (@BiSusp.north L C.nonempty) T) ∧
          Δ.suspStructure.IsHoleRegion T) ∧
        (Δ.suspStructure.hypRegions (!b) = {H} ∧ IsOpenAnnulus H ∧
          (∃! x, x ∈ closure H ∧ IsCuspidalAt Δ.suspStructure x) ∧
          IsCuspidalAt Δ.suspStructure (@BiSusp.south L C.nonempty) ∧
          hypCompletion Δ.suspStructure H = insert (@BiSusp.south L C.nonempty) H ∧
          IsOpenDisk (hypCompletion Δ.suspStructure H)) := by
  obtain ⟨-, L, _, C, Δ, hC⟩ := exists_suspension_types b
  haveI := C.nonempty
  obtain ⟨hA, hcpt, T, -, Z, hT, -, -, hR, -, hf, -, hE, -, -, -, hTs, -, -⟩ := extreme_ends Δ hC
  obtain ⟨-, -, -, -, H, -, -, ⟨hH, -⟩, -, -, -, hS, ⟨C', hC', hc'⟩, hbar, hD⟩ := extreme_hyphyp Δ hC
  have hcl : ∀ S : Set (BiSusp L), IsCompact (closure S) := fun S => isClosed_closure.isCompact
  have hNT : BiSusp.north L ∈ closure T := frontier_subset_closure (hf ▸ Or.inr rfl)
  have hHm : H ∈ Δ.suspStructure.hypRegions (!b) := by rw [hH]; rfl
  have hSc : IsCuspidalAt Δ.suspStructure (BiSusp.south L) := ⟨L, inferInstance, C', hC', _, hc'⟩
  have hHR : IsOpenAnnulus H :=
    ⟨hA.isOpen_of_mem_hypRegions hHm, nonempty_annulus_of_plane hS (hbar ▸ hD.2)⟩
  have h1 := (hypCompletion_isOpenDisk_iff hA hHm hHR (hcl H)).1 hD
  obtain ⟨h2, -, h3⟩ := dsAnnulus_fill hA hT hR (hcl T) hE hNT
  refine ⟨L, inferInstance, C, Δ, hC, hA, hcpt, fun x hx => ?_, T, H,
    ⟨hTs, hR, hNT, (extremeBTZ_germ Δ.isApexLink_north hC).1,
      Δ.isApexLink_north.photon_isolated_of_cuspExtreme ⟨b, Or.inr rfl⟩ hC, hE, h2, h3,
      isHoleRegion_of_annulus hA hT hR (hcl T) ⟨_, hNT, hE⟩⟩,
    hH, hHR, h1, hSc, hbar, (hypAnnulus_fill hA hHm hHR (hcl H) h1).1⟩
  have hxs : x ∈ Δ.suspStructure.sing := by
    obtain ⟨L', _, C₀, hC₀, -⟩ := hx; exact hC₀.mem_sing
  exact Δ.not_hasHighDegreeAt
    (by rw [GammaLinkCircle.hasType_iff.1 hC]; simp [LinkType.IsHighDegree]) x hxs hx

/-- A set homeomorphic to `Circle` is not a point. -/
theorem ne_singleton_of_circle {X : Type*} [TopologicalSpace X] {Z : Set X}
    (h : Nonempty (Z ≃ₜ Circle)) (x : X) : Z ≠ {x} := by
  rintro rfl
  obtain ⟨g⟩ := h
  have h1 : g.symm 1 = g.symm (-1) := Subtype.ext ((g.symm 1).2.trans (g.symm (-1)).2.symm)
  have h2 := congrArg (Subtype.val : Circle → ℂ) (g.symm.injective h1)
  norm_num at h2

/-- **« isolated » cannot be dropped in `isOpenDisk_insert`**: in `HS²`, `dS²` is an annular region, and
`dS² ∪ {x}` is an open disc for no `x ∉ dS²`, in particular for no photon. -/
theorem hs2_insert_not_isOpenDisk {x : HS 2} (hx : x ∉ HS.piece 2 .deSitter) :
    IsOpenAnnulus (HS.piece 2 .deSitter) ∧ ¬ IsOpenDisk (insert x (HS.piece 2 .deSitter)) := by
  obtain ⟨-, -, -, -, hR, -, hE, -⟩ := hs2_deSitter_other_boundary
  obtain ⟨-, h1, h2, -⟩ := hs2_adjacent
  refine ⟨hR, fun hD => ?_⟩
  obtain ⟨e⟩ := hR.2
  obtain ⟨b, hb, -⟩ := (nonempty_plane_iff hR.1 isClosed_closure.isCompact hx e).1 hD.2
  have : annulusEnd e b ∈ annulusEnds (HS.piece 2 .deSitter) := ⟨e, b, rfl⟩
  rw [hE, hb] at this
  rcases this with h | h
  · exact ne_singleton_of_circle h1.circle x h.symm
  · exact ne_singleton_of_circle h2.circle x h.symm

end Instances

end GX.HSAnnulusFill
