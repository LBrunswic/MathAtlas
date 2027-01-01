import GX.BBS.HSHyphypTachyon
import GX.Lorentz.ThierryCrunch

/-!
# The classification of the closed connected causal HS-surfaces that are positive in the convention of record

Research target `T-bbs-thierry-tachyon` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N66 § 5). `papers/bbs/legacy/labeled/colI_v1.tex` l.2175–2195 (`bbsthm:thierry`), l.2035–2039 (`bbscor:de_sitter_region_homeomorphic`), l.2046–2053
(`bbscor:Lclosed`). No label is marked here: two of the marks are in `GX/BBS/HSThierryFull.lean`, that of `bbscor:de_sitter_region_homeomorphic` in `GX/BBS/DSShapesRegular.lean`. 0 `sorry`, standard axioms only.

**What is proved, and what separates it from the printed text.** The printed conclusions, with
* **the sign**: « positive » is `GX.SingularHSStructure.IsPositiveGlue`: attracting, by the author's answer to OQ-179 (DEC-388);
* **one hypothesis that is not printed**: no point has a link based at a point of `dS²`, of degree `2`, with trivial holonomy. By DEC-323 (a), (b) such a point is a regular point declared singular, and the statements of record are for the surfaces without one;
* **the circles of photons**: that every component of the non-isolated photons is homeomorphic to `Circle` is a hypothesis, `Circles A`, or comes from the **cited input** `GX.CompactOneManifoldInput` (DEC-295), a hypothesis in this file; `circles_of_input` is the one place where it is applied. It is a theorem, `GX.CompactOneManifold.compactOneManifoldInput` (`GX/BBS/HSPhotonCircles.lean`, not imported here);
* **the readings** of the cases: DEC-293, and DEC-328: « sphere » in case (3), said of the hyperbolic region with its cuspidal points, and « connecting » in case (1); for the limit sets, DEC-323 (c) and DEC-325.
Tachyons, and light-like points on the circles of photons, are allowed, any number.

> In all this {section} $\Sigma$ denotes a closed (compact without boundary) connected positive causal HS-surface. (l.1862)
>
> Let $\Sigma$ be a singular causal positive HS-surface, homeomorphic to the sphere. Then, it admits at most one past hyperbolic
> component, and at most one future hyperbolic component. Moreover, we are in one of the following mutually exclusive situations: (l.2176–2177)
>
> \textit{Causally regular case: } There is a unique de Sitter component, which is an annulus connecting one past hyperbolic region
> homeomorphic to the disk to a future hyperbolic region homeomorphic to the disk. (l.2181–2182)
>
> \textit{Interaction of black holes or white holes: } There is no past or no future hyperbolic region, and every de Sitter region is a
> either a disk containing a unique BTZ-like singularity, or a disk with an extreme BTZ-like singularity removed. (l.2184–2185)
>
> \textit{Big Bang and Big Crunch: } There is no de Sitter region, and only one hyperbolic region, which is a
> singular hyperbolic sphere - if the time-like region is a future one, the singularity is called a Big Bang; if the time-like region is a
> past one, the singularity is a Big Crunch. (l.2187–2189)
>
> \textit{Interaction of a white hole with a black hole: } There is no hyperbolic region. The surface $\Sigma$ contains one past BTZ-like singularity
> and one future BTZ-like singularity - these singularities may be extreme or not. (l.2191–2192)
>
> Every de Sitter region is homeomorphic to the  annulus, the disk or the sphere.
> Moreover, it contains at most two BTZ-like singularities. If it contains two such singularities,
> it is homeomorphic to the 2-sphere, and if it contains exactly one BTZ-like singularity, it is homeomorphic to the disk. (l.2036–2038)
>
> For every leaf $L$ of $\cF_{1}$ or  $\cF_{2}$, oriented by its time orientation, the $\alpha$-limit set
> (resp. $\omega$-limit set) of $L$ is either empty or a past (resp. future) BTZ-like singularity.
> Moreover, if the $\alpha$-limit set (resp. $\omega$-limit set) is empty, the leaf accumulates in the past (resp. future)
> direction to a past (resp. future) boundary component of $T$ that is a point in a circle of photons,
> or a extreme BTZ-like singularity. (l.2048–2052)

## Main declarations

`A` is the HS-structure on `Σ = M`. `S₂ = GX.LeafExtended.sTwo A`: the points with a link based at a point of `dS²`, of degree `2`. **(P)** is: `Σ` closed, connected and causal (`GX.HyphypNonPositive.IsClosedCausalHSSurface A`), `A.IsPositiveGlue`, every point of `S₂` with a link of non-trivial holonomy
(`GX.CycleReturn.HasHolonomyAt`). **(C)** is `Circles A`, **(I)** the cited input. The situations `0, …, 3` are the printed (1), …, (4).

* **The classification.** `thierry_of_circles`: (P), (C). `thierry_of_input`: (P), (I). At most one past and at most one future hyperbolic region (`A.AtMostOneHypRegion`), and exactly one of the four situations `GX.HyphypRegular.discSituation A i`: in (1) the hyperbolic regions themselves are discs, in (4) there are **exactly one** past and **exactly one** future
  BTZ-like point. « Homeomorphic to the sphere » is not a hypothesis. `thierry_of_noClosedExtLeaf`: « no closed continued leaf » in place of the holonomies (DEC-323 (b), the forms kept beside). `thierry_of_shapes_ends` is the assembly, an implication: `M` compact and connected, no photon of degree `≥ 4`, (C), the shapes `GX.ThierryAssembly.DSShapes`,
  the ends `GX.ThierryAssembly.DSEnds`, and the disc-or-conclusion form of `bbsprop:hyphyp` for every pair.
* **As printed, on a sphere.** `thierry_printed_of_circles`, `thierry_printed_of_input`: `Σ` a singular HS-surface, causal, `A.IsPositiveGlue`, homeomorphic to the sphere, the holonomies as in (P), and (C), resp. (I): at most one hyperbolic region of each sign and exactly one `printedSituation A i`, which has in case (3) the clause « which is a singular hyperbolic sphere »,
  read of the completion `V̄` of the region. `printed_iff`: on a sphere, closed, connected and causal, the two lists agree. `surface_of_sphere`: a causal singular HS-surface homeomorphic to the sphere is compact and connected.
* **The four situations described** `descriptions`, under (P), (C).
  (1) `RegularPicture`: `T` has no BTZ-like point; it is adjacent to the past disc along a circle of photons, to the future disc along another one, disjoint from the first; these circles are the frontiers of the discs, their union is `frontier T` and all the photons; and `Σ` is the union of the three regions and the two circles.
  (2) `HolePicture`: there is one hyperbolic region `H` in all; every de Sitter region `T` is adjacent to `H` along a circle of photons `Z`, and is a disc with `frontier T = Z` and one BTZ-like point, or an annulus with `frontier T = Z ∪ {x}`, `x` extreme and `T ∪ {x}` a disc; the point is future if `H` is past, past if `H` is future.
  (3) `bigBang_picture`: the points outside `V` are the cuspidal points, and `V̄ = Σ`.
  (4) `WhiteBlackPicture`: one de Sitter region `T`, `Σ = T ∪ {x, y}`, the shape of `T` in the four cases, and **`Σ` is homeomorphic to the sphere**. `whiteBlack_of_no_hyp`: `Σ` closed, connected, causal, without closed continued leaf and without hyperbolic region is so; (C) and (I) are not used.
* **Case (4) and OQ-176.** `whiteBlack_iff_one`: under (P), « at least one past and at least one future » (`GX.SingularHSStructure.ThierryWhiteBlack`) and « exactly one of each » (`GX.ThierryAssembly.ThierryWhiteBlackOne`) are equivalent. `thierry_inclusive`: under (P), (C), the classification with the weaker form. « Exactly one of each » is the form of record (DEC-388 (f)).
* **The corollaries, for the same surfaces.** `dsRegions_shapes_of_circles` (P), (C); `dsRegions_shapes_of_input` (P), (I): `GX.ThierryAssembly.DSShapesPrinted A`, the text of l.2036–2038, with `DSShapes A` and `GX.RegionShapesTachyon.HasShape A T` for every `T`. `leaves_limitSets_of_circles` (P), (C); `leaves_limitSets_of_input` (P), (I): for every de Sitter region `T`, both
  foliations and every `p ∈ T` that is not BTZ-like, `LimitPrinted` for the limit set of the future and of the past half-leaf of `p`. `leaves_limitCase` (P): the same with `GX.MisnerNear.LimitCase`, and `GX.ThierryAssembly.DSEnds A`, that every de Sitter region has a past and a future end; in `LimitCase` the circle is the consequence of (I), written inside it.
* **Instances.** `Example A i`: (P), (C), homeomorphic to the sphere, and `printedSituation A i`. (1): `example_hs2`, `HS²`; `example_spacelike`, with two tachyons; `example_lightlike`, with a light-like singularity of non-trivial holonomy at each apex (they are on the two circles, one on each: `GX.HyphypNoTachyon.instance_lightlike`). (2): `example_btz`, `example_extreme`, the two printed alternatives, both signs.
  (3): `example_hypDouble`, a Big Bang; `example_hypDouble_neg`, a Big Crunch. (4): `example_dsDouble`, `example_kite`, with a tachyon. `every_situation`: the four occur. `example_trivialHolonomy`: the hypotheses of `thierry_of_noClosedExtLeaf` with a point of trivial holonomy.
* **The sign is used** `isPositive_not_enough`: on the completed double `S̄₂` the hypotheses of `thierry_of_circles` hold with `A.IsPositive` in place of `A.IsPositiveGlue`, and none of the four situations does.

## The proof

As l.2215–2228, by the number of circles of photons beside a de Sitter region. If some `T` has two, `bbsprop:hyphyp` in the form of `GX.HyphypTachyon.forall_disc_or_concl` makes the hyperbolic regions beyond them discs, the ends of the leaves (`GX.LeafEndsGeneral.dsEnds`) give the two signs, and these three regions are all the regions: case (1). If each has at most one, there is at most one hyperbolic region in all
(`GX.RegionGraph.star_of_subsingleton`): case (3) without de Sitter region, case (2) with both kinds, by the shapes (`GX.RegionShapesTachyon.dsShapes_of_circles`), case (4) without hyperbolic region, by the shapes and the ends. The index formula (l.2031), the Poincaré–Bendixson theorem (l.2044) and the regularization (l.2074–2096) are not used.

## Hypothesis checklist

`thierry_printed_of_input`, word by word.

| BBS | here |
|---|---|
| « singular […] HS-surface » (l.2176) | ✓ `IsSingularHSSurface M A`; « an oriented surface » (l.949) is not asked |
| « closed […] connected » (l.1862) | ✓ by `surface_of_sphere`; hypotheses of `thierry_of_input` |
| « causal » (l.1116) | ✓ `A.IsCausal`: no singular point of degree `≥ 4`, no closed causal curve of the regular part (DEC-231 (a)) |
| « positive » (l.1509–1511, l.2022–2023) | ✓ `A.IsPositiveGlue` (DEC-388) |
| « homeomorphic to the sphere » | ✓ `Nonempty (M ≃ₜ Sph2)`; dropped in `thierry_of_input`, where case (3) loses the word « sphere » |
| — | ✗ **added**: no link based at a point of `dS²` of type `.trivialHolonomy 2` (DEC-323) |
| — | ✗ **added**: the cited input (DEC-295) |
| « at most one past hyperbolic component, and at most one future » | ✓ `A.AtMostOneHypRegion` |
| « one of the following mutually exclusive situations » | ✓ `∃! i` |
| (1) « a unique de Sitter component, which is an annulus » | ✓ `dsRegions = {U}`, `IsOpenAnnulus U` (DEC-293) |
| (1) « connecting » | ⚠ the closures meet; in full in `RegularPicture`: adjacent along two circles of photons |
| (1) « one past hyperbolic region homeomorphic to the disk […] a future hyperbolic region homeomorphic to the disk » | ✓ the regions themselves, `IsOpenDisk`, not their completions |
| (2) « no past or no future hyperbolic region » | ⚠ DEC-293: of one sign there is none, of the other there is one; and « at least one de Sitter region » (l.2219) |
| (2) « either a disk containing a unique BTZ-like singularity, or a disk with an extreme BTZ-like singularity removed » | ✓ `IsHoleRegion`; other singular points, tachyons, are not excluded |
| (2) « black holes or white holes » | the words are not in the predicate; `HolePicture` gives the sign of the BTZ-like points |
| (3) « no de Sitter region, and only one hyperbolic region » | ✓ one region over both signs |
| (3) « which is a singular hyperbolic sphere » | ⚠ a reading (DEC-328 (a)): `V̄ ≃ₜ Sph2`, `V̄` the region with the cuspidal points (l.1941–1942); `V = Σ` if and only if there is none (`bigBang_picture`) |
| (3) « Big Bang », « Big Crunch » | ✓ the sign `b` of the region |
| (4) « no hyperbolic region » | ✓ |
| (4) « one past […] and one future BTZ-like singularity », « extreme or not » | ✓ exactly one of each, the form of record (DEC-388 (f)); `thierry_inclusive` for the other, equivalent here |

The corollaries: l.2036–2038 is `DSShapesPrinted`, clause by clause, for (P) and the circles or the input. For l.2048–2052: « every leaf » is every `p` in a de Sitter region that is not BTZ-like, with its two half-leaves for `GX.LeafExtended.ExtRel` (DEC-323 (c)); the limit set is taken in `Σ`, along the order of the leaf (`GX.LeafEndsRegular.limitSet`, DEC-325 (a)); « empty » is « without point in `T` »;
« a boundary component » is the component of the photons through the limit point, contained in `frontier T` (DEC-325 (b)).

## SCOPE (disclosed)

* **(a) What separates** this file from the three printed statements: the cited input, or the circles, for the forms of this file (`GX/BBS/HSThierryFull.lean` has the forms without either); and, for the theorem, the readings of DEC-293 and DEC-328; for the leaves those of DEC-323 (c) and DEC-325. The condition on the holonomies is the statement of record by DEC-323.
* **(b) « Homeomorphic to the sphere ».** It is printed as a hypothesis (l.2176) and, in the conclusions, for case (3) only. It is used to have `Σ` compact and connected, and for case (3). In case (4) `Σ` is proved to be a sphere. In cases (1) and (2) that `Σ` is a sphere is not proved here; it is not printed as a conclusion. « Singular » in (3) is not read as « with at least one singular point »: that a sphere in case (3) has one is not proved here, and holds in `example_hypDouble`.
* **(c) Literal reading.** `isPositive_not_enough` is not a counterexample to the printed theorem in the reading `IsPositive`: nothing is proved here on the homeomorphism type of `S̄₂`. In that reading the theorem fails on a sphere with two future hyperbolic regions, `GX.LiteralSphere.literal_reading_fails` (`GX.BBS.ThierryLiteralSphere`), orientation (l.949) being argued; the author does not mean this reading (OQ-179, DEC-388).
* **(d) OQ-193.** Closed causal curves are those of the regular part. A wider meaning of « CCC » would only add to the hypotheses. If it includes the leaves closed through space-like singularities, `shapes_aux` and `ends_aux` give the shapes and the ends without a hypothesis of sign, and `thierry_of_noClosedExtLeaf` the classification without the condition on the holonomies, but with the sign.
* **(e) What the instances do not have.** `CompactOneManifoldInput` is a hypothesis in this file, and the instances have the circles instead, proved. No instance of case (2) has a tachyon; none of case (3) has a cuspidal point; none of case (4) has an extreme point. No instance has at once a tachyon and a light-like point of non-trivial holonomy.
* **(f) Trivial holonomy.** `thierry_of_noClosedExtLeaf` allows it, under « no closed continued leaf »; whether (P) can do without the condition on the holonomies is not decided here.
* **(g) A parametrisation of the leaves.** l.2041–2043 describe the limit sets by a parametrisation `c : ℝ → L`; here the leaf is given by its order. That the two agree for an increasing parametrisation is not in this file (`lean-gx/campaign/T-bbs-misner-near/AUDIT-1.json`, `probe_seq`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSHyphypTachyon` and `GX.Lorentz.ThierryCrunch`. `thierryRegular_of_two_circles`, `thierry_of_shapes_ends`, `thierry_of_circles` and `thierry_of_input` come from the audit of T-bbs-hyphyp-tachyon (`probe_thierry`), and the first two follow `GX.HyphypRegular.thierryRegular_of_two_circles`
and `thierry_of_disc_or_concl`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX
open GX.RegionGraph GX.HyphypNonPositive GX.PhotonSides GX.AnnulusSides GX.RegionFrontier GX.LeafExtended
open GX.PosposBothAssembly (IsAdjacentAlong)
open GX.CycleReturn (HasHolonomyAt)
open GX.HyphypRegular (discSituation subset_photonPart_of_mem)
open GX.ExtLeafProduct (IsBTZOfSign isBTZLikeAt_iff)
open GX.HSAnnulusFill (IsCuspidalAt)
open GX.SingularHSStructure (isoBasePt isoBasePt_mem)

namespace GX.Thierry

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H Z Z' C : Set M} {x : M} {b : Bool}

/-! ## 1. The hypotheses, and what they give -/

/-- **The circles of photons** (l.1871–1873, « a finite union of circles »): every component of the non-isolated photons is homeomorphic to `Circle`. -/
def Circles (A : SingularHSStructure M) : Prop := ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)

/-- **The cited input gives the circles** (DEC-295), on a closed connected causal singular HS-surface. This is the only place of the file where the input is applied. -/
theorem circles_of_input (hS : IsClosedCausalHSSurface A) (hI : CompactOneManifoldInput.{u}) : Circles A := fun Z hZ => by
  haveI := hS.compactSpace
  haveI := hS.isSingularHSSurface.1.t2Space
  exact ((hS.isSingularHSSurface.photonPart_global (not_highDegree_of_isCausal hS.isCausal) hI).2.2.2.2.2.2 Z hZ).2.2

/-- **Without hyperbolic region there is no circle of photons**, so `Circles A` holds with nothing to prove: a component of the non-isolated photons has a hyperbolic side. -/
theorem circles_of_no_hyp (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h : ∀ b, A.hypRegions b = ∅) : Circles A := fun Z hZ => by
  obtain ⟨b, _, H, hH⟩ := component_sides hA hhd hZ
  exact absurd (h b ▸ hH.mem_hyp) (notMem_empty H)

/-- **No closed continued leaf** in any de Sitter region, for either foliation, on a closed connected causal `Σ` with `A.IsPositiveGlue` and the points of `S₂` of non-trivial holonomy. -/
theorem noClosedExtLeaf (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) :
    ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T := fun _ hT _ hε =>
  TachyonCycle.noClosedExtLeafIn_surface hS.isSingularHSSurface hε hT (fun ⟨γ, h, _⟩ => hS.isCausal.2 ⟨γ, h⟩)
    fun x hx => ⟨hp x (sTwo_subset_sing hx.2), hh x hx.2⟩

/-- The conditions on every de Sitter region that `GX.RegionShapesTachyon.dsShape` and `GX.LeafEndsGeneral.dsEnds` ask, on a closed connected causal `Σ` whose de Sitter regions contain no closed continued leaf. -/
theorem region_conditions (hS : IsClosedCausalHSSurface A) (hx : ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T) :
    ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧ (∃ ε : ℝ, ε ^ 2 = 1 ∧ ¬ HasClosedExtLeafIn A ε T) ∧
      ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A := fun T hT =>
  ⟨fun ⟨γ, h, _⟩ => hS.isCausal.2 ⟨γ, h⟩, ⟨1, one_pow 2, hx T hT 1 (one_pow 2)⟩,
    fun x hx => MisnerNear.sing_of_isCausal hS.isCausal x hx.2 (dsRegions_subset hT hx.1)⟩

/-- (I1), both forms, from the circles. -/
theorem shapes_aux (hS : IsClosedCausalHSSurface A) (hx : ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T)
    (hC : Circles A) : ThierryAssembly.DSShapes A ∧ ThierryAssembly.DSShapesPrinted A := by
  haveI := hS.compactSpace
  haveI := hS.connectedSpace
  exact RegionShapesTachyon.dsShapes_of_circles hS.isSingularHSSurface (not_highDegree_of_isCausal hS.isCausal) (region_conditions hS hx) hC

/-- (I3). -/
theorem ends_aux (hS : IsClosedCausalHSSurface A) (hx : ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T) :
    ThierryAssembly.DSEnds A := by
  haveI := hS.compactSpace
  exact LeafEndsGeneral.dsEnds hS.isSingularHSSurface (region_conditions hS hx)

/-! ## 2. The assembly -/

section Assembly

/-- **Case (1), with the discs `H`, tachyons allowed.** `M` compact and connected, no photon of degree `≥ 4`; (I1) `h1`, (I3) `h3`, and the disc-or-conclusion form of `bbsprop:hyphyp` for every adjacent pair, `h2`; two components `Z ≠ Z'` of the
non-isolated photons, homeomorphic to `Circle`, meet the closure of one de Sitter region. Then `A.ThierryRegular`. -/
theorem thierryRegular_of_two_circles [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (h1 : ThierryAssembly.DSShapes A) (h3 : ThierryAssembly.DSEnds A)
    (h2 : ∀ T ∈ A.dsRegions, ∀ b, ∀ H ∈ A.hypRegions b, ∀ C, IsAdjacentAlong A T H C →
      (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C)
    (hT : T ∈ A.dsRegions) (hZ : Z ∈ nonisolatedComponents A.photonPart) (hZ' : Z' ∈ nonisolatedComponents A.photonPart)
    (hne : Z ≠ Z') (hm : (Z ∩ closure T).Nonempty) (hm' : (Z' ∩ closure T).Nonempty)
    (hC : Nonempty (Z ≃ₜ Circle)) (hC' : Nonempty (Z' ≃ₜ Circle)) : A.ThierryRegular := by
  haveI := hA.1.t2Space
  obtain ⟨b, H, hS⟩ := ThierryAssembly.sides_of_meets hA hhd hT hZ hm
  obtain ⟨b', H', hS'⟩ := ThierryAssembly.sides_of_meets hA hhd hT hZ' hm'
  have hadj : IsAdjacentAlong A T H Z := ⟨component_of_mem_nonisolatedComponents hZ, hC, subset_inter hS.closure_ds hS.closure_hyp⟩
  have hadj' : IsAdjacentAlong A T H' Z' := ⟨component_of_mem_nonisolatedComponents hZ', hC', subset_inter hS'.closure_ds hS'.closure_hyp⟩
  obtain ⟨hR, hno⟩ : IsOpenAnnulus T ∧ ∀ x ∈ T, ¬ A.IsBTZLikeAt x := by
    rcases h1 T hT with h | ⟨hD, -⟩ | ⟨hu, -⟩
    · exact h
    · exact absurd (subsingleton_of_isOpenDisk hA (Or.inl hT) hD ⟨hZ, hm⟩ ⟨hZ', hm'⟩) hne
    · obtain ⟨z, hz, -⟩ := hm
      exact absurd (hu ▸ mem_univ z : z ∈ T) (notMem_region_of_photon (hadj.subset_photonPart hz) (Or.inl hT))
  -- an extreme end leaves no room for the other circle
  have key : ∀ {Y Y' : Set M} {c : Bool} {K : Set M}, IsAdjacentAlong A T K Y → K ∈ A.hypRegions c →
      Y' ∈ nonisolatedComponents A.photonPart → Y ≠ Y' → Y' ⊆ closure T → IsOpenDisk K ∧ hypCompletion A K = K := by
    intro Y Y' c K hY hK hY' hYY hcl
    rcases h2 T hT c K hK Y hY with ⟨h1, -, h3⟩ | hd | ⟨x, -, hx, hf⟩
    · exact ⟨h1, h3⟩
    · exact absurd hd.1 (not_isOpenDisk_of_isOpenAnnulus hR)
    · exfalso
      obtain ⟨z, hz, hz'⟩ := id hY'
      have hzY : z ∈ Y' := hz' ▸ mem_connectedComponentIn hz
      have hzf : z ∈ frontier T := IsRegion.subset_frontier hA (Or.inl hT) (singleton_subset_iff.2 hz.1)
        (singleton_subset_iff.2 (hcl hzY)) rfl
      rw [hf] at hzf
      rcases hzf with rfl | hzf
      · exact hz.2 ⟨hz.1, ThierryAssembly.isIsolatedPt_of_isExtremeBTZLikeAt hx⟩
      · obtain ⟨y, -, rfl⟩ := hY.component
        obtain ⟨y', -, rfl⟩ := component_of_mem_nonisolatedComponents hY'
        exact hYY ((connectedComponentIn_eq hzf).trans (connectedComponentIn_eq hzY).symm)
  obtain ⟨hD, hb⟩ := key hadj hS.mem_hyp hZ' hne hS'.closure_ds
  obtain ⟨hD', hb'⟩ := key hadj' hS'.mem_hyp hZ hne.symm hS.closure_ds
  obtain ⟨k1, k2, -, hf, -⟩ := regions_of_annulus_two_disks hA hhd hT hR hS.mem_hyp hS'.mem_hyp hadj hadj' hne
    (by rw [hb]; exact hD) (by rw [hb']; exact hD')
  -- the two signs occur
  have hsign : ∀ c : Bool, c = b ∨ c = b' := by
    have key : ∀ c, (frontier T ∩ bdPart A c).Nonempty → c = b ∨ c = b' := by
      rintro c ⟨z, hz, hzc⟩
      rw [hf] at hz
      rcases hz with hz | hz
      · exact Or.inl (bdPart_sign_unique (hadj.subset_photonPart hz) hzc (hS.sign hz))
      · exact Or.inr (bdPart_sign_unique (hadj'.subset_photonPart hz) hzc (hS'.sign hz))
    obtain ⟨hp, hq⟩ := h3 T hT
    intro c
    cases c
    · exact key _ (hp.resolve_left fun ⟨y, hy, L, _, C, hC, h⟩ => hno y hy ⟨L, inferInstance, C, hC, Or.inl h⟩)
    · exact key _ (hq.resolve_left fun ⟨y, hy, L, _, C, hC, h⟩ => hno y hy ⟨L, inferInstance, C, hC, Or.inr h⟩)
  have hbb : b ≠ b' := by
    rintro rfl
    have := hsign (!b)
    cases b <;> simp at this
  obtain ⟨j1, j2⟩ := hypRegions_of_sign_ne hbb k2
  have c1 : (closure T ∩ closure H).Nonempty := by obtain ⟨z, hz, -⟩ := hm; exact ⟨z, hadj.subset hz⟩
  have c2 : (closure T ∩ closure H').Nonempty := by obtain ⟨z, hz, -⟩ := hm'; exact ⟨z, hadj'.subset hz⟩
  cases b <;> cases b'
  · exact absurd rfl hbb
  · exact ⟨T, H, H', k1, j1, j2, hR, hD, hD', c1, c2⟩
  · exact ⟨T, H', H, k1, j2, j1, hR, hD', hD, c2, c1⟩
  · exact absurd rfl hbb

/-- **From the regions to the surface, an implication**: `M` compact and connected, no photon of degree `≥ 4`, (I1) `h1`, (I3) `h3`, the disc-or-conclusion form of `bbsprop:hyphyp` for every adjacent pair `h2`, and the circles `hC`. Then at most one hyperbolic
region of each sign, and exactly one of the four situations of `GX.HyphypRegular.discSituation`. -/
theorem thierry_of_shapes_ends [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (h1 : ThierryAssembly.DSShapes A) (h3 : ThierryAssembly.DSEnds A)
    (h2 : ∀ T ∈ A.dsRegions, ∀ b, ∀ H ∈ A.hypRegions b, ∀ C, IsAdjacentAlong A T H C →
      (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C)
    (hC : Circles A) : A.AtMostOneHypRegion ∧ ∃! i, discSituation A i := by
  suffices h : A.AtMostOneHypRegion ∧ ∃ i, discSituation A i by
    obtain ⟨h, i, hi⟩ := h
    exact ⟨h, i, hi, fun j hj => ThierryAssembly.situation_unique (HyphypRegular.situation_of_discSituation hA hj)
      (HyphypRegular.situation_of_discSituation hA hi)⟩
  by_cases hP : ∀ T ∈ A.dsRegions, {Z ∈ nonisolatedComponents A.photonPart | (Z ∩ closure T).Nonempty}.Subsingleton
  · refine ⟨(atMostOneHypRegion_of_subsingleton hA hhd hP).1, ?_⟩
    rcases A.dsRegions.eq_empty_or_nonempty with hds | hds
    · exact ⟨2, (thierryBigBang_of_dsRegions_eq_empty hA hhd hds).1⟩
    by_cases hH : ∃ b H, H ∈ A.hypRegions b
    · obtain ⟨b, H, hH⟩ := hH
      have huniq := (star_of_subsingleton hA hhd hP hH).2
      have hemp : A.hypRegions (!b) = ∅ := eq_empty_iff_forall_notMem.2 fun H' hH' => by
        have := (huniq _ H' hH').1
        cases b <;> simp at this
      refine ⟨1, ?_, hds, fun T hT => ThierryAssembly.isHoleRegion_of_subsingleton hA hhd h1 hT ?_ (hP T hT)⟩
      · cases b
        · exact Or.inl ⟨hemp, H, hH⟩
        · exact Or.inr ⟨hemp, H, hH⟩
      · rintro rfl
        obtain ⟨w, hw⟩ := region_nonempty (Or.inr ⟨b, hH⟩ : IsRegion A H)
        exact ds_ne_hyp hT hH (region_eq_of_mem (Or.inl hT) (Or.inr ⟨b, hH⟩) (mem_univ w) hw)
    · push Not at hH
      exact ⟨3, ThierryAssembly.thierryWhiteBlackOne_of_no_hyp hA hhd h1 h3 fun b => eq_empty_iff_forall_notMem.2 (hH b)⟩
  · push Not at hP
    obtain ⟨T, hT, hns⟩ := hP
    obtain ⟨Z, ⟨hZ, hm⟩, Z', ⟨hZ', hm'⟩, hne⟩ := hns
    have h := thierryRegular_of_two_circles hA hhd h1 h3 h2 hT hZ hZ' hne hm hm' (hC Z hZ) (hC Z' hZ')
    refine ⟨?_, 0, h⟩
    obtain ⟨U, Vm, Vp, -, hm, hp, -⟩ := h
    intro b
    cases b
    · rw [hm]; exact subsingleton_singleton
    · rw [hp]; exact subsingleton_singleton

end Assembly

/-! ## 3. The classification -/

section Main

/-- **The form that allows points of `S₂` of trivial holonomy** (DEC-323 (b), the forms kept beside): `Σ` closed, connected, causal, `A.IsPositiveGlue`, no de Sitter region containing a closed `ε`-leaf continued through `S₂`, `ε = ±1`; the circles given. The
conclusion of `thierry_of_circles`. -/
theorem thierry_of_noClosedExtLeaf (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue)
    (hx : ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T) (hC : Circles A) :
    A.AtMostOneHypRegion ∧ ∃! i, discSituation A i := by
  haveI := hS.compactSpace
  haveI := hS.connectedSpace
  exact thierry_of_shapes_ends hS.isSingularHSSurface (not_highDegree_of_isCausal hS.isCausal) (shapes_aux hS hx hC).1 (ends_aux hS hx)
    (HyphypTachyon.forall_disc_or_concl_of_noClosedExtLeaf hS hp hx) hC

/-- **The classification, the circles of photons given.** `Σ` closed, connected and causal, `A.IsPositiveGlue` (« positive » in the convention of record), every point of `S₂` with a link of non-trivial holonomy, every component of the non-isolated photons
homeomorphic to `Circle`. Then `Σ` has at most one past and at most one future hyperbolic region, and is in exactly one of the four situations `discSituation A i`, `i = 0, …, 3` for the printed (1) to (4): the discs of (1) are the hyperbolic regions
themselves, and in (4) there are exactly one past and exactly one future BTZ-like point, extreme or not. « Homeomorphic to the sphere » is not a hypothesis. -/
theorem thierry_of_circles (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) (hC : Circles A) :
    A.AtMostOneHypRegion ∧ ∃! i, discSituation A i := thierry_of_noClosedExtLeaf hS hp (noClosedExtLeaf hS hp hh) hC

/-- **The classification, given the cited input** `CompactOneManifoldInput` (DEC-295) in place of the circles. The other hypotheses and the conclusion are those of `thierry_of_circles`. -/
theorem thierry_of_input (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x)
    (hI : CompactOneManifoldInput.{u}) : A.AtMostOneHypRegion ∧ ∃! i, discSituation A i :=
  thierry_of_circles hS hp hh (circles_of_input hS hI)

end Main

/-! ## 4. The four situations, described -/

section Describe

/-- **Two regions that touch are the two sides of one component of the photons**: if the closures of a de Sitter region `T` and of a hyperbolic region `H` of sign `b` have a common point, some component of the non-isolated photons has `T` and `H` as its two sides. -/
theorem exists_sides_of_closures [CompactSpace M] (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hT : T ∈ A.dsRegions) (hH : H ∈ A.hypRegions b) (h : (closure T ∩ closure H).Nonempty) :
    ∃ Z ∈ nonisolatedComponents A.photonPart, Sides A Z b T H := by
  haveI := hA.1.t2Space
  obtain ⟨z, hzT, hzH⟩ := h
  have hzP : z ∈ A.photonPart := (LeafEndsNoTachyon.mem_or_photon_of_closure hT hzT).resolve_left fun hz => by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hzH T (hA.isOpen_of_mem_dsRegions hT) hz
    exact ds_ne_hyp hT hH (region_eq_of_mem (Or.inl hT) (Or.inr ⟨b, hH⟩) hw hw')
  obtain ⟨_, -, ⟨-, -, L, _, K, hK, ht⟩ | hN⟩ := ThierryAssembly.component_cases hA hhd hT hzP hzT
  · obtain ⟨-, D, hD, hP⟩ := extremeBTZ_puncturedIn hK ht
    exact absurd (hP.hyp_unique b H hH hzH).symm (ds_ne_hyp hD hH)
  · have hz := mem_connectedComponentIn hzP
    obtain ⟨b', D, H', hS⟩ := component_sides hA hhd hN
    obtain rfl := hS.ds_unique T hT ⟨z, hz, hzT⟩
    obtain ⟨rfl, rfl⟩ := hS.hyp_unique b H hH ⟨z, hz, hzH⟩
    exact ⟨_, hN, hS⟩

/-- The frontier of an open disc region is the component `Z` of the non-isolated photons contained in its closure. -/
theorem frontier_of_disc [CompactSpace M] (hA : IsSingularHSSurface M A) (hU : IsRegion A T) (hD : IsOpenDisk T)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hZT : Z ⊆ closure T) : frontier T = Z := by
  haveI := hA.1.t2Space
  obtain ⟨z, hz, rfl⟩ := component_of_mem_nonisolatedComponents hZ
  obtain ⟨-, x, -, -, hsub⟩ := IsRegion.disk hA hU hD
  have hZf := IsRegion.subset_frontier hA hU (connectedComponentIn_subset _ _) hZT
  exact subset_antisymm (connectedComponentIn_eq (hsub (hZf (mem_connectedComponentIn hz))) ▸ hsub) hZf

/-- **Case (1), the whole picture** (l.2181–2182): `T` is the only de Sitter region, `Hm` the only past and `Hp` the only future hyperbolic region; `T` is an open annulus without BTZ-like point, `Hm` and `Hp` are open discs. `T` **connects** them: it is adjacent to
`Hm` along a circle of photons `Cm` and to `Hp` along another, `Cp`; `frontier Hm = Cm`, `frontier Hp = Cp`, and `frontier T` is the disjoint union of `Cm` and `Cp`. The photons are `Cm ∪ Cp`, and `Σ = T ∪ Hm ∪ Hp ∪ Cm ∪ Cp`. -/
structure RegularPicture (A : SingularHSStructure M) (T Hm Hp Cm Cp : Set M) : Prop where
  ds : A.dsRegions = {T}
  past : A.hypRegions false = {Hm}
  future : A.hypRegions true = {Hp}
  annulus : IsOpenAnnulus T
  disc_past : IsOpenDisk Hm
  disc_future : IsOpenDisk Hp
  no_btz : ∀ x ∈ T, ¬ A.IsBTZLikeAt x
  adj_past : IsAdjacentAlong A T Hm Cm
  adj_future : IsAdjacentAlong A T Hp Cp
  frontier_past : frontier Hm = Cm
  frontier_future : frontier Hp = Cp
  frontier_ds : frontier T = Cm ∪ Cp
  disjoint : Disjoint Cm Cp
  photons : A.photonPart = Cm ∪ Cp
  cover : T ∪ Hm ∪ Hp ∪ Cm ∪ Cp = univ

/-- **Case (1) is the whole picture**: `M` compact, no photon of degree `≥ 4`, (I1) and the circles. -/
theorem exists_regularPicture [CompactSpace M] (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h1 : ThierryAssembly.DSShapes A) (hC : Circles A) (h : A.ThierryRegular) : ∃ T Hm Hp Cm Cp, RegularPicture A T Hm Hp Cm Cp := by
  haveI := hA.1.t2Space
  obtain ⟨T, Hm, Hp, k1, k2, k3, hR, hDm, hDp, c1, c2⟩ := h
  have hT : T ∈ A.dsRegions := by rw [k1]; rfl
  have hHm : Hm ∈ A.hypRegions false := by rw [k2]; rfl
  have hHp : Hp ∈ A.hypRegions true := by rw [k3]; rfl
  obtain ⟨Cm, hCm, sm⟩ := exists_sides_of_closures hA hhd hT hHm c1
  obtain ⟨Cp, hCp, sp⟩ := exists_sides_of_closures hA hhd hT hHp c2
  have am : IsAdjacentAlong A T Hm Cm := ⟨component_of_mem_nonisolatedComponents hCm, hC _ hCm, subset_inter sm.closure_ds sm.closure_hyp⟩
  have ap : IsAdjacentAlong A T Hp Cp := ⟨component_of_mem_nonisolatedComponents hCp, hC _ hCp, subset_inter sp.closure_ds sp.closure_hyp⟩
  have hne : Cm ≠ Cp := by
    rintro rfl
    obtain ⟨z, hz, hz'⟩ := id hCm
    have hzC : z ∈ Cm := hz' ▸ mem_connectedComponentIn hz
    exact absurd (bdPart_sign_unique hz.1 (sm.sign hzC) (sp.sign hzC)) (by decide)
  obtain ⟨-, hf, hd⟩ := dsRegion_ends_eq_pair hA hT hR am ap hne
  have fm := frontier_of_disc hA (Or.inr ⟨_, hHm⟩) hDm hCm sm.closure_hyp
  have fp := frontier_of_disc hA (Or.inr ⟨_, hHp⟩) hDp hCp sp.closure_hyp
  have hno : ∀ x ∈ T, ¬ A.IsBTZLikeAt x := by
    rcases h1 T hT with h | ⟨hD, -⟩ | ⟨hu, -⟩
    · exact h.2
    · exact absurd hD (not_isOpenDisk_of_isOpenAnnulus hR)
    · obtain ⟨w, hw⟩ := region_nonempty (Or.inr ⟨_, hHm⟩ : IsRegion A Hm)
      exact absurd (region_eq_of_mem (Or.inl hT) (Or.inr ⟨_, hHm⟩) (hu ▸ mem_univ w) hw) (ds_ne_hyp hT hHm)
  have hcov : T ∪ Hm ∪ Hp ∪ Cm ∪ Cp = univ := eq_univ_of_forall fun w => by
    obtain ⟨U, hU, hw⟩ := exists_region_mem_closure hA hhd w
    have hU' : U = T ∨ U = Hm ∨ U = Hp := by
      rcases hU with hU | ⟨b, hU⟩
      · rw [k1] at hU; exact Or.inl hU
      · cases b
        · rw [k2] at hU; exact Or.inr (Or.inl hU)
        · rw [k3] at hU; exact Or.inr (Or.inr hU)
    by_cases hwU : w ∈ U
    · rcases hU' with rfl | rfl | rfl <;> simp [hwU]
    · have hwf : w ∈ frontier U := ⟨hw, fun h => hwU (interior_subset h)⟩
      rcases hU' with rfl | rfl | rfl
      · rw [hf] at hwf; rcases hwf with h | h <;> simp [h]
      · rw [fm] at hwf; simp [hwf]
      · rw [fp] at hwf; simp [hwf]
  refine ⟨T, Hm, Hp, Cm, Cp, k1, k2, k3, hR, hDm, hDp, hno, am, ap, fm, fp, hf, hd,
    subset_antisymm (fun w hw => ?_) (union_subset am.subset_photonPart ap.subset_photonPart), hcov⟩
  rcases (hcov ▸ mem_univ w : w ∈ T ∪ Hm ∪ Hp ∪ Cm ∪ Cp) with (((h | h) | h) | h) | h
  · exact absurd h (notMem_region_of_photon hw (Or.inl hT))
  · exact absurd h (notMem_region_of_photon hw (Or.inr ⟨_, hHm⟩))
  · exact absurd h (notMem_region_of_photon hw (Or.inr ⟨_, hHp⟩))
  · exact Or.inl h
  · exact Or.inr h

/-- **The de Sitter region `T` of case (2) beside the hyperbolic region `H` of sign `b`** (l.2184–2185): `T` is adjacent to `H` along a circle of photons `Z`, of sign `b`; and either `T` is an open disc with `frontier T = Z` and exactly one BTZ-like point, which is of
the other sign `!b`; or `T` is an open annulus without BTZ-like point, `frontier T` is the disjoint union of `Z` and one point `x` of type `.extremeBTZ (!b)`, and `T ∪ {x}` is an open disc. -/
structure HolePicture (A : SingularHSStructure M) (b : Bool) (T H Z : Set M) : Prop where
  adj : IsAdjacentAlong A T H Z
  sign : Z ⊆ bdPart A b
  hole : (IsOpenDisk T ∧ frontier T = Z ∧ (∃! x, x ∈ T ∧ A.IsBTZLikeAt x) ∧ ∀ x ∈ T, A.IsBTZLikeAt x → IsBTZOfSign A (!b) x) ∨
    (IsOpenAnnulus T ∧ (∀ x ∈ T, ¬ A.IsBTZLikeAt x) ∧ ∃ x, x ∉ T ∧ x ∉ Z ∧ frontier T = insert x Z ∧ IsOpenDisk (insert x T) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L), A.IsApexLink x K ∧ K.HasType (.extremeBTZ (!b)))

/-- On a surface, a point `x ∉ T` such that `T ∪ {x}` is open is in the closure of `T`. -/
theorem mem_closure_of_insert (hA : IsSingularHSSurface M A) (hx : x ∉ T) (ho : IsOpen (insert x T)) : x ∈ closure T := by
  by_contra h
  refine RegionShapesTachyon.singleton_notOpen_of_surface hA.1 x ?_
  have : ({x} : Set M) = insert x T ∩ (closure T)ᶜ := by
    ext w
    constructor
    · rintro rfl; exact ⟨mem_insert _ _, h⟩
    · rintro ⟨rfl | hw, hw'⟩
      · rfl
      · exact absurd (subset_closure hw) hw'
  rw [this]
  exact ho.inter isClosed_closure.isOpen_compl

/-- The frontier of an annular de Sitter region with an extreme BTZ-like point `x` in its closure: `x`, and one other component of the photons. -/
theorem frontier_of_extreme [CompactSpace M] (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hT : T ∈ A.dsRegions) (hR : IsOpenAnnulus T) (hx : A.IsExtremeBTZLikeAt x) (hxT : x ∈ closure T) :
    ∃ q, x ∉ connectedComponentIn A.photonPart q ∧ frontier T = insert x (connectedComponentIn A.photonPart q) := by
  haveI := hA.1.t2Space
  have hxP := ThierryAssembly.mem_photonPart_of_isExtremeBTZLikeAt hx
  have hxf : x ∈ frontier T := IsRegion.subset_frontier hA (Or.inl hT) (singleton_subset_iff.2 hxP) (singleton_subset_iff.2 hxT) rfl
  have hiso := ThierryAssembly.isIsolatedPt_of_isExtremeBTZLikeAt hx
  obtain ⟨p, -, q, -, -, hd, hf⟩ := annulus_frontier hA hhd (Or.inl hT) hR
  rw [hf] at hxf
  rcases hxf with h | h
  · refine ⟨q, disjoint_left.1 hd h, ?_⟩
    rw [hf, component_eq_singleton_of_isolated h hiso, singleton_union]
  · refine ⟨p, disjoint_right.1 hd h, ?_⟩
    rw [hf, component_eq_singleton_of_isolated h hiso, union_singleton]

/-- **Case (2), the whole picture**: `M` compact and connected, no photon of degree `≥ 4`, (I1), (I3) and the circles. There is **one** hyperbolic region `H` in all, of a sign `b` (l.2222, « there is only one past hyperbolic component »); there is a de Sitter region, and each is as in
`HolePicture`: with a past hyperbolic region (`b = false`) every BTZ-like point of a de Sitter region, and the removed extreme point, is future, the « interaction of black holes » of l.2223; with a future one, past. -/
theorem holes_picture [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h1 : ThierryAssembly.DSShapes A) (h3 : ThierryAssembly.DSEnds A) (hC : Circles A) (h : A.ThierryHoles) :
    ∃ b H, A.hypRegions b = {H} ∧ A.hypRegions (!b) = ∅ ∧ A.dsRegions.Nonempty ∧ ∀ T ∈ A.dsRegions, ∃ Z, HolePicture A b T H Z := by
  haveI := hA.1.t2Space
  obtain ⟨hh, hds, hhole⟩ := h
  obtain ⟨b, hb, H, hH⟩ : ∃ b, A.hypRegions (!b) = ∅ ∧ (A.hypRegions b).Nonempty := by
    rcases hh with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hu : ∀ T ∈ A.dsRegions, T ≠ univ := by
    rintro _ hT rfl
    obtain ⟨w, hw⟩ := region_nonempty (Or.inr ⟨b, hH⟩ : IsRegion A H)
    exact ds_ne_hyp hT hH (region_eq_of_mem (Or.inl hT) (Or.inr ⟨b, hH⟩) (mem_univ w) hw)
  -- an annulus has an extreme end
  have hann : ∀ T ∈ A.dsRegions, IsOpenAnnulus T → ∃ x, x ∉ T ∧ A.IsExtremeBTZLikeAt x ∧ IsOpenDisk (insert x T) ∧ x ∈ closure T := by
    intro T hT hR
    rcases hhole T hT with h | ⟨x, h4, h5, h6⟩
    · exact absurd h.1 (not_isOpenDisk_of_isOpenAnnulus hR)
    · exact ⟨x, h4, h5, h6, mem_closure_of_insert hA h4 h6.1⟩
  -- a component of the non-isolated photons in the closure is the other end
  have hother : ∀ T ∈ A.dsRegions, ∀ {x q}, A.IsExtremeBTZLikeAt x → frontier T = insert x (connectedComponentIn A.photonPart q) →
      ∀ Z ∈ nonisolatedComponents A.photonPart, (Z ∩ closure T).Nonempty → Z = connectedComponentIn A.photonPart q := by
    intro T hT x q hx hf Z hZ ⟨z, hzZ, hzT⟩
    have hzf : z ∈ frontier T := IsRegion.subset_frontier hA (Or.inl hT) (singleton_subset_iff.2 (subset_photonPart_of_mem hZ hzZ))
      (singleton_subset_iff.2 hzT) rfl
    rw [hf] at hzf
    rcases hzf with rfl | hzf
    · exact absurd (ThierryAssembly.isIsolatedPt_of_isExtremeBTZLikeAt hx) (HyphypNoTachyon.nonisolated_of_mem hZ hzZ)
    · obtain ⟨y, -, rfl⟩ := component_of_mem_nonisolatedComponents hZ
      exact (connectedComponentIn_eq hzZ).trans (connectedComponentIn_eq hzf).symm
  have hP : ∀ T ∈ A.dsRegions, {Z ∈ nonisolatedComponents A.photonPart | (Z ∩ closure T).Nonempty}.Subsingleton := by
    intro T hT
    rcases h1 T hT with ⟨hR, -⟩ | ⟨hD, -⟩ | ⟨h, -⟩
    · obtain ⟨x, -, hx, -, hxT⟩ := hann T hT hR
      obtain ⟨q, -, hf⟩ := frontier_of_extreme hA hhd hT hR hx hxT
      exact fun Z hZ Z' hZ' => (hother T hT hx hf Z hZ.1 hZ.2).trans (hother T hT hx hf Z' hZ'.1 hZ'.2).symm
    · exact subsingleton_of_isOpenDisk hA (Or.inl hT) hD
    · exact absurd h (hu T hT)
  obtain ⟨hstar, huniq⟩ := star_of_subsingleton hA hhd hP hH
  refine ⟨b, H, subset_antisymm (fun H' hH' => (huniq b H' hH').2) (singleton_subset_iff.2 hH), hb, hds, fun T hT => ?_⟩
  obtain ⟨Z, hZ, hS⟩ := hstar T hT
  have hZP := subset_photonPart_of_mem hZ
  have hend : (∃ x ∈ T, IsBTZOfSign A (!b) x) ∨ (frontier T ∩ bdPart A (!b)).Nonempty := by
    cases b
    · exact (h3 T hT).2
    · exact (h3 T hT).1
  have hsign : ∀ z ∈ Z, z ∉ bdPart A (!b) := fun z hz h => by
    have := bdPart_sign_unique (hZP hz) (hS.sign hz) h
    cases b <;> exact absurd this (by decide)
  refine ⟨Z, ⟨component_of_mem_nonisolatedComponents hZ, hC Z hZ, subset_inter hS.closure_ds hS.closure_hyp⟩, hS.sign, ?_⟩
  rcases h1 T hT with ⟨hR, hno⟩ | ⟨hD, hx⟩ | ⟨h, -⟩
  · obtain ⟨x, hxT, hx, hxD, hxc⟩ := hann T hT hR
    obtain ⟨q, hxq, hf⟩ := frontier_of_extreme hA hhd hT hR hx hxc
    obtain ⟨z, hz, hz'⟩ := id hZ
    have hzZ : z ∈ Z := hz' ▸ mem_connectedComponentIn hz
    obtain rfl := hother T hT hx hf Z hZ ⟨z, hzZ, hS.closure_ds hzZ⟩
    refine Or.inr ⟨hR, hno, x, hxT, hxq, hf, hxD, ?_⟩
    obtain ⟨w, hw, hw'⟩ := hend.resolve_left fun ⟨y, hy, h⟩ => hno y hy (isBTZLikeAt_iff.2 ⟨_, h⟩)
    rw [hf] at hw
    obtain rfl : w = x := hw.resolve_right fun h => hsign w h hw'
    obtain ⟨L, _, K, hK, c, hc⟩ := hx
    obtain ⟨hP, hc', -⟩ := extremeBTZ_germ hK hc
    exact ⟨L, inferInstance, K, hK, bdPart_sign_unique hP hw' hc' ▸ hc⟩
  · have hf := frontier_of_disc hA (Or.inl hT) hD hZ hS.closure_ds
    refine Or.inl ⟨hD, hf, hx, fun x hxT hxb => ?_⟩
    obtain ⟨y, hy, hyb⟩ := hend.resolve_right fun ⟨w, hw, hw'⟩ => hsign w (hf ▸ hw) hw'
    exact hx.unique ⟨hy, isBTZLikeAt_iff.2 ⟨_, hyb⟩⟩ ⟨hxT, hxb⟩ ▸ hyb
  · exact absurd h (hu T hT)

/-- **Case (3): the hyperbolic region, completed by its cuspidal points, is all of `Σ`** (l.2187–2189). `Σ` a singular HS-surface no photon of which has degree `≥ 4`, without de Sitter region, whose only hyperbolic region is `V`, of sign `b`. The points outside `V` are the
cuspidal points of `Σ`, and `V̄ = Σ`; so `V = Σ` if there is none. -/
theorem bigBang_picture (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) {V : Set M}
    (h : A.IsBigBangCrunch b) (hV : A.hypRegions b = {V}) :
    Vᶜ = {x | IsCuspidalAt A x} ∧ hypCompletion A V = univ ∧ (V = univ ↔ ∀ x, ¬ IsCuspidalAt A x) := by
  haveI := hA.1.t2Space
  obtain ⟨hds, hnb, -⟩ := h
  have hVm : V ∈ A.hypRegions b := by rw [hV]; rfl
  have hno : ∀ D, D ∉ A.dsRegions := fun D hD => by rw [hds] at hD; exact hD
  have hcl : ∀ w, w ∈ closure V := fun w => by
    obtain ⟨U, hU | ⟨c, hU⟩, hw⟩ := exists_region_mem_closure hA hhd w
    · exact absurd hU (hno U)
    · by_cases hc : c = b
      · subst hc; rw [hV] at hU; rwa [← show U = V from hU]
      · rw [show c = !b by cases b <;> cases c <;> simp_all, hnb] at hU
        exact absurd hU (notMem_empty U)
  have hcomp : Vᶜ = {x | IsCuspidalAt A x} := by
    ext x
    constructor
    · intro hx
      have hxP : x ∈ A.photonPart := by
        refine IsRegion.frontier_subset hA (Or.inr ⟨b, hVm⟩) ⟨hcl x, fun h => hx (interior_subset h)⟩
      have hiso : IsIsolatedPt A.photonPart x := by
        by_contra hx'
        obtain ⟨_, D, _, h⟩ := photon_sides hA hxP (not_highDegree_of_photon hhd hxP) hx'
        exact hno D h.mem_ds
      obtain ⟨hs, c, -, ⟨hty, -⟩ | ⟨-, D, hD, -⟩⟩ := isolated_photon_sides hA hxP (not_highDegree_of_photon hhd hxP) hiso
      · obtain ⟨L, _, K, hK⟩ := hA.hasApexLinks x hs
        exact ⟨L, inferInstance, K, hK, c, hty L K hK⟩
      · exact absurd hD (hno D)
    · rintro ⟨L, _, K, hK, c, hc⟩ hx
      exact notMem_region_of_photon (cuspidal_germ hK hc).1 (Or.inr ⟨b, hVm⟩) hx
  refine ⟨hcomp, eq_univ_of_forall fun w => ?_, ?_⟩
  · by_cases hw : w ∈ V
    · exact Or.inl hw
    · exact Or.inr ⟨hcl w, (hcomp ▸ hw : w ∈ {x | IsCuspidalAt A x})⟩
  · rw [← compl_empty_iff, hcomp, eq_empty_iff_forall_notMem]; rfl

/-- **Case (4), the whole picture**: `Σ` has one de Sitter region `T`, the point `x` is the only past and `y` the only future BTZ-like point, extreme or not; `Σ = T ∪ {x, y}`, and `T` is an open annulus if both are extreme, an open disc if exactly one is, and `Σ` if none is;
**`Σ` is homeomorphic to the sphere**. -/
structure WhiteBlackPicture (A : SingularHSStructure M) (T : Set M) (x y : M) : Prop where
  ds : A.dsRegions = {T}
  no_hyp : ∀ b, A.hypRegions b = ∅
  past : ∀ z, A.IsPastBTZLikeAt z ↔ z = x
  future : ∀ z, A.IsFutureBTZLikeAt z ↔ z = y
  ne : x ≠ y
  cover : T ∪ {x, y} = univ
  sphere : Nonempty (M ≃ₜ Sph2)
  extreme_past : A.IsExtremeBTZLikeAt x ↔ x ∉ T
  extreme_future : A.IsExtremeBTZLikeAt y ↔ y ∉ T
  annulus : x ∉ T → y ∉ T → IsOpenAnnulus T
  disc_past : x ∈ T → y ∉ T → IsOpenDisk T
  disc_future : x ∉ T → y ∈ T → IsOpenDisk T
  all : x ∈ T → y ∈ T → T = univ

/-- **The surfaces without hyperbolic region are in case (4)** (l.2226–2228), with its whole picture: `Σ` closed, connected, causal, no de Sitter region containing a closed continued leaf. Neither the circles nor the cited input is a hypothesis, nor positivity. -/
theorem whiteBlack_of_no_hyp (hS : IsClosedCausalHSSurface A) (hx : ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T)
    (h : ∀ b, A.hypRegions b = ∅) : ThierryAssembly.ThierryWhiteBlackOne A ∧ ∃ T x y, WhiteBlackPicture A T x y := by
  haveI := hS.compactSpace
  haveI := hS.connectedSpace
  have hA := hS.isSingularHSSurface
  have hhd := not_highDegree_of_isCausal hS.isCausal
  have h4 := ThierryAssembly.thierryWhiteBlackOne_of_no_hyp hA hhd (shapes_aux hS hx (circles_of_no_hyp hA hhd h)).1 (ends_aux hS hx) h
  refine ⟨h4, ?_⟩
  obtain ⟨-, -, ⟨x, hxp, hxu⟩, y, hyf, hyu⟩ := h4
  obtain ⟨T, hds⟩ := dsRegions_eq_singleton_of_hypRegions_eq_empty hA hhd h
  have hT : T ∈ A.dsRegions := by rw [hds]; rfl
  have hcl : ∀ w, w ∈ closure T := fun w => by
    obtain ⟨U, hU | ⟨c, hU⟩, hw⟩ := exists_region_mem_closure hA hhd w
    · rw [hds] at hU; rwa [← show U = T from hU]
    · rw [h c] at hU; exact absurd hU (notMem_empty U)
  have ex : RegionShapesTachyon.IsIsolatedEnd A T false x := ⟨hcl x, hxp⟩
  have ey : RegionShapesTachyon.IsIsolatedEnd A T true y := ⟨hcl y, hyf⟩
  obtain ⟨c1, -, c3⟩ := region_conditions hS hx T hT
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := RegionShapesTachyon.shapes_two_isolated hA (one_pow 2) hT c1 (hx T hT 1 (one_pow 2)) c3 ex ey
  have hext : ∀ z, A.IsPastBTZLikeAt z ∨ A.IsFutureBTZLikeAt z → (A.IsExtremeBTZLikeAt z ↔ z ∉ T) := fun z hz =>
    ⟨fun h hzT => notMem_region_of_photon (ThierryAssembly.mem_photonPart_of_isExtremeBTZLikeAt h) (Or.inl hT) hzT, fun hzT =>
      (ThierryAssembly.isBTZLikeAt_or_extreme hz).resolve_left fun h' => hzT <| by
        have h5 := ThierryAssembly.mem_dsPart_of_isBTZLikeAt h'
        rwa [← SingularHSStructure.sUnion_dsRegions, hds, sUnion_singleton] at h5⟩
  exact ⟨T, x, y, hds, h, fun z => ⟨hxu z, fun e => e ▸ hxp⟩, fun z => ⟨hyu z, fun e => e ▸ hyf⟩, g2, g3, g1, hext x (Or.inl hxp), hext y (Or.inr hyf), g4, g5, g6, g7⟩

end Describe

/-! ## 5. The theorem as printed, on a sphere, and the two forms of case (4) -/

section Printed

/-- **The four printed situations**, `i = 0, …, 3` for (1) to (4): those of `discSituation`, and in case (3) the clause « which is a singular hyperbolic sphere » (l.2187–2188): the hyperbolic region `V` completed by its cuspidal points, `V̄ = hypCompletion A V`, is homeomorphic to the sphere. -/
def printedSituation (A : SingularHSStructure M) : Fin 4 → Prop :=
  ![A.ThierryRegular, A.ThierryHoles, ∃ b V, A.dsRegions = ∅ ∧ A.hypRegions (!b) = ∅ ∧ A.hypRegions b = {V} ∧ Nonempty (hypCompletion A V ≃ₜ Sph2),
    ThierryAssembly.ThierryWhiteBlackOne A]

theorem discSituation_of_printed {i : Fin 4} (h : printedSituation A i) : discSituation A i := by
  fin_cases i
  · exact h
  · exact h
  · obtain ⟨b, V, h1, h2, h3, -⟩ := h
    exact ⟨b, h1, h2, V, h3⟩
  · exact h

/-- **« Homeomorphic to the sphere » is used in case (3) only**: on a closed connected causal singular HS-surface homeomorphic to the sphere, each situation of `discSituation` is the printed one. -/
theorem printed_iff (hS : IsClosedCausalHSSurface A) (hs : Nonempty (M ≃ₜ Sph2)) (i : Fin 4) : printedSituation A i ↔ discSituation A i := by
  refine ⟨discSituation_of_printed, fun h => ?_⟩
  fin_cases i
  · exact h
  · exact h
  · obtain ⟨b, h1, h2, V, h3⟩ := (show A.ThierryBigBang from h)
    obtain ⟨e⟩ := hs
    refine ⟨b, V, h1, h2, h3, ?_⟩
    rw [(bigBang_picture hS.isSingularHSSurface (not_highDegree_of_isCausal hS.isCausal) ⟨h1, h2, V, h3⟩ h3).2.1]
    exact ⟨(Homeomorph.Set.univ M).trans e⟩
  · exact h

/-- A causal singular HS-surface homeomorphic to the sphere is a surface of l.1862, « positive » left aside: it is compact and connected. -/
theorem surface_of_sphere (hA : IsSingularHSSurface M A) (hc : A.IsCausal) (hs : Nonempty (M ≃ₜ Sph2)) : IsClosedCausalHSSurface A := by
  obtain ⟨e⟩ := hs
  have e' : HS 2 ≃ₜ M := hs2HomeomorphSph2.trans e.symm
  haveI := connectedSpace_hs2
  exact ⟨hA, e'.compactSpace, e'.surjective.connectedSpace e'.continuous, hc⟩

/-- **The theorem as printed (l.2176–2193), the circles given.** `Σ` a singular HS-surface, causal, `A.IsPositiveGlue`, homeomorphic to the sphere; every point of `S₂` with a link of non-trivial holonomy, every component of the non-isolated photons
homeomorphic to `Circle`: at most one past and one future hyperbolic region, and exactly one of the four printed situations. -/
theorem thierry_printed_of_circles (hA : IsSingularHSSurface M A) (hc : A.IsCausal) (hp : A.IsPositiveGlue) (hs : Nonempty (M ≃ₜ Sph2)) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x)
    (hC : Circles A) : A.AtMostOneHypRegion ∧ ∃! i, printedSituation A i := by
  have hS := surface_of_sphere hA hc hs
  obtain ⟨h, i, hi, hu⟩ := thierry_of_circles hS hp hh hC
  exact ⟨h, i, (printed_iff hS hs i).2 hi, fun j hj => hu j ((printed_iff hS hs j).1 hj)⟩

/-- **The theorem as printed, given the cited input** `CompactOneManifoldInput` (DEC-295) in place of the circles. The hypothesis on the holonomies is written as in DEC-323 (a): no point has a link at `p̄` based at a point of `dS²` and of type `.trivialHolonomy 2`. -/
theorem thierry_printed_of_input (hA : IsSingularHSSurface M A) (hc : A.IsCausal) (hp : A.IsPositiveGlue) (hs : Nonempty (M ≃ₜ Sph2))
    (hh : ∀ (x : M) (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L), A.IsApexLink x K → K.pt ∈ HS.piece 2 .deSitter → ¬ K.HasType (.trivialHolonomy 2))
    (hI : CompactOneManifoldInput.{u}) : A.AtMostOneHypRegion ∧ ∃! i, printedSituation A i :=
  thierry_printed_of_circles hA hc hp hs (HyphypTachyon.holonomy_iff.2 hh) (circles_of_input (surface_of_sphere hA hc hs) hI)

/-- **The four situations, described**, under the hypotheses of `thierry_of_circles`. (1): `RegularPicture`. (2): one hyperbolic region in all, of a sign `b`, a de Sitter region, and `HolePicture` for each. (3): the points outside the only region are the cuspidal points, and its completion is `Σ`. (4): `WhiteBlackPicture`, with `Σ` a sphere. -/
theorem descriptions (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) (hC : Circles A) :
    (A.ThierryRegular → ∃ T Hm Hp Cm Cp, RegularPicture A T Hm Hp Cm Cp) ∧
    (A.ThierryHoles → ∃ b H, A.hypRegions b = {H} ∧ A.hypRegions (!b) = ∅ ∧ A.dsRegions.Nonempty ∧ ∀ T ∈ A.dsRegions, ∃ Z, HolePicture A b T H Z) ∧
    (A.ThierryBigBang → ∃ b V, A.dsRegions = ∅ ∧ A.hypRegions (!b) = ∅ ∧ A.hypRegions b = {V} ∧ Vᶜ = {x | IsCuspidalAt A x} ∧ hypCompletion A V = univ) ∧
    (ThierryAssembly.ThierryWhiteBlackOne A → ∃ T x y, WhiteBlackPicture A T x y) := by
  haveI := hS.compactSpace
  haveI := hS.connectedSpace
  have hA := hS.isSingularHSSurface
  have hhd := not_highDegree_of_isCausal hS.isCausal
  have hx := noClosedExtLeaf hS hp hh
  have h1 := (shapes_aux hS hx hC).1
  refine ⟨exists_regularPicture hA hhd h1 hC, holes_picture hA hhd h1 (ends_aux hS hx) hC, ?_, fun h => ?_⟩
  · rintro ⟨b, h1, h2, V, h3⟩
    obtain ⟨k1, k2, -⟩ := bigBang_picture hA hhd ⟨h1, h2, V, h3⟩ h3
    exact ⟨b, V, h1, h2, h3, k1, k2⟩
  · exact (whiteBlack_of_no_hyp hS hx fun b => by cases b; exacts [h.2.1, h.1]).2

/-- **The weaker form of case (4)**, « at least one past and at least one future BTZ-like point » (`GX.SingularHSStructure.ThierryWhiteBlack`), and the other three cases as in `discSituation`. -/
def inclusiveSituation (A : SingularHSStructure M) : Fin 4 → Prop :=
  ![A.ThierryRegular, A.ThierryHoles, A.ThierryBigBang, A.ThierryWhiteBlack]

/-- **The two readings of case (4) (OQ-176) agree on the surfaces of the theorem**: `Σ` closed, connected, causal, `A.IsPositiveGlue`, the points of `S₂` of non-trivial holonomy; « at least one of each », without hyperbolic region, holds if and only if « exactly one of each » does. Neither the circles
nor the cited input is a hypothesis. The second is the form of record (DEC-388 (f)). -/
theorem whiteBlack_iff_one (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) :
    A.ThierryWhiteBlack ↔ ThierryAssembly.ThierryWhiteBlackOne A :=
  ⟨fun h => (whiteBlack_of_no_hyp hS (noClosedExtLeaf hS hp hh) fun b => by cases b; exacts [h.2.1, h.1]).1, fun h => h.whiteBlack⟩

/-- **Corollary: the classification with the weaker form of case (4)**, under the hypotheses of `thierry_of_circles`. -/
theorem thierry_inclusive (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) (hC : Circles A) :
    A.AtMostOneHypRegion ∧ ∃! i, inclusiveSituation A i := by
  have key : ∀ i, inclusiveSituation A i ↔ discSituation A i := fun i => by
    fin_cases i
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact whiteBlack_iff_one hS hp hh
  obtain ⟨h, i, hi, hu⟩ := thierry_of_circles hS hp hh hC
  exact ⟨h, i, (key i).2 hi, fun j hj => hu j ((key j).1 hj)⟩

end Printed

/-! ## 6. The two corollaries of § 5.2 for the same surfaces -/

section Corollaries

/-- **The de Sitter regions (l.2036–2038), the circles of photons given.** The hypotheses are those of `thierry_of_circles`. `DSShapesPrinted A` is the printed text: every de Sitter region is homeomorphic to the annulus, the disc or the sphere; it contains at most two BTZ-like points; if two, it is homeomorphic to the
sphere; if exactly one, to the disc. `DSShapes A` is the stronger form of the proof of the theorem, and `HasShape A T` gives besides, for the sphere, one past and one future point. -/
theorem dsRegions_shapes_of_circles (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) (hC : Circles A) :
    ThierryAssembly.DSShapesPrinted A ∧ ThierryAssembly.DSShapes A ∧ ∀ T ∈ A.dsRegions, RegionShapesTachyon.HasShape A T := by
  haveI := hS.compactSpace
  have hx := noClosedExtLeaf hS hp hh
  refine ⟨(shapes_aux hS hx hC).2, (shapes_aux hS hx hC).1, fun T hT => ?_⟩
  obtain ⟨h1, ⟨ε, hε, h2⟩, h3⟩ := region_conditions hS hx T hT
  exact RegionShapesTachyon.dsShape hS.isSingularHSSurface hε hT h1 h2 h3 fun _ => ⟨not_highDegree_of_isCausal hS.isCausal, fun Z hZ _ => hC Z hZ⟩

/-- **The de Sitter regions (l.2036–2038), given the cited input** `CompactOneManifoldInput` (DEC-295) in place of the circles. -/
theorem dsRegions_shapes_of_input (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x)
    (hI : CompactOneManifoldInput.{u}) : ThierryAssembly.DSShapesPrinted A ∧ ThierryAssembly.DSShapes A ∧ ∀ T ∈ A.dsRegions, RegionShapesTachyon.HasShape A T :=
  dsRegions_shapes_of_circles hS hp hh (circles_of_input hS hI)

/-- **The two printed cases for the limit set `S ⊆ Σ` of a half-leaf of sign `b` of a leaf in `T`** (l.2048–2052, read as in DEC-325; `true` future, `false` past). Either `S = {z}`, `z ∈ T` a BTZ-like point of sign `b`; or `S` has no point in `T`, « is empty » as a set of points of `T`, and
`S = {z}`, `z` a photon of `frontier T`, the component `K` of the photons through `z`, the boundary component, being contained in `frontier T` and of sign `b`; and `K = {z}` with `z` of type `.extremeBTZ b`, or `K` is a circle of photons. -/
def LimitPrinted (A : SingularHSStructure M) (T : Set M) (b : Bool) (S : Set M) : Prop :=
  (∃ z ∈ T, S = {z} ∧ IsBTZOfSign A b z) ∨
    (S ∩ T = ∅ ∧ ∃ z ∈ frontier T, S = {z} ∧ connectedComponentIn A.photonPart z ⊆ frontier T ∩ bdPart A b ∧ z ∈ connectedComponentIn A.photonPart z ∧
      ((connectedComponentIn A.photonPart z = {z} ∧
          ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L), A.IsApexLink z K ∧ K.HasType (.extremeBTZ b)) ∨
        Nonempty (connectedComponentIn A.photonPart z ≃ₜ Circle)))

/-- From `GX.MisnerNear.LimitCase`, the statement of record, and the circles. -/
theorem limitPrinted_of_limitCase {S : Set M} (hC : Circles A) (h : MisnerNear.LimitCase A T b S) : LimitPrinted A T b S := by
  obtain ⟨z, rfl, ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩⟩ := h
  · exact Or.inl ⟨z, h1, rfl, h2⟩
  · refine Or.inr ⟨h1, z, h2.1, rfl, h3, mem_connectedComponentIn ?_, h4.imp_right fun h => hC _ h.1⟩
    by_contra hz
    rw [connectedComponentIn_eq_empty hz] at h4
    rcases h4 with ⟨h, -⟩ | ⟨⟨y, hy, h⟩, -⟩
    · exact singleton_ne_empty z h.symm
    · exact notMem_empty y (h ▸ mem_connectedComponentIn hy)

/-- **The limit sets of the leaves (l.2048–2052), without cited input**: the hypotheses of `thierry_of_circles` but the circles. For every de Sitter region `T`, both foliations `ε = ±1`, and every `p ∈ T` that is not BTZ-like, `GX.MisnerNear.LimitCase`, the statement of record of DEC-325 (c), for the future and the past half-leaves of `p`,
continued through `S₂`; the circle is there a consequence of the input. And `GX.ThierryAssembly.DSEnds A`: every de Sitter region has a past and a future end. -/
theorem leaves_limitCase (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) :
    (∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ¬ A.IsBTZLikeAt p →
      MisnerNear.LimitCase A T true (LeafEndsRegular.limitSet (ExtRel A ε) p) ∧
        MisnerNear.LimitCase A T false (LeafEndsRegular.limitSet (fun x y => ExtRel A ε y x) p)) ∧ ThierryAssembly.DSEnds A := by
  haveI := hS.compactSpace
  refine ⟨fun T hT ε hε p hpT hpb => ?_, ends_aux hS (noClosedExtLeaf hS hp hh)⟩
  have hpr : p ∈ T ∩ (A.regDeSitter ∪ sTwo A) := by
    rw [← ExtLeafProduct.deBTZ_eq hS.isSingularHSSurface hT (region_conditions hS (noClosedExtLeaf hS hp hh) T hT).2.2]
    exact ⟨hpT, hpb⟩
  exact MisnerNear.limitSets_of_isCausal hS.isSingularHSSurface hS.isCausal hε hT (fun x hx => ⟨hp x (sTwo_subset_sing hx.2), hh x hx.2⟩) hpT hpr.2

/-- **The limit sets of the leaves as printed (l.2048–2052), the circles given.** The hypotheses of `thierry_of_circles`. For every de Sitter region `T`, both foliations `ε = ±1`, and every `p ∈ T` that is not BTZ-like, so for every leaf: `LimitPrinted` for its `ω`-limit set, `b = true`, and for its `α`-limit set, `b = false`. -/
theorem leaves_limitSets_of_circles (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) (hC : Circles A) :
    ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ¬ A.IsBTZLikeAt p →
      LimitPrinted A T true (LeafEndsRegular.limitSet (ExtRel A ε) p) ∧ LimitPrinted A T false (LeafEndsRegular.limitSet (fun x y => ExtRel A ε y x) p) :=
  fun T hT ε hε p hpT hpb => ((leaves_limitCase hS hp hh).1 T hT ε hε p hpT hpb).imp (limitPrinted_of_limitCase hC) (limitPrinted_of_limitCase hC)

/-- **The limit sets of the leaves as printed, given the cited input** `CompactOneManifoldInput` (DEC-295) in place of the circles. -/
theorem leaves_limitSets_of_input (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x)
    (hI : CompactOneManifoldInput.{u}) :
    ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, ¬ A.IsBTZLikeAt p →
      LimitPrinted A T true (LeafEndsRegular.limitSet (ExtRel A ε) p) ∧ LimitPrinted A T false (LeafEndsRegular.limitSet (fun x y => ExtRel A ε y x) p) :=
  leaves_limitSets_of_circles hS hp hh (circles_of_input hS hI)

end Corollaries

/-! ## 7. The instances: the four situations -/

section Instances

/-- **All the hypotheses at once**, but the cited input, which `circles` replaces: those of `thierry_printed_of_circles`, « homeomorphic to the sphere » included; and the printed situation `i`, `0` to `3` for (1) to (4). -/
structure Example (A : SingularHSStructure M) (i : Fin 4) : Prop where
  surface : IsClosedCausalHSSurface A
  sphere : Nonempty (M ≃ₜ Sph2)
  positive : A.IsPositiveGlue
  holonomy : ∀ x ∈ sTwo A, HasHolonomyAt A x
  circles : Circles A
  situation : printedSituation A i

theorem Example.mk' {i : Fin 4} (h1 : IsClosedCausalHSSurface A) (h2 : Nonempty (M ≃ₜ Sph2)) (h3 : A.IsPositiveGlue) (h4 : ∀ x ∈ sTwo A, HasHolonomyAt A x)
    (h5 : Circles A) (h6 : discSituation A i) : Example A i := ⟨h1, h2, h3, h4, h5, (printed_iff h1 h2 i).2 h6⟩

/-- The classification on an example: at most one hyperbolic region of each sign, and `i` is the only situation. -/
theorem Example.only {i : Fin 4} (h : Example A i) : A.AtMostOneHypRegion ∧ ∀ j, printedSituation A j → j = i := by
  obtain ⟨h1, k, -, hu⟩ := thierry_printed_of_circles h.surface.isSingularHSSurface h.surface.isCausal h.positive h.sphere h.holonomy h.circles
  exact ⟨h1, fun j hj => (hu j hj).trans (hu i h.situation).symm⟩

/-- If the singular points in `dS²(Σ)` are BTZ-like, `S₂` is empty, so the condition on the holonomies is empty. -/
theorem sTwo_eq_empty (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) : sTwo A = ∅ := eq_empty_iff_forall_notMem.2 fun x hx =>
  HyphypTachyon.notMem_sTwo_of_btz (hs x (sTwo_subset_sing hx) (sTwo_subset_dsPart hx)) hx

/-- The instances of `GX.HyphypNoTachyon` that are spheres are instances here, with `S₂ = ∅`. -/
theorem Example.of_noTachyon {i : Fin 4} (h : HyphypNoTachyon.Example A i) (hs : Nonempty (M ≃ₜ Sph2)) :
    Example A i ∧ sTwo A = ∅ :=
  have h0 := sTwo_eq_empty h.hyps.btz
  ⟨.mk' h.surface hs h.hyps.isPositiveGlue (fun x hx => absurd hx (h0 ▸ notMem_empty x)) h.circles h.situation, h0⟩

/-- **Situation (1): `HS²`**, without singular point. -/
theorem example_hs2 : Example (SingularHSStructure.ofHSSurface (HS 2)) 0 := by
  exact (Example.of_noTachyon (.of_regular HyphypRegular.instance_hs2.1) ⟨hs2HomeomorphSph2⟩).1

variable {L : Type} [TopologicalSpace L] {K : GammaLinkCircle L}

/-- **Situation (1) with two light-like singularities of non-trivial holonomy**, the two apices: the suspension of every circle of type `.lightlike b false 2`, both signs `b`. `S₂` is empty. That there is one apex on each of the two circles of photons is in `GX.HyphypNoTachyon.instance_lightlike`. -/
theorem example_lightlike (Δ : K.DevData) (hK : K.HasType (.lightlike b false 2)) :
    haveI := K.nonempty
    Example Δ.suspStructure 0 ∧ sTwo Δ.suspStructure = ∅ ∧ LightlikeSides.Twisted Δ.suspStructure (BiSusp.north L) ∧ LightlikeSides.Twisted Δ.suspStructure (BiSusp.south L) := by
  haveI := K.nonempty
  obtain ⟨h, -, -, h1, h2, -⟩ := HyphypNoTachyon.instance_lightlike Δ hK
  obtain ⟨h3, h4⟩ := Example.of_noTachyon h ⟨K.suspHomeomorph.trans hs2HomeomorphSph2⟩
  exact ⟨h3, h4, h1, h2⟩

/-- **Situation (2), the disc with a BTZ-like point**: the suspension of every BTZ-like circle, both signs `ε`; some de Sitter region is an open disc. -/
theorem example_btz (Δ : K.DevData) {ε : Bool} (hK : K.HasType (GammaLinkCircle.btzType ε)) :
    Example Δ.suspStructure 1 ∧ ∃ T ∈ Δ.suspStructure.dsRegions, IsOpenDisk T := by
  obtain ⟨h, T, H, Z, h1, -, -, h2⟩ := HyphypRegular.instance_btz Δ hK
  exact ⟨(Example.of_noTachyon (.of_regular h) ⟨K.suspHomeomorph.trans hs2HomeomorphSph2⟩).1, T, h1.mem_dsRegions, h2⟩

/-- **Situation (2), the disc with an extreme BTZ-like point removed**: the suspension of every extreme BTZ-like circle, both signs `b`; the frontier of some de Sitter region contains an extreme BTZ-like point. -/
theorem example_extreme (Δ : K.DevData) (hK : K.HasType (.extremeBTZ b)) :
    Example Δ.suspStructure 1 ∧ ∃ T ∈ Δ.suspStructure.dsRegions, ∃ x ∈ frontier T, Δ.suspStructure.IsExtremeBTZLikeAt x := by
  haveI := K.nonempty
  obtain ⟨h, T, hT, H, -, Z, -, -, -, h1, h2, -⟩ := HyphypRegular.instance_extreme Δ hK
  exact ⟨(Example.of_noTachyon (.of_regular h) ⟨K.suspHomeomorph.trans hs2HomeomorphSph2⟩).1, T, hT, _, h2 ▸ mem_insert _ _, h1⟩

/-- **Situation (3), a Big Bang: the double of every hyperbolic triangle** (l.2232–2233); its hyperbolic region is the whole surface, and there is a singular point. -/
theorem example_hypDouble (t : HypTriangle) : Example t.coneStructure.toHS 2 ∧ t.coneStructure.toHS.hypRegions true = {univ} ∧ t.coneStructure.toHS.sing.Nonempty := by
  obtain ⟨h1, h2, h3, h4, -, -, h5⟩ := HyphypNoTachyon.instance_hypDouble t
  obtain ⟨-, hs, -, -, hp, -, -, -, hu, -⟩ := t.double_thierryBigBang
  exact ⟨.mk' h1 hs hp (fun x hx => absurd hx (sTwo_eq_empty h2.btz ▸ notMem_empty x)) (fun Z hZ => absurd hZ (h3 ▸ notMem_empty Z)) h5, hu, ⟨t.vertex 0, 0, rfl⟩⟩

/-- **Situation (3), a Big Crunch: the antipodal double of every hyperbolic triangle** (`GX.HypTriangle.double_thierryBigCrunch`); its hyperbolic region, a past one, is the whole surface. -/
theorem example_hypDouble_neg (t : HypTriangle) : Example t.coneStructure.toHS.neg 2 ∧ t.coneStructure.toHS.neg.hypRegions false = {univ} := by
  obtain ⟨h1, h2, h3, -, hp, -, h4, -, -, hu, -, hds⟩ := t.double_thierryBigCrunch
  have hP : t.coneStructure.toHS.neg.photonPart = ∅ := eq_empty_iff_forall_notMem.2 fun x hx =>
    hx (Or.inl (Or.inr (by rw [← SingularHSStructure.sUnion_hypRegions, hu, sUnion_singleton]; exact mem_univ x)))
  refine ⟨.mk' (surface_of_sphere h1 h3 h2) h2 hp (fun x hx => ?_) (fun Z ⟨x, hx, _⟩ => ?_) h4, hu⟩
  · have := sTwo_subset_dsPart hx
    rw [hds] at this; exact absurd this (notMem_empty x)
  · have := hx.1
    rw [hP] at this; exact absurd this (notMem_empty x)

/-- **Situation (4), with a tachyon: the double of every de Sitter triangle with time-like sides**, the kite `GX.dsKite` included. `S₂` is not empty; no point of it has trivial holonomy. -/
theorem example_dsDouble (t : DSTriangle) : Example t.dsDoubleStructure 3 ∧ (sTwo t.dsDoubleStructure).Nonempty := by
  obtain ⟨-, -, h0, hP, -, hs, -, -, h1, h2, -, h3⟩ := RegionShapesTachyon.instance_dsDouble t
  obtain ⟨-, -, -, -, -, -, -, h4, -⟩ := t.double_thierryWhiteBlack
  refine ⟨.mk' h1 hs h2 h3 (fun Z ⟨x, hx, _⟩ => ?_) ((whiteBlack_iff_one h1 h2 h3).1 h4), h0⟩
  have h5 : x ∈ t.dsDoubleStructure.photonPart := hx.1
  rw [hP] at h5; exact absurd h5 (notMem_empty x)

/-- **Situation (4): the double of the kite.** -/
theorem example_kite : Example dsKiteDouble 3 ∧ (sTwo dsKiteDouble).Nonempty := example_dsDouble dsKite

/-- **Situation (1) with two tachyons**: the suspension of a space-like circle of degree `2`, positive of record. Its two apices are points of `S₂` in the de Sitter annulus, both of non-trivial holonomy. -/
theorem example_spacelike : ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L) (Δ : K.DevData), K.HasType (.spacelike false 2) ∧
    Example Δ.suspStructure 0 ∧ @BiSusp.north L K.nonempty ≠ @BiSusp.south L K.nonempty ∧
      {@BiSusp.north L K.nonempty, @BiSusp.south L K.nonempty} ⊆ sTwo Δ.suspStructure := by
  obtain ⟨L, _, K, Δ, hK, hS, hp, hh, hne, T, hT, hTs, h⟩ := HyphypTachyon.instance_spacelike
  refine ⟨L, inferInstance, K, Δ, hK, ?_, hne, fun x hx => (hTs hx).2⟩
  haveI := hS.compactSpace
  haveI := hS.connectedSpace
  have hA := hS.isSingularHSSurface
  have hhd := not_highDegree_of_isCausal hS.isCausal
  haveI := hA.1.t2Space
  obtain ⟨Hm, hHm, Cm, am, -, -, dm, nm, -⟩ := h false
  obtain ⟨Hp, hHp, Cp, ap, -, -, dp, -, -⟩ := h true
  have sm := sides_of_isAdjacentAlong hA hhd hT hHm am
  have sp := sides_of_isAdjacentAlong hA hhd hT hHp ap
  have nCm := mem_nonisolatedComponents_of_sides hA hhd am.component sm
  have nCp := mem_nonisolatedComponents_of_sides hA hhd ap.component sp
  have hne' : Cm ≠ Cp := by
    rintro rfl
    obtain ⟨z, hz, hz'⟩ := id nCm
    have hzC : z ∈ Cm := hz' ▸ mem_connectedComponentIn hz
    exact absurd (bdPart_sign_unique hz.1 (sm.sign hzC) (sp.sign hzC)) (by decide)
  have hR : IsOpenAnnulus T := by
    obtain ⟨h1, ⟨ε, hε, h2⟩, h3⟩ := region_conditions hS (noClosedExtLeaf hS hp hh) T hT
    obtain ⟨z, hz, hz'⟩ := id nCm
    refine (RegionShapesTachyon.shape_of_adjacent hA hhd hε hT h1 h2 h3 nCm ⟨z, hz' ▸ mem_connectedComponentIn hz, sm.closure_ds (hz' ▸ mem_connectedComponentIn hz)⟩ am.circle).resolve_right
      (fun h => nm (Or.inl h)) |>.1
  obtain ⟨k1, k2, -, -, -⟩ := regions_of_annulus_two_disks hA hhd hT hR hHm hHp am ap hne' (by rw [dm.2.2]; exact dm.1) (by rw [dp.2.2]; exact dp.1)
  obtain ⟨j1, j2⟩ := hypRegions_of_sign_ne (by decide) k2
  have hC : Circles Δ.suspStructure := fun Z hZ => by
    obtain ⟨c, D, H', hZ'⟩ := component_sides hA hhd hZ
    obtain rfl : D = T := by have := hZ'.mem_ds; rw [k1] at this; exact this
    rcases HyphypNoTachyon.eq_or_eq_of_annulus hA hhd hT hR nCm am nCp sp.closure_ds hne' hZ hZ'.closure_ds with rfl | rfl
    · exact am.circle
    · exact ap.circle
  refine .mk' hS ⟨K.suspHomeomorph.trans hs2HomeomorphSph2⟩ hp hh hC ⟨T, Hm, Hp, k1, j1, j2, hR, dm.1, dp.1, ?_, ?_⟩
  · obtain ⟨z, hz, hz'⟩ := id nCm
    exact ⟨z, am.subset (hz' ▸ mem_connectedComponentIn hz)⟩
  · obtain ⟨z, hz, hz'⟩ := id nCp
    exact ⟨z, ap.subset (hz' ▸ mem_connectedComponentIn hz)⟩

/-- **An instance of `thierry_of_noClosedExtLeaf` with a point of trivial holonomy**: `HS²` with the point `isoBasePt` of `dS²` declared singular (`GX.LeafExtended.hsPt`). All the hypotheses hold, the circles included, and the situation is (1); the hypothesis of `thierry_of_circles` on the holonomies fails at `isoBasePt`. -/
theorem example_trivialHolonomy : IsClosedCausalHSSurface hsPt ∧ hsPt.IsPositiveGlue ∧ (∀ T ∈ hsPt.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn hsPt ε T) ∧
    Circles hsPt ∧ discSituation hsPt 0 ∧ isoBasePt ∈ sTwo hsPt ∧ ¬ HasHolonomyAt hsPt isoBasePt := by
  obtain ⟨h, ⟨h0, h1⟩, -, hds, -, -⟩ := RegionShapesTachyon.instance_hsPt
  obtain ⟨p1, -, p3⟩ := HyphypRegular.parts_declareAt (A := SingularHSStructure.ofHSSurface (HS 2)) rfl isoBasePt
  obtain ⟨e, he, hxe⟩ := (SingularHSStructure.ofHSSurface (HS 2)).exists_chart (x := isoBasePt) (notMem_empty _)
  have hl : hsPt.IsApexLink isoBasePt _ := HypDegreeZero.isApexLink_declareAt he hxe
  have hsing : hsPt.sing = {isoBasePt} := by rw [hsPt, declareAt_sing]; exact empty_union _
  have hee : e isoBasePt = isoBasePt := by rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2.1 he]; rfl
  have hty := hasType_regular (p := e isoBasePt) (by
    rw [hee, HS.region_eq_of_mem isoBasePt_mem]; exact ⟨by decide, by decide⟩)
  haveI := connectedSpace_hs2
  have hS : IsClosedCausalHSSurface hsPt := by
    refine ⟨h.surface, h.compact, inferInstance, fun x hx => ?_, HyphypRegular.declareAt_hs2_no_ccc _⟩
    rw [hsing, mem_singleton_iff] at hx
    subst hx
    rintro ⟨L, _, K, hK, hd⟩
    rw [hl.linkType_eq hK, GammaLinkCircle.hasType_iff.1 hty] at hd
    simp [LinkType.IsHighDegree] at hd
  have hp : hsPt.IsPositiveGlue := fun x hx => by
    rw [hsing, mem_singleton_iff] at hx
    subst hx
    exact ⟨_, inferInstance, _, hl, GammaLinkCircle.isPositiveGlue_regular _⟩
  refine ⟨hS, hp, fun T hT => ?_, fun Z hZ => photonPart_global_hs2.2.2.2.2.2.2 Z (by rw [← p3]; exact hZ), ?_, h1, ?_⟩
  · rw [hds, mem_singleton_iff] at hT; subst hT; exact h.no_closed
  · have hr := SingularHSStructure.hs2_thierryRegular.2.2.2.2.2.2
    have hhy : ∀ c, hsPt.hypRegions c = (SingularHSStructure.ofHSSurface (HS 2)).hypRegions c := fun c => by
      show {U | ∃ x ∈ hsPt.hypPart c, U = connectedComponentIn (hsPt.hypPart c) x} = _
      rw [show hsPt.hypPart c = _ from p1 c]; rfl
    show hsPt.ThierryRegular
    rw [SingularHSStructure.ThierryRegular, hhy, hhy, hds, ← SingularHSStructure.dsRegions_ofHSSurface_hs2]
    exact hr
  · rintro ⟨L, _, K, hK, hne⟩
    exact hne (by rw [hl.linkType_eq hK, GammaLinkCircle.hasType_iff.1 hty])

/-- **The four situations occur**, each on a surface with all the hypotheses of `thierry_printed_of_circles`. -/
theorem every_situation : ∀ i : Fin 4, ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M), Example A i := by
  intro i
  fin_cases i
  · exact ⟨_, _, _, example_hs2⟩
  · obtain ⟨L, _, K, Δ, hK⟩ := HyphypTachyon.exists_btz true
    exact ⟨_, _, _, (example_btz Δ hK).1⟩
  · obtain ⟨t, -⟩ := exists_hypTriangle_pi_div_four
    exact ⟨_, _, _, (example_hypDouble t).1⟩
  · exact ⟨_, _, _, example_kite.1⟩

/-- **In the literal reading of « positive » the conclusion fails without « homeomorphic to the sphere »**: on the completed double `S̄₂` (`GX.HyphypNoTachyon.isPositiveGlue_needed`) all the hypotheses of `thierry_of_circles` hold but `A.IsPositiveGlue`, `A.IsPositive` holds in its place, `S₂ = ∅`, and none of
the four situations holds. Nothing is claimed of the homeomorphism type of `S̄₂`, so nothing on the printed statement, which is for a sphere (for a sphere: `GX.LiteralSphere.literal_reading_fails`); the author does not mean this reading (OQ-179, DEC-388). -/
theorem isPositive_not_enough : ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M),
    IsClosedCausalHSSurface A ∧ A.IsPositive ∧ ¬ A.IsPositiveGlue ∧ sTwo A = ∅ ∧ Circles A ∧ ∀ i, ¬ discSituation A i := by
  obtain ⟨M, _, A, hS, hs, -, hC, hp, hng, -, h⟩ := HyphypNoTachyon.isPositiveGlue_needed
  exact ⟨M, _, A, hS, hp, hng, sTwo_eq_empty hs, hC, h⟩

end Instances

end GX.Thierry
