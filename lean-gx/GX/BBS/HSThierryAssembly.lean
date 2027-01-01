import GX.BBS.HSRegionGraph
import GX.BBS.HSAnnulusFill
import GX.BBS.HSLeafEndsRegular

/-!
# BBS `bbsthm:thierry`, the printed proof as an implication from its three unproved inputs

Target `T-bbs-thierry-assembly` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N62 § 4,
N63 § 1; DEC-318). `papers/bbs/legacy/labeled/colI_v1.tex` l.2175–2195 and its proof l.2214–2229.

**`bbsthm:thierry` is not proved here, and no label is marked.** The theorem of this file is an
implication. Its hypotheses (I1), (I2), (I3) are the paper's own statements
`bbscor:de_sitter_region_homeomorphic`, `bbsprop:hyphyp` and `bbscor:Lclosed`, or consequences of them.
They are not proved here; in the readings of record they are `GX.DSShapesRegular.dsRegions_shapes`,
`GX.HyphypTachyon.hyphypConcl_of_hyps`, `GX.Thierry.leaves_limitSets`, and the theorem is
`GX.Thierry.thierry_printed` (DEC-347, DEC-388). Its case (1) is for the completions `H̄` (l.1941–1942)
and **is not the printed case (1)**, which speaks of the hyperbolic regions themselves (l.2181–2182).

> Let $\Sigma$ be a singular causal positive HS-surface, homeomorphic to the sphere. Then, it admits at
> most one past hyperbolic component, and at most one future hyperbolic component. Moreover, we are in
> one of the following mutually exclusive situations: (l.2176–2177)
>
> There is a unique de Sitter component, which is an annulus connecting one past hyperbolic region
> homeomorphic to the disk to a future hyperbolic region homeomorphic to the disk. (l.2181–2182)
>
> There is no hyperbolic region. The surface $\Sigma$ contains one past BTZ-like singularity and one
> future BTZ-like singularity - these singularities may be extreme or not. (l.2191–2192)
>
> If the future hyperbolic region and the past hyperbolic region is not empty, there must be a de Sitter
> annulus connecting one past hyperbolic component to a future hyperbolic component. By Proposition
> \ref{pro.hyphyp} these hyperbolic components are disks: we are in the causally regular case.
> (l.2215–2217)

Cases (2) and (3) (l.2184–2189) are quoted in `GX.BBS.HSThierryCases`, whose predicates are used.

## The hypotheses

* **(I1)**, l.2036–2038: « Every de Sitter region is homeomorphic to the  annulus, the disk or the
  sphere. Moreover, it contains at most two BTZ-like singularities. If it contains two such
  singularities, it is homeomorphic to the 2-sphere, and if it contains exactly one BTZ-like singularity,
  it is homeomorphic to the disk. » `DSShapesPrinted` is this text. `DSShapes` is what the index formula
  of l.2031 gives: an annulus with no BTZ-like point, a disc with exactly one, or the whole surface with
  exactly two. The text allows a disc or a sphere without BTZ-like point; `dsShapes_of_printed` excludes
  them with (I3).
* **(I2)**, l.2058–2062: `HyphypHolds`, « `H̄` is a disc, or » the conclusion `HyphypConcl` of
  `bbsprop:hyphyp`, for every adjacent pair (DEC-314). `hyphypHolds_iff`: on a closed connected causal
  surface it is « `HyphypHyps` implies `HyphypConcl` » of `GX.BBS.HSHyphypNonPositive`, the proposition
  for that surface; « positive » is not a clause of `HyphypHyps`.
* **(I3)**, l.2047–2052: `DSEnds` is a consequence of `bbscor:Lclosed`, weaker than its text, which is
  about every leaf. A de Sitter region `T` has a leaf. Its `α`-limit set is a past BTZ-like point of `T`,
  or is empty and the leaf accumulates in the past to a photon of the past boundary of `T` or to a past
  extreme BTZ-like point. `DSEnds` keeps: `T` contains a point with a link of type `.btzPast` or has a
  frontier photon in `∂ℍ²₋(Σ)`; and the same with `.btzFuture` and `∂ℍ²₊(Σ)`. An extreme BTZ-like
  point is a photon of its sign (`GX.PhotonSides.extremeBTZ_germ`). The clause for one `T` is
  `GX.LeafEndsRegular.DSEndsAt`. This passage from the text to `DSEnds` is argued, not formalized.
* `CompactOneManifoldInput` (DEC-295): the classification of compact connected 1-manifolds, a cited
  input. It gives `Z ≃ₜ Circle` in `IsAdjacentAlong`, and is used only to apply (I2).

## Main declarations (all proved, 0 `sorry`; names in `GX.ThierryAssembly`)

* **The implication** `thierry_of_inputs`: for a compact connected singular HS-surface no photon of which
  has degree `≥ 4`, (I1)–(I3) and the cited input give `AtMostOneHypRegion` and exactly one `i : Fin 4`
  with `situation A i`. `thierry_of_printed_inputs`: the same on a closed connected causal surface,
  from `DSShapesPrinted` and from (I2) as « `HyphypHyps` implies `HyphypConcl` ».
* **The situations** `situation A`: `0`, `ThierryRegularBar` (case (1) for `H̄`); `1`, `ThierryHoles`;
  `2`, `ThierryBigBang` (cases (2), (3), DEC-293); `3`, `ThierryWhiteBlackOne` (case (4) with exactly one
  past and exactly one future BTZ-like point, extreme or not). `cases_exclusive`: pairwise exclusive,
  without hypothesis, also with the inclusive form of (4).
* **Case (4), OQ-176.** `ThierryWhiteBlackOne.whiteBlack`: exactly one of each gives at least one of each.
  `whiteBlack_iff_one`: under (I1) and (I3) the two forms are equivalent.
* **Case (1).** `regularBar_of_regular`: the printed case (1) implies the one for `H̄`, on a compact
  surface. `regularBar_iff_of_no_cusp`: they are equivalent if no point is cuspidal.
* **The steps.** `thierryRegularBar_of_two_circles` (l.2215–2217), `isHoleRegion_of_subsingleton`
  (l.2221), `thierryWhiteBlackOne_of_no_hyp` (l.2226–2228).
* **A class with (I3) proved.** `dsEnds_of_no_sing`: no singular point in the closure of a de Sitter
  region, no closed causal curve. `thierry_of_timelike_sing`: if every singular point is in `ℍ²(Σ)`, (I2)
  and « annulus, disc or sphere » give the printed case (1) or case (3), and not both.
  Instances: `timelike_sing_instances`.
* **Instances.** `Inputs A`: closed connected causal, (I1) in both forms, (I2), (I3). `inputs_hs2` (`HS²`,
  situation `0`), `inputs_btz` and `inputs_extreme` (the suspensions of every BTZ-like and of every extreme
  BTZ-like circle, situation `1`), `inputs_hypDouble` (the double of every hyperbolic triangle, `2`),
  `inputs_kite` (the double of the kite, `3`). `every_situation_realised`: the four, on spheres.
* **(I2) and « positive »** `exists_isPositive_no_situation`, `dsEnds_of_conclusionFails`: see SCOPE (c).

## Hypothesis checklist

| BBS | here |
|---|---|
| « homeomorphic to the sphere » (l.2176) | ⚠ weakened: `CompactSpace M`, `ConnectedSpace M` |
| « singular HS-surface » | ✓ `IsSingularHSSurface M A` |
| « causal » (`bbsdef:Hcausal`, l.1116) | ⚠ weakened: no photon of degree `≥ 4`; the clause on closed causal curves is not used in `thierry_of_inputs` (the paper uses it for (I3), l.2044). `thierry_of_printed_inputs` carries `A.IsCausal` |
| « positive » | ✗ not a hypothesis; it enters only through (I2): SCOPE (c) |
| (I1), (I2), (I3) | ✗ **added** here: the paper's own statements, proved elsewhere in the readings of record (DEC-347, DEC-388) |
| classification of compact 1-manifolds | ✗ **added**: named cited input (DEC-295) |
| « at most one past […] at most one future hyperbolic component » | ✓ `AtMostOneHypRegion` |
| « one of the following mutually exclusive situations » | ✓ `∃! i, situation A i` |
| (1) « hyperbolic region homeomorphic to the disk » | ✗ **not the printed form**: `IsOpenDisk H̄`, not `IsOpenDisk H` (DEC-318 (b)) |
| (1) « connecting » | ⚠ reading of `ThierryRegular`: the closures meet |
| (2), (3) | ⚠ readings of DEC-293 |
| (4) « one past […] and one future » | ✓ both forms (OQ-176; of record, exactly one of each, DEC-388 (f)) |

## SCOPE (disclosed)

* **(a)** What separates this file from `bbsthm:thierry`: (I1)–(I3), the cited input, and in case (1) the
  passage from `H̄` to `H`. L.2217 makes that passage without argument. `H̄ ≠ H` needs a cuspidal point
  in `closure H`; whether that occurs in case (1) is not decided here. For `Σ` closed,
  connected, causal and `IsPositiveGlue`, every point over `dS²` of degree `2` of which has a link of non-trivial holonomy, and whose
  components of the non-isolated photons are circles, the situations hold with the discs `H` themselves (`GX.Thierry.thierry_of_circles`).
* **(b)** `thierry_of_inputs` concludes the stronger form, which is the one of record (OQ-176, DEC-388 (f)).
* **(c) OQ-179 is not used here** (it is answered since, DEC-388). « Positive » is used only to have (I2). In the convention of record,
  `IsPositiveGlue`, (I2) is what `bbsprop:hyphyp` asserts of a closed connected causal positive surface.
  In the literal reading, `IsPositive`, the hypotheses of `bbsprop:hyphyp` do not give (I2):
  `exists_isPositive_no_situation` is a closed connected causal surface, `IsPositive` and not
  `IsPositiveGlue`, where (I2) fails and none of the four situations holds. It is the surface of
  `GX.HyphypNonPositive.exists_conclusionFails_one`. That it is not a sphere is not proved here, so
  nothing is claimed about `bbsthm:thierry` in that reading. (I3) holds on it: each of its de Sitter
  regions is adjacent to a hyperbolic region of each sign (`dsEnds_of_conclusionFails`). (I1)
  holds on it too (`GX.RegionShapes.dsShapes_of_assembled`, `GX.BBS.HSRegionShapes`): of the three inputs only (I2) fails.
* **(d)** Which inputs are theorems, and where. (I3): `dsEnds_of_no_sing`,
  `dsEnds_of_conclusionFails` for the surface of (c), and `GX.LeafEndsNoTachyon.dsEnds` when every singular
  point in a de Sitter region is BTZ-like and no such region contains a closed causal curve, and `GX.LeafEndsGeneral.dsEnds` on
  a compact surface when every singular point in a de Sitter region is BTZ-like or over `dS²` of degree `2`, no such region
  contains a closed causal curve, and each contains, for one of the two foliations, no closed leaf continued through its
  points of degree `2` (`GX.LeafExtended.HasClosedExtLeafIn`). (I1): the first sentence
  of l.2036 is a theorem on the instances, and, on a compact surface no photon of which has degree `≥ 4`, for a
  region without singular point and without closed causal curve whose closure meets a component `Z ≃ₜ Circle` of
  the non-isolated photons (`GX.RegionAnnulus.regionOver_of_adjacent`); all of `DSShapes`, given the cited input, on a
  compact surface no photon of which has degree `≥ 4`, when every singular point in a de Sitter region is BTZ-like and no
  such region contains a closed causal curve (`GX.RegionShapes.dsShapes`), or, the surface being moreover connected, when every singular point in a de Sitter region is BTZ-like or
  over `dS²` of degree `2` and each such region contains no closed causal curve and, for one of the two foliations, no closed leaf continued through its
  points of degree `2` (`GX.RegionShapesTachyon.dsShapes`); where every singular point is in `ℍ²(Σ)`,
  `thierry_of_timelike_sing` needs no more of (I1) than that sentence. (I2): on the
  instances; where no de Sitter region is adjacent to a hyperbolic one; and, on a compact surface without closed causal curve, no
  photon of which has degree `≥ 4`, when every singular point in `dS²(Σ)` is BTZ-like, the cone angles are `≤ 2π` and no component of
  the non-isolated photons has a singular point (`GX.HyphypRegular.hyphypHolds_of_regular_circles`), or when every singular point in
  `dS²(Σ)` is BTZ-like and the surface is `IsPositiveGlue` (`GX.HyphypNoTachyon.hyphypHolds_of_isPositiveGlue`); and, tachyons allowed,
  on a closed connected causal singular HS-surface, `IsPositiveGlue`, every point over `dS²` of degree `2` of which has a link of non-trivial
  holonomy (`GX.HyphypTachyon.hyphypHolds`).
* **(e)** The instances do not include `CompactOneManifoldInput`, which is proved in
  `GX.CompactOneManifold.compactOneManifoldInput`; their situation is proved without it.
* **(f)** « The closure of each de Sitter component is a closed disk » (l.2221) is not proved; what is
  used is `IsHoleRegion`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; the strict
`GX.BBS.HSRegionGraph`, `GX.BBS.HSAnnulusFill`, `GX.BBS.HSLeafEndsRegular`; lean-causal only through them
(DEC-33).
-/

noncomputable section

open Set Filter Topology GX

namespace GX.ThierryAssembly

open GX.HyphypNonPositive GX.PosposBothAssembly GX.PosposBothComplete GX.EndsFrontier
  GX.RegionFrontier GX.PhotonSides
  GX.AnnulusSides GX.RegionGraph GX.HSAnnulusFill GX.LeafEndsRegular

universe u

section Predicates

variable {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M)

/-! ## 1. The three inputs -/

/-- **(I1), the form given by the index formula** (l.2031–2038), not the text of the corollary
(`DSShapesPrinted`): every de Sitter region is an open annulus without BTZ-like point, an open disc with
exactly one, or the whole surface with exactly two. -/
def DSShapes : Prop :=
  ∀ T ∈ A.dsRegions,
    (IsOpenAnnulus T ∧ ∀ x ∈ T, ¬ A.IsBTZLikeAt x) ∨
    (IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x) ∨
    (T = univ ∧ {x | x ∈ T ∧ A.IsBTZLikeAt x}.encard = 2)

/-- **(I1), the text of `bbscor:de_sitter_region_homeomorphic`** (l.2036–2038), sentence by sentence:
annulus, disc or sphere; at most two BTZ-like points; if two, a sphere; if exactly one, a disc. -/
def DSShapesPrinted : Prop :=
  ∀ T ∈ A.dsRegions,
    (IsOpenAnnulus T ∨ IsOpenDisk T ∨ Nonempty (T ≃ₜ Sph2)) ∧
    {x | x ∈ T ∧ A.IsBTZLikeAt x}.encard ≤ 2 ∧
    ({x | x ∈ T ∧ A.IsBTZLikeAt x}.encard = 2 → Nonempty (T ≃ₜ Sph2)) ∧
    ({x | x ∈ T ∧ A.IsBTZLikeAt x}.encard = 1 → IsOpenDisk T)

/-- **(I2), `bbsprop:hyphyp`** (l.2058–2062) on `A`: for a de Sitter region `T` adjacent to a hyperbolic
region `H` along a circle of photons `C` (DEC-314), `H̄` is an open disc, or `T` is a disc with exactly one
BTZ-like point, or `frontier T` is the disjoint union of `C` and one extreme BTZ-like point. -/
def HyphypHolds : Prop :=
  ∀ T ∈ A.dsRegions, ∀ b : Bool, ∀ H ∈ A.hypRegions b, ∀ C : Set M, IsAdjacentAlong A T H C →
    IsOpenDisk (hypCompletion A H) ∨ HyphypConcl A T C

/-- **(I3), what `bbscor:Lclosed` gives** (l.2047–2052), not its text: every de Sitter region `T` has a
past end, a point with a link of type `.btzPast` in `T` or a frontier photon in `∂ℍ²₋(Σ)`, and a future
end, a point with a link of type `.btzFuture` in `T` or a frontier photon in `∂ℍ²₊(Σ)`. -/
def DSEnds : Prop := ∀ T ∈ A.dsRegions, DSEndsAt A T

/-! ## 2. The conclusion -/

/-- **Case (1) for the completions `H̄`** (DEC-318 (b)). This is not the printed case (1) (l.2181–2182):
`GX.SingularHSStructure.ThierryRegular`, with `IsOpenDisk H̄` in place of `IsOpenDisk H`. -/
def ThierryRegularBar : Prop :=
  ∃ U Vm Vp : Set M, A.dsRegions = {U} ∧ A.hypRegions false = {Vm} ∧
    A.hypRegions true = {Vp} ∧ IsOpenAnnulus U ∧ IsOpenDisk (hypCompletion A Vm) ∧
    IsOpenDisk (hypCompletion A Vp) ∧
    (closure U ∩ closure Vm).Nonempty ∧ (closure U ∩ closure Vp).Nonempty

/-- **Case (4), exactly one of each** (l.2191–2192): no hyperbolic region, exactly one past and exactly
one future BTZ-like point, extreme or not. The inclusive form is
`GX.SingularHSStructure.ThierryWhiteBlack` (OQ-176). -/
def ThierryWhiteBlackOne : Prop :=
  A.hypRegions true = ∅ ∧ A.hypRegions false = ∅ ∧ (∃! x, A.IsPastBTZLikeAt x) ∧
    ∃! y, A.IsFutureBTZLikeAt y

/-- **The four situations** of l.2179–2195, `0` to `3` for the printed (1) to (4); `0` is for `H̄`. -/
def situation : Fin 4 → Prop :=
  ![ThierryRegularBar A, A.ThierryHoles, A.ThierryBigBang, ThierryWhiteBlackOne A]

end Predicates

section Lemmas

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M} {T H Z Z' : Set M}

/-- Exactly one of each gives at least one of each. -/
theorem ThierryWhiteBlackOne.whiteBlack (h : ThierryWhiteBlackOne A) : A.ThierryWhiteBlack :=
  ⟨h.1, h.2.1, h.2.2.1.exists, h.2.2.2.exists⟩

/-- **The four cases are pairwise exclusive** (l.2177), with case (1) for `H̄` and case (4) in its
inclusive form; for every singular HS-structure. -/
theorem cases_exclusive :
    ¬ (ThierryRegularBar A ∧ A.ThierryHoles) ∧ ¬ (ThierryRegularBar A ∧ A.ThierryBigBang) ∧
      ¬ (ThierryRegularBar A ∧ A.ThierryWhiteBlack) ∧ ¬ (A.ThierryHoles ∧ A.ThierryBigBang) ∧
      ¬ (A.ThierryHoles ∧ A.ThierryWhiteBlack) ∧ ¬ (A.ThierryBigBang ∧ A.ThierryWhiteBlack) := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := SingularHSStructure.thierry_cases_pairwise_exclusive (A := A)
  refine ⟨?_, ?_, ?_, h4, h5, h6⟩
  · rintro ⟨⟨U, Vm, Vp, -, hm, hp, -⟩, hh, -⟩
    rcases hh with ⟨h, -⟩ | ⟨h, -⟩
    · exact singleton_ne_empty Vp (hp.symm.trans h)
    · exact singleton_ne_empty Vm (hm.symm.trans h)
  · rintro ⟨⟨U, -, -, hU, -⟩, b, hds, -⟩
    exact singleton_ne_empty U (hU.symm.trans hds)
  · rintro ⟨⟨U, Vm, Vp, -, -, hp, -⟩, ht, -⟩
    exact singleton_ne_empty Vp (hp.symm.trans ht)

/-- At most one of the four situations holds. -/
theorem situation_unique {i j : Fin 4} (hi : situation A i) (hj : situation A j) : i = j := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cases_exclusive (A := A)
  have w := fun h : ThierryWhiteBlackOne A => h.whiteBlack
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h1 ⟨hi, hj⟩).elim
    | exact (h1 ⟨hj, hi⟩).elim
    | exact (h2 ⟨hi, hj⟩).elim
    | exact (h2 ⟨hj, hi⟩).elim
    | exact (h3 ⟨hi, w hj⟩).elim
    | exact (h3 ⟨hj, w hi⟩).elim
    | exact (h4 ⟨hi, hj⟩).elim
    | exact (h4 ⟨hj, hi⟩).elim
    | exact (h5 ⟨hi, w hj⟩).elim
    | exact (h5 ⟨hj, w hi⟩).elim
    | exact (h6 ⟨hi, w hj⟩).elim
    | exact (h6 ⟨hj, w hi⟩).elim

/-! ## 3. Points and photons -/

/-- A BTZ-like point is in `dS²(Σ)`. -/
theorem mem_dsPart_of_isBTZLikeAt (h : A.IsBTZLikeAt x) : x ∈ A.dsPart := by
  obtain ⟨L, _, C, hC, h⟩ := h
  refine Or.inr ⟨L, inferInstance, C, hC, HS.mem_piece_iff_region.2 ?_⟩
  rcases h with ⟨θ, -, E, D, f, -, hT⟩ | ⟨θ, -, E, D, f, -, hT⟩ <;> exact hT.1

/-- An extreme BTZ-like point is a photon. -/
theorem mem_photonPart_of_isExtremeBTZLikeAt (h : A.IsExtremeBTZLikeAt x) : x ∈ A.photonPart := by
  obtain ⟨L, _, C, hC, b, hb⟩ := h
  exact (extremeBTZ_germ hC hb).1

/-- An extreme BTZ-like point is isolated in the photons. -/
theorem isIsolatedPt_of_isExtremeBTZLikeAt (h : A.IsExtremeBTZLikeAt x) :
    IsIsolatedPt A.photonPart x := by
  obtain ⟨L, _, C, hC, b, hb⟩ := h
  exact hC.photon_isolated_of_cuspExtreme ⟨b, Or.inr rfl⟩ hb

/-- No point is both past and future BTZ-like: all its links at `p̄` have one type. -/
theorem not_past_and_future (h : A.IsPastBTZLikeAt x) (h' : A.IsFutureBTZLikeAt x) : False := by
  obtain ⟨L, _, C, hC, h⟩ := h
  obtain ⟨L', _, C', hC', h'⟩ := h'
  have e := hC.linkType_eq hC'
  simp only [GammaLinkCircle.hasType_iff] at h h'
  rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h'] at e <;> simp at e

/-- A past or future BTZ-like point, extreme or not, is BTZ-like or extreme BTZ-like. -/
theorem isBTZLikeAt_or_extreme (h : A.IsPastBTZLikeAt x ∨ A.IsFutureBTZLikeAt x) :
    A.IsBTZLikeAt x ∨ A.IsExtremeBTZLikeAt x := by
  rcases h with ⟨L, _, C, hC, h | h⟩ | ⟨L, _, C, hC, h | h⟩
  · exact Or.inl ⟨L, inferInstance, C, hC, Or.inl h⟩
  · exact Or.inr ⟨L, inferInstance, C, hC, _, h⟩
  · exact Or.inl ⟨L, inferInstance, C, hC, Or.inr h⟩
  · exact Or.inr ⟨L, inferInstance, C, hC, _, h⟩

/-- A BTZ-like point is past or future. -/
theorem past_or_future (h : A.IsBTZLikeAt x) : A.IsPastBTZLikeAt x ∨ A.IsFutureBTZLikeAt x := by
  obtain ⟨L, _, C, hC, h | h⟩ := h
  · exact Or.inl ⟨L, inferInstance, C, hC, Or.inl h⟩
  · exact Or.inr ⟨L, inferInstance, C, hC, Or.inl h⟩

/-- **The component of the photons through a photon `x` in the closure of a de Sitter region**: all its
photons have one sign `b`, and it is `{x}` with `x` extreme BTZ-like, of type `.extremeBTZ b`, or a
component of the non-isolated photons. -/
theorem component_cases (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hx : x ∈ A.photonPart) (hxT : x ∈ closure T) :
    ∃ b, connectedComponentIn A.photonPart x ⊆ bdPart A b ∧
      ((connectedComponentIn A.photonPart x = {x} ∧ A.IsExtremeBTZLikeAt x ∧
          (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
            A.IsApexLink x C ∧ C.HasType (.extremeBTZ b))) ∨
        connectedComponentIn A.photonPart x ∈ nonisolatedComponents A.photonPart) := by
  haveI := hA.1.t2Space
  have hxx := mem_connectedComponentIn hx
  by_cases hiso : IsIsolatedPt A.photonPart x
  · have he := component_eq_singleton_of_isolated hxx hiso
    obtain ⟨hs, b, hb, h⟩ := isolated_photon_sides hA hx (not_highDegree_of_photon hhd hx) hiso
    obtain ⟨L, _, C, hC⟩ := hA.hasApexLinks x hs
    rcases h with ⟨-, H', hH', hP⟩ | ⟨hty, -⟩
    · exact absurd (hP.ds_unique T hT hxT) (ds_ne_hyp hT hH')
    · exact ⟨b, by rw [he]; exact singleton_subset_iff.2 hb, Or.inl ⟨he,
        ⟨L, inferInstance, C, hC, b, hty L C hC⟩, L, inferInstance, C, hC, hty L C hC⟩⟩
  · have hsub : connectedComponentIn A.photonPart x ⊆ A.photonPart \ isolatedPts A.photonPart := by
      refine fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hi => hiso ?_⟩
      have he := component_eq_singleton_of_isolated hy hi.2
      have hxy : x = y := by rw [he] at hxx; exact hxx
      rw [hxy]; exact hi.2
    have hN : connectedComponentIn A.photonPart x ∈ nonisolatedComponents A.photonPart :=
      ⟨x, hsub hxx, subset_antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxx hsub)
        (connectedComponentIn_mono x sdiff_subset)⟩
    obtain ⟨b, _, _, h⟩ := component_sides hA hhd hN
    exact ⟨b, h.sign, Or.inr hN⟩

/-- A component of the non-isolated photons that touches a de Sitter region `T`: `T` is its de Sitter
side. -/
theorem sides_of_meets (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hm : (Z ∩ closure T).Nonempty) :
    ∃ b H, Sides A Z b T H := by
  obtain ⟨b, D, H, h⟩ := component_sides hA hhd hZ
  obtain rfl := h.ds_unique T hT hm
  exact ⟨b, H, h⟩

end Lemmas

section Main

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {x : M} {T H Z Z' : Set M}

/-- **The two sides of a component `Z` of the non-isolated photons are adjacent along `Z`** in the sense of
DEC-314 (a). `CompactOneManifoldInput` is used here, for `Z ≃ₜ Circle`, and nowhere else. -/
theorem isAdjacentAlong_of_sides [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hI : CompactOneManifoldInput.{u}) (hZ : Z ∈ nonisolatedComponents A.photonPart) {b : Bool}
    (h : Sides A Z b T H) : IsAdjacentAlong A T H Z := by
  haveI := hA.1.t2Space
  exact ⟨component_of_mem_nonisolatedComponents hZ,
    ((hA.photonPart_global hhd hI).2.2.2.2.2.2 Z hZ).2.2,
    subset_inter h.closure_ds h.closure_hyp⟩

/-- **(I2) at one end of a de Sitter annulus with a circle of photons at the other**: `T` adjacent
to `H` along `Z`, with another component `Z'` of the non-isolated photons in its closure. Both
alternatives of `HyphypConcl` are excluded, so `H̄` is an open disc. -/
theorem completion_isOpenDisk (h2 : HyphypHolds A) (hA : IsSingularHSSurface M A)
    (hT : T ∈ A.dsRegions) (hR : IsOpenAnnulus T) {b : Bool} (hH : H ∈ A.hypRegions b)
    (hadj : IsAdjacentAlong A T H Z) (hZ' : Z' ∈ nonisolatedComponents A.photonPart)
    (hne : Z ≠ Z') (hZT : Z' ⊆ closure T) : IsOpenDisk (hypCompletion A H) := by
  haveI := hA.1.t2Space
  rcases h2 T hT b H hH Z hadj with h | ⟨hD, -⟩ | ⟨x, -, hx, hf⟩
  · exact h
  · exact absurd hD (not_isOpenDisk_of_isOpenAnnulus hR)
  · exfalso
    obtain ⟨z, hz, hZz⟩ := id hZ'
    have hzZ : z ∈ Z' := by rw [hZz]; exact mem_connectedComponentIn hz
    have hzf : z ∈ frontier T := IsRegion.subset_frontier hA (Or.inl hT)
      (singleton_subset_iff.2 hz.1) (singleton_subset_iff.2 (hZT hzZ)) rfl
    rw [hf] at hzf
    rcases hzf with rfl | hzf
    · exact hz.2 ⟨hz.1, isIsolatedPt_of_isExtremeBTZLikeAt hx⟩
    · obtain ⟨y, -, hy⟩ := hadj.component
      obtain ⟨y', -, hy'⟩ := component_of_mem_nonisolatedComponents hZ'
      refine hne ?_
      rw [hy] at hzf ⊢
      rw [hy'] at hzZ ⊢
      exact (connectedComponentIn_eq hzf).trans (connectedComponentIn_eq hzZ).symm

/-- **Case (1), for `H̄`** (l.2215–2217), under (I1)–(I3) and the cited input: if two components of the
non-isolated photons meet the closure of one de Sitter region. -/
theorem thierryRegularBar_of_two_circles [CompactSpace M] [ConnectedSpace M]
    (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hI : CompactOneManifoldInput.{u}) (h1 : DSShapes A) (h2 : HyphypHolds A) (h3 : DSEnds A)
    (hT : T ∈ A.dsRegions) (hZ : Z ∈ nonisolatedComponents A.photonPart)
    (hZ' : Z' ∈ nonisolatedComponents A.photonPart) (hne : Z ≠ Z')
    (hm : (Z ∩ closure T).Nonempty) (hm' : (Z' ∩ closure T).Nonempty) :
    ThierryRegularBar A := by
  haveI := hA.1.t2Space
  obtain ⟨b, H, hS⟩ := sides_of_meets hA hhd hT hZ hm
  obtain ⟨b', H', hS'⟩ := sides_of_meets hA hhd hT hZ' hm'
  have hadj := isAdjacentAlong_of_sides hA hhd hI hZ hS
  have hadj' := isAdjacentAlong_of_sides hA hhd hI hZ' hS'
  obtain ⟨hR, hno⟩ : IsOpenAnnulus T ∧ ∀ x ∈ T, ¬ A.IsBTZLikeAt x := by
    rcases h1 T hT with h | ⟨hD, -⟩ | ⟨hu, -⟩
    · exact h
    · exact absurd (subsingleton_of_isOpenDisk hA (Or.inl hT) hD ⟨hZ, hm⟩ ⟨hZ', hm'⟩) hne
    · obtain ⟨z, hz, -⟩ := hm
      exact absurd (hu ▸ mem_univ z : z ∈ T)
        (notMem_region_of_photon (hadj.subset_photonPart hz) (Or.inl hT))
  have hD := completion_isOpenDisk h2 hA hT hR hS.mem_hyp hadj hZ' hne hS'.closure_ds
  have hD' := completion_isOpenDisk h2 hA hT hR hS'.mem_hyp hadj' hZ hne.symm hS.closure_ds
  obtain ⟨k1, k2, -, hf, -⟩ := regions_of_annulus_two_disks hA hhd hT hR hS.mem_hyp hS'.mem_hyp
    hadj hadj' hne hD hD'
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
    · refine key _ (hp.resolve_left ?_)
      rintro ⟨y, hy, L, _, C, hC, h⟩
      exact hno y hy ⟨L, inferInstance, C, hC, Or.inl h⟩
    · refine key _ (hq.resolve_left ?_)
      rintro ⟨y, hy, L, _, C, hC, h⟩
      exact hno y hy ⟨L, inferInstance, C, hC, Or.inr h⟩
  have hbb : b ≠ b' := by
    rintro rfl
    have := hsign (!b)
    cases b <;> simp at this
  obtain ⟨j1, j2⟩ := hypRegions_of_sign_ne hbb k2
  have c1 : (closure T ∩ closure H).Nonempty := by
    obtain ⟨z, hz, -⟩ := hm; exact ⟨z, hadj.subset hz⟩
  have c2 : (closure T ∩ closure H').Nonempty := by
    obtain ⟨z, hz, -⟩ := hm'; exact ⟨z, hadj'.subset hz⟩
  cases b <;> cases b'
  · exact absurd rfl hbb
  · exact ⟨T, H, H', k1, j1, j2, hR, hD, hD', c1, c2⟩
  · exact ⟨T, H', H, k1, j2, j1, hR, hD', hD, c2, c1⟩
  · exact absurd rfl hbb

/-- **The regions of case (2)** (l.2221), under (I1): a de Sitter region other than the whole surface,
whose closure meets at most one component of the non-isolated photons, is a disc with exactly one
BTZ-like point or a disc without one extreme BTZ-like point. -/
theorem isHoleRegion_of_subsingleton [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (h1 : DSShapes A)
    (hT : T ∈ A.dsRegions) (hu : T ≠ univ)
    (hs : {Z ∈ nonisolatedComponents A.photonPart | (Z ∩ closure T).Nonempty}.Subsingleton) :
    A.IsHoleRegion T := by
  rcases h1 T hT with ⟨hR, -⟩ | h | ⟨h, -⟩
  · refine isHoleRegion_of_annulus hA hT hR isClosed_closure.isCompact ?_
    obtain ⟨x, hx, y, hy, -, hd, hf⟩ := annulus_frontier hA hhd (Or.inl hT) hR
    have hxc := mem_connectedComponentIn hx
    have hyc := mem_connectedComponentIn hy
    have hxT : x ∈ closure T := frontier_subset_closure (hf ▸ Or.inl hxc)
    have hyT : y ∈ closure T := frontier_subset_closure (hf ▸ Or.inr hyc)
    obtain ⟨-, -, ⟨-, h, -⟩ | h⟩ := component_cases hA hhd hT hx hxT
    · exact ⟨x, hxT, h⟩
    obtain ⟨-, -, ⟨-, h', -⟩ | h'⟩ := component_cases hA hhd hT hy hyT
    · exact ⟨y, hyT, h'⟩
    have he := hs ⟨h, x, hxc, hxT⟩ ⟨h', y, hyc, hyT⟩
    exact absurd (he ▸ hxc) (Set.disjoint_left.1 hd hxc)
  · exact Or.inl h
  · exact absurd h hu

/-- Counting: if the past and future BTZ-like points are among `p`, `q` and there is one of each, there
is exactly one of each. -/
theorem existsUnique_past_future {p q : M}
    (hS : ∀ z, A.IsPastBTZLikeAt z ∨ A.IsFutureBTZLikeAt z → z = p ∨ z = q)
    (hp : ∃ x, A.IsPastBTZLikeAt x) (hf : ∃ y, A.IsFutureBTZLikeAt y) :
    (∃! x, A.IsPastBTZLikeAt x) ∧ ∃! y, A.IsFutureBTZLikeAt y := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hf
  refine ⟨⟨x, hx, fun z hz => ?_⟩, y, hy, fun z hz => ?_⟩
  · by_contra hne
    have h1 : y ≠ z := fun h => not_past_and_future hz (h ▸ hy)
    have h2 : y ≠ x := fun h => not_past_and_future hx (h ▸ hy)
    rcases hS z (Or.inl hz) with a | a <;> rcases hS x (Or.inl hx) with b | b <;>
      rcases hS y (Or.inr hy) with c | c <;> simp_all
  · by_contra hne
    have h1 : z ≠ x := fun h => not_past_and_future hx (h ▸ hz)
    have h2 : y ≠ x := fun h => not_past_and_future hx (h ▸ hy)
    rcases hS z (Or.inr hz) with a | a <;> rcases hS x (Or.inl hx) with b | b <;>
      rcases hS y (Or.inr hy) with c | c <;> simp_all

/-- **Case (4), with exactly one of each** (l.2191–2192, l.2226–2228), under (I1) and (I3): on a compact
connected singular HS-surface without hyperbolic region, no photon of which has degree `≥ 4`. -/
theorem thierryWhiteBlackOne_of_no_hyp [CompactSpace M] [ConnectedSpace M]
    (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h1 : DSShapes A) (h3 : DSEnds A) (hhyp : ∀ b, A.hypRegions b = ∅) :
    ThierryWhiteBlackOne A := by
  haveI := hA.1.t2Space
  obtain ⟨D, hds⟩ := dsRegions_eq_singleton_of_hypRegions_eq_empty hA hhd hhyp
  have hD : D ∈ A.dsRegions := by rw [hds]; rfl
  have hDs : A.dsPart = D := by
    rw [← SingularHSStructure.sUnion_dsRegions, hds, sUnion_singleton]
  -- every frontier photon is an extreme BTZ-like point, a component by itself
  have hfr : ∀ z ∈ frontier D, connectedComponentIn A.photonPart z = {z} ∧
      ∀ b, z ∈ bdPart A b → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        A.IsApexLink z C ∧ C.HasType (.extremeBTZ b) := by
    intro z hz
    have hzP := IsRegion.frontier_subset hA (Or.inl hD) hz
    obtain ⟨b, hb, ⟨h, -, hl⟩ | h⟩ := component_cases hA hhd hD hzP (frontier_subset_closure hz)
    · refine ⟨h, fun b' hb' => ?_⟩
      rw [bdPart_sign_unique hzP hb' (hb (mem_connectedComponentIn hzP))]
      exact hl
    · obtain ⟨b, _, H, hS⟩ := component_sides hA hhd h
      have := hS.mem_hyp
      rw [hhyp b] at this
      exact absurd this (notMem_empty H)
  -- the BTZ-like points are in `D`, the extreme ones in its frontier
  have hS : ∀ z, A.IsPastBTZLikeAt z ∨ A.IsFutureBTZLikeAt z →
      (z ∈ D ∧ A.IsBTZLikeAt z) ∨ z ∈ frontier D := by
    intro z hz
    rcases isBTZLikeAt_or_extreme hz with h | h
    · exact Or.inl ⟨hDs ▸ mem_dsPart_of_isBTZLikeAt h, h⟩
    · have hzP := mem_photonPart_of_isExtremeBTZLikeAt h
      obtain ⟨L, _, C, hC, b, hb⟩ := h
      obtain ⟨-, D', hD', hP⟩ := extremeBTZ_puncturedIn hC hb
      rw [hds, mem_singleton_iff] at hD'
      subst hD'
      exact Or.inr (IsRegion.subset_frontier hA (Or.inl hD) (singleton_subset_iff.2 hzP)
        (singleton_subset_iff.2 hP.mem_closure) rfl)
  have hpast : ∃ x, A.IsPastBTZLikeAt x := by
    rcases (h3 D hD).1 with ⟨y, -, L, _, C, hC, h⟩ | ⟨z, hz, hb⟩
    · exact ⟨y, L, inferInstance, C, hC, Or.inl h⟩
    · obtain ⟨L, _, C, hC, h⟩ := (hfr z hz).2 _ hb
      exact ⟨z, L, inferInstance, C, hC, Or.inr h⟩
  have hfut : ∃ x, A.IsFutureBTZLikeAt x := by
    rcases (h3 D hD).2 with ⟨y, -, L, _, C, hC, h⟩ | ⟨z, hz, hb⟩
    · exact ⟨y, L, inferInstance, C, hC, Or.inl h⟩
    · obtain ⟨L, _, C, hC, h⟩ := (hfr z hz).2 _ hb
      exact ⟨z, L, inferInstance, C, hC, Or.inr h⟩
  -- there are at most two of them
  obtain ⟨p, q, hpq⟩ : ∃ p q, ∀ z, A.IsPastBTZLikeAt z ∨ A.IsFutureBTZLikeAt z →
      z = p ∨ z = q := by
    have hin : ∀ {w z}, z ∈ frontier D → z ∈ connectedComponentIn A.photonPart w → z = w := by
      intro w z hz hzw
      have hw : w ∈ connectedComponentIn A.photonPart z := by
        rw [← connectedComponentIn_eq hzw]
        exact mem_connectedComponentIn (by
          by_contra hw; rw [connectedComponentIn_eq_empty hw] at hzw; exact hzw)
      rw [(hfr z hz).1] at hw
      exact hw.symm
    rcases h1 D hD with ⟨hR, hno⟩ | ⟨hdisk, p, -, hp⟩ | ⟨hu, h2⟩
    · obtain ⟨x, -, y, -, -, -, hf⟩ := annulus_frontier hA hhd (Or.inl hD) hR
      refine ⟨x, y, fun z hz => ?_⟩
      rcases hS z hz with ⟨h, h'⟩ | h
      · exact absurd h' (hno z h)
      · rcases (hf ▸ h : z ∈ _ ∪ _) with h' | h'
        · exact Or.inl (hin h h')
        · exact Or.inr (hin h h')
    · obtain ⟨-, x, -, -, hsub⟩ := IsRegion.disk hA (Or.inl hD) hdisk
      refine ⟨p, x, fun z hz => ?_⟩
      rcases hS z hz with h | h
      · exact Or.inl (hp z h)
      · exact Or.inr (hin h (hsub h))
    · obtain ⟨p, q, -, he⟩ := encard_eq_two.1 h2
      refine ⟨p, q, fun z hz => ?_⟩
      rcases hS z hz with h | h
      · have : z ∈ ({p, q} : Set M) := he ▸ h
        exact this
      · rw [hu, frontier_univ] at h
        exact absurd h (notMem_empty z)
  exact ⟨hhyp true, hhyp false, existsUnique_past_future hpq hpast hfut⟩

/-- **An implication towards `bbsthm:thierry` (l.2175–2195), not that theorem.** The hypotheses `h1` (I1),
`h2` (I2), `h3` (I3) are the paper's own statements (l.2036–2038, l.2058–2062, and a consequence of
l.2047–2052), **not proved here** (DEC-318); `hI` is the cited classification of compact
1-manifolds (DEC-295). Situation `0` is for the completions `H̄`, **not the printed case (1)**.

On a compact connected singular HS-surface no photon of which has degree `≥ 4`, they give: at most one
hyperbolic region of each sign, and exactly one of the four situations. In situation `3` there are exactly
one past and exactly one future BTZ-like point, extreme or not. -/
theorem thierry_of_inputs [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hI : CompactOneManifoldInput.{u}) (h1 : DSShapes A) (h2 : HyphypHolds A) (h3 : DSEnds A) :
    A.AtMostOneHypRegion ∧ ∃! i, situation A i := by
  suffices h : A.AtMostOneHypRegion ∧ ∃ i, situation A i by
    obtain ⟨h, i, hi⟩ := h
    exact ⟨h, i, hi, fun j hj => situation_unique hj hi⟩
  by_cases hP : ∀ T ∈ A.dsRegions,
      {Z ∈ nonisolatedComponents A.photonPart | (Z ∩ closure T).Nonempty}.Subsingleton
  · refine ⟨(atMostOneHypRegion_of_subsingleton hA hhd hP).1, ?_⟩
    rcases A.dsRegions.eq_empty_or_nonempty with hds | hds
    · exact ⟨2, (thierryBigBang_of_dsRegions_eq_empty hA hhd hds).1⟩
    by_cases hH : ∃ b H, H ∈ A.hypRegions b
    · obtain ⟨b, H, hH⟩ := hH
      have huniq := (star_of_subsingleton hA hhd hP hH).2
      have hemp : A.hypRegions (!b) = ∅ := eq_empty_iff_forall_notMem.2 fun H' hH' => by
        have := (huniq _ H' hH').1
        cases b <;> simp at this
      refine ⟨1, ?_, hds, fun T hT => isHoleRegion_of_subsingleton hA hhd h1 hT ?_ (hP T hT)⟩
      · cases b
        · exact Or.inl ⟨hemp, H, hH⟩
        · exact Or.inr ⟨hemp, H, hH⟩
      · rintro rfl
        obtain ⟨w, hw⟩ := region_nonempty (Or.inr ⟨b, hH⟩ : IsRegion A H)
        exact ds_ne_hyp hT hH (region_eq_of_mem (Or.inl hT) (Or.inr ⟨b, hH⟩) (mem_univ w) hw)
    · push Not at hH
      exact ⟨3, thierryWhiteBlackOne_of_no_hyp hA hhd h1 h3 fun b =>
        eq_empty_iff_forall_notMem.2 (hH b)⟩
  · push Not at hP
    obtain ⟨T, hT, hns⟩ := hP
    obtain ⟨Z, ⟨hZ, hm⟩, Z', ⟨hZ', hm'⟩, hne⟩ := hns
    have h := thierryRegularBar_of_two_circles hA hhd hI h1 h2 h3 hT hZ hZ' hne hm hm'
    refine ⟨?_, 0, h⟩
    obtain ⟨U, Vm, Vp, -, hm, hp, -⟩ := h
    intro b
    cases b
    · rw [hm]; exact subsingleton_singleton
    · rw [hp]; exact subsingleton_singleton

/-- **The two forms of case (4)** (OQ-176) are equivalent under (I1) and (I3), on a compact connected
singular HS-surface no photon of which has degree `≥ 4`. The form of record is « exactly one of each » (DEC-388 (f)). -/
theorem whiteBlack_iff_one [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (h1 : DSShapes A)
    (h3 : DSEnds A) : A.ThierryWhiteBlack ↔ ThierryWhiteBlackOne A :=
  ⟨fun h => thierryWhiteBlackOne_of_no_hyp hA hhd h1 h3 fun b => by
    cases b
    · exact h.2.1
    · exact h.1, fun h => h.whiteBlack⟩

/-- **The text of `bbscor:de_sitter_region_homeomorphic` and (I3) give `DSShapes`**: a disc without BTZ-like
point has photons of one sign only in its frontier, a sphere without one has no frontier, and (I3) excludes
both. -/
theorem dsShapes_of_printed [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (h1 : DSShapesPrinted A)
    (h3 : DSEnds A) : DSShapes A := by
  haveI := hA.1.t2Space
  intro T hT
  obtain ⟨hs, hle, htwo, hone⟩ := h1 T hT
  have hTo := hA.isOpen_of_mem_dsRegions hT
  have hone' : {x | x ∈ T ∧ A.IsBTZLikeAt x}.encard = 1 → ∃! x, x ∈ T ∧ A.IsBTZLikeAt x := by
    intro h
    obtain ⟨x, hx⟩ := encard_eq_one.1 h
    have hm : x ∈ {x | x ∈ T ∧ A.IsBTZLikeAt x} := by rw [hx]; rfl
    exact ⟨x, hm, fun y hy => by
      have : y ∈ {x | x ∈ T ∧ A.IsBTZLikeAt x} := hy
      rwa [hx] at this⟩
  have hnc : Nonempty (T ≃ₜ Sph2) → CompactSpace T := fun ⟨e⟩ => e.symm.compactSpace
  -- the number of BTZ-like points is `0`, `1` or `2`
  have hcard : {x | x ∈ T ∧ A.IsBTZLikeAt x}.encard = 0 ∨
      {x | x ∈ T ∧ A.IsBTZLikeAt x}.encard = 1 ∨ {x | x ∈ T ∧ A.IsBTZLikeAt x}.encard = 2 := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by decide) hle)
    rw [← hn] at hle ⊢
    norm_cast at hle ⊢
    omega
  have hfr : ∀ {P : LinkType}, {x | x ∈ T ∧ A.IsBTZLikeAt x} = ∅ → P = .btzPast ∨ P = .btzFuture →
      ¬ ∃ x ∈ T, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        A.IsApexLink x C ∧ C.HasType P := by
    rintro P h0 hP ⟨x, hx, L, _, C, hC, h⟩
    have : x ∈ {x | x ∈ T ∧ A.IsBTZLikeAt x} :=
      ⟨hx, L, inferInstance, C, hC, by rcases hP with rfl | rfl; exacts [Or.inl h, Or.inr h]⟩
    rw [h0] at this; exact this
  have hu : Nonempty (T ≃ₜ Sph2) → T = univ := fun h => by
    haveI := hnc h
    exact IsClopen.eq_univ ⟨(isCompact_iff_compactSpace.2 inferInstance).isClosed, hTo⟩
      (A.isConnected_of_mem_dsRegions hT).nonempty
  rcases hcard with h | h | h
  · have h0 := encard_eq_zero.1 h
    obtain ⟨z, hz, hzb⟩ := (h3 T hT).1.resolve_left (hfr h0 (Or.inl rfl))
    obtain ⟨z', hz', hzb'⟩ := (h3 T hT).2.resolve_left (hfr h0 (Or.inr rfl))
    rcases hs with hs | hs | hs
    · exact Or.inl ⟨hs, fun x hx hb => by
        have : x ∈ {x | x ∈ T ∧ A.IsBTZLikeAt x} := ⟨hx, hb⟩
        rw [h0] at this; exact this⟩
    · -- the frontier of a disc is in one component of the photons, of one sign
      exfalso
      obtain ⟨-, x, hx, -, hsub⟩ := IsRegion.disk hA (Or.inl hT) hs
      have hzP := connectedComponentIn_subset _ _ (hsub hz)
      obtain ⟨b, hb, -⟩ := component_cases hA hhd hT hzP (frontier_subset_closure hz)
      rw [← connectedComponentIn_eq (hsub hz)] at hb
      have e1 := bdPart_sign_unique hzP hzb (hb (hsub hz))
      have e2 := bdPart_sign_unique (connectedComponentIn_subset _ _ (hsub hz')) hzb'
        (hb (hsub hz'))
      exact absurd (e1.trans e2.symm) (by decide)
    · rw [hu hs, frontier_univ] at hz
      exact absurd hz (notMem_empty z)
  · exact Or.inr (Or.inl ⟨hone h, hone' h⟩)
  · exact Or.inr (Or.inr ⟨hu (htwo h), h⟩)

/-- **(I2) is `bbsprop:hyphyp` for the surface**: on a closed connected causal singular HS-surface,
`HyphypHolds A` if and only if `HyphypHyps` implies `HyphypConcl` for all `T`, `H`, `C`. « Positive » is
not a clause of `HyphypHyps`. -/
theorem hyphypHolds_iff (hS : IsClosedCausalHSSurface A) :
    HyphypHolds A ↔ ∀ T H C, HyphypHyps A T H C → HyphypConcl A T C := by
  constructor
  · rintro h T H C ⟨-, hT, ⟨b, hH⟩, hadj, hn⟩
    exact (h T hT b H hH C hadj).resolve_left fun hD => hn hD.2
  · intro h T hT b H hH C hadj
    by_cases hD : Nonempty (hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))
    · exact Or.inl ⟨isOpen_hypCompletion hS.isSingularHSSurface hH, hD⟩
    · exact Or.inr (h T H C ⟨hS, hT, ⟨b, hH⟩, hadj, hD⟩)

/-- **The same implication, not `bbsthm:thierry`**, with (I1) and (I2) as printed. The hypotheses `h1`, `h2`,
`h3` are the paper's own statements, or a consequence for `h3`, **not proved here**
(DEC-318), and `hI` is a cited input (DEC-295). `Σ` is closed, connected and causal (l.1862), `h1` is the
text of l.2036–2038, `h2` is `bbsprop:hyphyp` (l.2058–2062) for all `T`, `H`, `C` of `Σ`. Situation `0` is
for `H̄`, **not the printed case (1)**. -/
theorem thierry_of_printed_inputs (hS : IsClosedCausalHSSurface A)
    (hI : CompactOneManifoldInput.{u}) (h1 : DSShapesPrinted A)
    (h2 : ∀ T H C, HyphypHyps A T H C → HyphypConcl A T C) (h3 : DSEnds A) :
    A.AtMostOneHypRegion ∧ ∃! i, situation A i := by
  haveI := hS.compactSpace
  haveI := hS.connectedSpace
  have hhd := not_highDegree_of_isCausal hS.isCausal
  exact thierry_of_inputs hS.isSingularHSSurface hhd hI
    (dsShapes_of_printed hS.isSingularHSSurface hhd h1 h3) ((hyphypHolds_iff hS).2 h2) h3

/-! ## 6. Case (1) for `H̄` and the printed case (1) -/

/-- **If no point is cuspidal, case (1) for `H̄` is the printed case (1)** (as `ThierryRegular`). -/
theorem regularBar_iff_of_no_cusp (h : ∀ x, ¬ IsCuspidalAt A x) :
    ThierryRegularBar A ↔ A.ThierryRegular := by
  have e : ∀ H, hypCompletion A H = H := fun H => union_eq_left.2 fun x hx => (h x hx.2).elim
  simp only [ThierryRegularBar, e]
  rfl

/-- **The printed case (1) (as `ThierryRegular`) implies the one for `H̄`**, on a compact singular
HS-surface: there the two discs have no cuspidal point in their closures. The converse is not proved in
general. -/
theorem regularBar_of_regular [CompactSpace M] (hA : IsSingularHSSurface M A)
    (h : A.ThierryRegular) : ThierryRegularBar A := by
  haveI := hA.1.t2Space
  obtain ⟨U, Vm, Vp, hU, hm, hp, hR, hDm, hDp, cm, cp⟩ := h
  have hUm : U ∈ A.dsRegions := by rw [hU]; rfl
  have key : ∀ b, ∀ V ∈ A.hypRegions b, IsOpenDisk V → (closure U ∩ closure V).Nonempty →
      hypCompletion A V = V := by
    intro b V hV hD ⟨z, hzU, hzV⟩
    refine union_eq_left.2 fun x hx => ?_
    exfalso
    obtain ⟨hxV, L, _, C, hC, b', hb'⟩ := hx
    have hRV : IsRegion A V := Or.inr ⟨b, hV⟩
    obtain ⟨hxP, -⟩ := cuspidal_germ hC hb'
    obtain ⟨-, y, -, -, hsub⟩ := hRV.disk hA hD
    have hxf : x ∈ frontier V := hRV.subset_frontier hA (singleton_subset_iff.2 hxP)
      (singleton_subset_iff.2 hxV) rfl
    have hc := component_eq_singleton_of_isolated (hsub hxf)
      (hC.photon_isolated_of_cuspExtreme ⟨b', Or.inl rfl⟩ hb')
    have hzx : z = x := by
      by_contra hne
      have hzV' : z ∈ V := by
        by_contra hzV'
        have : z ∈ frontier V := by
          rw [hD.1.frontier_eq]; exact ⟨hzV, hzV'⟩
        have := hsub this
        rw [hc] at this
        exact hne this
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hzU V hD.1 hzV'
      exact ds_ne_hyp hUm hV (region_eq_of_mem (Or.inl hUm) hRV hw' hw)
    subst hzx
    obtain ⟨-, W, hW, hP⟩ := cuspidal_puncturedIn hC hb'
    exact ds_ne_hyp hUm hW (hP.ds_unique U hUm hzU)
  exact ⟨U, Vm, Vp, hU, hm, hp, hR, by rw [key false Vm (by rw [hm]; rfl) hDm cm]; exact hDm,
    by rw [key true Vp (by rw [hp]; rfl) hDp cp]; exact hDp, cm, cp⟩

/-! ## 7. A class of surfaces where (I3) is a theorem -/

/-- **(I3) is a theorem** when no singular point is in the closure of a de Sitter region
and there is no closed causal curve (`GX.LeafEndsRegular.dsEndsAt`). -/
theorem dsEnds_of_no_sing [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hs : ∀ T ∈ A.dsRegions, closure T ∩ A.sing = ∅) (hc : ¬ A.HasCCC) : DSEnds A :=
  fun T hT => dsEndsAt hA hT (hs T hT) fun ⟨γ, h, _⟩ => hc ⟨γ, h⟩

/-- **The special case where every singular point is in `ℍ²(Σ)`**, (I3) being then a theorem. It is still an
implication: `h2` is (I2), `h1` is the first sentence of l.2036 (annulus, disc or sphere), both
statements of the paper not proved here, and `hI` is the cited input. On a compact connected
singular HS-surface without closed causal curve: at most one hyperbolic region of each sign, and exactly
one of the printed case (1) (as `ThierryRegular`; `H̄ = H` here) and case (3). -/
theorem thierry_of_timelike_sing [CompactSpace M] [ConnectedSpace M]
    (hA : IsSingularHSSurface M A) (hs : A.sing ⊆ A.hypPart true ∪ A.hypPart false)
    (hc : ¬ A.HasCCC) (hI : CompactOneManifoldInput.{u})
    (h1 : ∀ T ∈ A.dsRegions, IsOpenAnnulus T ∨ IsOpenDisk T ∨ Nonempty (T ≃ₜ Sph2))
    (h2 : HyphypHolds A) :
    A.AtMostOneHypRegion ∧
      (A.ThierryRegular ∧ ¬ A.ThierryBigBang ∨ A.ThierryBigBang ∧ ¬ A.ThierryRegular) := by
  have hns : ∀ x ∈ A.sing, x ∉ A.dsPart ∧ x ∉ A.photonPart := by
    intro x hx
    refine ⟨fun h => ?_, fun h => h (Or.inl (hs hx))⟩
    rcases hs hx with h' | h'
    · exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart true) h' h
    · exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart false) h' h
  have hsing : ∀ {x}, A.IsBTZLikeAt x ∨ A.IsExtremeBTZLikeAt x → x ∈ A.sing := by
    rintro x (⟨L, _, C, hC, -⟩ | ⟨L, _, C, hC, -⟩) <;> exact hC.mem_sing
  have hnb : ∀ x, ¬ A.IsBTZLikeAt x := fun x h =>
    (hns x (hsing (Or.inl h))).1 (mem_dsPart_of_isBTZLikeAt h)
  have hne : ∀ x, ¬ A.IsExtremeBTZLikeAt x := fun x h =>
    (hns x (hsing (Or.inr h))).2 (mem_photonPart_of_isExtremeBTZLikeAt h)
  have hnc : ∀ x, ¬ IsCuspidalAt A x := by
    rintro x ⟨L, _, C, hC, b, hb⟩
    exact (hns x hC.mem_sing).2 (cuspidal_germ hC hb).1
  have hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x :=
    fun x hx hp => ((hns x hx).2 hp).elim
  have h3 := dsEnds_of_no_sing hA (fun T hT => closure_inter_sing_of_hyp (A := A) hs hT) hc
  have h0 : ∀ T : Set M, {x | x ∈ T ∧ A.IsBTZLikeAt x}.encard = 0 := fun (T : Set M) =>
    encard_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun x hx => hnb x hx.2)
  have h1' := dsShapes_of_printed hA hhd (fun (T : Set M) hT => ⟨h1 T hT, by rw [h0]; simp,
    fun h => absurd ((h0 T).symm.trans h) (by decide),
    fun h => absurd ((h0 T).symm.trans h) (by decide)⟩) h3
  obtain ⟨k, i, hi, -⟩ := thierry_of_inputs hA hhd hI h1' h2 h3
  refine ⟨k, ?_⟩
  have hex := (SingularHSStructure.thierry_cases_pairwise_exclusive (A := A)).2.1
  fin_cases i
  · exact Or.inl ⟨(regularBar_iff_of_no_cusp hnc).1 hi,
      fun h => hex ⟨(regularBar_iff_of_no_cusp hnc).1 hi, h⟩⟩
  · exfalso
    obtain ⟨-, ⟨T, hT⟩, h⟩ : A.ThierryHoles := hi
    rcases h T hT with ⟨-, x, ⟨-, hx⟩, -⟩ | ⟨x, -, hx, -⟩
    · exact hnb x hx
    · exact hne x hx
  · exact Or.inr ⟨hi, fun h => hex ⟨h, hi⟩⟩
  · exfalso
    obtain ⟨-, -, ⟨x, hx, -⟩, -⟩ : ThierryWhiteBlackOne A := hi
    exact (isBTZLikeAt_or_extreme (Or.inl hx)).elim (hnb x) (hne x)

end Main

/-! ## 8. Instances -/

section Instances

/-- **The hypotheses together**, without the cited input `CompactOneManifoldInput`: a closed connected
causal singular HS-surface, (I1) in both forms, (I2) and (I3). The hypothesis on degrees follows from
« causal » (`GX.PhotonSides.not_highDegree_of_isCausal`). -/
structure Inputs {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) : Prop where
  surface : IsClosedCausalHSSurface A
  shapes : DSShapes A
  shapesPrinted : DSShapesPrinted A
  hyphyp : HyphypHolds A
  ends : DSEnds A

/-- `DSShapes` and « a region which is the whole surface is a sphere » give the printed form. -/
theorem DSShapes.printed {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}
    (h : DSShapes A) (hu : univ ∈ A.dsRegions → Nonempty (M ≃ₜ Sph2)) : DSShapesPrinted A := by
  intro T hT
  rcases h T hT with ⟨h1, h2⟩ | ⟨h1, x, hx, h2⟩ | ⟨rfl, h2⟩
  · have h0 : {x | x ∈ T ∧ A.IsBTZLikeAt x}.encard = 0 :=
      encard_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun x hx => h2 x hx.1 hx.2)
    rw [h0]
    exact ⟨Or.inl h1, by simp, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · have h0 : {x | x ∈ T ∧ A.IsBTZLikeAt x}.encard = 1 :=
      encard_eq_one.2 ⟨x, subset_antisymm (fun y hy => h2 y hy) (singleton_subset_iff.2 hx)⟩
    rw [h0]
    exact ⟨Or.inr (Or.inl h1), by decide, fun h => absurd h (by decide), fun _ => h1⟩
  · obtain ⟨e⟩ := hu hT
    have e' : Nonempty ((univ : Set M) ≃ₜ Sph2) := ⟨(Homeomorph.Set.univ M).trans e⟩
    rw [h2]
    exact ⟨Or.inr (Or.inr e'), le_rfl, fun _ => e', fun h => absurd h (by decide)⟩

/-- **Case (1): `HS²`.** -/
theorem inputs_hs2 : Inputs (SingularHSStructure.ofHSSurface (HS 2)) ∧
    situation (SingularHSStructure.ofHSSurface (HS 2)) 0 := by
  obtain ⟨hA, ⟨e⟩, hc, -, -, -, hr⟩ := SingularHSStructure.hs2_thierryRegular
  haveI := connectedSpace_hs2
  have hds := SingularHSStructure.dsRegions_ofHSSurface_hs2
  have h1 : DSShapes (SingularHSStructure.ofHSSurface (HS 2)) := by
    intro T hT
    rw [hds, mem_singleton_iff] at hT
    subst hT
    refine Or.inl ⟨⟨HS.isOpen_deSitter, ⟨HS.deSitterHomeomorphAnnulus⟩⟩, ?_⟩
    rintro x - ⟨L, _, C, hC, -⟩
    exact absurd hC.mem_sing (notMem_empty x)
  refine ⟨⟨⟨hA, inferInstance, inferInstance, hc⟩, h1, h1.printed fun _ => ⟨e⟩, ?_, ?_⟩,
    regularBar_of_regular hA hr⟩
  · intro T _ b H hH C _
    rw [SingularHSStructure.hypRegions_ofHSSurface_hs2, mem_singleton_iff] at hH
    subst hH
    rw [hypCompletion_eq_of_sing_empty rfl]
    refine Or.inl ⟨isOpen_piece_hypPiece b, ?_⟩
    cases b
    · exact ⟨HS.hypMinusHomeomorphPlane⟩
    · exact ⟨HS.hypPlusHomeomorphPlane⟩
  · intro T hT
    rw [hds, mem_singleton_iff] at hT
    subst hT
    exact (leaf_ends_hs2 (ε := 1) (one_pow 2)).2.2

/-- **Case (2), first alternative: the suspension of every BTZ-like circle.** -/
theorem inputs_btz {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    {ε : Bool} (hC : C.HasType (GammaLinkCircle.btzType ε)) :
    Inputs Δ.suspStructure ∧ situation Δ.suspStructure 1 := by
  haveI := C.nonempty
  obtain ⟨hA, ⟨e⟩, hc, -, -, hsing, -, hholes, -, ⟨H, hH⟩, U, V, hUV, hd, hN, hS, hU, hV, hhU,
    hhV⟩ := Δ.btz_thierryHoles hC
  haveI : ConnectedSpace (BiSusp L) := e.symm.surjective.connectedSpace e.symm.continuous
  haveI : CompactSpace (BiSusp L) := e.symm.compactSpace
  have hhd := not_highDegree_of_isCausal hc
  have hanti : C.antipode.HasType (GammaLinkCircle.btzType ε) := by
    have := hC.antipode
    cases ε <;> exact this
  have hUm : U ∈ Δ.suspStructure.dsRegions := by rw [hUV]; exact Or.inl rfl
  have hVm : V ∈ Δ.suspStructure.dsRegions := by rw [hUV]; exact Or.inr rfl
  have hno : ∀ x, ¬ Δ.suspStructure.IsExtremeBTZLikeAt x := by
    intro x hx
    have hxP := mem_photonPart_of_isExtremeBTZLikeAt hx
    obtain ⟨L', _, C', hC', -⟩ := hx
    have hs := hC'.mem_sing
    rw [hsing] at hs
    rcases hs with rfl | rfl
    · exact notMem_region_of_photon hxP (Or.inl hUm) hN
    · exact notMem_region_of_photon hxP (Or.inl hVm) hS
  have hdisk : ∀ T ∈ Δ.suspStructure.dsRegions,
      IsOpenDisk T ∧ ∃! x, x ∈ T ∧ Δ.suspStructure.IsBTZLikeAt x := by
    intro T hT
    rcases hholes.2.2 T hT with h | ⟨x, -, hx, -⟩
    · exact h
    · exact absurd hx (hno x)
  have h1 : DSShapes Δ.suspStructure := fun T hT => Or.inr (Or.inl (hdisk T hT))
  have hHm : H ∈ Δ.suspStructure.hypRegions ε := by rw [hH]; rfl
  refine ⟨⟨⟨hA, inferInstance, inferInstance, hc⟩, h1, h1.printed fun _ => ⟨e⟩,
    fun T hT _ _ _ _ _ => Or.inr (Or.inl (hdisk T hT)), fun T hT => ?_⟩, hholes⟩
  -- one apex in `T`, and a circle of photons of the other sign in its frontier
  obtain ⟨Z, hZ, hZS⟩ := (star_of_subsingleton hA hhd
    (fun T hT => subsingleton_of_isOpenDisk hA (Or.inl hT) (hdisk T hT).1) hHm).1 T hT
  obtain ⟨z, hz, hZz⟩ := id hZ
  have hzZ : z ∈ Z := by rw [hZz]; exact mem_connectedComponentIn hz
  have hzf : z ∈ frontier T := IsRegion.subset_frontier hA (Or.inl hT)
    (singleton_subset_iff.2 hz.1) (singleton_subset_iff.2 (hZS.closure_ds hzZ)) rfl
  have hbd : (frontier T ∩ bdPart Δ.suspStructure ε).Nonempty := ⟨z, hzf, hZS.sign hzZ⟩
  have hap : ∃ x ∈ T, ∃ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'),
      Δ.suspStructure.IsApexLink x C' ∧ C'.HasType (GammaLinkCircle.btzType ε) := by
    rw [hUV] at hT
    rcases hT with rfl | rfl
    · exact ⟨_, hN, L, inferInstance, C, Δ.isApexLink_north, hC⟩
    · exact ⟨_, hS, L, inferInstance, _, Δ.isApexLink_south, hanti⟩
  cases ε
  · exact ⟨Or.inr hbd, Or.inl hap⟩
  · exact ⟨Or.inl hap, Or.inr hbd⟩

/-- **Case (2), second alternative: the suspension of every extreme BTZ-like circle.** -/
theorem inputs_extreme {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    Inputs Δ.suspStructure ∧ situation Δ.suspStructure 1 := by
  haveI := C.nonempty
  obtain ⟨hA, ⟨e⟩, hc, -, -, hsing, -, hholes, -, -, -, -, -, -, -, -, -, hNP, hSP⟩ :=
    Δ.extreme_thierryHoles hC
  haveI : ConnectedSpace (BiSusp L) := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨-, hcpt, T, H, Z, hT, hH, hadj, hR, -, hf, -, -, -, hD, -, hds, hHs, hHb⟩ :=
    extreme_ends Δ hC
  have hhd := not_highDegree_of_isCausal hc
  have hS := sides_of_isAdjacentAlong hA hhd hT hH hadj
  have h1 : DSShapes Δ.suspStructure := by
    intro T' hT'
    rw [hds, mem_singleton_iff] at hT'
    subst hT'
    refine Or.inl ⟨hR, ?_⟩
    rintro x hx ⟨L', _, C', hC', -⟩
    have hs := hC'.mem_sing
    rw [hsing] at hs
    rcases hs with rfl | rfl
    · exact notMem_region_of_photon hNP (Or.inl hT) hx
    · exact notMem_region_of_photon hSP (Or.inl hT) hx
  refine ⟨⟨⟨hA, hcpt, inferInstance, hc⟩, h1, h1.printed fun _ => ⟨e⟩, ?_, ?_⟩, hholes⟩
  · intro T' _ b' H' hH' _ _
    left
    have : H' = H := by
      cases b <;> cases b'
      · rw [hHb] at hH'; exact absurd hH' (notMem_empty _)
      · rw [show (true : Bool) = !false from rfl, hHs] at hH'; exact hH'
      · rw [show (false : Bool) = !true from rfl, hHs] at hH'; exact hH'
      · rw [hHb] at hH'; exact absurd hH' (notMem_empty _)
    rw [this]; exact hD
  · intro T' hT'
    rw [hds, mem_singleton_iff] at hT'
    subst hT'
    have a1 : (frontier T' ∩ bdPart Δ.suspStructure b).Nonempty :=
      ⟨BiSusp.north L, hf ▸ Or.inr rfl, (extremeBTZ_germ Δ.isApexLink_north hC).2.1⟩
    have a2 : (frontier T' ∩ bdPart Δ.suspStructure (!b)).Nonempty := by
      obtain ⟨y, hy, hZ⟩ := hadj.component
      have hyZ : y ∈ Z := by rw [hZ]; exact mem_connectedComponentIn hy
      exact ⟨y, hf ▸ Or.inl hyZ, hS.sign hyZ⟩
    cases b
    · exact ⟨Or.inr a1, Or.inr a2⟩
    · exact ⟨Or.inr a2, Or.inr a1⟩

/-- **Case (3): the double of every hyperbolic triangle.** -/
theorem inputs_hypDouble (t : HypTriangle) :
    Inputs t.coneStructure.toHS ∧ situation t.coneStructure.toHS 2 := by
  obtain ⟨hA, ⟨e⟩, hc, -, -, -, hbb, h, -, -⟩ := t.double_thierryBigBang
  haveI : ConnectedSpace t.HypDouble := e.symm.surjective.connectedSpace e.symm.continuous
  have hds : ∀ T, T ∉ t.coneStructure.toHS.dsRegions := fun T hT => by
    rw [h.1] at hT; exact hT
  exact ⟨⟨⟨hA, e.symm.compactSpace, inferInstance, hc⟩, fun T hT => absurd hT (hds T),
    fun T hT => absurd hT (hds T), fun T hT => absurd hT (hds T), fun T hT => absurd hT (hds T)⟩, hbb⟩

/-- **Case (4): the double of the kite.** -/
theorem inputs_kite : Inputs dsKiteDouble ∧ situation dsKiteDouble 3 := by
  obtain ⟨hA, ⟨e⟩, hc, -, -, -, -, -, -, -, ht, hf, hds, hF, hP, -, honly⟩ :=
    dsKiteDouble_thierryWhiteBlack
  haveI : ConnectedSpace dsKite.DSDouble := e.symm.surjective.connectedSpace e.symm.continuous
  haveI : CompactSpace dsKite.DSDouble := e.symm.compactSpace
  have hph := kite_dsRegions.2.2.2.2.1
  have hne : ∀ x, ¬ dsKiteDouble.IsExtremeBTZLikeAt x := fun x hx => by
    have := mem_photonPart_of_isExtremeBTZLikeAt hx
    rw [hph] at this; exact this
  have hv : dsKite.vertex 0 ≠ dsKite.vertex 2 := fun h => not_past_and_future hP (h ▸ hF)
  have hset : {x | x ∈ (univ : Set dsKite.DSDouble) ∧ dsKiteDouble.IsBTZLikeAt x} =
      {dsKite.vertex 0, dsKite.vertex 2} := by
    refine subset_antisymm (fun x hx => honly x (past_or_future hx.2).symm) ?_
    rintro x (rfl | rfl)
    · exact ⟨mem_univ _, (isBTZLikeAt_or_extreme (Or.inr hF)).resolve_right (hne _)⟩
    · exact ⟨mem_univ _, (isBTZLikeAt_or_extreme (Or.inl hP)).resolve_right (hne _)⟩
  have h1 : DSShapes dsKiteDouble := by
    intro T hT
    rw [hds, mem_singleton_iff] at hT
    subst hT
    exact Or.inr (Or.inr ⟨rfl, by rw [hset, encard_pair hv]⟩)
  have h3 : DSEnds dsKiteDouble := by
    intro T hT
    rw [hds, mem_singleton_iff] at hT
    subst hT
    refine ⟨Or.inl ⟨_, mem_univ (dsKite.vertex 2), ?_⟩, Or.inl ⟨_, mem_univ (dsKite.vertex 0), ?_⟩⟩
    · obtain ⟨L, _, C, hC, h | h⟩ := hP
      · exact ⟨L, inferInstance, C, hC, h⟩
      · exact absurd ⟨L, inferInstance, C, hC, _, h⟩ (hne _)
    · obtain ⟨L, _, C, hC, h | h⟩ := hF
      · exact ⟨L, inferInstance, C, hC, h⟩
      · exact absurd ⟨L, inferInstance, C, hC, _, h⟩ (hne _)
  have hhyp : ∀ b, dsKiteDouble.hypRegions b = ∅ := fun b => by
    cases b
    · exact hf
    · exact ht
  refine ⟨⟨⟨hA, inferInstance, inferInstance, hc⟩, h1, h1.printed fun _ => ⟨e⟩, ?_, h3⟩,
    thierryWhiteBlackOne_of_no_hyp hA (not_highDegree_of_isCausal hc) h1 h3 hhyp⟩
  intro T _ b H hH
  rw [hhyp b] at hH
  exact absurd hH (notMem_empty H)

/-- **Instances of `thierry_of_timelike_sing`**, one for each of its two cases: `HS²` (no singular point)
and the double of every hyperbolic triangle (three singular points, in `ℍ²₊(Σ)`). -/
theorem timelike_sing_instances :
    (let A := SingularHSStructure.ofHSSurface (HS 2)
     IsClosedCausalHSSurface A ∧ A.sing ⊆ A.hypPart true ∪ A.hypPart false ∧
      (∀ T ∈ A.dsRegions, IsOpenAnnulus T) ∧ HyphypHolds A ∧ A.ThierryRegular) ∧
    ∀ t : HypTriangle,
      let A := t.coneStructure.toHS
      IsClosedCausalHSSurface A ∧ A.sing.Nonempty ∧ A.sing ⊆ A.hypPart true ∪ A.hypPart false ∧
        A.dsRegions = ∅ ∧ HyphypHolds A ∧ A.ThierryBigBang := by
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨h, -⟩ := inputs_hs2
    refine ⟨h.surface, empty_subset _, fun T hT => ?_, h.hyphyp,
      SingularHSStructure.hs2_thierryRegular.2.2.2.2.2.2⟩
    rw [SingularHSStructure.dsRegions_ofHSSurface_hs2, mem_singleton_iff] at hT
    subst hT
    exact ⟨HS.isOpen_deSitter, ⟨HS.deSitterHomeomorphAnnulus⟩⟩
  · obtain ⟨h, hb⟩ := inputs_hypDouble t
    obtain ⟨-, -, -, -, -, -, hbb, hc, hu, -⟩ := t.double_thierryBigBang
    have hp : t.coneStructure.toHS.hypPart true = univ := by
      rw [← SingularHSStructure.sUnion_hypRegions, hu, sUnion_singleton]
    exact ⟨h.surface, ⟨t.vertex 0, 0, rfl⟩, by rw [hp, univ_union]; exact subset_univ _,
      hc.1, h.hyphyp, hbb⟩

/-- **Every situation is realised under the hypotheses `Inputs`**, each on a surface homeomorphic to the
sphere. -/
theorem every_situation_realised : ∀ i : Fin 4, ∃ (M : Type) (_ : TopologicalSpace M)
    (A : SingularHSStructure M), Nonempty (M ≃ₜ Sph2) ∧ Inputs A ∧ situation A i := by
  intro i
  fin_cases i
  · exact ⟨HS 2, inferInstance, _, ⟨hs2HomeomorphSph2⟩, inputs_hs2⟩
  · obtain ⟨⟨L, _, C, Δ, hC⟩, -⟩ := exists_suspension_types true
    exact ⟨_, _, Δ.suspStructure, ⟨C.suspHomeomorph.trans hs2HomeomorphSph2⟩, inputs_btz Δ hC⟩
  · obtain ⟨t, -⟩ := exists_hypTriangle_pi_div_four
    exact ⟨_, _, t.coneStructure.toHS, t.double_thierryBigBang.2.1, inputs_hypDouble t⟩
  · exact ⟨_, _, dsKiteDouble, dsKiteDouble_thierryWhiteBlack.2.1, inputs_kite⟩

/-- **(I3) holds on every surface of `GX.HyphypNonPositive.ConclusionFails`**: each of its de Sitter regions
is adjacent to a hyperbolic region of each sign, so its frontier has photons of both signs. -/
theorem dsEnds_of_conclusionFails {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}
    (h : ConclusionFails A) : DSEnds A := by
  have hA := h.surface.isSingularHSSurface
  have hhd := not_highDegree_of_isCausal h.surface.isCausal
  intro T hT
  have key : ∀ b, (frontier T ∩ bdPart A b).Nonempty := by
    intro b
    obtain ⟨H, hH⟩ := h.hypRegions_eq b
    have hHm : H ∈ A.hypRegions b := by rw [hH]; rfl
    obtain ⟨Z, hZ⟩ := h.exists_adjacent T hT b H hHm
    have hS := sides_of_isAdjacentAlong hA hhd hT hHm hZ
    obtain ⟨y, hy, hZy⟩ := hZ.component
    have hyZ : y ∈ Z := by rw [hZy]; exact mem_connectedComponentIn hy
    exact ⟨y, IsRegion.subset_frontier hA (Or.inl hT) (singleton_subset_iff.2 hy)
      (singleton_subset_iff.2 (hZ.subset hyZ).1) rfl, hS.sign hyZ⟩
  exact ⟨Or.inr (key false), Or.inr (key true)⟩

/-- **(I2) and the two readings of « positive »** (OQ-179, answered since, DEC-388): a closed connected causal singular
HS-surface, `IsPositive` and not `IsPositiveGlue`, on which (I3) holds, (I2) fails and none of the
four situations holds. (I1) holds on it too
(`GX.RegionShapes.dsShapes_of_assembled`). Nothing is claimed on its homeomorphism type (l.2176 asks for a sphere). -/
theorem exists_isPositive_no_situation :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M),
      IsClosedCausalHSSurface A ∧ A.IsPositive ∧ ¬ A.IsPositiveGlue ∧ DSEnds A ∧
        ¬ HyphypHolds A ∧ ∀ i, ¬ situation A i := by
  obtain ⟨L, _, C, D, Ψ, -, h⟩ := exists_conclusionFails_one
  have hn : ∀ b, ∀ H ∈ (Sbar D one_pos).hypRegions b, ¬ IsOpenDisk (hypCompletion _ H) :=
    fun b H hH => by
      obtain ⟨h1, h2⟩ := h.completion b H hH
      rw [h1]; exact not_isOpenDisk_of_isOpenAnnulus h2
  obtain ⟨T, hT⟩ : (Sbar D one_pos).dsRegions.Nonempty :=
    nonempty_of_ncard_ne_zero (by rw [h.dsRegions_ncard]; exact two_ne_zero)
  have hhyp : ∀ b, (Sbar D one_pos).hypRegions b ≠ ∅ := fun b hb => by
    obtain ⟨H, hH⟩ := h.hypRegions_eq b
    exact singleton_ne_empty H (hH.symm.trans hb)
  refine ⟨_, _, Sbar D one_pos, h.surface, h.isPositive, h.not_isPositiveGlue,
    dsEnds_of_conclusionFails h, fun h2 => ?_, fun i hi => ?_⟩
  · obtain ⟨H, hH⟩ := h.hypRegions_eq true
    have hHm : H ∈ (Sbar D one_pos).hypRegions true := by rw [hH]; rfl
    obtain ⟨Z, hZ⟩ := h.exists_adjacent T hT true H hHm
    exact (h2 T hT true H hHm Z hZ).elim (hn true H hHm) (h.not_concl T hT true H hHm Z hZ)
  · fin_cases i
    · obtain ⟨-, Vm, -, -, hm, -, -, hD, -⟩ : ThierryRegularBar (Sbar D one_pos) := hi
      exact hn false Vm (by rw [hm]; rfl) hD
    · obtain ⟨⟨h', -⟩ | ⟨h', -⟩, -⟩ : (Sbar D one_pos).ThierryHoles := hi <;> exact hhyp _ h'
    · obtain ⟨b, hb, -⟩ : (Sbar D one_pos).ThierryBigBang := hi
      rw [hb] at hT; exact hT
    · exact hhyp _ (show ThierryWhiteBlackOne (Sbar D one_pos) from hi).1

end Instances

end GX.ThierryAssembly
