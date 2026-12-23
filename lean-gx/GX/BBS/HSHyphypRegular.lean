import GX.BBS.HSHypDegreeZero
import GX.BBS.HSDeSitterSideFullTurn

/-!
# `bbsprop:hyphyp` along a circle of photons without singular point

**What is proved, and what is not** (`papers/bbs/legacy/labeled/colI_v1.tex` l.2056–2062, l.2175–2193). Neither `bbsprop:hyphyp` nor `bbsthm:thierry` is proved here, and no label is marked.
Two conditions that are not printed are hypotheses throughout: the circle `C` has no singular point, and the singular points of the de Sitter region are BTZ-like. So these are excluded:
* a light-like point on `C`, which the paper allows (l.1895–1896, l.2074). It is allowed on the other end `C′` of `T` in (1), not in (2);
* the points of `dS²(Σ)` with a link that is not BTZ-like, first of all the space-like points of degree `2` (tachyons), which the paper allows in `T` (l.2074).

The photons of degree `≥ 4` and the closed causal curves are excluded too, as in the paper (« causal », l.1116). 0 `sorry`, standard axioms only. Research target `T-bbs-hyphyp-regular-circles`
(`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 5, case 1); the assembly of `GX.BBS.HSRegionAnnulus`, `HSRegionShapes`, `HSAnnulusSides`, `HSDeSitterSideFullTurn` and `HSHypDegreeZero`.

> Let $\Sigma$ be a positive, causal singular HS-surface. Let $T$ be a de Sitter component of $\Sigma$ adjacent to a hyperbolic region $H$ along a circle of photons $C$. If
> the completion $\bar{H}$ of $H$ is not homeomorphic to the disk, then
> either $T$ is a disk containing exactly one BTZ-like singularity, or the boundary of $T$ in $\Sigma$ is the disjoint union
> of $C$ and one extreme BTZ-like singularity. (l.2058–2062)
>
> Let $\Sigma$ be a singular causal positive HS-surface, homeomorphic to the sphere. Then, it admits at most one past hyperbolic
> component, and at most one future hyperbolic component. Moreover, we are in one of the following mutually exclusive situations: (l.2176–2177)
>
> There is a unique de Sitter component, which is an annulus connecting one past hyperbolic region
> homeomorphic to the disk to a future hyperbolic region homeomorphic to the disk. (l.2181–2182)
>
> In all this {section} $\Sigma$ denotes a closed (compact without boundary) connected positive causal HS-surface. (l.1862)

## The proof

`T` is the product of `C` and a line off its singular points (`GX.RegionAnnulus.regionOver_of_adjacent`), so it is a disc with one BTZ-like point, the first printed alternative, or an annulus without singular
point. In the second case the other end of `T` is one extreme BTZ-like point, the second alternative, or a component of the non-isolated photons. Then the developing map of `C` from the side of `T` is onto
(`GX.DeSitterSideFullTurn.full_turn`); `C` has no singular point, so this is the developing map of the charts, `C` is not of degree `0`, and `H` is a disc
(`GX.HypDegreeZero.isOpenDisk_of_not_degreeZero`). No regularization (l.2074–2096) and no return map (l.2131–2148) is used. No error of the printed proof is claimed here.

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`; `T ∈ A.dsRegions`; `H ∈ A.hypRegions b`, `b` either sign; `C` a circle of photons along which they are adjacent (`GX.PosposBothAssembly.IsAdjacentAlong`:
« homeomorphic to `Circle` » is one of its clauses); `H̄ = GX.HyphypNonPositive.hypCompletion A H`, `H` and the cuspidal points of its closure.

* **One pair `(T, H)`.** `disc_or_concl`: `M` compact, no photon of degree `≥ 4`, no closed causal curve contained in `T`, the points of `T ∩ 𝒮` BTZ-like, the cone angles of `H` `≤ 2π`, `C` without singular
  point. Then **`H` is an open disc, `frontier H = C` and `H̄ = H`**, or the printed conclusion `GX.HyphypNonPositive.HyphypConcl A T C` holds. `hyphyp_of_regular_circle`, **(1) of the roadmap**: `H̄` is an open disc or
  the printed conclusion holds. `hyphypConcl_of_hyps`, the printed form: all the hypotheses of the proposition, positive in either convention, and the two conditions above, give the printed conclusion.
  The steps: `shape_of_adjacent`, `extreme_or_disc_of_annulus`.
* **The whole surface.** `hyphypHolds_of_regular_circles`, **(2) of the roadmap**: `GX.ThierryAssembly.HyphypHolds A`, the input (I2) of `GX.ThierryAssembly.thierry_of_inputs`, if `M` is compact, there is no closed causal curve and no photon
  of degree `≥ 4`, every singular point in `dS²(Σ)` is BTZ-like, the cone angles of the hyperbolic regions are `≤ 2π` and no component of the non-isolated photons has a singular point (`RegularHyps`).
  `RegularHyps.of_isPositive`: these follow from the printed hypotheses, positive in either convention, and the two conditions.
* **The conclusion of the theorem, for this class only**, `M` connected. `thierry_of_input`: given the cited `GX.CompactOneManifoldInput` (DEC-295), the conclusion of `GX.RegionShapes.thierry_of_hyphyp`, without its hypothesis (I2).
  `thierry_of_circles`: the circles of photons as a hypothesis in place of the input. `thierry_of_disc_or_concl` is the step from the pairs `(T, H)` to the surface alone, an implication: the conclusion of `disc_or_concl` for
  every pair is its hypothesis, and light-like points on the circles are not excluded in it.
* **The discs of case (1)** are the hyperbolic regions `H`, as printed, and not only the `H̄`: `thierryRegular_of_two_circles`; `thierry_of_circles` and `thierry_disc_of_input` are stated with
  `discSituation`, where case (1) is `GX.SingularHSStructure.ThierryRegular`; `situation_iff`: on the class this is the same as the form for `H̄`.
* **Instances of (2)**, `Example A i`: all the hypotheses, the circles proved and not taken from the input, the printed hypotheses with both conventions of « positive », an adjacent pair, the conclusions, and the situation `i`.
  `instance_hs2`: `HS²`, situation (1). `instance_elliptic`: the suspension of an elliptic circle for every cone angle `θ ∈ ]0, 2π[`, situation (1), with a cone point in each hyperbolic region.
  `instance_btz`, `instance_extreme`: the suspension of every BTZ-like and of every extreme BTZ-like circle, situation (2), the two printed alternatives; `exists_instances`: such circles exist, for both signs.
* **Instance of (1) with a singular point on `C′`** `instance_declared`: `HS²` with one point of `∂ℍ²_b` declared singular, `C` the other circle, both signs `b`.
* **Two hypotheses are used.** `ccc_needed`: without « no closed causal curve in `T` » the conclusion fails on the regular HS-torus. `regular_needed`: without « no singular point on `C` » it fails on the surface `S̄₂` of
  `GX.HyphypNonPositive.exists_conclusionFails_one`, which is `IsPositive` and not `IsPositiveGlue`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « closed (compact without boundary) » (l.1862) | ✓ `CompactSpace M`; without boundary in `IsSingularHSSurface` |
| « connected » (l.1862) | ⚠ weakened: used only for the conclusion of the theorem |
| « causal » (l.2058, l.1116) | ⚠ weakened: no degree `≥ 4` at the photons only; no closed causal curve in `T` for one pair, in `Σ` in (2) |
| « positive » (l.2058) | ⚠ weakened to « cone angles `≤ 2π` » at the singular points of the hyperbolic regions (`GX.HypDegreeZero.AnglesLe`), a clause of both conventions (`GX.HypDegreeZero.anglesLe_of_isPositive`) |
| « a de Sitter component », « a hyperbolic region », « adjacent [...] along a circle of photons $C$ » | ✓ `T ∈ A.dsRegions`, `H ∈ A.hypRegions b`, `IsAdjacentAlong A T H C` (DEC-314 (a)) |
| « the completion $\bar{H}$ of $H$ is not homeomorphic to the disk » | ✓ in `hyphypConcl_of_hyps`; elsewhere the negation is an alternative of the conclusion |
| — | ✗ **added**: no singular point on `C`; in (2), on no component of the non-isolated photons |
| — | ✗ **added**: every point of `T ∩ 𝒮` BTZ-like; in (2), of `dS²(Σ) ∩ 𝒮` |
| « homeomorphic to the sphere » (l.2176) | ⚠ weakened: compact and connected, for the conclusion of the theorem |
| roadmap: the components of the non-isolated photons in `frontier T`, or of `Σ`, are circles, or the cited input | ⚠ weakened: not used for (1) and `HyphypHolds`; only for the conclusion of the theorem |

## SCOPE (disclosed)

* **(a) The two added conditions** are not printed: « a photon might be singular » (l.1867), and the printed proof treats « every singularity $x$ in $T$, or every light-like singularity in $C$ » (l.2074).
  An isolated photon, extreme BTZ-like or cuspidal, is allowed: it is on no circle (`instance_extreme`).
* **(b) A regular photon or a regular de Sitter point declared singular** is a singular point here: on `C` it is excluded, and in `T` it is not BTZ-like. In `instance_declared` the singular point of `C′` is of this kind: its link is regular,
  of type `.trivialHolonomy 2`. It is not one of the light-like singularities of the paper, whose holonomy is not trivial; no instance of (1) with such a point on `C′` is given.
* **(c) (1) is about one pair.** (2) is not widened to light-like points on some circles: in `HyphypHolds` every circle along which two regions are adjacent is a `C`. With light-like points on the circles, the singular points of the de Sitter
  regions still BTZ-like, in the convention of record: `GX.HyphypNoTachyon.disc_or_concl`, `hyphypHolds_of_isPositiveGlue`.
* **(d) The theorem.** `CompactOneManifoldInput`, a hypothesis of `thierry_of_input` and `thierry_disc_of_input`, is proved in `GX.CompactOneManifold.compactOneManifoldInput`; `thierry_of_circles` has the instances above, and so has `thierry_of_disc_or_concl`;
  no instance of the latter with a singular point on a circle is given here. Cases (2) and (3) are
  the readings of record `ThierryHoles`, `ThierryBigBang` (DEC-293). Case (4) does not occur in the class (`GX.RegionShapes.not_whiteBlack`); without the condition on the singular points in
  `dS²(Σ)` it does (`GX.ThierryAssembly.inputs_kite`), so this says nothing against the printed case (4). Situation (3) has no instance in this file, `Example` asking for an
  adjacent pair; it is realised by `GX.ThierryAssembly.inputs_hypDouble`.
* **(e) Positive (OQ-179)**: no choice is made; only the clause on the cone angles, common to the two conventions, is used. `regular_needed` is not a counterexample in the convention `IsPositiveGlue`: it says that the condition on `C` cannot be dropped
  when only the cone angles are bounded, not that `bbsprop:hyphyp` needs it. That `≤ 2π`, « BTZ-like » or the bound on the degrees are needed is not claimed.
* **(f) « An oriented surface »** (l.949) is not a clause of `IsSingularHSSurface`; as in `GX.BBS.HSHyphypNonPositive` it is argued and not formalized, for the instances too.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSHypDegreeZero` and `GX.BBS.HSDeSitterSideFullTurn`; `extreme_or_disc_of_annulus` and the first form of (1) come from the audits of
T-bbs-hypdegree0 and T-bbs-ds-side-full-turn; the case split of `thierry_of_disc_or_concl` and the signs in `thierryRegular_of_two_circles` repeat `GX.ThierryAssembly.thierry_of_inputs` and `thierryRegularBar_of_two_circles`, which are stated for the cited
input; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX
open GX.PosposBothAssembly GX.HyphypNonPositive GX.PhotonSides GX.RegionGraph GX.AnnulusSides GX.RegionFrontier
open GX.HypDegreeZero (AnglesLe)

namespace GX.HyphypRegular

universe u

/-! ## 1. One pair of regions -/

section Local

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H C : Set M} {b : Bool}

/-- **The shape of a de Sitter region beside a circle of photons.** `T` is adjacent to `H` along `C`, contains no closed causal curve, and its singular points are BTZ-like: `T` is
an open annulus without singular point, or an open disc with exactly one BTZ-like point. Nothing is asked of the other components of the photons in `frontier T`
(`GX.RegionShapes.dsShape` asks that they be circles). -/
theorem shape_of_adjacent [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x)
    (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H C) :
    (IsOpenAnnulus T ∧ T ∩ A.sing = ∅) ∨ (IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x) := by
  haveI := hA.1.t2Space
  have hS := sides_of_isAdjacentAlong hA hhd hT hH hadj
  have hCn := mem_nonisolatedComponents_of_sides hA hhd hadj.component hS
  obtain ⟨z, hz, hCz⟩ := hadj.component
  have hzC : z ∈ C := hCz ▸ mem_connectedComponentIn hz
  have h := RegionAnnulus.regionOver_of_adjacent hA hhd hT hc hs hCn ⟨z, ⟨hzC, hS.closure_ds hzC⟩, hS.sign hzC⟩
  have hmem : ∀ x, x ∈ T ∧ A.IsBTZLikeAt x ↔ x ∈ T ∩ A.sing := fun x =>
    ⟨fun ⟨h1, _, _, _, h2, _⟩ => ⟨h1, h2.mem_sing⟩, fun h1 => ⟨h1.1, hs x h1⟩⟩
  rcases h.subsingleton.eq_empty_or_singleton with h0 | ⟨x, hx⟩
  · refine Or.inl ⟨?_, h0⟩
    have := h.annulus hadj.circle
    rwa [← sdiff_inter_self_eq_sdiff, inter_comm, h0, sdiff_empty] at this
  · refine Or.inr ⟨RegionShapes.isOpenDisk_of_btz hA hT h hadj.circle hx ⟨z, IsRegion.subset_frontier hA (Or.inl hT)
      (singleton_subset_iff.2 hz) (singleton_subset_iff.2 (hS.closure_ds hzC)) rfl⟩, x, (hmem x).2 (hx ▸ mem_singleton x),
      fun y hy => ?_⟩
    have := (hmem y).1 hy
    rw [hx] at this; exact this

/-- **The annular case.** `T` an open annulus without singular point and without closed causal curve, adjacent to `H` along a circle `C` without singular point, cone angles of `H`
`≤ 2π`: `frontier T` is the disjoint union of `C` and one extreme BTZ-like point, or `H` is an open disc with `frontier H = C` and `H̄ = H`. The other end of `T` may have singular
photons. -/
theorem extreme_or_disc_of_annulus [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions) (hTs : T ∩ A.sing = ∅)
    (hR : IsOpenAnnulus T) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hH : H ∈ A.hypRegions b)
    (hadj : IsAdjacentAlong A T H C) (hns : ∀ z ∈ C, z ∉ A.sing) (hang : AnglesLe A H) :
    (∃ x, x ∉ C ∧ A.IsExtremeBTZLikeAt x ∧ frontier T = insert x C) ∨
      (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) := by
  obtain ⟨C', -, -, -, hd, hf, h | h⟩ := AnnulusSides.dsRegion_other_boundary_component hA hhd hT hR hadj
  · obtain ⟨x, rfl, -, hx⟩ := h
    exact Or.inl ⟨x, fun h => disjoint_left.1 hd h rfl, hx, by rw [hf, union_singleton]⟩
  have hS := sides_of_isAdjacentAlong hA hhd hT hH hadj
  have hCn := mem_nonisolatedComponents_of_sides hA hhd hadj.component hS
  have key : ∀ Y ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Y, ¬ IsIsolatedPt A.photonPart z := by
    rintro _ ⟨x, hx, rfl⟩ z hz hi
    exact (connectedComponentIn_subset _ _ hz).2 ⟨hi.mem, hi⟩
  have hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z := by
    rw [hf]
    rintro z (hz | hz)
    · exact key C hCn z hz
    · exact key C' h z hz
  obtain ⟨⟨z₀, hz₀, rfl⟩, hcirc, hsub⟩ := id hadj
  have hz := mem_connectedComponentIn hz₀
  have hm : (connectedComponentIn A.photonPart z₀ ∩ closure T ∩ bdPart A b).Nonempty := ⟨z₀, ⟨hz, (hsub hz).1⟩, hS.sign hz⟩
  have hy := DeSitterSideFullTurn.hyps_of hA hhd hT hTs hc hCn hm hcirc
  obtain ⟨⟨E, D, hP⟩, hon⟩ := DeSitterSideFullTurn.full_turn hA hhd hT hTs hc hiso hCn hm hcirc
  have hdeg : ¬ AnnulusFullTurn.CircleOfDegreeZero A (connectedComponentIn A.photonPart z₀) := by
    rw [AnnulusFullTurn.circleOfDegreeZero_iff ((DeSitterSide.isSidePair_iff_isDev hy hns).1 hP), not_not]
    exact hon E D hP
  exact Or.inr (HypDegreeZero.isOpenDisk_of_not_degreeZero hA hH isClosed_closure.isCompact hang hz₀ hcirc hns
    (hsub.trans inter_subset_right) hdeg)

/-- **One pair `(T, H)`, `C` without singular point, with `H` and not only `H̄`** (`bbsprop:hyphyp`, for this class). `T` is adjacent to `H` along a circle of photons `C` without singular point; `T` contains
no closed causal curve and its singular points are BTZ-like; the cone angles of `H` are `≤ 2π`; no photon has degree `≥ 4`. Then `H` is an open disc, `frontier H = C` and `H̄ = H`;
or the printed conclusion holds. -/
theorem disc_or_concl [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x)
    (hH : H ∈ A.hypRegions b) (hang : AnglesLe A H) (hadj : IsAdjacentAlong A T H C) (hns : ∀ z ∈ C, z ∉ A.sing) :
    (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C := by
  rcases shape_of_adjacent hA hhd hT hc hs hH hadj with ⟨hR, hTs⟩ | hd
  · exact (extreme_or_disc_of_annulus hA hhd hT hTs hR hc hH hadj hns hang).symm.imp_right Or.inr
  · exact Or.inr (Or.inl hd)

/-- **(1) of the roadmap** (`bbsprop:hyphyp`, for this class): one pair `(T, H)` along a circle `C` without singular point, whatever the photons at the other end of `T` are: `H̄` is an open disc or
the printed conclusion holds. The roadmap asks moreover that the components of the photons in `frontier T` be circles; this is not used. -/
theorem hyphyp_of_regular_circle [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x)
    (hH : H ∈ A.hypRegions b) (hang : AnglesLe A H) (hadj : IsAdjacentAlong A T H C) (hns : ∀ z ∈ C, z ∉ A.sing) :
    IsOpenDisk (hypCompletion A H) ∨ HyphypConcl A T C :=
  (disc_or_concl hA hhd hT hc hs hH hang hadj hns).imp_left fun ⟨h1, _, h2⟩ => h2.symm ▸ h1

/-- **The printed form of (1)**: the hypotheses of `bbsprop:hyphyp` clause by clause (`GX.HyphypNonPositive.HyphypHyps`, « `H̄` is not homeomorphic to the disk » included), `A` positive in
either convention, and the two that are not printed: the singular points of `T` are BTZ-like, and `C` has no singular point. Then the printed conclusion. -/
theorem hyphypConcl_of_hyps (h : HyphypHyps A T H C) (hpos : A.IsPositive ∨ A.IsPositiveGlue) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x)
    (hns : ∀ z ∈ C, z ∉ A.sing) : HyphypConcl A T C := by
  haveI := h.surface.compactSpace
  obtain ⟨b, hH⟩ := h.mem_hypRegions
  exact (hyphyp_of_regular_circle h.surface.isSingularHSSurface (not_highDegree_of_isCausal h.surface.isCausal) h.mem_dsRegions
    (fun ⟨γ, h1, _⟩ => h.surface.isCausal.2 ⟨γ, h1⟩) hs hH (HypDegreeZero.anglesLe_of_isPositive hH hpos) h.adjacent hns).resolve_left
      fun hD => h.completion_not_disk hD.2

end Local

/-! ## 2. The whole surface: no circle of photons has a singular point -/

section Global

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T Z Z' : Set M}

/-- **The hypotheses of (2)**: `A` a singular HS-surface on a compact `M`, no photon of degree `≥ 4`, no closed causal curve, every singular point in `dS²(Σ)` BTZ-like, the cone angles of
the hyperbolic regions `≤ 2π`, no singular point on the components of the non-isolated photons. -/
structure RegularHyps (A : SingularHSStructure M) : Prop where
  compact : CompactSpace M
  surface : IsSingularHSSurface M A
  degrees : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x
  no_ccc : ¬ A.HasCCC
  btz : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x
  angles : ∀ b, ∀ H ∈ A.hypRegions b, AnglesLe A H
  regular : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Z, z ∉ A.sing

/-- **(2) of the roadmap, first statement**: (I2) of `GX.ThierryAssembly`, `bbsprop:hyphyp` for all the pairs of regions, on a surface no circle of photons of which has a singular
point. The roadmap asks also that the components of the non-isolated photons be circles, or the cited `CompactOneManifoldInput`; neither is used, since « homeomorphic to `Circle` » is a
clause of `GX.PosposBothAssembly.IsAdjacentAlong`. -/
theorem hyphypHolds_of_regular_circles [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hang : ∀ b, ∀ H ∈ A.hypRegions b, AnglesLe A H)
    (hns : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Z, z ∉ A.sing) : ThierryAssembly.HyphypHolds A := by
  intro T hT b H hH C hadj
  obtain ⟨h1, h2⟩ := RegionShapes.region_hyps hc hs T hT
  exact hyphyp_of_regular_circle hA hhd hT h1 h2 hH (hang b H hH) hadj
    (hns C (mem_nonisolatedComponents_of_sides hA hhd hadj.component (sides_of_isAdjacentAlong hA hhd hT hH hadj)))

/-- **The four situations with the printed case (1)**: `GX.ThierryAssembly.situation` with `GX.SingularHSStructure.ThierryRegular` (the hyperbolic regions `H` are discs, l.2181–2182) in
place of the form for `H̄`. -/
def discSituation (A : SingularHSStructure M) : Fin 4 → Prop :=
  ![A.ThierryRegular, A.ThierryHoles, A.ThierryBigBang, ThierryAssembly.ThierryWhiteBlackOne A]

theorem situation_of_discSituation [CompactSpace M] (hA : IsSingularHSSurface M A) {i : Fin 4} (h : discSituation A i) :
    ThierryAssembly.situation A i := by
  fin_cases i
  · exact ThierryAssembly.regularBar_of_regular hA h
  · exact h
  · exact h
  · exact h

/-- **Case (1), with discs `H`** (l.2181–2182, l.2215–2217): two components `Z ≠ Z'` of the non-isolated photons, circles, meet the closure of one de Sitter region. The other hypotheses are those of
`thierry_of_disc_or_concl`; `h2` is the conclusion of `disc_or_concl` for every pair of adjacent regions; no condition is put on the singular points of the circles. -/
theorem thierryRegular_of_two_circles [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x)
    (h2 : ∀ T ∈ A.dsRegions, ∀ b, ∀ H ∈ A.hypRegions b, ∀ C, IsAdjacentAlong A T H C →
      (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C)
    (hT : T ∈ A.dsRegions) (hZ : Z ∈ nonisolatedComponents A.photonPart) (hZ' : Z' ∈ nonisolatedComponents A.photonPart)
    (hne : Z ≠ Z') (hm : (Z ∩ closure T).Nonempty) (hm' : (Z' ∩ closure T).Nonempty)
    (hC : Nonempty (Z ≃ₜ Circle)) (hC' : Nonempty (Z' ≃ₜ Circle)) :
    A.ThierryRegular := by
  haveI := hA.1.t2Space
  obtain ⟨hcT, hsT⟩ := RegionShapes.region_hyps hc hs T hT
  obtain ⟨b, H, hS⟩ := ThierryAssembly.sides_of_meets hA hhd hT hZ hm
  obtain ⟨b', H', hS'⟩ := ThierryAssembly.sides_of_meets hA hhd hT hZ' hm'
  have hadj : IsAdjacentAlong A T H Z := ⟨component_of_mem_nonisolatedComponents hZ, hC, subset_inter hS.closure_ds hS.closure_hyp⟩
  have hadj' : IsAdjacentAlong A T H' Z' := ⟨component_of_mem_nonisolatedComponents hZ', hC', subset_inter hS'.closure_ds hS'.closure_hyp⟩
  obtain ⟨hR, hTs⟩ : IsOpenAnnulus T ∧ T ∩ A.sing = ∅ := by
    refine (shape_of_adjacent hA hhd hT hcT hsT hS.mem_hyp hadj).resolve_right fun h => ?_
    exact hne (subsingleton_of_isOpenDisk hA (Or.inl hT) h.1 ⟨hZ, hm⟩ ⟨hZ', hm'⟩)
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
  have hno : ∀ x ∈ T, ¬ A.IsBTZLikeAt x := fun x hx ⟨_, _, _, h, _⟩ => (hTs ▸ (⟨hx, h.mem_sing⟩ : x ∈ T ∩ A.sing) : x ∈ (∅ : Set M))
  -- the two signs occur
  have hsign : ∀ c : Bool, c = b ∨ c = b' := by
    have key : ∀ c, (frontier T ∩ bdPart A c).Nonempty → c = b ∨ c = b' := by
      rintro c ⟨z, hz, hzc⟩
      rw [hf] at hz
      rcases hz with hz | hz
      · exact Or.inl (bdPart_sign_unique (hadj.subset_photonPart hz) hzc (hS.sign hz))
      · exact Or.inr (bdPart_sign_unique (hadj'.subset_photonPart hz) hzc (hS'.sign hz))
    obtain ⟨hp, hq⟩ := LeafEndsNoTachyon.dsEnds_of_dsPart hA hc hs T hT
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

/-- **An implication, not a proof of the theorem** (l.2176–2193): from the pairs to the surface. `M` compact and connected, no closed causal curve, no photon of degree `≥ 4`, the singular points in `dS²(Σ)` BTZ-like, the
components of the non-isolated photons homeomorphic to `Circle`, and, as a hypothesis (`h2`), the conclusion of `disc_or_concl` for every pair of adjacent regions. Then at most one hyperbolic region of
each sign, and exactly one of the situations, not the fourth; case (1) with the discs `H` themselves. No condition is put on the singular points of the circles. -/
theorem thierry_of_disc_or_concl [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x)
    (h2 : ∀ T ∈ A.dsRegions, ∀ b, ∀ H ∈ A.hypRegions b, ∀ C, IsAdjacentAlong A T H C →
      (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) :
    A.AtMostOneHypRegion ∧ (∃! i, discSituation A i) ∧ ¬ discSituation A 3 := by
  have h1 := RegionShapes.dsShapes_of_circles hA hhd (RegionShapes.region_hyps hc hs) hC
  have h4 : ¬ discSituation A 3 := fun h =>
    RegionShapes.not_whiteBlack hA hhd hc hs (ThierryAssembly.ThierryWhiteBlackOne.whiteBlack h)
  suffices h : A.AtMostOneHypRegion ∧ ∃ i, discSituation A i by
    obtain ⟨h, i, hi⟩ := h
    exact ⟨h, ⟨i, hi, fun j hj => ThierryAssembly.situation_unique (situation_of_discSituation hA hj)
      (situation_of_discSituation hA hi)⟩, h4⟩
  by_cases hP : ∀ T ∈ A.dsRegions, {Z ∈ nonisolatedComponents A.photonPart | (Z ∩ closure T).Nonempty}.Subsingleton
  · refine ⟨(atMostOneHypRegion_of_subsingleton hA hhd hP).1, ?_⟩
    rcases A.dsRegions.eq_empty_or_nonempty with hds | hds
    · exact ⟨2, (thierryBigBang_of_dsRegions_eq_empty hA hhd hds).1⟩
    obtain ⟨T, hT⟩ := id hds
    obtain ⟨hcT, hsT⟩ := RegionShapes.region_hyps hc hs T hT
    obtain ⟨_, _, b, H, hS⟩ := RegionShapes.exists_hypRegion hA hhd hT hcT hsT
    have hH := hS.mem_hyp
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
  · push Not at hP
    obtain ⟨T, hT, hns'⟩ := hP
    obtain ⟨Z, ⟨hZ, hm⟩, Z', ⟨hZ', hm'⟩, hne⟩ := hns'
    have h := thierryRegular_of_two_circles hA hhd hc hs h2 hT hZ hZ' hne hm hm' (hC Z hZ) (hC Z' hZ')
    refine ⟨?_, 0, h⟩
    obtain ⟨U, Vm, Vp, -, hm, hp, -⟩ := h
    intro b
    cases b
    · rw [hm]; exact subsingleton_singleton
    · rw [hp]; exact subsingleton_singleton

/-- **The conclusion of the theorem for this class only, circles given** (l.2176–2193): under the hypotheses of `hyphypHolds_of_regular_circles`, `M` connected and the components of the non-isolated
photons homeomorphic to `Circle`. At most one hyperbolic region of each sign, and exactly one of the situations, not the fourth; case (1) with the discs `H` themselves. -/
theorem thierry_of_circles [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hang : ∀ b, ∀ H ∈ A.hypRegions b, AnglesLe A H)
    (hns : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Z, z ∉ A.sing)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) :
    A.AtMostOneHypRegion ∧ (∃! i, discSituation A i) ∧ ¬ discSituation A 3 :=
  thierry_of_disc_or_concl hA hhd hc hs (fun T hT b H hH C hadj =>
    have h := RegionShapes.region_hyps hc hs T hT
    disc_or_concl hA hhd hT h.1 h.2 hH (hang b H hH) hadj
      (hns C (mem_nonisolatedComponents_of_sides hA hhd hadj.component (sides_of_isAdjacentAlong hA hhd hT hH hadj)))) hC

/-- **For the class the two forms of case (1) agree**: each situation of `GX.ThierryAssembly.situation` is the one of `discSituation`. In case (1) the discs are the hyperbolic regions `H`. -/
theorem situation_iff [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hang : ∀ b, ∀ H ∈ A.hypRegions b, AnglesLe A H)
    (hns : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Z, z ∉ A.sing)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) (i : Fin 4) :
    ThierryAssembly.situation A i ↔ discSituation A i := by
  refine ⟨fun h => ?_, situation_of_discSituation hA⟩
  obtain ⟨-, ⟨j, hj, -⟩, -⟩ := thierry_of_circles hA hhd hc hs hang hns hC
  exact ThierryAssembly.situation_unique h (situation_of_discSituation hA hj) ▸ hj

/-- **(2) of the roadmap, second statement**: given the cited classification of compact connected 1-manifolds (`CompactOneManifoldInput`, DEC-295), the conclusion of
`GX.RegionShapes.thierry_of_hyphyp` without its hypothesis (I2). -/
theorem thierry_of_input [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hang : ∀ b, ∀ H ∈ A.hypRegions b, AnglesLe A H)
    (hns : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Z, z ∉ A.sing) (hI : CompactOneManifoldInput.{u}) :
    A.AtMostOneHypRegion ∧ (∃! i, ThierryAssembly.situation A i) ∧ ¬ ThierryAssembly.situation A 3 :=
  RegionShapes.thierry_of_hyphyp hA hhd hc hs hI (hyphypHolds_of_regular_circles hA hhd hc hs hang hns)

/-- `thierry_of_input` with case (1) for the discs `H`. -/
theorem thierry_disc_of_input [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hang : ∀ b, ∀ H ∈ A.hypRegions b, AnglesLe A H)
    (hns : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Z, z ∉ A.sing) (hI : CompactOneManifoldInput.{u}) :
    A.AtMostOneHypRegion ∧ (∃! i, discSituation A i) ∧ ¬ discSituation A 3 := by
  haveI := hA.1.t2Space
  exact thierry_of_circles hA hhd hc hs hang hns fun Z hZ => ((hA.photonPart_global hhd hI).2.2.2.2.2.2 Z hZ).2.2

/-- **The class contains the surfaces of l.1862, positive in either convention, on two conditions that are not printed**: the singular points in `dS²(Σ)` are BTZ-like, and no component of
the non-isolated photons has a singular point. -/
theorem RegularHyps.of_isPositive (hS : IsClosedCausalHSSurface A) (hpos : A.IsPositive ∨ A.IsPositiveGlue)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hns : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Z, z ∉ A.sing) :
    RegularHyps A :=
  ⟨hS.compactSpace, hS.isSingularHSSurface, not_highDegree_of_isCausal hS.isCausal, hS.isCausal.2, hs,
    fun _ _ hH => HypDegreeZero.anglesLe_of_isPositive hH hpos, hns⟩

/-- `hyphypHolds_of_regular_circles`, from the structure. -/
theorem RegularHyps.hyphypHolds (h : RegularHyps A) : ThierryAssembly.HyphypHolds A := by
  haveI := h.compact
  exact hyphypHolds_of_regular_circles h.surface h.degrees h.no_ccc h.btz h.angles h.regular

/-- `thierry_of_circles`, from the structure. -/
theorem RegularHyps.thierry [ConnectedSpace M] (h : RegularHyps A)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) :
    A.AtMostOneHypRegion ∧ (∃! i, discSituation A i) ∧ ¬ discSituation A 3 := by
  haveI := h.compact
  exact thierry_of_circles h.surface h.degrees h.no_ccc h.btz h.angles h.regular hC

/-- **The hypotheses are not void**: if the components of the non-isolated photons are circles and there is a de Sitter region, some `T` and `H` are adjacent along some `C`. -/
theorem RegularHyps.exists_adjacent (h : RegularHyps A) (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle))
    (hT : T ∈ A.dsRegions) : ∃ b, ∃ H ∈ A.hypRegions b, ∃ C, IsAdjacentAlong A T H C := by
  haveI := h.compact
  haveI := h.surface.1.t2Space
  obtain ⟨h1, h2⟩ := RegionShapes.region_hyps h.no_ccc h.btz T hT
  obtain ⟨Z, hZ, b, H, hS⟩ := RegionShapes.exists_hypRegion h.surface h.degrees hT h1 h2
  exact ⟨b, H, hS.mem_hyp, Z, component_of_mem_nonisolatedComponents hZ, hC Z hZ, subset_inter hS.closure_ds hS.closure_hyp⟩

end Global

/-! ## 3. Instances of (2): `HS²`, elliptic, BTZ-like and extreme BTZ-like suspensions -/

section Instances

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Everything at once**, for the instances: the hypotheses of (2) with circles; the printed ones (closed, connected, causal, positive in both conventions); an adjacent pair; and
the conclusions of `hyphypHolds_of_regular_circles` and `thierry_of_circles`. -/
structure Example {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) (i : Fin 4) : Prop where
  hyps : RegularHyps A
  circles : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)
  surface : IsClosedCausalHSSurface A
  isPositive : A.IsPositive
  isPositiveGlue : A.IsPositiveGlue
  adjacent : ∃ T ∈ A.dsRegions, ∃ b, ∃ H ∈ A.hypRegions b, ∃ C, IsAdjacentAlong A T H C
  hyphyp : ThierryAssembly.HyphypHolds A
  thierry : A.AtMostOneHypRegion ∧ (∃! i, discSituation A i) ∧ ¬ discSituation A 3
  situation : discSituation A i

theorem Example.mk' {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {i : Fin 4} (hS : IsClosedCausalHSSurface A)
    (hp : A.IsPositive) (hp' : A.IsPositiveGlue) (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x)
    (hns : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Z, z ∉ A.sing)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) {T : Set M} (hT : T ∈ A.dsRegions)
    (hi : discSituation A i) : Example A i := by
  have h := RegularHyps.of_isPositive hS (Or.inl hp) hs hns
  haveI := hS.connectedSpace
  exact ⟨h, hC, hS, hp, hp', ⟨T, hT, h.exists_adjacent hC hT⟩, h.hyphypHolds, h.thierry hC, hi⟩

/-- **Instance `HS²`**, situation (1); `dS²` is adjacent to `ℍ²_b` along `∂ℍ²_b`, both signs `b`. -/
theorem instance_hs2 : Example (SingularHSStructure.ofHSSurface (HS 2)) 0 ∧
    ∀ b, IsAdjacentAlong (SingularHSStructure.ofHSSurface (HS 2)) (HS.piece 2 .deSitter) (HS.piece 2 (hypPiece b)) (HS.piece 2 (bdPiece b)) := by
  obtain ⟨-, -, -, h1, h2, -, h3⟩ := SingularHSStructure.hs2_thierryRegular
  obtain ⟨-, -, -, -, -, -, hC⟩ := photonPart_global_hs2
  refine ⟨Example.mk' ThierryAssembly.inputs_hs2.1.surface h1 h2 (fun x hx => absurd hx (notMem_empty x))
    (fun _ _ z _ hz => notMem_empty z hz) hC (T := HS.piece 2 .deSitter) (by
      rw [SingularHSStructure.dsRegions_ofHSSurface_hs2]; rfl) h3, fun b => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, h⟩ := HypDegreeZero.instance_hs2_adjacent b
  exact h

/-- **On the suspension of a circle over a point that is not light-like the photons are regular.** -/
theorem photon_regular (Δ : C.DevData) (hq : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) ≠ 0) :
    ∀ x ∈ Δ.suspStructure.photonPart, x ∉ Δ.suspStructure.sing := fun x hx hs => by
  haveI := C.nonempty
  have h1 := (SingularHSStructure.mem_photonPart_iff_of_mem_sing hs).1 hx
  have h2 : x ∈ BiSusp.poles L := hs
  rw [BiSusp.poles_eq] at h2
  rcases h2 with rfl | rfl
  · exact hq ((HS.minkQ_eq_zero_iff_mem_bd _).2 (h1 L inferInstance C Δ.isApexLink_north))
  · refine hq ?_
    have h3 := (HS.minkQ_eq_zero_iff_mem_bd _).2 (h1 L inferInstance C.antipode Δ.isApexLink_south)
    rwa [show C.antipode.pt = -C.pt from rfl, coe_neg_sphere, Causal.Flat.minkQ_neg] at h3

/-- A component of the non-isolated photons consists of photons. -/
theorem subset_photonPart_of_mem {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {Z : Set M}
    (hZ : Z ∈ nonisolatedComponents A.photonPart) : Z ⊆ A.photonPart := by
  obtain ⟨x, -, rfl⟩ := hZ
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- **Instance with cone points: the suspension of an elliptic circle, every cone angle `θ ∈ ]0, 2π[`**, situation (1): `p̄ ∈ ℍ²₊(Σ)` and `−p̄ ∈ ℍ²₋(Σ)` are cone points of angle `θ`. -/
theorem instance_elliptic {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < 2 * Real.pi) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI := C.nonempty
      C.coneAngle = θ ∧ Δ.suspStructure.IsApexLink (BiSusp.north L) C ∧ Δ.suspStructure.IsApexLink (BiSusp.south L) C.antipode ∧
        C.antipode.coneAngle = θ ∧ BiSusp.north L ∈ Δ.suspStructure.hypPart true ∧ BiSusp.south L ∈ Δ.suspStructure.hypPart false ∧
        Example Δ.suspStructure 0 := by
  obtain ⟨L, _, C, Δ, hpt, hang, hA, hcpt, hsing, ⟨T, hT⟩, -⟩ := LeafEndsRegular.leaf_ends_elliptic hθ0
  haveI := hA.1.t2Space
  haveI := hcpt
  haveI := C.nonempty
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := true) hpt
  obtain ⟨-, hcon, -, -⟩ := LeafEndsNoTachyon.susp_basic Δ
  haveI := hcon
  have hreg : ¬ C.IsRegular := fun h => by
    rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp, hang] at h
    exact hθ.ne h
  have hty := LeafEndsNoTachyon.hyps_susp Δ (Or.inl hp.le)
  have hdeg : ∀ x ∈ Δ.suspStructure.sing, ¬ Δ.suspStructure.HasHighDegreeAt x := by
    obtain ⟨b, hb⟩ := GammaLinkCircle.exists_linkType_eq_timelike hp
    exact Δ.not_hasHighDegreeAt (by rw [hb]; simp [LinkType.IsHighDegree])
  have hN : BiSusp.north L ∈ Δ.suspStructure.hypPart true := Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hpt⟩
  have hS : BiSusp.south L ∈ Δ.suspStructure.hypPart false :=
    Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, HS.neg_mem_hypMinus_iff.2 hpt⟩
  have hns := photon_regular Δ hp.ne
  have hC : ∀ Z ∈ nonisolatedComponents Δ.suspStructure.photonPart, Nonempty (Z ≃ₜ Circle) := fun Z hZ => by
    obtain ⟨z, hz, rfl⟩ := component_of_mem_nonisolatedComponents hZ
    exact AnnulusFullTurn.isCircle_component Δ hp hz hns
  have hS' : IsClosedCausalHSSurface Δ.suspStructure := ⟨hA, hcpt, hcon, hdeg, hty.no_ccc⟩
  have h1 : Δ.suspStructure.IsPositive := Δ.isPositive_iff.2 ((GammaLinkCircle.isPositive_iff_of_timelike hp hreg).2 (hang ▸ hθ))
  have h2 : Δ.suspStructure.IsPositiveGlue :=
    Δ.isPositiveGlue_iff.2 ((GammaLinkCircle.isPositiveGlue_iff_of_timelike hp hreg).2 (hang ▸ hθ))
  have hns' : ∀ Z ∈ nonisolatedComponents Δ.suspStructure.photonPart, ∀ z ∈ Z, z ∉ Δ.suspStructure.sing :=
    fun Z hZ z hz => hns z (subset_photonPart_of_mem hZ hz)
  have h := RegularHyps.of_isPositive hS' (Or.inl h1) hty.btz hns'
  obtain ⟨-, ⟨i, hi, -⟩, h3⟩ := h.thierry hC
  -- both signs occur, and there is a de Sitter region
  have hi0 : i = 0 := by
    have e1 : (Δ.suspStructure.hypRegions true).Nonempty := ⟨_, _, hN, rfl⟩
    have e2 : (Δ.suspStructure.hypRegions false).Nonempty := ⟨_, _, hS, rfl⟩
    fin_cases i
    · rfl
    · rcases (show Δ.suspStructure.ThierryHoles from hi).1 with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h e1.ne_empty
      · exact absurd h e2.ne_empty
    · obtain ⟨b, h, -⟩ := (show Δ.suspStructure.ThierryBigBang from hi)
      exact absurd (h ▸ hT) (notMem_empty T)
    · exact absurd hi h3
  exact ⟨L, inferInstance, C, Δ, hang, Δ.isApexLink_north, Δ.isApexLink_south, by rw [C.coneAngle_antipode, hang], hN, hS,
    Example.mk' hS' h1 h2 hty.btz hns' hC hT (hi0 ▸ hi)⟩

/-- **The circles of photons of the suspension of a BTZ-like circle**: every component of the non-isolated photons is homeomorphic to `Circle`. The cited input is not used. -/
theorem circles_btz (Δ : C.DevData) {ε : Bool} (hC : C.HasType (GammaLinkCircle.btzType ε)) :
    ∀ Z ∈ nonisolatedComponents Δ.suspStructure.photonPart, Nonempty (Z ≃ₜ Circle) := by
  haveI := C.nonempty
  haveI := Δ.isSingularHSSurface.1.t2Space
  have hπ := Real.pi_pos
  obtain ⟨G, -, -, hds, hhyp, hhypn⟩ := Δ.exists_thierry_parts hC
  have φ : L ≃ₜ Circle := Classical.choice C.isCircle
  haveI : ConnectedSpace L := φ.symm.surjective.connectedSpace φ.symm.continuous
  have hphot : Δ.suspStructure.photonPart = {y | BiSusp.ht (G y) = Real.pi / 4 ∨ BiSusp.ht (G y) = 3 * Real.pi / 4} := by
    have hh : Δ.suspStructure.hypPart true ∪ Δ.suspStructure.hypPart false =
        G ⁻¹' {y | Real.pi / 4 < BiSusp.ht y ∧ BiSusp.ht y < 3 * Real.pi / 4} := by
      cases ε
      · rw [show Δ.suspStructure.hypPart true = ∅ from hhypn, ← hhyp, empty_union]
      · rw [show Δ.suspStructure.hypPart false = ∅ from hhypn, ← hhyp, union_empty]
    ext y
    rw [SingularHSStructure.photonPart, hh, hds]
    simp only [mem_compl_iff, mem_union, mem_preimage, mem_setOf_eq, not_or, not_and, not_lt]
    constructor
    · rintro ⟨h, h', h''⟩
      rcases h'.eq_or_lt with e | e
      · exact Or.inl e.symm
      · exact Or.inr (le_antisymm h'' (h e))
    · rintro (h | h)
      · exact ⟨fun h' => absurd h'.ne' (by rw [h]; exact fun e => e rfl), h.ge, by linarith⟩
      · exact ⟨fun _ => h.ge, by linarith, h.le⟩
  intro Z hZ
  obtain ⟨z, hz, rfl⟩ := component_of_mem_nonisolatedComponents hZ
  have key : ∀ c, (c = Real.pi / 4 ∨ c = 3 * Real.pi / 4) → BiSusp.ht (G z) = c →
      Nonempty (connectedComponentIn Δ.suspStructure.photonPart z ≃ₜ Circle) := fun c hc hzc => by
    have hc' : c ∈ Ioo (0 : ℝ) Real.pi := by rcases hc with rfl | rfl <;> constructor <;> linarith
    obtain ⟨x, -, hx⟩ := component_level G (F := {Real.pi / 4, 3 * Real.pi / 4}) (Set.toFinite _).countable
      (P := Δ.suspStructure.photonPart) (fun y hy => by rw [hphot] at hy; exact hy) hc' (fun y hy => by
        rw [hphot]; have h : BiSusp.ht (G y) = c := hy; exact hc.imp (h.trans ·) (h.trans ·))
    have hzx : z ∈ connectedComponentIn Δ.suspStructure.photonPart x := hx ▸ hzc
    rw [← connectedComponentIn_eq hzx, ← hx]
    exact nonempty_level_circle φ G hc'
  rw [hphot] at hz
  exact hz.elim (fun h => key _ (Or.inl rfl) h) fun h => key _ (Or.inr rfl) h

/-- **Instance: the suspension of every BTZ-like circle**, situation (2); the second alternative of `disc_or_concl`, with `T` a disc (`GX.HyphypNonPositive.btz_hyphyp`). For
some `T`, `H`, `Z` all the hypotheses of `hyphypConcl_of_hyps` hold at once; `H̄` is not homeomorphic to the disc. -/
theorem instance_btz (Δ : C.DevData) {ε : Bool} (hC : C.HasType (GammaLinkCircle.btzType ε)) :
    Example Δ.suspStructure 1 ∧ ∃ T H Z : Set (BiSusp L), HyphypHyps Δ.suspStructure T H Z ∧
      (∀ x ∈ T ∩ Δ.suspStructure.sing, Δ.suspStructure.IsBTZLikeAt x) ∧ (∀ z ∈ Z, z ∉ Δ.suspStructure.sing) ∧ IsOpenDisk T := by
  haveI := C.nonempty
  obtain ⟨h1, h2, T, H, Z, h, -, h3, -⟩ := btz_hyphyp Δ hC
  have hq : 0 < Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) := (GammaLinkCircle.btz_data (GammaLinkCircle.hasType_btzType_or hC)).1
  have hty := LeafEndsNoTachyon.hyps_susp Δ (Or.inr (by
    cases ε
    · exact Or.inr (GammaLinkCircle.hasType_iff.1 hC)
    · exact Or.inl (GammaLinkCircle.hasType_iff.1 hC)))
  exact ⟨Example.mk' h.surface h1 h2 hty.btz (fun Z hZ z hz => photon_regular Δ hq.ne' z (subset_photonPart_of_mem hZ hz))
    (circles_btz Δ hC) h.mem_dsRegions (ThierryAssembly.inputs_btz Δ hC).2, T, H, Z, h,
    fun x hx => hty.btz x hx.2 (dsRegions_subset h.mem_dsRegions hx.1), fun z hz => photon_regular Δ hq.ne' z (h.adjacent.subset_photonPart hz), h3.1⟩

/-- **Instance: the suspension of every extreme BTZ-like circle**, situation (2). `Z` is the one component of the non-isolated photons, `p̄` is extreme BTZ-like and `frontier T` is the
disjoint union of `Z` and `p̄`, the second printed alternative; `H̄ ≠ H`, so the first alternative of `disc_or_concl` fails (`H̄ = insert (−p̄) H` and `−p̄` is cuspidal: `GX.HyphypNonPositive.extreme_hyphyp`). -/
theorem instance_extreme (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    haveI := C.nonempty
    Example Δ.suspStructure 1 ∧ ∃ T ∈ Δ.suspStructure.dsRegions, ∃ H ∈ Δ.suspStructure.hypRegions (!b), ∃ Z, IsAdjacentAlong Δ.suspStructure T H Z ∧
      nonisolatedComponents Δ.suspStructure.photonPart = {Z} ∧ BiSusp.north L ∉ Z ∧ Δ.suspStructure.IsExtremeBTZLikeAt (BiSusp.north L) ∧
      frontier T = insert (BiSusp.north L) Z ∧ hypCompletion Δ.suspStructure H ≠ H := by
  haveI := C.nonempty
  obtain ⟨h1, h2, h3, T, H, Z, hT, ⟨hH, -⟩, hadj, ⟨hNZ, hext, hf⟩, -, hSH, ⟨C', hC', hcu⟩, hbar, -⟩ := extreme_hyphyp Δ hC
  have hA := h3.isSingularHSSurface
  haveI := hA.1.t2Space
  have hhd := not_highDegree_of_isCausal h3.isCausal
  have hTm : T ∈ Δ.suspStructure.dsRegions := by rw [hT]; rfl
  have hHm : H ∈ Δ.suspStructure.hypRegions (!b) := by rw [hH]; rfl
  have hZn := mem_nonisolatedComponents_of_sides hA hhd hadj.component (sides_of_isAdjacentAlong hA hhd hTm hHm hadj)
  have hone : nonisolatedComponents Δ.suspStructure.photonPart = {Z} := by
    refine subset_antisymm (fun Y hY => ?_) (singleton_subset_iff.2 hZn)
    obtain ⟨c, T', K, hS⟩ := component_sides hA hhd hY
    obtain rfl : T' = T := by have := hS.mem_ds; rw [hT] at this; exact this
    obtain ⟨z, hz, hz'⟩ := id hY
    have hzY : z ∈ Y := hz' ▸ mem_connectedComponentIn hz
    have hzf : z ∈ frontier T' := IsRegion.subset_frontier hA (Or.inl hTm) (singleton_subset_iff.2 hz.1)
      (singleton_subset_iff.2 (hS.closure_ds hzY)) rfl
    rw [hf] at hzf
    rcases hzf with rfl | hzf
    · exact absurd ⟨hz.1, ThierryAssembly.isIsolatedPt_of_isExtremeBTZLikeAt hext⟩ hz.2
    · obtain ⟨y, -, rfl⟩ := hadj.component
      obtain ⟨y', -, rfl⟩ := component_of_mem_nonisolatedComponents hY
      exact (connectedComponentIn_eq hzY).trans (connectedComponentIn_eq hzf).symm
  have hSZ : BiSusp.south L ∉ Z := fun h => by
    obtain ⟨z, hz, hz'⟩ := id hZn
    have : BiSusp.south L ∈ connectedComponentIn (Δ.suspStructure.photonPart \ isolatedPts Δ.suspStructure.photonPart) z := hz' ▸ h
    have hs := connectedComponentIn_subset _ _ this
    exact hs.2 ⟨hs.1, hC'.photon_isolated_of_cuspExtreme ⟨!b, Or.inl rfl⟩ hcu⟩
  have hns : ∀ Y ∈ nonisolatedComponents Δ.suspStructure.photonPart, ∀ z ∈ Y, z ∉ Δ.suspStructure.sing := fun Y hY z hz hs => by
    rw [hone] at hY
    obtain rfl : Y = Z := hY
    have h4 : z ∈ BiSusp.poles L := hs
    rw [BiSusp.poles_eq] at h4
    rcases h4 with rfl | rfl
    · exact hNZ hz
    · exact hSZ hz
  have hty := LeafEndsNoTachyon.hyps_susp Δ (Or.inl (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1.le)
  exact ⟨Example.mk' h3 h1 h2 hty.btz hns (fun Y hY => by rw [hone] at hY; exact (show Y = Z from hY) ▸ hadj.circle) hTm
    (ThierryAssembly.inputs_extreme Δ hC).2, T, hTm, H, hHm, Z, hadj, hone, hNZ, hext, hf,
    fun h => hSH (h ▸ hbar ▸ mem_insert _ _)⟩

/-- **The BTZ-like and extreme BTZ-like circles exist**, of both signs. -/
theorem exists_instances (b : Bool) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (GammaLinkCircle.btzType b) ∧ Example Δ.suspStructure 1) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (.extremeBTZ b) ∧ Example Δ.suspStructure 1 := by
  obtain ⟨L, _, C, Δ, hC, -⟩ := exists_btz_hyphyp b
  obtain ⟨L', _, C', Δ', hC', -⟩ := exists_extreme_hyphyp b
  exact ⟨⟨L, inferInstance, C, Δ, hC, (instance_btz Δ hC).1⟩, L', inferInstance, C', Δ', hC', (instance_extreme Δ' hC').1⟩

end Instances

/-! ## 4. An instance of (1) with a singular point on `C′`: a photon of `HS²` declared singular -/

section Declared

open GX.LeafExtended (declareAt declareAt_sing mem_atlas_declareAt)

variable {M : Type*} [TopologicalSpace M] [T1Space M] {A : SingularHSStructure M} {x : M}

/-- **The parts of `Σ` do not change** when a regular point is declared singular, on a surface without singular point (`GX.HypDegreeZero.parts_declareAt` is the case of a point of
`ℍ²±(Σ)`). -/
theorem parts_declareAt (hs : A.sing = ∅) (x : M) :
    (∀ b, (declareAt A x).hypPart b = A.hypPart b) ∧ (declareAt A x).dsPart = A.dsPart ∧ (declareAt A x).photonPart = A.photonPart := by
  obtain ⟨e, he, hxe⟩ := A.exists_chart (x := x) (by rw [hs]; exact notMem_empty x)
  have hl := HypDegreeZero.isApexLink_declareAt he hxe
  have key : ∀ P, (declareAt A x).regPiece P ∪ (declareAt A x).singPiece P = A.regPiece P ∪ A.singPiece P := fun P => by
    have h0 : A.singPiece P = ∅ := subset_empty_iff.1 (hs ▸ A.singPiece_subset_sing P)
    rw [h0, union_empty]
    ext y
    constructor
    · rintro (⟨e₁, he₁, hy, hd⟩ | ⟨L, _, C, hC, hd⟩)
      · obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he₁
        rw [hes] at hy
        exact ⟨e₀, he₀, hy.1, by rwa [← hee]⟩
      · have hy := hC.mem_sing
        rw [declareAt_sing, hs, empty_union, mem_singleton_iff] at hy
        subst hy
        refine ⟨e, he, hxe, ?_⟩
        rw [HS.mem_piece_iff_region] at hd ⊢
        rw [← hd, hl.region_eq_all hC]; rfl
    · rintro ⟨e₀, he₀, hy, hd⟩
      by_cases hyx : y = x
      · subst hyx
        exact Or.inr ⟨_, inferInstance, _, HypDegreeZero.isApexLink_declareAt he₀ hy, hd⟩
      · exact Or.inl ⟨_, ⟨e₀, he₀, rfl⟩, by
          rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hy, hyx⟩, hd⟩
  have h1 : ∀ b, (declareAt A x).hypPart b = A.hypPart b := fun b => key _
  have h2 : (declareAt A x).dsPart = A.dsPart := key .deSitter
  exact ⟨h1, h2, by rw [SingularHSStructure.photonPart, SingularHSStructure.photonPart, h1, h1, h2]⟩

/-- `HS²` with any one point declared singular has no closed causal curve. -/
theorem declareAt_hs2_no_ccc (σ : HS 2) : ¬ (declareAt (SingularHSStructure.ofHSSurface (HS 2)) σ).HasCCC := by
  have key : ∀ e ∈ (declareAt (SingularHSStructure.ofHSSurface (HS 2)) σ).atlas, ∀ τ, e τ = τ := fun e he τ => by
    obtain ⟨e₀, he₀, h, -⟩ := mem_atlas_declareAt he
    rw [h, SingularHSStructure.mem_atlas_ofHSSurface_hs2.1 he₀]; rfl
  exact SingularHSStructure.not_hasCCC_of_timeFunction _ (dsTime (mink3 1 0 0))
    (fun e he e' he' x _ _ => by rw [key e he, key e' he']) fun _ _ h => dsTime_mono isFutureTimelike_et h

/-- **Instance of (1) with a singular point on `C′`**, both signs `b`: `HS²` with one point `σ` of `∂ℍ²_b` declared singular, `T = dS²`, `H = ℍ²` of the other sign, `C = ∂ℍ²` of the other
sign, `C′ = ∂ℍ²_b ∋ σ`. All the hypotheses of `disc_or_concl` at once, the components of the non-isolated photons are circles too, and the first alternative holds. `closure T` contains the singular
point `σ`, on a component of the non-isolated photons in `frontier T`: so neither `GX.HypDegreeZero.isOpenDisk_of_adjacent` nor (2) applies. The link of `σ` is regular, of type `.trivialHolonomy 2`. -/
theorem instance_declared (b : Bool) {σ : HS 2} (hσ : σ ∈ HS.piece 2 (bdPiece b)) :
    let A := declareAt (SingularHSStructure.ofHSSurface (HS 2)) σ
    let T := HS.piece 2 .deSitter
    let H := HS.piece 2 (hypPiece !b)
    let C := HS.piece 2 (bdPiece !b)
    CompactSpace (HS 2) ∧ IsSingularHSSurface (HS 2) A ∧ (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧ T ∈ A.dsRegions ∧
      (¬ ∃ γ : ℝ → HS 2, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧ (∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) ∧ H ∈ A.hypRegions (!b) ∧
      AnglesLe A H ∧ IsAdjacentAlong A T H C ∧ (∀ z ∈ C, z ∉ A.sing) ∧ (∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) ∧
      (A.sing = {σ} ∧ HS.piece 2 (bdPiece b) ∈ nonisolatedComponents A.photonPart ∧ HS.piece 2 (bdPiece b) ⊆ frontier T ∧
        A.IsApexLink σ (GammaLinkCircle.regular σ) ∧ (GammaLinkCircle.regular σ).HasType (.trivialHolonomy 2)) ∧
      IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H := by
  intro A T H C
  set A₀ := SingularHSStructure.ofHSSurface (HS 2) with hA₀
  obtain ⟨p1, p2, p3⟩ := parts_declareAt (A := A₀) rfl σ
  have hds : A.dsRegions = A₀.dsRegions := by
    show {U | ∃ x ∈ A.dsPart, U = connectedComponentIn A.dsPart x} = {U | ∃ x ∈ A₀.dsPart, U = connectedComponentIn A₀.dsPart x}
    rw [p2]
  have hhy : ∀ c, A.hypRegions c = A₀.hypRegions c := fun c => by
    show {U | ∃ x ∈ A.hypPart c, U = connectedComponentIn (A.hypPart c) x} = {U | ∃ x ∈ A₀.hypPart c, U = connectedComponentIn (A₀.hypPart c) x}
    rw [p1]
  have hsing : A.sing = {σ} := by rw [declareAt_sing]; exact empty_union _
  have hreg : HS.region σ ≠ .hypPlus ∧ HS.region σ ≠ .hypMinus := by
    rw [HS.region_eq_of_mem hσ]; cases b <;> exact ⟨by decide, by decide⟩
  have hty := hasType_regular hreg
  obtain ⟨e, he, hxe⟩ := A₀.exists_chart (x := σ) (notMem_empty σ)
  have hl : A.IsApexLink σ (GammaLinkCircle.regular σ) := by
    have := HypDegreeZero.isApexLink_declareAt he hxe
    rwa [show e σ = σ by rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2.1 he]; rfl] at this
  have hA : IsSingularHSSurface (HS 2) A := by
    refine ⟨isTopologicalSurface_hs2, ?_, fun y hy => ?_⟩
    · rw [hsing]; infer_instance
    · rw [hsing, mem_singleton_iff] at hy
      subst hy
      obtain ⟨Δ, φ, h3, h4, -⟩ := hl
      exact ⟨_, inferInstance, _, Δ, φ, h3, h4⟩
  have hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x := by
    rintro x hx - ⟨L, _, K, hK, h⟩
    rw [hsing, mem_singleton_iff] at hx
    subst hx
    rw [hl.linkType_eq hK, GammaLinkCircle.hasType_iff.1 hty] at h
    simp [LinkType.IsHighDegree] at h
  have hdis : ∀ {P P' : HSPiece} {τ : HS 2}, P ≠ P' → τ ∈ HS.piece 2 P → τ ∉ HS.piece 2 P' := fun h h1 h2 =>
    disjoint_left.1 (HS.pairwise_disjoint_piece h) h1 h2
  have hT : T ∈ A.dsRegions := by rw [hds, SingularHSStructure.dsRegions_ofHSSurface_hs2]; rfl
  have hH : H ∈ A.hypRegions (!b) := by rw [hhy, SingularHSStructure.hypRegions_ofHSSurface_hs2]; rfl
  have hc : ¬ ∃ γ : ℝ → HS 2, A.IsClosedCausalCurve γ ∧ range γ ⊆ T := fun ⟨γ, h, _⟩ => declareAt_hs2_no_ccc σ ⟨γ, h⟩
  have hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x := by
    rintro x ⟨hx, hx'⟩
    rw [hsing, mem_singleton_iff] at hx'
    subst hx'
    exact absurd hx (hdis (by cases b <;> decide) hσ)
  have hang : AnglesLe A H := by
    rintro x ⟨hx, hx'⟩
    rw [hsing, mem_singleton_iff] at hx'
    subst hx'
    exact absurd hx (hdis (by cases b <;> decide) hσ)
  have hadj : IsAdjacentAlong A T H C := by
    obtain ⟨⟨z, hz, hZ⟩, h2, h3⟩ := instance_hs2.2 (!b)
    exact ⟨⟨z, by rw [p3]; exact hz, by rw [p3]; exact hZ⟩, h2, h3⟩
  have hns : ∀ z ∈ C, z ∉ A.sing := by
    intro z hz hz'
    rw [hsing, mem_singleton_iff] at hz'
    subst hz'
    exact hdis (by cases b <;> decide) hσ hz
  obtain ⟨-, -, -, -, hN, -, hcirc⟩ := photonPart_global_hs2
  have hN' : HS.piece 2 (bdPiece b) ∈ nonisolatedComponents A.photonPart := by
    rw [p3, hN]; cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨-, -, -, hSb⟩ := hs2_sides b
  have hfr : HS.piece 2 (bdPiece b) ⊆ frontier T :=
    IsRegion.subset_frontier hA (Or.inl hT) (subset_photonPart_of_mem hN') hSb.closure_ds
  have hno : ¬ HyphypConcl A T C := by
    refine not_hyphypConcl (fun x => ?_) T C
    have key : ∀ {L : Type} [TopologicalSpace L] {K : GammaLinkCircle L}, A.IsApexLink x K → K.linkType = .trivialHolonomy 2 := fun hK => by
      have hx := hK.mem_sing
      rw [hsing, mem_singleton_iff] at hx
      subst hx
      rw [hl.linkType_eq hK, GammaLinkCircle.hasType_iff.1 hty]
    constructor
    · rintro ⟨L, _, K, hK, h⟩
      rw [GammaLinkCircle.hasType_iff, GammaLinkCircle.hasType_iff, key hK] at h
      simp at h
    · rintro ⟨L, _, K, hK, c, h⟩
      rw [GammaLinkCircle.hasType_iff, key hK] at h
      simp at h
  exact ⟨inferInstance, hA, hhd, hT, hc, hs, hH, hang, hadj, hns, fun Z hZ => hcirc Z (by rw [← p3]; exact hZ),
    ⟨hsing, hN', hfr, hl, hty⟩, (disc_or_concl hA hhd hT hc hs hH hang hadj hns).resolve_right hno⟩

end Declared

/-! ## 5. Two hypotheses that cannot be dropped -/

section Needed

/-- **« No closed causal curve in `T` » cannot be dropped** from `disc_or_concl`: the regular HS-torus, every `ζ > 0`, both signs of `H`. It has no singular point; all the other hypotheses hold for
a pair of regions, `T` contains a closed causal curve, `H̄` is not a disc and the printed conclusion fails. -/
theorem ccc_needed {ζ : ℝ} (hζ : 0 < ζ) (b : Bool) :
    let A := hsTorusQuotient hζ
    ∃ T H C, CompactSpace (Orbits (Multiplicative ℤ) (HSTorus ζ)) ∧ IsSingularHSSurface (Orbits (Multiplicative ℤ) (HSTorus ζ)) A ∧ A.sing = ∅ ∧ T ∈ A.dsRegions ∧ H ∈ A.hypRegions b ∧ AnglesLe A H ∧
      IsAdjacentAlong A T H C ∧ (∃ γ : ℝ → Orbits (Multiplicative ℤ) (HSTorus ζ), A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      ¬ IsOpenDisk (hypCompletion A H) ∧ ¬ HyphypConcl A T C := by
  intro A
  obtain ⟨hK, hA, hT, -, hc, ⟨z₀, hz₀, hz₀b, hZ⟩, hcirc, -⟩ := AnnulusFullTurn.no_ccc_needed_torus hζ b
  obtain ⟨h, hn, -⟩ := HypDegreeZero.instance_torus hζ b
  have hs := hsTorusQuotient_sing hζ
  refine ⟨_, _, _, hK, hA, hs, hT, h.region, h.angles, ⟨⟨z₀, AnnulusFullTurn.mem_photonPart_of_regPiece hz₀b, hZ⟩, hcirc,
    subset_inter ?_ h.subset⟩, hc, fun hD => hn hD.2, not_hyphypConcl (fun x => ⟨?_, ?_⟩) _ _⟩
  · rw [closure_eq_self_union_frontier, TorusAdjacent.frontier_dsReg hζ]
    cases b
    · exact fun z hz => Or.inr (Or.inl hz)
    · exact fun z hz => Or.inr (Or.inr hz)
  · rintro ⟨L, _, C, hC, -⟩
    have := hC.mem_sing; rw [hs] at this; exact this
  · rintro ⟨L, _, C, hC, -⟩
    have := hC.mem_sing; rw [hs] at this; exact this

/-- **« No singular point on `C` » cannot be dropped** from `disc_or_concl`, nor its form in (2): on the completed double `S̄₂` of `GX.HyphypNonPositive.exists_conclusionFails_one` all the other
hypotheses hold, for every pair of adjacent regions, with connected and « positive » in the convention of `GX.SingularHSStructure.IsPositive`; and the conclusion fails for every such pair. `S̄₂` is not
`IsPositiveGlue`: which of the two is the printed « positive » is OQ-179, not decided here. -/
theorem regular_needed : ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M),
    IsClosedCausalHSSurface A ∧ A.IsPositive ∧ ¬ A.IsPositiveGlue ∧ (∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) ∧
      (∀ b, ∀ H ∈ A.hypRegions b, AnglesLe A H) ∧ A.dsRegions.Nonempty ∧ (∀ b, (A.hypRegions b).Nonempty) ∧
      ∀ T ∈ A.dsRegions, ∀ b, ∀ H ∈ A.hypRegions b, (∃ C, IsAdjacentAlong A T H C) ∧ ∀ C, IsAdjacentAlong A T H C →
        ¬ IsOpenDisk (hypCompletion A H) ∧ ¬ HyphypConcl A T C := by
  obtain ⟨L, _, C, D, Ψ, has, h⟩ := exists_conclusionFails_one
  refine ⟨_, _, PosposBothComplete.Sbar D one_pos, h.surface, h.isPositive, h.not_isPositiveGlue, fun x hx hxd => ?_,
    fun b H hH => HypDegreeZero.anglesLe_of_isPositive hH (Or.inl h.isPositive),
    nonempty_of_ncard_ne_zero (by rw [h.dsRegions_ncard]; exact two_ne_zero), fun b => ?_,
    fun T hT b H hH => ⟨h.exists_adjacent T hT b H hH, fun Z hZ => ⟨fun hD => ?_, h.not_concl T hT b H hH Z hZ⟩⟩⟩
  · exfalso
    refine ((SingularHSStructure.mem_photonPart_iff_of_mem_sing hx).2 fun L' _ C' hC' => ?_) (Or.inr hxd)
    obtain ⟨b', hb'⟩ := linkType_of_assembled has hC'
    rw [show decide ((-1 : ℝ) < 0) = true from decide_eq_true (by norm_num)] at hb'
    obtain ⟨θ, hθ, E, D, f, hf, hP⟩ := GammaLinkCircle.hasType_iff.2 hb'
    have hr : HS.region C'.pt = bdPiece b' := hP.1
    have hm := HS.mem_piece_region C'.pt
    rw [hr] at hm
    cases b'
    · exact Or.inr hm
    · exact Or.inl hm
  · obtain ⟨H, hH⟩ := h.hypRegions_eq b
    rw [hH]; exact singleton_nonempty H
  · exact (h.hyps T hT b H hH Z hZ).completion_not_disk hD.2

end Needed

end GX.HyphypRegular
