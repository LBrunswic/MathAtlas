import GX.BBS.HSHyphypRegular
import GX.BBS.HSLightlikeSides

/-!
# `bbsprop:hyphyp` and the conclusion of `bbsthm:thierry` for surfaces whose singular points in `dS²(Σ)` are BTZ-like, in the convention of record

**What is proved, and what is not** (`papers/bbs/legacy/labeled/colI_v1.tex` l.2056–2062, l.2175–2193). Neither `bbsprop:hyphyp` nor `bbsthm:thierry` is proved here, and no label is marked.
* **The sign.** « Positive » is read in the convention of record, `GX.SingularHSStructure.IsPositiveGlue` (DEC-232, DEC-250 (b)): in l.906–921 `g` is the gluing map. In the literal reading of l.919–921,
  `GX.SingularHSStructure.IsPositive`, the sign of the light-like points of degree `2` and of non-trivial holonomy is the opposite one; with it in place of `IsPositiveGlue`, the statements below for all the pairs and
  for the surface fail on a surface that satisfies their other hypotheses (`isPositiveGlue_needed`). Which of the two is meant is the open question OQ-179; nothing is decided here.
* **One condition that is not printed** is a hypothesis throughout: the singular points of the de Sitter regions are BTZ-like. So these are excluded: first of all the space-like points of degree `2` (tachyons), which the
  paper allows in `T` (l.2074, l.2142–2143); and the points of trivial holonomy declared singular.
* **For the conclusion of the theorem, one hypothesis more**: the components of the non-isolated photons are homeomorphic to `Circle`, or `GX.CompactOneManifoldInput` (DEC-295), which is proved in `GX.CompactOneManifold.compactOneManifoldInput`. The
  paper asserts that they are circles (l.1871–1873).
* The photons of degree `≥ 4` and the closed causal curves are excluded too, as in the paper (« causal », l.1116).

Light-like points of degree `2` **are allowed on the circles**, on `C` and on the other end of `T`: this is what `GX.BBS.HSHyphypRegular` excludes on `C`. 0 `sorry`, standard axioms only. Research target
`T-bbs-hyphyp-no-tachyon` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 5).

> Let $\Sigma$ be a positive, causal singular HS-surface. Let $T$ be a de Sitter component of $\Sigma$ adjacent to a hyperbolic region $H$ along a circle of photons $C$. If
> the completion $\bar{H}$ of $H$ is not homeomorphic to the disk, then
> either $T$ is a disk containing exactly one BTZ-like singularity, or the boundary of $T$ in $\Sigma$ is the disjoint union
> of $C$ and one extreme BTZ-like singularity. (l.2058–2062)
>
> Let $\Sigma$ be a singular causal positive HS-surface, homeomorphic to the sphere. Then, it admits at most one past hyperbolic
> component, and at most one future hyperbolic component. Moreover, we are in one of the following mutually exclusive situations: (l.2176–2177)
>
> In all this {section} $\Sigma$ denotes a closed (compact without boundary) connected positive causal HS-surface. (l.1862)

## The proof

`T` is an open disc with one BTZ-like point, the first printed alternative, or an open annulus without singular point (`GX.HyphypRegular.shape_of_adjacent`). In the second case its other end is one extreme BTZ-like point, the
second alternative, or a component of the non-isolated photons (`GX.AnnulusSides.dsRegion_other_boundary_component`). Then the developing map of `C` from the de Sitter side is onto (`GX.DeSitterSideFullTurn.full_turn`, no
convention); by the sign of the light-like points of `C` so is the one from the hyperbolic side (`GX.LightlikeSides.lightlike_two_sides`); and `H` is a disc (`GX.HypDegreeZero.isOpenDisk_of_surjective`, cone angles `≤ 2π`). From the
pairs to the surface: `GX.HyphypRegular.thierry_of_disc_or_concl`.

**The regularization of l.2074–2096 is not used**, nor the model `T′ = W/⟨γ₀⟩` and the return maps of l.2097–2148, and none is formalized here. The paper replaces by regular points the singularities of `T` as well as those of `C`, tachyons
included (l.2074, and the caption l.2089); that is what it would add: a way to treat the space-like points of degree `2`, which are excluded here. No error of the printed proof is claimed.

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`; `T ∈ A.dsRegions`; `H ∈ A.hypRegions b`, `b` either sign; `C` a circle of photons along which they are adjacent (`GX.PosposBothAssembly.IsAdjacentAlong`:
« homeomorphic to `Circle` » is one of its clauses); `H̄ = GX.HyphypNonPositive.hypCompletion A H`, `H` and the cuspidal points of its closure.

* **One pair `(T, H)`.** `disc_or_concl`: `M` compact, no photon of degree `≥ 4`, no closed causal curve contained in `T`, the points of `T ∩ 𝒮` BTZ-like, the cone angles of `H` `≤ 2π`, and every singular point of `C`
  positive in the convention of record (`IsPositiveGlueAt`). Then **`H` is an open disc, `frontier H = C` and `H̄ = H`**, or the printed conclusion `GX.HyphypNonPositive.HyphypConcl A T C` holds. `hyphyp_of_sign`: `H̄` is an open
  disc or the printed conclusion holds. `hyphypConcl_of_hyps`, the printed form: all the hypotheses of the proposition, `A.IsPositiveGlue`, and the points of `T ∩ 𝒮` BTZ-like, give the printed conclusion.
* **All the pairs.** `hyphypHolds_of_isPositiveGlue`: `GX.ThierryAssembly.HyphypHolds A`, the input (I2) of `GX.ThierryAssembly.thierry_of_inputs`, if `M` is compact, there is no photon of degree `≥ 4` and no closed causal curve,
  every singular point in `dS²(Σ)` is BTZ-like and `A.IsPositiveGlue` (these five are `NoTachyonHyps`, with « singular HS-surface »). No circle and no cited input is a hypothesis. `hyphypHolds_of_sign`: the same with, in place of
  `A.IsPositiveGlue`, the cone angles of the hyperbolic regions `≤ 2π` and the sign of record at the singular points of the components of the non-isolated photons.
  `NoTachyonHyps.of_closedCausal`: a surface of l.1862, positive in the convention of record, every singular point in `dS²(Σ)` BTZ-like, satisfies `NoTachyonHyps`.
* **The conclusion of the theorem, for this class only**, `M` connected. `thierry_of_circles`: under `NoTachyonHyps` (written out), the components of the non-isolated photons homeomorphic to `Circle`: at most one hyperbolic region of
  each sign, and exactly one of the situations `GX.HyphypRegular.discSituation`, not the fourth; in case (1) the hyperbolic regions `H` themselves are discs. `thierry_of_input`: the same, given the cited
  `GX.CompactOneManifoldInput` (DEC-295) in place of the circles. `thierry_of_sign`: circles given, with the hypotheses of `hyphypHolds_of_sign`.
* **Instances**, `Example A i`: the printed hypotheses on `Σ`, all those of `thierry_of_circles`, the circles proved and not taken from the input, an adjacent pair, the conclusions, and the situation `i`, `0` to `3` for the printed (1) to (4).
  `instance_lightlike`: the suspension of **every circle of type `.lightlike b false 2`**, both signs `b`, situation (1), with one light-like singularity of non-trivial holonomy on each of its two circles of photons; it is `IsPositiveGlue`
  and not `IsPositive`, and `GX.HyphypRegular.RegularHyps` fails. `instance_degree_two`: the same regions and circles, situation (1), for any circle of degree `2` over a point of `∂ℍ²±` that is `IsPositiveGlue`, trivial holonomy allowed. `instance_btz`: the suspension of every BTZ-like circle,
  situation (2), with all the hypotheses of `hyphypConcl_of_hyps`. `Example.of_regular`: the instances of `GX.HyphypRegular`. `instance_hypDouble`: the double of a hyperbolic triangle, situation (3), where there is no photon and no pair.
  `exists_instances`: the light-like and the BTZ-like circles exist, for both signs.
* **The sign is used** `isPositiveGlue_needed`: on the completed double `S̄₂` of `GX.HyphypNonPositive.exists_conclusionFails_one` all the other hypotheses of `thierry_of_circles` hold, circles included, and `A.IsPositive`, but not
  `A.IsPositiveGlue`; `HyphypHolds A` fails, and so does each of the four situations. For one pair it is `GX.HyphypRegular.regular_needed`.
* **Tools.** `eq_or_eq_of_annulus`: no third circle of photons in the closure of a de Sitter annulus. `isCircle_component_south`: the circle through `−p̄` in a suspension.

## Hypothesis checklist

| BBS | here |
|---|---|
| « closed (compact without boundary) » (l.1862) | ✓ `CompactSpace M`; without boundary in `IsSingularHSSurface` |
| « connected » (l.1862) | ⚠ weakened: used only for the conclusion of the theorem |
| « causal » (l.2058, l.1116) | ⚠ weakened: no degree `≥ 4` at the photons only; no closed causal curve in `T` for one pair, in `Σ` for all the pairs |
| « positive » (l.2058) | ⚠ **a reading**, the convention of record `IsPositiveGlue` (OQ-179 open); for one pair weakened to the cone angles of `H` `≤ 2π` and the sign at the singular points of `C` |
| « a de Sitter component », « a hyperbolic region », « adjacent [...] along a circle of photons $C$ » | ✓ `T ∈ A.dsRegions`, `H ∈ A.hypRegions b`, `IsAdjacentAlong A T H C` (DEC-314 (a)) |
| « the completion $\bar{H}$ of $H$ is not homeomorphic to the disk » | ✓ in `hyphypConcl_of_hyps`; elsewhere the negation is an alternative of the conclusion |
| light-like points on `C` (l.1895–1896, l.2074) | ✓ allowed |
| — | ✗ **added**: every point of `T ∩ 𝒮` BTZ-like; for all the pairs, of `dS²(Σ) ∩ 𝒮` |
| « homeomorphic to the sphere » (l.2176) | ⚠ weakened: compact and connected, for the conclusion of the theorem |
| « a finite union of circles » (l.1871–1873) | ✗ for the conclusion of the theorem only: a hypothesis in `thierry_of_circles`, the cited `CompactOneManifoldInput` in `thierry_of_input` |

## SCOPE (disclosed)

* **(a) The added condition** is not printed: the printed proof treats « every singularity $x$ in $T$, or every light-like singularity in $C$ » (l.2074). Without it, for all the printed
  hypotheses, `A.IsPositiveGlue` and the points of `T` over `dS²` of degree `2` of non-trivial holonomy: `GX.HyphypTachyon.hyphypConcl_of_hyps`.
* **(b) Positive (OQ-179)**: no choice is made. `isPositiveGlue_needed` is not a counterexample in the convention of record; it says that the sign cannot be dropped from
  `hyphypHolds_of_isPositiveGlue` and `thierry_of_circles`, nor replaced by the other one. Nor is it one to `bbsthm:thierry` in the literal reading, which is for a sphere (see (f)). That « BTZ-like », the bound on the degrees or
  `≤ 2π` are needed is not claimed; for the closed causal curves see `GX.HyphypRegular.ccc_needed`.
* **(c) What the instances do not have.** On each circle of `instance_lightlike` there is one light-like point; none is given with two on one circle, nor with a cone point in `H` together with a light-like point on `C`. No instance of
  `hyphypConcl_of_hyps`, where `H̄` is not a disc, is given with a singular point on `C`. Every instance here is a suspension, `HS²`, or the double of a triangle.
* **(d) The theorem.** What separates `thierry_of_circles` and `thierry_of_input` from `bbsthm:thierry`: the condition (a), on all of `dS²(Σ)`; the circles, or the input; and the readings, of « positive » (b) and of the cases. `CompactOneManifoldInput` is proved in `GX.CompactOneManifold.compactOneManifoldInput`; the other hypotheses of `thierry_of_input` hold together on the instances above. Cases (2) and (3) are the readings of record
  `ThierryHoles`, `ThierryBigBang` (DEC-293); case (4) is « exactly one past and exactly one future » (OQ-176). Case (4) does not occur in the class; without the condition on the singular points in `dS²(Σ)` it does (`GX.ThierryAssembly.inputs_kite`), so this says nothing against the printed case (4).
* **(e) A photon declared singular** (trivial holonomy, degree `2`) is a singular point here. It satisfies both conventions (`GX.LightlikeSides.trivialHolonomy_positive`), so it is allowed on the circles; it is not one of the light-like
  singularities of the paper, whose holonomy is not trivial.
* **(f) « An oriented surface »** (l.949) is not a clause of `IsSingularHSSurface`; as in `GX.BBS.HSHyphypNonPositive` it is argued and not formalized, for the instances too. That `S̄₂` is not a sphere is not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSHyphypRegular` and `GX.BBS.HSLightlikeSides`; `disc_or_concl`, `hyphypHolds_of_isPositiveGlue` and `thierry_of_circles` come from the
audits of T-bbs-lightlike-two-sides and T-bbs-hyphyp-regular-circles; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX
open GX.PosposBothAssembly GX.HyphypNonPositive GX.PhotonSides GX.RegionGraph GX.AnnulusSides GX.RegionFrontier
open GX.HypDegreeZero (AnglesLe)
open GX.HyphypRegular (discSituation shape_of_adjacent thierry_of_disc_or_concl subset_photonPart_of_mem RegularHyps)

namespace GX.HyphypNoTachyon

universe u

/-! ## 1. One pair of regions -/

section Local

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H C Z Z' Y : Set M} {b : Bool} {z : M}

/-- No point of a component of the non-isolated photons is isolated. -/
theorem nonisolated_of_mem (hZ : Z ∈ nonisolatedComponents A.photonPart) (hz : z ∈ Z) : ¬ IsIsolatedPt A.photonPart z := by
  obtain ⟨x, -, rfl⟩ := hZ
  exact fun hi => (connectedComponentIn_subset _ _ hz).2 ⟨hi.mem, hi⟩

/-- Two components of the non-isolated photons with a common point are equal. -/
theorem component_eq (hZ : Z ∈ nonisolatedComponents A.photonPart) (hZ' : Z' ∈ nonisolatedComponents A.photonPart)
    (hz : z ∈ Z) (hz' : z ∈ Z') : Z = Z' := by
  obtain ⟨x, -, rfl⟩ := hZ
  obtain ⟨x', -, rfl⟩ := hZ'
  exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

/-- **One pair `(T, H)`, light-like points allowed on `C`, in the convention of record** (`bbsprop:hyphyp`, for this class). `A` is a singular HS-surface on a compact `M`, no photon of which
has degree `≥ 4`; `T` contains no closed causal curve and its singular points are BTZ-like; the cone angles of `H` are `≤ 2π`; `T` is adjacent to `H` along the circle of photons `C`, and
every singular point of `C` satisfies `GX.SingularHSStructure.IsPositiveGlueAt`. Then `H` is an open disc, `frontier H = C` and `H̄ = H`; or the printed conclusion holds. Nothing is asked
of the sign of the other singular points, nor of the other components of the photons. -/
theorem disc_or_concl [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x)
    (hH : H ∈ A.hypRegions b) (hang : AnglesLe A H) (hadj : IsAdjacentAlong A T H C)
    (hpos : ∀ z ∈ C, z ∈ A.sing → A.IsPositiveGlueAt z) :
    (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C := by
  rcases shape_of_adjacent hA hhd hT hc hs hH hadj with ⟨hR, hTs⟩ | hd
  swap
  · exact Or.inr (Or.inl hd)
  obtain ⟨C', -, -, -, hd, hf, h | h⟩ := AnnulusSides.dsRegion_other_boundary_component hA hhd hT hR hadj
  · obtain ⟨x, rfl, -, hx⟩ := h
    exact Or.inr (Or.inr ⟨x, fun h => disjoint_left.1 hd h rfl, hx, by rw [hf, union_singleton]⟩)
  have hS := sides_of_isAdjacentAlong hA hhd hT hH hadj
  have hCn := mem_nonisolatedComponents_of_sides hA hhd hadj.component hS
  have hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z := by
    rw [hf]
    exact fun z hz => hz.elim (nonisolated_of_mem hCn) (nonisolated_of_mem h)
  have hm : (C ∩ closure T ∩ bdPart A b).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := id hadj.component
    have hzC : z ∈ C := hz' ▸ mem_connectedComponentIn hz
    exact ⟨z, ⟨hzC, hS.closure_ds hzC⟩, hS.sign hzC⟩
  have hy := DeSitterSideFullTurn.hyps_of hA hhd hT hTs hc hCn hm hadj.circle
  obtain ⟨⟨E, D, hP⟩, hon⟩ := DeSitterSideFullTurn.full_turn hA hhd hT hTs hc hiso hCn hm hadj.circle
  obtain ⟨⟨E', D', h1⟩, h2⟩ := LightlikeSides.lightlike_two_sides ⟨hy, hH, fun z hz => (hadj.subset hz).2⟩ hpos
  exact Or.inl (HypDegreeZero.isOpenDisk_of_surjective hA hH isClosed_closure.isCompact hang h1 (h2 E D hP (hon E D hP) E' D' h1))

/-- **The form with `H̄`** (`bbsprop:hyphyp`, one pair, for this class, in the convention of record): under the hypotheses of `disc_or_concl`, `H̄` is an open disc or the printed conclusion holds. -/
theorem hyphyp_of_sign [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x)
    (hH : H ∈ A.hypRegions b) (hang : AnglesLe A H) (hadj : IsAdjacentAlong A T H C)
    (hpos : ∀ z ∈ C, z ∈ A.sing → A.IsPositiveGlueAt z) :
    IsOpenDisk (hypCompletion A H) ∨ HyphypConcl A T C :=
  (disc_or_concl hA hhd hT hc hs hH hang hadj hpos).imp_left fun ⟨h1, _, h2⟩ => h2.symm ▸ h1

/-- **The printed form for one pair**: the hypotheses of `bbsprop:hyphyp` clause by clause (`GX.HyphypNonPositive.HyphypHyps`, « `H̄` is not homeomorphic to the disk » included), `A` positive in
the convention of record (`GX.SingularHSStructure.IsPositiveGlue`), and one condition that is not printed: the singular points of `T` are BTZ-like. Then the printed conclusion. -/
theorem hyphypConcl_of_hyps (h : HyphypHyps A T H C) (hpos : A.IsPositiveGlue) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) :
    HyphypConcl A T C := by
  haveI := h.surface.compactSpace
  obtain ⟨b, hH⟩ := h.mem_hypRegions
  exact (hyphyp_of_sign h.surface.isSingularHSSurface (not_highDegree_of_isCausal h.surface.isCausal) h.mem_dsRegions
    (fun ⟨γ, h1, _⟩ => h.surface.isCausal.2 ⟨γ, h1⟩) hs hH (HypDegreeZero.anglesLe_of_isPositive hH (Or.inr hpos)) h.adjacent
      fun z _ hz => hpos z hz).resolve_left fun hD => h.completion_not_disk hD.2

/-- **The circles in the closure of a de Sitter annulus**: on a compact singular HS-surface no photon of which has degree `≥ 4`, let the de Sitter region `T` be an open annulus adjacent to `H` along
`Z`, a component of the non-isolated photons, and `Z' ≠ Z` another one contained in `closure T`. Every component contained in `closure T` is one of the two. -/
theorem eq_or_eq_of_annulus [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions) (hR : IsOpenAnnulus T)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hadj : IsAdjacentAlong A T H Z)
    (hZ' : Z' ∈ nonisolatedComponents A.photonPart) (hZT' : Z' ⊆ closure T) (hne : Z ≠ Z')
    (hY : Y ∈ nonisolatedComponents A.photonPart) (hYT : Y ⊆ closure T) : Y = Z ∨ Y = Z' := by
  haveI := hA.1.t2Space
  obtain ⟨C', -, -, -, -, hf, h⟩ := AnnulusSides.dsRegion_other_boundary_component hA hhd hT hR hadj
  have key : ∀ W ∈ nonisolatedComponents A.photonPart, W ⊆ closure T → W = Z ∨ W = C' := by
    intro W hW hWT
    obtain ⟨z, hz, hz'⟩ := id hW
    have hzW : z ∈ W := hz' ▸ mem_connectedComponentIn hz
    have hzf : z ∈ frontier T := IsRegion.subset_frontier hA (Or.inl hT) (subset_photonPart_of_mem hW) hWT hzW
    rw [hf] at hzf
    rcases hzf with hzf | hzf
    · exact Or.inl (component_eq hW hZ hzW hzf)
    · rcases h with ⟨x, rfl, hx, -⟩ | h
      · obtain rfl : z = x := hzf
        exact absurd hx (nonisolated_of_mem hW hzW)
      · exact Or.inr (component_eq hW h hzW hzf)
  obtain rfl := (key Z' hZ' hZT').resolve_left hne.symm
  exact key Y hY hYT

end Local

/-! ## 2. The whole surface -/

section Global

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **All the pairs of regions, the sign asked where it is used** (`bbsprop:hyphyp`, for this class): `M` compact, no photon of degree `≥ 4`, no closed causal curve, every singular point in `dS²(Σ)` BTZ-like, the
cone angles of the hyperbolic regions `≤ 2π`, and `GX.SingularHSStructure.IsPositiveGlueAt` (convention of record) at the singular points of the components of the non-isolated photons.
If these components have no singular point the last condition is empty, and this is `GX.HyphypRegular.hyphypHolds_of_regular_circles`. -/
theorem hyphypHolds_of_sign [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hang : ∀ b, ∀ H ∈ A.hypRegions b, AnglesLe A H)
    (hpos : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveGlueAt z) : ThierryAssembly.HyphypHolds A := by
  intro T hT b H hH C hadj
  obtain ⟨h1, h2⟩ := RegionShapes.region_hyps hc hs T hT
  exact hyphyp_of_sign hA hhd hT h1 h2 hH (hang b H hH) hadj
    (hpos C (mem_nonisolatedComponents_of_sides hA hhd hadj.component (sides_of_isAdjacentAlong hA hhd hT hH hadj)))

/-- **The first statement of the roadmap: (I2) of `GX.ThierryAssembly`**, in the convention of record. `M` compact, no photon of degree `≥ 4`, no closed causal curve, every singular point in `dS²(Σ)`
BTZ-like, `A.IsPositiveGlue`. No circle and no cited input is a hypothesis. -/
theorem hyphypHolds_of_isPositiveGlue [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hpos : A.IsPositiveGlue) : ThierryAssembly.HyphypHolds A :=
  hyphypHolds_of_sign hA hhd hc hs (fun _ _ hH => HypDegreeZero.anglesLe_of_isPositive hH (Or.inr hpos)) fun _ _ z _ hz => hpos z hz

/-- **The conclusion of the theorem, for this class only, circles given, the sign asked where it is used** (l.2176–2193): the hypotheses of `hyphypHolds_of_sign`, `M` connected and the components of the
non-isolated photons homeomorphic to `Circle`. At most one hyperbolic region of each sign, and exactly one of the situations of `GX.HyphypRegular.discSituation`, not the fourth; in case (1) the
hyperbolic regions `H` themselves are discs. -/
theorem thierry_of_sign [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hang : ∀ b, ∀ H ∈ A.hypRegions b, AnglesLe A H)
    (hpos : ∀ Z ∈ nonisolatedComponents A.photonPart, ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveGlueAt z)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) :
    A.AtMostOneHypRegion ∧ (∃! i, discSituation A i) ∧ ¬ discSituation A 3 :=
  thierry_of_disc_or_concl hA hhd hc hs (fun T hT b H hH C hadj =>
    have h := RegionShapes.region_hyps hc hs T hT
    disc_or_concl hA hhd hT h.1 h.2 hH (hang b H hH) hadj
      (hpos C (mem_nonisolatedComponents_of_sides hA hhd hadj.component (sides_of_isAdjacentAlong hA hhd hT hH hadj)))) hC

/-- **The second statement of the roadmap, circles given**: `M` compact and connected, no photon of degree `≥ 4`, no closed causal curve, every singular point in `dS²(Σ)` BTZ-like,
`A.IsPositiveGlue` (convention of record), the components of the non-isolated photons homeomorphic to `Circle`. The conclusion of `GX.HyphypRegular.thierry_of_circles`. -/
theorem thierry_of_circles [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hpos : A.IsPositiveGlue)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) :
    A.AtMostOneHypRegion ∧ (∃! i, discSituation A i) ∧ ¬ discSituation A 3 :=
  thierry_of_sign hA hhd hc hs (fun _ _ hH => HypDegreeZero.anglesLe_of_isPositive hH (Or.inr hpos)) (fun _ _ z _ hz => hpos z hz) hC

/-- **The second statement of the roadmap, given the cited input** `GX.CompactOneManifoldInput` (DEC-295) in place of the circles; the other hypotheses and the conclusion are those of
`thierry_of_circles`. -/
theorem thierry_of_input [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hpos : A.IsPositiveGlue) (hI : CompactOneManifoldInput.{u}) :
    A.AtMostOneHypRegion ∧ (∃! i, discSituation A i) ∧ ¬ discSituation A 3 := by
  haveI := hA.1.t2Space
  exact thierry_of_circles hA hhd hc hs hpos fun Z hZ => ((hA.photonPart_global hhd hI).2.2.2.2.2.2 Z hZ).2.2

/-- **The hypotheses of the title**: `A` a singular HS-surface on a compact `M`, no photon of degree `≥ 4`, no closed causal curve, every singular point in `dS²(Σ)` BTZ-like, `A.IsPositiveGlue`
(convention of record). -/
structure NoTachyonHyps (A : SingularHSStructure M) : Prop where
  compact : CompactSpace M
  surface : IsSingularHSSurface M A
  degrees : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x
  no_ccc : ¬ A.HasCCC
  btz : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x
  isPositiveGlue : A.IsPositiveGlue

/-- **The class contains the surfaces of l.1862, positive in the convention of record, on one condition that is not printed**: the singular points in `dS²(Σ)` are BTZ-like. -/
theorem NoTachyonHyps.of_closedCausal (hS : IsClosedCausalHSSurface A) (hpos : A.IsPositiveGlue)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) : NoTachyonHyps A :=
  ⟨hS.compactSpace, hS.isSingularHSSurface, not_highDegree_of_isCausal hS.isCausal, hS.isCausal.2, hs, hpos⟩

/-- `hyphypHolds_of_isPositiveGlue`, from the structure. -/
theorem NoTachyonHyps.hyphypHolds (h : NoTachyonHyps A) : ThierryAssembly.HyphypHolds A := by
  haveI := h.compact
  exact hyphypHolds_of_isPositiveGlue h.surface h.degrees h.no_ccc h.btz h.isPositiveGlue

/-- `thierry_of_circles`, from the structure. -/
theorem NoTachyonHyps.thierry [ConnectedSpace M] (h : NoTachyonHyps A)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) :
    A.AtMostOneHypRegion ∧ (∃! i, discSituation A i) ∧ ¬ discSituation A 3 := by
  haveI := h.compact
  exact thierry_of_circles h.surface h.degrees h.no_ccc h.btz h.isPositiveGlue hC

end Global

/-! ## 3. Instances -/

section Instances

/-- **Everything at once**, for the instances: the printed hypotheses on `Σ` (closed, connected, causal), the hypotheses of the title, the components of the non-isolated photons proved to be circles, an
adjacent pair, and the conclusions of `hyphypHolds_of_isPositiveGlue` and `thierry_of_circles`, with the situation `i`. -/
structure Example {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) (i : Fin 4) : Prop where
  surface : IsClosedCausalHSSurface A
  hyps : NoTachyonHyps A
  circles : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)
  adjacent : ∃ T ∈ A.dsRegions, ∃ b, ∃ H ∈ A.hypRegions b, ∃ C, IsAdjacentAlong A T H C
  hyphyp : ThierryAssembly.HyphypHolds A
  thierry : A.AtMostOneHypRegion ∧ (∃! i, discSituation A i) ∧ ¬ discSituation A 3
  situation : discSituation A i

/-- **The instances of `GX.HyphypRegular`** (`HS²`, the suspensions of elliptic circles of cone angle `< 2π`, of BTZ-like and of extreme BTZ-like circles) are instances here. -/
theorem Example.of_regular {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {i : Fin 4} (h : HyphypRegular.Example A i) : Example A i := by
  have hy := NoTachyonHyps.of_closedCausal h.surface h.isPositiveGlue h.hyps.btz
  haveI := h.surface.connectedSpace
  exact ⟨h.surface, hy, h.circles, h.adjacent, hy.hyphypHolds, hy.thierry h.circles, h.situation⟩

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Instance: the suspension of every BTZ-like circle**, situation (2); for some `T`, `H`, `Z` all the hypotheses of `hyphypConcl_of_hyps` hold at once. -/
theorem instance_btz (Δ : C.DevData) {ε : Bool} (hC : C.HasType (GammaLinkCircle.btzType ε)) :
    Example Δ.suspStructure 1 ∧ ∃ T H Z : Set (BiSusp L), HyphypHyps Δ.suspStructure T H Z ∧ Δ.suspStructure.IsPositiveGlue ∧
      (∀ x ∈ T ∩ Δ.suspStructure.sing, Δ.suspStructure.IsBTZLikeAt x) ∧ IsOpenDisk T := by
  obtain ⟨h, T, H, Z, h1, h2, -, h3⟩ := HyphypRegular.instance_btz Δ hC
  exact ⟨.of_regular h, T, H, Z, h1, h.isPositiveGlue, h2, h3⟩

/-- **The component of the photons through `−p̄` is a circle**, for the suspension of a circle of degree `2` over a point of `∂ℍ²±`: the flip `[σ, t] ↦ [σ, π − t]` carries it to the component through the
apex of the suspension of the antipodal circle (`GX.DeSitterSide.isCircle_component_north`). -/
theorem isCircle_component_south (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) = 0) (hdeg : C.linkType.degree = 2) :
    haveI := C.nonempty
    Nonempty (connectedComponentIn Δ.suspStructure.photonPart (BiSusp.south L) ≃ₜ Circle) := by
  haveI := C.nonempty
  haveI := Δ.isSingularHSSurface.1.t2Space
  have hp' : Causal.Flat.minkQ (C.antipode.pt : Causal.Minkowski 2) = 0 := by
    rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hp
  have hdeg' : C.antipode.linkType.degree = 2 := by rw [GammaLinkCircle.linkType_antipode, LinkType.degree_antipode, hdeg]
  have hS : BiSusp.south L ∈ Δ.suspStructure.photonPart := Δ.isApexLink_south.mem_photonPart_iff_minkQ.2 hp'
  have hN : BiSusp.north L ∈ Δ.antipode.suspStructure.photonPart := Δ.antipode.isApexLink_north.mem_photonPart_iff_minkQ.2 hp'
  set f : BiSusp L ≃ₜ BiSusp L := BiSusp.flip
  have hpart : ∀ x, f x ∈ Δ.antipode.suspStructure.photonPart ↔ x ∈ Δ.suspStructure.photonPart := fun x => by
    have h : ∀ P, f x ∈ Δ.antipode.suspStructure.regPiece P ∪ Δ.antipode.suspStructure.singPiece P ↔
        x ∈ Δ.suspStructure.regPiece P ∪ Δ.suspStructure.singPiece P := fun P =>
      or_congr (ConeRecut.regPiece_iff_of_isIso Δ.isIso_flip (mem_univ x) P) (ConeRecut.singPiece_iff_of_isIso Δ.isIso_flip (mem_univ x) P)
    exact not_congr (or_congr (or_congr (h _) (h _)) (h _))
  have himg : f '' Δ.suspStructure.photonPart = Δ.antipode.suspStructure.photonPart := by
    ext y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [f.injective.mem_set_image, hpart]
  have hcomp : f '' connectedComponentIn Δ.suspStructure.photonPart (BiSusp.south L) =
      connectedComponentIn Δ.antipode.suspStructure.photonPart (BiSusp.north L) := by
    rw [f.image_connectedComponentIn hS, himg]; congr 1; exact BiSusp.flip_south
  obtain ⟨φ⟩ := DeSitterSide.isCircle_component_north Δ.antipode hp' hdeg' hN
  exact ⟨(f.image _).trans ((Homeomorph.setCongr hcomp).trans φ)⟩

/-- **The suspension of a circle of degree `2` over a point of `∂ℍ²_b`, positive in the convention of record** (`GX.GammaLinkCircle.IsPositiveGlue`), situation (1). All the hypotheses hold; the
non-isolated photons are two distinct circles, proved homeomorphic to `Circle`, one through each of the two singular points `p̄` and `−p̄`; `T` is adjacent to `H` along the first, of sign `b`, and to `H'` along the second,
of the other sign; `H` and `H'` are discs, and `T` does not satisfy the printed conclusion, for either circle. The holonomy of the circle may be trivial here. -/
theorem instance_degree_two (Δ : C.DevData) {b : Bool} (hb : C.pt ∈ HS.piece 2 (bdPiece b)) (hdeg : C.linkType.degree = 2) (hpos : C.IsPositiveGlue) :
    haveI := C.nonempty
    Example Δ.suspStructure 0 ∧ ∃ T ∈ Δ.suspStructure.dsRegions, ∃ H ∈ Δ.suspStructure.hypRegions b, ∃ H' ∈ Δ.suspStructure.hypRegions (!b), ∃ Z Z',
      IsAdjacentAlong Δ.suspStructure T H Z ∧ IsAdjacentAlong Δ.suspStructure T H' Z' ∧ BiSusp.north L ∈ Z ∧ BiSusp.south L ∈ Z' ∧
      nonisolatedComponents Δ.suspStructure.photonPart = {Z, Z'} ∧ Z ≠ Z' ∧
      (IsOpenDisk H ∧ frontier H = Z ∧ hypCompletion Δ.suspStructure H = H) ∧ (IsOpenDisk H' ∧ frontier H' = Z' ∧ hypCompletion Δ.suspStructure H' = H') ∧
      ¬ HyphypConcl Δ.suspStructure T Z ∧ ¬ HyphypConcl Δ.suspStructure T Z' := by
  haveI := C.nonempty
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) = 0 := by cases b <;> exact hb.1
  obtain ⟨hcpt, hcon, hA, hsing⟩ := LeafEndsNoTachyon.susp_basic Δ
  haveI := hcpt
  haveI := hcon
  haveI := hA.1.t2Space
  have hty := LeafEndsNoTachyon.hyps_susp Δ (Or.inl hp.le)
  have hh4 : ¬ C.linkType.IsHighDegree := fun h => by
    revert h hdeg; cases C.linkType <;> simp [LinkType.IsHighDegree, LinkType.degree] <;> omega
  have hdegs := Δ.not_hasHighDegreeAt hh4
  have hS : IsClosedCausalHSSurface Δ.suspStructure := ⟨hA, hcpt, hcon, hdegs, hty.no_ccc⟩
  have hy := NoTachyonHyps.of_closedCausal hS (Δ.isPositiveGlue_iff.2 hpos) hty.btz
  set A := Δ.suspStructure with hAdef
  have hhd := hy.degrees
  have hp' : Causal.Flat.minkQ (C.antipode.pt : Causal.Minkowski 2) = 0 := by
    rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hp
  have hdeg' : C.antipode.linkType.degree = 2 := by rw [GammaLinkCircle.linkType_antipode, LinkType.degree_antipode, hdeg]
  have hN := Δ.isApexLink_north
  have hSo := Δ.isApexLink_south
  have hNP : BiSusp.north L ∈ A.photonPart := hN.mem_photonPart_iff_minkQ.2 hp
  have hSP : BiSusp.south L ∈ A.photonPart := hSo.mem_photonPart_iff_minkQ.2 hp'
  -- every link at a singular point has degree `2`
  have hlink : ∀ x (L' : Type) [TopologicalSpace L'] (C' : GammaLinkCircle L'), A.IsApexLink x C' → C'.linkType.degree = 2 := fun x L' _ C' hC' => by
    have hx := hC'.mem_sing
    rw [hsing] at hx
    rcases hx with rfl | rfl
    · rw [hN.linkType_eq hC', hdeg]
    · rw [hSo.linkType_eq hC', hdeg']
  have hno : ∀ x, ¬ A.IsBTZLikeAt x ∧ ¬ A.IsExtremeBTZLikeAt x := fun x => by
    constructor
    · rintro ⟨L', _, C', hC', h | h⟩ <;> have h2 := hlink x L' C' hC' <;> rw [GammaLinkCircle.hasType_iff.1 h] at h2 <;>
        simp [LinkType.degree] at h2
    · rintro ⟨L', _, C', hC', c, h⟩
      have h2 := hlink x L' C' hC'
      rw [GammaLinkCircle.hasType_iff.1 h] at h2
      simp [LinkType.degree] at h2
  have hni : ∀ x ∈ A.sing, x ∈ A.photonPart → x ∈ A.photonPart \ isolatedPts A.photonPart := fun x hs hx => ⟨hx, fun hi => by
    obtain ⟨-, b', -, h⟩ := isolated_photon_sides hA hx (hdegs x hs) hi.2
    obtain ⟨L', _, C', hC'⟩ := hA.hasApexLinks x hs
    have h2 := hlink x L' C' hC'
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [GammaLinkCircle.hasType_iff.1 (h L' C' hC')] at h2 <;> simp [LinkType.degree] at h2⟩
  -- the two circles
  have hcomp : ∀ x ∈ A.sing, x ∈ A.photonPart → connectedComponentIn A.photonPart x ∈ nonisolatedComponents A.photonPart := fun x hs hx => by
    have h1 : connectedComponentIn (A.photonPart \ isolatedPts A.photonPart) x ∈ nonisolatedComponents A.photonPart := ⟨x, hni x hs hx, rfl⟩
    obtain ⟨y, -, h2⟩ := component_of_mem_nonisolatedComponents h1
    have h3 : x ∈ connectedComponentIn A.photonPart y := h2 ▸ mem_connectedComponentIn (hni x hs hx)
    rw [← connectedComponentIn_eq h3, ← h2]; exact h1
  set Z := connectedComponentIn A.photonPart (BiSusp.north L) with hZdef
  set Z' := connectedComponentIn A.photonPart (BiSusp.south L) with hZ'def
  have hZ := hcomp _ hN.mem_sing hNP
  have hZ' := hcomp _ hSo.mem_sing hSP
  have hNZ : BiSusp.north L ∈ Z := mem_connectedComponentIn hNP
  have hSZ : BiSusp.south L ∈ Z' := mem_connectedComponentIn hSP
  have cZ : Nonempty (Z ≃ₜ Circle) := DeSitterSide.isCircle_component_north Δ hp hdeg hNP
  have cZ' : Nonempty (Z' ≃ₜ Circle) := isCircle_component_south Δ hp hdeg
  obtain ⟨b₁, T, H, h1⟩ := component_sides hA hhd hZ
  obtain ⟨b₂, T₂, H', h2⟩ := component_sides hA hhd hZ'
  obtain rfl : T₂ = T := DeSitterSideFullTurn.region_unique Δ hp h2.mem_ds h1.mem_ds
  have hNb : BiSusp.north L ∈ bdPart A b := Or.inr ⟨L, inferInstance, C, hN, hb⟩
  have hSb : BiSusp.south L ∈ bdPart A (!b) := by
    refine Or.inr ⟨L, inferInstance, C.antipode, hSo, ?_⟩
    rw [GammaLinkCircle.antipode_pt]
    cases b
    · exact neg_mem_bdPlus_iff'.2 hb
    · exact HS.neg_mem_bdMinus_iff.2 hb
  obtain rfl := bdPart_sign_unique hNP hNb (h1.sign hNZ)
  obtain rfl := bdPart_sign_unique hSP hSb (h2.sign hSZ)
  have a1 : IsAdjacentAlong A T₂ H Z := ⟨⟨_, hNP, rfl⟩, cZ, subset_inter h1.closure_ds h1.closure_hyp⟩
  have a2 : IsAdjacentAlong A T₂ H' Z' := ⟨⟨_, hSP, rfl⟩, cZ', subset_inter h2.closure_ds h2.closure_hyp⟩
  have hne : Z ≠ Z' := fun h => by
    have := bdPart_sign_unique hNP hNb (h2.sign (Z := Z') (by rw [← h]; exact hNZ))
    cases b <;> simp at this
  obtain ⟨g1, g2⟩ := RegionShapes.region_hyps hy.no_ccc hy.btz T₂ h1.mem_ds
  have hR : IsOpenAnnulus T₂ := ((shape_of_adjacent hA hhd h1.mem_ds g1 g2 h1.mem_hyp a1).resolve_right fun h => by
    obtain ⟨x, ⟨-, hx⟩, -⟩ := h.2
    exact (hno x).1 hx).1
  have htwo : nonisolatedComponents A.photonPart = {Z, Z'} := by
    refine subset_antisymm (fun Y hY => ?_) (by rintro _ (rfl | rfl) <;> assumption)
    obtain ⟨b₃, T₃, K, h3⟩ := component_sides hA hhd hY
    obtain rfl : T₃ = T₂ := DeSitterSideFullTurn.region_unique Δ hp h3.mem_ds h1.mem_ds
    exact eq_or_eq_of_annulus hA hhd h1.mem_ds hR hZ a1 hZ' h2.closure_ds hne hY h3.closure_ds
  have hcirc : ∀ Y ∈ nonisolatedComponents A.photonPart, Nonempty (Y ≃ₜ Circle) := by
    rw [htwo]; rintro _ (rfl | rfl) <;> assumption
  have n1 := not_hyphypConcl hno T₂ Z
  have n2 := not_hyphypConcl hno T₂ Z'
  have hang : ∀ {c K}, K ∈ A.hypRegions c → AnglesLe A K := fun hK => HypDegreeZero.anglesLe_of_isPositive hK (Or.inr hy.isPositiveGlue)
  have ht := hy.thierry hcirc
  refine ⟨⟨hS, hy, hcirc, ⟨T₂, h1.mem_ds, _, H, h1.mem_hyp, Z, a1⟩, hy.hyphypHolds, ht, ?_⟩, T₂, h1.mem_ds, H, h1.mem_hyp, H', h2.mem_hyp, Z, Z', a1, a2, hNZ, hSZ, htwo, hne,
    (disc_or_concl hA hhd h1.mem_ds g1 g2 h1.mem_hyp (hang h1.mem_hyp) a1 fun z _ hz => hy.isPositiveGlue z hz).resolve_right n1,
    (disc_or_concl hA hhd h1.mem_ds g1 g2 h2.mem_hyp (hang h2.mem_hyp) a2 fun z _ hz => hy.isPositiveGlue z hz).resolve_right n2, n1, n2⟩
  -- the situation
  have hhyp : ∀ c, A.hypRegions c ≠ ∅ := fun c hc => by
    rcases Bool.eq_or_eq_not c b with rfl | rfl
    · exact notMem_empty H (hc ▸ h1.mem_hyp)
    · exact notMem_empty H' (hc ▸ h2.mem_hyp)
  obtain ⟨i, hi, -⟩ := ht.2.1
  fin_cases i
  · exact hi
  · rcases (show A.ThierryHoles from hi).1 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (hhyp _)
  · obtain ⟨c, h, -⟩ := (show A.ThierryBigBang from hi)
    exact absurd h1.mem_ds (h ▸ notMem_empty _)
  · exact absurd hi ht.2.2

/-- **Instance with a light-like singularity on each circle: the suspension of every circle of type `.lightlike b false 2`**, light-like of degree `2`, positive in the convention of record and not in the literal
reading of l.919–921; both signs `b` of the photon. The statements of `instance_degree_two`; moreover the two singular points `p̄ ∈ Z` and `−p̄ ∈ Z'` are light-like points of non-trivial holonomy
(`GX.LightlikeSides.Twisted`). So each of the two circles has a singular point, and `RegularHyps` fails: the statements of
`GX.HyphypRegular` for circles without singular point do not apply. -/
theorem instance_lightlike (Δ : C.DevData) {b : Bool} (hC : C.HasType (.lightlike b false 2)) :
    haveI := C.nonempty
    Example Δ.suspStructure 0 ∧ ¬ Δ.suspStructure.IsPositive ∧ ¬ RegularHyps Δ.suspStructure ∧
      LightlikeSides.Twisted Δ.suspStructure (BiSusp.north L) ∧ LightlikeSides.Twisted Δ.suspStructure (BiSusp.south L) ∧
      ∃ T ∈ Δ.suspStructure.dsRegions, ∃ H ∈ Δ.suspStructure.hypRegions b, ∃ H' ∈ Δ.suspStructure.hypRegions (!b), ∃ Z Z',
        IsAdjacentAlong Δ.suspStructure T H Z ∧ IsAdjacentAlong Δ.suspStructure T H' Z' ∧ BiSusp.north L ∈ Z ∧ BiSusp.south L ∈ Z' ∧
        nonisolatedComponents Δ.suspStructure.photonPart = {Z, Z'} ∧ Z ≠ Z' ∧
        (IsOpenDisk H ∧ frontier H = Z ∧ hypCompletion Δ.suspStructure H = H) ∧ (IsOpenDisk H' ∧ frontier H' = Z' ∧ hypCompletion Δ.suspStructure H' = H') ∧
        ¬ HyphypConcl Δ.suspStructure T Z ∧ ¬ HyphypConcl Δ.suspStructure T Z' := by
  haveI := C.nonempty
  have hdeg : C.linkType.degree = 2 := by rw [GammaLinkCircle.hasType_iff.1 hC]; rfl
  obtain ⟨θ, hθ, E, D, f, hf, hr, hk, g, hg, hpar, hfg, hs⟩ := id hC
  have hb : C.pt ∈ HS.piece 2 (bdPiece b) := by
    have : HS.region C.pt = bdPiece b := hr
    rw [← this]; exact HS.mem_piece_region C.pt
  have hq : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) = 0 := by cases b <;> exact hb.1
  have hpos : C.IsPositiveGlue := GammaLinkCircle.IsLightlikeNegative.isPositiveGlue ⟨hq, θ, hθ, E, D, f, 2, g, hf, hk, hg, hpar, hfg, hs⟩
  have hnp : ¬ C.IsPositive := (GammaLinkCircle.isPositiveGlue_iff_not_isPositive_of_null hq hθ hf hk hg hpar hfg).1 hpos
  obtain ⟨h, T, hT, H, hH, H', hH', Z, Z', a1, a2, h1, h2, h3, h4⟩ := instance_degree_two Δ hb hdeg hpos
  refine ⟨h, fun h' => hnp (Δ.isPositive_iff.1 h'), fun h' => h'.regular Z (h3 ▸ Or.inl rfl) _ h1 Δ.isApexLink_north.mem_sing,
    ⟨L, inferInstance, C, Δ.isApexLink_north, b, false, hC⟩, ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, _, _, hasType_antipode hC⟩,
    T, hT, H, hH, H', hH', Z, Z', a1, a2, h1, h2, h3, h4⟩

/-- **Instance of situation (3): the double of every hyperbolic triangle.** The hypotheses of `thierry_of_circles` and its conclusion; there is no photon and no de Sitter region, so no pair `(T, H)`. -/
theorem instance_hypDouble (t : HypTriangle) : IsClosedCausalHSSurface t.coneStructure.toHS ∧ NoTachyonHyps t.coneStructure.toHS ∧
    nonisolatedComponents t.coneStructure.toHS.photonPart = ∅ ∧ t.coneStructure.toHS.dsRegions = ∅ ∧
      t.coneStructure.toHS.AtMostOneHypRegion ∧ (∃! i, discSituation t.coneStructure.toHS i) ∧ discSituation t.coneStructure.toHS 2 := by
  obtain ⟨h, hb⟩ := ThierryAssembly.inputs_hypDouble t
  obtain ⟨-, -, -, hp, -, -, -, -, hu, -⟩ := t.double_thierryBigBang
  set A := t.coneStructure.toHS
  have hu' : A.hypPart true = univ := by rw [← SingularHSStructure.sUnion_hypRegions, hu, sUnion_singleton]
  have hP : A.photonPart = ∅ := by rw [SingularHSStructure.photonPart, hu']; simp
  have hN : nonisolatedComponents A.photonPart = ∅ := eq_empty_iff_forall_notMem.2 fun Z hZ => by
    obtain ⟨x, hx, -⟩ := hZ
    rw [hP] at hx; exact hx.1
  have hds : A.dsRegions = ∅ := by obtain ⟨b, h1, -⟩ := (show A.ThierryBigBang from hb); exact h1
  have hglue : A.IsPositiveGlue := fun x hx => by
    obtain ⟨L, _, C, hC, hpos⟩ := hp x hx
    have hx' : x ∈ A.hypPart true := hu' ▸ mem_univ x
    obtain ⟨L', _, C', hC', hm⟩ := hx'.resolve_left fun h' => A.regPiece_subset_compl_sing _ h' hx
    have h1 : C.pt ∈ HS.piece 2 (hypPiece true) := HS.mem_piece_iff_region.2 ((hC'.region_eq_all hC).trans (HS.region_eq_of_mem hm))
    exact ⟨L, inferInstance, C, hC, (GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike (minkQ_lt_zero_of_mem_hypPiece h1)).2 hpos⟩
  have hy := NoTachyonHyps.of_closedCausal h.surface hglue fun x _ hx => by
    have hm : connectedComponentIn A.dsPart x ∈ A.dsRegions := ⟨x, hx, rfl⟩
    rw [hds] at hm; exact absurd hm (notMem_empty _)
  haveI := h.surface.connectedSpace
  obtain ⟨h1, h2, -⟩ := hy.thierry fun Z hZ => absurd hZ (hN ▸ notMem_empty Z)
  exact ⟨h.surface, hy, hN, hds, h1, h2, hb⟩

/-- **The circles of `instance_lightlike` and of `instance_btz` exist**, for both signs. -/
theorem exists_instances (b : Bool) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (.lightlike b false 2) ∧ Example Δ.suspStructure 0) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (GammaLinkCircle.btzType b) ∧ Example Δ.suspStructure 1 := by
  obtain ⟨L, _, C, Δ, hC, -⟩ := DeSitterSide.instance_singular_photon b (.lightlike b false 2) (Or.inl ⟨false, rfl⟩)
  obtain ⟨⟨L', _, C', Δ', hC', -⟩, -⟩ := HyphypRegular.exists_instances b
  exact ⟨⟨L, inferInstance, C, Δ, hC, (instance_lightlike Δ hC).1⟩, L', inferInstance, C', Δ', hC', (instance_btz Δ' hC').1⟩

end Instances

/-! ## 4. The convention of the sign is used -/

section Needed

/-- **`A.IsPositiveGlue` cannot be dropped, nor replaced by `A.IsPositive`**, in `hyphypHolds_of_isPositiveGlue` and `thierry_of_circles`: on the completed double `S̄₂` of
`GX.HyphypNonPositive.exists_conclusionFails_one` (through `GX.HyphypRegular.regular_needed`) all the other hypotheses hold, the circles of photons included, `A.IsPositive` holds, and `A.IsPositiveGlue` does not; `HyphypHolds`
fails, and none of the four situations holds. Which of the two is the printed « positive » is OQ-179, not decided here. -/
theorem isPositiveGlue_needed : ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M),
    IsClosedCausalHSSurface A ∧ (∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) ∧ (∀ b, ∀ H ∈ A.hypRegions b, AnglesLe A H) ∧
      (∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) ∧ A.IsPositive ∧ ¬ A.IsPositiveGlue ∧
      ¬ ThierryAssembly.HyphypHolds A ∧ ∀ i, ¬ discSituation A i := by
  obtain ⟨M, _, A, hS, hp, hng, hs, hang, ⟨T₀, hT₀⟩, hhyp, h⟩ := HyphypRegular.regular_needed
  haveI := hS.compactSpace
  have hA := hS.isSingularHSSurface
  haveI := hA.1.t2Space
  have hhd := not_highDegree_of_isCausal hS.isCausal
  have hfail : ∀ b, ∀ H ∈ A.hypRegions b, ¬ IsOpenDisk (hypCompletion A H) := fun b H hH => by
    obtain ⟨⟨C, hC⟩, h2⟩ := h T₀ hT₀ b H hH
    exact (h2 C hC).1
  refine ⟨M, _, A, hS, hs, hang, fun Y hY => ?_, hp, hng, fun h2 => ?_, fun i hi => ?_⟩
  · obtain ⟨b, T, H, hY'⟩ := component_sides hA hhd hY
    obtain ⟨H', hH'⟩ := hhyp (!b)
    have hT := hY'.mem_ds
    obtain ⟨⟨C, hC⟩, h2⟩ := h T hT b H hY'.mem_hyp
    obtain ⟨⟨C', hC'⟩, -⟩ := h T hT (!b) H' hH'
    have s := sides_of_isAdjacentAlong hA hhd hT hY'.mem_hyp hC
    have s' := sides_of_isAdjacentAlong hA hhd hT hH' hC'
    have n := mem_nonisolatedComponents_of_sides hA hhd hC.component s
    have n' := mem_nonisolatedComponents_of_sides hA hhd hC'.component s'
    have hne : C ≠ C' := by
      rintro rfl
      obtain ⟨z, hz, hz'⟩ := id n
      have hzC : z ∈ C := hz' ▸ mem_connectedComponentIn hz
      have := bdPart_sign_unique hz.1 (s.sign hzC) (s'.sign hzC)
      cases b <;> simp at this
    obtain ⟨g1, g2⟩ := RegionShapes.region_hyps hS.isCausal.2 hs T hT
    have hR := ((shape_of_adjacent hA hhd hT g1 g2 hY'.mem_hyp hC).resolve_right fun hd => (h2 C hC).2 (Or.inl hd)).1
    rcases eq_or_eq_of_annulus hA hhd hT hR n hC n' s'.closure_ds hne hY hY'.closure_ds with rfl | rfl
    · exact hC.circle
    · exact hC'.circle
  · obtain ⟨H, hH⟩ := hhyp true
    obtain ⟨⟨C, hC⟩, h3⟩ := h T₀ hT₀ true H hH
    exact (h2 T₀ hT₀ true H hH C hC).elim (h3 C hC).1 (h3 C hC).2
  · fin_cases i
    · obtain ⟨-, Vm, -, -, hm, -, -, hD, -⟩ : ThierryAssembly.ThierryRegularBar A := ThierryAssembly.regularBar_of_regular hA hi
      exact hfail false Vm (by rw [hm]; rfl) hD
    · obtain ⟨⟨h', -⟩ | ⟨h', -⟩, -⟩ : A.ThierryHoles := hi <;> exact (hhyp _).ne_empty h'
    · obtain ⟨b, hb, -⟩ : A.ThierryBigBang := hi
      rw [hb] at hT₀; exact hT₀
    · exact (hhyp _).ne_empty (show ThierryAssembly.ThierryWhiteBlackOne A from hi).1

end Needed

end GX.HyphypNoTachyon
