import GX.BBS.HSTurnTachyon
import GX.BBS.HSMisnerNear
import GX.BBS.HSRegionShapesTachyon
import GX.BBS.HSHyphypNoTachyon

/-!
# `bbsprop:hyphyp` with tachyons in the de Sitter region, in the convention of sign of record

Research target `T-bbs-hyphyp-tachyon` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N66 § 5). `papers/bbs/legacy/labeled/colI_v1.tex` l.2056–2063. **No label is marked.** 0 `sorry`, standard axioms only.

**What is proved.** The printed statement, for `Σ` closed, connected and causal, with two provisos:
* **the sign**: « positive » is read in the convention of record, `GX.SingularHSStructure.IsPositiveGlue` (DEC-232, DEC-250 (b)). Which convention l.906–921 mean is the open question OQ-179, not decided here. In the literal reading, `GX.SingularHSStructure.IsPositive`, the statement fails on a surface with all its other
  hypotheses (`isPositive_not_enough`), orientation (l.949) being argued and not formalized, SCOPE (e);
* **one hypothesis that is not printed**: no point of `T` with a link based at a point of `dS²`, of degree `2`, has trivial holonomy. By DEC-323 (a), (b) such a point is a regular point declared singular, and the statement of record is for the surfaces without such a point in `dS²(Σ)`; it is asked here of the points of `T` only.

Tachyons are allowed in `T`, any number, and light-like points on `C`. This contains the forms of `GX.BBS.HSHyphypNoTachyon` and `GX.BBS.HSHyphypRegular`, where the singular points of `T` are BTZ-like.

> Let $\Sigma$ be a positive, causal singular HS-surface.
> Let $T$ be a de Sitter component of $\Sigma$ adjacent to a hyperbolic region $H$ along a circle of photons $C$. If
> the completion $\bar{H}$ of $H$ is not homeomorphic to the disk, then
> either $T$ is a disk containing exactly one BTZ-like singularity, or the boundary of $T$ in $\Sigma$ is the disjoint union
> of $C$ and one extreme BTZ-like singularity. (l.2058–2062)
>
> In all this {section} $\Sigma$ denotes a closed (compact without boundary) connected positive causal HS-surface. (l.1862)
>
> We recall that $\Sigma$ is assumed to be positive, \textit{i.e.} that
> all non-time-like singularities of non-vanishing degree have degree $2$ and are positive. (l.2022–2023)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`; `T ∈ A.dsRegions`; `H ∈ A.hypRegions b`, `b` either sign; `C` a circle of photons along which they are adjacent, `GX.PosposBothAssembly.IsAdjacentAlong A T H C`; `H̄ = GX.HyphypNonPositive.hypCompletion A H`, `H` and the cuspidal points of its closure.
`S₂ = GX.LeafExtended.sTwo A`: the points with a link at a point of `dS²`, of degree `2`, tachyons and points of trivial holonomy. « Non-trivial holonomy » at `x ∈ S₂` is `GX.CycleReturn.HasHolonomyAt A x`. A « closed continued leaf » in `T` is `GX.LeafExtended.HasClosedExtLeafIn A ε T`, `ε = ±1` the foliation: a leaf closed through a point of `S₂`.
« Positive of record » at a point is `GX.SingularHSStructure.IsPositiveGlueAt`. **(D)** is the conclusion « `H` is an open disc, `frontier H = C` and `H̄ = H`; or the printed conclusion `GX.HyphypNonPositive.HyphypConcl A T C` holds ».

* **The printed form** `hyphypConcl_of_hyps`: `HyphypHyps A T H C`, `A.IsPositiveGlue`, the points of `T ∩ S₂` of non-trivial holonomy; then `HyphypConcl A T C`. `alternatives_exclusive`: the two printed alternatives exclude each other, for a de Sitter region of a compact singular HS-surface and a `C` homeomorphic to `Circle`. `holonomy_iff`: « every point of `S₂` has
  non-trivial holonomy » is « no point has a link at `p̄` based at a point of `dS²`, of type `.trivialHolonomy 2` », the wording of DEC-323 (a).
* **One pair, general form** `disc_or_concl`: `A` a singular HS-surface, `M` compact, no photon of degree `≥ 4`; no closed causal curve contained in `T` and no closed continued leaf in `T`, `ε = ±1`; the points of `T ∩ 𝒮` BTZ-like or in `S₂`, those of `T ∩ S₂` positive of record; the cone angles of `H` `≤ 2π`; the singular points of `C` positive of record. Then (D). Trivial holonomy is allowed.
  `disc_or_concl_of_isCausal`: `A` a singular HS-surface, `M` compact, `A.IsCausal`, the points of `T ∩ S₂` positive of record and of non-trivial holonomy, the cone angles of `H` `≤ 2π`, the singular points of `C` positive of record. Then (D).
* **All the pairs**, for `bbsthm:thierry`. `forall_disc_or_concl`: `Σ` closed, connected, causal, `A.IsPositiveGlue`, the points of `S₂` of non-trivial holonomy; then (D) for every adjacent pair, so with **the disc `H` and not only `H̄`**. `hyphypHolds`: under the same hypotheses `GX.ThierryAssembly.HyphypHolds A`, the input (I2) of `GX.ThierryAssembly.thierry_of_inputs`.
* **With « no closed continued leaf » as a hypothesis** (the forms that DEC-323 (b) keeps beside), in place of the holonomies: `forall_disc_or_concl_of_noClosedExtLeaf`, `hyphypHolds_of_noClosedExtLeaf`, for `ε = ±1` in every de Sitter region; `hyphypConcl_of_hyps_of_noClosedExtLeaf`, in `T`.
* **Special cases**, proved from `disc_or_concl` with the same statements: `disc_or_concl_of_btz` is `GX.HyphypNoTachyon.disc_or_concl`, `disc_or_concl_of_regular_circle` is `GX.HyphypRegular.disc_or_concl`. `notMem_sTwo_of_btz`: a BTZ-like point is not in `S₂`.
* **The sign is used** `isPositive_not_enough`: on the completed double `S̄₂` there are `T`, `H`, `C` with `HyphypHyps A T H C`, `A.IsPositive`, `¬ A.IsPositiveGlue` and `S₂ = ∅`, for which `HyphypConcl A T C` fails.
* **Instances.** `instance_btz`: the suspension of every BTZ-like circle, both signs, all the hypotheses of `hyphypConcl_of_hyps`: `H̄ = H` is an open annulus, `T` an open disc with one BTZ-like point; `exists_btz`: such circles exist. `instance_btz_declared`: the same with any point `σ` of `C` declared singular.
  `instance_spacelike`: the suspension of a circle of type `.spacelike false 2`, all the hypotheses of `forall_disc_or_concl`: `T` contains two tachyons, for each sign `b` it is adjacent to some `H ∈ A.hypRegions b`, which is a disc with `frontier H = C` and `H̄ = H`, and the printed conclusion fails; the hypotheses hold too with any point `σ` of `C` declared singular.
* **A regular photon declared singular** (§ 3), `GX.LeafExtended.declareAt A σ`, `Σ` having other singular points or not: `isApexLink_declareAt_iff` (the other links are kept), `parts_declareAt` (`σ` any regular point), `exists_link_declared`, `surface_declareAt` (the hypotheses on `Σ` of `forall_disc_or_concl` are kept, and `S₂`), `regions_declareAt` (the regions, the adjacent pairs, `H̄`).

## The proof

`T` is an open disc with one BTZ-like point, the first alternative, or an open annulus without BTZ-like point (`GX.RegionShapesTachyon.shape_of_adjacent`). In the second case its other end is one extreme BTZ-like point, the second alternative, or a component of the non-isolated photons (`GX.AnnulusSides.dsRegion_other_boundary_component`). Then every singular point of `T` is in `S₂`, and the developing map of `C`
from the de Sitter side is onto (`GX.TurnTachyon.turn_tachyon`); the singular points of `C` being positive of record, so is the one from the hyperbolic side (`GX.SideLocal.Hyps.surjective_of_positiveGlue`); and `H` is a disc (`GX.HypDegreeZero.isOpenDisk_of_surjective`, cone angles `≤ 2π`). That the singular points of `T` are BTZ-like or in `S₂` comes from causality
(`GX.MisnerNear.sing_of_isCausal`); that there is no closed continued leaf, from the sign and the non-trivial holonomies (`GX.TachyonCycle.noClosedExtLeafIn_surface`), and this is the only use of the holonomies.

This is not the printed proof: the regularization (l.2074–2096), the model `T′ = W/⟨γ₀⟩` (l.2097–2116) and the return maps (l.2131–2148) are not used. Of the three only the model is in the library, for every hyperbolic `γ₀` (`GX.ModelGamma.model_gamma`). No error of the printed proof is claimed here.

## Hypothesis checklist

`hyphypConcl_of_hyps`, word by word.

| BBS | here |
|---|---|
| « positive » (l.2058, l.1862; l.1509–1511, l.2022–2023) | ⚠ **a reading**: `A.IsPositiveGlue`, the convention of record (OQ-179 open). In the literal reading the statement fails: `isPositive_not_enough`, orientation being argued |
| « causal » (l.2058, l.1862; l.1116) | ✓ `HyphypHyps.surface.isCausal`: no singular point of degree `≥ 4`, no closed causal curve; the latter is one of the regular part (DEC-231 (a)) |
| « singular HS-surface » (l.2058) | ✓ `HyphypHyps.surface.isSingularHSSurface`; « oriented » (l.949) is not asked |
| « closed (compact without boundary) connected » (l.1862) | ✓ `HyphypHyps.surface`, `compactSpace` and `connectedSpace`; without boundary in `IsSingularHSSurface`. Connected is not used |
| « $T$ […] a de Sitter component of $\Sigma$ » | ✓ `HyphypHyps.mem_dsRegions` |
| « a hyperbolic region $H$ » | ✓ `HyphypHyps.mem_hypRegions`, future or past |
| « adjacent to […] along a circle of photons $C$ » | ✓ `HyphypHyps.adjacent` (DEC-314 (a)): `C` a component of the photons, homeomorphic to `Circle`, in `closure T ∩ closure H`; singular points allowed on `C` |
| « the completion $\bar{H}$ of $H$ is not homeomorphic to the disk » (l.1941–1942) | ✓ `HyphypHyps.completion_not_disk` (DEC-314 (b), (c)) |
| — | ✗ **added**: the points of `T ∩ S₂` have non-trivial holonomy (DEC-323; not printed) |
| « $T$ is a disk containing exactly one BTZ-like singularity » | ✓ first clause of `HyphypConcl`: `IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x`; other singular points, tachyons, are not excluded |
| « the boundary of $T$ in $\Sigma$ is the disjoint union of $C$ and one extreme BTZ-like singularity » | ✓ second clause: `∃ x ∉ C, A.IsExtremeBTZLikeAt x ∧ frontier T = insert x C` |
| « either […] or » | ✓ `∨` in `HyphypConcl`; not both, by `alternatives_exclusive` |

No cited input is a hypothesis: `GX.CompactOneManifoldInput` (DEC-295) is not used, « homeomorphic to `Circle` » being a clause of « adjacent along ».

## SCOPE (disclosed)

* **(a) What is left of the printed statement**: the reading of « positive » (OQ-179) and the added hypothesis on the holonomies, which is the statement of record by DEC-323. Nothing else is added to `HyphypHyps`.
* **(b) Trivial holonomy.** If `T ∩ S₂` has points of trivial holonomy, the conclusion is proved under « no closed continued leaf in `T` » only. Whether it holds without this is not decided here, nor whether the hypothesis is needed on a compact surface.
* **(c) Positive.** `isPositive_not_enough` is no counterexample in the convention of record. Of the sign, `disc_or_concl` uses: the cone angles of `H` `≤ 2π`, a clause of both conventions, and the convention of record at the points of `T ∩ S₂` and at the singular points of `C`.
* **(d) What the instances do not have.** No instance here has a tachyon in `T` together with an `H̄` that is not a disc; one is described by hand, not compiled, in `lean-gx/campaign/T-bbs-hyphyp-tachyon/AUDIT-1.json`, `hand_instance`. With tachyons, the hypotheses proved to hold together are those of `forall_disc_or_concl`, not those of `hyphypConcl_of_hyps`. The singular point `σ` on `C` has trivial holonomy (type `.trivialHolonomy 2`): it is a singular point of the library, not a light-like singularity of
  l.917–921 of non-trivial holonomy. For the latter on `C`, with `T` without singular point and `H` a disc, see `GX.HyphypNoTachyon.instance_lightlike`. No instance here has the second alternative together with an `H̄` that is not a disc; for the second alternative alone see `GX.HyphypNonPositive.extreme_hyphyp`. In `instance_btz` `S₂ = ∅`, so the
  condition on the holonomies is empty there.
* **(e) « An oriented surface »** (l.949) is not a clause of `IsSingularHSSurface`; as in `GX.BBS.HSHyphypNonPositive` it is argued and not formalized that the surfaces of the instances and `S̄₂` are orientable: the chart changes are in `SO₀(1,2)`, which preserves an orientation of `HS²`, and the singular set is discrete.
* **(f) `bbsthm:thierry`** is not proved here. `forall_disc_or_concl` is the form for its case (1), with the discs `H`; `GX.HyphypRegular.thierry_of_disc_or_concl`, which goes from this form to the surface, asks that the singular points in `dS²(Σ)` be BTZ-like. Without that condition, under the hypotheses of `forall_disc_or_concl` and with the components of the non-isolated photons given to be circles: `GX.Thierry.thierry_of_circles`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSTurnTachyon`, `GX.BBS.HSMisnerNear`, `GX.BBS.HSRegionShapesTachyon`, `GX.BBS.HSHyphypNoTachyon`; `disc_or_concl`, `forall_disc_or_concl`, `hyphypHolds` and the first part of `instance_spacelike` come from the audit of T-bbs-ds-turn-tachyon; `parts_declareAt`
follows `GX.HyphypRegular.parts_declareAt`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX
open GX.RegionGraph GX.HyphypNonPositive GX.PhotonSides GX.AnnulusSides GX.RegionFrontier GX.LeafExtended
open GX.HypDegreeZero (AnglesLe)
open GX.PosposBothAssembly (IsAdjacentAlong)
open GX.CycleReturn (HasHolonomyAt)

namespace GX.HyphypTachyon

universe u

/-! ## 1. One pair of regions -/

section Local

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H C : Set M} {b : Bool}

/-- **One pair `(T, H)`, tachyons allowed in `T` and light-like points on `C`** (`bbsprop:hyphyp`, in the convention of record, in its general form). `A` is a singular HS-surface on a compact `M`, no photon of which has
degree `≥ 4`; the de Sitter region `T` contains no closed causal curve and, for `ε = ±1`, no closed `ε`-leaf continued through the points of `S₂` (`GX.LeafExtended.HasClosedExtLeafIn`); every singular point of `T` is
BTZ-like or in `S₂`, and those in `S₂` satisfy `GX.SingularHSStructure.IsPositiveGlueAt`; the cone angles of `H` are `≤ 2π`; `T` is adjacent to `H` along the circle of photons `C`, every singular point of which satisfies
`IsPositiveGlueAt`. Then `H` is an open disc, `frontier H = C` and `H̄ = H`; or the printed conclusion holds. Points of `S₂` of trivial holonomy are allowed. -/
theorem disc_or_concl [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hx : ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x)
    (hH : H ∈ A.hypRegions b) (hang : AnglesLe A H) (hadj : IsAdjacentAlong A T H C)
    (hpos : ∀ z ∈ C, z ∈ A.sing → A.IsPositiveGlueAt z) :
    (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C := by
  have hS := sides_of_isAdjacentAlong hA hhd hT hH hadj
  have hCn := mem_nonisolatedComponents_of_sides hA hhd hadj.component hS
  obtain ⟨z₀, hz₀, hz₀'⟩ := id hadj.component
  have hzC : z₀ ∈ C := hz₀' ▸ mem_connectedComponentIn hz₀
  -- the shape of `T`
  rcases RegionShapesTachyon.shape_of_adjacent hA hhd (one_pow 2) hT hc (hx 1 (one_pow 2)) hs hCn
    ⟨z₀, hzC, hS.closure_ds hzC⟩ hadj.circle with ⟨hR, hb⟩ | hd
  swap
  · exact Or.inr (Or.inl hd)
  -- the other end of the annulus
  obtain ⟨C', -, -, -, hd, hf, h | h⟩ := dsRegion_other_boundary_component hA hhd hT hR hadj
  · obtain ⟨x, rfl, -, hx⟩ := h
    exact Or.inr (Or.inr ⟨x, fun h => disjoint_left.1 hd h rfl, hx, by rw [hf, union_singleton]⟩)
  have hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z := by
    rw [hf]
    exact fun z hz => hz.elim (HyphypNoTachyon.nonisolated_of_mem hCn) (HyphypNoTachyon.nonisolated_of_mem h)
  -- the developing map of `C`, from the de Sitter side, then from the hyperbolic side
  have h2 : ∀ x ∈ T ∩ A.sing, x ∈ sTwo A := fun x hx => (hs x hx).resolve_left (hb x hx.1)
  have hm : (C ∩ closure T ∩ bdPart A b).Nonempty := ⟨z₀, ⟨hzC, hS.closure_ds hzC⟩, hS.sign hzC⟩
  obtain ⟨⟨E, DS, hP⟩, hon⟩ := TurnTachyon.turn_tachyon hA hhd hT hc hx (fun x hx => ⟨h2 x hx, hp x ⟨hx.1, h2 x hx⟩⟩) hiso hCn hadj.circle hm
  obtain ⟨H', h'⟩ := SideLocal.Hyps.of_adjacent hA hhd hT hCn hadj.circle hm
  have hzH : (C ∩ closure H).Nonempty := ⟨z₀, hzC, (hadj.subset hzC).2⟩
  obtain ⟨-, rfl⟩ := h'.sides.hyp_unique b H hH hzH
  obtain ⟨D, hD⟩ := HypDegreeLightlike.exists_isHypSidePair hA hhd hCn hadj.circle hH hzH hP.cover
  exact Or.inl (HypDegreeZero.isOpenDisk_of_surjective hA hH isClosed_closure.isCompact hang hD (h'.surjective_of_positiveGlue hpos hP (hon E DS hP) hD))

/-- **One pair on a causal surface, the points of `T ∩ S₂` of non-trivial holonomy.** `A` is a causal singular HS-surface on a compact `M`; every point of `T ∩ S₂` satisfies `IsPositiveGlueAt` and has a link of non-trivial
holonomy (`GX.CycleReturn.HasHolonomyAt`); the cone angles of `H` are `≤ 2π`, `T` is adjacent to `H` along `C`, every singular point of `C` satisfies `IsPositiveGlueAt`. The conclusion of `disc_or_concl`. The non-trivial holonomies
serve only to exclude the closed continued leaves of `T` (`GX.TachyonCycle.noClosedExtLeafIn_surface`). -/
theorem disc_or_concl_of_isCausal [CompactSpace M] (hA : IsSingularHSSurface M A) (h : A.IsCausal) (hT : T ∈ A.dsRegions)
    (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x)
    (hH : H ∈ A.hypRegions b) (hang : AnglesLe A H) (hadj : IsAdjacentAlong A T H C)
    (hpos : ∀ z ∈ C, z ∈ A.sing → A.IsPositiveGlueAt z) :
    (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C := by
  have hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T := fun ⟨γ, h1, _⟩ => h.2 ⟨γ, h1⟩
  exact disc_or_concl hA (not_highDegree_of_isCausal h) hT hc (fun ε hε => TachyonCycle.noClosedExtLeafIn_surface hA hε hT hc hp)
    (fun x hx => MisnerNear.sing_of_isCausal h x hx.2 (dsRegions_subset hT hx.1)) (fun x hx => (hp x hx).1) hH hang hadj hpos

/-- **The two printed alternatives exclude each other** (« either [...] or », l.2061): on a compact singular HS-surface, if the de Sitter region `T` is an open disc and `C` is homeomorphic to `Circle`, `frontier T` is not the
disjoint union of `C` and one point, whatever the type of this point: the frontier of an open disc region is connected. -/
theorem alternatives_exclusive [CompactSpace M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) (hC : Nonempty (C ≃ₜ Circle))
    (hD : IsOpenDisk T) : ¬ ∃ x, x ∉ C ∧ frontier T = insert x C := by
  haveI := hA.1.t2Space
  rintro ⟨x, hx, hf⟩
  obtain ⟨φ⟩ := hC
  haveI : CompactSpace C := φ.symm.compactSpace
  have hCc : IsClosed C := (isCompact_iff_compactSpace.2 inferInstance).isClosed
  have h := (IsRegion.disk hA (Or.inl hT) hD).1.isPreconnected
  rw [hf] at h
  obtain ⟨y, -, h1, h2⟩ := isPreconnected_closed_iff.1 h {x} C isClosed_singleton hCc (fun y hy => hy)
    ⟨x, mem_insert _ _, rfl⟩ ⟨φ.symm 1, mem_insert_of_mem _ (φ.symm 1).2, (φ.symm 1).2⟩
  exact hx ((show y = x from h1) ▸ h2)

/-- **The points excluded by DEC-323 (a), (b)**: every point of `S₂` has a link of non-trivial holonomy if and only if no point has a link at `p̄` based at a point of `dS²` and of type `.trivialHolonomy 2`. -/
theorem holonomy_iff : (∀ x ∈ sTwo A, HasHolonomyAt A x) ↔ ∀ (x : M) (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L),
    A.IsApexLink x K → K.pt ∈ HS.piece 2 .deSitter → ¬ K.HasType (.trivialHolonomy 2) := by
  constructor
  · intro h x L _ K hK hpt ht
    have ht' := GammaLinkCircle.hasType_iff.1 ht
    obtain ⟨L', _, K', hK', hne⟩ := h x ⟨L, inferInstance, K, hK, hpt, by rw [ht']; rfl⟩
    exact hne (hK'.linkType_eq hK ▸ ht')
  · rintro h x ⟨L, _, K, hK, hpt, -⟩
    exact ⟨L, inferInstance, K, hK, fun ht => h x L inferInstance K hK hpt (GammaLinkCircle.hasType_iff.2 ht)⟩

/-- A BTZ-like point is not in `S₂`: its links have degree `0`. -/
theorem notMem_sTwo_of_btz {x : M} (h : A.IsBTZLikeAt x) : x ∉ sTwo A := by
  rintro ⟨L, _, K, hK, -, hd⟩
  obtain ⟨L', _, K', hK', h | h⟩ := h <;> rw [hK'.linkType_eq hK, GammaLinkCircle.hasType_iff.1 h] at hd <;> exact absurd hd (by decide)

/-- **`GX.HyphypNoTachyon.disc_or_concl` is a special case** of `disc_or_concl`: the same statement, proved from it. If the singular points of `T` are BTZ-like, `T ∩ S₂` is empty and no leaf of `T` is continued. -/
theorem disc_or_concl_of_btz [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x)
    (hH : H ∈ A.hypRegions b) (hang : AnglesLe A H) (hadj : IsAdjacentAlong A T H C)
    (hpos : ∀ z ∈ C, z ∈ A.sing → A.IsPositiveGlueAt z) :
    (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C :=
  disc_or_concl hA hhd hT hc (fun _ hε => RegionShapesTachyon.no_closed_of_btz hA hε hT hs) (fun x hx => Or.inl (hs x hx))
    (fun x hx => absurd hx.2 (notMem_sTwo_of_btz (hs x ⟨hx.1, sTwo_subset_sing hx.2⟩))) hH hang hadj hpos

/-- **`GX.HyphypRegular.disc_or_concl` is a special case** too: the same statement, for a `C` without singular point, where the condition on the signs is empty. -/
theorem disc_or_concl_of_regular_circle [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x)
    (hH : H ∈ A.hypRegions b) (hang : AnglesLe A H) (hadj : IsAdjacentAlong A T H C) (hns : ∀ z ∈ C, z ∉ A.sing) :
    (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C :=
  disc_or_concl_of_btz hA hhd hT hc hs hH hang hadj fun z hz h => absurd h (hns z hz)

end Local

/-! ## 2. The proposition on the surfaces of l.1862, and all the pairs -/

section Global

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H C : Set M}

/-- **All the pairs, with « no closed continued leaf » as a hypothesis**: `Σ` closed, connected, causal, `A.IsPositiveGlue`, and no de Sitter region contains a closed `ε`-leaf continued through `S₂`, `ε = ±1`. For every adjacent
pair, `H` is an open disc, `frontier H = C` and `H̄ = H`, or the printed conclusion holds. Points of `S₂` of trivial holonomy are allowed (DEC-323 (b), the forms kept beside). -/
theorem forall_disc_or_concl_of_noClosedExtLeaf (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue)
    (hx : ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T) :
    ∀ T ∈ A.dsRegions, ∀ b, ∀ H ∈ A.hypRegions b, ∀ C, IsAdjacentAlong A T H C →
      (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C := by
  haveI := hS.compactSpace
  exact fun T hT b H hH C hadj => disc_or_concl hS.isSingularHSSurface (not_highDegree_of_isCausal hS.isCausal) hT
    (fun ⟨γ, h1, _⟩ => hS.isCausal.2 ⟨γ, h1⟩) (hx T hT) (fun x hx => MisnerNear.sing_of_isCausal hS.isCausal x hx.2 (dsRegions_subset hT hx.1))
    (fun x hx => hp x (sTwo_subset_sing hx.2)) hH (HypDegreeZero.anglesLe_of_isPositive hH (Or.inr hp)) hadj fun z _ hz => hp z hz

/-- **All the pairs, for the surfaces of DEC-323**: `Σ` closed, connected, causal, `A.IsPositiveGlue`, every point of `S₂` with a link of non-trivial holonomy. For every adjacent pair `(T, H)` along `C`, `H` **itself** is an open disc,
`frontier H = C` and `H̄ = H`, or the printed conclusion holds. This is the form for `bbsthm:thierry`, whose case (1) speaks of the regions `H` (l.2181–2182). -/
theorem forall_disc_or_concl (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) :
    ∀ T ∈ A.dsRegions, ∀ b, ∀ H ∈ A.hypRegions b, ∀ C, IsAdjacentAlong A T H C →
      (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C := by
  refine forall_disc_or_concl_of_noClosedExtLeaf hS hp fun T hT ε hε => ?_
  exact TachyonCycle.noClosedExtLeafIn_surface hS.isSingularHSSurface hε hT (fun ⟨γ, h1, _⟩ => hS.isCausal.2 ⟨γ, h1⟩)
    fun x hx => ⟨hp x (sTwo_subset_sing hx.2), hh x hx.2⟩

/-- **(I2) of `GX.ThierryAssembly`**, `HyphypHolds A`: `Σ` closed, connected, causal, `A.IsPositiveGlue`, every point of `S₂` with a link of non-trivial holonomy. For every adjacent pair `H̄` is an open disc or the printed
conclusion holds. No cited input is a hypothesis. -/
theorem hyphypHolds (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) :
    ThierryAssembly.HyphypHolds A := fun T hT b H hH C hadj =>
  (forall_disc_or_concl hS hp hh T hT b H hH C hadj).imp_left fun ⟨h1, _, h2⟩ => h2.symm ▸ h1

/-- `hyphypHolds` with « no closed continued leaf » in place of the holonomies. -/
theorem hyphypHolds_of_noClosedExtLeaf (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue)
    (hx : ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T) : ThierryAssembly.HyphypHolds A := fun T hT b H hH C hadj =>
  (forall_disc_or_concl_of_noClosedExtLeaf hS hp hx T hT b H hH C hadj).imp_left fun ⟨h1, _, h2⟩ => h2.symm ▸ h1

/-- **The printed form, for one triple `(T, H, C)`** (l.2058–2062): all the printed hypotheses, `GX.HyphypNonPositive.HyphypHyps A T H C` (« `H̄` is not homeomorphic to the disk » included) and « positive » in the convention of record,
`A.IsPositiveGlue`; and one that is not printed, that the points of `T ∩ S₂` have a link of non-trivial holonomy (DEC-323). Then the printed conclusion. -/
theorem hyphypConcl_of_hyps (h : HyphypHyps A T H C) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ T ∩ sTwo A, HasHolonomyAt A x) : HyphypConcl A T C := by
  haveI := h.surface.compactSpace
  obtain ⟨b, hH⟩ := h.mem_hypRegions
  refine (disc_or_concl_of_isCausal h.surface.isSingularHSSurface h.surface.isCausal h.mem_dsRegions
    (fun x hx => ⟨hp x (sTwo_subset_sing hx.2), hh x hx⟩) hH (HypDegreeZero.anglesLe_of_isPositive hH (Or.inr hp)) h.adjacent fun z _ hz => hp z hz).resolve_left ?_
  exact fun hD => h.completion_not_disk (hD.2.2.symm ▸ hD.1.2)

/-- `hyphypConcl_of_hyps` with « no closed continued leaf in `T` », `ε = ±1`, in place of the holonomies: points of `S₂` of trivial holonomy are allowed. -/
theorem hyphypConcl_of_hyps_of_noClosedExtLeaf (h : HyphypHyps A T H C) (hp : A.IsPositiveGlue)
    (hx : ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T) : HyphypConcl A T C := by
  haveI := h.surface.compactSpace
  obtain ⟨b, hH⟩ := h.mem_hypRegions
  refine (disc_or_concl h.surface.isSingularHSSurface (not_highDegree_of_isCausal h.surface.isCausal) h.mem_dsRegions
    (fun ⟨γ, h1, _⟩ => h.surface.isCausal.2 ⟨γ, h1⟩) hx
    (fun x hx => MisnerNear.sing_of_isCausal h.surface.isCausal x hx.2 (dsRegions_subset h.mem_dsRegions hx.1))
    (fun x hx => hp x (sTwo_subset_sing hx.2)) hH (HypDegreeZero.anglesLe_of_isPositive hH (Or.inr hp)) h.adjacent fun z _ hz => hp z hz).resolve_left ?_
  exact fun hD => h.completion_not_disk (hD.2.2.symm ▸ hD.1.2)

/-- **In the literal reading of « positive » the statement fails**: on the completed double `S̄₂` (`GX.HyphypNoTachyon.isPositiveGlue_needed`) there are `T`, `H`, `C` with all the hypotheses of `hyphypConcl_of_hyps` but `A.IsPositiveGlue`, and `A.IsPositive` in
its place, for which the printed conclusion fails; `S₂` is empty there. « Oriented » (l.949) is not a clause: that `S̄₂` is orientable is argued, SCOPE (e). Which of the two is the printed « positive » is OQ-179, not decided here. -/
theorem isPositive_not_enough : ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M) (T H C : Set M),
    HyphypHyps A T H C ∧ A.IsPositive ∧ ¬ A.IsPositiveGlue ∧ sTwo A = ∅ ∧ ¬ HyphypConcl A T C := by
  obtain ⟨M, _, A, hS, hs, -, -, hp, hng, hn, -⟩ := HyphypNoTachyon.isPositiveGlue_needed
  rw [ThierryAssembly.hyphypHolds_iff hS] at hn
  push Not at hn
  obtain ⟨T, H, C, h, hc⟩ := hn
  exact ⟨M, _, A, T, H, C, h, hp, hng, eq_empty_iff_forall_notMem.2 fun x hx =>
    notMem_sTwo_of_btz (hs x (sTwo_subset_sing hx) (sTwo_subset_dsPart hx)) hx, hc⟩

end Global

/-! ## 3. A regular photon declared singular -/

section Declared

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H C : Set M} {σ : M}

/-- Off `σ` the identity is an HS-isomorphism from `A` to `A` with `σ` declared singular. -/
theorem isIso_declareAt [T1Space M] (A : SingularHSStructure M) (σ : M) :
    A.IsIso (declareAt A σ) ((OpenPartialHomeomorph.refl M).restrOpen {σ}ᶜ isOpen_compl_singleton) := by
  refine ⟨fun z hz => ?_, fun z _ _ e he hze e' he' hze' => ?_⟩
  · have hz' : z ≠ σ := hz.2
    show z ∈ A.sing ∪ {σ} ↔ z ∈ A.sing
    simp [hz']
  · obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he'
    have hz0 : z ∈ e₀.source := by have : z ∈ e'.source := hze'; rw [hes] at this; exact this.1
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e₀ he₀) hze hz0
    exact ⟨g, hg.mono fun y hy => (hee y).trans hy⟩

/-- The links at the points other than `σ` are the same. -/
theorem isApexLink_declareAt_iff [T1Space M] {y : M} (hy : y ≠ σ) {L : Type} [TopologicalSpace L] {K : GammaLinkCircle L} :
    (declareAt A σ).IsApexLink y K ↔ A.IsApexLink y K :=
  ⟨fun h => SingularHSStructure.IsApexLink.of_isIso (isIso_declareAt A σ) ⟨trivial, hy⟩ h,
    fun h => SingularHSStructure.IsApexLink.of_isIso (isIso_declareAt A σ).symm
      ((OpenPartialHomeomorph.mapsTo _) (show y ∈ _ from ⟨trivial, hy⟩)) h⟩

/-- **The parts of `Σ` do not change** when a regular point is declared singular, `Σ` having other singular points or not (`GX.HyphypRegular.parts_declareAt` is the case `A.sing = ∅`). -/
theorem parts_declareAt [T1Space M] (hσ : σ ∉ A.sing) :
    (∀ b, (declareAt A σ).hypPart b = A.hypPart b) ∧ (declareAt A σ).dsPart = A.dsPart ∧ (declareAt A σ).photonPart = A.photonPart := by
  obtain ⟨e, he, hxe⟩ := A.exists_chart hσ
  have hl := HypDegreeZero.isApexLink_declareAt he hxe
  have key : ∀ P, (declareAt A σ).regPiece P ∪ (declareAt A σ).singPiece P = A.regPiece P ∪ A.singPiece P := fun P => by
    ext y
    constructor
    · rintro (⟨e₁, he₁, hy, hd⟩ | ⟨L, _, K, hK, hd⟩)
      · obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he₁
        rw [hes] at hy
        exact Or.inl ⟨e₀, he₀, hy.1, by rwa [← hee]⟩
      · by_cases hyx : y = σ
        · subst hyx
          refine Or.inl ⟨e, he, hxe, ?_⟩
          rw [HS.mem_piece_iff_region] at hd ⊢
          rw [← hd, hl.region_eq_all hK]; rfl
        · exact Or.inr ⟨L, inferInstance, K, (isApexLink_declareAt_iff hyx).1 hK, hd⟩
    · rintro (⟨e₀, he₀, hy, hd⟩ | ⟨L, _, K, hK, hd⟩)
      · by_cases hyx : y = σ
        · subst hyx
          exact Or.inr ⟨_, inferInstance, _, HypDegreeZero.isApexLink_declareAt he₀ hy, hd⟩
        · exact Or.inl ⟨_, ⟨e₀, he₀, rfl⟩, by rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hy, hyx⟩, hd⟩
      · exact Or.inr ⟨L, inferInstance, K, (isApexLink_declareAt_iff (ne_of_mem_of_not_mem hK.mem_sing hσ)).2 hK, hd⟩
  have h1 : ∀ b, (declareAt A σ).hypPart b = A.hypPart b := fun b => key _
  have h2 : (declareAt A σ).dsPart = A.dsPart := key .deSitter
  exact ⟨h1, h2, by rw [SingularHSStructure.photonPart, SingularHSStructure.photonPart, h1, h1, h2]⟩

/-- **A regular photon declared singular is a light-like point of trivial holonomy and degree `2`.** -/
theorem exists_link_declared [T1Space M] (hσ : σ ∉ A.sing) (hσP : σ ∈ A.photonPart) : ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L),
    (declareAt A σ).IsApexLink σ K ∧ K.HasType (.trivialHolonomy 2) ∧ Causal.Flat.minkQ (K.pt : Causal.Minkowski 2) = 0 ∧ K.IsPositiveGlue := by
  obtain ⟨e, he, hxe⟩ := A.exists_chart hσ
  have hd := (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hσ).1 hσP e he hxe
  have hreg : HS.region (e σ) ≠ .hypPlus ∧ HS.region (e σ) ≠ .hypMinus := by
    rcases hd with hd | hd <;> rw [HS.region_eq_of_mem hd] <;> exact ⟨by decide, by decide⟩
  exact ⟨_, inferInstance, _, HypDegreeZero.isApexLink_declareAt he hxe, hasType_regular hreg, (HS.minkQ_eq_zero_iff_mem_bd _).2 hd,
    GammaLinkCircle.isPositiveGlue_regular _⟩

/-- **The hypotheses on `Σ` are kept** when a regular photon `σ` is declared singular: closed, connected, causal singular HS-surface; positive of record; every point of `S₂` of non-trivial holonomy. `S₂` does not change. -/
theorem surface_declareAt [T1Space M] (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x)
    (hσ : σ ∉ A.sing) (hσP : σ ∈ A.photonPart) :
    IsClosedCausalHSSurface (declareAt A σ) ∧ (declareAt A σ).IsPositiveGlue ∧ sTwo (declareAt A σ) = sTwo A ∧
      ∀ x ∈ sTwo (declareAt A σ), HasHolonomyAt (declareAt A σ) x := by
  haveI := hS.compactSpace
  have hA := hS.isSingularHSSurface
  haveI := hA.1.t2Space
  obtain ⟨L₀, _, K₀, hK₀, ht₀, hq₀, hp₀⟩ := exists_link_declared hσ hσP
  have hne : ∀ y ∈ A.sing, y ≠ σ := fun y hy h => hσ (h ▸ hy)
  have hsing : ∀ y ∈ (declareAt A σ).sing, y ≠ σ → y ∈ A.sing := fun y hy hyx => (show y ∈ A.sing ∪ {σ} from hy).resolve_right hyx
  have hs2 : sTwo (declareAt A σ) = sTwo A := by
    ext y
    constructor
    · rintro ⟨L, _, K, hK, hpt, hd⟩
      have hyx : y ≠ σ := by
        rintro rfl
        have h1 := hK₀.region_eq_all hK
        have h2 := (HS.minkQ_eq_zero_iff_mem_bd _).1 hq₀
        rw [HS.region_eq_of_mem hpt] at h1
        rcases h2 with h2 | h2 <;> rw [HS.region_eq_of_mem h2] at h1 <;> exact absurd h1 (by decide)
      exact ⟨L, inferInstance, K, (isApexLink_declareAt_iff hyx).1 hK, hpt, hd⟩
    · rintro ⟨L, _, K, hK, hpt, hd⟩
      exact ⟨L, inferInstance, K, (isApexLink_declareAt_iff (hne y hK.mem_sing)).2 hK, hpt, hd⟩
  refine ⟨⟨⟨hA.1, ?_, fun y hy => ?_⟩, hS.compactSpace, hS.connectedSpace, fun y hy => ?_, ?_⟩, fun y hy => ?_, hs2, fun y hy => ?_⟩
  · have hf : (declareAt A σ).sing.Finite := (LeafEndsGeneral.finite_sing hA).union (finite_singleton σ)
    haveI := hf.to_subtype
    infer_instance
  · by_cases hyx : y = σ
    · subst hyx
      obtain ⟨Δ, φ, h1, h2, -⟩ := hK₀
      exact ⟨L₀, inferInstance, K₀, Δ, φ, h1, h2⟩
    · obtain ⟨L, _, K, hK⟩ := hA.hasApexLinks y (hsing y hy hyx)
      obtain ⟨Δ, φ, h1, h2, -⟩ := (isApexLink_declareAt_iff hyx).2 hK
      exact ⟨L, inferInstance, K, Δ, φ, h1, h2⟩
  · rintro ⟨L, _, K, hK, hd⟩
    by_cases hyx : y = σ
    · subst hyx
      rw [hK₀.linkType_eq hK, GammaLinkCircle.hasType_iff.1 ht₀] at hd
      simp [LinkType.IsHighDegree] at hd
    · exact hS.isCausal.1 y (hsing y hy hyx) ⟨L, inferInstance, K, (isApexLink_declareAt_iff hyx).1 hK, hd⟩
  · rintro ⟨γ, ⟨hγ, h⟩, h'⟩
    refine hS.isCausal.2 ⟨γ, ⟨hγ, fun s => ?_⟩, h'⟩
    obtain ⟨e, he, δ, hδ, h1⟩ := h s
    obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he
    refine ⟨e₀, he₀, δ, hδ, fun s₁ h₁ => ⟨?_, fun s₂ h₂ h12 => ?_⟩⟩
    · have := (h1 s₁ h₁).1
      rw [hes] at this; exact this.1
    · rw [← hee, ← hee]; exact (h1 s₁ h₁).2 s₂ h₂ h12
  · by_cases hyx : y = σ
    · subst hyx
      exact ⟨L₀, inferInstance, K₀, hK₀, hp₀⟩
    · obtain ⟨L, _, K, hK, hpos⟩ := hp y (hsing y hy hyx)
      exact ⟨L, inferInstance, K, (isApexLink_declareAt_iff hyx).2 hK, hpos⟩
  · rw [hs2] at hy
    obtain ⟨L, _, K, hK, ht⟩ := hh y hy
    exact ⟨L, inferInstance, K, (isApexLink_declareAt_iff (hne y hK.mem_sing)).2 hK, ht⟩

/-- **The regions, the adjacent pairs and `H̄` are kept** when a regular photon is declared singular. -/
theorem regions_declareAt [T1Space M] (hσ : σ ∉ A.sing) (hσP : σ ∈ A.photonPart) : (declareAt A σ).dsRegions = A.dsRegions ∧
    (∀ b, (declareAt A σ).hypRegions b = A.hypRegions b) ∧ (∀ T H C, IsAdjacentAlong A T H C → IsAdjacentAlong (declareAt A σ) T H C) ∧
      ∀ H, hypCompletion (declareAt A σ) H = hypCompletion A H := by
  obtain ⟨p1, p2, p3⟩ := parts_declareAt hσ
  obtain ⟨L₀, _, K₀, hK₀, ht₀, -⟩ := exists_link_declared hσ hσP
  refine ⟨by rw [SingularHSStructure.dsRegions, SingularHSStructure.dsRegions, p2],
    fun b => by rw [SingularHSStructure.hypRegions, SingularHSStructure.hypRegions, p1],
    fun T H C h => ⟨by rw [p3]; exact h.component, h.circle, h.subset⟩, fun H => ?_⟩
  refine congrArg (H ∪ ·) (Set.ext fun y => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨L, _, K, hK, b, hb⟩
    have hyx : y ≠ σ := by
      rintro rfl
      have h1 := hK.linkType_eq hK₀
      rw [GammaLinkCircle.hasType_iff.1 hb, GammaLinkCircle.hasType_iff.1 ht₀] at h1
      exact absurd h1 (by cases b <;> decide)
    exact ⟨L, inferInstance, K, (isApexLink_declareAt_iff hyx).1 hK, b, hb⟩
  · rintro ⟨L, _, K, hK, b, hb⟩
    exact ⟨L, inferInstance, K, (isApexLink_declareAt_iff (ne_of_mem_of_not_mem hK.mem_sing hσ)).2 hK, b, hb⟩

end Declared

/-! ## 4. Instances -/

section Instances

variable {L : Type} [TopologicalSpace L] {K : GammaLinkCircle L}

/-- **All the hypotheses of `hyphypConcl_of_hyps` at once, `H̄` not a disc: the suspension of every BTZ-like circle**, both signs `ε`. `T` is an open disc, the only BTZ-like point of which is `p̄`; `H̄ = H` is an open annulus; the conclusion holds by its first alternative.
`S₂` is empty, so the condition on the holonomies is empty. -/
theorem instance_btz (Δ : K.DevData) {ε : Bool} (hK : K.HasType (GammaLinkCircle.btzType ε)) :
    ∃ T H C : Set (BiSusp L), HyphypHyps Δ.suspStructure T H C ∧ Δ.suspStructure.IsPositiveGlue ∧ sTwo Δ.suspStructure = ∅ ∧
      (∀ z ∈ C, z ∉ Δ.suspStructure.sing) ∧ (IsOpenAnnulus H ∧ hypCompletion Δ.suspStructure H = H) ∧
      IsOpenDisk T ∧ (∀ x ∈ T, Δ.suspStructure.IsBTZLikeAt x ↔ x = @BiSusp.north L K.nonempty) ∧ HyphypConcl Δ.suspStructure T C := by
  haveI := K.nonempty
  obtain ⟨-, h2, T, H, C, h, ⟨-, -, h3, h4⟩, ⟨h5, -, h6⟩, -⟩ := btz_hyphyp Δ hK
  have hs := (HyphypRegular.instance_btz Δ hK).1.hyps.btz
  have hs2 : sTwo Δ.suspStructure = ∅ := eq_empty_iff_forall_notMem.2 fun x hx =>
    notMem_sTwo_of_btz (hs x (sTwo_subset_sing hx) (sTwo_subset_dsPart hx)) hx
  have hq : 0 < Causal.Flat.minkQ (K.pt : Causal.Minkowski 2) := (GammaLinkCircle.btz_data (GammaLinkCircle.hasType_btzType_or hK)).1
  exact ⟨T, H, C, h, h2, hs2, fun z hz => HyphypRegular.photon_regular Δ hq.ne' z (h.adjacent.subset_photonPart hz), ⟨h3, h4⟩, h5, h6,
    hyphypConcl_of_hyps h h2 fun x hx => absurd hx.2 (hs2 ▸ notMem_empty x)⟩

/-- **The same with a singular point on `C`**: in the surface of `instance_btz`, any point `σ` of `C` declared singular. All the hypotheses of `hyphypConcl_of_hyps` hold, `H̄` is not a disc, `σ ∈ C` is singular, and the conclusion holds. The link of `σ` has trivial holonomy, so `σ` is not
one of the light-like singularities of the paper. -/
theorem instance_btz_declared (Δ : K.DevData) {ε : Bool} (hK : K.HasType (GammaLinkCircle.btzType ε)) :
    ∃ T H C : Set (BiSusp L), C.Nonempty ∧ ∀ σ ∈ C, haveI := Δ.isSingularHSSurface.1.t2Space
      HyphypHyps (declareAt Δ.suspStructure σ) T H C ∧ (declareAt Δ.suspStructure σ).IsPositiveGlue ∧ sTwo (declareAt Δ.suspStructure σ) = ∅ ∧
        σ ∈ C ∩ (declareAt Δ.suspStructure σ).sing ∧ HyphypConcl (declareAt Δ.suspStructure σ) T C := by
  haveI := Δ.isSingularHSSurface.1.t2Space
  obtain ⟨T, H, C, h, hp, hs2, hreg, -⟩ := instance_btz Δ hK
  obtain ⟨z, hz, hz'⟩ := id h.adjacent.component
  refine ⟨T, H, C, ⟨z, hz' ▸ mem_connectedComponentIn hz⟩, fun σ hσ => ?_⟩
  have hσP := h.adjacent.subset_photonPart hσ
  obtain ⟨g1, g2, g3, g4⟩ := surface_declareAt h.surface hp (fun x hx => absurd hx (hs2 ▸ notMem_empty x)) (hreg σ hσ) hσP
  obtain ⟨r1, r2, r3, r4⟩ := regions_declareAt (hreg σ hσ) hσP
  have h' : HyphypHyps (declareAt Δ.suspStructure σ) T H C := ⟨g1, r1 ▸ h.mem_dsRegions, h.mem_hypRegions.imp fun b hb => (r2 b).symm ▸ hb,
    r3 T H C h.adjacent, by rw [r4]; exact h.completion_not_disk⟩
  exact ⟨h', g2, g3.trans hs2, ⟨hσ, Or.inr rfl⟩, hyphypConcl_of_hyps h' g2 fun x hx => g4 x hx.2⟩

/-- On a surface whose singular links at `p̄` all have degree `2` there is no BTZ-like and no extreme BTZ-like point. -/
theorem no_btz_of_degree_two {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}
    (h : ∀ x (L' : Type) [TopologicalSpace L'] (K' : GammaLinkCircle L'), A.IsApexLink x K' → K'.linkType.degree = 2) (x : M) :
    ¬ A.IsBTZLikeAt x ∧ ¬ A.IsExtremeBTZLikeAt x := by
  constructor
  · rintro ⟨L', _, K', hK', h1 | h1⟩ <;> have h2 := h x L' K' hK' <;> rw [GammaLinkCircle.hasType_iff.1 h1] at h2 <;> exact absurd h2 (by decide)
  · rintro ⟨L', _, K', hK', c, h1⟩
    have h2 := h x L' K' hK'
    rw [GammaLinkCircle.hasType_iff.1 h1] at h2
    exact absurd h2 (by cases c <;> decide)

/-- **An instance with two tachyons in `T`: the suspension of a circle of type `.spacelike false 2`**, space-like of degree `2`, positive of record. All the hypotheses of `forall_disc_or_concl` hold; `T` contains the two apices, two points of `S₂` of non-trivial holonomy; for each sign `b` it is
adjacent to some `H ∈ A.hypRegions b` along some `C` without singular point, `H` is an open disc, `frontier H = C`, `H̄ = H`, and the printed conclusion fails. The last clause is the same with any point `σ` of `C` declared singular: the hypotheses hold together with two tachyons in `T` and a singular point, of
trivial holonomy, on `C`. -/
theorem instance_spacelike : ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L) (Δ : K.DevData), K.HasType (.spacelike false 2) ∧
    haveI := Δ.isSingularHSSurface.1.t2Space
    let A := Δ.suspStructure
    let N := @BiSusp.north L K.nonempty
    let S := @BiSusp.south L K.nonempty
    IsClosedCausalHSSurface A ∧ A.IsPositiveGlue ∧ (∀ x ∈ sTwo A, HasHolonomyAt A x) ∧ N ≠ S ∧ ∃ T ∈ A.dsRegions, {N, S} ⊆ T ∩ sTwo A ∧
      ∀ b, ∃ H ∈ A.hypRegions b, ∃ C, IsAdjacentAlong A T H C ∧ C.Nonempty ∧ (∀ z ∈ C, z ∉ A.sing) ∧
        (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∧ ¬ HyphypConcl A T C ∧
        ∀ σ ∈ C, let A' := declareAt A σ
          IsClosedCausalHSSurface A' ∧ A'.IsPositiveGlue ∧ (∀ x ∈ sTwo A', HasHolonomyAt A' x) ∧ {N, S} ⊆ T ∩ sTwo A' ∧
            T ∈ A'.dsRegions ∧ H ∈ A'.hypRegions b ∧ IsAdjacentAlong A' T H C ∧ σ ∈ C ∩ A'.sing := by
  obtain ⟨L, _, K, Δ, hK, T, hT, hh, h⟩ := TurnTachyon.instance_spacelike
  haveI := K.nonempty
  have hn : K.IsSpacelikeNegative := hK.isSpacelikeNegative
  have hty := GammaLinkCircle.hasType_iff.1 hK
  have hdeg : K.linkType.degree = 2 := by rw [hty]; rfl
  obtain ⟨hy, -⟩ := LeafEndsGeneral.hyps_susp Δ hn.1 hdeg
  obtain ⟨h1, h2, h3, h4⟩ := LeafEndsNoTachyon.susp_basic Δ
  haveI := h3.1.t2Space
  have hS : IsClosedCausalHSSurface Δ.suspStructure :=
    ⟨h3, h1, h2, Δ.not_hasHighDegreeAt (by rw [hty]; simp [LinkType.IsHighDegree]), hy.no_ccc⟩
  have hp : Δ.suspStructure.IsPositiveGlue := Δ.isPositiveGlue_iff.2 hn.isPositiveGlue
  have hh' : ∀ x ∈ sTwo Δ.suspStructure, HasHolonomyAt Δ.suspStructure x := fun x hx =>
    hh x ⟨by have := sTwo_subset_sing hx; rw [h4] at this; exact (hT this).1, sTwo_subset_sing hx⟩
  have hno := no_btz_of_degree_two (A := Δ.suspStructure) fun x L' _ K' hK' => by
    have hx := hK'.mem_sing
    rw [h4] at hx
    rcases hx with rfl | rfl
    · rw [Δ.isApexLink_north.linkType_eq hK', hdeg]
    · rw [Δ.isApexLink_south.linkType_eq hK', GammaLinkCircle.linkType_antipode, LinkType.degree_antipode, hdeg]
  have hq : Causal.Flat.minkQ (K.pt : Causal.Minkowski 2) ≠ 0 := (minkQ_pos_of_mem_deSitter hn.1).ne'
  have hTm : T ∈ Δ.suspStructure.dsRegions := (h true).choose_spec.1.region
  refine ⟨L, inferInstance, K, Δ, hK, hS, hp, hh', BiSusp.north_ne_south, T, hTm, hT, fun b => ?_⟩
  obtain ⟨C, hC, -, -⟩ := h b
  obtain ⟨H, hHs⟩ := hC.exists_side
  have hH := hHs.sides.mem_hyp
  have hadj : IsAdjacentAlong Δ.suspStructure T H C :=
    ⟨component_of_mem_nonisolatedComponents hC.component, hC.circle, fun z hz => ⟨hHs.sides.closure_ds hz, hHs.sides.closure_hyp hz⟩⟩
  have hreg : ∀ z ∈ C, z ∉ Δ.suspStructure.sing := fun z hz => HyphypRegular.photon_regular Δ hq z (hadj.subset_photonPart hz)
  have hnc := not_hyphypConcl hno T C
  obtain ⟨z, hz, -⟩ := id hC.meets
  refine ⟨H, hH, C, hadj, ⟨z, hz.1⟩, hreg, (forall_disc_or_concl hS hp hh' T hTm b H hH C hadj).resolve_right hnc, hnc, fun σ hσ => ?_⟩
  have hσP := hadj.subset_photonPart hσ
  obtain ⟨g1, g2, g3, g4⟩ := surface_declareAt hS hp hh' (hreg σ hσ) hσP
  obtain ⟨r1, r2, r3, -⟩ := regions_declareAt (hreg σ hσ) hσP
  exact ⟨g1, g2, g4, g3.symm ▸ hT, r1.symm ▸ hTm, (r2 b).symm ▸ hH, r3 T H C hadj, hσ, Or.inr rfl⟩

/-- **The circles of `instance_btz` exist**, for both signs. -/
theorem exists_btz (ε : Bool) : ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L) (_ : K.DevData), K.HasType (GammaLinkCircle.btzType ε) := by
  obtain ⟨L, _, K, Δ, hK, -⟩ := exists_btz_hyphyp ε
  exact ⟨L, inferInstance, K, Δ, hK⟩

end Instances

end GX.HyphypTachyon
