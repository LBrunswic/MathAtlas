import GX.BBS.HSThierryAssembly
import GX.BBS.HSLeafSinkExtreme
import GX.BBS.HSLeafSinkLight

/-!
# The ends of the leaves of a de Sitter region whose singular points are BTZ-like

Research target `T-bbs-leaf-ends-no-tachyon` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 1):
the case « every singular point in `T` is BTZ-like » of `bbscor:Lclosed`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2041–2053). **No label is marked**: the corollary is about
every de Sitter region of a positive causal surface (SCOPE (a)). 0 `sorry`, standard axioms only.

> By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: (l.2044)
>
> For every leaf $L$ of $\cF_{1}$ or  $\cF_{2}$, oriented by its time orientation, the $\alpha$-limit set
> (resp. $\omega$-limit set) of $L$ is either empty or a past (resp. future) BTZ-like singularity.
> Moreover, if the $\alpha$-limit set (resp. $\omega$-limit set) is empty, the leaf accumulates in the past (resp. future)
> direction to a past (resp. future) boundary component of $T$ that is a point in a circle of photons,
> or a extreme BTZ-like singularity. (l.2048–2052)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`, `ε = ±1` the foliation, `x →⁺ y` is
`A.IsoFutLeafRel ε x y`; `FutureEnd A ε p z`, `PastEnd A ε p z` (`GX.LeafEndsRegular`): the future, resp.
past, half-leaf of `p` converges to `z`.

* **`IsEnd A T b z`**, an end of `T` of sign `b` (`true` future): `z ∈ T` with a link at `p̄` of type
  `.btzFuture` (`.btzPast`), or `z ∈ frontier T` a photon of `∂ℍ²₊(Σ)` (`∂ℍ²₋(Σ)`).
* **The theorem** `leaf_ends`: `Σ` compact, `T ∈ A.dsRegions`, no closed causal curve contained in `T`,
  every point of `T ∩ 𝒮` BTZ-like (`A.IsBTZLikeAt`). For every regular `p ∈ T` the future half-leaf
  converges to exactly one point, an end of `T` of sign `+`, and the past one to exactly one point, an end
  of `T` of sign `−`. For one half-leaf, the hypothesis only on the points of `T ∩ 𝒮` in its closure:
  `futureEnd_of_leaf`, `pastEnd_of_leaf`.
* **The frontier points.** `photon_types`: a photon of `∂ℍ²±(Σ)` in `closure T` is regular, or has a link at
  `p̄` of type `.extremeBTZ b`, `.lightlike b c k` or `.trivialHolonomy k`, `k ≥ 2` even; `k = 2` if it is not
  of degree `≥ 4`. A cuspidal point is excluded. At all of these: `future_at_photon`, `past_at_photon`.
* **As in l.2048–2052**: `limitSets` (the limit set of the future half-leaf meets `T` in nothing or in one
  `.btzFuture` point; if in nothing, the half-leaf converges to a photon of `∂ℍ²₊(Σ)` in `frontier T`; the
  dual for the past) and `boundary_component` (the component `Z` of the photons through such an end is
  contained in `frontier T` and has one sign; it is one extreme BTZ-like point of that sign, or a component of the
  non-isolated photons, homeomorphic to `Circle` by the cited input `CompactOneManifoldInput`).
* **(I3)**: `dsEndsAt` at `T`; `dsEnds` and `dsEnds_of_dsPart`, the predicate `GX.ThierryAssembly.DSEnds` for a
  surface all of whose de Sitter regions are such; `thierry_of_inputs`, the implication of that name in
  `GX.BBS.HSThierryAssembly` with (I3) proved. It is not `bbsthm:thierry`: (I1), (I2) and the cited input
  remain hypotheses. Under its other hypotheses, (I2) not needed, (I1) is a theorem (`GX.RegionShapes.dsShapes`);
  `GX.RegionShapes.thierry_of_hyphyp` is the implication without (I1).
* **The hypothesis on `T ∩ 𝒮`.** `exists_futureEnd_of_degree`, `exists_pastEnd_of_degree`: at every point with a
  link over `dS²` of degree `≥ 1`, trivial holonomy included, some half-leaf of each direction ends.
  In degree `2`, which ones is `GX.ApexFlowBox.IsFlowBox.futureEnd_iff`, `pastEnd_iff`
  (`GX.BBS.HSApexFlowBox`, not used here).
  `not_leaf_ends_of_degree`: so a region with such a point does not satisfy the conclusion of `leaf_ends`.
* **Instances.** `Hyps` collects the hypotheses for all de Sitter regions, `Hyps.conclusion` the conclusions.
  `hyps_hs2`: `HS²`. `hyps_susp`: the suspension of every BTZ-like, light-like or time-like circle.
  `instances`: for both signs and both `ε`, one for each type of singular end (`.btzPast`, `.btzFuture`, `.extremeBTZ b`,
  `.lightlike b c 2`, `.trivialHolonomy 2` over `∂ℍ²±`), with a half-leaf that ends there.
  `boundary_instances`: both alternatives of `boundary_component`. `thierry_instances`: the hypotheses of
  `thierry_of_inputs` but the cited input. `btz_needed`: without the hypothesis on `T ∩ 𝒮`, `leaf_ends`
  fails, on the suspensions of the types `.trivialHolonomy 2` over `dS²` and `.spacelike c 2`.

## Hypothesis checklist

| roadmap (T-bbs-leaf-ends-no-tachyon) / l.2041–2052 | here |
|---|---|
| `A` a compact singular HS-surface | ✓ carried (`CompactSpace M`, `IsSingularHSSurface M A`) |
| « no singular point of degree `≥ 4` » (l.1116) | ⚠ weakened: not a hypothesis of `leaf_ends`, `limitSets`, `dsEnds`; in `T` it follows from the next lines, and at the photons the proof covers every degree. Carried, for the photons only, in `boundary_component` and `thierry_of_inputs` |
| « `T` contains no CCC » (l.2044) | ✓ carried; not droppable (`GX.LeafEndsRegular.no_ccc_needed_torus`, where `𝒮 = ∅`). `¬ A.HasCCC` in `dsEnds_of_dsPart` and `thierry_of_inputs` |
| every point of `T ∩ 𝒮` BTZ-like | ✓ carried; **not in the paper**; not droppable (`btz_needed`). It is a hypothesis on the points of `T`, not on those of `frontier T` |
| regular `p ∈ T` | ✓ `p ∈ A.regDeSitter` |
| both foliations | ✓ `ε ^ 2 = 1` |
| connected, positive (l.1862) | ⚠ weakened: not used, but for connectedness in `thierry_of_inputs` |

## SCOPE (disclosed)

* **(a) What is missing from `bbscor:Lclosed`.** *For the other regions* of a causal surface, the points
  `x ∈ T ∩ 𝒮` that the hypothesis excludes: the space-like points of degree `2`, those with trivial
  holonomy (b), and the Misner points. The paper continues the
  leaves through the first (l.2027–2028), while `A.IsoFutLeafRel` stops there, so `btz_needed` is not a counterexample
  to the corollary. For the leaves continued through the points over `dS²` of degree `2`, those with trivial holonomy included,
  `GX.LeafEndsGeneral.leaf_ends` is the statement for a `T` that contains no closed causal curve and, for the `ε`
  considered, no closed continued leaf, and whose other singular points are BTZ-like. The paper excludes the Misner points by causality (l.1116–1125); that every neighbourhood of a Misner point contains a
  closed causal curve is `GX.MisnerNear.exists_ccc_near`, so on a singular HS-surface a `T` that contains no closed causal curve has no Misner point, and if moreover no point of `T ∩ 𝒮` has degree `≥ 4`,
  every point of `T ∩ 𝒮` is BTZ-like or over `dS²` of degree `2` (`GX.MisnerNear.sing_of_region`). *For a region as in `leaf_ends`*: that `Z ≃ₜ Circle` in
  `boundary_component` rests on `CompactOneManifoldInput` (DEC-295) and on the degrees; without the input
  `Z` is a component of the non-isolated photons, and `GX.IsSingularHSSurface.photonPart_global_topology` says
  that it is a compact connected 1-manifold; and (c), (d).
* **(b) The points of `𝒮` with trivial holonomy**, which `A.sing` allows and the paper's list (l.855–922)
  does not have. Over `dS²`, in `T`: excluded by the hypothesis, as they are not BTZ-like; the half-leaves stop
  there although the point, if its degree is `2`, could be declared regular (`btz_needed`, first type). Over
  `∂ℍ²±`, in `frontier T`: allowed, and covered (`photon_types`). Over `ℍ²±`: not in `closure T`
  (`mem_or_photon_of_closure`), and neither is a time-like point.
* **(c) Half-leaves.** The statements are about the two half-leaves of each regular `p ∈ T`, not about a
  parametrisation of the leaf by `ℝ` (l.2041). « Accumulates » (l.2050) is proved as convergence.
* **(d) Limit sets.** `limitSet` is taken in `Σ` along the order of the half-leaf, then intersected with `T`;
  l.2042–2043 use sequences of parameters.
* **(e) Which end.** Nothing is said here on how many half-leaves end at a given point, nor that the ends of
  two half-leaves of `T` lie in one component. With no photon of degree `≥ 4`, the second is
  `GX.RegionAnnulus.one_end_component`, and the first, on a component of the non-isolated photons,
  `GX.RegionAnnulus.regionOver_of_adjacent`.
* **(f)** The convention of positivity (OQ-179) and the wording of case (4) (OQ-176) are not touched:
  positivity is not used, and `thierry_of_inputs` has the conclusion of the strict theorem.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSThierryAssembly`, `GX.BBS.HSLeafSinkExtreme` and `GX.BBS.HSLeafSinkLight` (and through them on
`GX.BBS.HSLeafSink` and `GX.BBS.HSLeafEndsRegular`); lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSinkLight

namespace GX.LeafEndsNoTachyon

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The photons in the closure of a de Sitter region -/

section Photon

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {T : Set M}
  {p x z : M}

/-- **An end of `T` of sign `b`** (`b = true` future, `b = false` past): a point of `T` with a link at `p̄`
of type `.btzFuture`, resp. `.btzPast`, or a point of the frontier of `T` which is a photon of `∂ℍ²₊(Σ)`,
resp. `∂ℍ²₋(Σ)`. -/
def IsEnd (A : SingularHSStructure M) (T : Set M) (b : Bool) (z : M) : Prop :=
  (z ∈ T ∧ ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink z C ∧
      C.HasType (cond b .btzFuture .btzPast)) ∨
    (z ∈ frontier T ∧ z ∈ PhotonSides.bdPart A b)

/-- **The types of a link at `p̄` over `∂ℍ²±`**: cuspidal or extreme BTZ-like of that sign, or light-like of
that sign or with trivial holonomy, of even degree `k ≥ 2`. -/
theorem link_types {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {b : Bool}
    (hp : C.pt ∈ HS.piece 2 (bdPiece b)) :
    C.HasType (.cuspidal b) ∨ C.HasType (.extremeBTZ b) ∨
      ∃ k : ℤ, Even k ∧ 2 ≤ k ∧ C.linkType.degree = k ∧
        ((∃ c, C.HasType (.lightlike b c k)) ∨ C.HasType (.trivialHolonomy k)) := by
  have hr := HS.region_eq_of_mem hp
  have hT := C.hasType_linkType
  have hT' := hT
  obtain ⟨θ, -, E, D, f, -, hP⟩ := hT'
  rcases ht : C.linkType with ⟨b', a⟩ | _ | _ | _ | b' | b' | ⟨b', k⟩ | ⟨b', c, k⟩ | k <;>
    rw [ht] at hT hP
  · have := hP.1; rw [hr] at this; cases b <;> cases b' <;> cases this
  · have := hP.1; rw [hr] at this; cases b <;> cases this
  · have := hP.1; rw [hr] at this; cases b <;> cases this
  · have := hP.1; rw [hr] at this; cases b <;> cases this
  · have : b' = b := by
      cases b <;> cases b' <;> first | rfl | (have := hP.1; rw [hr] at this; cases this)
    exact Or.inl (this ▸ hT)
  · have : b' = b := by
      cases b <;> cases b' <;> first | rfl | (have := hP.1; rw [hr] at this; cases this)
    exact Or.inr (Or.inl (this ▸ hT))
  · cases b' <;> (have := hP.1; rw [hr] at this; cases b <;> cases this)
  · have : b' = b := by
      cases b <;> cases b' <;> cases c <;>
        first | rfl | (have := hP.1; rw [hr] at this; cases this)
    subst this
    obtain ⟨h1, h2⟩ := GammaLinkCircle.HasType.degree_even (b := b') (Or.inr hT)
    exact Or.inr (Or.inr ⟨k, h1, h2, rfl, Or.inl ⟨c, hT⟩⟩)
  · obtain ⟨h1, h2⟩ := hT.trivialHolonomy_two_le
    exact Or.inr (Or.inr ⟨k, h1, h2, rfl, Or.inr hT⟩)

/-- **A photon of `∂ℍ²±(Σ)` in the closure of a de Sitter region `T`** is a regular point, or it has a
link at `p̄` of type `.extremeBTZ b`, `.lightlike b c k` or `.trivialHolonomy k`, `k ≥ 2` even, and `k = 2`
if it is not of degree `≥ 4`. A cuspidal point is excluded. -/
theorem photon_types (hT : T ∈ A.dsRegions) (hzT : z ∈ closure T) {b : Bool}
    (hz : z ∈ PhotonSides.bdPart A b) :
    z ∈ A.regPiece (bdPiece b) ∨ ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      A.IsApexLink z C ∧ C.pt ∈ HS.piece 2 (bdPiece b) ∧ (C.HasType (.extremeBTZ b) ∨
        ∃ k : ℤ, Even k ∧ 2 ≤ k ∧ C.linkType.degree = k ∧ (¬ A.HasHighDegreeAt z → k = 2) ∧
          ((∃ c, C.HasType (.lightlike b c k)) ∨ C.HasType (.trivialHolonomy k))) := by
  refine hz.imp_right ?_
  rintro ⟨L, _, C, hC, hp⟩
  refine ⟨L, inferInstance, C, hC, hp, ?_⟩
  rcases link_types hp with h | h | ⟨k, h1, h2, h3, h4⟩
  · obtain ⟨-, H, hH, hP⟩ := PhotonSides.cuspidal_puncturedIn hC h
    exact absurd (hP.ds_unique T hT hzT) (RegionGraph.ds_ne_hyp hT hH)
  · exact Or.inl h
  · refine Or.inr ⟨k, h1, h2, h3, fun hh => ?_, h4⟩
    by_contra hk
    obtain ⟨m, rfl⟩ := h1
    exact hh ⟨L, inferInstance, C, hC,
      (LinkType.isHighDegree_iff _).2 (by rw [h3]; omega)⟩

/-- **At a photon of `∂ℍ²₊(Σ)` in the closure of a de Sitter region**, `M` Hausdorff: a future `ε`-half-leaf
that accumulates there converges to it, and no past `ε`-half-leaf accumulates there. -/
theorem future_at_photon [T2Space M] (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions) (hzT : z ∈ closure T)
    (hz : z ∈ PhotonSides.bdPart A true) (p : M) :
    (z ∈ closure {w | A.IsoFutLeafRel ε p w} → FutureEnd A ε p z) ∧
      z ∉ closure {w | A.IsoFutLeafRel ε w p} := by
  rcases photon_types hT hzT hz with h | ⟨L, _, C, hC, hp, h | ⟨k, -, hk, hd, -⟩⟩
  · exact ⟨futureEnd_of_mem_closure hε h, notMem_closure_past hε h⟩
  · exact ⟨LeafSinkExtreme.futureEnd_of_mem_closure_extremeBTZ hC h hε,
      LeafSinkExtreme.notMem_closure_past_extremeBTZ hC h hε p⟩
  · have hs : ∀ V ∈ 𝓝 z, ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter →
        ∃ z' ∈ V, z' ∉ A.regDeSitter ∧ FutureEnd A ε q z' ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V :=
      fun V hV => (future_sink hε hC hp (by omega) hV).mono fun q hq hqd => by
        obtain ⟨z', h1, h2, h3, h4, -⟩ := hq hqd
        exact ⟨z', h1, h2, h3, h4⟩
    exact ⟨LeafSink.futureEnd_of_sink hε hs, LeafSink.notMem_closure_past_of_sink hε hs⟩

/-- **At a photon of `∂ℍ²₋(Σ)` in the closure of a de Sitter region**, `M` Hausdorff: a past `ε`-half-leaf
that accumulates there converges to it, and no future `ε`-half-leaf accumulates there. -/
theorem past_at_photon [T2Space M] (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions) (hzT : z ∈ closure T)
    (hz : z ∈ PhotonSides.bdPart A false) (p : M) :
    (z ∈ closure {w | A.IsoFutLeafRel ε w p} → PastEnd A ε p z) ∧
      z ∉ closure {w | A.IsoFutLeafRel ε p w} := by
  rcases photon_types hT hzT hz with h | ⟨L, _, C, hC, hp, h | ⟨k, -, hk, hd, -⟩⟩
  · exact ⟨pastEnd_of_mem_closure hε h, notMem_closure_future hε h⟩
  · exact ⟨LeafSinkExtreme.pastEnd_of_mem_closure_extremeBTZ hC h hε,
      LeafSinkExtreme.notMem_closure_future_extremeBTZ hC h hε p⟩
  · have hs : ∀ V ∈ 𝓝 z, ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter →
        ∃ z' ∈ V, z' ∉ A.regDeSitter ∧ PastEnd A ε q z' ∧ {w | A.IsoFutLeafRel ε w q} ⊆ V :=
      fun V hV => (past_sink hε hC hp (by omega) hV).mono fun q hq hqd => by
        obtain ⟨z', h1, h2, h3, h4, -⟩ := hq hqd
        exact ⟨z', h1, h2, h3, h4⟩
    exact ⟨LeafSink.pastEnd_of_sink hε hs, LeafSink.notMem_closure_future_of_sink hε hs⟩

/-- A point in the closure of a de Sitter region `T` is in `T` or is a photon; in particular it is not in
`ℍ²±(Σ)`, regular or singular. -/
theorem mem_or_photon_of_closure (hT : T ∈ A.dsRegions) (hx : x ∈ closure T) :
    x ∈ T ∨ x ∈ A.photonPart := by
  by_contra h
  push Not at h
  have hd : ∀ b, x ∉ A.hypPart b := fun b =>
    Set.disjoint_left.1 (((A.disjoint_hypPart_dsPart b).symm.mono_left
      (PhotonSides.dsRegions_subset hT)).closure_left (A.isOpen_hypPart b)) hx
  have hxd : x ∈ A.dsPart := by
    by_contra hxd
    exact h.2 fun h' => h'.elim (fun h' => h'.elim (hd true) (hd false)) hxd
  obtain ⟨y, hy, rfl⟩ := hT
  refine h.1 ?_
  have hsub : insert x (connectedComponentIn A.dsPart y) ⊆ connectedComponentIn A.dsPart y :=
    IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hx subset_closure))
      (mem_insert_of_mem _ (mem_connectedComponentIn hy))
      (insert_subset hxd (connectedComponentIn_subset _ _))
  exact hsub (mem_insert _ _)

end Photon

/-! ## 2. The ends of the half-leaves -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {T : Set M}
  {p z : M}

/-- An end of `T` is not a regular de Sitter point. -/
theorem IsEnd.notMem_regDeSitter {b : Bool} (h : IsEnd A T b z) : z ∉ A.regDeSitter := by
  rcases h with ⟨-, L, _, C, hC, -⟩ | ⟨-, h | ⟨L, _, C, hC, -⟩⟩
  · exact fun h => (A.mem_regDeSitter_iff.1 h).1 hC.mem_sing
  · cases b
    · exact notMem_regDeSitter_of_bdMinus h
    · exact notMem_regDeSitter_of_bdPlus h
  · exact fun h => (A.mem_regDeSitter_iff.1 h).1 hC.mem_sing

/-- **One future half-leaf.** `Σ` a compact singular HS-surface, `T` a de Sitter region that contains no
closed causal curve, `p ∈ T` a regular point; the singular points of `T` in the closure of the future
`ε`-half-leaf of `p` are BTZ-like. This half-leaf converges to an end of `T` of sign `+`. -/
theorem futureEnd_of_leaf [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hpT : p ∈ T) (hp : p ∈ A.regDeSitter)
    (hs : ∀ x ∈ closure {w | A.IsoFutLeafRel ε p w} ∩ A.sing, x ∈ T → A.IsBTZLikeAt x) :
    ∃ z, IsEnd A T true z ∧ FutureEnd A ε p z := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  obtain ⟨y, hy, hyp⟩ := (closure_halfLeaf_meets_of_region hε hT hc hpT hp).1
  have hyT := closure_mono (future_subset hε hT hpT) hy
  have hph : y ∈ A.photonPart → ∃ z, IsEnd A T true z ∧ FutureEnd A ε p z := fun hph => by
    obtain ⟨b, hb⟩ := PhotonSides.exists_mem_bdPart hA hph
    cases b
    · exact absurd hy (past_at_photon hε hT hyT hb p).2
    · exact ⟨y, Or.inr ⟨mem_frontier hT hyT hph, hb⟩, (future_at_photon hε hT hyT hb p).1 hy⟩
  rcases hyp with h | hys
  · exact hph h
  rcases mem_or_photon_of_closure hT hyT with h | h
  · obtain ⟨L, _, C, hC, h' | h'⟩ := hs y ⟨hy, hys⟩ h
    · exact absurd hy (LeafSink.notMem_closure_future_btzPast hC h' hε)
    · exact ⟨y, Or.inl ⟨h, L, inferInstance, C, hC, h'⟩,
        LeafSink.futureEnd_of_mem_closure_btzFuture hC h' hε hy⟩
  · exact hph h

/-- **One past half-leaf**: under the same hypotheses, for the closure of the past `ε`-half-leaf of `p`, it
converges to an end of `T` of sign `−`. -/
theorem pastEnd_of_leaf [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hpT : p ∈ T) (hp : p ∈ A.regDeSitter)
    (hs : ∀ x ∈ closure {w | A.IsoFutLeafRel ε w p} ∩ A.sing, x ∈ T → A.IsBTZLikeAt x) :
    ∃ z, IsEnd A T false z ∧ PastEnd A ε p z := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  obtain ⟨y, hy, hyp⟩ := (closure_halfLeaf_meets_of_region hε hT hc hpT hp).2
  have hyT := closure_mono (past_subset hε hT hpT) hy
  have hph : y ∈ A.photonPart → ∃ z, IsEnd A T false z ∧ PastEnd A ε p z := fun hph => by
    obtain ⟨b, hb⟩ := PhotonSides.exists_mem_bdPart hA hph
    cases b
    · exact ⟨y, Or.inr ⟨mem_frontier hT hyT hph, hb⟩, (past_at_photon hε hT hyT hb p).1 hy⟩
    · exact absurd hy (future_at_photon hε hT hyT hb p).2
  rcases hyp with h | hys
  · exact hph h
  rcases mem_or_photon_of_closure hT hyT with h | h
  · obtain ⟨L, _, C, hC, h' | h'⟩ := hs y ⟨hy, hys⟩ h
    · exact ⟨y, Or.inl ⟨h, L, inferInstance, C, hC, h'⟩,
        LeafSink.pastEnd_of_mem_closure_btzPast hC h' hε hy⟩
    · exact absurd hy (LeafSink.notMem_closure_past_btzFuture hC h' hε)
  · exact hph h

/-- **The ends of the half-leaves of a de Sitter region all of whose singular points are BTZ-like.** `Σ` a
compact singular HS-surface, `T` a de Sitter region that contains no closed causal curve (l.2044), every
point of `T ∩ 𝒮` having a link at `p̄` of type `.btzPast` or `.btzFuture`; `ε = ±1`, `p ∈ T` a regular point.
The future `ε`-half-leaf of `p` converges to exactly one point, an end of `T` of sign `+`, and the past one to
exactly one point, an end of `T` of sign `−`. -/
theorem leaf_ends [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) (hpT : p ∈ T) (hp : p ∈ A.regDeSitter) :
    (∃ z, IsEnd A T true z ∧ FutureEnd A ε p z ∧ ∀ z', FutureEnd A ε p z' → z' = z) ∧
      ∃ z, IsEnd A T false z ∧ PastEnd A ε p z ∧ ∀ z', PastEnd A ε p z' → z' = z := by
  haveI := hA.1.t2Space
  obtain ⟨z, hz, h⟩ := futureEnd_of_leaf hA hε hT hc hpT hp fun x hx hxT => hs x ⟨hxT, hx.2⟩
  obtain ⟨z', hz', h'⟩ := pastEnd_of_leaf hA hε hT hc hpT hp fun x hx hxT => hs x ⟨hxT, hx.2⟩
  exact ⟨⟨z, hz, h, fun _ => h.unique⟩, z', hz', h', fun _ => h'.unique⟩

/-- A de Sitter region whose singular points are BTZ-like has a regular point. -/
theorem exists_regular (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) : ∃ p ∈ T, p ∈ A.regDeSitter := by
  haveI := hA.1.t2Space
  obtain ⟨x, hx⟩ := (SingularHSStructure.isConnected_of_mem_dsRegions hT).nonempty
  by_cases hxs : x ∈ A.sing
  · have hcl : x ∈ closure A.regDeSitter := by
      obtain ⟨L, _, C, hC, h | h⟩ := hs x ⟨hx, hxs⟩
      · obtain ⟨p, hp, -, h'⟩ := LeafSink.exists_pastEnd_btzPast hC h (one_pow 2)
        exact closure_mono (fun w (hw : A.IsoFutLeafRel 1 w p) =>
          (SingularHSStructure.isoLeafRel_regDeSitter (one_pow 2) hw.isoLeafRel).1) h'
      · obtain ⟨p, hp, -, h'⟩ := LeafSink.exists_futureEnd_btzFuture hC h (one_pow 2)
        exact closure_mono (fun w (hw : A.IsoFutLeafRel 1 p w) =>
          (SingularHSStructure.isoLeafRel_regDeSitter (one_pow 2) hw.isoLeafRel).2) h'
    exact (mem_closure_iff.1 hcl T (hA.isOpen_of_mem_dsRegions hT) hx).imp fun _ h => h
  · exact ⟨x, hx, (PhotonSides.dsRegions_subset hT hx).resolve_right fun h =>
      hxs (A.singPiece_subset_sing _ h)⟩

/-- `DSEndsAt A T` says that `T` has an end of each sign. -/
theorem dsEndsAt_iff : DSEndsAt A T ↔ (∃ z, IsEnd A T false z) ∧ ∃ z, IsEnd A T true z := by
  have key : ∀ b, (∃ z, IsEnd A T b z) ↔
      (∃ x ∈ T, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        A.IsApexLink x C ∧ C.HasType (cond b .btzFuture .btzPast)) ∨
      (frontier T ∩ PhotonSides.bdPart A b).Nonempty := fun b => exists_or
  exact (and_congr (key false) (key true)).symm

/-- **(I3) at such a region.** -/
theorem dsEndsAt [CompactSpace M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) : DSEndsAt A T := by
  obtain ⟨p, hpT, hp⟩ := exists_regular hA hT hs
  obtain ⟨⟨z, hz, -⟩, z', hz', -⟩ := leaf_ends hA (one_pow 2) hT hc hs hpT hp
  exact dsEndsAt_iff.2 ⟨⟨z', hz'⟩, z, hz⟩

end Main

/-! ## 3. The limit sets and the boundary components, as in l.2048–2052 -/

section Printed

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {T : Set M}
  {p z : M}

/-- **The boundary component of `T` through an end `z ∈ frontier T`** (l.2051–2052). `Z`, the component
of the photons through `z`, is contained in `frontier T` and all its photons have the sign `b` of `z`.
Either `Z = {z}` and `z` has a link at `p̄` of type `.extremeBTZ b`, or `Z` is a component of the
non-isolated photons, and then `Z ≃ₜ Circle` by the cited classification `CompactOneManifoldInput`.
`hhd`: no photon has degree `≥ 4`. -/
theorem boundary_component [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions) {b : Bool}
    (hzT : z ∈ frontier T) (hz : z ∈ PhotonSides.bdPart A b) :
    z ∈ connectedComponentIn A.photonPart z ∧
      connectedComponentIn A.photonPart z ⊆ frontier T ∩ PhotonSides.bdPart A b ∧
      ((connectedComponentIn A.photonPart z = {z} ∧
          ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
            A.IsApexLink z C ∧ C.HasType (.extremeBTZ b)) ∨
        connectedComponentIn A.photonPart z ∈ nonisolatedComponents A.photonPart ∧
          (CompactOneManifoldInput.{u} →
            Nonempty (connectedComponentIn A.photonPart z ≃ₜ Circle))) := by
  haveI := hA.1.t2Space
  have hzP : z ∈ A.photonPart := (mem_or_photon_of_closure hT hzT.1).resolve_left fun h =>
    hzT.2 (by rwa [(hA.isOpen_of_mem_dsRegions hT).interior_eq])
  have hzz := mem_connectedComponentIn hzP
  obtain ⟨b', hb', h⟩ := ThierryAssembly.component_cases hA hhd hT hzP hzT.1
  obtain rfl : b' = b := PhotonSides.bdPart_sign_unique hzP (hb' hzz) hz
  rcases h with ⟨he, -, h⟩ | hN
  · refine ⟨hzz, subset_inter ?_ hb', Or.inl ⟨he, h⟩⟩
    rw [he]; exact singleton_subset_iff.2 hzT
  · obtain ⟨b'', H, hS⟩ := ThierryAssembly.sides_of_meets hA hhd hT hN ⟨z, hzz, hzT.1⟩
    refine ⟨hzz, subset_inter ?_ hb', Or.inr ⟨hN, fun hI =>
      ((hA.photonPart_global hhd hI).2.2.2.2.2.2 _ hN).2.2⟩⟩
    exact RegionFrontier.IsRegion.subset_frontier hA (Or.inl hT)
      (connectedComponentIn_subset _ _) hS.closure_ds

/-- **l.2048–2052 for such a region, on the two half-leaves of a regular point `p`.** Under the hypotheses
of `leaf_ends`, `Ω` being the limit set of the future `ε`-half-leaf of `p` and `Α` that of the past one, in
`Σ`: `Ω ∩ T` is empty or is one point, with a link of type `.btzFuture`; if it is empty the half-leaf
converges to a photon of `∂ℍ²₊(Σ)` in the frontier of `T`. The same for `Α`, `.btzPast` and `∂ℍ²₋(Σ)`. -/
theorem limitSets [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) (hpT : p ∈ T) (hp : p ∈ A.regDeSitter) :
    ((limitSet (A.IsoFutLeafRel ε) p ∩ T = ∅ ∨
        ∃ z ∈ T, limitSet (A.IsoFutLeafRel ε) p ∩ T = {z} ∧
          ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
            A.IsApexLink z C ∧ C.HasType .btzFuture) ∧
      (limitSet (A.IsoFutLeafRel ε) p ∩ T = ∅ →
        ∃ z ∈ frontier T ∩ PhotonSides.bdPart A true, FutureEnd A ε p z)) ∧
    (limitSet (fun x y => A.IsoFutLeafRel ε y x) p ∩ T = ∅ ∨
        ∃ z ∈ T, limitSet (fun x y => A.IsoFutLeafRel ε y x) p ∩ T = {z} ∧
          ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
            A.IsApexLink z C ∧ C.HasType .btzPast) ∧
      (limitSet (fun x y => A.IsoFutLeafRel ε y x) p ∩ T = ∅ →
        ∃ z ∈ frontier T ∩ PhotonSides.bdPart A false, PastEnd A ε p z) := by
  haveI := hA.1.t2Space
  have hTo := hA.isOpen_of_mem_dsRegions hT
  have hout : ∀ {z}, z ∈ frontier T → ({z} : Set M) ∩ T = ∅ := fun {z} hz =>
    singleton_inter_eq_empty.2 fun h => hz.2 (by rwa [hTo.interior_eq])
  have hin : ∀ {z}, z ∈ T → ({z} : Set M) ∩ T = {z} := fun h =>
    inter_eq_left.2 (singleton_subset_iff.2 h)
  obtain ⟨⟨z, hz, h, -⟩, z', hz', h', -⟩ := leaf_ends hA hε hT hc hs hpT hp
  have h1 := ConvergesTo.limitSet_eq h SingularHSStructure.isoFutLeafRel_trans
  have h2 := ConvergesTo.limitSet_eq h' fun h₁ h₂ => SingularHSStructure.isoFutLeafRel_trans h₂ h₁
  rw [h1, h2]
  constructor
  · rcases hz with ⟨hzT, hl⟩ | hz
    · rw [hin hzT]
      exact ⟨Or.inr ⟨z, hzT, rfl, hl⟩, fun h => absurd h (singleton_ne_empty z)⟩
    · exact ⟨Or.inl (hout hz.1), fun _ => ⟨z, hz, h⟩⟩
  · rcases hz' with ⟨hzT, hl⟩ | hz'
    · rw [hin hzT]
      exact ⟨Or.inr ⟨z', hzT, rfl, hl⟩, fun h => absurd h (singleton_ne_empty z')⟩
    · exact ⟨Or.inl (hout hz'.1), fun _ => ⟨z', hz', h'⟩⟩

/-! ## 4. (I3) for a surface, and the implication towards `bbsthm:thierry` -/

/-- **(I3) for a surface all of whose de Sitter regions are such**: no closed causal curve in any of them,
every singular point in them BTZ-like. -/
theorem dsEnds [CompactSpace M] (hA : IsSingularHSSurface M A)
    (h : ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) : ThierryAssembly.DSEnds A :=
  fun T hT => dsEndsAt hA hT (h T hT).1 (h T hT).2

/-- (I3) when `Σ` has no closed causal curve and every singular point in `dS²(Σ)` is BTZ-like. -/
theorem dsEnds_of_dsPart [CompactSpace M] (hA : IsSingularHSSurface M A) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) : ThierryAssembly.DSEnds A :=
  dsEnds hA fun _ hT => ⟨fun ⟨γ, h, _⟩ => hc ⟨γ, h⟩,
    fun x hx => hs x hx.2 (PhotonSides.dsRegions_subset hT hx.1)⟩

/-- **The implication `GX.ThierryAssembly.thierry_of_inputs` with (I3) proved, not `bbsthm:thierry`.** `Σ` a
compact connected singular HS-surface, no photon of degree `≥ 4`, no closed causal curve, every singular
point in `dS²(Σ)` BTZ-like. The hypotheses `h1` (I1) and `h2` (I2) are the paper's statements
`bbscor:de_sitter_region_homeomorphic` (in the form of the index formula) and `bbsprop:hyphyp`, not proved
in full in the hub, and `hI` is the cited classification of compact 1-manifolds. Situation `0` is case (1)
for the completions `H̄`, not the printed case (1). -/
theorem thierry_of_inputs [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hI : CompactOneManifoldInput.{u})
    (h1 : ThierryAssembly.DSShapes A) (h2 : ThierryAssembly.HyphypHolds A) :
    A.AtMostOneHypRegion ∧ ∃! i, ThierryAssembly.situation A i :=
  ThierryAssembly.thierry_of_inputs hA hhd hI h1 h2 (dsEnds_of_dsPart hA hc hs)

end Printed

/-! ## 5. The hypothesis on the singular points of `T` -/

section Needed

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {T : Set M} {x : M}
  {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `[cos t p + sin t w]` with `w = a p − b n` and `tan t = u/(b − a u)` is `[p − u n]`. -/
theorem arcPt_eq_isoCurve (hε : ε ^ 2 = 1) {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {w : 𝕄}
    {a b u : ℝ} (hb : 0 < b) (hw : w = a • (p : 𝕄) + b • -isoDir ε (p : 𝕄)) (hu : 0 < b - a * u) :
    arcPt p w (Real.arctan (u / (b - a * u))) = isoCurve ε p (-u) := by
  set τ := u / (b - a * u) with hτ
  have hcos := Real.cos_arctan_pos τ
  have hsin : Real.sin (Real.arctan τ) = Real.cos (Real.arctan τ) * τ := by
    rw [← Real.tan_mul_cos hcos.ne', Real.tan_arctan, mul_comm]
  have hv : arcVec p w (Real.arctan τ) =
      (Real.cos (Real.arctan τ) * (b / (b - a * u))) • ((p : 𝕄) + (-u) • isoDir ε (p : 𝕄)) := by
    have e1 : 1 + τ * a = b / (b - a * u) := by
      rw [hτ, eq_div_iff hu.ne', add_mul, mul_right_comm, div_mul_cancel₀ _ hu.ne']; ring
    have e2 : τ * b = b / (b - a * u) * u := by rw [hτ]; ring
    rw [arcVec, hsin, hw]
    have : Real.cos (Real.arctan τ) • (p : 𝕄) + (Real.cos (Real.arctan τ) * τ) •
        (a • (p : 𝕄) + b • -isoDir ε (p : 𝕄)) =
        Real.cos (Real.arctan τ) • ((1 + τ * a) • (p : 𝕄) - (τ * b) • isoDir ε (p : 𝕄)) := by
      module
    rw [this, e1, e2]
    module
  rw [arcPt, hv, isoCurve]
  exact rayNormalize_smul_of_pos _ (add_smul_isoDir_ne_zero hε hp _)
    (mul_pos hcos (div_pos hb hu))

/-- **A future `ε`-half-leaf ends at every space-like point of degree `≥ 1`**: `x` with a link at `p̄` over
`dS²` of degree `≥ 1`, trivial holonomy included, `M` Hausdorff, `V` a neighbourhood of `x`. -/
theorem exists_futureEnd_of_degree [T2Space M] (hε : ε ^ 2 = 1) (h : A.IsApexLink x C)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : 1 ≤ C.linkType.degree) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ q ∈ V, q ∈ A.regDeSitter ∧ FutureEnd A ε q x := by
  haveI := C.nonempty
  have hxs := h.mem_sing
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  have hN : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  obtain ⟨δ, hδ, hδπ, hsub⟩ := PhotonSides.exists_ht_subset C (U := φ '' (V ∩ φ.source)) (by
    rw [← hN]
    exact φ.image_mem_nhds hx (inter_mem hV (φ.open_source.mem_nhds hx)))
  -- the direction of `−n`, `n` the direction of the `ε`-leaf at `p`
  set n : 𝕄 := isoDir ε (C.pt : 𝕄) with hn
  obtain ⟨θ, H, hH⟩ := exists_devHomeo Δ hk
  obtain ⟨t, ht⟩ := linkCover_surjective C.pt θ (dirOf C.pt (-n))
  have hd : dirOf C.pt (Δ.vlift (H.symm t)) = dirOf C.pt (-n) := by
    rw [Δ.dirOf_vlift, ← hH, H.apply_symm_apply, ht]
  set s₀ := H.symm t with hs₀
  have hn0 : tpMk C.pt (-n) ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := (tpMk_eq_zero_iff C.pt).1 h
    have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
    have hnull := isIsoNull_isoDir hε hq
    have hr' : Causal.Flat.minkQ n = r ^ 2 * Causal.Flat.minkQ (C.pt : 𝕄) := by
      rw [← Causal.Flat.minkQ_neg, ← Causal.Flat.minkQ_smul]; rw [hr]
    rw [hnull.2.1] at hr'
    have hr0 : r = 0 := by
      by_contra hne
      have := mul_pos (pow_pos (abs_pos.2 hne) 2) hq
      rw [sq_abs] at this; linarith
    refine hnull.2.2.1 (neg_eq_zero.1 ?_)
    rw [hr, hr0, zero_smul]
  obtain ⟨a, b, hb, hw⟩ : ∃ a b : ℝ, 0 < b ∧ Δ.vlift s₀ = a • (C.pt : 𝕄) + b • -n := by
    have hv0 := Δ.tpMk_vlift_ne s₀
    have h1 := congrArg (Subtype.val) hd
    rw [coe_dirOf _ hv0, coe_dirOf _ hn0] at h1
    set α := ‖tpMk C.pt (Δ.vlift s₀)‖ with hα
    set β := ‖tpMk C.pt (-n)‖ with hβ
    have hα0 : 0 < α := norm_pos_iff.2 hv0
    have hβ0 : 0 < β := norm_pos_iff.2 hn0
    have h2 : tpMk C.pt (Δ.vlift s₀ - (α * β⁻¹) • -n) = 0 := by
      have e : tpMk C.pt (Δ.vlift s₀ - (α * β⁻¹) • -n) =
          tpMk C.pt (Δ.vlift s₀) - (α * β⁻¹) • tpMk C.pt (-n) := rfl
      rw [e, mul_smul, ← h1, smul_smul, mul_inv_cancel₀ hα0.ne', one_smul, sub_self]
    obtain ⟨r, hr⟩ := (tpMk_eq_zero_iff C.pt).1 h2
    refine ⟨r, α * β⁻¹, mul_pos hα0 (inv_pos.2 hβ0), ?_⟩
    rw [← hr, sub_add_cancel]
  -- the parameter `u ↓ 0` and the angle
  obtain ⟨η, hη, hηa, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ |a| * η ≤ b / 2 ∧ 2 * η / b < δ := by
    have ha := abs_nonneg a
    refine ⟨min (b / (2 * (1 + |a|))) (b * δ / 4), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · calc |a| * min (b / (2 * (1 + |a|))) (b * δ / 4) ≤ |a| * (b / (2 * (1 + |a|))) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) ha
        _ ≤ (1 + |a|) * (b / (2 * (1 + |a|))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = b / 2 := by field_simp
    · rw [div_lt_iff₀ hb]
      have := min_le_right (b / (2 * (1 + |a|))) (b * δ / 4)
      nlinarith [mul_pos hb hδ]
  set u : ℝ → ℝ := fun r => η / (1 + |r|) with hu
  have hden : ∀ r : ℝ, 0 < 1 + |r| := fun r => by positivity
  have hu0 : ∀ r, 0 < u r := fun r => div_pos hη (hden r)
  have huη : ∀ r, u r ≤ η := fun r => div_le_self hη.le (by linarith [abs_nonneg r])
  have huc : Continuous u :=
    continuous_const.div (continuous_const.add continuous_abs) fun r => (hden r).ne'
  have hud : ∀ r, b / 2 ≤ b - a * u r := fun r => by
    have h1 : a * u r ≤ |a| * η :=
      (mul_le_mul_of_nonneg_right (le_abs_self a) (hu0 r).le).trans
        (mul_le_mul_of_nonneg_left (huη r) (abs_nonneg a))
    linarith
  have hud0 : ∀ r, 0 < b - a * u r := fun r => (half_pos hb).trans_le (hud r)
  have hut : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop)
  set τ : ℝ → ℝ := fun r => u r / (b - a * u r) with hτ
  have hτc : Continuous τ := huc.div (continuous_const.sub (continuous_const.mul huc))
    fun r => (hud0 r).ne'
  have hτ0 : ∀ r, 0 < τ r := fun r => div_pos (hu0 r) (hud0 r)
  set S : ℝ → ℝ := fun r => Real.arctan (τ r) with hS
  have hSc : Continuous S := Real.continuous_arctan.comp hτc
  have hS0 : ∀ r, 0 < S r ∧ S r < Real.pi := fun r => ⟨Real.arctan_pos.2 (hτ0 r),
    (Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos])⟩
  have hSδ : ∀ r, S r < δ := fun r => by
    have h1 : S r ≤ τ r := by
      have := Real.le_tan (hS0 r).1.le (Real.arctan_lt_pi_div_two (τ r))
      rwa [Real.tan_arctan] at this
    refine h1.trans_lt (lt_of_le_of_lt ?_ hηδ)
    rw [show 2 * η / b = η / (b / 2) by field_simp]
    exact div_le_div₀ hη.le (huη r) (half_pos hb) (hud r)
  have hSt : Tendsto S atTop (𝓝 0) := by
    have h1 : Tendsto τ atTop (𝓝 (0 / (b - a * 0))) :=
      hut.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul hut)) (by simpa using hb.ne')
    rw [zero_div] at h1
    have := (Real.continuous_arctan.tendsto 0).comp h1
    rwa [Real.arctan_zero] at this
  have hread : ∀ r, arcPt C.pt (Δ.vlift s₀) (S r) = isoCurve ε C.pt (-u r) := fun r =>
    arcPt_eq_isoCurve hε hp hb hw (hud0 r)
  -- the ray
  have hlow : ∀ r, conePt Δ s₀ (S r) ∈ φ.target ∧ φ.symm (conePt Δ s₀ (S r)) ∈ V := fun r => by
    obtain ⟨y, hy, he⟩ := hsub (show BiSusp.ht (conePt Δ s₀ (S r)) < δ by
      rw [ht_conePt Δ s₀ (hS0 r).1 (hS0 r).2]; exact hSδ r)
    rw [← he, φ.left_inv hy.2]
    exact ⟨φ.map_source hy.2, hy.1⟩
  set c : ℝ → M := fun r => φ.symm (conePt Δ s₀ (S r)) with hc
  have hcc : Continuous c := φ.symm.continuousOn.comp_continuous
    (continuous_conePt Δ continuous_const hSc) fun r => (hlow r).1
  have humono : StrictMonoOn (fun r => -u r) (Ici 0) := by
    intro r hr r' hr' hlt
    show -u r < -u r'
    rw [neg_lt_neg_iff, hu]
    simp only [abs_of_nonneg (show (0 : ℝ) ≤ r from hr), abs_of_nonneg (show (0 : ℝ) ≤ r' from hr')]
    exact div_lt_div_of_pos_left hη (by linarith [show (0 : ℝ) ≤ r from hr]) (by linarith)
  have hinj : InjOn c (Ici 0) := by
    intro r hr r' hr' he
    have h1 : conePt Δ s₀ (S r) = conePt Δ s₀ (S r') :=
      φ.symm.injOn (hlow r).1 (hlow r').1 he
    have h2 := congrArg BiSusp.ht h1
    rw [ht_conePt Δ s₀ (hS0 r).1 (hS0 r).2, ht_conePt Δ s₀ (hS0 r').1 (hS0 r').2] at h2
    have h3 := isoCurve_injective hε hp ((hread r).symm.trans ((congrArg _ h2).trans (hread r')))
    exact humono.injOn hr hr' h3
  have hray : LeafSink.IsLeafRay A (-1) ε c := by
    refine LeafSinkExtreme.isLeafRay_of_read hε hcc hinj hp humono fun s _ => ?_
    obtain ⟨e, he, g, η', hη', h⟩ := exists_chart_path hφ (S := fun _ => s₀) (T := S)
      continuous_const hSc hS0 (fun r => (hlow r).1) s
    exact ⟨η', hη', e, he, g, fun t _ hts => ⟨(h t hts).1, by rw [(h t hts).2, hread]⟩⟩
  exact ⟨c 0, (hlow 0).2, hray.mem le_rfl, hray.futureEnd hε
    (tendsto_symm_conePt hx h0 hS0 hSt) fun h => (A.mem_regDeSitter_iff.1 h).1 hxs⟩

/-- **A past `ε`-half-leaf ends at every space-like point of degree `≥ 1`**, trivial holonomy included. -/
theorem exists_pastEnd_of_degree [T2Space M] (hε : ε ^ 2 = 1) (h : A.IsApexLink x C)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : 1 ≤ C.linkType.degree) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ q ∈ V, q ∈ A.regDeSitter ∧ PastEnd A ε q x := by
  have h1 := exists_futureEnd_of_degree (A := antipodal A) (ε := -ε) (neg_sq_eq_one hε)
    (by rw [antipodal_eq_neg]; exact h.neg) (neg_mem_deSitter_iff'.2 hp)
    (by rw [GammaLinkCircle.linkType_degree_neg hk]; exact hk) hV
  rw [regDeSitter_antipodal] at h1
  simp only [FutureEnd, isoFutLeafRel_antipodal hε] at h1
  exact h1

/-- **The hypothesis on `T ∩ 𝒮` cannot be weakened to allow a point of degree `≥ 1`**: if a de Sitter region
`T` has a point `x` with a link at `p̄` of degree `≥ 1` (space-like of degree `k ≥ 1`, or trivial holonomy over
`dS²`), then `x` is not an end of `T`; some future `ε`-half-leaf of a regular point of `T` converges to `x`, hence to no
end of `T`; and so does some past one. -/
theorem not_leaf_ends_of_degree (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hxT : x ∈ T) (h : A.IsApexLink x C) (hk : 1 ≤ C.linkType.degree) :
    (∀ b, ¬ IsEnd A T b x) ∧
      (∃ p ∈ T, p ∈ A.regDeSitter ∧ FutureEnd A ε p x ∧
        ∀ b, ¬ ∃ z, IsEnd A T b z ∧ FutureEnd A ε p z) ∧
      ∃ p ∈ T, p ∈ A.regDeSitter ∧ PastEnd A ε p x ∧
        ∀ b, ¬ ∃ z, IsEnd A T b z ∧ PastEnd A ε p z := by
  haveI := hA.1.t2Space
  have hTo := hA.isOpen_of_mem_dsRegions hT
  have hx : ∀ b, ¬ IsEnd A T b x := by
    rintro b (⟨-, L', _, C', hC', ht⟩ | ⟨hf, -⟩)
    · have := h.linkType_eq hC'
      rw [GammaLinkCircle.hasType_iff.1 ht] at this
      rw [← this] at hk
      cases b <;> exact absurd hk (by decide)
    · exact hf.2 (by rwa [hTo.interior_eq])
  have hp := h.mem_deSitter_of_mem_dsPart (PhotonSides.dsRegions_subset hT hxT)
  obtain ⟨p, hpT, hpd, hE⟩ := exists_futureEnd_of_degree hε h hp hk (hTo.mem_nhds hxT)
  obtain ⟨q, hqT, hqd, hE'⟩ := exists_pastEnd_of_degree hε h hp hk (hTo.mem_nhds hxT)
  exact ⟨hx, ⟨p, hpT, hpd, hE, fun b ⟨z, hz, hz'⟩ => hx b (hE.unique hz' ▸ hz)⟩,
    q, hqT, hqd, hE', fun b ⟨z, hz, hz'⟩ => hx b (hE'.unique hz' ▸ hz)⟩

end Needed

/-! ## 6. Instances -/

section Instances

/-- **The hypotheses of `leaf_ends` at every de Sitter region**, of `dsEnds` and of `thierry_of_inputs` but
(I1), (I2), the degrees and the cited input, together. -/
structure Hyps {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) : Prop where
  compact : CompactSpace M
  connected : ConnectedSpace M
  surface : IsSingularHSSurface M A
  no_ccc : ¬ A.HasCCC
  btz : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x

/-- The conclusion of `leaf_ends` at every de Sitter region, and (I3). -/
theorem Hyps.conclusion {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} (h : Hyps A) :
    ThierryAssembly.DSEnds A ∧ ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      (∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) ∧ ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, p ∈ A.regDeSitter →
        (∃ z, IsEnd A T true z ∧ FutureEnd A ε p z ∧ ∀ z', FutureEnd A ε p z' → z' = z) ∧
          ∃ z, IsEnd A T false z ∧ PastEnd A ε p z ∧ ∀ z', PastEnd A ε p z' → z' = z := by
  haveI := h.compact
  refine ⟨dsEnds_of_dsPart h.surface h.no_ccc h.btz, fun T hT => ?_⟩
  have h1 : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T := fun ⟨γ, h', _⟩ => h.no_ccc ⟨γ, h'⟩
  have h2 : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x := fun x hx =>
    h.btz x hx.2 (PhotonSides.dsRegions_subset hT hx.1)
  exact ⟨h1, h2, fun ε hε p hpT hp => leaf_ends h.surface hε hT h1 h2 hpT hp⟩

/-- **`HS²`**, whose de Sitter region is `dS²`. -/
theorem hyps_hs2 : Hyps (SingularHSStructure.ofHSSurface (HS 2)) ∧
    (SingularHSStructure.ofHSSurface (HS 2)).dsRegions = {HS.piece 2 .deSitter} := by
  obtain ⟨h, -⟩ := ThierryAssembly.inputs_hs2
  exact ⟨⟨h.surface.compactSpace, h.surface.connectedSpace, h.surface.isSingularHSSurface,
    h.surface.isCausal.2, fun x hx => absurd hx (notMem_empty x)⟩,
    SingularHSStructure.dsRegions_ofHSSurface_hs2⟩

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The suspension of a circle is a compact connected singular HS-surface with the two apices as singular
points. -/
theorem susp_basic (Δ : C.DevData) : CompactSpace (BiSusp L) ∧ ConnectedSpace (BiSusp L) ∧
    IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
    Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} := by
  haveI := C.nonempty
  have φ := Classical.choice C.isCircle
  exact ⟨HyphypNonPositive.compactSpace_biSusp φ, HyphypNonPositive.connectedSpace_biSusp φ,
    Δ.isSingularHSSurface, BiSusp.poles_eq⟩

/-- **The suspension of every circle which is BTZ-like, light-like or time-like** satisfies the hypotheses. -/
theorem hyps_susp (Δ : C.DevData)
    (h : Causal.Flat.minkQ (C.pt : 𝕄) ≤ 0 ∨ C.linkType = .btzPast ∨ C.linkType = .btzFuture) :
    Hyps Δ.suspStructure := by
  haveI := C.nonempty
  obtain ⟨h1, h2, h3, h4⟩ := susp_basic Δ
  refine ⟨h1, h2, h3, Δ.not_hasCCC_of_type h, fun x hx hxd => ?_⟩
  rw [h4] at hx
  rcases h with h | h
  · exfalso
    rcases hx with rfl | rfl
    · have : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := Δ.isApexLink_north.mem_deSitter_of_mem_dsPart hxd
      linarith
    · have : 0 < Causal.Flat.minkQ ((C.antipode.pt : HS 2) : 𝕄) :=
        Δ.isApexLink_south.mem_deSitter_of_mem_dsPart hxd
      rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg] at this
      linarith
  · have hC : C.HasType .btzPast ∨ C.HasType .btzFuture :=
      h.imp GammaLinkCircle.hasType_iff.2 GammaLinkCircle.hasType_iff.2
    rcases hx with rfl | rfl
    · exact ⟨L, inferInstance, C, Δ.isApexLink_north, hC⟩
    · exact ⟨L, inferInstance, C.antipode, Δ.isApexLink_south,
        hC.imp (fun h => h.antipode) fun h => h.antipode⟩

/-- **The apex `p̄` of such a suspension is an end.** `b` a sign; `C` of type `.btzFuture` (`.btzPast` for
`b = false`), or of type `.extremeBTZ b`, or over `∂ℍ²±` of degree `≥ 1`; `ε = ±1`: some de Sitter region
`T` has `p̄` as an end of sign `b`, and `p̄` is the end of the future (past for `b = false`) `ε`-half-leaf of a regular point of `T`. -/
theorem exists_end_north (Δ : C.DevData) {b : Bool}
    (h : C.HasType (cond b .btzFuture .btzPast) ∨ C.HasType (.extremeBTZ b) ∨
      C.pt ∈ HS.piece 2 (bdPiece b) ∧ 1 ≤ C.linkType.degree) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ T ∈ Δ.suspStructure.dsRegions, IsEnd Δ.suspStructure T b (@BiSusp.north L C.nonempty) ∧
      ∃ p ∈ T, p ∈ Δ.suspStructure.regDeSitter ∧
        cond b (FutureEnd Δ.suspStructure ε p (@BiSusp.north L C.nonempty))
          (PastEnd Δ.suspStructure ε p (@BiSusp.north L C.nonempty)) := by
  haveI := C.nonempty
  obtain ⟨-, -, hA, hsing⟩ := susp_basic Δ
  haveI := hA.1.t2Space
  have hN := Δ.isApexLink_north
  have hH : Hyps Δ.suspStructure := hyps_susp Δ <| by
    rcases h with h | h | ⟨h, -⟩
    · cases b
      · exact Or.inr (Or.inl (GammaLinkCircle.hasType_iff.1 h))
      · exact Or.inr (Or.inr (GammaLinkCircle.hasType_iff.1 h))
    · exact Or.inl (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ h).1.le
    · cases b <;> exact Or.inl h.1.le
  obtain ⟨p, hp, hE⟩ : ∃ p ∈ Δ.suspStructure.regDeSitter,
      cond b (FutureEnd Δ.suspStructure ε p (BiSusp.north L))
        (PastEnd Δ.suspStructure ε p (BiSusp.north L)) := by
    rcases h with h | h | ⟨h, hk⟩
    · cases b
      · obtain ⟨p, hp, hE, -⟩ := LeafSink.exists_pastEnd_btzPast hN h hε
        exact ⟨p, hp, hE⟩
      · obtain ⟨p, hp, hE, -⟩ := LeafSink.exists_futureEnd_btzFuture hN h hε
        exact ⟨p, hp, hE⟩
    · have hcl := LeafSinkExtreme.mem_closure_regDeSitter hN h ⟨{BiSusp.south L}ᶜ,
        isOpen_compl_singleton.mem_nhds BiSusp.north_ne_south, by
          rintro y ⟨hy, hy'⟩
          rw [hsing] at hy'
          exact hy'.resolve_right hy⟩
      cases b
      · obtain ⟨p, hp, hpd⟩ := mem_closure_iff_nhds.1 hcl _
          (LeafSinkExtreme.pastEnd_near hN h hε univ_mem)
        exact ⟨p, hpd, (hp hpd).1⟩
      · obtain ⟨p, hp, hpd⟩ := mem_closure_iff_nhds.1 hcl _
          (LeafSinkExtreme.futureEnd_near hN h hε univ_mem)
        exact ⟨p, hpd, (hp hpd).1⟩
    · cases b
      · obtain ⟨p, -, hp, hE⟩ := (past_both hε hN h hk univ_mem).1
        exact ⟨p, hp, hE⟩
      · obtain ⟨p, -, hp, hE⟩ := (future_both hε hN h hk univ_mem).1
        exact ⟨p, hp, hE⟩
  have hT : connectedComponentIn Δ.suspStructure.dsPart p ∈ Δ.suspStructure.dsRegions :=
    ⟨p, Or.inl hp, rfl⟩
  have hpT := mem_connectedComponentIn (show p ∈ Δ.suspStructure.dsPart from Or.inl hp)
  obtain ⟨⟨z, hz, -, hu⟩, z', hz', -, hu'⟩ := (hH.conclusion.2 _ hT).2.2 ε hε p hpT hp
  refine ⟨_, hT, ?_, p, hpT, hp, hE⟩
  cases b
  · rw [hu' _ hE]; exact hz'
  · rw [hu _ hE]; exact hz

/-- **Instances, one for each type of end**, both signs `b`, both `ε`: for the types `.btzFuture` (`.btzPast` for
`b = false`), `.extremeBTZ b`, `.lightlike b c 2` (both `c`) and `.trivialHolonomy 2` over `∂ℍ²±`, there is a circle
of that type whose suspension satisfies all the hypotheses, hence the conclusions of `Hyps.conclusion`, and
whose apex `p̄` is the end of a half-leaf of one of its de Sitter regions. -/
theorem instances (b : Bool) (t : LinkType) (ht : t = cond b .btzFuture .btzPast ∨ t = .extremeBTZ b ∨
    (∃ c, t = .lightlike b c 2) ∨ t = .trivialHolonomy 2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType t ∧
      (t = .trivialHolonomy 2 → C.pt ∈ HS.piece 2 (bdPiece b)) ∧ Hyps Δ.suspStructure ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → ∃ T ∈ Δ.suspStructure.dsRegions,
        IsEnd Δ.suspStructure T b (@BiSusp.north L C.nonempty) ∧
        ∃ p ∈ T, p ∈ Δ.suspStructure.regDeSitter ∧
          cond b (FutureEnd Δ.suspStructure ε p (@BiSusp.north L C.nonempty))
            (PastEnd Δ.suspStructure ε p (@BiSusp.north L C.nonempty)) := by
  have hnull : ∀ {p : HS 2}, p ∈ HS.piece 2 (bdPiece b) → Causal.Flat.minkQ (p : 𝕄) ≤ 0 :=
    fun h => by cases b <;> exact h.1.le
  rcases ht with rfl | rfl | ⟨c, rfl⟩ | rfl
  · obtain ⟨L, _, C, hC⟩ : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        C.HasType (cond b .btzFuture .btzPast) := by
      cases b
      · obtain ⟨L, _, C, -, hC⟩ := exists_hasType_btzPast SingularHSStructure.isoBasePt_mem
        exact ⟨L, inferInstance, C, hC⟩
      · obtain ⟨L, _, C, -, hC⟩ := exists_hasType_btzFuture SingularHSStructure.isoBasePt_mem
        exact ⟨L, inferInstance, C, hC⟩
    obtain ⟨Δ⟩ := C.nonempty_devData
    refine ⟨L, inferInstance, C, Δ, hC, fun h => (by cases b <;> cases h), hyps_susp Δ (Or.inr ?_),
      fun ε hε => exists_end_north Δ (Or.inl hC) hε⟩
    cases b
    · exact Or.inl (GammaLinkCircle.hasType_iff.1 hC)
    · exact Or.inr (GammaLinkCircle.hasType_iff.1 hC)
  · obtain ⟨p, -, h⟩ := exists_cuspExtreme_hsSphere b
    obtain ⟨L, _, C, Δ, -, hC, -⟩ := h _ (Or.inr rfl)
    exact ⟨L, inferInstance, C, Δ, hC, fun h => (by cases h),
      hyps_susp Δ (Or.inl (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1.le),
      fun ε hε => exists_end_north Δ (Or.inr (Or.inl hC)) hε⟩
  · obtain ⟨L, _, C, Δ, hC, -⟩ := PhotonSides.exists_massless_sides b c
    obtain ⟨hk, hp⟩ := lightlike_two_data hC
    exact ⟨L, inferInstance, C, Δ, hC, fun h => (by cases h), hyps_susp Δ (Or.inl (hnull hp)),
      fun ε hε => exists_end_north Δ (Or.inr (Or.inr ⟨hp, by rw [hk]; norm_num⟩)) hε⟩
  · obtain ⟨p, hp, hC, -⟩ := PhotonSides.exists_trivialHolonomy_sides b
    obtain ⟨Δ⟩ := (GammaLinkCircle.regular p).nonempty_devData
    have hk : (GammaLinkCircle.regular p).linkType.degree = 2 := by
      rw [GammaLinkCircle.hasType_iff.1 hC]; rfl
    exact ⟨_, inferInstance, _, Δ, hC, fun _ => hp, hyps_susp Δ (Or.inl (hnull hp)),
      fun ε hε => exists_end_north Δ (Or.inr (Or.inr ⟨hp, by rw [hk]; norm_num⟩)) hε⟩

/-- **Instances of `boundary_component`, one for each alternative**, both signs `b`: the apex `z = p̄` of
the suspension of a circle of type `.extremeBTZ b`, whose component is `{z}`, and of type
`.lightlike b c 2`, whose component is a component of the non-isolated photons. -/
theorem boundary_instances (b : Bool) (t : LinkType)
    (ht : t = .extremeBTZ b ∨ ∃ c, t = .lightlike b c 2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType t ∧
      let A := Δ.suspStructure
      let z := @BiSusp.north L C.nonempty
      CompactSpace (BiSusp L) ∧ IsSingularHSSurface (BiSusp L) A ∧
      (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧
      ∃ T ∈ A.dsRegions, z ∈ frontier T ∧ z ∈ PhotonSides.bdPart A b ∧
        (t = .extremeBTZ b → connectedComponentIn A.photonPart z = {z}) ∧
        (t ≠ .extremeBTZ b →
          connectedComponentIn A.photonPart z ∈ nonisolatedComponents A.photonPart) := by
  obtain ⟨L, _, C, Δ, hC, -, hH, h⟩ := instances b t (by
    rcases ht with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h)))
  haveI := C.nonempty
  haveI := hH.compact
  have hN := Δ.isApexLink_north
  have hty := GammaLinkCircle.hasType_iff.1 hC
  have hnh : ¬ C.linkType.IsHighDegree := by
    rw [LinkType.isHighDegree_iff, hty]
    rcases ht with rfl | ⟨c, rfl⟩ <;> simp [LinkType.degree]
  have hhd : ∀ x ∈ Δ.suspStructure.sing, x ∈ Δ.suspStructure.photonPart →
      ¬ Δ.suspStructure.HasHighDegreeAt x := fun x hx _ => Δ.not_hasHighDegreeAt hnh x hx
  obtain ⟨T, hT, hE, -⟩ := h 1 (one_pow 2)
  obtain ⟨hzT, hz⟩ := hE.resolve_left fun ⟨_, L', _, C', hC', h'⟩ => by
    have e := hN.linkType_eq hC'
    rw [GammaLinkCircle.hasType_iff.1 h', hty] at e
    rcases ht with rfl | ⟨c, rfl⟩ <;> cases b <;> cases e
  obtain ⟨hzz, -, hc⟩ := boundary_component hH.surface hhd hT hzT hz
  refine ⟨L, inferInstance, C, Δ, hC, hH.compact, hH.surface, hhd, T, hT, hzT, hz, ?_, ?_⟩
  · rintro rfl
    refine (hc.resolve_right fun ⟨hn, _⟩ => ?_).1
    obtain ⟨y, -, hy⟩ := hn
    rw [hy] at hzz
    exact (connectedComponentIn_subset _ _ hzz).2 ⟨(connectedComponentIn_subset _ _ hzz).1,
      hN.photon_isolated_of_cuspExtreme ⟨b, Or.inr rfl⟩ hC⟩
  · intro hne
    refine (hc.resolve_left fun ⟨_, L', _, C', hC', h'⟩ => ?_).1
    have e := hN.linkType_eq hC'
    rw [GammaLinkCircle.hasType_iff.1 h', hty] at e
    exact hne e.symm

/-- **Instances of `thierry_of_inputs`**, all its hypotheses but the cited input `CompactOneManifoldInput`:
`HS²`, and the suspension of every BTZ-like and of every extreme BTZ-like circle (which exist:
`instances`), with the situation that holds, proved without the input. -/
theorem thierry_instances :
    (let A := SingularHSStructure.ofHSSurface (HS 2)
     Hyps A ∧ (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧
        ThierryAssembly.DSShapes A ∧ ThierryAssembly.HyphypHolds A ∧ ThierryAssembly.situation A 0) ∧
    ∀ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData),
      (C.HasType .btzPast ∨ C.HasType .btzFuture ∨ ∃ b, C.HasType (.extremeBTZ b)) →
      let A := Δ.suspStructure
      Hyps A ∧ (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧
        ThierryAssembly.DSShapes A ∧ ThierryAssembly.HyphypHolds A ∧ ThierryAssembly.situation A 1 := by
  have key : ∀ {M : Type} [TopologicalSpace M] {A : SingularHSStructure M} {i : Fin 4}, Hyps A →
      ThierryAssembly.Inputs A ∧ ThierryAssembly.situation A i →
      Hyps A ∧ (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧
        ThierryAssembly.DSShapes A ∧ ThierryAssembly.HyphypHolds A ∧ ThierryAssembly.situation A i :=
    fun h ⟨hI, hi⟩ => ⟨h, PhotonSides.not_highDegree_of_isCausal hI.surface.isCausal, hI.shapes,
      hI.hyphyp, hi⟩
  refine ⟨key hyps_hs2.1 ThierryAssembly.inputs_hs2, fun Δ h => ?_⟩
  rcases h with h | h | ⟨b, h⟩
  · exact key (hyps_susp Δ (Or.inr (Or.inl (GammaLinkCircle.hasType_iff.1 h))))
      (ThierryAssembly.inputs_btz (ε := true) Δ h)
  · exact key (hyps_susp Δ (Or.inr (Or.inr (GammaLinkCircle.hasType_iff.1 h))))
      (ThierryAssembly.inputs_btz (ε := false) Δ h)
  · exact key (hyps_susp Δ (Or.inl (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ h).1.le))
      (ThierryAssembly.inputs_extreme Δ h)

/-- **The hypothesis « every point of `T ∩ 𝒮` is BTZ-like » cannot be dropped from `leaf_ends`.** For `t` the
trivial holonomy `δ²` over `dS²` (a regular point declared singular) and for the space-like types of degree `2`, both signs `c`, there is a
circle of type `t` whose suspension is a compact connected singular HS-surface without closed causal curve,
with a de Sitter region `T ∋ p̄`, where, for both `ε`, some future and some past half-leaf of `T` converge to
`p̄`, and to no end of `T`. -/
theorem btz_needed (t : LinkType) (ht : t = .trivialHolonomy 2 ∨ ∃ c, t = .spacelike c 2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType t ∧
      CompactSpace (BiSusp L) ∧ ConnectedSpace (BiSusp L) ∧
      IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ ¬ Δ.suspStructure.HasCCC ∧
      ∃ T ∈ Δ.suspStructure.dsRegions, @BiSusp.north L C.nonempty ∈ T ∧ ∀ ε : ℝ, ε ^ 2 = 1 →
        (∃ p ∈ T, p ∈ Δ.suspStructure.regDeSitter ∧
          FutureEnd Δ.suspStructure ε p (@BiSusp.north L C.nonempty) ∧
          ∀ b, ¬ ∃ z, IsEnd Δ.suspStructure T b z ∧ FutureEnd Δ.suspStructure ε p z) ∧
        ∃ p ∈ T, p ∈ Δ.suspStructure.regDeSitter ∧
          PastEnd Δ.suspStructure ε p (@BiSusp.north L C.nonempty) ∧
          ∀ b, ¬ ∃ z, IsEnd Δ.suspStructure T b z ∧ PastEnd Δ.suspStructure ε p z := by
  have hq := SingularHSStructure.isoBasePt_mem
  obtain ⟨L, _, C, hp, hC⟩ : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt ∈ HS.piece 2 .deSitter ∧ C.HasType t := by
    rcases ht with rfl | ⟨c, rfl⟩
    · exact ⟨_, inferInstance, GammaLinkCircle.regular _, hq,
        hasType_regular (p := SingularHSStructure.isoBasePt)
          (by rw [HS.region_eq_of_mem hq]; decide)⟩
    · obtain ⟨L, _, C, hpt, hC⟩ := (exists_hasType_listed.1 _ hq).2 c 1 le_rfl
      exact ⟨L, inferInstance, C, hpt ▸ hq, by simpa using hC⟩
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  obtain ⟨h1, h2, h3, -⟩ := susp_basic Δ
  have hty := GammaLinkCircle.hasType_iff.1 hC
  have hk : C.linkType.degree = 2 := by rw [hty]; rcases ht with rfl | ⟨c, rfl⟩ <;> rfl
  have hN : BiSusp.north L ∈ Δ.suspStructure.dsPart :=
    Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hp⟩
  have hT : connectedComponentIn Δ.suspStructure.dsPart (BiSusp.north L) ∈ Δ.suspStructure.dsRegions :=
    ⟨_, hN, rfl⟩
  refine ⟨L, inferInstance, C, Δ, hC, h1, h2, h3, Δ.not_hasCCC_of_deSitter_of_ne_misner hp ?_,
    _, hT, mem_connectedComponentIn hN, fun ε hε => (not_leaf_ends_of_degree h3 hε hT
      (mem_connectedComponentIn hN) Δ.isApexLink_north (by rw [hk]; norm_num)).2⟩
  rw [hty]; rcases ht with rfl | ⟨c, rfl⟩ <;> exact fun h => by cases h

end Instances

end GX.LeafEndsNoTachyon
