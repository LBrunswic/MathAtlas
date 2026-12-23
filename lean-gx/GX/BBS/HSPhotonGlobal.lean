import GX.BBS.HSPhotonRegular
import GX.BBS.HSPhotonSingular

/-!
# BBS § 5 opening, research: the photons of a compact singular HS-surface with no singularity of degree `≥ 4` are finitely many isolated points and finitely many disjoint circles

Target `T-bbs-photon-global` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N56 § 3). `papers/bbs/legacy/labeled/colI_v1.tex` l.1866–1873. No label is marked: the § 5
opening carries no `\label`. Imports the strict `GX.BBS.HSPhotonRegular` and
`GX.BBS.HSPhotonSingular` only (no `Causal.*`, DEC-33).

> *Photons:* a photon is a point corresponding in every HS-chart to points in
> $\partial\HH^2_\pm$. Observe that a photon might be singular, *i.e.* corresponds to a light-like
> singularity (a massless particle or an extreme BTZ-like singularity). The set of photons, denoted
> $\mathcal{P}(\Sigma)$, or simply $\mathcal{P}$ in the non-ambiguous situations, is the disjoint
> union of a finite number of isolated points (extreme BTZ-like singularities or cuspidal
> singularities) and of a compact embedded one dimensional manifold, *i.e.* a finite union of
> circles. (l.1866–1873, line breaks dropped)

## Main declarations (all proved, 0 `sorry`, no axiom)

* **The named cited input** `GX.CompactOneManifoldInput` (DEC-295): the classification of compact
  connected 1-manifolds (a compact connected Hausdorff space every point of which has an open
  neighbourhood homeomorphic to `ℝ` is homeomorphic to `Circle`). A `Prop`, a hypothesis and never
  an axiom, in the form of `GX.BTZLine.CountableLinesInput` (GX/BTZ/RichardsSplit.lean).
* **(1) The dichotomy, no input.** `GX.IsSingularHSSurface.photonPart_isolated_or_line`: in a
  singular HS-surface, if no singular photon has degree `≥ 4`, every photon is isolated in `𝒫` or
  has a line chart (`HSPhotonRegular` (1) at a regular photon, `HSPhotonSingular` (4) at a
  singular one).
* **(1') The isolated photons, no input.**
  `GX.IsSingularHSSurface.isolatedPts_photonPart_cuspExtreme`: an isolated photon is singular, has
  a link at `p̄`, and every link at `p̄` of it has type `.cuspidal b` or `.extremeBTZ b` (the
  parenthesis of l.1870–1871).
* **(2) The components are compact connected 1-manifolds, no input.**
  `GX.connectedComponentIn_locally_real`: a component of a set locally a line is, as a subspace,
  locally homeomorphic to `ℝ`. `GX.global_topology_of_dichotomy` (any closed `P` of a compact
  Hausdorff space with the dichotomy) and `GX.IsSingularHSSurface.photonPart_global_topology`: on
  a compact space, `F = isolatedPts 𝒫` is finite, the components `𝒞 = GX.nonisolatedComponents 𝒫`
  of `𝒫 ∖ F` are finitely many, pairwise disjoint, closed, open in `𝒫` (an open `V` with
  `V ∩ 𝒫 = C`), `𝒫 = F ∪ ⋃₀ 𝒞` with `F` disjoint from `⋃₀ 𝒞`, and each `C ∈ 𝒞` is, as a
  subspace, compact, connected, Hausdorff and locally `ℝ`: exactly the antecedent of the input.
* **(3) The global statement, under the input.** `GX.global_of_dichotomy` and
  `GX.IsSingularHSSurface.photonPart_global`: the same with each `C ∈ 𝒞` homeomorphic to `Circle`,
  and (1') for the isolated photons: the whole of l.1866–1873. It rests on the named cited input
  `GX.CompactOneManifoldInput` (DEC-295), an explicit hypothesis.
  `…photonPart_global_of_isCausal`: for a causal one (`bbsdef:Hcausal`; only its first clause is
  used).
* **Instances.** `GX.photonPart_global_hs2`: `HS²` satisfies every hypothesis of (3) except the
  input, and its photon part is two circles `∂ℍ²₊`, `∂ℍ²₋` (homeomorphic to `Circle` without the
  input, `RP1 = Circle`) and no isolated point. `GX.photonPart_global_cuspidal`: for each `b`, the
  suspension `𝔢(L)` of a circle of type `.cuspidal b` is compact, a singular HS-surface with no
  singularity of degree `≥ 4`, and has `p̄` and `−p̄` among its isolated photons.
  `GX.circle_locally_real`: `Circle` satisfies the antecedent of the input (it is not vacuous).

## Hypothesis checklist

| N56 § 3 / BBS | here |
|---|---|
| « closed connected positive causal HS-surface » (l.1861) | ⚠ weakened: a compact singular HS-surface (`IsSingularHSSurface`, `CompactSpace`); no connectedness, no positivity |
| « causal » (`bbsdef:Hcausal`) | ⚠ weakened: only « no singular photon of degree `≥ 4` »; the CCC clause and the non-photon singularities are not used |
| « a finite number of isolated points » | ✓ `isolatedPts 𝒫` finite (no input) |
| « (extreme BTZ-like singularities or cuspidal singularities) » | ✓ every isolated photon is singular and every link at `p̄` of it is `.cuspidal b` or `.extremeBTZ b` (no input) |
| « a compact embedded one dimensional manifold » | ✓ `𝒫 ∖ F` closed, each component a compact connected Hausdorff space locally `ℝ`, closed and open in `𝒫` (no input) |
| « disjoint union » | ✓ `F` disjoint from `⋃₀ 𝒞`, the `C ∈ 𝒞` pairwise disjoint, each closed and open in `𝒫` |
| « *i.e.* a finite union of circles » | ✓ under the named cited input `GX.CompactOneManifoldInput` (DEC-295): finitely many, pairwise disjoint, each `≃ₜ Circle` |

## SCOPE (disclosed)

* **(a)** The converse of (1') (a cuspidal or extreme BTZ-like photon is isolated) is
  `IsApexLink.photon_isolated_of_cuspExtreme` (HSPhotonApexZero), not restated here. `F` or `𝒞`
  may be empty (`HS²` has `F = ∅`).
* **(b)** « embedded » is read topologically: each component is closed in `M` and homeomorphic to
  `Circle` as a subspace; no regularity of the circles is claimed.
* **(c)** The theorems (3) rest on the named cited input `GX.CompactOneManifoldInput` (DEC-295),
  carried as an explicit hypothesis; (1), (1'), (2) and the instances do not. The input is proved in
  GX/BBS/HSPhotonCircles.lean (`GX.CompactOneManifold.compactOneManifoldInput`); (3) without it:
  `GX.CompactOneManifold.nonisolatedComponents_circle`, for the circles.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology Function

universe u

namespace GX

/-- **The named cited input of DEC-295: the classification of compact connected 1-manifolds.** A
compact connected Hausdorff space every point of which has an open neighbourhood homeomorphic to
`ℝ` is homeomorphic to `Circle`. Not in mathlib; a hypothesis in the theorems below, and a theorem in
every universe: `GX.CompactOneManifold.compactOneManifoldInput` (GX/BBS/HSPhotonCircles.lean, which imports
this file). -/
def CompactOneManifoldInput : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X],
    (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ)) → Nonempty (X ≃ₜ Circle)

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- The components of the non-isolated part `P ∖ isolatedPts P` of `P` (the « circles » of the
photon part). -/
def nonisolatedComponents (P : Set X) : Set (Set X) :=
  {C | ∃ x ∈ P \ isolatedPts P, C = connectedComponentIn (P \ isolatedPts P) x}

/-- **A component of a set locally a line is, as a subspace, locally homeomorphic to `ℝ`.** -/
theorem connectedComponentIn_locally_real {S : Set X} (hS : ∀ x ∈ S, HasRealLineChart S x)
    (x : X) : ∀ y : connectedComponentIn S x,
      ∃ U : Set (connectedComponentIn S x), IsOpen U ∧ y ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  rintro ⟨y, hy⟩
  have hyS : y ∈ S := connectedComponentIn_subset _ _ hy
  obtain ⟨U, hU, hyU, f, hf, hr⟩ := hS y hyS
  have hK : connectedComponentIn S x = connectedComponentIn S y := connectedComponentIn_eq hy
  have hsub : range f ⊆ connectedComponentIn S x := by
    rw [hK, hr]; exact inter_subset_connectedComponentIn hf hr ⟨hyU, hyS⟩
  let g : ℝ → connectedComponentIn S x := codRestrict f _ (fun t => hsub (mem_range_self t))
  have hg : IsEmbedding g := hf.codRestrict _ _
  have hrg : range g = ((↑) : connectedComponentIn S x → X) ⁻¹' U := by
    ext ⟨z, hz⟩
    simp only [mem_range, mem_preimage]
    constructor
    · rintro ⟨t, ht⟩
      have h1 : f t = z := congrArg Subtype.val ht
      have h2 : f t ∈ U ∩ S := by rw [← hr]; exact mem_range_self t
      exact h1 ▸ h2.1
    · intro hzU
      have hz' : z ∈ range f := by rw [hr]; exact ⟨hzU, connectedComponentIn_subset _ _ hz⟩
      obtain ⟨t, ht⟩ := hz'
      exact ⟨t, Subtype.ext ht⟩
  exact ⟨_, hU.preimage continuous_subtype_val, hyU,
    ⟨(Homeomorph.setCongr hrg.symm).trans hg.toHomeomorph.symm⟩⟩

/-- **The global topology, no input** (N56 § 3): `P` closed in a compact Hausdorff space, each of
its points isolated in `P` or on a line chart. The isolated points are finitely many; the
components of the rest are finitely many, pairwise disjoint, closed, open in `P`, cover `P` with
the isolated points and avoid them, and each is, as a subspace, a compact connected (Hausdorff)
space locally homeomorphic to `ℝ`. -/
theorem global_topology_of_dichotomy [CompactSpace X] [T2Space X] {P : Set X} (hP : IsClosed P)
    (H : ∀ x ∈ P, IsIsolatedPt P x ∨ HasRealLineChart P x) :
    (isolatedPts P).Finite ∧ (nonisolatedComponents P).Finite ∧
      P = isolatedPts P ∪ ⋃₀ nonisolatedComponents P ∧
      Disjoint (isolatedPts P) (⋃₀ nonisolatedComponents P) ∧
      (nonisolatedComponents P).PairwiseDisjoint id ∧
      ∀ C ∈ nonisolatedComponents P, IsClosed C ∧ (∃ V : Set X, IsOpen V ∧ V ∩ P = C) ∧
        CompactSpace C ∧ ConnectedSpace C ∧
        ∀ y : C, ∃ U : Set C, IsOpen U ∧ y ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  obtain ⟨hF, -, -, -, h5, h6⟩ := photon_assembly_topology hP.isCompact H
  have hN : IsClosed (P \ isolatedPts P) := isClosed_diff_isolatedPts hP
  refine ⟨hF, h5, ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => hx.1) ?_)
    · by_cases hxF : x ∈ isolatedPts P
      · exact Or.inl hxF
      · exact Or.inr ⟨_, ⟨x, ⟨hx, hxF⟩, rfl⟩, mem_connectedComponentIn ⟨hx, hxF⟩⟩
    · rintro y ⟨C, ⟨x, -, rfl⟩, hy⟩
      exact (connectedComponentIn_subset _ _ hy).1
  · rw [disjoint_left]
    rintro y hyF ⟨C, ⟨x, -, rfl⟩, hy⟩
    exact (connectedComponentIn_subset _ _ hy).2 hyF
  · rintro C₁ ⟨x₁, -, rfl⟩ C₂ ⟨x₂, -, rfl⟩ hne
    rw [Function.onFun, id, id, disjoint_left]
    intro z hz₁ hz₂
    exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  · rintro C ⟨x, hx, rfl⟩
    have hcl := connectedComponentIn_isClosed_of_isClosed hN x
    obtain ⟨V, hV, hVe⟩ := h6 x
    refine ⟨hcl, ⟨V ∩ (isolatedPts P)ᶜ, hV.inter (hF.isClosed.isOpen_compl), ?_⟩,
      isCompact_iff_compactSpace.1 hcl.isCompact,
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx),
      connectedComponentIn_locally_real (fun _ hy => hasRealLineChart_diff_isolatedPts' H hy) x⟩
    rw [← hVe]
    ext z
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
    tauto

/-- **The global statement, under the named cited input** (DEC-295): as
`global_topology_of_dichotomy`, each component homeomorphic to `Circle`. -/
theorem global_of_dichotomy {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hI : CompactOneManifoldInput.{u}) {P : Set X} (hP : IsClosed P)
    (H : ∀ x ∈ P, IsIsolatedPt P x ∨ HasRealLineChart P x) :
    (isolatedPts P).Finite ∧ (nonisolatedComponents P).Finite ∧
      P = isolatedPts P ∪ ⋃₀ nonisolatedComponents P ∧
      Disjoint (isolatedPts P) (⋃₀ nonisolatedComponents P) ∧
      (nonisolatedComponents P).PairwiseDisjoint id ∧
      ∀ C ∈ nonisolatedComponents P, IsClosed C ∧ (∃ V : Set X, IsOpen V ∧ V ∩ P = C) ∧
        Nonempty (C ≃ₜ Circle) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := global_topology_of_dichotomy hP H
  refine ⟨h1, h2, h3, h4, h5, fun C hC => ?_⟩
  obtain ⟨hcl, hV, hc, hcon, hloc⟩ := h6 C hC
  exact ⟨hcl, hV, hI C hloc⟩

end Topology

/-! ## The photons of a singular HS-surface -/

namespace IsSingularHSSurface

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **(1) The dichotomy**: in a singular HS-surface with no singular photon of degree `≥ 4`, every
photon is isolated in the photon part or has a line chart. -/
theorem photonPart_isolated_or_line (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) :
    ∀ x ∈ A.photonPart, IsIsolatedPt A.photonPart x ∨ HasRealLineChart A.photonPart x := by
  intro x hx
  by_cases hs : x ∈ A.sing
  · rcases hA.photon_sing_local hs hx (hhd x hs hx) with h | ⟨U, hU, hxU, f, hf, -, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨U, hU, hxU, f, hf, hr⟩
  · exact Or.inr (A.hasRealLineChart_photonPart hs hx)

/-- **The isolated photons are cuspidal or extreme BTZ-like singularities** (the parenthesis of
l.1870–1871): in a singular HS-surface with no singular photon of degree `≥ 4`, an isolated photon
is singular, it has a link at `p̄`, and every link at `p̄` of it has type `.cuspidal b` or
`.extremeBTZ b`. -/
theorem isolatedPts_photonPart_cuspExtreme (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) {x : M}
    (hx : x ∈ isolatedPts A.photonPart) :
    x ∈ A.sing ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
        C.linkType.IsCuspExtreme) ∧
      ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink x C →
        C.linkType.IsCuspExtreme := by
  obtain ⟨hxP, hiso⟩ := hx
  have hs : x ∈ A.sing := by
    by_contra hs
    exact (A.hasRealLineChart_photonPart hs hxP).nonisolated hiso
  have hall : ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink x C →
      C.linkType.IsCuspExtreme := by
    intro L _ C h
    have hT := C.hasType_linkType
    rcases h.photon_types hxP (hhd x hs hxP) hT with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, c, hb⟩ | hb
    · exact ⟨b, Or.inl hb⟩
    · exact ⟨b, Or.inr hb⟩
    · rw [hb] at hT
      obtain ⟨U, hU, hxU, f, hf, -, hr⟩ := h.photon_interval_of_lightlike_two hT
      exact absurd hiso (HasRealLineChart.nonisolated ⟨U, hU, hxU, f, hf, hr⟩)
    · rw [hb] at hT
      obtain ⟨U, hU, hxU, f, hf, -, hr⟩ :=
        h.photon_interval_of_trivialHolonomy_two (h.mem_photonPart_iff_minkQ.1 hxP) hT
      exact absurd hiso (HasRealLineChart.nonisolated ⟨U, hU, hxU, f, hf, hr⟩)
  obtain ⟨L, _, C, h⟩ := hA.hasApexLinks x hs
  exact ⟨hs, ⟨L, inferInstance, C, h, hall L C h⟩, hall⟩

/-- **(2) The global topology of the photons, no input**: in a compact singular HS-surface with
no singular photon of degree `≥ 4`, the isolated photons are finitely many, and the components of
the other photons are finitely many, pairwise disjoint, closed and open in `𝒫`, and each is a
compact connected Hausdorff space locally homeomorphic to `ℝ`. -/
theorem photonPart_global_topology [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) :
    (isolatedPts A.photonPart).Finite ∧ (nonisolatedComponents A.photonPart).Finite ∧
      A.photonPart = isolatedPts A.photonPart ∪ ⋃₀ nonisolatedComponents A.photonPart ∧
      Disjoint (isolatedPts A.photonPart) (⋃₀ nonisolatedComponents A.photonPart) ∧
      (nonisolatedComponents A.photonPart).PairwiseDisjoint id ∧
      ∀ C ∈ nonisolatedComponents A.photonPart, IsClosed C ∧
        (∃ V : Set M, IsOpen V ∧ V ∩ A.photonPart = C) ∧
        CompactSpace C ∧ ConnectedSpace C ∧ T2Space C ∧
        ∀ y : C, ∃ U : Set C, IsOpen U ∧ y ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  haveI := hA.1.t2Space
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    global_topology_of_dichotomy SingularHSStructure.isClosed_photonPart
      (hA.photonPart_isolated_or_line hhd)
  refine ⟨h1, h2, h3, h4, h5, fun C hC => ?_⟩
  obtain ⟨hcl, hV, hc, hcon, hloc⟩ := h6 C hC
  exact ⟨hcl, hV, hc, hcon, inferInstance, hloc⟩

end IsSingularHSSurface

namespace IsSingularHSSurface

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **(3) The photons of a compact singular HS-surface with no singular photon of degree `≥ 4`**
(l.1866–1873, N56 § 3): a finite set of isolated photons and finitely many pairwise disjoint
closed subsets, open in `𝒫`, each homeomorphic to `Circle`, covering the rest. It rests on the
named cited input `GX.CompactOneManifoldInput` (the classification of compact connected
1-manifolds, DEC-295), an explicit hypothesis and not an axiom. The isolated photons are singular,
and every link at `p̄` of each is cuspidal or extreme BTZ-like (l.1870–1871; no input). -/
theorem photonPart_global [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hI : CompactOneManifoldInput.{u}) :
    (isolatedPts A.photonPart).Finite ∧ (nonisolatedComponents A.photonPart).Finite ∧
      A.photonPart = isolatedPts A.photonPart ∪ ⋃₀ nonisolatedComponents A.photonPart ∧
      Disjoint (isolatedPts A.photonPart) (⋃₀ nonisolatedComponents A.photonPart) ∧
      (nonisolatedComponents A.photonPart).PairwiseDisjoint id ∧
      (∀ x ∈ isolatedPts A.photonPart, x ∈ A.sing ∧
        ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink x C →
          C.linkType.IsCuspExtreme) ∧
      ∀ C ∈ nonisolatedComponents A.photonPart, IsClosed C ∧
        (∃ V : Set M, IsOpen V ∧ V ∩ A.photonPart = C) ∧ Nonempty (C ≃ₜ Circle) := by
  haveI := hA.1.t2Space
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := global_of_dichotomy hI SingularHSStructure.isClosed_photonPart
    (hA.photonPart_isolated_or_line hhd)
  exact ⟨h1, h2, h3, h4, h5, fun x hx =>
    ⟨(hA.isolatedPts_photonPart_cuspExtreme hhd hx).1,
      (hA.isolatedPts_photonPart_cuspExtreme hhd hx).2.2⟩, h6⟩

/-- **(3) For a causal compact singular HS-surface** (`bbsdef:Hcausal`; only its first clause is
used), under the named cited input `GX.CompactOneManifoldInput` (DEC-295). -/
theorem photonPart_global_of_isCausal [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hc : A.IsCausal) (hI : CompactOneManifoldInput.{u}) :
    (isolatedPts A.photonPart).Finite ∧ (nonisolatedComponents A.photonPart).Finite ∧
      A.photonPart = isolatedPts A.photonPart ∪ ⋃₀ nonisolatedComponents A.photonPart ∧
      Disjoint (isolatedPts A.photonPart) (⋃₀ nonisolatedComponents A.photonPart) ∧
      (nonisolatedComponents A.photonPart).PairwiseDisjoint id ∧
      (∀ x ∈ isolatedPts A.photonPart, x ∈ A.sing ∧
        ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink x C →
          C.linkType.IsCuspExtreme) ∧
      ∀ C ∈ nonisolatedComponents A.photonPart, IsClosed C ∧
        (∃ V : Set M, IsOpen V ∧ V ∩ A.photonPart = C) ∧ Nonempty (C ≃ₜ Circle) :=
  hA.photonPart_global (fun x hx _ => hc.1 x hx) hI

end IsSingularHSSurface

/-! ## Instances -/

/-- **Instance (`HS²`)**: `HS²` is a compact singular HS-surface with no singular photon (so no
singular photon of degree `≥ 4`); its photon part has no isolated point and its components are
`∂ℍ²₊` and `∂ℍ²₋`, two of them, each homeomorphic to `Circle` (without the input:
`RP1 = Circle`). -/
theorem photonPart_global_hs2 :
    CompactSpace (HS 2) ∧
      IsSingularHSSurface (HS 2) (SingularHSStructure.ofHSSurface (HS 2)) ∧
      (∀ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).sing,
        x ∈ (SingularHSStructure.ofHSSurface (HS 2)).photonPart →
        ¬ (SingularHSStructure.ofHSSurface (HS 2)).HasHighDegreeAt x) ∧
      isolatedPts (SingularHSStructure.ofHSSurface (HS 2)).photonPart = ∅ ∧
      nonisolatedComponents (SingularHSStructure.ofHSSurface (HS 2)).photonPart =
        {HS.piece 2 .bdPlus, HS.piece 2 .bdMinus} ∧
      (nonisolatedComponents (SingularHSStructure.ofHSSurface (HS 2)).photonPart).ncard = 2 ∧
      ∀ C ∈ nonisolatedComponents (SingularHSStructure.ofHSSurface (HS 2)).photonPart,
        Nonempty (C ≃ₜ Circle) := by
  obtain ⟨h1, -, h3, h4⟩ := photonPart_hs2_topology
  have hC : nonisolatedComponents (SingularHSStructure.ofHSSurface (HS 2)).photonPart =
      {HS.piece 2 .bdPlus, HS.piece 2 .bdMinus} := by
    rw [← h3, nonisolatedComponents, h1, sdiff_empty]
  refine ⟨inferInstance, isSingularHSSurface_ofHSSurface (HS 2),
    fun x hx => absurd hx (notMem_empty x), h1, hC, by rw [hC, ← h3, h4], ?_⟩
  rw [hC]
  rintro C (rfl | rfl)
  · exact ⟨rp1ToBdPlus.symm⟩
  · exact ⟨rp1ToBdMinus.symm⟩

/-- **Instance (the suspension of a cuspidal circle)**: for each `b`, a cuspidal circle `L` of type
`.cuspidal b` whose suspension `𝔢(L)` is compact, a singular HS-surface with no singularity of
degree `≥ 4`, and has `p̄` and `−p̄` among its isolated photons. -/
theorem photonPart_global_cuspidal (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.cuspidal b) ∧ CompactSpace (BiSusp L) ∧
      IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      (∀ x ∈ Δ.suspStructure.sing, x ∈ Δ.suspStructure.photonPart →
        ¬ Δ.suspStructure.HasHighDegreeAt x) ∧
      @BiSusp.north L C.nonempty ∈ isolatedPts Δ.suspStructure.photonPart ∧
      @BiSusp.south L C.nonempty ∈ isolatedPts Δ.suspStructure.photonPart := by
  obtain ⟨p, -, hall⟩ := exists_cuspExtreme_photon_isolated b
  obtain ⟨L, _, C, Δ, -, hC, hS, -, hN, hSo⟩ := hall (.cuspidal b) (Or.inl rfl)
  haveI := C.nonempty
  have hlt : C.linkType = .cuspidal b := GammaLinkCircle.hasType_iff.1 hC
  refine ⟨L, inferInstance, C, Δ, hC, C.suspHomeomorph.symm.compactSpace, hS,
    fun x hx _ => Δ.not_hasHighDegreeAt (by rw [hlt]; simp [LinkType.IsHighDegree]) x hx,
    ⟨IsIsolatedPt.mem hN, hN⟩, ⟨IsIsolatedPt.mem hSo, hSo⟩⟩

/-- **The antecedent of the input is not vacuous**: `Circle` is compact, connected, Hausdorff, and
each of its points has an open neighbourhood homeomorphic to `ℝ` (a short arc of `RP1 = Circle`,
`GX.RP1.isOpenEmbedding_proj_lineParam`). -/
theorem circle_locally_real :
    CompactSpace Circle ∧ ConnectedSpace Circle ∧ T2Space Circle ∧
      ∀ y : Circle, ∃ U : Set Circle, IsOpen U ∧ y ∈ U ∧ Nonempty (U ≃ₜ ℝ) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun y => ?_⟩
  obtain ⟨t₀, rfl⟩ := RP1.proj_surjective y
  have he : IsOpenEmbedding (RP1.proj ∘ RP1.lineParam t₀ (1 / 2)) :=
    RP1.isOpenEmbedding_proj_lineParam (by norm_num) le_rfl
  refine ⟨_, he.isOpen_range, ?_, ⟨he.toIsEmbedding.toHomeomorph.symm⟩⟩
  have ht : t₀ ∈ range (RP1.lineParam t₀ (1 / 2)) := by
    rw [RP1.range_lineParam (by norm_num)]
    constructor <;> linarith
  obtain ⟨s, hs⟩ := ht
  exact ⟨s, show RP1.proj (RP1.lineParam t₀ (1 / 2) s) = RP1.proj t₀ by rw [hs]⟩

end GX
