import GX.BBS.LinkDeterminesDescent

/-!
# BBS l.850–853, the open half: isomorphic apex germs give isomorphic links (`T-bbs-link-determines`)

Target `T-bbs-link-determines` (kind research, paper `bbs`, no label; DEC-228 (b)). The
statement « the link determines the HS-singularity » in both directions, of which
`GX.BBS.LinkDetermines` proves the direction « isomorphic links give isomorphic germs »
in full and the converse in the reading needed for the Misner instance (one
`G ∈ SO₀(1,2)` with `G p = p′` carrying the developing map of `L` onto that of `L′`, for de Sitter
apices with non-trivial holonomy, `apex_reading_deSitter`; for developing maps onto `ℝP̃¹`,
`GX.GammaLinkCircle.DevData.apex_reading`). 1 tagged `sorry`, here only, so that
`GX.BBS.LinkDetermines` stays sorry-free and can graduate.

> We invite the reader to convince himself that the $\R\PP^1$-structure and the additional data
> of $i^\pm(L)$ determine the $(\Gamma_p, \ell(p))$-structure on the link, hence the HS-singular
> point up to HS-isomorphism. (l.850–853)

## SCOPE (disclosed)

* **(a)** `GX.GammaLinkCircle.DevData.isIsoMoved_of_germIso` is proved
  (`GX.BBS.LinkDeterminesDescent`, target `T-bbs-link-determines-descent`) whenever an
  apex reading exists: both apices de Sitter (every holonomy), or one of the two developing maps
  onto `ℝP̃¹` (every type of degree `≥ 1`, every trivial holonomy; time-like types have degree `0`
  and are not shown onto, so they stay in the `sorry` branch below). The
  descent, step (2), is proved in full there (`descent_of_reading`: `m = ±1` from the injectivity
  of `φ` on the radial segments, the homeomorphism `L ≃ L′` and `IsIsoVia`). One tagged `sorry`
  remains, step (1) only: `G p = p′` (the apex reading) when neither developing map is onto
  `ℝP̃¹` and the apices are not both de Sitter — light-like apices of degree `0` (future/past
  cuspidal, extreme BTZ-like: the developed image is an arc, the lifted radial segments of
  `𝔢(L′)` may leave every compact set of `L̃′`, and the fixed-point argument of
  `apex_reading_deSitter` has not been written for a light-like `p′`), and pairs of apices of
  different kinds among them.
* **(b)** The two iff statements below rest on (a) in that remaining case only; in the proved
  cases they are `germIso_north_iff_of_deSitter`, `germIso_north_iff_of_degree` and their
  singular forms in `GX.BBS.LinkDeterminesDescent`, sorry-free.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-! ## The converse, and the two iff statements -/

section Main

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **The converse: isomorphic germs at the apices give links isomorphic through a move**
(l.850–853, the direction « the HS-singular point determines the link »). Stated in full; proved
except for apices with no apex reading, see SCOPE (a). -/
theorem GammaLinkCircle.DevData.isIsoMoved_of_germIso (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) :
    C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  by_cases hc : (C.pt ∈ HS.piece 2 .deSitter ∧ C'.pt ∈ HS.piece 2 .deSitter) ∨
      (∃ (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
        (∀ s, linkCover C'.pt θ' (D₀ s) = Δ'.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
        range D₀ = univ) ∨
      (∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
        (∀ s, linkCover C.pt θ (D₀ s) = Δ.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
        range D₀ = univ)
  · exact Δ.isIsoMoved_of_germIso_of_cases Δ' h hc
  · sorry -- SORRY(T-bbs-link-determines): step (1) only, G p = p' (the apex reading) when neither developing map lifts onto the universal cover of RP^1 and the apices are not both de Sitter (light-like apices of degree 0: cuspidal, extreme BTZ-like; time-like apices, whose developing maps are not shown onto; de Sitter apices of degree 0 with non-trivial holonomy paired with a non-de-Sitter apex); the descent (2) is proved (LinkDeterminesDescent.descent_of_reading)

/-- **The link determines the HS-singularity** (l.850–853, DEC-228 (b)), on the suspensions:
the apices `p̄` of `𝔢(L)` and `p̄′` of `𝔢(L′)` have HS-isomorphic germs iff `L` and `L′` are
isomorphic through a move of `SO₀(1,2)`. Rests on the tagged `sorry` of
`isIsoMoved_of_germIso` (SCOPE (a)). -/
theorem GammaLinkCircle.DevData.germIso_north_iff (Δ : C.DevData) (Δ' : C'.DevData) :
    (haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) ↔
      C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  exact ⟨Δ.isIsoMoved_of_germIso Δ', Δ.germIso_north_of_isIsoMoved Δ'⟩

/-- **The link determines the HS-singularity** (l.850–853, DEC-228 (b)), for singular
HS-structures: two points `x ∈ Σ`, `x′ ∈ Σ′` with links `L`, `L′` at their apices
(`GX.SingularHSStructure.IsApexLink`) have HS-isomorphic germs iff `L` and `L′` are isomorphic
through a move of `SO₀(1,2)`. Rests on the tagged `sorry` of
`isIsoMoved_of_germIso` (SCOPE (a)). -/
theorem SingularHSStructure.germIso_iff_isIsoMoved {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {A : SingularHSStructure M} {B : SingularHSStructure N} {x : M} {y : N}
    (hx : A.IsApexLink x C) (hy : B.IsApexLink y C') :
    A.GermIso x B y ↔ C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := hx
  obtain ⟨Δ', φ', hyφ, hφ', h0'⟩ := hy
  have gx : A.GermIso x Δ.suspStructure (BiSusp.north L) :=
    ⟨φ, hxφ, BiSusp.eq_north_of_ht h0, hφ⟩
  have gy : B.GermIso y Δ'.suspStructure (BiSusp.north L') :=
    ⟨φ', hyφ, BiSusp.eq_north_of_ht h0', hφ'⟩
  rw [← Δ.germIso_north_iff Δ']
  exact ⟨fun h => (gx.symm.trans h).trans gy, fun h => (gx.trans h).trans gy.symm⟩

end Main

end GX
