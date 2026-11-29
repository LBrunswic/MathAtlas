import GX.BBS.LinkDeterminesTimelike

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
  (`GX.BBS.LinkDeterminesDescent`, target `T-bbs-link-determines-descent`, and
  `GX.BBS.LinkDeterminesTimelike`, target `T-bbs-link-determines-timelike`) for every pair
  of apices except light-like apices in opposite pieces: both de Sitter (every holonomy), one
  developing map onto `ℝP̃¹` (every type of degree `≥ 1`, every trivial holonomy, every time-like
  apex: `exists_lift_onto_of_timelike`), both light-like in the same piece
  (`isIsoMoved_of_germIso_null`: the conjugacy `G ρ G⁻¹ = ρ′ᵐ` makes `G p` a null fixed point of
  `ρ′ᵐ ≠ 1`, so `G p = ±p′`, and `−p′` is in the other piece), and pairs of apices of different
  kinds are excluded (the sign of `Q(p)` is a germ invariant, `sign_minkQ_eq_of_germIso`);
  `isIsoMoved_of_germIso_of_not_opposite`. The descent, step (2), is proved in full
  (`descent_of_reading`). One tagged `sorry` remains, step (1) only, in
  `GX.GammaLinkCircle.DevData.false_of_germIso_opposite`: two **light-like apices in opposite
  pieces** (`p ∈ ∂ℍ²₊`, `p′ ∈ ∂ℍ²₋` or conversely) neither of whose developing maps is onto `ℝP̃¹` (degree `0`, non-trivial holonomy: cuspidal, extreme
  BTZ-like). There `IsIsoMoved` cannot hold at all: no `B ∈ SO₀(1,2)` maps `∂ℍ²₊` to `∂ℍ²₋`
  (`GX.GammaLinkCircle.not_isIsoMoved_of_opposite`), so the converse there is equivalent to « no
  germ isomorphism between light-like apices in opposite pieces »
  (`…isIsoMoved_of_germIso_iff_of_opposite`), and the `sorry` states exactly that. The conjugacy
  `G ρ G⁻¹ = ρ′ᵐ` gives `G p = ±p′`, and `G p = −p′` (which lies in the piece of `p`) is not
  excluded: the lifted radial segments of `𝔢(L′)` may leave every compact set of `L̃′`. If such
  germs are isomorphic, the converse fails there as stated.
* **(b)** The two iff statements below rest on (a) in that remaining case only. Sorry-free iff
  forms are given for de Sitter pairs and for degree `≥ 1` (`germIso_north_iff_of_deSitter`,
  `germIso_north_iff_of_degree` and their singular forms in `GX.BBS.LinkDeterminesDescent`); the
  newly proved cases of the converse (time-like apices, `isIsoMoved_of_germIso_timelike`; pairs not
  both light-like, `isIsoMoved_of_germIso_of_not_null`; light-like pairs of one piece,
  `isIsoMoved_of_germIso_null`; all but opposite light-like pieces,
  `isIsoMoved_of_germIso_of_not_opposite`, in `GX.BBS.LinkDeterminesTimelike`) are
  one-directional; with `germIso_north_of_isIsoMoved` they give the iff in those cases, not stated
  separately.

## Hypothesis checklist

| BBS | here |
|---|---|
| « the HS-singular point up to HS-isomorphism » (l.852) | ✓ `GermIso` of the apices (OQ-126), for points through `IsApexLink` |
| « determine the `(Γ_p, ℓ(p))`-structure » (l.851) | ✓ moved isomorphisms `IsIsoVia` through `SO₀(1,2)` (DEC-228 (a)) |
| links ⇒ germs | ✓ in full (`germIso_north_of_isIsoMoved`) |
| germs ⇒ links | ⚠ every pair but two light-like apices in opposite pieces, neither developing map onto `ℝP̃¹`; there it is « no germ isomorphism », the tagged `sorry` |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-! ## The converse, and the two iff statements -/

section Main

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **No germ isomorphism between light-like apices in opposite pieces with no apex reading**
(`p ∈ ∂ℍ²₊`, `p′ ∈ ∂ℍ²₋` or conversely, neither developing map onto `ℝP̃¹`). This is exactly what
the converse asks there, since `IsIsoMoved` is impossible
(`GX.GammaLinkCircle.DevData.isIsoMoved_of_germIso_iff_of_opposite`); open, SCOPE (a). -/
theorem GammaLinkCircle.DevData.false_of_germIso_opposite (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) = 0)
    (hp' : Causal.Flat.minkQ (C'.pt : Causal.Minkowski 2) = 0)
    (hr : HS.region C'.pt = HS.region (-C.pt))
    (hc : ¬ ((∃ (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
          (∀ s, linkCover C'.pt θ' (D₀ s) = Δ'.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
          range D₀ = univ) ∨
        (∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
          (∀ s, linkCover C.pt θ (D₀ s) = Δ.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
          range D₀ = univ))) : False := by
  sorry -- SORRY(T-bbs-link-determines): step (1) only, in its last case: no HS-isomorphism of the apex germs of two light-like apices in opposite pieces (p in the boundary of H2+ and p' in that of H2-, or conversely) neither of whose developing maps lifts onto the universal cover of RP^1 (degree 0, non-trivial holonomy: cuspidal, extreme BTZ-like); IsIsoMoved is impossible there (not_isIsoMoved_of_opposite), so this is equivalent to the converse there; the conjugacy G rho G^-1 = rho'^m gives G p = p' or G p = -p', and G p = -p' is not excluded; every other pair is proved (isIsoMoved_of_germIso_of_not_opposite)

/-- **The converse: isomorphic germs at the apices give links isomorphic through a move**
(l.850–853, the direction « the HS-singular point determines the link »). Stated in full; proved
except for light-like apices in opposite pieces with no apex reading, where it reduces to
`false_of_germIso_opposite`, see SCOPE (a). -/
theorem GammaLinkCircle.DevData.isIsoMoved_of_germIso (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L')) :
    C.IsIsoMoved C' := by
  haveI := C.nonempty
  haveI := C'.nonempty
  by_cases hn : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) = 0 ∧
      Causal.Flat.minkQ (C'.pt : Causal.Minkowski 2) = 0 ∧ HS.region C'.pt = HS.region (-C.pt)
  · by_cases hc : (∃ (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
          (∀ s, linkCover C'.pt θ' (D₀ s) = Δ'.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
          range D₀ = univ) ∨
        (∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
          (∀ s, linkCover C.pt θ (D₀ s) = Δ.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
          range D₀ = univ)
    · exact Δ.isIsoMoved_of_germIso_of_cases Δ' h (Or.inr hc)
    · exfalso
      exact Δ.false_of_germIso_opposite Δ' h hn.1 hn.2.1 hn.2.2 hc
  · exact Δ.isIsoMoved_of_germIso_of_not_opposite Δ' h hn

/-- **The link determines the HS-singularity** (l.850–853, DEC-228 (b)), on the suspensions:
the apices `p̄` of `𝔢(L)` and `p̄′` of `𝔢(L′)` have HS-isomorphic germs iff `L` and `L′` are
isomorphic through a move of `SO₀(1,2)`. Rests on the tagged `sorry` of
`false_of_germIso_opposite` (SCOPE (a)). -/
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
`false_of_germIso_opposite` (SCOPE (a)). -/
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
