import GX.BBS.LinkDeterminesOpposite

/-!
# BBS l.850–853, the converse, now closed: isomorphic apex germs give isomorphic links (`T-bbs-link-determines`)

Target `T-bbs-link-determines` (kind research, paper `bbs`, no label; DEC-228 (b)). The
statement « the link determines the HS-singularity » in both directions, of which
`GX.BBS.LinkDetermines` proves the direction « isomorphic links give isomorphic germs »
in full and the converse in the reading needed for the Misner instance (one
`G ∈ SO₀(1,2)` with `G p = p′` carrying the developing map of `L` onto that of `L′`, for de Sitter
apices with non-trivial holonomy, `apex_reading_deSitter`; for developing maps onto `ℝP̃¹`,
`GX.GammaLinkCircle.DevData.apex_reading`). The last case of the converse, light-like apices in
opposite pieces, is closed in `GX.BBS.LinkDeterminesOpposite` (target
`T-bbs-link-determines-converse`, `papers/bbs/NOTES-3+1.md` N13 § 2): this file now has **no
`sorry`**, and the converse and the two iff statements below hold for every pair of apices.

> We invite the reader to convince himself that the $\R\PP^1$-structure and the additional data
> of $i^\pm(L)$ determine the $(\Gamma_p, \ell(p))$-structure on the link, hence the HS-singular
> point up to HS-isomorphism. (l.850–853)

## SCOPE (disclosed)

* **(a)** `GX.GammaLinkCircle.DevData.isIsoMoved_of_germIso` is proved for every pair of apices:
  `isIsoMoved_of_germIso_of_not_opposite` (`GX.BBS.LinkDeterminesTimelike`) for every pair except
  light-like apices in opposite pieces, and there `false_of_germIso_opposite`, closed by
  `GX.GammaLinkCircle.DevData.not_germIso_of_opposite` (`GX.BBS.LinkDeterminesOpposite`):
  for light-like apices with non-trivial holonomy a germ isomorphism reads as `G` with
  `G p = p′` in either piece (`apex_reading_null_any`: `G p ∈ ℝ p′` makes the lifted radial
  segments stay in one fibre, so the developed radial segment over `s = 0` tends to `p′`, and
  `G p = −p′` is excluded), and `G` keeps the piece. So no germ isomorphism joins light-like apices
  in opposite pieces, and the converse holds there vacuously (no `B ∈ SO₀(1,2)` maps `∂ℍ²₊` to
  `∂ℍ²₋`, `GX.GammaLinkCircle.not_isIsoMoved_of_opposite`). The hypothesis `hc` of
  `false_of_germIso_opposite` (neither developing map onto `ℝP̃¹`) is kept, so that its statement
  is unchanged; it is not used, nor is `hp′` (both binders are named `_hc`, `_hp'` for the
  unused-variables linter; the types are those of record).
* **(b)** The two iff statements below are sorry-free. The descent, step (2), is proved in full
  (`descent_of_reading`).

## Hypothesis checklist

| BBS | here |
|---|---|
| « the HS-singular point up to HS-isomorphism » (l.852) | ✓ `GermIso` of the apices (OQ-126), for points through `IsApexLink` |
| « determine the `(Γ_p, ℓ(p))`-structure » (l.851) | ✓ moved isomorphisms `IsIsoVia` through `SO₀(1,2)` (DEC-228 (a)) |
| links ⇒ germs | ✓ in full (`germIso_north_of_isIsoMoved`) |
| germs ⇒ links | ✓ every pair (in opposite light-like pieces vacuously: no germ isomorphism, `not_germIso_of_opposite`) |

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
(`GX.GammaLinkCircle.DevData.isIsoMoved_of_germIso_iff_of_opposite`); proved by
`not_germIso_of_opposite`, which needs neither `hp′` nor `hc`, SCOPE (a). -/
theorem GammaLinkCircle.DevData.false_of_germIso_opposite (Δ : C.DevData) (Δ' : C'.DevData)
    (h : haveI := C.nonempty; haveI := C'.nonempty
      Δ.suspStructure.GermIso (BiSusp.north L) Δ'.suspStructure (BiSusp.north L'))
    (hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) = 0)
    (_hp' : Causal.Flat.minkQ (C'.pt : Causal.Minkowski 2) = 0)
    (hr : HS.region C'.pt = HS.region (-C.pt))
    (_hc : ¬ ((∃ (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
          (∀ s, linkCover C'.pt θ' (D₀ s) = Δ'.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
          range D₀ = univ) ∨
        (∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (D₀ : ℝ → ℝ), Continuous D₀ ∧
          (∀ s, linkCover C.pt θ (D₀ s) = Δ.d s) ∧ (StrictMono D₀ ∨ StrictAnti D₀) ∧
          range D₀ = univ))) : False := by
  exact Δ.not_germIso_of_opposite Δ' hp hr h

/-- **The converse: isomorphic germs at the apices give links isomorphic through a move**
(l.850–853, the direction « the HS-singular point determines the link »). Proved for every pair of
apices; in opposite light-like pieces through `false_of_germIso_opposite`, SCOPE (a). -/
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
isomorphic through a move of `SO₀(1,2)`. Sorry-free, SCOPE (a). -/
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
through a move of `SO₀(1,2)`. Sorry-free, SCOPE (a). -/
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
