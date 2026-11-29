import GX.BBS.SingularLinesType
import GX.BBS.SingularLinesTypeSemisimple
import GX.BBS.VertexGermRigidityAll

/-!
# The type of a singular line is well defined (up to the antipode) and constant along it: the open step

Target `T-bbs-singular-lines-type` (`roadmap/roadmap.toml`; DEC-213 (widened), DEC-214,
DEC-253 (b), DEC-254). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.983–986 and l.993–994 (prose
after `bbsdef:singline`, no label of its own). Imports `GX.BBS.SingularLinesType`
(sorry-free, gradable) and `GX.BBS.SingularLinesTypeSemisimple` (sorry-free, the case
off light-like parabolic lines) and `GX.BBS.VertexGermRigidityAll` (sorry-free, the case
`Q(p′) = 0`, `ρ′ ≠ 1`, T-bbs-vertex-germ-rigidity-all). **0 `sorry`**. Nothing is marked.

> Therefore, we can define the type of the singular line: it is the type of the
> $(\Gamma_p, \ell(p))$-circle describing the singularity type of each of its elements. Therefore,
> a singular line is time-like, space-like or light-like, and it has a degree. (l.983–985)
>
> In the neighborhood of an interaction, with the interaction removed, the singular set is an union
> of singular lines, along which the singularity-type is constant (however see
> Remark~\ref{rk:p-p}). (l.992–994)

## Main declarations

* `GX.SingularChartStructure.IsSingLinePointVia.linkType_eq_or_antipode` — **proved for every
  pair of links** (from `…linkType_eq_or_antipode_all`, `VertexGermRigidityAll`; off light-like
  parabolic lines it is `…linkType_eq_or_antipode_of_semisimple`): two
  links `𝔢(L)`, `𝔢(L′)` of one singular-line point have the same type up to the antipode,
  `type(L′) ∈ {type(L), type(L)⁻}`. Up to the antipode is the most that holds: the antipode does
  occur (`GX.exists_singLine_two_linkTypes`, sorry-free, in `SingularLinesType`).
* Consequences, for **the type of record, the antipodal class (DEC-254)**:
  `…IsSingLinePointVia.antiClass_eq`, `GX.SingularChartStructure.HasLineClass.unique`, and the class
  is constant along every singular line, `IsSingularLine.hasLineClass`; for the coarser line type
  (which forgets the cone angle and the positive/negative flag): `…IsSingLinePointVia.linkType_toLine_eq` (the line type
  is well defined), `GX.SingularChartStructure.HasLineType.unique`, and **the type is constant along
  every singular line** `GX.SingularChartStructure.IsSingularLine.hasLineType` (through the
  sorry-free reduction `IsSingularLine.hasLineType_of_unique`); the degree along
  a line (`IsSingularLine.degree_eq`, through `GX.LineType.degree`).

## Hypothesis checklist

| paper (colI_v1 l.983–986, l.992–994) | here |
|---|---|
| « point x in a singular line », its neighbourhood « isomorphic to the suspension e(Σ_x) », Σ_x = 𝔢(L) (l.978–980) | ✓ `A.IsSingLinePointVia x Δ`: a local model of `x` on the κ-suspension of record of `𝔢(L)`, vertex to `x`, every `κ` |
| « the type of the `(Γ_p, ℓ(p))`-circle describing the singularity type » (l.983–984), well defined for two such circles `L`, `L′` at one point | ✓ carried for every pair of links, no hypothesis on the type (light-like parabolic lines included): `linkType_eq_or_antipode` through the hypothesis-free `vertex_germ_rigidity_all`, the germ rigidity of record (DEC-268); the type up to the antipode, the antipodal class of record (DEC-254) |
| « a singular line is time-like, space-like or light-like, and it has a degree » (l.985) | ✓ `linkType_toLine_eq`, `HasLineType.unique`, `IsSingularLine.degree_eq` |
| « the singularity-type is constant » along a singular line (l.993–994) | ✓ `IsSingularLine.hasLineClass` (DEC-254), `IsSingularLine.hasLineType`; « however see Remark rk:p-p »: up to the antipode only, SCOPE (b) |

## SCOPE (disclosed)

* **(a) The route, every pair of links.** An `IsSingLinePointVia`
  pair gives a vertex germ isomorphism `ψ : e(𝔢(L)) → e(𝔢(L′))` (`exists_vertex_germ`).
  `GX.GammaLinkCircle.DevData.vertex_germ_rigidity_all` (no hypothesis on `p′`; the case
  `Q(p′) = 0`, `ρ′ ≠ 1` by T-bbs-vertex-germ-rigidity-all) gives its reading
  `h = diag(1, B)`, `B p = ±p′`; `SingularLinesTypeSemisimple` descends it to a circle reading
  (`circle_reading_of_vertex`), hence `L ≅ L′` or `L ≅ L′⁻` through a move, and the type follows by
  `IsIsoMoved.linkType_eq`. The former tagged `sorry` (light-like lines with parabolic holonomy)
  is closed. Graduating this file needs `VertexGermRigidityAll` graduated first.
* **(b) The reading of « the type ».** Of record (DEC-254): the antipodal class
  `LinkType.antiClass t = {t, t⁻}`. `GX.LinkType.toLine` (`HSClassification` § 10) factors through
  it and forgets the cone angle and the positive/negative flag. The printed « the
  type of the `(Γ_p, ℓ(p))`-circle » is ambiguous between `L` and `L⁻` (l.994's « however see
  Remark rk:p-p »).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

section Open

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M}
  {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **l.983–984: the type of a singular-line point is well defined, up to the antipode.** Two
links `𝔢(L)`, `𝔢(L′)` of one point have `type(L′) = type(L)` or `type(L′) = type(L)⁻`. Every pair
of links (SCOPE (a)). -/
theorem SingularChartStructure.IsSingLinePointVia.linkType_eq_or_antipode {Δ : C.DevData}
    {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia x Δ') :
    C'.linkType = C.linkType ∨ C'.linkType = C.linkType.antipode := by
  exact h.linkType_eq_or_antipode_all h'

/-- **The type of record is well defined (DEC-254)**: two links of one point have the same
antipodal class. -/
theorem SingularChartStructure.IsSingLinePointVia.antiClass_eq {Δ : C.DevData}
    {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia x Δ') :
    C'.linkType.antiClass = C.linkType.antiClass :=
  LinkType.antiClass_eq_iff.2 (h.linkType_eq_or_antipode h')

theorem SingularChartStructure.HasLineClass.unique {c c' : Set LinkType} (h : A.HasLineClass x c)
    (h' : A.HasLineClass x c') : c = c' := by
  obtain ⟨L, _, C, Δ, hv, rfl⟩ := h
  obtain ⟨L', _, C', Δ', hv', rfl⟩ := h'
  exact (hv.antiClass_eq hv').symm

/-- **l.983–986, l.993–994, for the type of record (DEC-254): the class is constant along a
singular line.** -/
theorem SingularChartStructure.IsSingularLine.hasLineClass {ℓ : Set M} (hℓ : A.IsSingularLine ℓ)
    {y : M} (hx : x ∈ ℓ) (hy : y ∈ ℓ) {c : Set LinkType} (hc : A.HasLineClass x c) :
    A.HasLineClass y c :=
  hℓ.hasLineClass_of_unique (fun _ _ _ _ h h' => h.unique h') hx hy hc

/-- **The line type of a singular-line point is well defined.** -/
theorem SingularChartStructure.IsSingLinePointVia.linkType_toLine_eq {Δ : C.DevData}
    {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia x Δ') :
    C'.linkType.toLine = C.linkType.toLine := by
  rcases h.linkType_eq_or_antipode h' with e | e <;> rw [e]
  exact LinkType.toLine_antipode _

theorem SingularChartStructure.HasLineType.unique {t t' : LineType} (h : A.HasLineType x t)
    (h' : A.HasLineType x t') : t = t' := by
  obtain ⟨L, _, C, Δ, hv, rfl⟩ := h
  obtain ⟨L', _, C', Δ', hv', rfl⟩ := h'
  exact (hv.linkType_toLine_eq hv').symm

/-- **l.983–986, l.993–994: the type is constant along a singular line.** -/
theorem SingularChartStructure.IsSingularLine.hasLineType {ℓ : Set M} (hℓ : A.IsSingularLine ℓ)
    {y : M} (hx : x ∈ ℓ) (hy : y ∈ ℓ) {t : LineType} (ht : A.HasLineType x t) :
    A.HasLineType y t :=
  hℓ.hasLineType_of_unique (fun _ _ _ _ h h' => h.unique h') hx hy ht

/-- **« A singular line … has a degree »** (l.985): all links along a singular line have the same
degree. -/
theorem SingularChartStructure.IsSingularLine.degree_eq {ℓ : Set M} (hℓ : A.IsSingularLine ℓ)
    {y : M} (hx : x ∈ ℓ) (hy : y ∈ ℓ) {Δ : C.DevData} {Δ' : C'.DevData}
    (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia y Δ') :
    C'.linkType.degree = C.linkType.degree := by
  have e := (hℓ.hasLineType hx hy (t := C.linkType.toLine) ⟨L, inferInstance, C, Δ, h, rfl⟩).unique
    ⟨L', inferInstance, C', Δ', h', rfl⟩
  rw [← LinkType.degree_toLine, ← LinkType.degree_toLine, e]

end Open

end GX
