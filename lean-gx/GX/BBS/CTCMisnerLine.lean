import GX.BBS.CTCVertex
import GX.BBS.FutPastLine
import GX.BBS.SingularLinesType

/-!
# BBS § 3.6, l.1059–1063 at every point of a Misner line and in every singular κ-spacetime: closed time-like curves in every neighbourhood; no future and no past through the Misner local model

Target `T-bbs-ctc-misner-line` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-255, DEC-256), on
`T-bbs-ctc-if` and `T-bbs-futpast-line-points`. Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.531–546 (`bbsprop:classising`, the Misner item l.541–542) and l.1059–1063. Imports the strict
`GX.BBS.CTCVertex`, `GX.BBS.FutPastLine` and `GX.BBS.SingularLinesType`. 0 `sorry`, standard
axioms only.

* `bbsprop:classising` — `colI_v1.tex:531` — partial, unmarked: its Misner clause « any
  neighborhood of the singular lines contains closed time-like curves » (l.541–542, l.1059–1060) is
  proved here **in every singular κ-spacetime, every κ, at every point having a Misner link**
  (`GX.SingularChartStructure.IsSingLinePointVia.exists_closedCurve_of_misner`,
  `GX.SingularChartStructure.HasLineType.exists_closedCurve_of_misner`), so at every point
  `singLine L s` of the line of every Misner `e(𝔢(L))`
  (`GX.GammaLinkCircle.DevData.ctc_near_singLine_of_misner`); « no future and no past » (l.541,
  l.1059) at every point of the line of every Misner model, in every subset of the source of the
  centring translation (`GX.GammaLinkCircle.DevData.futIn_singLine_eq_empty_of_misner`), and in an
  arbitrary `M` for the curves read in the Misner local model
  (`GX.GammaLinkCircle.DevData.comp_futPast_eq_empty_of_misner`). It stays
  partial: « no future, no past » for the curves of `M` of record (DEC-255 (a), read in *some*
  local model) is proved in `GX.BBS.FutPastConverse` (`IsSingLinePointVia.futIn_eq_empty_of_misner`,
  T-bbs-futpast-converse-semisimple, by germ independence), and the other open items of the row (« bounded by
  light-like geodesics », the annulus × ℝ of l.1049–1052) are not here.

> Misner lines: they are space-like, but have no future and no past. Moreover, any neighborhood of
> the singular lines contains closed time-like curves. (l.541–542)
>
> Points in Misner singularities have no future, and no past. Besides, any neighborhood of such a
> point contains closed time-like curves (CTC in short). (l.1059–1060)

## Main declarations

* **Isomorphisms carry closed curves**: `GX.SingularChartStructure.IsIso.isClosedCurve` (every
  `κ`, every `G_κ`-invariant `R`; closedness by composition, non-constancy by injectivity on the
  source).
* **CTCs at a Misner singular-line point of any `M`** (every `κ`):
  `IsSingLinePointVia.exists_closedCurve_of_misner` (a CTC and a CCC of `M` inside every `U ∈ 𝓝 x`:
  CTCVertex's CTC near the vertex of `e(𝔢(L))`, taken inside `φ.target ∩ φ⁻¹(int U)`, pulled
  back by `φ.symm`, an isomorphism by `IsIso.symm`); its line-type form
  `HasLineType.exists_closedCurve_of_misner` (`LinkType.toLine t = .misner` iff `t = .misner`,
  `GX.LinkType.toLine_eq_misner_iff`).
* **At every point of the line of `e(𝔢(L))`**: `GammaLinkCircle.DevData.ctc_near_singLine_of_misner`
  (the centring translation `centrePH κ s`, `isSingLinePointVia_singLine`).
* **No future, no past**: `GammaLinkCircle.DevData.futIn_singLine_eq_empty_of_misner` (every
  Misner `Δ`, every `s`, every `U` in the source of `centrePH (−1) s`; the generalisation of
  FutPastLine's instance `exists_misner_line_futpast` to every Misner circle);
  `GammaLinkCircle.DevData.comp_futPast_eq_empty_of_misner` (in `M`, `κ = −1`: no curve of `M` from or
  to `x` read as a time-like curve of the Misner model by `φ`, for every map `φ` sending `x` to the vertex).
* **Instance**: `GX.exists_misner_line_ctc` (a Misner circle; at every point `singLine L s` of its
  line, `s ≠ 0` not the vertex, every κ: a CTC and a CCC in every neighbourhood, no local future and
  no local past).

## Hypothesis checklist

| BBS | here |
|---|---|
| a singular AdS spacetime (l.1026) | ✓ every singular κ-structure `A : SingularKStructure κ M` (DEC-214), every `κ` for the CTCs; `κ = −1` for « no future, no past » |
| « points in Misner singularities » (l.1059) | ✓ every `x` with a Misner link: `A.IsSingLinePointVia x Δ`, `C.linkType = .misner`, or `A.HasLineType x .misner` (DEC-254: the line type, antipode-independent) |
| « any neighborhood of such a point » (l.1059–1060) | ✓ every `U ∈ 𝓝 x`; the curve lies in `U` |
| « closed time-like curves » (l.1060) | ✓ `IsClosedCurve (KLt κ)` of CTCVertex (DEC-256 (b): non-constant, closed on `[0, 1]`), and the causal `KLe κ` alike |
| « have no future, and no past » (l.1059) | ⚠ in the model `e(𝔢(L))` at every point of the line (the germ reading DEC-256 (a), every subset of the source of the centring translation); in `M` for the curves read in the Misner local model; the curves of record of `M` (DEC-255 (a), some local model) not here, SCOPE (a) |

## SCOPE (disclosed)

* **(a) « No future » in `M`.** A curve of `M` of record (`SingularChartStructure.IsCurve`,
  DEC-255 (a)) is read at a singular-line parameter in *some* local model, not necessarily the
  Misner one `φ` given at `x`. That every local model at `x` reads the same developed relations is
  germ independence (T-bbs-futpast-converse, on T-bbs-vertex-germ-rigidity), so here « no future,
  no past » is proved for the curves `γ` of `M` with `φ ∘ γ` a curve of the model (the « every
  local model » reading of DEC-255 (a) implies it). The structure-level statement is proved in
  `GX.BBS.FutPastConverse` (T-bbs-futpast-converse-semisimple).
* **(b) Not here.** « bounded by light-like geodesics », the annulus × ℝ of l.1049–1052; the
  explanation l.1060–1063 (the bigon glued by `g`, `gx` in the future of `x`) is CTCVertex's
  `hasCTC_of_misner`, not re-proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-! ## 1. Isomorphisms carry closed curves -/

section Iso

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **An isomorphism of singular κ-structures carries closed curves** (every `G_κ`-invariant `R`):
a closed `R`-curve with values in the source is sent to one. -/
theorem SingularChartStructure.IsIso.isClosedCurve {A : SingularKStructure κ M}
    {B : SingularKStructure κ N} {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {γ : ℝ → M} (hγ : A.IsClosedCurve R γ)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ψ.source) : B.IsClosedCurve R (ψ ∘ γ) := by
  obtain ⟨hc, h01, s₁, hs₁, s₂, hs₂, hne⟩ := hγ
  refine ⟨hψ.isCurve hR hc hS, by simp only [Function.comp_apply, h01], s₁, hs₁, s₂, hs₂,
    fun h => hne (ψ.injOn (hS s₁ hs₁) (hS s₂ hs₂) h)⟩

end Iso

/-! ## 2. CTCs at a Misner singular-line point of every singular κ-spacetime -/

section CTC

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]
variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **l.1059–1060 in every singular κ-spacetime** (every `κ`): at a singular-line point `x` whose
link is Misner, every neighbourhood of `x` contains a closed time-like curve, and a closed causal
curve, of `M`. -/
theorem SingularChartStructure.IsSingLinePointVia.exists_closedCurve_of_misner
    {A : SingularKStructure κ M} {x : M} {Δ : C.DevData} (hv : A.IsSingLinePointVia x Δ)
    (h : C.linkType = .misner) {U : Set M} (hU : U ∈ 𝓝 x) :
    (∃ Γ : ℝ → M, A.IsClosedCurve (KLt κ) Γ ∧ ∀ s, Γ s ∈ U) ∧
      ∃ Γ : ℝ → M, A.IsClosedCurve (KLe κ) Γ ∧ ∀ s, Γ s ∈ U := by
  obtain ⟨φ, hx, hO, hφ⟩ := hv
  have hV : φ.target ∩ φ.symm ⁻¹' interior U ∈ 𝓝 (φ x) := by
    refine (φ.isOpen_inter_preimage_symm isOpen_interior).mem_nhds ⟨φ.map_source hx, ?_⟩
    rw [mem_preimage, φ.left_inv hx]
    exact mem_interior_iff_mem_nhds.2 hU
  have tr : ∀ {R : KAmb 2 → KAmb 2 → Prop}, IsKInvariant κ R → ∀ Γ : ℝ → Susp (BiSusp L),
      (Δ.liftedSusp.kSuspStructure κ).IsClosedCurve R Γ →
      (∀ s, Γ s ∈ φ.target ∩ φ.symm ⁻¹' interior U) →
      ∃ Γ' : ℝ → M, A.IsClosedCurve R Γ' ∧ ∀ s, Γ' s ∈ U := fun hR Γ hΓ hΓV =>
    ⟨φ.symm ∘ Γ, hφ.symm.isClosedCurve hR hΓ fun s _ => (hΓV s).1,
      fun s => interior_subset (hΓV s).2⟩
  obtain ⟨Γ, hΓ, hΓV⟩ := Δ.ctc_near_vertex_of_misner h κ hO hV
  obtain ⟨Γ', hΓ', hΓV'⟩ := Δ.ccc_near_vertex_of_misner h κ hO hV
  exact ⟨tr (isKInvariant_klt κ) Γ hΓ hΓV, tr (isKInvariant_kle κ) Γ' hΓ' hΓV'⟩

/-- The Misner line type is the line type of the Misner link only. -/
theorem LinkType.toLine_eq_misner_iff (t : LinkType) : t.toLine = .misner ↔ t = .misner := by
  constructor
  · intro h
    cases t with
    | cuspidal b => cases b <;> cases h
    | _ => first | rfl | cases h
  · rintro rfl; rfl

/-- **l.1059–1060, the line-type form** (DEC-254): at a point of line type Misner, every
neighbourhood contains a CTC and a CCC of `M`. -/
theorem SingularChartStructure.HasLineType.exists_closedCurve_of_misner
    {A : SingularKStructure κ M} {x : M} (hx : A.HasLineType x .misner) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    (∃ Γ : ℝ → M, A.IsClosedCurve (KLt κ) Γ ∧ ∀ s, Γ s ∈ U) ∧
      ∃ Γ : ℝ → M, A.IsClosedCurve (KLe κ) Γ ∧ ∀ s, Γ s ∈ U := by
  obtain ⟨L, _, C, Δ, hv, ht⟩ := hx
  exact hv.exists_closedCurve_of_misner ((LinkType.toLine_eq_misner_iff _).1 ht) hU

/-- **At every point of the line of `e(𝔢(L))`, `L` Misner** (every `κ`): every neighbourhood of
`singLine L s` contains a CTC and a CCC of `e(𝔢(L))`. -/
theorem GammaLinkCircle.DevData.ctc_near_singLine_of_misner (Δ : C.DevData)
    (h : C.linkType = .misner) (κ s : ℝ) {U : Set (Susp (BiSusp L))}
    (hU : haveI : Nonempty L := C.nonempty; U ∈ 𝓝 (singLine L s)) :
    (∃ Γ : ℝ → Susp (BiSusp L),
        (Δ.liftedSusp.kSuspStructure κ).IsClosedCurve (KLt κ) Γ ∧ ∀ s, Γ s ∈ U) ∧
      ∃ Γ : ℝ → Susp (BiSusp L),
        (Δ.liftedSusp.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧ ∀ s, Γ s ∈ U := by
  haveI : Nonempty L := C.nonempty
  exact (Δ.isSingLinePointVia_singLine κ s).exists_closedCurve_of_misner h hU

end CTC

/-! ## 3. No future and no past -/

section NoFut

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **No future, no past at every point of a Misner line** (`κ = −1`, every Misner `Δ`, the germ
reading DEC-256 (a)): in every subset `U` of the source of the centring translation, the local
future and the local past of `singLine L s` are empty. -/
theorem GammaLinkCircle.DevData.futIn_singLine_eq_empty_of_misner (Δ : C.DevData)
    (h : C.linkType = .misner) (s : ℝ) {U : Set (Susp (BiSusp L))}
    (hU : U ⊆ (Δ.centrePH (-1) s).source) :
    haveI : Nonempty L := C.nonempty
    Δ.FutIn (-1) (KLt (-1)) U (singLine L s) = ∅ ∧
      Δ.PastIn (-1) (KLt (-1)) U (singLine L s) = ∅ := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨hF, hP⟩ := (Δ.bbsprop_classising_futpast (C.hasType_iff.2 h)).2.2.2.2.1 rfl
  obtain ⟨h1, h2⟩ := Δ.futIn_subset_centrePH s hU
  rw [hF, suspCone_empty, preimage_empty, inter_empty] at h1
  rw [hP, suspCone_empty, preimage_empty, inter_empty] at h2
  exact ⟨subset_empty_iff.1 h1, subset_empty_iff.1 h2⟩

/-- **No future, no past in `M`, through the Misner local model** (`κ = −1`): for every map
`φ : M → e(𝔢(L))` sending `x` to the vertex of a Misner `e(𝔢(L))` (in particular every local model
`φ` of a singular AdS spacetime `M` at `x`, `IsSingLinePointVia`), no curve `γ` with `φ ∘ γ` a
time-like curve of the model starts or ends at `x`. -/
theorem GammaLinkCircle.DevData.comp_futPast_eq_empty_of_misner (Δ : C.DevData)
    (h : C.linkType = .misner) {M : Type*} {φ : M → Susp (BiSusp L)} {x : M}
    (hO : φ x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    {y : M | ∃ γ : ℝ → M, Δ.IsCurve (-1) (KLt (-1)) (φ ∘ γ) ∧ γ 0 = x ∧ γ 1 = y} = ∅ ∧
      {y : M | ∃ γ : ℝ → M, Δ.IsCurve (-1) (KLt (-1)) (φ ∘ γ) ∧ γ 0 = y ∧ γ 1 = x} = ∅ := by
  obtain ⟨hF, hP⟩ := (Δ.bbsprop_classising_futpast (C.hasType_iff.2 h)).2.2.2.2.1 rfl
  have eF := Δ.chronFuture_vertex hO
  have eP := Δ.chronPast_vertex hO
  rw [hF, suspCone_empty] at eF
  rw [hP, suspCone_empty] at eP
  refine ⟨eq_empty_iff_forall_notMem.2 fun y ⟨γ, hγ, h0, h1⟩ => ?_,
    eq_empty_iff_forall_notMem.2 fun y ⟨γ, hγ, h0, h1⟩ => ?_⟩
  · have : φ y ∈ Δ.chronFuture (-1) (φ x) :=
      ⟨φ ∘ γ, hγ, by simp only [Function.comp_apply, h0], by simp only [Function.comp_apply, h1]⟩
    rw [eF] at this; exact this
  · have : φ y ∈ Δ.chronPast (-1) (φ x) :=
      ⟨φ ∘ γ, hγ, by simp only [Function.comp_apply, h0], by simp only [Function.comp_apply, h1]⟩
    rw [eP] at this; exact this

end NoFut

/-! ## 4. Instance -/

/-- **Instance** (l.1059–1063 at every point of a Misner line): a Misner `(Γ_p, ℓ(p))`-circle,
such that at every point `singLine L s` of the line of `e(𝔢(L))` (`s ≠ 0`: not the vertex), every
`κ`, every neighbourhood contains a CTC and a CCC, and the point has no local future and no local
past in every subset of the source of the centring translation. -/
theorem exists_misner_line_ctc :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ ∀ s : ℝ, haveI : Nonempty L := C.nonempty
        (s ≠ 0 → singLine L s ∉ (Susp.O : Set (Susp (BiSusp L)))) ∧
        (∀ (κ : ℝ), ∀ U ∈ 𝓝 (singLine L s),
          (∃ Γ : ℝ → Susp (BiSusp L),
            (Δ.liftedSusp.kSuspStructure κ).IsClosedCurve (KLt κ) Γ ∧ ∀ s, Γ s ∈ U) ∧
          ∃ Γ : ℝ → Susp (BiSusp L),
            (Δ.liftedSusp.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧ ∀ s, Γ s ∈ U) ∧
        ∀ U ⊆ (Δ.centrePH (-1) s).source,
          Δ.FutIn (-1) (KLt (-1)) U (singLine L s) = ∅ ∧
            Δ.PastIn (-1) (KLt (-1)) U (singLine L s) = ∅ := by
  obtain ⟨L, _, C, Δ, hC, -, -, -⟩ := exists_misner_futpast
  have h : C.linkType = .misner := C.hasType_iff.1 hC
  refine ⟨L, inferInstance, C, Δ, hC, fun s => ?_⟩
  haveI : Nonempty L := C.nonempty
  exact ⟨fun hs => singLine_notMem_O hs, fun κ U hU => Δ.ctc_near_singLine_of_misner h κ s hU,
    fun U hU => Δ.futIn_singLine_eq_empty_of_misner h s hU⟩

end GX
