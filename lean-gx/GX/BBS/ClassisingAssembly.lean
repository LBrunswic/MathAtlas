import GX.BBS.FutPastConverseAll
import GX.BBS.CTCMisnerLine
import GX.BBS.HSClassification

/-!
# BBS § 3.6, `bbsprop:classising`, the causal clauses in an arbitrary singular AdS spacetime: the counts and the clauses by type of the local future and past of a singular-line point, in the neighbourhoods `U_ε = φ⁻¹{r < ε}` of every local model, with the Misner CTCs

Target `T-bbs-classising-assembly` (`roadmap/roadmap.toml`; DEC-213 (widened: definitional
choices, generalisation), DEC-214 (one κ-parametrised construction), DEC-254 (the line type of
record), DEC-255 (the curves of record)), on `T-bbs-futpast-converse`, `T-bbs-futpast-line-points`,
`T-bbs-hs-futpast` and `T-bbs-ctc-misner-line`; route `papers/bbs/NOTES-3+1.md` N25 § 4. Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.531–546 and l.1036–1062. Imports the strict
`GX.BBS.FutPastConverseAll`, `GX.BBS.CTCMisnerLine` and `GX.BBS.HSClassification` only. **0
`sorry`**, standard axioms only.

* `bbsprop:classising` — `colI_v1.tex:531` — partial, unmarked: its causal clauses (l.537–545,
  l.1043–1059) are proved here **in an arbitrary singular AdS spacetime `M`**, at every
  singular-line point `x` and for every local model `φ` at `x` (an isomorphism of an open set of
  `M` onto an open set of `e(𝔢(L))`, `x` sent to the vertex), in the neighbourhoods
  `U_ε = φ.source ∩ φ⁻¹{r < ε}` (open, containing `x`, a basis at `x`), every small `ε`:
  the counts (`GX.SingularChartStructure.chron_count_ball`), the clauses of
  `GX.GammaLinkCircle.DevData.bbsprop_classising_line` one by one, and the Misner CTC clause
  (`GX.SingularChartStructure.bbsprop_classising_ball`; the line-type form
  `GX.SingularChartStructure.HasLineType.bbsprop_classising`). Until now they were stated in the
  local model only. The row stays partial: the vertex half for `M`'s curves of record (scaffold
  `GXScaffold.BBS.InteractionClauseOpen`, T-bbs-vertex-germ-rigidity-general), the link half
  (`GXScaffold.BBS.HSClassification`'s curation, OQ-135, DEC-229), « bounded by light-like
  geodesics » and the annulus × ℝ of l.1049–1052.

> It is easy to see that the local future of $x$ in $e(\Sigma_{x})$, which is locally isometric to
> $M$, is the open domain $e(\HH^+_{x}) \subset e(\Sigma_{x})$. (l.1040–1041)
>
> On the other hand, points in a future BTZ-like singularity, extreme or not, have no future, and
> only one past component. (l.1048–1049)
>
> If $L$ has degree $k \geq 4$, then the local future of a singular point in $e(\mathfrak{e}(L))$
> admits $k/2$ components, hence at least $2$, and the local past as well. (l.1053–1054)
>
> Points in Misner singularities have no future, and no past. Besides, any neighborhood of such a
> point contains closed time-like curves (l.1059–1060)

## Main declarations

* **The neighbourhoods `U_ε`** (§ 1): `GX.SingularChartStructure.ballNbhd_spec` — for a local
  model `φ` at `x`, `U_ε = φ.source ∩ φ⁻¹{r < ε}` is open, contains `x`, is `φ⁻¹`'s image of
  `{r < ε}` once `{r < ε}` lies in the target, and every neighbourhood of `x` contains one.
* **The counts** (§ 2, `κ = −1`): `GX.SingularChartStructure.chron_count_ball` — `I⁺_{U_ε}(x)` has
  `t.futureCount` components, `I⁻_{U_ε}(x)` has `t.pastCount`, `t` the type of `L`. The chain of
  `chron_count_line` with `φ.symm` in place of `centrePH`: `futIn_ball_eq_all` writes
  `I^±_{U_ε}(x) = φ⁻¹(e(ℍ^±) ∩ {r < ε})`, `nonempty_connectedComponents_image_symm`,
  `nonempty_connectedComponents_suspCone_ball_equiv` and `hypPart_count` count it.
* **The clauses** (§ 3): `GX.SingularChartStructure.bbsprop_classising_ball` — the counts, the six
  clauses of `bbsprop_classising_line` for `I^±_{U_ε}(x)`, and the Misner CTC clause (a closed
  time-like and a closed causal curve of `M` in every neighbourhood of `x`), with the basis
  property of the `U_ε`; the same at a point of line type `τ`
  (`HasLineType.bbsprop_classising`, some local model, the clauses read on `τ`).
* **Instances** (§ 4): the vertex of `e(𝔢(L))` through the identity is a singular-line point
  (`GX.GammaLinkCircle.DevData.isSingLinePointVia_vertex`); `GX.exists_timelike_classising_ball` (a time-like `L` at the pole: in
  `e(𝔢(L))` at the vertex, through the identity, `I^±_{U_ε}` connected);
  `GX.exists_misner_classising_ball` (a Misner `L`: `I^±_{U_ε} = ∅` and CTCs in every
  neighbourhood).

## Hypothesis checklist

| BBS | here |
|---|---|
| « $\AdS$ spacetimes » (l.533) | ✓ every singular κ-structure at `κ = −1` (`SingularKStructure (-1) M`, DEC-214) |
| a point of a singular line (l.1040) | ✓ `IsSingLinePointVia x Δ` through any local model `φ`, every `L` (light-like parabolic included); `HasLineType x τ` |
| the type of the line (l.535–545) | ✓ `C.HasType t` (`t.toLine` the line type of record, DEC-254) |
| « local future / past » (l.1040–1042) | ⚠ reading (DEC-213, generalisation): `I^±_U(x)` in `U = U_ε`, `ε ≤ ε₀`, a neighbourhood basis of `x` (`ballNbhd_spec`); the germ, not one fixed `U` |
| « any neighborhood … contains closed time-like curves » (l.543–544, l.1059–1060) | ✓ every `U ∈ 𝓝 x`, a CTC and a closed causal curve of `M` |

## SCOPE (disclosed)

* **(a) The reading of « local future ».** The clauses are proved in the neighbourhoods `U_ε` of a
  local model, `ε ≤ ε₀` with `ε₀` given by the theorem, a basis at `x`; other neighbourhoods are
  not claimed (in a general `U` the local future can have more components).
* **(b) Not here.** The vertex half of `bbsprop:classising` for `M`'s curves of record (scaffold
  `InteractionClauseOpen`), the link half (OQ-135), « bounded by light-like geodesics » (l.1045),
  the annulus × ℝ (l.1049–1052), the occurrence of each type (DEC-229 (c)).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

section Assembly

variable {M : Type*} [TopologicalSpace M]
variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-! ## 1. The neighbourhoods `U_ε` -/

/-- **The neighbourhoods `U_ε` of a local model** (any `κ`): for a local model `φ` at `x` (`x` sent
to the vertex) and `{r < ε₀}` in its target, `U_ε = φ.source ∩ φ⁻¹{r < ε}` is open, contains `x`
for `ε > 0`, is the image of `{r < ε}` under `φ⁻¹` for `ε ≤ ε₀`, and every neighbourhood of `x`
contains some `U_ε`, `0 < ε ≤ ε₀`. -/
theorem SingularChartStructure.ballNbhd_spec {x : M}
    {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hx : x ∈ φ.source) (hO : φ x ∈ (Susp.O : Set (Susp (BiSusp L)))) {ε₀ : ℝ≥0}
    (hε₀ : 0 < ε₀) (hball : Susp.ball ε₀ ⊆ φ.target) :
    (∀ ε : ℝ≥0, IsOpen (φ.source ∩ φ ⁻¹' Susp.ball ε)) ∧
    (∀ ε : ℝ≥0, 0 < ε → x ∈ φ.source ∩ φ ⁻¹' Susp.ball ε) ∧
    (∀ ε : ℝ≥0, ε ≤ ε₀ → φ.source ∩ φ ⁻¹' Susp.ball ε = φ.symm '' Susp.ball ε) ∧
    ∀ N ∈ 𝓝 x, ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ ε₀ ∧ φ.source ∩ φ ⁻¹' Susp.ball ε ⊆ N := by
  refine ⟨fun ε => φ.isOpen_inter_preimage (Susp.isOpen_ball ε),
    fun ε hε => ⟨hx, Susp.O_subset_ball hε hO⟩,
    fun ε hε => (φ.symm_image_eq_source_inter_preimage
      ((Susp.ball_mono hε).trans hball)).symm, fun N hN => ?_⟩
  have hc : ContinuousAt φ.symm (φ x) := φ.continuousAt_symm (φ.map_source hx)
  have hN' : φ.symm ⁻¹' N ∈ 𝓝 (φ x) := hc.preimage_mem_nhds (by rwa [φ.left_inv hx])
  obtain ⟨δ, hδ, hδN⟩ := (Susp.hasBasis_nhds_O hO).mem_iff.1 hN'
  refine ⟨min δ ε₀, lt_min hδ hε₀, min_le_right _ _, fun y ⟨hy, hyb⟩ => ?_⟩
  have := hδN (Susp.ball_mono (min_le_left _ _) hyb)
  rwa [mem_preimage, φ.left_inv hy] at this

/-! ## 2. The counts -/

/-- **The counts in an arbitrary singular AdS spacetime** (`κ = −1`, every `L`, every local model
`φ` at `x`): for every small `ε`, the local future of `x` in `U_ε = φ.source ∩ φ⁻¹{r < ε}` has
`t.futureCount` components, its local past `t.pastCount`, `t` the type of `L`. -/
theorem SingularChartStructure.chron_count_ball {A : SingularKStructure (-1) M} {x : M}
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hx : x ∈ φ.source) (hO : φ x ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ) {t : LinkType} (ht : C.HasType t) :
    ∃ ε₀ > 0, Susp.ball ε₀ ⊆ φ.target ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      Nonempty (ConnectedComponents
          (A.FutIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x) ≃ Fin t.futureCount) ∧
        Nonempty (ConnectedComponents
          (A.PastIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x) ≃ Fin t.pastCount) := by
  haveI : Nonempty L := C.nonempty
  haveI : Nonempty (BiSusp L) := ⟨BiSusp.north L⟩
  obtain ⟨ε₀, hε₀, hball, h⟩ := A.futIn_ball_eq_all hx hO hφ
  refine ⟨ε₀, hε₀, hball, fun ε hε hεε₀ => ?_⟩
  obtain ⟨eF, eP⟩ := h ε hε hεε₀
  obtain ⟨⟨cF⟩, ⟨cP⟩⟩ := Δ.hypPart_count ht
  have hK : ∀ H : Set (Susp (BiSusp L)), H ∩ Susp.ball ε ⊆ φ.target :=
    fun H => inter_subset_right.trans ((Susp.ball_mono hεε₀).trans hball)
  obtain ⟨iF⟩ := nonempty_connectedComponents_image_symm φ (hK (suspCone (Δ.hypPart true)))
  obtain ⟨iP⟩ := nonempty_connectedComponents_image_symm φ (hK (suspCone (Δ.hypPart false)))
  obtain ⟨bF⟩ := nonempty_connectedComponents_suspCone_ball_equiv (Δ.hypPart true) hε
  obtain ⟨bP⟩ := nonempty_connectedComponents_suspCone_ball_equiv (Δ.hypPart false) hε
  rw [eF, eP, ← φ.symm_image_eq_source_inter_preimage (hK _),
    ← φ.symm_image_eq_source_inter_preimage (hK _)]
  exact ⟨⟨iF.trans (bF.trans cF)⟩, ⟨iP.trans (bP.trans cP)⟩⟩

/-! ## 3. The clauses -/

/-- **`bbsprop:classising`, the causal clauses, in an arbitrary singular AdS spacetime**
(`κ = −1`, l.537–545, l.1040–1060): for every local model `φ` at a singular-line point `x`, `L` of
type `t`, and every small `ε`, in `U_ε = φ.source ∩ φ⁻¹{r < ε}` (open, containing `x`) the local
future `F` and past `P` of `x` have `t.futureCount` and `t.pastCount` components and:
* time-like: `F`, `P` connected;
* space-like or light-like of degree `2`: `F`, `P` connected;
* future BTZ-like, extreme or not: `F = ∅`, `P` connected; past ones dually;
* Misner: `F = ∅`, `P = ∅`, and every neighbourhood of `x` contains a closed time-like curve and a
  closed causal curve of `M`;
* degree `k ≥ 4`: `k/2` components each, `F` and `P` not preconnected. -/
theorem SingularChartStructure.bbsprop_classising_ball {A : SingularKStructure (-1) M} {x : M}
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hx : x ∈ φ.source) (hO : φ x ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ) {t : LinkType} (ht : C.HasType t) :
    ∃ ε₀ > 0, Susp.ball ε₀ ⊆ φ.target ∧
      (∀ N ∈ 𝓝 x, ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ ε₀ ∧ φ.source ∩ φ ⁻¹' Susp.ball ε ⊆ N) ∧
      ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      let F := A.FutIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x
      let P := A.PastIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x
      IsOpen (φ.source ∩ φ ⁻¹' Susp.ball ε) ∧ x ∈ φ.source ∩ φ ⁻¹' Susp.ball ε ∧
      Nonempty (ConnectedComponents F ≃ Fin t.futureCount) ∧
      Nonempty (ConnectedComponents P ≃ Fin t.pastCount) ∧
      (t.toLine = .timelike → IsConnected F ∧ IsConnected P) ∧
      (t.toLine = .spacelike 2 ∨ t.toLine = .lightlike 2 → IsConnected F ∧ IsConnected P) ∧
      (t.toLine = .btzFuture ∨ t.toLine = .extremeBTZ true → F = ∅ ∧ IsConnected P) ∧
      (t.toLine = .btzPast ∨ t.toLine = .extremeBTZ false → P = ∅ ∧ IsConnected F) ∧
      (t.toLine = .misner → F = ∅ ∧ P = ∅ ∧ ∀ U ∈ 𝓝 x,
        (∃ Γ : ℝ → M, A.IsClosedCurve (KLt (-1)) Γ ∧ ∀ s, Γ s ∈ U) ∧
          ∃ Γ : ℝ → M, A.IsClosedCurve (KLe (-1)) Γ ∧ ∀ s, Γ s ∈ U) ∧
      (∀ k : ℤ, 4 ≤ k →
        (t.toLine = .spacelike k ∨ t.toLine = .lightlike k ∨ t.toLine = .trivialHolonomy k) →
        Nonempty (ConnectedComponents F ≃ Fin (k / 2).toNat) ∧
        Nonempty (ConnectedComponents P ≃ Fin (k / 2).toNat) ∧
        ¬ IsPreconnected F ∧ ¬ IsPreconnected P) := by
  obtain ⟨ε₀, hε₀, hball, hc⟩ := A.chron_count_ball hx hO hφ ht
  obtain ⟨hOpen, hmem, -, hbasis⟩ := SingularChartStructure.ballNbhd_spec hx hO hε₀ hball
  refine ⟨ε₀, hε₀, hball, hbasis, fun ε hε hεε₀ => ?_⟩
  intro F P
  obtain ⟨hF, hP⟩ := hc ε hε hεε₀
  have hv : A.IsSingLinePointVia x Δ := ⟨φ, hx, hO, hφ⟩
  refine ⟨hOpen ε, hmem ε hε, hF, hP, ?_⟩
  simp only [LinkType.futureCount, LinkType.pastCount] at hF hP
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun k hk h => ?_⟩
  · rw [h] at hF hP
    exact ⟨isConnected_of_equiv_fin_one hF, isConnected_of_equiv_fin_one hP⟩
  · rcases h with h | h <;> rw [h] at hF hP <;>
      exact ⟨isConnected_of_equiv_fin_one hF, isConnected_of_equiv_fin_one hP⟩
  · rcases h with h | h <;> rw [h] at hF hP <;>
      exact ⟨eq_empty_of_equiv_fin_zero hF, isConnected_of_equiv_fin_one hP⟩
  · rcases h with h | h <;> rw [h] at hF hP <;>
      exact ⟨eq_empty_of_equiv_fin_zero hP, isConnected_of_equiv_fin_one hF⟩
  · have hl : C.linkType = .misner :=
      (GammaLinkCircle.hasType_iff.1 ht).trans ((LinkType.toLine_eq_misner_iff t).1 h)
    rw [h] at hF hP
    exact ⟨eq_empty_of_equiv_fin_zero hF, eq_empty_of_equiv_fin_zero hP,
      fun U hU => hv.exists_closedCurve_of_misner hl hU⟩
  · have h2 : 2 ≤ (k / 2).toNat := by omega
    rcases h with h | h | h <;> rw [h] at hF hP <;>
      exact ⟨hF, hP, not_isPreconnected_of_equiv_fin h2 hF, not_isPreconnected_of_equiv_fin h2 hP⟩

/-- **`bbsprop:classising`, the causal clauses at a point of line type `τ`** (`κ = −1`, the line
type of record, DEC-254): at a singular-line point `x` of line type `τ` there is a local model `φ`
at `x` and `ε₀ > 0` such that the `U_ε = φ.source ∩ φ⁻¹{r < ε}`, `0 < ε ≤ ε₀`, are open
neighbourhoods of `x` forming a basis at `x`, in which the local future `F` and past `P` of `x`
satisfy the clauses of `bbsprop_classising_ball` read on `τ`. -/
theorem SingularChartStructure.HasLineType.bbsprop_classising {A : SingularKStructure (-1) M}
    {x : M} {τ : LineType} (hx : A.HasLineType x τ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (φ : OpenPartialHomeomorph M (Susp (BiSusp L))),
      x ∈ φ.source ∧ φ x ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ ∧ C.linkType.toLine = τ ∧
      ∃ ε₀ > 0, Susp.ball ε₀ ⊆ φ.target ∧
      (∀ N ∈ 𝓝 x, ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ ε₀ ∧ φ.source ∩ φ ⁻¹' Susp.ball ε ⊆ N) ∧
      ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
      let F := A.FutIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x
      let P := A.PastIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x
      IsOpen (φ.source ∩ φ ⁻¹' Susp.ball ε) ∧ x ∈ φ.source ∩ φ ⁻¹' Susp.ball ε ∧
      (τ = .timelike → IsConnected F ∧ IsConnected P) ∧
      (τ = .spacelike 2 ∨ τ = .lightlike 2 → IsConnected F ∧ IsConnected P) ∧
      (τ = .btzFuture ∨ τ = .extremeBTZ true → F = ∅ ∧ IsConnected P) ∧
      (τ = .btzPast ∨ τ = .extremeBTZ false → P = ∅ ∧ IsConnected F) ∧
      (τ = .misner → F = ∅ ∧ P = ∅ ∧ ∀ U ∈ 𝓝 x,
        (∃ Γ : ℝ → M, A.IsClosedCurve (KLt (-1)) Γ ∧ ∀ s, Γ s ∈ U) ∧
          ∃ Γ : ℝ → M, A.IsClosedCurve (KLe (-1)) Γ ∧ ∀ s, Γ s ∈ U) ∧
      (∀ k : ℤ, 4 ≤ k → (τ = .spacelike k ∨ τ = .lightlike k ∨ τ = .trivialHolonomy k) →
        Nonempty (ConnectedComponents F ≃ Fin (k / 2).toNat) ∧
        Nonempty (ConnectedComponents P ≃ Fin (k / 2).toNat) ∧
        ¬ IsPreconnected F ∧ ¬ IsPreconnected P) := by
  obtain ⟨L, _, C, Δ, ⟨φ, hxs, hO, hφ⟩, rfl⟩ := hx
  obtain ⟨ε₀, hε₀, hball, hbasis, h⟩ := A.bbsprop_classising_ball hxs hO hφ C.hasType_linkType
  refine ⟨L, inferInstance, C, Δ, φ, hxs, hO, hφ, rfl, ε₀, hε₀, hball, hbasis,
    fun ε hε hεε₀ => ?_⟩
  obtain ⟨h1, h2, -, -, h3⟩ := h ε hε hεε₀
  exact ⟨h1, h2, h3⟩

end Assembly

/-! ## 4. Instances -/

section Instances

/-- The vertex `Susp.mk (BiSusp.mk σ 0, 0)` of `e(𝔢(L))`, read through the identity, is a
singular-line point via `Δ` of the model structure, every `κ`. -/
theorem GammaLinkCircle.DevData.isSingLinePointVia_vertex {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (κ : ℝ) {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia x₀ Δ :=
  ⟨OpenPartialHomeomorph.refl _, trivial, hx₀, (Δ.liftedSusp.kSuspStructure κ).isIso_refl⟩

/-- **Instance: a time-like singular line** (an elliptic `L` at the pole, `κ = −1`): in the model
`e(𝔢(L))`, a singular κ-spacetime, at the vertex `x₀` read through the identity, the local future
and past of `x₀` in `U_ε = {r < ε}` are nonempty and connected for every small `ε`, each with one
component. -/
theorem exists_timelike_classising_ball :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (a : ℝ),
      C.HasType (.timelike true a) ∧ ∃ x₀ : Susp (BiSusp L),
        (Δ.liftedSusp.kSuspStructure (-1)).IsSingLinePointVia x₀ Δ ∧
        ∃ ε₀ > 0, ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
          IsConnected ((Δ.liftedSusp.kSuspStructure (-1)).FutIn (KLt (-1)) (Susp.ball ε) x₀) ∧
          IsConnected ((Δ.liftedSusp.kSuspStructure (-1)).PastIn (KLt (-1)) (Susp.ball ε) x₀) := by
  obtain ⟨L, _, C, Δ, a, ht, -, -⟩ := exists_timelike_line_futpast
  refine ⟨L, inferInstance, C, Δ, a, ht, ?_⟩
  obtain ⟨σ⟩ := C.nonempty
  set x₀ : Susp (BiSusp L) := Susp.mk (BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩, 0)
  have hx₀ : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  refine ⟨x₀, Δ.isSingLinePointVia_vertex (-1) hx₀, ?_⟩
  obtain ⟨ε₀, hε₀, -, -, h⟩ := (Δ.liftedSusp.kSuspStructure (-1)).bbsprop_classising_ball
    (φ := OpenPartialHomeomorph.refl _) trivial hx₀
    (Δ.liftedSusp.kSuspStructure (-1)).isIso_refl ht
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨-, -, -, -, h1, -⟩ := h ε hε hεε₀
  have e : (OpenPartialHomeomorph.refl (Susp (BiSusp L))).source ∩
      (OpenPartialHomeomorph.refl (Susp (BiSusp L))) ⁻¹' Susp.ball ε = Susp.ball ε := by
    simp
  rw [e] at h1
  exact h1 rfl

/-- **Instance: a Misner singular line** (`κ = −1`): in the model `e(𝔢(L))` at the vertex `x₀`,
read through the identity, the local future and past of `x₀` in `U_ε = {r < ε}` are empty for
every small `ε`, and every neighbourhood of `x₀` contains a closed time-like curve and a closed
causal curve. -/
theorem exists_misner_classising_ball :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ ∃ x₀ : Susp (BiSusp L),
        (Δ.liftedSusp.kSuspStructure (-1)).IsSingLinePointVia x₀ Δ ∧
        (∃ ε₀ > 0, ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
          (Δ.liftedSusp.kSuspStructure (-1)).FutIn (KLt (-1)) (Susp.ball ε) x₀ = ∅ ∧
          (Δ.liftedSusp.kSuspStructure (-1)).PastIn (KLt (-1)) (Susp.ball ε) x₀ = ∅) ∧
        ∀ U ∈ 𝓝 x₀,
          ∃ Γ : ℝ → Susp (BiSusp L),
            (Δ.liftedSusp.kSuspStructure (-1)).IsClosedCurve (KLt (-1)) Γ ∧ ∀ s, Γ s ∈ U := by
  obtain ⟨L, _, C, Δ, ht, -⟩ := exists_misner_line_futpast
  refine ⟨L, inferInstance, C, Δ, ht, ?_⟩
  obtain ⟨σ⟩ := C.nonempty
  set x₀ : Susp (BiSusp L) := Susp.mk (BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩, 0)
  have hx₀ : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  refine ⟨x₀, Δ.isSingLinePointVia_vertex (-1) hx₀, ?_⟩
  obtain ⟨ε₀, hε₀, -, -, h⟩ := (Δ.liftedSusp.kSuspStructure (-1)).bbsprop_classising_ball
    (φ := OpenPartialHomeomorph.refl _) trivial hx₀
    (Δ.liftedSusp.kSuspStructure (-1)).isIso_refl ht
  have e : ∀ ε : ℝ≥0, (OpenPartialHomeomorph.refl (Susp (BiSusp L))).source ∩
      (OpenPartialHomeomorph.refl (Susp (BiSusp L))) ⁻¹' Susp.ball ε = Susp.ball ε := fun ε => by
    simp
  obtain ⟨-, -, -, -, -, -, -, -, h5, -⟩ := h ε₀ hε₀ le_rfl
  refine ⟨⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩, fun U hU => ((h5 rfl).2.2 U hU).1⟩
  obtain ⟨-, -, -, -, -, -, -, -, h5', -⟩ := h ε hε hεε₀
  rw [e] at h5'
  exact ⟨(h5' rfl).1, (h5' rfl).2.1⟩

end Instances

end GX
