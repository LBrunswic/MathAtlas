import GX.BBS.HSPosposBothCausal
import GX.BBS.HSPosposBothComplete
import GX.BBS.HSPosposBothRegions
import GX.BBS.HSApexDegreeZero
import GX.BBS.HSLinkRemarks
import GX.BBS.HSPhotonSingular
import GX.BBS.HolonomyBridge

/-!
# The pospos surgery in both de Sitter components, completed: causality, regions, singular types and positivity on one surface

Research target `T-bbs-pospos-both-assembly` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N61
§ 7), for the necessity claim of `bbsrem:pospos` (`papers/bbs/legacy/labeled/colI_v1.tex`
l.2160–2171). **No label is marked**: this file proves facts on DEC-297's surface completed at its
four apices, `S̄₂` (`GX.PosposBothComplete.Sbar`); the counterexample to `bbsprop:hyphyp`, that
every leaf of `𝓕₂` joins the two boundary components, and the closed leaves of the positive way are
not here. 0 `sorry`, standard axioms only.

> In Proposition~\ref{pro.hyphyp} the positivity hypothesis is necessary. [...] But if the surgery
> is performed in the negative way, with a sufficiently big parabolic element, the closed leaves of
> $\cF_{2}$ in $T$ are destroyed, and every leaf of the new foliation $\cF_{2}$ in the new singular
> surface joins the two boundary components of the de Sitter region, which is therefore causal.
> (l.2162, l.2169–2171)

## Main declarations (namespace `GX.PosposBothAssembly`)

* **Headline** `pospos_both_assembly` (every `ζ > 0`, every `λ ≠ 0`): one link `C` of `P_λ`, **one**
  cut chart `D` and **one** `Ψ` with `Assembled D hζ λ Ψ`, a structure whose fields all speak of the
  same `Sbar D hζ` and `Ψ`: compact connected Hausdorff singular HS-surface, four singular points,
  all photons; `isCausal_iff`: causal iff `λ < −tanh(ζ/4)`; `dsRegions_eq`: the de Sitter regions
  are `Ψ '' D′_I` and `Ψ '' D′_J`, distinct; `hypRegions_eq`: one hyperbolic region of each sign,
  not empty, homeomorphic to `Circle × ℝ`; `not_isBTZLike`; `isPositiveGlue_iff`: positive in the
  convention of record iff `0 < λ`; `isPositive_iff`: in the library's iff `λ < 0`. `assembled`: the
  same for **every** `D` and `Ψ` as in `IsFullIso`, once the link `C` has the type that `λ`
  prescribes.
* **General**: `IsRegIso` (an HS-isomorphism of all of `A` onto `B` minus its singular set), with
  `IsRegIso.regPiece_eq`, `IsRegIso.ccc_iff` (a closed causal curve of `B` is `Ψ ∘ γ₀`);
  `not_isBTZLike`; `positive_iff_of_lightlike`.
* **Beyond the headline: DEC-314 (a)**, `IsAdjacentAlong`, `adjacent_spec`, `Assembled.adjacent`:
  each de Sitter region is adjacent to the hyperbolic region of each sign along a component of the
  photon part homeomorphic to `Circle`, contained in both closures, with one singular point; proved
  without the classification of compact 1-manifolds (`circle_of_arc`). The connectedness of `S̄₂`
  (`connectedSpace_Sbar`, the field `Assembled.connectedSpace`) uses these circles.
* **Instance** `both_assembly_one_instance`: `ζ = 1`, `λ = −1`, and `λ = 1` for contrast.

## Hypothesis checklist

| roadmap (T-bbs-pospos-both-assembly) / DEC-297, DEC-250 | here |
|---|---|
| `λ ≠ 0`, `ζ > 0` | ✓ carried |
| one `S̄₂` for all clauses | ✓ one `D` and one `Ψ`, the arguments of `Assembled` |
| compact, singular HS-surface | ✓ `compactSpace`, `t2Space`, `isSingularHSSurface` |
| « closed […] connected » (l.1862, for the whole section of `bbsprop:hyphyp`) | ✓ `connectedSpace`, a field of `Assembled` |
| causal iff `λ < −tanh(ζ/4)`, both clauses of `bbsdef:Hcausal` | ✓ `isCausal_iff`: degree `2` at the four apices, proved; the closed causal curves are those of `S₂`, the library's causal curves staying off `𝒮` by definition (SCOPE (c)) |
| de Sitter regions the images of `DI`, `DJ` | ✓ `dsRegions_eq`, `ds_ne` |
| one hyperbolic region of each sign, `≃ₜ Circle × ℝ` | ✓ `hypRegions_eq` |
| no singular point `IsBTZLike` | ✓ `not_isBTZLike`: every link at `p̄`, and every local model at either apex |
| `IsPositiveGlue` iff `0 < λ` | ✓ `isPositiveGlue_iff` |
| instance `ζ = 1`, `λ = −1` | ✓ `both_assembly_one_instance` |

## SCOPE (disclosed)

* **(a) The convention of positivity.** `IsPositiveGlue` is the one of record (DEC-250 (b), DEC-232:
  holonomy = gluing map). The library's `IsPositive` reads the inverse holonomy and is the opposite
  at these light-like points, whence the two clauses. The printed text does not settle the choice.
  `L` is the quotient by `δᵏ g` (l.896, for space-like circles) and is positive when `g x ≥ x`
  (l.915; l.919–921 for light-like ones): read with `g` in the holonomy of a lifted developing pair,
  this is `IsPositive`. The light-like surgery of l.1445–1447 is positive iff the gluing map sends
  `L⁺` into its causal past (in Lean, `GX.PhotonCut.cut_every`), which supports the convention of record (DEC-232). So does the
  tachyon surgery, by reading: the `γ` of l.1303–1305 glues the future copy into the past copy, so
  « `γ` is the inverse of the holonomy » says that the holonomy is the gluing map of l.1286–1293. In
  Lean, under that rule, the criterion of l.1307–1309 for a future-oriented ray holds for
  `IsPositiveGlue` (`GX.GammaLinkCircle.IsCutGlueLink.bbsrem_cuttachyon2`) and fails for `IsPositive`
  (`GX.not_cuttachyon2_future_printed`); for the clause of l.1309–1310 (past-oriented ray) it is the
  opposite (`GX.not_cuttachyon2_past_printed`). For `λ < −tanh(ζ/4)`, `S̄₂`
  is causal, is not positive in the convention of record, and is positive in the other. So the
  hypotheses « positive, causal » of `bbsprop:hyphyp` (l.2058) hold of it in one convention and not
  in the other: were its conclusion shown to fail on `S̄₂`, which is not done here, `S̄₂` would show
  that positivity is necessary in the first, and that the proposition is false as printed in the
  second.
* **(b) The sign.** Which sign of `λ` is the printed « negative way » (l.2169) is not decided.
* **(c) The apices.** `ℍ²±(Σ)`, `dS²(Σ)` admit singular points (through the point of a link), so the
  regions of `S̄₂` are those of `S₂` because the four apices are light-like (`sing_subset`). That a
  causal curve stays off the singular set is part of the library's definition of a causal curve
  (`GX.SingularHSStructure.IsFutureCausalCurve`; `GX.BBS.HSCausal` SCOPE (a)), a reading and not a
  fact proved here. The apices, being photons, are also outside the de Sitter region, where
  l.1068–1069 puts the closed causal curves.
* **(d) The cut chart.** `S̄₂` depends on `D`; two cut charts are not compared.
* **(e) Not here.** The statement of record of the counterexample (T-bbs-pospos-counterexample): «
  completion `H̄` », « not homeomorphic to the disk », that the annulus is not a disk.
* **(f) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`OnePoint.equivOfIsEmbeddingOfRangeEq`, `AddCircle.openPartialHomeomorphCoe`,
`isPreconnected_iff_subset_of_disjoint`; builds on the strict `GX.BBS.HSPosposBothCausal`,
`GX.BBS.HSPosposBothComplete`, `GX.BBS.HSPosposBothRegions`, `GX.BBS.HSApexDegreeZero`
(`IsApexLink.linkType_eq`), `GX.BBS.HSPhotonSingular`, `GX.BBS.HolonomyBridge`,
`GX.BBS.PositiveEvery`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

namespace PosposBothAssembly

/-! ## 1. A regular surface onto the regular part of a singular one -/

section General

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : SingularHSStructure M} {B : SingularHSStructure N}

/-- **`Ψ` is an HS-isomorphism of all of `A` onto `B` minus its singular set.** -/
structure IsRegIso (A : SingularHSStructure M) (B : SingularHSStructure N)
    (Ψ : OpenPartialHomeomorph M N) : Prop where
  source_eq : Ψ.source = univ
  target_eq : Ψ.target = B.singᶜ
  isIso : A.IsIso B Ψ

namespace IsRegIso

variable {Ψ : OpenPartialHomeomorph M N} (H : IsRegIso A B Ψ)
include H

theorem mem_source (x : M) : x ∈ Ψ.source := by rw [H.source_eq]; trivial

theorem isOpenEmbedding : IsOpenEmbedding Ψ := Ψ.to_isOpenEmbedding H.source_eq

theorem injective : Function.Injective Ψ := H.isOpenEmbedding.injective

theorem range_eq : range Ψ = B.singᶜ := by
  rw [← image_univ, ← H.source_eq, Ψ.image_source_eq_target, H.target_eq]

/-- **The regular pieces of `B` are the images of those of `A`.** -/
theorem regPiece_eq (P : HSPiece) : B.regPiece P = Ψ '' A.regPiece P := by
  have hE : A.toChart.IsIsoEmbedding B.toChart Ψ := ⟨Ψ, H.source_eq, rfl, H.isIso⟩
  ext y
  constructor
  · intro hy
    have hy' : y ∈ range Ψ := by rw [H.range_eq]; exact B.regPiece_subset_compl_sing P hy
    obtain ⟨x, rfl⟩ := hy'
    exact ⟨x, (PosposBothRegions.mem_regPiece_iff_of_embedding hE x P).1 hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact (PosposBothRegions.mem_regPiece_iff_of_embedding hE x P).2 hx

/-- **The closed causal curves of `B` are the images of those of `A`**: by definition
(`GX.SingularHSStructure.IsFutureCausalCurve`, SCOPE (c)) a causal curve of `B` stays in the charts
of `B`, so off its singular set. -/
theorem ccc_iff {γ : ℝ → N} :
    B.IsClosedCausalCurve γ ↔ ∃ γ₀ : ℝ → M, γ = Ψ ∘ γ₀ ∧ A.IsClosedCausalCurve γ₀ := by
  constructor
  · intro hγ
    have ht : ∀ s, γ s ∈ Ψ.target := fun s => by rw [H.target_eq]; exact hγ.1.notMem_sing s
    exact ⟨Ψ.symm ∘ γ, funext fun s => (Ψ.right_inv (ht s)).symm,
      PosposCausal.isClosedCausalCurve_symm_comp H.isIso H.source_eq hγ ht⟩
  · rintro ⟨γ₀, rfl, h⟩
    exact PosposSurvival.isClosedCausalCurve_comp_of_isIso H.isIso H.source_eq h

theorem hasCCC_iff : B.HasCCC ↔ A.HasCCC :=
  ⟨fun ⟨_, h⟩ => let ⟨γ₀, _, h₀⟩ := H.ccc_iff.1 h; ⟨γ₀, h₀⟩,
    fun ⟨_, h⟩ => ⟨_, H.ccc_iff.2 ⟨_, rfl, h⟩⟩⟩

end IsRegIso

/-- A structure whose singular points are all photons has no singular point in `ℍ²±` or `dS²`. -/
theorem singPiece_eq_empty (hph : ∀ x ∈ B.sing, x ∈ B.photonPart) {P : HSPiece}
    (hP : P = .hypPlus ∨ P = .hypMinus ∨ P = .deSitter) : B.singPiece P = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  refine hph x (B.singPiece_subset_sing P hx) ?_
  rcases hP with rfl | rfl | rfl
  · exact Or.inl (Or.inl (Or.inr hx))
  · exact Or.inl (Or.inr (Or.inr hx))
  · exact Or.inr (Or.inr hx)

/-- **Not BTZ-like, in any local model**: if the singular point `x` has *one* link at `p̄` of type
`.lightlike b c k`, then every link at `p̄` of `x` has that type, and for *every* HS-isomorphism of
a neighbourhood of `x` onto an open set of a suspension `𝔢(L)`, which sends `x` to either apex, the
type of `L` is not BTZ-like. -/
theorem not_isBTZLike {x : N} (hx : x ∈ B.sing) {L₀ : Type} [TopologicalSpace L₀]
    {C₀ : GammaLinkCircle L₀} (h₀ : B.IsApexLink x C₀) {b c : Bool} {k : ℤ}
    (hT : C₀.HasType (.lightlike b c k)) :
    ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      (B.IsApexLink x C → C.linkType = .lightlike b c k ∧ ¬ C.linkType.IsBTZLike) ∧
      ∀ (Δ : C.DevData) (φ : OpenPartialHomeomorph N (BiSusp L)), x ∈ φ.source →
        B.IsIso Δ.suspStructure φ → ¬ C.linkType.IsBTZLike := by
  have key : ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), B.IsApexLink x C →
      C.linkType = .lightlike b c k := fun L _ C h => by
    rw [h₀.linkType_eq h]; exact GammaLinkCircle.hasType_iff.1 hT
  intro L _ C
  refine ⟨fun h => ⟨key L _ C h, by rw [key L _ C h]; exact id⟩, fun Δ φ hxφ hφ => ?_⟩
  haveI := C.nonempty
  rcases (hφ.1 x hxφ).2 hx with h | h
  · rw [key L _ C ⟨Δ, φ, hxφ, hφ, h⟩]; exact id
  · have hs := key L _ C.antipode
      (SingularHSStructure.isApexLink_antipode_of_south Δ hxφ hφ (BiSusp.eq_south_of_ht h))
    rw [GammaLinkCircle.linkType_antipode] at hs
    intro hbtz
    revert hs hbtz
    rcases C.linkType with _ | _ | _ | _ | (_ | _) | (_ | _) | _ | _ | _ <;>
      simp [LinkType.antipode, LinkType.IsBTZLike]

end General

/-! ## 2. The positivity of a light-like circle of degree `2`, in both conventions -/

section Positivity

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **A light-like circle**: `IsPositiveGlue` (DEC-250 (b)) iff its type has the library's negative
sign, `IsPositive` (the library's) iff its type has the library's positive sign. -/
theorem positive_iff_of_lightlike {b c : Bool} {k : ℤ} (hT : C.HasType (.lightlike b c k)) :
    (C.IsPositiveGlue ↔ c = false) ∧ (C.IsPositive ↔ c = true) := by
  cases c
  · have h := hT.isLightlikeNegative
    exact ⟨iff_of_true h.isPositiveGlue rfl, iff_of_false
      (fun hp => by
        obtain ⟨hq, θ, hθ, E, D, f, k, g, hL, hk, hg, hpar, hfg, -⟩ := id h
        exact (GammaLinkCircle.isPositiveGlue_iff_not_isPositive_of_null hq hθ hL hk hg hpar
          hfg).1 h.isPositiveGlue hp) Bool.false_ne_true⟩
  · have h := hT.isLightlikePositive
    exact ⟨iff_of_false h.not_isPositiveGlue (by decide), iff_of_true h.isPositive rfl⟩

end Positivity

/-! ## 3. The completed double `S̄₂` -/

section Completed

open PosposGlue PosposCausal PosposBoth PosposBothComplete PosposComplete

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU}
  {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ} {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)}

/-- `C.antipode` has the antipodal type: the side is exchanged, the sign and the degree kept. -/
theorem hasType_antipode {b c : Bool} {k : ℤ} (hT : C.HasType (.lightlike b c k)) :
    C.antipode.HasType (.lightlike (!b) c k) := hT.antipode

/-- **Every apex has a link at `p̄` of type `.lightlike _ c k`**, `c` and `k` those of the type of
`C`. -/
theorem exists_apexLink {b c : Bool} {k : ℤ} (hT : C.HasType (.lightlike b c k))
    {x : SbarSpace D hζ} (hx : x ∈ (Sbar D hζ).sing) : ∃ (C' : GammaLinkCircle L) (b' : Bool),
      (Sbar D hζ).IsApexLink x C' ∧ C'.HasType (.lightlike b' c k) := by
  obtain ⟨h1, h2, h3, h4⟩ := isApexLink_apices D hζ
  rw [Sbar_sing] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨C, b, h1, hT⟩
  · exact ⟨_, _, h3, hasType_antipode hT⟩
  · exact ⟨C, b, h2, hT⟩
  · exact ⟨_, _, h4, hasType_antipode hT⟩

/-- **The four apices are photons**: every link at `p̄` of theirs is at a light-like point
(`mem_photonPart_iff_minkQ`), so none of them is in `ℍ²±(S̄₂)` or `dS²(S̄₂)`, whose definitions
admit singular points. -/
theorem sing_subset_photonPart {b c : Bool} {k : ℤ} (hT : C.HasType (.lightlike b c k)) :
    (Sbar D hζ).sing ⊆ (Sbar D hζ).photonPart := fun x hx => by
  obtain ⟨C', b', hL, hT'⟩ := exists_apexLink hT hx
  refine hL.mem_photonPart_iff_minkQ.2 ?_
  cases c
  · exact hT'.isLightlikeNegative.1
  · exact hT'.isLightlikePositive.1

/-- **`S̄₂` is causal iff `λ < −tanh(ζ/4)`.** Degree clause: the four links have degree `2`. Curve
clause: the library's causal curves stay off the singular set by definition (SCOPE (c)), so a closed
one is `Ψ ∘ γ₀`. -/
theorem isCausal_iff (H : IsRegIso (S₂ hζ l) (Sbar D hζ) Ψ) (hdeg : ¬ C.linkType.IsHighDegree) :
    (Sbar D hζ).IsCausal ↔ l < -Real.tanh (ζ / 4) := by
  rw [← PosposBothCausal.both_isCausal_iff hζ l]
  refine ⟨fun h => ⟨fun x hx => ?_, fun hc => h.2 (H.hasCCC_iff.2 hc)⟩,
    fun h => ⟨noHighDegree_Sbar D hζ hdeg, fun hc => h.2 (H.hasCCC_iff.1 hc)⟩⟩
  rw [S₂_sing] at hx
  exact hx.elim

/-- **The de Sitter part of `S̄₂`** is the image of that of `S₂`. -/
theorem dsPart_eq (H : IsRegIso (S₂ hζ l) (Sbar D hζ) Ψ)
    (hph : (Sbar D hζ).sing ⊆ (Sbar D hζ).photonPart) :
    (Sbar D hζ).dsPart = Ψ '' DI hζ l ∪ Ψ '' DJ hζ l := by
  rw [SingularHSStructure.dsPart, singPiece_eq_empty hph (Or.inr (Or.inr rfl)), union_empty,
    ← SingularHSStructure.regPiece_deSitter, H.regPiece_eq, ← PosposBothRegions.dsPart_eq_regPiece,
    PosposBothRegions.dsPart_eq, image_union]

/-- **The de Sitter regions of `S̄₂`** are the images of `D′_I` and `D′_J`, distinct. -/
theorem dsRegions_eq (H : IsRegIso (S₂ hζ l) (Sbar D hζ) Ψ)
    (hph : (Sbar D hζ).sing ⊆ (Sbar D hζ).photonPart) :
    (Sbar D hζ).dsRegions = {Ψ '' DI hζ l, Ψ '' DJ hζ l} ∧ Ψ '' DI hζ l ≠ Ψ '' DJ hζ l :=
  PosposBothRegions.dsRegions_of_dsPart_eq (dsPart_eq H hph)
    (H.isOpenEmbedding.isOpenMap _ (isOpen_DI hζ l))
    (H.isOpenEmbedding.isOpenMap _ (isOpen_DJ hζ l))
    ((disjoint_image_iff H.injective).2 (disjoint_DI_DJ hζ l))
    ((PosposBothRegions.isConnected_DI hζ l).image _ H.isOpenEmbedding.continuous.continuousOn)
    ((PosposBothRegions.isConnected_DJ hζ l).image _ H.isOpenEmbedding.continuous.continuousOn)

/-- **The hyperbolic part of each sign of `S̄₂`** is the image of that of `S₂`. -/
theorem hypPart_eq (H : IsRegIso (S₂ hζ l) (Sbar D hζ) Ψ)
    (hph : (Sbar D hζ).sing ⊆ (Sbar D hζ).photonPart) (b : Bool) :
    (Sbar D hζ).hypPart b = Ψ '' (S₂ hζ l).hypPart b := by
  rw [SingularHSStructure.hypPart, singPiece_eq_empty hph (by cases b <;> simp [hypPiece]),
    union_empty, H.regPiece_eq, ← PosposBothRegions.hypPart_eq_regPiece]

/-- **The photon part of `S̄₂`** is the image of that of `S₂` and the four apices. -/
theorem photonPart_eq (H : IsRegIso (S₂ hζ l) (Sbar D hζ) Ψ)
    (hph : (Sbar D hζ).sing ⊆ (Sbar D hζ).photonPart) :
    (Sbar D hζ).photonPart = Ψ '' (S₂ hζ l).photonPart ∪ (Sbar D hζ).sing := by
  ext z
  by_cases hz : z ∈ (Sbar D hζ).sing
  · exact iff_of_true (hph hz) (Or.inr hz)
  · obtain ⟨x, rfl⟩ : z ∈ range Ψ := by rw [H.range_eq]; exact hz
    have hD : (Sbar D hζ).dsPart = Ψ '' (S₂ hζ l).dsPart := by
      rw [dsPart_eq H hph, PosposBothRegions.dsPart_eq, image_union]
    simp only [SingularHSStructure.photonPart, hypPart_eq H hph, hD, mem_union, mem_compl_iff,
      hz, or_false, H.injective.mem_set_image]

/-- **One hyperbolic region of each sign**, homeomorphic to `Circle × ℝ`. -/
theorem hypRegions_eq (H : IsRegIso (S₂ hζ l) (Sbar D hζ) Ψ)
    (hph : (Sbar D hζ).sing ⊆ (Sbar D hζ).photonPart) (b : Bool) :
    (Sbar D hζ).hypRegions b = {(Sbar D hζ).hypPart b} ∧ ((Sbar D hζ).hypPart b).Nonempty ∧
      Nonempty ((Sbar D hζ).hypPart b ≃ₜ Circle × ℝ) := by
  have hc : IsConnected ((Sbar D hζ).hypPart b) := by
    rw [hypPart_eq H hph, PosposBothRegions.hypPart_eq]
    exact (PosposBothRegions.isConnected_Hb hζ l b).image _
      H.isOpenEmbedding.continuous.continuousOn
  refine ⟨?_, hc.nonempty, ?_⟩
  · ext U
    simp only [SingularHSStructure.hypRegions, mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hc.isPreconnected.connectedComponentIn hx
    · rintro rfl
      obtain ⟨x, hx⟩ := hc.nonempty
      exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩
  · rw [hypPart_eq H hph, PosposBothRegions.hypPart_eq]
    exact ⟨(H.isOpenEmbedding.isEmbedding.homeomorphImage _).symm.trans
      (PosposBothRegions.HbAnnulus hζ l b)⟩

/-- **The positivity of `S̄₂`**, in both conventions, read on the sign `c` of the type of `C`. -/
theorem isPositive_iff_sign {b c : Bool} {k : ℤ} (hT : C.HasType (.lightlike b c k)) :
    ((Sbar D hζ).IsPositiveGlue ↔ c = false) ∧ ((Sbar D hζ).IsPositive ↔ c = true) := by
  have hx : x₁ D hζ ∈ (Sbar D hζ).sing := by rw [Sbar_sing]; exact Or.inl rfl
  have h1 := (isApexLink_apices D hζ).1
  refine ⟨⟨fun h => ?_, fun hc x hx => ?_⟩, fun h => ?_, fun hc x hx => ?_⟩
  · exact (positive_iff_of_lightlike hT).1.1 (h.isPositiveGlueEvery _ hx _ _ _ h1)
  · obtain ⟨C', b', hL, hT'⟩ := exists_apexLink hT hx
    exact ⟨L, inferInstance, C', hL, (positive_iff_of_lightlike hT').1.2 hc⟩
  · exact (positive_iff_of_lightlike hT).2.1 (h.isPositiveEvery _ hx _ _ _ h1)
  · obtain ⟨C', b', hL, hT'⟩ := exists_apexLink hT hx
    exact ⟨L, inferInstance, C', hL, (positive_iff_of_lightlike hT').2.2 hc⟩

end Completed

/-! ## 4. The circles of photons (DEC-314 (a)), and the connectedness of `S̄₂` -/

section Local

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- The points read in `S`: the regular ones by a chart, the singular ones by a link at `p̄`. -/
def readIn (A : SingularHSStructure M) (S : Set (HS 2)) : Set M :=
  {x | (∃ e ∈ A.atlas, x ∈ e.source ∧ e x ∈ S) ∨
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧ C.pt ∈ S}

/-- `GX.GammaLinkCircle.DevData.exists_ht_lt_region` for an invariant open set `S`: near `p̄` the
regular points of `𝔢(L)` are read in `S`. -/
theorem exists_ht_lt {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    {S : Set (HS 2)} (hS : IsOpen S) (hinv : ∀ (g : Causal.Flat.lorentz 2) σ, g • σ ∈ S ↔ σ ∈ S)
    (hp : C.pt ∈ S) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ ∀ q : BiSusp L, BiSusp.ht q < δ → q ∉ BiSusp.poles L →
      ∀ e ∈ Δ.suspAtlas, q ∈ e.source → e q ∈ S := by
  have hT : Tendsto (fun z : ℝ × ℝ => arcPt C.pt (Δ.vlift z.2) z.1)
      (𝓝 (0 : ℝ) ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 C.pt) :=
    tendsto_arcPt_of_bounded (S := Prod.snd) (T := Prod.fst) Δ.continuous_vlift
      Δ.tpMk_vlift_ne ((eventually_principal.2 fun _ h => h).prod_inr _) tendsto_fst
  have h1 := eventually_prod_principal_iff.1 (hT (hS.mem_nhds hp))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (ε / 2) (Real.pi / 2), lt_min (by linarith) (by linarith [Real.pi_pos]),
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), fun q hq hqp e he hqe => ?_⟩
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective q
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  have h0 := BiSusp.notMem_poles_iff.1 hqp
  rw [BiSusp.ht_mk] at h0 hq
  have hE : Δ.E (Int.fract s) = Δ.E s := by
    rw [← Δ.periodic.add_int (Int.fract s) ⌊s⌋, Int.fract_add_floor]
  rw [← hE] at hqe ⊢
  obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he
    (ŝ := fun _ => Int.fract s) continuous_const (τ := fun _ => t) h0.1 h0.2 hqe
  rw [hg.self_of_nhds, hinv]
  refine hball ?_ (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
  linarith [min_le_left (ε / 2) (Real.pi / 2)]

/-- **`readIn A S` is open** when `S` is open and invariant. -/
theorem isOpen_readIn {S : Set (HS 2)} (hS : IsOpen S)
    (hinv : ∀ (g : Causal.Flat.lorentz 2) σ, g • σ ∈ S ↔ σ ∈ S) : IsOpen (readIn A S) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x (⟨e, he, hx, hd⟩ | ⟨L, _, C, ⟨Δ, φ, hxφ, hφ, h0⟩, hp⟩)
  · exact ⟨e.source ∩ e ⁻¹' S, fun y hy => Or.inl ⟨e, he, hy.1, hy.2⟩,
      e.isOpen_inter_preimage hS, hx, hd⟩
  haveI := C.nonempty
  obtain ⟨δ, hδ, hδπ, hreg⟩ := exists_ht_lt Δ hS hinv hp
  refine ⟨φ.source ∩ φ ⁻¹' {q | BiSusp.ht q < δ}, fun y hy => ?_,
    φ.isOpen_inter_preimage (isOpen_lt BiSusp.continuous_ht continuous_const),
    ⟨hxφ, show BiSusp.ht (φ x) < δ by rw [h0]; exact hδ⟩⟩
  by_cases hys : y ∈ A.sing
  · have hpole : φ y ∈ BiSusp.poles L := (hφ.1 y hy.1).2 hys
    have hy0 : BiSusp.ht (φ y) = 0 := by
      rcases hpole with h | h
      · exact h
      · exact absurd (h ▸ hy.2 : Real.pi < δ) (not_lt.2 hδπ.le)
    have hyx : y = x := φ.injOn hy.1 hxφ (by
      rw [BiSusp.eq_north_of_ht hy0, BiSusp.eq_north_of_ht h0])
    subst hyx
    exact Or.inr ⟨L, inferInstance, C, ⟨Δ, φ, hxφ, hφ, h0⟩, hp⟩
  · obtain ⟨e, he, hye⟩ := A.exists_chart hys
    have hnp : φ y ∉ BiSusp.poles L := fun h => hys ((hφ.1 y hy.1).1 h)
    have hsupp : φ y ∈ support Δ.suspAtlas := by rw [Δ.support_suspAtlas]; exact hnp
    obtain ⟨e', he', hye'⟩ := mem_support.1 hsupp
    obtain ⟨g, hg⟩ := hφ.2 y hy.1 hys e he hye e' he' hye'
    have h1 := hreg (φ y) hy.2 hnp e' he' hye'
    rw [hg.self_of_nhds, hinv] at h1
    exact Or.inl ⟨e, he, hye, h1⟩

/-- `HS²` minus the closed disk `ℍ²∓ ∪ ∂ℍ²∓` of the sign opposite to `b`. -/
def signSet (b : Bool) : Set (HS 2) := (closure (HS.piece 2 (hypPiece !b)))ᶜ

theorem mem_signSet_iff {b : Bool} {σ : HS 2} :
    σ ∈ signSet b ↔ HS.region σ ≠ hypPiece (!b) ∧ HS.region σ ≠ bdPiece (!b) := by
  cases b
  · show σ ∈ (closure (HS.piece 2 .hypPlus))ᶜ ↔ _
    rw [HS.closure_hypPlus, mem_compl_iff, mem_union, HS.mem_piece_iff_region,
      HS.mem_piece_iff_region, not_or]
    rfl
  · show σ ∈ (closure (HS.piece 2 .hypMinus))ᶜ ↔ _
    rw [HS.closure_hypMinus, mem_compl_iff, mem_union, HS.mem_piece_iff_region,
      HS.mem_piece_iff_region, not_or]
    rfl

theorem isOpen_readIn_signSet (b : Bool) : IsOpen (readIn A (signSet b)) :=
  isOpen_readIn isClosed_closure.isOpen_compl fun g σ => by
    rw [mem_signSet_iff, mem_signSet_iff, HS.region_smul]

/-- A photon is not read on both sides. -/
theorem not_mem_readIn_both {x : M} (hx : x ∈ A.photonPart) (h₁ : x ∈ readIn A (signSet true))
    (h₂ : x ∈ readIn A (signSet false)) : False := by
  have key : ∀ σ : HS 2, σ ∈ signSet true → HS.region σ ∈ ({r | ∃ τ ∈ signSet false,
      HS.region τ = r} : Set HSPiece) → σ ∈ HS.piece 2 .deSitter := by
    rintro σ h ⟨τ, hτ, he⟩
    rw [mem_signSet_iff] at h hτ
    rw [he] at hτ
    rw [HS.mem_piece_iff_region]
    revert h hτ
    cases HS.region σ <;> simp [hypPiece, bdPiece]
  rcases h₁ with ⟨e, he, hxe, hs⟩ | ⟨L, _, C, hC, hs⟩ <;>
    rcases h₂ with ⟨e', he', hxe', hs'⟩ | ⟨L', _, C', hC', hs'⟩
  · exact hx (Or.inr (Or.inl ⟨e, he, hxe, key _ hs ⟨_, hs', A.region_chart_eq he he' hxe hxe'⟩⟩))
  · exact (A.mem_regPiece_iff.1 ⟨e, he, hxe, HS.mem_piece_region _⟩).1 hC'.mem_sing
  · exact (A.mem_regPiece_iff.1 ⟨e', he', hxe', HS.mem_piece_region _⟩).1 hC.mem_sing
  · exact hx (Or.inr (Or.inr ⟨L, inferInstance, C, hC, key _ hs ⟨_, hs', hC.region_eq_all hC'⟩⟩))

theorem mem_readIn_of_regPiece {b : Bool} {x : M} (hx : x ∈ A.regPiece (bdPiece b)) :
    x ∈ readIn A (signSet b) := by
  obtain ⟨e, he, hxe, hp⟩ := hx
  refine Or.inl ⟨e, he, hxe, mem_signSet_iff.2 ?_⟩
  rw [HS.region_eq_of_mem hp]
  cases b <;> decide

theorem mem_readIn_of_isApexLink {b : Bool} {x : M} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (hC : A.IsApexLink x C) (hp : HS.region C.pt = bdPiece b) :
    x ∈ readIn A (signSet b) := by
  refine Or.inr ⟨L, inferInstance, C, hC, mem_signSet_iff.2 ?_⟩
  rw [hp]
  cases b <;> decide

/-- **The components of a set `P = ⋃ Z i b`** separated by two pairs of open sets. -/
theorem component_eq {P : Set M} {Z : Bool → Bool → Set M} {W V : Bool → Set M}
    (hW : ∀ i, IsOpen (W i)) (hV : ∀ b, IsOpen (V b)) (hP : ∀ x, x ∈ P ↔ ∃ i b, x ∈ Z i b)
    (hZ : ∀ i b, Z i b ⊆ W i ∩ V b) (hWP : ∀ x ∈ P, x ∈ W true → x ∈ W false → False)
    (hVP : ∀ x ∈ P, x ∈ V true → x ∈ V false → False) (i b : Bool) :
    (IsClosed P → IsClosed (Z i b)) ∧
      (IsPreconnected (Z i b) → ∀ x ∈ Z i b, connectedComponentIn P x = Z i b) := by
  have hW' : ∀ x ∈ P, ∀ i, x ∈ W i → x ∈ W (!i) → False := fun x hx i h h' => by
    cases i
    · exact hWP x hx h' h
    · exact hWP x hx h h'
  have hV' : ∀ x ∈ P, ∀ i, x ∈ V i → x ∈ V (!i) → False := fun x hx i h h' => by
    cases i
    · exact hVP x hx h' h
    · exact hVP x hx h h'
  have key : ∀ x ∈ P, x ∈ Z i b ∨ x ∈ W (!i) ∪ V (!b) := fun x hx => by
    obtain ⟨i', b', h⟩ := (hP x).1 hx
    have h2 := hZ i' b' h
    by_cases hi : i' = i
    · by_cases hb : b' = b
      · subst hi hb; exact Or.inl h
      · right; right; rw [← Bool.eq_not_of_ne hb]; exact h2.2
    · right; left; rw [← Bool.eq_not_of_ne hi]; exact h2.1
  have hdis : ∀ x ∈ Z i b, x ∉ W (!i) ∪ V (!b) := fun x hx h => by
    have hxP := (hP x).2 ⟨i, b, hx⟩
    rcases h with h | h
    · exact hW' x hxP i (hZ i b hx).1 h
    · exact hV' x hxP b (hZ i b hx).2 h
  have hZe : Z i b = P ∩ (W (!i) ∪ V (!b))ᶜ := by
    ext x
    exact ⟨fun h => ⟨(hP x).2 ⟨i, b, h⟩, hdis x h⟩, fun h => (key x h.1).resolve_right h.2⟩
  refine ⟨fun hc => ?_, fun hpre x hx => ?_⟩
  · rw [hZe]; exact hc.inter ((hW _).union (hV _)).isClosed_compl
  · have hZP : Z i b ⊆ P := fun y hy => (hP y).2 ⟨i, b, hy⟩
    refine subset_antisymm ?_ (hpre.subset_connectedComponentIn hx hZP)
    have hsub := connectedComponentIn_subset P x
    rcases isPreconnected_iff_subset_of_disjoint.1
      (isPreconnected_connectedComponentIn (F := P) (x := x)) (W i ∩ V b) (W (!i) ∪ V (!b))
      ((hW _).inter (hV _)) ((hW _).union (hV _))
      (fun y hy => (key y (hsub hy)).imp (fun h => hZ i b h) id) (by
        refine eq_empty_of_forall_notMem fun y ⟨hy, h1, h2⟩ => ?_
        rcases h2 with h2 | h2
        · exact hW' y (hsub hy) i h1.1 h2
        · exact hV' y (hsub hy) b h1.2 h2) with h | h
    · intro y hy
      refine (key y (hsub hy)).resolve_right fun h2 => ?_
      rcases h2 with h2 | h2
      · exact hW' y (hsub hy) i (h hy).1 h2
      · exact hV' y (hsub hy) b (h hy).2 h2
    · exact absurd (h (mem_connectedComponentIn (hZP hx))) (hdis x hx)

end Local

section Arcs

open PosposGlue PosposCausal PosposBoth PosposBothComplete PosposRegions TorusSwap PosposLeaf
open PosposBothRegions hiding bdPiece
open PosposComplete hiding band

/-- The two readings of « `∂ℍ²_b` » in the strict library agree. -/
theorem bdPiece_eq (b : Bool) : PosposBothRegions.bdPiece b = bdPiece b := by cases b <;> rfl

theorem photonPt_mem' (s : ℝ) (b : Bool) : photonPt s b ∈ HS.piece 2 (bdPiece b) :=
  bdPiece_eq b ▸ photonPt_mem s b

/-- **A photon with `X > 0` is `photonPt (F σ) b`** (its angle is determined by `F`). -/
theorem eq_photonPt {b : Bool} {σ : HS 2} (h : σ ∈ HS.piece 2 (bdPiece b)) (hX : 0 < hsTorusX σ) :
    σ = photonPt (hsTorusF σ) b := by
  have key : ∀ v w : HS.piece 2 .bdPlus, 0 < hsTorusX (v : HS 2) → 0 < hsTorusX (w : HS 2) →
      hsTorusF (v : HS 2) = hsTorusF (w : HS 2) → v = w := by
    intro v w hv hw he
    obtain ⟨s, hs, hsu⟩ := PosposLeaf.exists_window hv
    obtain ⟨t, ht, htu⟩ := PosposLeaf.exists_window hw
    rw [← hsu, ← htu, (window_bdPt hs).2, (window_bdPt ht).2] at he
    rw [← hsu, ← htu, strictMonoOn_angF.injOn hs ht he]
  have hplus : ∀ w : HS.piece 2 .bdPlus, 0 < hsTorusX (w : HS 2) →
      (w : HS 2) = photonPt (hsTorusF (w : HS 2)) true := fun w hw =>
    congrArg Subtype.val (key w ⟨_, photonPt_true_mem _⟩ hw (hsTorusX_photonPt_pos _ true)
      (hsTorusF_photonPt _ true).symm)
  cases b
  · have hc : σ ∈ HS.closedDS := HS.mem_closedDS_iff.2 (Or.inr (Or.inr h))
    have hι := iota_of_mem_bdMinus (one_pow 2) (σ := ⟨σ, hc⟩) h
    have h1 := hplus (iota 1 (one_pow 2) ⟨σ, hc⟩) (by rw [hsTorusX_iota]; exact hX)
    rw [← hsTorusF_iota hc, hι] at h1
    show σ = -photonPt _ true
    rw [← h1]
    exact (neg_neg σ).symm
  · exact hplus ⟨σ, h⟩ hX

variable {ζ : ℝ}

/-- The photon `photonPt s b` in `Ω`. -/
def phT (ζ s : ℝ) (b : Bool) : HSTorus ζ := HSTorus.mk ζ (photonPt s b) (photonPt_mem_omega s b)

theorem logF_phT (s : ℝ) (b : Bool) : HSTorus.logF (phT ζ s b) = s := hsTorusF_photonPt s b

theorem continuous_photonPt (b : Bool) : Continuous fun s => photonPt s b := by
  have h : Continuous fun s => photonPt s true := by
    rw [continuous_induced_rng]
    show Continuous fun s => (photonPt s true : Causal.Minkowski 2)
    simp_rw [coe_photonPt_true]
    have hc : ∀ s : ℝ, Real.cosh (s / 2) ≠ 0 := fun s => (Real.cosh_pos _).ne'
    have ht : Continuous fun s : ℝ => Real.tanh (s / 2) := by
      simp_rw [Real.tanh_eq_sinh_div_cosh]
      exact Continuous.div (by fun_prop) (by fun_prop) hc
    have h1 : Continuous fun s : ℝ => 1 / Real.cosh (s / 2) :=
      Continuous.div (by fun_prop) (by fun_prop) hc
    unfold mink3
    fun_prop
  cases b
  · exact continuous_neg.comp h
  · exact h

theorem isEmbedding_phT (b : Bool) : IsEmbedding fun s => phT ζ s b :=
  Function.LeftInverse.isEmbedding (f := HSTorus.logF) (fun s => logF_phT s b)
    HSTorus.continuous_logF (Continuous.subtype_mk (continuous_photonPt b) _)

theorem phT_mem_band {s : ℝ} (hs : s ∈ Ioo 0 (2 * ζ)) (b : Bool) : phT ζ s b ∈ band ζ baseU := by
  show hsTorusF (baseU : HS 2) < HSTorus.logF _ ∧ HSTorus.logF _ < hsTorusF (baseU : HS 2) + 2 * ζ
  rw [logF_phT, hsTorusF_baseU, zero_add]
  exact hs

theorem overPos_phT (s : ℝ) (b : Bool) : OverPos (orbitMk (Multiplicative ℤ) (phT ζ s b)) :=
  ⟨phT ζ s b, rfl, photonPt_mem_closedDS s b, hsTorusX_photonPt_pos s b⟩

variable (hζ : 0 < ζ)

theorem phT_mem_M₀ {s : ℝ} (hs : s ∈ Ioo 0 (2 * ζ)) (b : Bool) :
    orbitMk (Multiplicative ℤ) (phT ζ s b) ∈ M₀ hζ :=
  mem_M₀_of_overPos hζ ⟨_, orbitMk_notMem_K_of_band hζ (phT_mem_band hs b)⟩ (overPos_phT s b)

include hζ in
/-- The band of width `2ζ` embeds in the torus. -/
theorem isOpenEmbedding_band : IsOpenEmbedding
    fun x : band ζ baseU => orbitMk (Multiplicative ℤ) (x : HSTorus ζ) := by
  refine .of_continuous_injective_isOpenMap (continuous_quot_mk.comp continuous_subtype_val) ?_
    ((isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ)).comp
      (band ζ baseU).isOpen.isOpenMap_subtype_val)
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq h
  have hl := HSTorus.logF_smul n x
  rw [hn] at hl
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  have hn1 : n = 1 := DSMisner.eq_one_of_abs_lt (by linarith : (0 : ℝ) < 2 * ζ)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [hn1, one_smul] at hn
  exact Subtype.ext hn

/-- **The arc of photons** `s ∈ ]0, 2ζ[ ↦ [photonPt s b]`, in the torus part. -/
def arcM (b : Bool) (s : Ioo 0 (2 * ζ)) : M₀ hζ := ⟨_, phT_mem_M₀ hζ s.2 b⟩

theorem isEmbedding_arcM (b : Bool) : IsEmbedding (arcM hζ b) := by
  refine IsEmbedding.subtypeVal.of_comp_iff.1 ?_
  exact (isOpenEmbedding_band hζ).isEmbedding.comp
    (((isEmbedding_phT b).comp IsEmbedding.subtypeVal).codRestrict (band ζ baseU : Set (HSTorus ζ))
      fun s => phT_mem_band s.2 b)

include hζ in
/-- **Every photon with `X > 0` off the closed leaf is on the arc of its sign.** -/
theorem exists_arcM {b : Bool} {x : HSTorus ζ} (hb : x.val ∈ HS.piece 2 (bdPiece b))
    (hX : 0 < hsTorusX x.val) (hM : orbitMk (Multiplicative ℤ) x ∈ M₀ hζ) :
    ∃ s, (arcM hζ b s : Tor ζ) = orbitMk (Multiplicative ℤ) x := by
  have h2 : (0 : ℝ) < 2 * ζ := by linarith
  set n : ℤ := ⌊HSTorus.logF x / (2 * ζ)⌋ with hn
  set y : HSTorus ζ := Multiplicative.ofAdd (-n) • x
  have hxc : x.val ∈ HS.closedDS := by
    rw [eq_photonPt hb hX]; exact photonPt_mem_closedDS _ _
  have hyx : orbitMk (Multiplicative ℤ) x = orbitMk (Multiplicative ℤ) y :=
    (orbitMk_smul _ _).symm
  obtain ⟨c, hc, hcX⟩ := hsTorusX_of_orbitMk_eq hyx hxc
  have hyX : 0 < hsTorusX y.val := by rw [hcX]; exact mul_pos hc hX
  have hyb : y.val ∈ HS.piece 2 (bdPiece b) := (HS.smul_mem_piece_iff _).2 hb
  have hyF : HSTorus.logF y = HSTorus.logF x - n * (2 * ζ) := by
    rw [HSTorus.logF_smul, toAdd_ofAdd, Int.cast_neg]; ring
  have hy : y = phT ζ (HSTorus.logF y) b := HSTorus.ext (eq_photonPt hyb hyX)
  have h1 : n * (2 * ζ) ≤ HSTorus.logF x := (le_div_iff₀ h2).1 (Int.floor_le _)
  have h3 : HSTorus.logF x < (n + 1) * (2 * ζ) := (div_lt_iff₀ h2).1 (Int.lt_floor_add_one _)
  have h0 : HSTorus.logF y ≠ 0 := by
    intro h0
    rw [hyx] at hM
    refine hM (Or.inl ⟨y, ?_, rfl⟩)
    refine (mem_closure_leafOver_iff baseU).2 ⟨HS.mem_closedDS_iff.2 (by
      cases b
      · exact Or.inr (Or.inr hyb)
      · exact Or.inr (Or.inl hyb)), Subtype.ext ?_⟩
    have hv : y.val = photonPt 0 b := by rw [← h0]; exact eq_photonPt hyb hyX
    have hu : photonPt 0 true = (baseU : HS 2) := by
      show HS.boost (1 : Fin 2) (0 / 2) • (baseU : HS 2) = baseU
      rw [zero_div, boost_one_zero, one_smul]
    rw [← hu, ← iota_photonPt 0 b]
    congr 2
    exact Subtype.ext hv
  refine ⟨⟨HSTorus.logF y, lt_of_le_of_ne (by rw [hyF]; linarith) h0.symm, by
    rw [hyF]; linarith⟩, ?_⟩
  rw [hyx]
  exact congrArg _ hy.symm

variable (l : ℝ)

/-- **A regular photon of `S₂`** is on one of the two arcs, or its image by `T` is. -/
theorem exists_arc_of_photon {z : S₂Space hζ l} {b : Bool}
    (hz : z ∈ (S₂ hζ l).regPiece (bdPiece b)) :
    ∃ s, z = ι₁ hζ l (k hζ l (arcM hζ b s)) ∨ z = Tsym hζ l (ι₁ hζ l (k hζ l (arcM hζ b s))) := by
  have key : ∀ q : O hζ l, (q : Sp hζ l) ∈ (Surf hζ l).regPiece (bdPiece b) →
      ∃ s, ι₁ hζ l q = ι₁ hζ l (k hζ l (arcM hζ b s)) ∨
        ι₁ hζ l q = Tsym hζ l (ι₁ hζ l (k hζ l (arcM hζ b s))) := by
    intro q hq
    by_cases hk : q ∈ range (k hζ l)
    · obtain ⟨m, rfl⟩ := hk
      obtain ⟨x, hx⟩ : ∃ x : HSTorus ζ, orbitMk (Multiplicative ℤ) x = (m : Tor ζ) :=
        Quotient.exists_rep _
      have hxb : x.val ∈ HS.piece 2 (bdPiece b) :=
        (i₁_mem_regPiece_iff hζ l ⟨m, M₀_le hζ m.2⟩ hx _).1 hq
      have hxc : x.val ∈ HS.closedDS := HS.mem_closedDS_iff.2 (by
        cases b
        · exact Or.inr (Or.inr hxb)
        · exact Or.inr (Or.inl hxb))
      rcases lt_or_gt_of_ne ((mem_hsTorusOmega_iff_of_mem_closedDS hxc).1 x.val_mem) with hX | hX
      · have hσ : orbitMk (Multiplicative ℤ) (swapT x) = (σ hζ m : Tor ζ) := by
          show _ = swap (m : Tor ζ)
          rw [← hx]; rfl
        obtain ⟨s, hs⟩ := exists_arcM hζ (x := swapT x) (b := b)
          ((HS.smul_mem_piece_iff rotPi).2 hxb) (by rw [hsTorusX_swapT]; linarith)
          (by rw [hσ]; exact (σ hζ m).2)
        refine ⟨s, Or.inr ?_⟩
        rw [show arcM hζ b s = σ hζ m from Subtype.ext (hs.trans hσ)]
        exact ((TauDouble.T_ι₁_k (σ_σ hζ) (σ hζ m)).trans (by rw [σ_σ])).symm
      · obtain ⟨s, hs⟩ := exists_arcM hζ (x := x) hxb hX (by rw [hx]; exact m.2)
        exact ⟨s, Or.inl (by rw [show arcM hζ b s = m from Subtype.ext (hs.trans hx)])⟩
    · obtain ⟨v, -, hv⟩ := exists_leaf_of_notMem_range_k hζ l q hk
      have hd : (q : Sp hζ l) ∈ (Surf hζ l).regPiece .deSitter :=
        region_subset_regPiece hζ l (Or.inl ⟨v, hv.symm⟩)
      exact (Set.disjoint_left.1 (SingularHSStructure.disjoint_regPiece (by cases b <;> decide))
        hq hd).elim
  rcases Causal.Gluing.exists_ι z with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact key q ((ι₁_mem_regPiece_iff hζ l q _).1 hz)
  · obtain ⟨s, h | h⟩ := key q ((ι₂_mem_regPiece_iff hζ l q _).1 hz)
    · exact ⟨s, Or.inr (congrArg (Tsym hζ l) h)⟩
    · exact ⟨s, Or.inl ((congrArg (Tsym hζ l) h).trans (TauDouble.T_T _ _))⟩

/-- **Transport of closures** (`GX.PosposBothRegions.qPhoton_mem_closure` at every photon of the
arc). -/
theorem arc_mem_closure {b : Bool} (s : Ioo 0 (2 * ζ)) {S : Set (HS 2)}
    (hS : photonPt s b ∈ closure S) {N : Set (HS 2)} (hN : N ∈ 𝓝 (photonPt (s : ℝ) b))
    {D : Set (S₂Space hζ l)} (h : ∀ x, x.1.val ∈ N → x.1.val ∈ S → torusMap hζ l x ∈ D) :
    ι₁ hζ l (k hζ l (arcM hζ b s)) ∈ closure D := by
  set x₀ : {x : HSTorus ζ // orbitMk (Multiplicative ℤ) x ∈ M₀ hζ} :=
    ⟨phT ζ s b, phT_mem_M₀ hζ s.2 b⟩
  have ho : IsOpen {x : HSTorus ζ | orbitMk (Multiplicative ℤ) x ∈ M₀ hζ} :=
    (M₀ hζ).isOpen.preimage continuous_quot_mk
  have hv : IsOpenEmbedding (HSTorus.val : HSTorus ζ → HS 2) :=
    hsTorusOmega.isOpen.isOpenEmbedding_subtypeVal
  have hf : IsOpenEmbedding (fun x : {x : HSTorus ζ // orbitMk (Multiplicative ℤ) x ∈ M₀ hζ} =>
      x.1.val) := hv.comp ho.isOpenEmbedding_subtypeVal
  have h1 : ∃ᶠ x in 𝓝 x₀, x.1.val ∈ S := by
    have := mem_closure_iff_frequently.1 hS
    rw [show photonPt s b = (fun x : {x : HSTorus ζ //
      orbitMk (Multiplicative ℤ) x ∈ M₀ hζ} => x.1.val) x₀ from rfl, ← hf.map_nhds_eq] at this
    exact Filter.frequently_map.1 this
  have h2 : ∀ᶠ x in 𝓝 x₀, x.1.val ∈ N := hf.continuous.continuousAt.eventually hN
  exact mem_closure_of_frequently_of_tendsto ((h1.and_eventually h2).mono fun x hx => h x hx.2 hx.1)
    (continuous_torusMap hζ l).continuousAt

/-- **The arc lies in `closure D′_I`.** -/
theorem arc_mem_closure_DI (b : Bool) (s : Ioo 0 (2 * ζ)) :
    ι₁ hζ l (k hζ l (arcM hζ b s)) ∈ closure (DI hζ l) := by
  have hS : photonPt s b ∈ closure (HS.piece 2 .deSitter) :=
    HS.mem_closure_deSitter_of_norm_snd (norm_snd_of_mem_closedDS (photonPt_mem_closedDS s b))
  have hN : ((hsTorusOmega : Set (HS 2)) ∩ hsTorusF ⁻¹' Ioo 0 (2 * ζ)) ∩ {σ | 0 < hsTorusX σ} ∈
      𝓝 (photonPt (s : ℝ) b) := by
    refine ((continuousOn_hsTorusF.isOpen_inter_preimage hsTorusOmega.isOpen isOpen_Ioo).inter
      (isOpen_lt continuous_const continuous_hsTorusX)).mem_nhds
      ⟨⟨photonPt_mem_omega s b, ?_⟩, hsTorusX_photonPt_pos s b⟩
    show hsTorusF (photonPt s b) ∈ Ioo 0 (2 * ζ)
    rw [hsTorusF_photonPt]
    exact s.2
  refine arc_mem_closure hζ l s hS hN fun x hx hd =>
    ⟨_, Or.inr ⟨_, ⟨x.1, ⟨?_, hd, hx.2⟩, rfl⟩, rfl⟩, rfl⟩
  have hF : HSTorus.logF x.1 ∈ Ioo 0 (2 * ζ) := hx.1.2
  show hsTorusF (baseU : HS 2) < HSTorus.logF _ ∧ HSTorus.logF _ < hsTorusF (baseU : HS 2) + 2 * ζ
  rw [hsTorusF_baseU, zero_add]
  exact hF

/-- **The arc of sign `b` lies in the closure of `ℍ²_b(S₂)`.** -/
theorem arc_mem_closure_hypPart (b : Bool) (s : Ioo 0 (2 * ζ)) :
    ι₁ hζ l (k hζ l (arcM hζ b s)) ∈ closure ((S₂ hζ l).hypPart b) := by
  have hS : photonPt s b ∈ closure (HS.piece 2 (hypPiece b)) := by
    have h := photonPt_mem' s b
    cases b
    · show _ ∈ closure (HS.piece 2 .hypMinus)
      rw [HS.closure_hypMinus]; exact Or.inr h
    · show _ ∈ closure (HS.piece 2 .hypPlus)
      rw [HS.closure_hypPlus]; exact Or.inr h
  rw [PosposBothRegions.hypPart_eq]
  refine arc_mem_closure hζ l s hS univ_mem fun x _ hx => ⟨_, ?_, rfl⟩
  show orbitMk (Multiplicative ℤ) x.1 ∈ (hsTorusQuotient hζ).hypPart b
  rw [hsTorusQuotient_hypPart]
  exact ⟨x.1, hx, rfl⟩

theorem arc_mem_regPiece (b : Bool) (s : Ioo 0 (2 * ζ)) :
    ι₁ hζ l (k hζ l (arcM hζ b s)) ∈ (S₂ hζ l).regPiece (bdPiece b) :=
  (ι₁_mem_regPiece_iff hζ l _ _).2
    ((i₁_mem_regPiece_iff hζ l ⟨_, M₀_le hζ (phT_mem_M₀ hζ s.2 b)⟩ rfl _).2 (photonPt_mem' s b))

end Arcs

section Circle

/-- `]0, p[` is not compact. -/
theorem noncompactSpace_Ioo {p : ℝ} (hp : 0 < p) : NoncompactSpace (Ioo 0 p) := by
  refine ⟨fun h => ?_⟩
  have hc : IsCompact (Ioo 0 p) := isCompact_iff_isCompact_univ.2 h
  have := hc.isClosed.closure_eq
  rw [closure_Ioo hp.ne] at this
  exact lt_irrefl 0 (this ▸ (left_mem_Icc.2 hp.le) : (0 : ℝ) ∈ Ioo 0 p).1

/-- **An embedded open interval completed by one point into a compact set is a circle**, and the
point is a limit of the interval (`OnePoint.equivOfIsEmbeddingOfRangeEq`, for it and for
`AddCircle p`). -/
theorem circle_of_arc {X : Type*} [TopologicalSpace X] [T2Space X] {p : ℝ} (hp : 0 < p)
    {f : Ioo 0 p → X} (hf : IsEmbedding f) {y : X} (hy : y ∉ range f)
    (hc : IsCompact (insert y (range f))) :
    Nonempty (↥(insert y (range f)) ≃ₜ Circle) ∧ y ∈ closure (range f) := by
  haveI : Fact (0 < p) := ⟨hp⟩
  haveI := isCompact_iff_compactSpace.1 hc
  set Z : Set X := insert y (range f)
  let g : Ioo 0 p → Z := codRestrict f Z fun s => Or.inr ⟨s, rfl⟩
  have hg : IsEmbedding g := hf.codRestrict _ _
  have hgr : range g = {(⟨y, Or.inl rfl⟩ : Z)}ᶜ := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩ h
      exact hy ⟨s, congrArg Subtype.val h⟩
    · intro h
      rcases z.2 with hz | ⟨s, hs⟩
      · exact (h (Subtype.ext hz)).elim
      · exact ⟨s, Subtype.ext hs⟩
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq _ g hg hgr
  let q := AddCircle.openPartialHomeomorphCoe p (0 : ℝ)
  have hsrc : q.source = Ioo 0 p := by
    show Ioo (0 : ℝ) (0 + p) = _
    rw [zero_add]
  let g' : Ioo 0 p → AddCircle p := fun s => q s
  have hg' : IsEmbedding g' :=
    q.isOpenEmbedding_restrict.isEmbedding.comp (Homeomorph.setCongr hsrc.symm).isEmbedding
  have hgr' : range g' = {((0 : ℝ) : AddCircle p)}ᶜ := by
    show range (fun s : Ioo 0 p => q s) = q.target
    rw [← q.image_source_eq_target, hsrc, image_eq_range]
  let e' := OnePoint.equivOfIsEmbeddingOfRangeEq _ g' hg' hgr'
  refine ⟨⟨e.symm.trans (e'.trans (AddCircle.homeomorphCircle hp.ne'))⟩, ?_⟩
  haveI := noncompactSpace_Ioo hp
  have hd : DenseRange g := by
    have h1 : DenseRange (e ∘ ((↑) : Ioo 0 p → OnePoint (Ioo 0 p))) :=
      e.surjective.denseRange.comp OnePoint.denseRange_coe e.continuous
    have h2 : e ∘ ((↑) : Ioo 0 p → OnePoint (Ioo 0 p)) = g :=
      funext fun s => OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ g hg hgr s
    rwa [h2] at h1
  have h3 := image_closure_subset_closure_image continuous_subtype_val
    ⟨_, hd (⟨y, Or.inl rfl⟩ : Z), rfl⟩
  rwa [← range_comp] at h3

end Circle

section Adjacent

open PosposGlue PosposCausal PosposBoth PosposBothComplete TorusSwap PosposLeaf
open PosposBothRegions hiding bdPiece
open PosposComplete hiding band

/-- **Adjacency along a circle of photons** (l.2059), in the reading of record DEC-314 (a), for
`T`, `H` and the circle `Z`: `Z` is a connected component of the photon part, homeomorphic to
`Circle`, contained in `closure T ∩ closure H`. -/
structure IsAdjacentAlong {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M)
    (T H Z : Set M) : Prop where
  component : ∃ x ∈ A.photonPart, Z = connectedComponentIn A.photonPart x
  circle : Nonempty (Z ≃ₜ Circle)
  subset : Z ⊆ closure T ∩ closure H

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (D : CutChart C baseU)
  {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ))

/-- The apex of sign `b` of the first copy: `ȳ₁` (at `u₀ ∈ ∂ℍ²₊`), `x̄₁` (at `−u₀ ∈ ∂ℍ²₋`). -/
def apex₁ (b : Bool) : SbarSpace D hζ := cond b (y₁ D hζ) (x₁ D hζ)

/-- The apex of sign `b` of the second copy. -/
def apex₂ (b : Bool) : SbarSpace D hζ := cond b (y₂ D hζ) (x₂ D hζ)

/-- The arc of photons of sign `b` of the first copy, in `S̄₂`. -/
def arcS (b : Bool) (s : Ioo 0 (2 * ζ)) : SbarSpace D hζ := Ψ (ι₁ hζ l (k hζ l (arcM hζ b s)))

/-- **The circle of photons of sign `b` between `D′_I` and `ℍ²_b`**: the arc and its apex. -/
def circ (b : Bool) : Set (SbarSpace D hζ) := insert (apex₁ D hζ b) (range (arcS D hζ Ψ b))

/-- The open part of the copy `Y` over `X > 0` (and the closed meridian). -/
def nY : Set (Y D hζ) := Subtype.val ⁻¹'
  (c₁ D hζ '' {m | (m : Tor ζ) ∈
    (orbitMk (Multiplicative ℤ) '' {x : HSTorus ζ | 0 < hsTorusX x.val})ᶜ})ᶜ

theorem isOpen_nY : IsOpen (nY D hζ) := by
  haveI := compactSpace_hsTorusOrbits hζ
  haveI := D.t2Space hζ hsTorusX_baseU
  set U : Set (Tor ζ) := orbitMk (Multiplicative ℤ) '' {x : HSTorus ζ | 0 < hsTorusX x.val}
  have hU : IsOpen U := isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ) _
    (isOpen_lt continuous_const (continuous_hsTorusX.comp HSTorus.continuous_val))
  have hKU : K ζ baseU ⊆ U := fun m hm => by
    obtain ⟨x, hx, -, hX⟩ := overPos_of_mem_K hm
    exact ⟨x, hX, hx⟩
  exact (isCompact_c₁_image D hζ hU.isClosed_compl.isCompact
    fun m hm hK => hm (hKU hK)).isClosed.isOpen_compl.preimage continuous_subtype_val

theorem kY_mem_nY {m : M₀ hζ} (hm : OverPos (m : Tor ζ)) : kY D hζ m ∈ nY D hζ := by
  rintro ⟨m', hm', he⟩
  have he' := (isOpenEmbedding_c₁ D hζ).injective he
  subst he'
  obtain ⟨x, hx, -, hX⟩ := hm
  exact hm' ⟨x, hX, hx⟩

theorem kY_notMem_nY {m : M₀ hζ} (hm : OverNeg (m : Tor ζ)) : kY D hζ m ∉ nY D hζ := fun h => by
  refine h ⟨⟨m, M₀_le hζ m.2⟩, ?_, rfl⟩
  rintro ⟨x, hX, hx⟩
  obtain ⟨y, hy, hyc, hyX⟩ := hm
  obtain ⟨c, hc, hcX⟩ := hsTorusX_of_orbitMk_eq (hy.trans hx.symm) hyc
  have hX' : 0 < hsTorusX x.val := hX
  nlinarith

theorem xY_mem_nY : xY D hζ ∈ nY D hζ := fun ⟨m, _, h⟩ => c₁_ne_xBar D hζ m h

theorem yY_mem_nY : yY D hζ ∈ nY D hζ := fun ⟨m, _, h⟩ => c₁_ne_yBar D hζ m h

theorem Tbar_Tbar (z : SbarSpace D hζ) : Tbar D hζ (Tbar D hζ z) = z := TauDouble.T_T _ z

theorem Tbar_apex₁ (b : Bool) : Tbar D hζ (apex₁ D hζ b) = apex₂ D hζ b := by cases b <;> rfl

theorem mem_image_b₂_iff (z : SbarSpace D hζ) :
    Tbar D hζ z ∈ b₂ D hζ '' nY D hζ ↔ z ∈ b₁ D hζ '' nY D hζ := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by rw [← Tbar_Tbar D hζ z, ← h]; rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩

/-- **`Ψ` as `pospos_both_complete` gives it**: onto the regular part, commuting with the swaps, the
identity on the torus part. -/
structure IsFullIso : Prop extends IsRegIso (S₂ hζ l) (Sbar D hζ) Ψ where
  map_T : ∀ z, Ψ (Tsym hζ l z) = Tbar D hζ (Ψ z)
  map_k : ∀ m : M₀ hζ, Ψ (ι₁ hζ l (k hζ l m)) = b₁ D hζ (kY D hζ m)

variable {D hζ Ψ} (H : IsFullIso D hζ Ψ)
include H

theorem isEmbedding_arcS (b : Bool) : IsEmbedding (arcS D hζ Ψ b) :=
  H.toIsRegIso.isOpenEmbedding.isEmbedding.comp
    ((isIsoEmbedding_torusPart hζ l).isOpenEmbedding.isEmbedding.comp (isEmbedding_arcM hζ b))

theorem arcS_mem_regPiece (b : Bool) (s : Ioo 0 (2 * ζ)) :
    arcS D hζ Ψ b s ∈ (Sbar D hζ).regPiece (bdPiece b) := by
  rw [H.toIsRegIso.regPiece_eq]
  exact ⟨_, arc_mem_regPiece hζ l b s, rfl⟩

theorem apex₁_notMem (b : Bool) : apex₁ D hζ b ∉ range (arcS D hζ Ψ b) := by
  rintro ⟨s, hs⟩
  refine (Sbar D hζ).regPiece_subset_compl_sing _ (arcS_mem_regPiece H b s) ?_
  rw [hs, Sbar_sing]
  cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- The circle lies in the first copy, over `X > 0`, off the second copy over `X > 0`. -/
theorem circ_subset (b : Bool) :
    circ D hζ Ψ b ⊆ b₁ D hζ '' nY D hζ ∩ (b₂ D hζ '' nY D hζ)ᶜ := by
  rintro _ (rfl | ⟨s, rfl⟩)
  · cases b
    · exact ⟨⟨_, xY_mem_nY D hζ, rfl⟩, fun ⟨y, _, h⟩ =>
        b₁_ne_b₂ D hζ (xY_notMem_range D hζ) y h.symm⟩
    · exact ⟨⟨_, yY_mem_nY D hζ, rfl⟩, fun ⟨y, _, h⟩ =>
        b₁_ne_b₂ D hζ (yY_notMem_range D hζ) y h.symm⟩
  · have hp : OverPos ((arcM hζ b s : M₀ hζ) : Tor ζ) := overPos_phT (s : ℝ) b
    rw [arcS, H.map_k]
    refine ⟨⟨_, kY_mem_nY D hζ hp, rfl⟩, ?_⟩
    rintro ⟨y, hy, h⟩
    obtain ⟨w, hw, rfl⟩ :=
      (Causal.Gluing.ι₁_eq_ι₂_iff (injective_kY D hζ) (injective_kYσ D hζ)).1 h.symm
    have hw' := injective_kY D hζ hw
    subst hw'
    exact kY_notMem_nY D hζ (m := σ hζ (arcM hζ b s)) (overNeg_swap hp) hy

omit H in
/-- **`T̄` preserves the regular pieces.** -/
theorem Tbar_mem_regPiece {P : HSPiece} {z : SbarSpace D hζ} (hz : z ∈ (Sbar D hζ).regPiece P) :
    Tbar D hζ z ∈ (Sbar D hζ).regPiece P :=
  PosposBothRegions.mem_regPiece_of_isIso (isIso_Tbar D hζ)
    (φ := TauDouble.TIso (k := kY D hζ) (σ_σ hζ)) trivial hz

variable {c : Bool} {n : ℤ} (hT : C.HasType (.lightlike false c n))
include hT

omit H in
theorem region_pt : HS.region C.pt = bdPiece false ∧ HS.region C.antipode.pt = bdPiece true := by
  have h : ∀ {C' : GammaLinkCircle L} {b : Bool}, C'.HasType (.lightlike b c n) →
      HS.region C'.pt = bdPiece b := by
    rintro C' b ⟨θ, -, E, Dv, f, -, hp⟩
    cases c <;> exact hp.1
  exact ⟨h hT, h (hasType_antipode hT)⟩

/-- The circle and its image by `T̄` are read on the side of `b`. -/
theorem circ_subset_readIn (b : Bool) {z : SbarSpace D hζ} (hz : z ∈ circ D hζ Ψ b) :
    z ∈ readIn (Sbar D hζ) (signSet b) ∧ Tbar D hζ z ∈ readIn (Sbar D hζ) (signSet b) := by
  obtain ⟨h1, h2⟩ := region_pt hT
  obtain ⟨a1, a2, a3, a4⟩ := isApexLink_apices D hζ
  rcases hz with rfl | ⟨s, rfl⟩
  · rw [Tbar_apex₁]
    cases b
    · exact ⟨mem_readIn_of_isApexLink a1 h1, mem_readIn_of_isApexLink a2 h1⟩
    · exact ⟨mem_readIn_of_isApexLink a3 h2, mem_readIn_of_isApexLink a4 h2⟩
  · exact ⟨mem_readIn_of_regPiece (arcS_mem_regPiece H b s),
      mem_readIn_of_regPiece (Tbar_mem_regPiece (arcS_mem_regPiece H b s))⟩

/-- **The photons of `S̄₂`** are on the four circles. -/
theorem mem_photonPart_iff (z : SbarSpace D hζ) : z ∈ (Sbar D hζ).photonPart ↔
    ∃ i b, z ∈ cond i (circ D hζ Ψ b) (Tbar D hζ '' circ D hζ Ψ b) := by
  have hreg : ∀ {b} {z : SbarSpace D hζ}, z ∈ (Sbar D hζ).regPiece (bdPiece b) →
      z ∈ (Sbar D hζ).photonPart := fun {b z} h => by
    refine (SingularHSStructure.mem_photonPart_iff_of_notMem_sing
      ((Sbar D hζ).regPiece_subset_compl_sing _ h)).2 fun e he hz => ?_
    have := (SingularHSStructure.mem_regPiece_iff.1 h).2 e he hz
    cases b
    · exact Or.inr this
    · exact Or.inl this
  have hsing := sing_subset_photonPart (D := D) (hζ := hζ) hT
  rw [Sbar_sing] at hsing
  constructor
  · intro hz
    by_cases hs : z ∈ (Sbar D hζ).sing
    · rw [Sbar_sing] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨true, false, Or.inl rfl⟩
      · exact ⟨true, true, Or.inl rfl⟩
      · exact ⟨false, false, _, Or.inl rfl, rfl⟩
      · exact ⟨false, true, _, Or.inl rfl, rfl⟩
    · obtain ⟨b, hb⟩ : ∃ b, z ∈ (Sbar D hζ).regPiece (bdPiece b) := by
        obtain ⟨e, he, hze⟩ := (Sbar D hζ).exists_chart hs
        rcases (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hs).1 hz e he hze with h | h
        · exact ⟨true, e, he, hze, h⟩
        · exact ⟨false, e, he, hze, h⟩
      rw [H.toIsRegIso.regPiece_eq] at hb
      obtain ⟨p, hp, rfl⟩ := hb
      obtain ⟨s, rfl | rfl⟩ := exists_arc_of_photon hζ l hp
      · exact ⟨true, b, Or.inr ⟨s, rfl⟩⟩
      · exact ⟨false, b, _, Or.inr ⟨s, rfl⟩, (H.map_T _).symm⟩
  · have h1 : ∀ b, circ D hζ Ψ b ⊆ (Sbar D hζ).photonPart ∧
        Tbar D hζ '' circ D hζ Ψ b ⊆ (Sbar D hζ).photonPart := by
      intro b
      constructor
      · rintro _ (rfl | ⟨s, rfl⟩)
        · cases b
          · exact hsing (Or.inl rfl)
          · exact hsing (Or.inr (Or.inl rfl))
        · exact hreg (arcS_mem_regPiece H b s)
      · rintro _ ⟨_, rfl | ⟨s, rfl⟩, rfl⟩
        · cases b
          · exact hsing (Or.inr (Or.inr (Or.inl rfl)))
          · exact hsing (Or.inr (Or.inr (Or.inr rfl)))
        · exact hreg (Tbar_mem_regPiece (arcS_mem_regPiece H b s))
    rintro ⟨_ | _, b, hz⟩
    · exact (h1 b).2 hz
    · exact (h1 b).1 hz

/-- **Each of `circ b`, `T̄ '' circ b` is closed, and is a component of the photon part as soon as
it is connected.** -/
theorem circ_component (i b : Bool) :
    IsClosed (cond i (circ D hζ Ψ b) (Tbar D hζ '' circ D hζ Ψ b)) ∧
      (IsPreconnected (cond i (circ D hζ Ψ b) (Tbar D hζ '' circ D hζ Ψ b)) →
        ∀ x ∈ cond i (circ D hζ Ψ b) (Tbar D hζ '' circ D hζ Ψ b),
          connectedComponentIn (Sbar D hζ).photonPart x =
            cond i (circ D hζ Ψ b) (Tbar D hζ '' circ D hζ Ψ b)) := by
  have hW : ∀ z ∈ (Sbar D hζ).photonPart, z ∈ b₁ D hζ '' nY D hζ → z ∈ b₂ D hζ '' nY D hζ →
      False := by
    intro z hz h1 h2
    obtain ⟨_ | _, b', h⟩ := (mem_photonPart_iff H hT z).1 hz
    · obtain ⟨w, hw, rfl⟩ := h
      refine (circ_subset H b' hw).2 ?_
      rw [← mem_image_b₂_iff, Tbar_Tbar] at h1
      exact h1
    · exact (circ_subset H b' h).2 h2
  have := component_eq (P := (Sbar D hζ).photonPart)
    (Z := fun i b => cond i (circ D hζ Ψ b) (Tbar D hζ '' circ D hζ Ψ b))
    (W := fun i => cond i (b₁ D hζ '' nY D hζ) (b₂ D hζ '' nY D hζ))
    (V := fun b => readIn (Sbar D hζ) (signSet b)) (fun i => by
      cases i
      · exact (isIsoEmbedding_b₂ D hζ).isOpenEmbedding.isOpenMap _ (isOpen_nY D hζ)
      · exact (isIsoEmbedding_b₁ D hζ).isOpenEmbedding.isOpenMap _ (isOpen_nY D hζ))
    (fun b => isOpen_readIn_signSet b) (mem_photonPart_iff H hT) (fun i b => by
      cases i
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨(mem_image_b₂_iff D hζ z).2 (circ_subset H b hz).1, (circ_subset_readIn H hT b hz).2⟩
      · exact fun z hz => ⟨(circ_subset H b hz).1, (circ_subset_readIn H hT b hz).1⟩)
    hW (fun z hz => not_mem_readIn_both hz) i b
  exact ⟨this.1 (Sbar D hζ).isClosed_photonPart, this.2⟩

/-- `T̄` maps `ℍ²_b(S̄₂)` onto itself. -/
theorem Tbar_image_hypPart (b : Bool) :
    Tbar D hζ '' (Sbar D hζ).hypPart b = (Sbar D hζ).hypPart b := by
  rw [hypPart_eq H.toIsRegIso (sing_subset_photonPart hT), image_image]
  simp_rw [← H.map_T]
  rw [← image_image, ((bothRegions_spec hζ l).2.1 b).2.2.1]

/-- **DEC-314 (a) on `S̄₂`**: for each sign `b`, the de Sitter region `Ψ '' D′_I` is adjacent to the
hyperbolic region of sign `b` along `circ b`, whose one singular point is `ȳ₁` (`b = true`) or `x̄₁`
(`b = false`); the same for `Ψ '' D′_J`, `T̄ '' circ b` and `ȳ₂`, `x̄₂`; and the photon part is the
union of `circ b` and `T̄ '' circ b`, for the two signs `b`. -/
theorem adjacent_spec :
    (∀ b, IsAdjacentAlong (Sbar D hζ) (Ψ '' DI hζ l) ((Sbar D hζ).hypPart b) (circ D hζ Ψ b) ∧
      circ D hζ Ψ b ∩ (Sbar D hζ).sing = {apex₁ D hζ b} ∧
      IsAdjacentAlong (Sbar D hζ) (Ψ '' DJ hζ l) ((Sbar D hζ).hypPart b)
        (Tbar D hζ '' circ D hζ Ψ b) ∧
      Tbar D hζ '' circ D hζ Ψ b ∩ (Sbar D hζ).sing = {apex₂ D hζ b}) ∧
    (Sbar D hζ).photonPart = circ D hζ Ψ true ∪ circ D hζ Ψ false ∪
      (Tbar D hζ '' circ D hζ Ψ true ∪ Tbar D hζ '' circ D hζ Ψ false) := by
  haveI := t2Space_Sbar D hζ
  haveI := compactSpace_Sbar D hζ
  have hΨc := H.toIsRegIso.isOpenEmbedding.continuous
  have hTc : Continuous (Tbar D hζ) := TauDouble.continuous_T (σ_σ hζ)
  have hsing₁ : ∀ b, apex₁ D hζ b ∈ (Sbar D hζ).sing := fun b => by
    rw [Sbar_sing]; cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hsing₂ : ∀ b, apex₂ D hζ b ∈ (Sbar D hζ).sing := fun b => by
    rw [Sbar_sing]; cases b
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨⟨e⟩, hcl⟩ := circle_of_arc (by linarith : (0 : ℝ) < 2 * ζ) (isEmbedding_arcS H b)
      (apex₁_notMem H b) (circ_component H hT true b).1.isCompact
    have hpre : IsPreconnected (circ D hζ Ψ b) := by
      haveI := e.symm.surjective.connectedSpace e.symm.continuous
      exact (isConnected_iff_connectedSpace.2 this).isPreconnected
    have hsub : circ D hζ Ψ b ⊆ closure (Ψ '' DI hζ l) ∩ closure ((Sbar D hζ).hypPart b) := by
      have h : range (arcS D hζ Ψ b) ⊆
          closure (Ψ '' DI hζ l) ∩ closure ((Sbar D hζ).hypPart b) := by
        rintro _ ⟨s, rfl⟩
        rw [hypPart_eq H.toIsRegIso (sing_subset_photonPart hT)]
        exact ⟨image_closure_subset_closure_image hΨc ⟨_, arc_mem_closure_DI hζ l b s, rfl⟩,
          image_closure_subset_closure_image hΨc ⟨_, arc_mem_closure_hypPart hζ l b s, rfl⟩⟩
      exact insert_subset ((isClosed_closure.inter isClosed_closure).closure_subset_iff.2 h hcl) h
    have hTsub : Tbar D hζ '' circ D hζ Ψ b ⊆
        closure (Ψ '' DJ hζ l) ∩ closure ((Sbar D hζ).hypPart b) := by
      have hJ : Tbar D hζ '' (Ψ '' DI hζ l) = Ψ '' DJ hζ l := by
        rw [image_image, ← Tsym_image_DI, image_image]
        simp_rw [H.map_T]
      rintro _ ⟨z, hz, rfl⟩
      have h1 := image_closure_subset_closure_image hTc ⟨z, (hsub hz).1, rfl⟩
      have h2 := image_closure_subset_closure_image hTc ⟨z, (hsub hz).2, rfl⟩
      rw [hJ] at h1
      rw [Tbar_image_hypPart H hT] at h2
      exact ⟨h1, h2⟩
    have ha : apex₁ D hζ b ∈ circ D hζ Ψ b := Or.inl rfl
    refine ⟨⟨⟨_, (mem_photonPart_iff H hT _).2 ⟨true, b, ha⟩,
        ((circ_component H hT true b).2 hpre _ ha).symm⟩, ⟨e⟩, hsub⟩, ?_,
      ⟨⟨_, (mem_photonPart_iff H hT _).2 ⟨false, b, _, ha, rfl⟩,
        ((circ_component H hT false b).2 (hpre.image _ hTc.continuousOn) _
          ⟨_, ha, rfl⟩).symm⟩,
        ⟨((TauDouble.THomeo (k := kY D hζ) (σ_σ hζ)).image (circ D hζ Ψ b)).symm.trans e⟩, hTsub⟩,
      ?_⟩
    · ext z
      constructor
      · rintro ⟨rfl | ⟨s, rfl⟩, hz⟩
        · rfl
        · exact ((Sbar D hζ).regPiece_subset_compl_sing _ (arcS_mem_regPiece H b s) hz).elim
      · rintro rfl; exact ⟨ha, hsing₁ b⟩
    · ext z
      constructor
      · rintro ⟨⟨_, rfl | ⟨s, rfl⟩, rfl⟩, hz⟩
        · exact Tbar_apex₁ D hζ b
        · exact ((Sbar D hζ).regPiece_subset_compl_sing _
            (Tbar_mem_regPiece (arcS_mem_regPiece H b s)) hz).elim
      · rintro rfl; exact ⟨⟨_, ha, Tbar_apex₁ D hζ b⟩, hsing₂ b⟩
  · ext z
    rw [mem_photonPart_iff H hT]
    simp only [Bool.exists_bool, cond_true, cond_false, mem_union]
    tauto

/-- **`S̄₂` is connected** (l.1862): the closures of the four regions are connected, cover `S̄₂`
since every photon is on one of the circles of `adjacent_spec`, and meet along these circles. -/
theorem connectedSpace_Sbar : ConnectedSpace (SbarSpace D hζ) := by
  have hph := sing_subset_photonPart (D := D) (hζ := hζ) hT
  obtain ⟨hadj, hP⟩ := adjacent_spec H hT
  have hΨc := H.toIsRegIso.isOpenEmbedding.continuous.continuousOn (s := DI hζ l)
  have hΨc' := H.toIsRegIso.isOpenEmbedding.continuous.continuousOn (s := DJ hζ l)
  have cI := ((PosposBothRegions.isConnected_DI hζ l).image _ hΨc).isPreconnected.closure
  have cJ := ((PosposBothRegions.isConnected_DJ hζ l).image _ hΨc').isPreconnected.closure
  have cH : ∀ b, IsPreconnected (closure ((Sbar D hζ).hypPart b)) := fun b =>
    ((Sbar D hζ).isConnected_of_mem_hypRegions (by
      rw [(PosposBothAssembly.hypRegions_eq H.toIsRegIso hph b).1]; rfl)).isPreconnected.closure
  have ha : ∀ b, apex₁ D hζ b ∈ circ D hζ Ψ b := fun b => Or.inl rfl
  have hI : ∀ b, apex₁ D hζ b ∈ closure (Ψ '' DI hζ l) ∩ closure ((Sbar D hζ).hypPart b) :=
    fun b => (hadj b).1.subset (ha b)
  have hJ : ∀ b, Tbar D hζ (apex₁ D hζ b) ∈
      closure (Ψ '' DJ hζ l) ∩ closure ((Sbar D hζ).hypPart b) :=
    fun b => (hadj b).2.2.1.subset ⟨_, ha b, rfl⟩
  have h1 := cI.union _ (hI true).1 (hI true).2 (cH true)
  have h2 := cJ.union _ (hJ false).1 (hJ false).2 (cH false)
  have h3 := h1.union (apex₁ D hζ false) (mem_union_left _ (hI false).1)
    (mem_union_right _ (hI false).2) h2
  have hu : closure (Ψ '' DI hζ l) ∪ closure ((Sbar D hζ).hypPart true) ∪
      (closure (Ψ '' DJ hζ l) ∪ closure ((Sbar D hζ).hypPart false)) = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases (Sbar D hζ).mem_parts z with h | h | h | h
    · exact Or.inl (Or.inr (subset_closure h))
    · exact Or.inr (Or.inr (subset_closure h))
    · rw [PosposBothAssembly.dsPart_eq H.toIsRegIso hph] at h
      rcases h with h | h
      · exact Or.inl (Or.inl (subset_closure h))
      · exact Or.inr (Or.inl (subset_closure h))
    · rw [hP] at h
      rcases h with (h | h) | (h | h)
      · exact Or.inl (Or.inl ((hadj true).1.subset h).1)
      · exact Or.inl (Or.inl ((hadj false).1.subset h).1)
      · exact Or.inr (Or.inl ((hadj true).2.2.1.subset h).1)
      · exact Or.inr (Or.inl ((hadj false).2.2.1.subset h).1)
  rw [hu] at h3
  exact connectedSpace_iff_univ.2 ⟨⟨apex₁ D hζ true, trivial⟩, h3⟩

end Adjacent

/-! ## 5. The assembly on one completed surface -/

section Assembly

open PosposGlue PosposCausal PosposBoth PosposBothComplete PosposComplete PosposLink

/-- **What is proved of one completed surface `S̄₂`**, for one cut chart `D` and one `Ψ`: every
clause is about the same `Sbar D hζ` and the same `Ψ`. -/
structure Assembled {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (D : CutChart C baseU)
    {ζ : ℝ} (hζ : 0 < ζ) (l : ℝ) (Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)) :
    Prop where
  /-- `Ψ` is an HS-isomorphism of `S₂` onto `S̄₂` minus its singular set, commuting with the
  swaps -/
  isFullIso : IsFullIso D hζ Ψ
  /-- the link of `x̄₁`, `x̄₂` is light-like of degree `2` at a point of `∂ℍ²₋`, of the library's
  positive sign iff `λ < 0` -/
  hasType : C.HasType (.lightlike false (decide (l < 0)) 2)
  compactSpace : CompactSpace (SbarSpace D hζ)
  t2Space : T2Space (SbarSpace D hζ)
  connectedSpace : ConnectedSpace (SbarSpace D hζ)
  isSingularHSSurface : IsSingularHSSurface (SbarSpace D hζ) (Sbar D hζ)
  sing_eq : (Sbar D hζ).sing = {x₁ D hζ, y₁ D hζ, x₂ D hζ, y₂ D hζ}
  sing_ncard : (Sbar D hζ).sing.ncard = 4
  /-- the links at `p̄` of the four singular points -/
  isApexLink : (Sbar D hζ).IsApexLink (x₁ D hζ) C ∧ (Sbar D hζ).IsApexLink (x₂ D hζ) C ∧
    (Sbar D hζ).IsApexLink (y₁ D hζ) C.antipode ∧ (Sbar D hζ).IsApexLink (y₂ D hζ) C.antipode
  /-- the four singular points are photons -/
  sing_subset : (Sbar D hζ).sing ⊆ (Sbar D hζ).photonPart
  /-- **causality** -/
  isCausal_iff : (Sbar D hζ).IsCausal ↔ l < -Real.tanh (ζ / 4)
  /-- **the de Sitter regions** -/
  dsRegions_eq : (Sbar D hζ).dsRegions = {Ψ '' DI hζ l, Ψ '' DJ hζ l}
  ds_ne : Ψ '' DI hζ l ≠ Ψ '' DJ hζ l
  /-- **one hyperbolic region of each sign**, an open annulus -/
  hypRegions_eq : ∀ b, (Sbar D hζ).hypRegions b = {(Sbar D hζ).hypPart b} ∧
    (Sbar D hζ).hypPart b = Ψ '' (S₂ hζ l).hypPart b ∧ ((Sbar D hζ).hypPart b).Nonempty ∧
    Nonempty ((Sbar D hζ).hypPart b ≃ₜ Circle × ℝ)
  /-- **no BTZ-like singularity**: every link at `p̄` of a singular point is light-like of degree
  `2`, and no local model `𝔢(L)`, read at either apex, has a BTZ-like `L` -/
  not_isBTZLike : ∀ x ∈ (Sbar D hζ).sing, ∀ (L' : Type) (_ : TopologicalSpace L')
    (C' : GammaLinkCircle L'),
    ((Sbar D hζ).IsApexLink x C' →
      (∃ b, C'.linkType = .lightlike b (decide (l < 0)) 2) ∧ ¬ C'.linkType.IsBTZLike) ∧
    ∀ (Δ : C'.DevData) (φ : OpenPartialHomeomorph (SbarSpace D hζ) (BiSusp L')), x ∈ φ.source →
      (Sbar D hζ).IsIso Δ.suspStructure φ → ¬ C'.linkType.IsBTZLike
  /-- **positivity of record** (DEC-250 (b)) -/
  isPositiveGlue_iff : (Sbar D hζ).IsPositiveGlue ↔ 0 < l
  /-- the library's other convention, opposite at light-like points -/
  isPositive_iff : (Sbar D hζ).IsPositive ↔ l < 0

/-- **The clauses hold for every cut chart `D` and every `Ψ`** as in `IsFullIso`, once the link `C`
has the type that `λ` prescribes. -/
theorem assembled {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU}
    {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ} (hl0 : l ≠ 0)
    {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)} (H : IsFullIso D hζ Ψ)
    (hT : C.HasType (.lightlike false (decide (l < 0)) 2)) : Assembled D hζ l Ψ := by
  have hph := sing_subset_photonPart (D := D) (hζ := hζ) hT
  obtain ⟨hg, hp⟩ := isPositive_iff_sign (D := D) (hζ := hζ) hT
  refine
    { isFullIso := H
      hasType := hT
      compactSpace := compactSpace_Sbar D hζ
      t2Space := t2Space_Sbar D hζ
      connectedSpace := connectedSpace_Sbar H hT
      isSingularHSSurface := isSingularHSSurface_Sbar D hζ
      sing_eq := Sbar_sing D hζ
      sing_ncard := Sbar_sing_ncard D hζ
      isApexLink := isApexLink_apices D hζ
      sing_subset := hph
      isCausal_iff := isCausal_iff H.toIsRegIso (lowDegree_of_lightlike_two hT)
      dsRegions_eq := (dsRegions_eq H.toIsRegIso hph).1
      ds_ne := (dsRegions_eq H.toIsRegIso hph).2
      hypRegions_eq := fun b => ⟨(hypRegions_eq H.toIsRegIso hph b).1,
        hypPart_eq H.toIsRegIso hph b, (hypRegions_eq H.toIsRegIso hph b).2⟩
      not_isBTZLike := fun x hx L' _ C' => ?_
      isPositiveGlue_iff := hg.trans ?_
      isPositive_iff := hp.trans decide_eq_true_iff }
  · obtain ⟨C₀, b, h₀, hT₀⟩ := exists_apexLink hT hx
    have h := PosposBothAssembly.not_isBTZLike hx h₀ hT₀ L' inferInstance C'
    exact ⟨fun hC => ⟨⟨b, (h.1 hC).1⟩, (h.1 hC).2⟩, h.2⟩
  · rw [decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h hl0.symm, le_of_lt⟩

/-- **DEC-314 (a) on the same surface**: the two de Sitter regions are each adjacent to the two
hyperbolic regions, along `circ b` and `T̄ '' circ b`, each with one singular point. -/
theorem Assembled.adjacent {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {D : CutChart C baseU} {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ}
    {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)} (h : Assembled D hζ l Ψ)
    (b : Bool) :
    IsAdjacentAlong (Sbar D hζ) (Ψ '' DI hζ l) ((Sbar D hζ).hypPart b) (circ D hζ Ψ b) ∧
      circ D hζ Ψ b ∩ (Sbar D hζ).sing = {apex₁ D hζ b} ∧
      IsAdjacentAlong (Sbar D hζ) (Ψ '' DJ hζ l) ((Sbar D hζ).hypPart b)
        (Tbar D hζ '' circ D hζ Ψ b) ∧
      Tbar D hζ '' circ D hζ Ψ b ∩ (Sbar D hζ).sing = {apex₂ D hζ b} :=
  (adjacent_spec h.isFullIso h.hasType).1 b

/-- **T-bbs-pospos-both-assembly**, for every `ζ > 0` and `λ ≠ 0`: one link `C` of `P_λ` at `−u₀`
(lifted holonomy `δ² g`, `g` the lift with a fixed point of the parabolic `gammaPar λ`), one cut
chart `D` and one `Ψ` for which every clause of `Assembled` holds; `Ψ` is on each copy an
HS-isomorphism `Φ` of the surgered surface onto the completed one minus `{x̄, ȳ}`. -/
theorem pospos_both_assembly {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl0 : l ≠ 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L)
      (θ : TpHS xPt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (Dv : ℝ → ℝ) (g : GTilde), IsOrientedTangent xPt θ ∧
      (∀ t, linkCover xPt θ (g t) = gammaPar l • linkCover xPt θ t) ∧ (∃ y, g y = y) ∧
      (GammaLinkCircle.mk xPt cs hcs hL).IsLiftedDev θ E Dv (GTilde.delta ^ (2 : ℤ) * g) ∧
      ∃ (D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU)
        (Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ))
        (Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)),
        IsCopyIso D hζ l Φ ∧
        (∀ q : O hζ l, ∃ h : Φ q ∈ Y D hζ, Ψ (ι₁ hζ l q) = b₁ D hζ ⟨Φ q, h⟩ ∧
          Ψ (ι₂ hζ l q) = b₂ D hζ ⟨Φ q, h⟩) ∧
        Assembled D hζ l Ψ := by
  obtain ⟨L, _, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h, h1, h2, -, -, D, -, -, -, -, -, -, -, -,
    -, -, Φ, Ψ, HΦ, b1, b2, b3, b4, b5, b6⟩ := pospos_both_complete hζ hl0
  refine ⟨L, inferInstance, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h, D, Φ, Ψ, HΦ, b5,
    assembled hl0 ⟨⟨b1, b2, b3⟩, b4, b6⟩ ?_⟩
  rcases lt_or_gt_of_ne hl0 with hl | hl
  · rw [decide_eq_true hl]; exact h1.2 hl
  · rw [decide_eq_false hl.not_gt]; exact h2.2 hl

/-- **Instance** `ζ = 1`: at `λ = −1`, one `S̄₂` with every clause, causal, not positive in the
convention of record (`IsPositiveGlue`), positive in the library's (`IsPositive`); at `λ = 1`, one
with every clause, not causal, positive in the convention of record, not in the library's. -/
theorem both_assembly_one_instance :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Ψ : OpenPartialHomeomorph (S₂Space one_pos (-1)) (SbarSpace D one_pos)),
      Assembled D one_pos (-1) Ψ ∧ (Sbar D one_pos).IsCausal ∧ ¬ (Sbar D one_pos).IsPositiveGlue ∧
        (Sbar D one_pos).IsPositive) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Ψ : OpenPartialHomeomorph (S₂Space one_pos 1) (SbarSpace D one_pos)),
      Assembled D one_pos 1 Ψ ∧ ¬ (Sbar D one_pos).IsCausal ∧ (Sbar D one_pos).IsPositiveGlue ∧
        ¬ (Sbar D one_pos).IsPositive := by
  have h₁ : (-1 : ℝ) < -Real.tanh (1 / 4) := by
    have := Pospos.tanh_quarter_one_lt_one
    linarith
  have h₂ : ¬ (1 : ℝ) < -Real.tanh (1 / 4) := by
    have := Pospos.tanh_quarter_pos (ζ := 1) one_pos
    linarith
  constructor
  · obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, D, -, Ψ, -, -, h⟩ :=
      pospos_both_assembly one_pos (by norm_num : (-1 : ℝ) ≠ 0)
    exact ⟨L, inferInstance, _, D, Ψ, h, h.isCausal_iff.2 h₁,
      fun hp => absurd (h.isPositiveGlue_iff.1 hp) (by norm_num),
      h.isPositive_iff.2 (by norm_num)⟩
  · obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, D, -, Ψ, -, -, h⟩ :=
      pospos_both_assembly one_pos (by norm_num : (1 : ℝ) ≠ 0)
    exact ⟨L, inferInstance, _, D, Ψ, h, fun hc => h₂ (h.isCausal_iff.1 hc),
      h.isPositiveGlue_iff.2 one_pos, fun hp => absurd (h.isPositive_iff.1 hp) (by norm_num)⟩

end Assembly

end PosposBothAssembly

end GX
