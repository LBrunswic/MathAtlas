import GX.BBS.ExtensionOrder
import GX.BBS.KStructureFamilyGlue
import GX.BBS.RestrictOpen

/-!
# BBS § 6.5, the union of an increasing sequence of Cauchy extensions (κ = −1, any class `P ⊆ extensionTargets`): the localisation of the causal relations on a directed open cover, the forced Causality of an extension, the glued union with its Causality, and the clauses of the image surface it inherits

Target `T-bbs-s6-extension-seq-union` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N28 §§ 1–2; DEC-213, DEC-214, DEC-279). No ledger label of its own:
nothing is marked; `bbsprop:extension1` stays open (the Cauchy clause of the union and the
sequence bound `SeqBound` are T-bbs-s6-extension-seq). Imports the strict
`GX.BBS.ExtensionOrder`, `GX.BBS.KStructureFamilyGlue` and `GX.BBS.RestrictOpen` only (lean-causal
through them, DEC-33). 0 `sorry`, standard axioms only.

> Now, any totally ordered subset $A$ of $\overline{\mathcal M}$ admits an upper bound in $A$:
> the inverse limit of (representants of) the elements of $A$. (`colI_v1.tex` l.2672–2674)

## Main declarations

* § 1 (i), every κ, **the localisation of the causal relations on a directed open cover**:
  `GX.exists_mem_forall_of_directedOn` (a curve continuous on `[0, 1]` lies in one member, by
  compactness of its image), `GX.curveJoin_exists_of_directedOn`,
  `GX.transGen_curveJoin_exists_of_directedOn` (any class of curves continuous on `[0, 1]`: a
  finite chain of curves inside `⋃ 𝒰` lies inside one member of the directed `𝒰`), **`GX.SingularChartStructure.precausality_le_top_iff_of_directedOn`**,
  **`…precausality_lt_top_iff_of_directedOn`**: for a singular κ-structure `B` and a directed
  family `𝒰` of opens with `sSup 𝒰 = ⊤`, `B.precausality.le ⊤ x y` iff `B.precausality.le U x y`
  for some `U ∈ 𝒰`, and likewise for `lt`.
* § 2 (ii), **the Causality of an extension is forced**:
  `…eq_adsTimelikeCausality_of_toPrecausality` (every Causality `D` with
  `D.toPrecausality = B.precausality` equals `B.adsTimelikeCausality _`),
  **`…ExtensionFor.D_eq_adsParticleCausality`** (`P ⊆ extensionTargets`: `e.D` is the § 6
  Causality of `e.B`), `…ExtensionFor.eq_D_of_toPrecausality` (every κ and class: every Causality
  of `e.N` extending `e.B.precausality` is `e.D`, so `e.D` is a function of `(e.N, e.B)`).
* § 3 the sequence case of `ofSeq`: `GX.SeqGlue.ofSeq_O_mono`, `…directedOn_range_ofSeq_O`,
  `…sSup_range_ofSeq_O` (the ranges of the `ι n` form an increasing open cover);
  `GX.SingularChartStructure.transGen_curveJoin_range_ι_iff` (a chain inside `range ι i` of a
  family gluing is the image of a chain of the piece `i`), `…isCurve_familyGlue_pullback` (a
  curve inside `range ι i` is the image of a curve of the piece).
* § 4 (iii), κ = −1, `e : ℕ → ExtensionFor P A C S` monotone, `P ⊆ extensionTargets`: the chosen
  morphisms `…ExtensionFor.seqMor` (`seqMor_spec`), the glued data `…ExtensionFor.seqData`, the
  glued structure `…ExtensionFor.seqStructure` (`seqGlue`, `isFamilyIso_ofSeq`),
  `…seqUnion_t2Space`, `…seqUnion_secondCountable`, `…seqStructure_isParticleStructure`, its
  Causality `…ExtensionFor.seqCausality` (`adsTimelikeCausality`), the embedding
  `…ExtensionFor.seqI := ι 0 ∘ (e 0).i` with `…seqι_comp_i` (`ι n ∘ (e n).i = seqI`),
  `…isIsometricEmbedding_seqι` (every `n`, no non-emptiness hypothesis), `…isIsometricEmbedding_seqI`,
  `…isEMorphism_seqι` (the `ι n` carry the members' Causalities).
* § 5 (iv), through the chain lemmas `…seqStructure_range_iff`, `…seqStructure_exists_range`,
  `…seqStructure_top_iff`, `…seqStructure_top_iff₂`: **`…ExtensionFor.seqStructure_le_top_iff`**, **`…seqStructure_lt_top_iff`** (the union's
  relations are the directed union of the members' relations carried by `ι n`),
  **`…seqCausality_isCausal`** (causal if every member is), **`…seqCausality_isAcausal_image`**,
  **`…seqCausality_isAchronal_image`** (`i(S)` acausal and achronal for the union's Causality),
  **`…seqStructure_isAcausal_image`** (`i(S)` acausal for FutPast's curves),
  **`…seqStructure_isSpacelikeSurface_image`** (a space-like surface, through `ι 0`; closed
  because every `ι n⁻¹(i(S)) = (e n).i(S)` is).
* § 6 instances.

## Hypothesis checklist

| roadmap (N28 §§ 1–2) | here |
|---|---|
| (i) `B` singular κ-structure, `𝒰` directed, `sSup 𝒰 = ⊤` | ✓ every κ, every structure; the curve lemma for any class of curves continuous on `[0, 1]` |
| (ii) `D.toPrecausality = B.precausality` ⇒ `D = B.adsTimelikeCausality _` | ✓ for `B.HasTimelikeLines` (every particle structure) |
| (iii) `e` monotone, chosen `j n` | ✓ `Monotone e`; `seqMor` chooses the witnesses of `e n ≤ e (n + 1)` |
| (iii) T2, second countable, particle | ✓ from `P ⊆ extensionTargets` |
| (iii) each `ι n` an isometric embedding | ✓ no `Nonempty` hypothesis (an empty `M` forces every `N n` and the union empty) |
| (iv) causal if every member is | ✓ hypothesis `∀ n, (e n).D.IsCausal` for that clause only |
| (iv) `i(S)` acausal, achronal, `B`-acausal, space-like surface | ✓ no further hypothesis |

## Instances

(i): in `ũAdS₃` the opens `{θ < n}` are directed and cover (`GX.adsThetaLt_directedOn`,
`GX.adsThetaLt_sSup`, `GX.adsCover_le_top_iff_thetaLt`); on the union of the `{θ < n}` of
KStructureFamilyGlue, `GX.adsSeq_le_top_iff`. (ii): `GX.adsSeq_causality_eq` (on that union),
`GX.adsStaticExtVal_D_eq` (on an extension). (iii)–(iv): the constant sequence of
`GX.adsStaticExtVal` (`GX.adsStaticConstSeq`, `GX.adsStaticConstSeq_monotone`; the class
hypothesis `hP` is `fun _ _ _ _ h => h` for `P = extensionTargets`): its union is in
`extensionTargets` (`GX.adsStaticConstSeq_extensionTargets`), causal
(`GX.adsStaticConstSeq_isCausal`, every member causal by `adsCoverCausality_restrict_isCausal`),
with `i(S)` acausal and achronal for its Causality, acausal for FutPast's curves and a space-like
surface (`GX.adsStaticConstSeq_image_clauses`). The same three clauses on a non-constant sequence,
`GX.adsStaticStepSeq` (`adsStaticExtId`, then `adsStaticExtVal` forever; monotone,
`GX.adsStaticStepSeq_monotone`, first step strict, `GX.adsStaticStepSeq_lt`; every member causal,
`GX.adsStaticStepSeq_isCausal_mem`): `GX.adsStaticStepSeq_extensionTargets`,
`GX.adsStaticStepSeq_isCausal`, `GX.adsStaticStepSeq_image_clauses`.

## SCOPE (disclosed)

* Not here: the Cauchy clause of the union (`D.IsCauchySurface (i '' S)`, through lean-causal's
  `isCauchySurfaceOn_sSup_of_directedOn`), hence the union as an element of `ExtensionFor` and
  `SeqBound` (T-bbs-s6-extension-seq, DEC-279's class `extensionTargets ∧ D.IsCausal`).
* **Instances are eventually constant.** `adsStaticStepSeq` has one strict step and is then
  constant, so its union is isomorphic to its member `adsStaticExtVal`; a strictly increasing
  infinite instance needs Cauchy embeddings for `Set.inclusion` between nested static domains,
  left to a later target.
* `seqMor` is a choice (`Classical.choose`) of the witnesses of `e n ≤ e (n + 1)`; every statement
  holds for that choice (the coincide lemma makes it unique, `ExtensionZorn.mor_unique`, not used).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through the
strict `GX` modules imported.
-/

noncomputable section

open Set Filter Topology Relation Function

universe u

namespace GX

/-! ## 1. (i) Localisation on a directed open cover -/

section Localise

variable {M : Type*} [TopologicalSpace M]

/-- **One curve lies in one member of a directed open cover**: a curve continuous on `[0, 1]` has
a compact image, covered by finitely many members, hence by one. -/
theorem exists_mem_forall_of_directedOn {γ : ℝ → M} (hγ : ContinuousOn γ (Icc (0 : ℝ) 1))
    {𝒰 : Set (TopologicalSpace.Opens M)} (h𝒰 : DirectedOn (· ≤ ·) 𝒰) (hcov : sSup 𝒰 = ⊤) :
    ∃ U ∈ 𝒰, ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := by
  have hK : IsCompact (γ '' Icc (0 : ℝ) 1) := isCompact_Icc.image_of_continuousOn hγ
  have hx : γ 0 ∈ (sSup 𝒰 : TopologicalSpace.Opens M) := by rw [hcov]; trivial
  rw [TopologicalSpace.Opens.mem_sSup] at hx
  obtain ⟨U₀, hU₀, -⟩ := hx
  haveI : Nonempty 𝒰 := ⟨⟨U₀, hU₀⟩⟩
  have hsub : γ '' Icc (0 : ℝ) 1 ⊆ ⋃ U : 𝒰, ((U : TopologicalSpace.Opens M) : Set M) := by
    intro z _
    have hz : z ∈ (sSup 𝒰 : TopologicalSpace.Opens M) := by rw [hcov]; trivial
    rw [TopologicalSpace.Opens.mem_sSup] at hz
    obtain ⟨U, hU, hzU⟩ := hz
    exact mem_iUnion.2 ⟨⟨U, hU⟩, hzU⟩
  have hdir : Directed (· ⊆ ·) fun U : 𝒰 => ((U : TopologicalSpace.Opens M) : Set M) := by
    intro U V
    obtain ⟨W, hW, hUW, hVW⟩ := h𝒰 U U.2 V V.2
    exact ⟨⟨W, hW⟩, hUW, hVW⟩
  obtain ⟨⟨U, hU⟩, hKU⟩ := hK.elim_directed_cover _ (fun U => U.1.isOpen) hsub hdir
  exact ⟨U, hU, fun s hs => hKU (mem_image_of_mem γ hs)⟩

/-- **A curve of `Γ` joining `x` to `y` lies in one member of a directed open cover.** -/
theorem curveJoin_exists_of_directedOn {Γ : (ℝ → M) → Prop}
    (hΓ : ∀ γ, Γ γ → ContinuousOn γ (Icc (0 : ℝ) 1)) {𝒰 : Set (TopologicalSpace.Opens M)}
    (h𝒰 : DirectedOn (· ≤ ·) 𝒰) (hcov : sSup 𝒰 = ⊤) {x y : M}
    (h : CurveJoin Γ univ x y) : ∃ U ∈ 𝒰, CurveJoin Γ U x y := by
  obtain ⟨γ, hγ, -, h0, h1⟩ := h
  obtain ⟨U, hU, hγU⟩ := exists_mem_forall_of_directedOn (hΓ γ hγ) h𝒰 hcov
  exact ⟨U, hU, γ, hγ, hγU, h0, h1⟩

/-- **(i), the chain form**: a finite chain of curves of `Γ` lies inside one member of a directed
open cover. -/
theorem transGen_curveJoin_exists_of_directedOn {Γ : (ℝ → M) → Prop}
    (hΓ : ∀ γ, Γ γ → ContinuousOn γ (Icc (0 : ℝ) 1)) {𝒰 : Set (TopologicalSpace.Opens M)}
    (h𝒰 : DirectedOn (· ≤ ·) 𝒰) (hcov : sSup 𝒰 = ⊤) {x y : M}
    (h : TransGen (CurveJoin Γ univ) x y) : ∃ U ∈ 𝒰, TransGen (CurveJoin Γ U) x y := by
  induction h with
  | single hab =>
    obtain ⟨U, hU, h'⟩ := curveJoin_exists_of_directedOn hΓ h𝒰 hcov hab
    exact ⟨U, hU, TransGen.single h'⟩
  | tail _ hbc ih =>
    obtain ⟨U, hU, hU'⟩ := ih
    obtain ⟨V, hV, hV'⟩ := curveJoin_exists_of_directedOn hΓ h𝒰 hcov hbc
    obtain ⟨W, hW, hUW, hVW⟩ := h𝒰 U hU V hV
    exact ⟨W, hW, TransGen.tail (hU'.mono fun _ _ h => h.mono_set hUW) (hV'.mono_set hVW)⟩

namespace SingularChartStructure

variable {κ : ℝ}

/-- **(i) for `≤`**: for a directed family `𝒰` of opens covering `M`, `x ≤_⊤ y` iff `x ≤_U y` for
some `U ∈ 𝒰`. -/
theorem precausality_le_top_iff_of_directedOn (B : SingularKStructure κ M)
    {𝒰 : Set (TopologicalSpace.Opens M)} (h𝒰 : DirectedOn (· ≤ ·) 𝒰) (hcov : sSup 𝒰 = ⊤)
    {x y : M} : B.precausality.le ⊤ x y ↔ ∃ U ∈ 𝒰, B.precausality.le U x y := by
  refine ⟨fun h => ?_, fun ⟨U, _, h⟩ => B.precausality.le_mono le_top h⟩
  rw [precausality_le_iff, TopologicalSpace.Opens.coe_top] at h
  obtain ⟨U, hU, h'⟩ := transGen_curveJoin_exists_of_directedOn (fun γ hγ => hγ.1) h𝒰 hcov h
  exact ⟨U, hU, h'⟩

/-- **(i) for `≪`.** -/
theorem precausality_lt_top_iff_of_directedOn (B : SingularKStructure κ M)
    {𝒰 : Set (TopologicalSpace.Opens M)} (h𝒰 : DirectedOn (· ≤ ·) 𝒰) (hcov : sSup 𝒰 = ⊤)
    {x y : M} : B.precausality.lt ⊤ x y ↔ ∃ U ∈ 𝒰, B.precausality.lt U x y := by
  refine ⟨fun h => ?_, fun ⟨U, _, h⟩ => B.precausality.lt_mono le_top h⟩
  rw [precausality_lt_iff, TopologicalSpace.Opens.coe_top] at h
  obtain ⟨U, hU, h'⟩ := transGen_curveJoin_exists_of_directedOn (fun γ hγ => hγ.1) h𝒰 hcov h
  exact ⟨U, hU, h'⟩

end SingularChartStructure

end Localise

/-! ## 2. (ii) The Causality of an extension is forced -/

namespace SingularChartStructure

section Forced

variable {N : Type*} [TopologicalSpace N]

/-- **A Causality extending the precausality of a structure with time-like lines is
`adsTimelikeCausality`** (`Causality.ext`: the further fields are propositions). -/
theorem eq_adsTimelikeCausality_of_toPrecausality {B : SingularKStructure (-1) N}
    (hB : B.HasTimelikeLines) {D : Causal.Causality N} (hD : D.toPrecausality = B.precausality) :
    D = B.adsTimelikeCausality hB :=
  causality_eq_of_toPrecausality_eq hD

end Forced

namespace ExtensionFor

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}

/-- **(ii) The Causality of an extension is forced** (N28 § 1): for `P ⊆ extensionTargets`, `e.D`
is the § 6 Causality `adsParticleCausality` of `e.B`; the Cauchy clause pins its precausality. -/
theorem D_eq_adsParticleCausality
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    (e : ExtensionFor P A C S) : e.D = e.B.adsParticleCausality (hP _ _ _ e.mem).2.2 :=
  eq_adsTimelikeCausality_of_toPrecausality _ e.isCauchy.2.2.1

/-- **`D` is a function of `(N, B)`** (every κ, every class): every Causality of `e.N` extending
`e.B.precausality` is `e.D`. -/
theorem eq_D_of_toPrecausality {κ : ℝ}
    {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop}
    {A : SingularKStructure κ M} (e : ExtensionFor P A C S) {D' : Causal.Causality e.N}
    (h : D'.toPrecausality = e.B.precausality) : D' = e.D :=
  causality_eq_of_toPrecausality_eq (h.trans e.isCauchy.2.2.1.symm)

end ExtensionFor

end SingularChartStructure

/-! ## 3. The sequence cover, and chains inside one piece of a family gluing -/

namespace SeqGlue

variable {N : ℕ → Type u} {f : ∀ n, N n → N (n + 1)} [∀ n, TopologicalSpace (N n)]
  (hf : ∀ n, IsOpenEmbedding (f n))

/-- The images `ι n (N n)` increase. -/
theorem ofSeq_O_mono : Monotone (ofSeq hf).O := by
  intro m n h
  rintro _ ⟨x, rfl⟩
  exact ⟨map f h x, congrFun (ofSeq_ι_comp_map hf h) x⟩

/-- The images `ι n (N n)` form a directed family. -/
theorem directedOn_range_ofSeq_O : DirectedOn (· ≤ ·) (range (ofSeq hf).O) := by
  exact directedOn_range.2 (ofSeq_O_mono hf).directed_le

/-- The images `ι n (N n)` cover the union. -/
theorem sSup_range_ofSeq_O : sSup (range (ofSeq hf).O) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨n, hn⟩ := (ofSeq hf).mem_O z
  exact TopologicalSpace.Opens.mem_sSup.2 ⟨_, ⟨n, rfl⟩, hn⟩

end SeqGlue

namespace SingularChartStructure

section Piece

variable {κ : ℝ} {I : Type*} {M : I → Type*} [∀ i, TopologicalSpace (M i)]
  {D : Causal.CBG.FamilyGlueData I M} {A : ∀ i, SingularKStructure κ (M i)}

/-- **A chain inside `ι i (M i)` is the image of a chain of the piece `i`** (`ι i` an isomorphism
onto its open image, `isIso_familyGlue_ι`). -/
theorem transGen_curveJoin_range_ι_iff (hA : IsFamilyIso D A) {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant κ R) (i : I) (x y : M i) :
    TransGen (CurveJoin ((familyGlue A hA).IsCurve R) (range (D.ι i))) (D.ι i x) (D.ι i y) ↔
      TransGen (CurveJoin ((A i).IsCurve R) univ) x y := by
  haveI : Nonempty (M i) := ⟨x⟩
  set ψ := (D.isOpenEmbedding_ι i).toOpenPartialHomeomorph (D.ι i)
  have hψ : (A i).IsIso (familyGlue A hA) ψ := isIso_familyGlue_ι hA i
  have hcoe : (ψ : M i → D.Glued) = D.ι i := IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
  have hsrc : ψ.source = univ := IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have hV : (univ : Set (M i)) ⊆ ψ.source := by rw [hsrc]
  have himg : ψ '' univ = range (D.ι i) := by rw [image_univ, hcoe]
  constructor
  · intro h
    rw [← himg, ← hcoe] at h
    have := hψ.transGen_curveJoin_symm hR hV h
    rwa [ψ.left_inv (hV trivial), ψ.left_inv (hV trivial)] at this
  · intro h
    have := hψ.transGen_curveJoin hR hV (U := range (D.ι i))
      (fun z _ => by rw [hcoe]; exact mem_range_self z) h
    rwa [hcoe] at this

/-- **A curve of the gluing inside `ι i (M i)` pulls back to a curve of the piece `i`.** -/
theorem isCurve_familyGlue_pullback (hA : IsFamilyIso D A) {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant κ R) (i : I) {γ : ℝ → D.Glued} (hγ : (familyGlue A hA).IsCurve R γ)
    (hγi : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range (D.ι i)) :
    ∃ δ : ℝ → M i, (A i).IsCurve R δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, D.ι i (δ s) = γ s := by
  haveI : Nonempty (M i) := by
    obtain ⟨x, -⟩ := hγi 0 ⟨le_rfl, zero_le_one⟩
    exact ⟨x⟩
  set ψ := (D.isOpenEmbedding_ι i).toOpenPartialHomeomorph (D.ι i)
  have hψ : (A i).IsIso (familyGlue A hA) ψ := isIso_familyGlue_ι hA i
  have hcoe : (ψ : M i → D.Glued) = D.ι i := IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _
  have hsrc : ψ.source = univ := IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have hV : (univ : Set (M i)) ⊆ ψ.source := by rw [hsrc]
  have himg : ψ '' univ = range (D.ι i) := by rw [image_univ, hcoe]
  obtain ⟨hc, hv⟩ := hψ.isCurve_symm_comp hR hV hγ (fun s hs => by rw [himg]; exact hγi s hs)
  refine ⟨ψ.symm ∘ γ, hc, fun s hs => ?_⟩
  have := (hv s hs).2
  rw [hcoe] at this
  exact this

end Piece

/-! ## 4. (iii) The union of an increasing sequence of extensions -/

namespace ExtensionFor

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  {e : ℕ → ExtensionFor P A C S} (he : Monotone e)

/-- **The chosen morphisms** `j n : e n → e (n + 1)`: a witness of `e n ≤ e (n + 1)`. -/
def seqMor (n : ℕ) : (e n).N → (e (n + 1)).N :=
  Classical.choose (he (Nat.le_succ n))

theorem seqMor_spec (n : ℕ) :
    (e n).B.IsCauchyEmbeddingFor (e (n + 1)).B (e n).D (e (n + 1)).D (seqMor he n)
        ((e n).i '' S) ∧ seqMor he n ∘ (e n).i = (e (n + 1)).i :=
  Classical.choose_spec (he (Nat.le_succ n))

theorem seqMor_isIsoEmbedding (n : ℕ) : (e n).B.IsIsoEmbedding (e (n + 1)).B (seqMor he n) :=
  (seqMor_spec he n).1.1

/-- **The gluing data of the union** (`SeqGlue.ofSeq` of the chosen morphisms). -/
abbrev seqData : Causal.CBG.FamilyGlueData ℕ fun n => (e n).N :=
  SeqGlue.ofSeq fun n => (seqMor_isIsoEmbedding he n).isOpenEmbedding

/-- **The singular AdS structure of the union** (`SeqGlue.seqGlue`, through `isFamilyIso_ofSeq`). -/
def seqStructure : SingularKStructure (-1) (seqData he).Glued :=
  SeqGlue.seqGlue (A := fun n => (e n).B) (seqMor_isIsoEmbedding he)

/-- **The embedding of `M` in the union**: `ι 0 ∘ (e 0).i`. -/
def seqI : M → (seqData he).Glued := (seqData he).ι 0 ∘ (e 0).i

variable (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
  (D : Causal.Causality N), P N B D → extensionTargets N B D)

include hP in
/-- **The union is Hausdorff.** -/
theorem seqUnion_t2Space : T2Space (seqData he).Glued := by
  haveI : ∀ n, T2Space (e n).N := fun n => (hP _ _ _ (e n).mem).1
  exact SeqGlue.t2Space_ofSeq _

include hP in
/-- **The union is second countable.** -/
theorem seqUnion_secondCountable : SecondCountableTopology (seqData he).Glued := by
  haveI : ∀ n, SecondCountableTopology (e n).N := fun n => (hP _ _ _ (e n).mem).2.1
  exact SeqGlue.secondCountableTopology_ofSeq _

include hP in
/-- **The union is a particle structure.** -/
theorem seqStructure_isParticleStructure : (seqStructure he).IsParticleStructure := by
  exact IsParticleStructure.familyGlue (SeqGlue.isFamilyIso_ofSeq (A := fun n => (e n).B)
    (seqMor_isIsoEmbedding he)) fun n => (hP _ _ _ (e n).mem).2.2

/-- **The Causality of the union** (forced, (ii)): the § 6 Causality of the glued structure. -/
def seqCausality : Causal.Causality (seqData he).Glued :=
  (seqStructure he).adsParticleCausality (seqStructure_isParticleStructure he hP)

/-- **The union is in the class of record** `extensionTargets`. -/
theorem seqUnion_extensionTargets :
    extensionTargets (seqData he).Glued (seqStructure he) (seqCausality he hP) := by
  haveI := seqUnion_t2Space he hP
  haveI := seqUnion_secondCountable he hP
  exact ⟨inferInstance, inferInstance, seqStructure_isParticleStructure he hP⟩

/-- The composites of the chosen morphisms commute with the embeddings of `M`. -/
theorem seqMap_comp_i {m n : ℕ} (h : m ≤ n) :
    SeqGlue.map (seqMor he) h ∘ (e m).i = (e n).i := by
  induction n, h using Nat.le_induction with
  | base => funext x; exact SeqGlue.map_self _ m _
  | succ n hmn ih =>
    funext x
    rw [comp_apply, SeqGlue.map_succ _ hmn]
    have h1 : SeqGlue.map (seqMor he) hmn ((e m).i x) = (e n).i x := congrFun ih x
    rw [h1]
    exact congrFun (seqMor_spec he n).2 x

/-- **`ι n ∘ (e n).i = i`** for every `n`. -/
theorem seqι_comp_i (n : ℕ) : (seqData he).ι n ∘ (e n).i = seqI he := by
  rw [seqI, ← seqMap_comp_i he (Nat.zero_le n), ← Function.comp_assoc, SeqGlue.ofSeq_ι_comp_map]

/-- **Each `ι n` is an isometric embedding** (no non-emptiness hypothesis: an empty `M` forces
every `N n`, and the union, to be empty). -/
theorem isIsometricEmbedding_seqι (n : ℕ) :
    (e n).B.IsIsometricEmbedding (seqStructure he) ((seqData he).ι n) := by
  by_cases hM : Nonempty M
  · haveI : Nonempty (e n).N := ⟨(e n).i hM.some⟩
    exact isIsometricEmbedding_familyGlue_ι (A := fun n => (e n).B)
      (SeqGlue.isFamilyIso_ofSeq (A := fun n => (e n).B) (seqMor_isIsoEmbedding he)) n
  · haveI : IsEmpty M := not_nonempty_iff.1 hM
    have hE : ∀ k, IsEmpty (e k).N := fun k => by
      obtain ⟨ψ, -, -, -⟩ := (e k).isCauchy.1
      exact ⟨fun y => isEmptyElim (ψ.symm y)⟩
    haveI := hE n
    haveI : IsEmpty (seqData he).Glued := ⟨fun z => by
      obtain ⟨k, x, -⟩ := (seqData he).exists_ι z
      exact (hE k).elim x⟩
    refine ⟨(Homeomorph.empty : (e n).N ≃ₜ (seqData he).Glued).toOpenPartialHomeomorph,
      by simp, funext fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- **`i` is an isometric embedding** of `M` into the union. -/
theorem isIsometricEmbedding_seqI : A.IsIsometricEmbedding (seqStructure he) (seqI he) := by
  exact (isIsometricEmbedding_seqι he 0).comp (e 0).isCauchy.1

/-- **The `ι n` carry the members' Causalities** (lean-causal's `IsEMorphism`). -/
theorem isEMorphism_seqι (n : ℕ) :
    Causal.IsEMorphism (e n).D (seqCausality he hP) ((seqData he).ι n) := by
  exact (isIsometricEmbedding_seqι he n).isEMorphism (e n).isCauchy.2.2.1 rfl

/-- **`ι n⁻¹(i(S)) = (e n).i(S)`.** -/
theorem preimage_seqι_image (n : ℕ) : (seqData he).ι n ⁻¹' (seqI he '' S) = (e n).i '' S := by
  rw [← seqι_comp_i he n, image_comp, preimage_image_eq _ ((seqData he).injective_ι n)]

/-! ## 5. (iv) The relations of the union and the clauses of `i(S)` -/

/-- The chains of the union inside `ι n (N n)` are those of `e n`. -/
theorem seqStructure_range_iff {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R) (n : ℕ)
    (x y : (e n).N) :
    TransGen (CurveJoin ((seqStructure he).IsCurve R) (range ((seqData he).ι n)))
        ((seqData he).ι n x) ((seqData he).ι n y) ↔
      TransGen (CurveJoin ((e n).B.IsCurve R) univ) x y :=
  transGen_curveJoin_range_ι_iff (A := fun n => (e n).B)
    (SeqGlue.isFamilyIso_ofSeq (A := fun n => (e n).B) (seqMor_isIsoEmbedding he)) hR n x y

/-- A chain of the union lies inside one `ι n (N n)`. -/
theorem seqStructure_exists_range {R : KAmb 2 → KAmb 2 → Prop} {z w : (seqData he).Glued}
    (h : TransGen (CurveJoin ((seqStructure he).IsCurve R) univ) z w) :
    ∃ n, TransGen (CurveJoin ((seqStructure he).IsCurve R) (range ((seqData he).ι n))) z w := by
  obtain ⟨U, ⟨n, rfl⟩, hU⟩ := transGen_curveJoin_exists_of_directedOn (fun γ hγ => hγ.1)
    (SeqGlue.directedOn_range_ofSeq_O _) (SeqGlue.sSup_range_ofSeq_O _) h
  exact ⟨n, hU⟩

/-- The relations of the union, as chains (both relations at once). -/
theorem seqStructure_top_iff {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R)
    {z w : (seqData he).Glued} :
    TransGen (CurveJoin ((seqStructure he).IsCurve R) univ) z w ↔ ∃ n, ∃ x y : (e n).N,
      (seqData he).ι n x = z ∧ (seqData he).ι n y = w ∧
        TransGen (CurveJoin ((e n).B.IsCurve R) univ) x y := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := seqStructure_exists_range he h
    obtain ⟨x, rfl⟩ := transGen_curveJoin_mem_left hn
    obtain ⟨y, rfl⟩ := transGen_curveJoin_mem_right hn
    exact ⟨n, x, y, rfl, rfl, (seqStructure_range_iff he hR n x y).1 hn⟩
  · rintro ⟨n, x, y, rfl, rfl, h⟩
    exact ((seqStructure_range_iff he hR n x y).2 h).mono fun _ _ h' => h'.mono_set (subset_univ _)

/-- Two chains of the union, one each way, lie in one `N n`. -/
theorem seqStructure_top_iff₂ {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R)
    {z w : (seqData he).Glued} (h₁ : TransGen (CurveJoin ((seqStructure he).IsCurve R) univ) z w)
    (h₂ : TransGen (CurveJoin ((seqStructure he).IsCurve R) univ) w z) :
    ∃ n, ∃ x y : (e n).N, (seqData he).ι n x = z ∧ (seqData he).ι n y = w ∧
      TransGen (CurveJoin ((e n).B.IsCurve R) univ) x y ∧
        TransGen (CurveJoin ((e n).B.IsCurve R) univ) y x := by
  obtain ⟨n, hn⟩ := seqStructure_exists_range he h₁
  obtain ⟨m, hm⟩ := seqStructure_exists_range he h₂
  have hmono := SeqGlue.ofSeq_O_mono (fun n => (seqMor_isIsoEmbedding he n).isOpenEmbedding)
  have hn' := hn.mono fun _ _ h' => h'.mono_set (hmono (le_max_left n m))
  have hm' := hm.mono fun _ _ h' => h'.mono_set (hmono (le_max_right n m))
  obtain ⟨x, rfl⟩ := transGen_curveJoin_mem_left hn'
  obtain ⟨y, rfl⟩ := transGen_curveJoin_mem_right hn'
  exact ⟨max n m, x, y, rfl, rfl, (seqStructure_range_iff he hR _ x y).1 hn',
    (seqStructure_range_iff he hR _ y x).1 hm'⟩

/-- **(iv) for `≤`**: the union's `≤_⊤` is the directed union of the members' `≤_⊤` carried by
`ι n`. -/
theorem seqStructure_le_top_iff {z w : (seqData he).Glued} :
    (seqStructure he).precausality.le ⊤ z w ↔ ∃ n, ∃ x y : (e n).N, (seqData he).ι n x = z ∧
      (seqData he).ι n y = w ∧ (e n).B.precausality.le ⊤ x y := by
  rw [precausality_le_iff, TopologicalSpace.Opens.coe_top]
  simp only [precausality_le_iff, TopologicalSpace.Opens.coe_top]
  exact seqStructure_top_iff he (isKInvariant_kle (-1))

/-- **(iv) for `≪`.** -/
theorem seqStructure_lt_top_iff {z w : (seqData he).Glued} :
    (seqStructure he).precausality.lt ⊤ z w ↔ ∃ n, ∃ x y : (e n).N, (seqData he).ι n x = z ∧
      (seqData he).ι n y = w ∧ (e n).B.precausality.lt ⊤ x y := by
  rw [precausality_lt_iff, TopologicalSpace.Opens.coe_top]
  simp only [precausality_lt_iff, TopologicalSpace.Opens.coe_top]
  exact seqStructure_top_iff he (isKInvariant_klt (-1))

/-- **The union is causal if every member is.** -/
theorem seqCausality_isCausal (hc : ∀ n, (e n).D.IsCausal) : (seqCausality he hP).IsCausal := by
  intro z w h₁ h₂
  obtain ⟨n, x, y, rfl, rfl, hxy, hyx⟩ := seqStructure_top_iff₂ he (isKInvariant_kle (-1))
    (le_iff_of_toPrecausality (C := seqCausality he hP) rfl ⊤ z w |>.1 h₁)
    (le_iff_of_toPrecausality (C := seqCausality he hP) rfl ⊤ w z |>.1 h₂)
  have hC := (e n).isCauchy.2.2.1
  rw [hc n ((le_iff_of_toPrecausality hC ⊤ x y).2 hxy) ((le_iff_of_toPrecausality hC ⊤ y x).2 hyx)]

/-- **`i(S)` is acausal for the union's Causality.** -/
theorem seqCausality_isAcausal_image : (seqCausality he hP).IsAcausal (seqI he '' S) := by
  intro a ha b hb hab
  obtain ⟨n, x, y, rfl, rfl, hxy⟩ := (seqStructure_le_top_iff he).1 hab
  have hx : x ∈ (e n).i '' S := by rw [← preimage_seqι_image he n]; exact ha
  have hy : y ∈ (e n).i '' S := by rw [← preimage_seqι_image he n]; exact hb
  have hC := (e n).isCauchy.2.2.1
  rw [(e n).isCauchy.2.2.2.2.2.1 x hx y hy (by rw [hC]; exact hxy)]

/-- **`i(S)` is achronal for the union's Causality.** -/
theorem seqCausality_isAchronal_image : (seqCausality he hP).IsAchronal (seqI he '' S) := by
  intro a ha b hb hab
  obtain ⟨n, x, y, rfl, rfl, hxy⟩ := (seqStructure_lt_top_iff he).1 hab
  have hx : x ∈ (e n).i '' S := by rw [← preimage_seqι_image he n]; exact ha
  have hy : y ∈ (e n).i '' S := by rw [← preimage_seqι_image he n]; exact hb
  have hC := (e n).isCauchy.2.2.1
  exact (e n).isCauchy.2.2.2.2.2.2.1 x hx y hy (by rw [hC]; exact hxy)

/-- **`i(S)` is acausal for FutPast's causal curves of the union.** -/
theorem seqStructure_isAcausal_image : (seqStructure he).IsAcausal (seqI he '' S) := by
  intro γ hγ _ h0 h1 hnt
  obtain ⟨U, ⟨n, rfl⟩, hγU⟩ := exists_mem_forall_of_directedOn hγ.1
    (SeqGlue.directedOn_range_ofSeq_O _) (SeqGlue.sSup_range_ofSeq_O _)
  obtain ⟨δ, hδ, hδγ⟩ := isCurve_familyGlue_pullback (A := fun n => (e n).B)
    (SeqGlue.isFamilyIso_ofSeq (A := fun n => (e n).B) (seqMor_isIsoEmbedding he))
    (isKInvariant_kle (-1)) n hγ hγU
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd0 : δ 0 ∈ (e n).i '' S := by
    rw [← preimage_seqι_image he n, mem_preimage]
    show (seqData he).ι n (δ 0) ∈ _
    rw [hδγ 0 i0]; exact h0
  have hd1 : δ 1 ∈ (e n).i '' S := by
    rw [← preimage_seqι_image he n, mem_preimage]
    show (seqData he).ι n (δ 1) ∈ _
    rw [hδγ 1 i1]; exact h1
  refine (e n).isCauchy.2.2.2.2.1 δ hδ (fun _ _ => trivial) hd0 hd1 ?_
  obtain ⟨s, hs, hne⟩ := hnt
  exact ⟨s, hs, fun h => hne (by rw [← hδγ s hs, ← hδγ 0 i0, h])⟩

/-- **`i(S)` is a space-like surface of the union** (through `ι 0`; closed because every
`ι n⁻¹(i(S)) = (e n).i(S)` is closed). -/
theorem seqStructure_isSpacelikeSurface_image :
    (seqStructure he).IsSpacelikeSurface (seqI he '' S) := by
  have hcl : IsClosed (seqI he '' S) := by
    rw [← isOpen_compl_iff, (seqData he).isOpen_iff]
    intro n
    rw [preimage_compl, preimage_seqι_image he n, isOpen_compl_iff]
    exact (e n).isCauchy.2.2.2.1.1
  obtain ⟨ψ, hs, hcoe, hI⟩ := isIsometricEmbedding_seqι he 0
  have himg : ψ '' ((e 0).i '' S) = seqI he '' S := by
    rw [hcoe, ← image_comp, seqι_comp_i]
  have := hI.isSpacelikeSurface_image (T := (e 0).i '' S) (by rw [hs]; exact subset_univ _)
    (e 0).isCauchy.2.2.2.1 (by rw [himg]; exact hcl)
  rwa [himg] at this

end ExtensionFor

end SingularChartStructure

/-! ## 6. Instances -/

section Instance

open AdSCover SeqGlue SingularChartStructure

/-- **Instance of (i) in `ũAdS₃`**: the opens `{θ < n}` are directed. -/
theorem adsThetaLt_directedOn : DirectedOn (· ≤ ·) (range adsThetaLt) :=
  directedOn_range.2 (monotone_nat_of_le_succ adsThetaLt_le).directed_le

/-- **Instance of (i) in `ũAdS₃`**: the opens `{θ < n}` cover `ũAdS₃`. -/
theorem adsThetaLt_sSup : sSup (range adsThetaLt) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt z.angle
  exact TopologicalSpace.Opens.mem_sSup.2 ⟨_, ⟨n, rfl⟩, hn⟩

/-- **(i) on `ũAdS₃`**: `x ≤_⊤ y` iff `x ≤_{θ < n} y` for some `n`. -/
theorem adsCover_le_top_iff_thetaLt {x y : AdSCover 2} :
    adsCoverStructure.precausality.le ⊤ x y ↔
      ∃ n : ℕ, adsCoverStructure.precausality.le (adsThetaLt n) x y := by
  rw [precausality_le_top_iff_of_directedOn _ adsThetaLt_directedOn adsThetaLt_sSup]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, h⟩; exact ⟨n, h⟩
  · rintro ⟨n, h⟩; exact ⟨_, ⟨n, rfl⟩, h⟩

/-- **(i) on the union of the `{θ < n}`** (`adsSeqStructure`, KStructureFamilyGlue): its cover by
the images of the `{θ < n}` is directed and exhausts it. -/
theorem adsSeq_le_top_iff {x y : (ofSeq fun n => (adsThetaLt_isIsoEmbedding n).isOpenEmbedding).Glued} :
    adsSeqStructure.precausality.le ⊤ x y ↔
      ∃ U ∈ range (ofSeq fun n => (adsThetaLt_isIsoEmbedding n).isOpenEmbedding).O,
        adsSeqStructure.precausality.le U x y :=
  precausality_le_top_iff_of_directedOn _ (directedOn_range_ofSeq_O _) (sSup_range_ofSeq_O _)

/-- **(ii) on the union of the `{θ < n}`**: a Causality extending its precausality is its § 6
Causality. -/
theorem adsSeq_causality_eq
    {D : Causal.Causality (ofSeq fun n => (adsThetaLt_isIsoEmbedding n).isOpenEmbedding).Glued}
    (hD : D.toPrecausality = adsSeqStructure.precausality) :
    D = adsSeqStructure.adsParticleCausality adsSeqStructure_isParticleStructure :=
  eq_adsTimelikeCausality_of_toPrecausality _ hD

/-- **(ii) on the static extension**: its Causality is the § 6 Causality of its structure. -/
theorem adsStaticExtVal_D_eq :
    adsStaticExtVal.D = adsStaticExtVal.B.adsParticleCausality adsStatic_extensionTargets_domain.2.2 :=
  ExtensionFor.D_eq_adsParticleCausality (fun _ _ _ _ h => h) adsStaticExtVal

/-- **The constant sequence of the static extension** (monotone, `monotone_const`). -/
def adsStaticConstSeq : ℕ → ExtensionFor extensionTargets adsStaticBaseStructure
    adsStaticBaseCausality adsStaticBaseSlice := fun _ => adsStaticExtVal

theorem adsStaticConstSeq_monotone : Monotone adsStaticConstSeq := monotone_const

/-- **(iii) on the constant sequence**: its union is in `extensionTargets` (Hausdorff, second
countable, a particle structure). -/
theorem adsStaticConstSeq_extensionTargets :
    extensionTargets _ (ExtensionFor.seqStructure adsStaticConstSeq_monotone)
      (ExtensionFor.seqCausality adsStaticConstSeq_monotone fun _ _ _ _ h => h) :=
  ExtensionFor.seqUnion_extensionTargets _ _

/-- **(iv) on the constant sequence, the causal clause**: every member is causal
(`adsCoverCausality_restrict_isCausal`), so the union is. -/
theorem adsStaticConstSeq_isCausal :
    (ExtensionFor.seqCausality adsStaticConstSeq_monotone fun _ _ _ _ h => h).IsCausal :=
  ExtensionFor.seqCausality_isCausal _ _ fun _ => adsCoverCausality_restrict_isCausal adsStaticDomain

/-- **(iv) on the constant sequence, the clauses of `i(S)`**: acausal and achronal for the union's
Causality, acausal for FutPast's curves, a space-like surface. -/
theorem adsStaticConstSeq_image_clauses :
    (ExtensionFor.seqCausality adsStaticConstSeq_monotone fun _ _ _ _ h => h).IsAcausal
        (ExtensionFor.seqI adsStaticConstSeq_monotone '' adsStaticBaseSlice) ∧
      (ExtensionFor.seqCausality adsStaticConstSeq_monotone fun _ _ _ _ h => h).IsAchronal
        (ExtensionFor.seqI adsStaticConstSeq_monotone '' adsStaticBaseSlice) ∧
      (ExtensionFor.seqStructure adsStaticConstSeq_monotone).IsAcausal
        (ExtensionFor.seqI adsStaticConstSeq_monotone '' adsStaticBaseSlice) ∧
      (ExtensionFor.seqStructure adsStaticConstSeq_monotone).IsSpacelikeSurface
        (ExtensionFor.seqI adsStaticConstSeq_monotone '' adsStaticBaseSlice) :=
  ⟨ExtensionFor.seqCausality_isAcausal_image _ _, ExtensionFor.seqCausality_isAchronal_image _ _,
    ExtensionFor.seqStructure_isAcausal_image _, ExtensionFor.seqStructure_isSpacelikeSurface_image _⟩

/-- **A non-constant sequence**: the identity of the marked sub-domain `W`, then its inclusion
into the static domain forever. Eventually constant; its first step is strict
(`adsStaticExtId_lt_adsStaticExtVal`, through `adsStatic_not_surjective`). -/
def adsStaticStepSeq : ℕ → ExtensionFor extensionTargets adsStaticBaseStructure
    adsStaticBaseCausality adsStaticBaseSlice
  | 0 => adsStaticExtId
  | _ + 1 => adsStaticExtVal

theorem adsStaticStepSeq_monotone : Monotone adsStaticStepSeq := by
  refine monotone_nat_of_le_succ fun n => ?_
  cases n with
  | zero => exact adsStaticExtId_lt_adsStaticExtVal.le
  | succ n => exact le_rfl

/-- **The first step is strict.** -/
theorem adsStaticStepSeq_lt : adsStaticStepSeq 0 < adsStaticStepSeq 1 :=
  adsStaticExtId_lt_adsStaticExtVal

/-- **Every member is causal** (restrictions of the causal `adsCoverCausality`). -/
theorem adsStaticStepSeq_isCausal_mem (n : ℕ) : (adsStaticStepSeq n).D.IsCausal := by
  cases n with
  | zero =>
    exact isCausal_restrict_toSubtype (adsCoverCausality_restrict_isCausal adsStaticDomain) _
  | succ n => exact adsCoverCausality_restrict_isCausal adsStaticDomain

/-- **(iii) on the non-constant sequence**: its union is in `extensionTargets`. -/
theorem adsStaticStepSeq_extensionTargets :
    extensionTargets _ (ExtensionFor.seqStructure adsStaticStepSeq_monotone)
      (ExtensionFor.seqCausality adsStaticStepSeq_monotone fun _ _ _ _ h => h) :=
  ExtensionFor.seqUnion_extensionTargets _ _

/-- **(iv) on the non-constant sequence, the causal clause.** -/
theorem adsStaticStepSeq_isCausal :
    (ExtensionFor.seqCausality adsStaticStepSeq_monotone fun _ _ _ _ h => h).IsCausal :=
  ExtensionFor.seqCausality_isCausal _ _ adsStaticStepSeq_isCausal_mem

/-- **(iv) on the non-constant sequence, the clauses of `i(S)`.** -/
theorem adsStaticStepSeq_image_clauses :
    (ExtensionFor.seqCausality adsStaticStepSeq_monotone fun _ _ _ _ h => h).IsAcausal
        (ExtensionFor.seqI adsStaticStepSeq_monotone '' adsStaticBaseSlice) ∧
      (ExtensionFor.seqCausality adsStaticStepSeq_monotone fun _ _ _ _ h => h).IsAchronal
        (ExtensionFor.seqI adsStaticStepSeq_monotone '' adsStaticBaseSlice) ∧
      (ExtensionFor.seqStructure adsStaticStepSeq_monotone).IsAcausal
        (ExtensionFor.seqI adsStaticStepSeq_monotone '' adsStaticBaseSlice) ∧
      (ExtensionFor.seqStructure adsStaticStepSeq_monotone).IsSpacelikeSurface
        (ExtensionFor.seqI adsStaticStepSeq_monotone '' adsStaticBaseSlice) :=
  ⟨ExtensionFor.seqCausality_isAcausal_image _ _, ExtensionFor.seqCausality_isAchronal_image _ _,
    ExtensionFor.seqStructure_isAcausal_image _, ExtensionFor.seqStructure_isSpacelikeSurface_image _⟩

end Instance

end GX
