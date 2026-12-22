import GX.BBS.HSPosposBoth

/-!
# The pospos surgery in both de Sitter components is causal exactly for `λ < −tanh(ζ/4)`

Research target `T-bbs-pospos-both-causal` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N60
§ 1, N61 § 2): the causality of the surface of record of DEC-297, `GX.PosposBoth.S₂ hζ λ`, for the
necessity claim of `bbsrem:pospos` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2171). **No
label is marked**: `bbsrem:pospos` also claims that the two CCC of the positive way are leaves of
`𝓕₂`, that every leaf of `𝓕₂` joins the two boundary components, and the necessity of positivity in
`bbsprop:hyphyp`, none of which this file proves.
0 `sorry`, standard axioms only.

> But if the surgery is performed in the negative way, with a sufficiently big parabolic element,
> the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new foliation
> $\cF_{2}$ in the new singular surface joins the two boundary components of the de Sitter region,
> which is therefore causal. (l.2169–2171)

## Main declarations (namespace `GX.PosposBothCausal`)

* **General**: `ccc_mem_or_of_cover`, a closed causal curve (CCC) of a singular HS-surface whose de
  Sitter chart values are covered by two disjoint open sets stays in one of them.
* **(1)** `ccc_mem_DI_or_DJ`: a CCC of `S₂` lies in `D′_I` or in `D′_J`. For one copy,
  `ccc_mem_region`: a CCC of the surgered surface with one point in `D′` lies in `D′`.
* **(2)** `ccc_DI_iff`: the CCCs of `S₂` inside `D′_I` are exactly the `ι₁ ∘ γ₀` with `γ₀` valued
  in `O` and `D′`, and a CCC of the surgered surface; `ccc_DJ_iff`: the same with `ι₂` for `D′_J`;
  `ccc_DJ_iff_Tsym`: the CCCs inside `D′_J` are the images by the symmetry `T` of those inside
  `D′_I`.
* **(3)** `exists_ccc_DI`, `exists_ccc_DJ`: for `−tanh(ζ/4) ≤ λ` there is a CCC inside `D′_I` and
  one inside `D′_J`; `ccc_iff`: `S₂` has a CCC iff `−tanh(ζ/4) ≤ λ`.
* **(4) (Headline)** `both_isCausal_iff`: `S₂` is causal (`bbsdef:Hcausal`) iff `λ < −tanh(ζ/4)`;
  `isCausal_DI_iff`, `isCausal_DJ_iff`: so are its restrictions to `D′_I` and to `D′_J`.
* **Instance** `both_causal_one_instance` (`ζ = 1`): `S₂`, and its restrictions to `D′_I` and
  `D′_J`, are causal at `λ = −1`; at `λ = 1` there is a CCC inside `D′_I` and one inside `D′_J`.

## Hypothesis checklist

| roadmap (T-bbs-pospos-both-causal) / DEC-297 | here |
|---|---|
| the surface `S₂ hζ λ`, `ζ > 0`, every `λ` | ✓ carried, no other hypothesis |
| (1) a CCC is inside `D′_I` or inside `D′_J` | ✓ `ccc_mem_DI_or_DJ` |
| (2) CCCs inside `D′_I` are `ι₁ ∘ γ₀`; inside `D′_J`, images by `T` | ✓ `ccc_DI_iff`, `ccc_DJ_iff_Tsym`, as equivalences |
| (3) a CCC iff `−tanh(ζ/4) ≤ λ`, then one in each region | ✓ `ccc_iff`, `exists_ccc_DI`, `exists_ccc_DJ` |
| (4) causal iff `λ < −tanh(ζ/4)`; the two restrictions causal | ✓ `both_isCausal_iff`; ✓ `isCausal_DI_iff`, `isCausal_DJ_iff`, an equivalence for each, more than asked |
| instance `ζ = 1`, `λ = −1` and `λ = 1` | ✓ `both_causal_one_instance` |

## SCOPE (disclosed)

* **(a) The sign.** Which sign of `λ` is the printed « negative way » (l.2169) is not decided:
  everything is stated in the parameter `λ` of `GX.PosposGlue.parab λ`.
* **(b) The surface** is DEC-297's (delegated), off its four apices: `S₂` is regular
  (`GX.PosposBoth.S₂_sing`), so the degree clause of `bbsdef:Hcausal` is empty here. The completed
  surface is not treated (T-bbs-pospos-both-complete, T-bbs-pospos-both-assembly).
* **(c) Not here.** « Every leaf of `𝓕₂` joins the two boundary components » (l.2170), from which
  the paper derives the causality; the causality is proved by the time function of
  `GX.BBS.HSPosposCausal` instead. « Still admits two CCC, leaves of the foliation `𝓕₂` »
  (l.2168–2169): one CCC is given in each surgered region, and it is not shown to be a leaf of
  `𝓕₂`. The necessity claim of `bbsprop:hyphyp`.
* **(d) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `isClopen_iff`; builds
on the strict `GX.BBS.HSPosposBoth` and through it `GX.BBS.HSPosposSurvival`
(`exists_ccc_cutLeaf`, `isClosedCausalCurve_comp_of_isIso`, `isClosedCausalCurve_restrictTo`) and
`GX.BBS.HSPosposCausal` (`ccc_avoids_region`, `isClosedCausalCurve_symm_comp`,
`isClosedCausalCurve_val`); lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

namespace PosposBothCausal

open GX.PosposGlue GX.PosposCausal GX.PosposSurvival GX.PosposBoth

/-! ## 1. A closed causal curve stays in one de Sitter region -/

/-- **A closed causal curve stays in one of two disjoint open sets covering the de Sitter part**
(the first half of `GX.PosposCausal.ccc_avoids_of_localTime`): its chart values lie in `dS²`. -/
theorem ccc_mem_or_of_cover {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}
    {D D' : Set M} (hD : IsOpen D) (hD' : IsOpen D') (hdisj : Disjoint D D')
    (hcov : ∀ e ∈ A.atlas, ∀ p ∈ e.source, e p ∈ HS.piece 2 .deSitter → p ∈ D ∪ D')
    {γ : ℝ → M} (hγ : A.IsClosedCausalCurve γ) : (∀ s, γ s ∈ D) ∨ ∀ s, γ s ∈ D' := by
  obtain ⟨⟨hγc, hγl⟩, -⟩ := hγ
  have hall : ∀ t, γ t ∈ D ∪ D' := fun t => by
    obtain ⟨e, he, ε, hε, h⟩ := hγl t
    have ht : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    exact hcov e he _ (h t ht).1 ((h t ht).2 t ht le_rfl).1
  have hcompl : γ ⁻¹' D = (γ ⁻¹' D')ᶜ := by
    ext t
    exact ⟨fun h h' => Set.disjoint_left.1 hdisj h h', fun h => (hall t).resolve_right h⟩
  have hclopen : IsClopen (γ ⁻¹' D) :=
    ⟨by rw [hcompl]; exact (hD'.preimage hγc).isClosed_compl, hD.preimage hγc⟩
  rcases isClopen_iff.1 hclopen with h | h
  · refine Or.inr fun s => (hall s).resolve_left fun hs => ?_
    exact (Set.eq_empty_iff_forall_notMem.1 h) s hs
  · exact Or.inl fun s => (Set.eq_univ_iff_forall.1 h) s

variable {ζ : ℝ} (hζ : 0 < ζ) (l : ℝ)

/-- **A closed causal curve of the surgered surface with a point in `D′` lies in `D′`.** -/
theorem ccc_mem_region {γ : ℝ → Sp hζ l} (hγ : (Surf hζ l).IsClosedCausalCurve γ) {s₀ : ℝ}
    (h₀ : γ s₀ ∈ region hζ l) (s : ℝ) : γ s ∈ region hζ l := by
  rcases ccc_mem_or_of_cover (isOpen_region hζ l) (isOpen_regionMinus hζ l) (disjoint_region hζ l)
    (fun e he p hp hd => cover_region hζ l he hp hd) hγ with h | h
  · exact h s
  · exact (Set.disjoint_left.1 (disjoint_region hζ l) h₀ (h s₀)).elim

/-- **(1) A closed causal curve of `S₂` lies in `D′_I` or in `D′_J`.** -/
theorem ccc_mem_DI_or_DJ {γ : ℝ → S₂Space hζ l} (hγ : (S₂ hζ l).IsClosedCausalCurve γ) :
    (∀ s, γ s ∈ DI hζ l) ∨ ∀ s, γ s ∈ DJ hζ l :=
  ccc_mem_or_of_cover (isOpen_DI hζ l) (isOpen_DJ hζ l) (disjoint_DI_DJ hζ l)
    (fun _ he _ hp hd => cover_DI_DJ hζ l he hp hd) hγ

/-! ## 2. The closed causal curves of `S₂` are those of the two copies -/

/-- **The closed causal curves along an embedding of structures**: `j ∘ γ₀` is one iff `γ₀` is. -/
theorem ccc_comp_iff {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {A : SingularHSStructure M} {B : SingularHSStructure N} {j : M → N}
    (hj : A.toChart.IsIsoEmbedding B.toChart j) {γ₀ : ℝ → M} :
    B.IsClosedCausalCurve (j ∘ γ₀) ↔ A.IsClosedCausalCurve γ₀ := by
  obtain ⟨Φ, hsrc, rfl, hΦ⟩ := hj
  have hs : ∀ x, x ∈ Φ.source := fun x => by rw [hsrc]; trivial
  refine ⟨fun h => ?_, fun h => isClosedCausalCurve_comp_of_isIso hΦ hsrc h⟩
  have h' := isClosedCausalCurve_symm_comp hΦ hsrc h fun s => Φ.map_source (hs _)
  have he : Φ.symm ∘ (Φ ∘ γ₀) = γ₀ := funext fun s => Φ.left_inv (hs _)
  rwa [he] at h'

theorem nonempty_O : Nonempty (O hζ l) := by
  obtain ⟨p, hp⟩ := region_nonempty hζ l
  exact ⟨⟨p, region_subset_O hζ l hp⟩⟩

/-- **A curve of the first copy is a CCC of `S₂` iff it is one of the surgered surface.** -/
theorem ccc_ι₁_iff {γ₀ : ℝ → O hζ l} : (S₂ hζ l).IsClosedCausalCurve (ι₁ hζ l ∘ γ₀) ↔
    (Surf hζ l).IsClosedCausalCurve (Subtype.val ∘ γ₀) := by
  haveI := nonempty_O hζ l
  exact (ccc_comp_iff (A := (Surf hζ l).restrictTo (O hζ l)) (B := S₂ hζ l)
    (TauDouble.isIsoEmbedding_ι₁ (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ))).trans
    ⟨isClosedCausalCurve_val, isClosedCausalCurve_restrictTo⟩

/-- **A curve of the second copy is a CCC of `S₂` iff it is one of the surgered surface.** -/
theorem ccc_ι₂_iff {γ₀ : ℝ → O hζ l} : (S₂ hζ l).IsClosedCausalCurve (ι₂ hζ l ∘ γ₀) ↔
    (Surf hζ l).IsClosedCausalCurve (Subtype.val ∘ γ₀) := by
  haveI := nonempty_O hζ l
  exact (ccc_comp_iff (A := (Surf hζ l).restrictTo (O hζ l)) (B := S₂ hζ l)
    (TauDouble.isIsoEmbedding_ι₂ (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ))).trans
    ⟨isClosedCausalCurve_val, isClosedCausalCurve_restrictTo⟩

/-- **(2) The closed causal curves of `S₂` inside `D′_I`** are the `ι₁ ∘ γ₀`, for `γ₀` a closed
causal curve of the surgered surface with values in `D′`. -/
theorem ccc_DI_iff {γ : ℝ → S₂Space hζ l} :
    ((S₂ hζ l).IsClosedCausalCurve γ ∧ ∀ s, γ s ∈ DI hζ l) ↔
      ∃ γ₀ : ℝ → O hζ l, γ = ι₁ hζ l ∘ γ₀ ∧
        (Surf hζ l).IsClosedCausalCurve (Subtype.val ∘ γ₀) ∧
        ∀ s, (γ₀ s : Sp hζ l) ∈ region hζ l := by
  constructor
  · rintro ⟨hγ, hD⟩
    choose γ₀ hr he using hD
    obtain rfl : γ = ι₁ hζ l ∘ γ₀ := funext fun s => (he s).symm
    exact ⟨γ₀, rfl, (ccc_ι₁_iff hζ l).1 hγ, hr⟩
  · rintro ⟨γ₀, rfl, hγ, hr⟩
    exact ⟨(ccc_ι₁_iff hζ l).2 hγ, fun s => ⟨γ₀ s, hr s, rfl⟩⟩

/-- **(2) The closed causal curves of `S₂` inside `D′_J`** are the `ι₂ ∘ γ₀`, for `γ₀` a closed
causal curve of the surgered surface with values in `D′`. -/
theorem ccc_DJ_iff {γ : ℝ → S₂Space hζ l} :
    ((S₂ hζ l).IsClosedCausalCurve γ ∧ ∀ s, γ s ∈ DJ hζ l) ↔
      ∃ γ₀ : ℝ → O hζ l, γ = ι₂ hζ l ∘ γ₀ ∧
        (Surf hζ l).IsClosedCausalCurve (Subtype.val ∘ γ₀) ∧
        ∀ s, (γ₀ s : Sp hζ l) ∈ region hζ l := by
  constructor
  · rintro ⟨hγ, hD⟩
    choose γ₀ hr he using hD
    obtain rfl : γ = ι₂ hζ l ∘ γ₀ := funext fun s => (he s).symm
    exact ⟨γ₀, rfl, (ccc_ι₂_iff hζ l).1 hγ, hr⟩
  · rintro ⟨γ₀, rfl, hγ, hr⟩
    exact ⟨(ccc_ι₂_iff hζ l).2 hγ, fun s => ⟨γ₀ s, hr s, rfl⟩⟩

/-- **(2) The closed causal curves inside `D′_J` are the images by the symmetry `T` of those inside
`D′_I`.** -/
theorem ccc_DJ_iff_Tsym {γ : ℝ → S₂Space hζ l} :
    ((S₂ hζ l).IsClosedCausalCurve γ ∧ ∀ s, γ s ∈ DJ hζ l) ↔
      ∃ γ₁ : ℝ → S₂Space hζ l, γ = Tsym hζ l ∘ γ₁ ∧ (S₂ hζ l).IsClosedCausalCurve γ₁ ∧
        ∀ s, γ₁ s ∈ DI hζ l := by
  have hT : ∀ {δ : ℝ → S₂Space hζ l}, (S₂ hζ l).IsClosedCausalCurve δ →
      (S₂ hζ l).IsClosedCausalCurve (Tsym hζ l ∘ δ) := fun h =>
    isClosedCausalCurve_comp_of_isIso (isIso_Tsym hζ l) (TauDouble.TIso_source _) h
  constructor
  · rintro ⟨hγ, hD⟩
    refine ⟨Tsym hζ l ∘ γ, funext fun s => (TauDouble.T_T (σ_σ hζ) (γ s)).symm, hT hγ, fun s => ?_⟩
    rw [← Tsym_image_DJ]
    exact ⟨γ s, hD s, rfl⟩
  · rintro ⟨γ₁, rfl, hγ₁, hD⟩
    refine ⟨hT hγ₁, fun s => ?_⟩
    rw [← Tsym_image_DI]
    exact ⟨γ₁ s, hD s, rfl⟩

/-! ## 3. The dichotomy -/

/-- For `−tanh(ζ/4) ≤ λ`, a closed causal curve of the surgered surface valued in `D′`, hence in
`O`: that of `GX.PosposSurvival.exists_ccc_cutLeaf` stays in `D′`. -/
theorem exists_ccc_O {l : ℝ} (hl : -Real.tanh (ζ / 4) ≤ l) :
    ∃ γ₀ : ℝ → O hζ l, (Surf hζ l).IsClosedCausalCurve (Subtype.val ∘ γ₀) ∧
      ∀ s, (γ₀ s : Sp hζ l) ∈ region hζ l := by
  obtain ⟨-, -, -, γ, hγ, -, h₀⟩ := exists_ccc_cutLeaf hζ hl
  have hr := ccc_mem_region hζ l hγ h₀
  exact ⟨fun s => ⟨γ s, region_subset_O hζ l (hr s)⟩, hγ, hr⟩

/-- **(3) For `−tanh(ζ/4) ≤ λ`, a closed causal curve of `S₂` inside `D′_I`.** -/
theorem exists_ccc_DI {l : ℝ} (hl : -Real.tanh (ζ / 4) ≤ l) :
    ∃ γ : ℝ → S₂Space hζ l, (S₂ hζ l).IsClosedCausalCurve γ ∧ ∀ s, γ s ∈ DI hζ l := by
  obtain ⟨γ₀, h, hr⟩ := exists_ccc_O hζ hl
  exact ⟨_, (ccc_DI_iff hζ l).2 ⟨γ₀, rfl, h, hr⟩⟩

/-- **(3) For `−tanh(ζ/4) ≤ λ`, a closed causal curve of `S₂` inside `D′_J`.** -/
theorem exists_ccc_DJ {l : ℝ} (hl : -Real.tanh (ζ / 4) ≤ l) :
    ∃ γ : ℝ → S₂Space hζ l, (S₂ hζ l).IsClosedCausalCurve γ ∧ ∀ s, γ s ∈ DJ hζ l := by
  obtain ⟨γ₀, h, hr⟩ := exists_ccc_O hζ hl
  exact ⟨_, (ccc_DJ_iff hζ l).2 ⟨γ₀, rfl, h, hr⟩⟩

/-- A closed causal curve of the surgered surface valued in `D′` forces `−tanh(ζ/4) ≤ λ`. -/
theorem le_of_ccc_O {l : ℝ} {γ₀ : ℝ → O hζ l}
    (h : (Surf hζ l).IsClosedCausalCurve (Subtype.val ∘ γ₀))
    (hr : ∀ s, (γ₀ s : Sp hζ l) ∈ region hζ l) : -Real.tanh (ζ / 4) ≤ l :=
  (ccc_meets_region_iff hζ l).1 ⟨_, h, 0, hr 0⟩

/-- **(3) The dichotomy for `S₂`**: it has a closed causal curve iff `−tanh(ζ/4) ≤ λ`, and then
one inside `D′_I` and one inside `D′_J`. -/
theorem ccc_iff : ((S₂ hζ l).HasCCC ↔ -Real.tanh (ζ / 4) ≤ l) ∧
    (-Real.tanh (ζ / 4) ≤ l →
      (∃ γ : ℝ → S₂Space hζ l, (S₂ hζ l).IsClosedCausalCurve γ ∧ ∀ s, γ s ∈ DI hζ l) ∧
      ∃ γ : ℝ → S₂Space hζ l, (S₂ hζ l).IsClosedCausalCurve γ ∧ ∀ s, γ s ∈ DJ hζ l) := by
  refine ⟨⟨?_, fun hl => ?_⟩, fun hl => ⟨exists_ccc_DI hζ hl, exists_ccc_DJ hζ hl⟩⟩
  · rintro ⟨γ, hγ⟩
    rcases ccc_mem_DI_or_DJ hζ l hγ with h | h
    · obtain ⟨γ₀, -, h₀, hr⟩ := (ccc_DI_iff hζ l).1 ⟨hγ, h⟩
      exact le_of_ccc_O hζ h₀ hr
    · obtain ⟨γ₀, -, h₀, hr⟩ := (ccc_DJ_iff hζ l).1 ⟨hγ, h⟩
      exact le_of_ccc_O hζ h₀ hr
  · obtain ⟨γ, hγ, -⟩ := exists_ccc_DI hζ hl
    exact ⟨γ, hγ⟩

/-! ## 4. Causality -/

/-- **(4) (Headline) DEC-297's surface is causal iff `λ < −tanh(ζ/4)`** (`bbsdef:Hcausal`,
l.1115–1116; no singular point, so the degree clause is empty). -/
theorem both_isCausal_iff : (S₂ hζ l).IsCausal ↔ l < -Real.tanh (ζ / 4) := by
  rw [← not_le, ← (ccc_iff hζ l).1]
  refine ⟨fun h => h.2, fun h => ⟨fun x hx => ?_, h⟩⟩
  rw [S₂_sing] at hx
  exact hx.elim

/-- `D′_I` as an open set. -/
def DIOpens : Opens (S₂Space hζ l) := ⟨DI hζ l, isOpen_DI hζ l⟩

/-- `D′_J` as an open set. -/
def DJOpens : Opens (S₂Space hζ l) := ⟨DJ hζ l, isOpen_DJ hζ l⟩

/-- The restriction of `S₂` to an open `U` is causal iff no closed causal curve lies in `U`. -/
theorem isCausal_restrictTo_iff (U : Opens (S₂Space hζ l)) :
    ((S₂ hζ l).restrictTo U).IsCausal ↔
      ¬ ∃ γ : ℝ → S₂Space hζ l, (S₂ hζ l).IsClosedCausalCurve γ ∧ ∀ s, γ s ∈ U := by
  constructor
  · rintro ⟨-, h⟩ ⟨γ, hγ, hU⟩
    exact h ⟨fun s => ⟨γ s, hU s⟩, isClosedCausalCurve_restrictTo hγ⟩
  · refine fun h => ⟨fun x hx => ?_, fun ⟨γ, hγ⟩ =>
      h ⟨_, isClosedCausalCurve_val hγ, fun s => (γ s).2⟩⟩
    have hx' : (x : S₂Space hζ l) ∈ (S₂ hζ l).sing := hx
    rw [S₂_sing] at hx'
    exact hx'.elim

/-- **(4) The surgered region `D′_I` of `S₂` is causal iff `λ < −tanh(ζ/4)`.** -/
theorem isCausal_DI_iff :
    ((S₂ hζ l).restrictTo (DIOpens hζ l)).IsCausal ↔ l < -Real.tanh (ζ / 4) := by
  rw [isCausal_restrictTo_iff, ← not_le]
  refine not_congr ⟨fun ⟨γ, hγ, _⟩ => (ccc_iff hζ l).1.1 ⟨γ, hγ⟩, fun hl => exists_ccc_DI hζ hl⟩

/-- **(4) The surgered region `D′_J` of `S₂` is causal iff `λ < −tanh(ζ/4)`.** -/
theorem isCausal_DJ_iff :
    ((S₂ hζ l).restrictTo (DJOpens hζ l)).IsCausal ↔ l < -Real.tanh (ζ / 4) := by
  rw [isCausal_restrictTo_iff, ← not_le]
  refine not_congr ⟨fun ⟨γ, hγ, _⟩ => (ccc_iff hζ l).1.1 ⟨γ, hγ⟩, fun hl => exists_ccc_DJ hζ hl⟩

/-- **Instance** `ζ = 1`: at `λ = −1` (`−1 < −tanh(1/4)`), `S₂` and its restrictions to `D′_I` and
`D′_J` are causal; at `λ = 1` (`−tanh(1/4) ≤ 1`) there is a closed causal curve inside `D′_I`, one
inside `D′_J`, and `S₂` is not causal. -/
theorem both_causal_one_instance :
    ((S₂ one_pos (-1)).IsCausal ∧
      ((S₂ one_pos (-1)).restrictTo (DIOpens one_pos (-1))).IsCausal ∧
      ((S₂ one_pos (-1)).restrictTo (DJOpens one_pos (-1))).IsCausal) ∧
    (∃ γ : ℝ → S₂Space one_pos 1, (S₂ one_pos 1).IsClosedCausalCurve γ ∧
      ∀ s, γ s ∈ DI one_pos 1) ∧
    (∃ γ : ℝ → S₂Space one_pos 1, (S₂ one_pos 1).IsClosedCausalCurve γ ∧
      ∀ s, γ s ∈ DJ one_pos 1) ∧
    ¬ (S₂ one_pos 1).IsCausal := by
  have h₁ : (-1 : ℝ) < -Real.tanh (1 / 4) := by
    have := Pospos.tanh_quarter_one_lt_one
    linarith
  have h₂ : -Real.tanh (1 / 4) ≤ (1 : ℝ) := by
    have := Pospos.tanh_quarter_pos (ζ := 1) one_pos
    linarith
  exact ⟨⟨(both_isCausal_iff one_pos (-1)).2 h₁, (isCausal_DI_iff one_pos (-1)).2 h₁,
    (isCausal_DJ_iff one_pos (-1)).2 h₁⟩, exists_ccc_DI one_pos h₂, exists_ccc_DJ one_pos h₂,
    fun h => h.2 ((ccc_iff one_pos 1).1.2 h₂)⟩

end PosposBothCausal

end GX
