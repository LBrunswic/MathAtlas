import GX.BBS.HSPosposLeafEvery

/-!
# The pospos surgery for `λ > −tanh(ζ/4)`: two CCC, leaves of `𝓕₂`

Research target `T-bbs-pospos-closed-leaves` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N62
§ 2), on DEC-296's surgered surface (`GX.PosposCausal.Surf hζ λ`, `u₀ = baseU`,
`P = PosposGlue.parab λ`) of `bbsrem:pospos` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2172).
**No label is marked**: `bbsrem:pospos` makes other claims. The printed « positive way »
(l.2168) is `λ > 0`, the « negative way » (l.2169) `λ < 0` (DEC-388 (h)). 0 `sorry`, standard axioms
only.

> The main argument in the proof above is that if this surgery is performed in the positive way, so
> that $x$ and $y$ become positive tachyons, then the resulting spacetime still admits two CCC,
> leaves of the foliation $\cF_{2}$. (l.2167–2169)

`GX.PosposSurvival.exists_two_ccc_cutLeaf` has two closed causal curves starting at two distinct
points of the cut leaf; here the two curves have disjoint ranges, and each range is a whole leaf.

## Main declarations

`ℓpt v` is the point of the cut leaf with fixed label `ι₋₁ = v ≠ u₀` (`leafPt`; at `baseU`, `parab λ`
it is `GX.PosposLeafEvery.cutPt`), `B_ζ = HS.boost 1 ζ`, and the return map is `v ↦ B_ζ⁻¹ P v`.

* `leafSet`: the explicit set `S_v = {ℓpt v} ∪ {points of the band over dS² ∩ {X > 0} with
  ι₋₁ = B_ζ v}`.
* `isoFolLeaf_of_returnFixed` (any `u₀` over `X > 0`, any `P` fixing it): for `v ≠ u₀` with
  `B_ζ⁻¹ P v = v` and `P v` off the exit arc, `isoFolLeaf 1 (ℓpt v) = S_v`, `S_v` is compact, and it
  is the range of a closed causal curve `γ`, `γ 0 = ℓpt v`, injective on `[0, 1[`.
  `disjoint_leafSet`: two distinct labels have disjoint sets `S_v`.
* `IsCCCLeaf A L`: `L` is the `1`-leaf through a regular de Sitter point, is compact, and is the range
  of a closed causal curve injective on `[0, 1[`.
* **(Headline)** `exists_two_closed_leaves`: for `λ > −tanh(ζ/4)`, two disjoint leaves
  `isoFolLeaf 1 (ℓpt v₁)`, `isoFolLeaf 1 (ℓpt v₂)` in the region `D′ = GX.PosposCausal.region hζ λ`,
  each a CCC leaf.
* `completed_exists_two_closed_leaves` (`λ ≠ 0`, `λ > −tanh(ζ/4)`): two disjoint CCC leaves in
  `Φ (D′)` on a compact completed surface given by `GX.PosposIso.pospos_complete_iso`, whose link type
  and whose isomorphism `Φ` from `Surf hζ λ` are kept in the statement; through
  `image_isoFolLeaf_of_target_regular` and `IsCCCLeaf.image`.
* **There are no others** (every `λ`): `compact_leaf_eq_leafSet`, a compact `1`-leaf through a point of
  `D′` is `S_v` for a `v` fixed by the return map, `P_λ v` off the exit arc. Hence
  `encard_compactLeaves`: the number of compact leaves of `D′` is `2`, `1`, `0` as `λ` is `>`, `=`,
  `<` `−tanh(ζ/4)` (`compactLeaves_eq_pair`, `compactLeaves_eq_singleton`, `compactLeaves_eq_empty`),
  and they are the CCC leaves contained in `D′` (`mem_compactLeaves_iff_isCCCLeaf`).
* **Instances** (`ζ = 1`): `closed_leaves_one_instance` (`λ = 1`: the two leaves and no other compact
  one; `λ = −1`: none), `completed_one_instance` (`λ = 1`), `isoFolLeaf_one_instance` (`λ = 1`).

## Hypothesis checklist

| roadmap (T-bbs-pospos-closed-leaves) / l.2167–2169 | here |
|---|---|
| `v ≠ u₀`, `B_ζ⁻¹ P_λ v = v`, `P_λ v` off the exit arc | ✓ carried by `isoFolLeaf_of_returnFixed`, ⚠ weakened: any `u₀` over `X > 0` and any `P` fixing it |
| the leaf through `ℓpt v` is `S_v`, both inclusions, for the library's `isoFolLeaf` | ✓ an equality of sets |
| `S_v` compact, the range of a closed causal curve | ✓ |
| distinct fixed labels, disjoint leaves | ✓ `disjoint_leafSet` |
| « still admits two CCC, leaves of the foliation `𝓕₂` » (l.2169) | ✓ `exists_two_closed_leaves`, in the regime `λ > −tanh(ζ/4)` |
| « in the positive way » (l.2168) | it is `λ > 0` (DEC-388 (h)); the regime is stated in `λ`, and contains `λ = 0` (no surgery) and every `λ > 0` |
| `λ = −tanh(ζ/4)`: at least one | ✓ exactly one compact leaf (`compactLeaves_eq_singleton`) |
| the completed surface, `λ ≠ 0` | ✓ `completed_exists_two_closed_leaves` |
| optional: every compact `1`-leaf of the region is one of these | ✓ `compact_leaf_eq_leafSet` |
| instance `ζ = 1`, `λ = 1` | ✓ |

## SCOPE (disclosed)

* **(a) Readings.** As `GX.BBS.HSPosposCausal` and `GX.BBS.HSTorusModel` SCOPE (a): the surgery is
  DEC-296's gluing, `𝓕₂` is the `1`-isotropic foliation, its leaves are `isoFolLeaf 1`. « CCC, leaves »
  is `IsCCCLeaf`: the range of the curve is the leaf. « Closed leaf » (l.2170) is read as « compact
  leaf », as in l.2127–2128: « the foliation $\cF'_{2}$ admits two compact leaves. These leaves are
  CCC ». It is not « closed subset », the sense of l.2146: « Since it is closed, and not compact ».
* **(b) « two ».** The two leaves are in the surgered region `D′`. The other de Sitter region keeps a
  closed causal curve for every `λ` (`GX.PosposSurvival.hasCCC_otherComponent`); it is not counted, and
  its leaves are not treated here.
* **(c) « positive tachyons » (l.2168)** is not treated: the links at `x̄`, `ȳ` are in
  `GX.BBS.HSPosposComplete` and `GX.BBS.HSPosposIso`.
* **(d) The completed surface** is existential: one circle `L` and one cut chart `D`. What ties it to
  `λ` is `Φ`, off `x̄` and `ȳ`, and the type of the link, which gives the sign of `λ`; the lifted
  holonomy of the link is in `GX.PosposIso.pospos_complete_iso` and is not restated. Only the
  existence of the two leaves is stated there; the count on the completed surface is
  `GX.PosposSingleAssembly.encard_compactLeavesC`.
* **(e) Not here.** The doubly surgered surface of DEC-297; l.2162 (« the positivity hypothesis is
  necessary »).
* **(f) The photon.** The headline, the count, the completed surface and the instances are at the
  photon `u₀ = baseU` with `P = parab λ`. The leaf of a fixed label (`isoFolLeaf_of_returnFixed`),
  `disjoint_leafSet` and `isCCCLeaf_leafSet` hold for any `u₀` over `X > 0` and any `P` fixing it. The count and the CCC leaves at
  an arbitrary photon `x` of the past boundary of `D_I` (l.2165), with an arbitrary parabolic fixing
  it, are in `GX.BBS.HSPosposNormalisation` (`surgery_spec`, `surgery_at_every_photon`), by an
  HS-isomorphism with the surface at `baseU` and `parab λ` for the `λ` of `lam_spec`;
  `completed_exists_two_closed_leaves` is not transported there.
* **(g) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsPreconnected.induction₂`, `Function.Periodic.image_Icc`, `IsCompact.exists_isMaxOn`,
`quadratic_eq_zero_iff_of_discrim_eq_zero`; builds on the strict `GX.BBS.HSPosposLeafEvery` (and
through it `GX.BBS.HSPosposLeafCover`, `GX.BBS.HSPosposLeafPast`, `GX.BBS.HSPosposSurvival`,
`GX.BBS.HSPosposCausal`, `GX.BBS.HSPosposIso`, `GX.BBS.HSIsotropicFoliation`); lean-causal's
`Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX

namespace PosposClosedLeaves

open GX.PosposGlue GX.PosposLeaf GX.PosposCausal GX.PosposSurvival GX.PosposLeafEnds
  GX.PosposLeafPast GX.PosposLeafCover GX.PosposLeafEvery

/-! ## 1. Generalities -/

section General

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **A curve read as `g • x`** in a chart, `x` a curve of `HS²` continuous at `s` and increasing for
`DSLe` near `s`, is continuous at `s` and future causal near `s`. -/
theorem causalAt_of_reading {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas)
    {g : Causal.Flat.lorentz 2} {γ : ℝ → M} {x : ℝ → HS 2} {s : ℝ} (hx : ContinuousAt x s)
    (hr : ∀ᶠ t in 𝓝 s, γ t ∈ e.source ∧ e (γ t) = g • x t)
    (hm : ∃ δ > 0, ∀ a ∈ Ioo (s - δ) (s + δ), ∀ b ∈ Ioo (s - δ) (s + δ), a ≤ b →
      DSLe (x a) (x b)) :
    ContinuousAt γ s ∧ ∃ e ∈ A.atlas, ∃ ε > 0, ∀ s₁ ∈ Ioo (s - ε) (s + ε), γ s₁ ∈ e.source ∧
      ∀ s₂ ∈ Ioo (s - ε) (s + ε), s₁ ≤ s₂ → DSLe (e (γ s₁)) (e (γ s₂)) := by
  constructor
  · have h0 := hr.self_of_nhds
    have h1 : ContinuousAt (fun t => e.symm (g • x t)) s := by
      have h2 : ContinuousAt (fun t => g • x t) s := (continuous_const_smul g).continuousAt.comp hx
      refine ContinuousAt.comp (g := e.symm) (f := fun t => g • x t) ?_ h2
      rw [← h0.2]
      exact e.symm.continuousAt (e.map_source h0.1)
    refine h1.congr ?_
    filter_upwards [hr] with t ht
    rw [← ht.2, e.left_inv ht.1]
  · obtain ⟨δ, hδ, hm⟩ := hm
    obtain ⟨δ', hδ', hb⟩ := Metric.eventually_nhds_iff.1 hr
    have m1 := min_le_left δ δ'
    have m2 := min_le_right δ δ'
    have key : ∀ t ∈ Ioo (s - min δ δ') (s + min δ δ'), t ∈ Ioo (s - δ) (s + δ) ∧
        γ t ∈ e.source ∧ e (γ t) = g • x t := fun t ht =>
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hb (by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])⟩
    refine ⟨e, he, min δ δ', lt_min hδ hδ', fun a ha => ⟨(key a ha).2.1, fun b hb' hab => ?_⟩⟩
    rw [(key a ha).2.2, (key b hb').2.2, dsLe_smul_iff]
    exact hm a (key a ha).1 b (key b hb').1 hab

/-- **A closed set stable under short `ε`-plaque steps contains the leaves of its points.** -/
theorem isoFolLeaf_subset_of_local {ε : ℝ} (hε : ε ^ 2 = 1) {S : Set M} (hS : IsClosed S)
    (hloc : ∀ p ∈ S, ∀ e ∈ A.atlas, p ∈ e.source →
      ∀ᶠ q in 𝓝 p, q ∈ e.source → e q ∈ isoLeaf ε (e p) → q ∈ S) {x : M} (hx : x ∈ S) :
    A.isoFolLeaf ε x ⊆ S := by
  have step : ∀ p q, A.IsoArc ε p q → p ∈ S → q ∈ S := by
    rintro p q ⟨e, he, hd, c, a, b, hc, rfl, rfl, hl⟩ hp
    have key := isPreconnected_uIcc.induction₂ (fun t u => c t ∈ S ↔ c u ∈ S)
      (fun t₀ ht₀ => ?_) (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
      (fun _ _ _ _ h => h.symm) (left_mem_uIcc (a := a) (b := b)) right_mem_uIcc
    · exact key.1 hp
    by_cases h0 : c t₀ ∈ S
    · have h1 := (hc t₀ ht₀).eventually (hloc _ h0 e he (hl t₀ ht₀).1)
      filter_upwards [h1, self_mem_nhdsWithin] with u hu hu'
      refine ⟨fun _ => hu (hl u hu').1 ?_, fun _ => h0⟩
      rw [isoLeaf_eq_of_mem hε hd (hl t₀ ht₀).2]
      exact (hl u hu').2
    · have h1 := (hc t₀ ht₀).eventually (hS.isOpen_compl.mem_nhds h0)
      filter_upwards [h1] with u hu
      exact ⟨fun h => absurd h h0, fun h => absurd h hu⟩
  intro y hy
  induction hy with
  | single h => exact step _ _ h hx
  | tail _ h ih => exact step _ _ h ih

/-- **A local parametrisation read as `g • ·` in a chart is onto a neighbourhood**, by
`q ↦ g⁻¹ • e q`. -/
theorem eventually_reading_inv {e : OpenPartialHomeomorph M (HS 2)} {g : Causal.Flat.lorentz 2}
    {F : HS 2 → M} {σ₀ : HS 2} (hr : ∀ᶠ σ in 𝓝 σ₀, F σ ∈ e.source ∧ e (F σ) = g • σ)
    {Q : HS 2 → Prop} (hQ : ∀ᶠ σ in 𝓝 σ₀, Q σ) :
    ∀ᶠ q in 𝓝 (F σ₀), q ∈ e.source ∧ F (g⁻¹ • e q) = q ∧ Q (g⁻¹ • e q) := by
  have h0 := hr.self_of_nhds
  have hc : Tendsto (fun q => g⁻¹ • e q) (𝓝 (F σ₀)) (𝓝 σ₀) := by
    have h1 : ContinuousAt (fun q => g⁻¹ • e q) (F σ₀) :=
      (continuous_const_smul g⁻¹).continuousAt.comp (e.continuousAt h0.1)
    have h2 : g⁻¹ • e (F σ₀) = σ₀ := by rw [h0.2, inv_smul_smul]
    rw [ContinuousAt, h2] at h1
    exact h1
  filter_upwards [hc.eventually (hr.and hQ), e.open_source.mem_nhds h0.1] with q hq hqs
  refine ⟨hqs, e.injOn hq.1.1 hqs ?_, hq.2⟩
  rw [hq.1.2, smul_inv_smul]

/-- The `(−1)`-label is constant along a `1`-plaque read as `g • ·`. -/
theorem label_eq_of_mem_isoLeaf {g : Causal.Flat.lorentz 2} {σ₀ : HS.piece 2 .deSitter} {τ : HS 2}
    (h : τ ∈ isoLeaf 1 (g • (σ₀ : HS 2))) :
    ∃ hd : g⁻¹ • τ ∈ HS.piece 2 .deSitter,
      dsLabel (-1) neg_one_sq ⟨g⁻¹ • τ, hd⟩ = dsLabel (-1) neg_one_sq σ₀ := by
  rw [← smul_isoLeaf (one_pow 2) g σ₀.2] at h
  obtain ⟨ρ, hρ, rfl⟩ := h
  have hd : ρ ∈ HS.piece 2 .deSitter := isoLeaf_subset_deSitter (one_pow 2) σ₀.2 hρ
  have h1 := (mem_isoLeaf_iff_dsLabel (one_pow 2) σ₀ ⟨ρ, hd⟩).1 hρ
  have e : g⁻¹ • g • ρ = ρ := inv_smul_smul g ρ
  refine ⟨by simpa only [e] using hd, ?_⟩
  have e2 : (⟨g⁻¹ • g • ρ, by simpa only [e] using hd⟩ : HS.piece 2 .deSitter) = ⟨ρ, hd⟩ :=
    Subtype.ext e
  exact (congrArg _ e2).trans h1

end General

/-! ## 2. The two readings of the surgered surface -/

variable {ζ : ℝ} {u₀ : HS.piece 2 .bdPlus} {P : Causal.Flat.lorentz 2}

section Reading

variable (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)

/-- `ι₂ : V → surgered`. -/
abbrev k₂ : V hζ hu₀ hP → Space hζ hu₀ hP :=
  Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)

/-- The point `ℓpt v` of the cut leaf with fixed label `v ≠ u₀`. -/
abbrev leafPt (v : HS.piece 2 .bdPlus) (hv : v ≠ u₀) : Space hζ hu₀ hP :=
  k₂ hζ hu₀ hP (ℓV hζ hu₀ hP v hv)

/-- **Every chart reads the band as `g • σ`** near each of its points. -/
theorem band_reading (d : Space hζ hu₀ hP) {σ₀ : HS 2} (h : InBand ζ u₀ σ₀)
    {e : OpenPartialHomeomorph (Space hζ hu₀ hP) (HS 2)} (he : e ∈ (surgered hζ hu₀ hP).atlas)
    (hp : bandMap hζ hu₀ hP (bandPt h) ∈ e.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ σ in 𝓝 σ₀,
      bandExt hζ hu₀ hP d σ ∈ e.source ∧ e (bandExt hζ hu₀ hP d σ) = g • σ := by
  set z : band ζ u₀ := bandPt h
  obtain ⟨ψ, hzψ, hψ, hiso⟩ := exists_isIso_bandMap hζ hu₀ hP z
  have he₀ : (hsTorusChart ζ (z : HSTorus ζ)).subtypeRestr (s := band ζ u₀) ⟨z⟩ ∈
      ((hsTorusStructure ζ).restrictTo (band ζ u₀)).atlas := ⟨_, hsTorusChart_mem ζ _, _, rfl⟩
  have hz₀ : z ∈ ((hsTorusChart ζ (z : HSTorus ζ)).subtypeRestr (s := band ζ u₀) ⟨z⟩).source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source, hsTorusChart_source]; trivial
  obtain ⟨g, hg⟩ := hiso.2 z hzψ (by simp [SingularHSStructure.restrictTo]) _ he₀ hz₀ e he
    (by rw [hψ]; exact hp)
  refine ⟨g, ?_⟩
  have h1 : ContinuousAt (bandExt hζ hu₀ hP d) σ₀ := continuousAt_bandExt hζ hu₀ hP d h
  have h2 : ∀ᶠ σ in 𝓝 σ₀, bandExt hζ hu₀ hP d σ ∈ e.source :=
    h1.eventually (e.open_source.mem_nhds (by rw [bandExt_of_mem hζ hu₀ hP d h]; exact hp))
  have hO := isOpen_inBand ζ u₀
  have hc : Continuous fun x : {σ : HS 2 | InBand ζ u₀ σ} => (bandPt x.2 : band ζ u₀) := by
    have h1 : Continuous fun x : {σ : HS 2 | InBand ζ u₀ σ} =>
        (HSTorus.mk ζ (x : HS 2) x.2.1 : HSTorus ζ) := continuous_subtype_val.subtype_mk _
    exact h1.subtype_mk _
  have h3 : ∀ᶠ x : {σ : HS 2 | InBand ζ u₀ σ} in 𝓝 ⟨σ₀, h⟩,
      e (bandExt hζ hu₀ hP d x) = g • (x : HS 2) := by
    have := (hc.tendsto ⟨σ₀, h⟩).eventually hg
    filter_upwards [this] with x hx
    rw [bandExt_of_mem hζ hu₀ hP d x.2, ← hψ, hx]
    rfl
  have h4 : ∀ᶠ σ in 𝓝 σ₀, e (bandExt hζ hu₀ hP d σ) = g • σ := by
    rw [← hO.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨σ₀, h⟩]
    exact h3
  exact h2.and h4

open Classical in
/-- `ι₂` extended to `HS²` (by `d` off the strip `V`). -/
def stripExt (d : Space hζ hu₀ hP) (σ : HS 2) : Space hζ hu₀ hP :=
  if h : σ ∈ V hζ hu₀ hP then k₂ hζ hu₀ hP ⟨σ, h⟩ else d

theorem stripExt_of_mem (d : Space hζ hu₀ hP) {σ : HS 2} (h : σ ∈ V hζ hu₀ hP) :
    stripExt hζ hu₀ hP d σ = k₂ hζ hu₀ hP ⟨σ, h⟩ := by
  rw [stripExt, dif_pos h]

/-- **Every chart reads the strip as `g • σ`** near each of its points. -/
theorem strip_reading (d : Space hζ hu₀ hP) {σ₀ : HS 2} (h : σ₀ ∈ V hζ hu₀ hP)
    {e : OpenPartialHomeomorph (Space hζ hu₀ hP) (HS 2)} (he : e ∈ (surgered hζ hu₀ hP).atlas)
    (hp : k₂ hζ hu₀ hP ⟨σ₀, h⟩ ∈ e.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ σ in 𝓝 σ₀,
      stripExt hζ hu₀ hP d σ ∈ e.source ∧ e (stripExt hζ hu₀ hP d σ) = g • σ := by
  haveI := nonempty_V hζ hu₀ hP
  set v : V hζ hu₀ hP := ⟨σ₀, h⟩ with hv
  have he₀ : (OpenPartialHomeomorph.refl (HS 2)).subtypeRestr (s := V hζ hu₀ hP) ⟨v⟩ ∈
      ((SingularHSStructure.ofHSSurface (HS 2)).restrictTo (V hζ hu₀ hP)).atlas :=
    ⟨_, SingularHSStructure.mem_atlas_ofHSSurface_hs2.2 rfl, ⟨v⟩, rfl⟩
  have hz₀ : v ∈ ((OpenPartialHomeomorph.refl (HS 2)).subtypeRestr
      (s := V hζ hu₀ hP) ⟨v⟩).source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]; trivial
  obtain ⟨g, hg⟩ := (isIso_ι₂Hom hζ hu₀ hP).2 v
    (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
    (by simp [SingularHSStructure.restrictTo, SingularHSStructure.ofHSSurface]) _ he₀ hz₀ e he
    (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]; exact hp)
  have hcont : Continuous (k₂ hζ hu₀ hP) :=
    (SingularChartStructure.isOpenEmbedding_glue_ι₂ (isIsoEmbedding_j₁ hζ hu₀)
      (isIsoEmbedding_j₂ hζ hu₀ hP)).continuous
  refine ⟨g, ?_⟩
  rw [← (V hζ hu₀ hP).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq v]
  show ∀ᶠ y : V hζ hu₀ hP in 𝓝 v, _
  filter_upwards [hg, hcont.continuousAt.eventually (e.open_source.mem_nhds hp)] with y hy hy'
  rw [stripExt_of_mem hζ hu₀ hP d y.2]
  refine ⟨hy', ?_⟩
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hy
  rw [show (⟨(y : HS 2), y.2⟩ : V hζ hu₀ hP) = y from rfl]
  exact hy

theorem bandMap_injective : Function.Injective (bandMap hζ hu₀ hP) := by
  intro x x' h
  have h1 := Causal.Gluing.injective_ι₁ (isOpenEmbedding_j₁ hζ hu₀).injective
    (isOpenEmbedding_opensIncl (W_le_V hζ hu₀ hP)).injective h
  have h2 : orbitMk (Multiplicative ℤ) (x : HSTorus ζ) = orbitMk _ (x' : HSTorus ζ) :=
    congrArg Subtype.val h1
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq h2
  have hl := HSTorus.logF_smul n (x : HSTorus ζ)
  rw [hn] at hl
  obtain ⟨a1, a2⟩ := x.2
  obtain ⟨b1, b2⟩ := x'.2
  have hn1 : n = 1 := DSMisner.eq_one_of_abs_lt (by linarith : (0 : ℝ) < 2 * ζ)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [hn1, one_smul] at hn
  exact Subtype.ext hn

theorem bandMap_ne_leafPt (x : band ζ u₀) {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀) :
    bandMap hζ hu₀ hP x ≠ leafPt hζ hu₀ hP v hv := fun h =>
  ι₂_ℓV_notMem_range_ι₁ hζ hu₀ hP hv ⟨_, h⟩

theorem leafPt_injective {v v' : HS.piece 2 .bdPlus} {hv : v ≠ u₀} {hv' : v' ≠ u₀}
    (h : leafPt hζ hu₀ hP v hv = leafPt hζ hu₀ hP v' hv') : v = v' := by
  have h1 := (SingularChartStructure.isOpenEmbedding_glue_ι₂ (isIsoEmbedding_j₁ hζ hu₀)
    (isIsoEmbedding_j₂ hζ hu₀ hP)).injective h
  have h2 : pairPt u₀ v hv.symm = pairPt u₀ v' hv'.symm :=
    Subtype.ext (congrArg (fun x : V hζ hu₀ hP => (x : HS 2)) h1)
  have h3 := congrArg (dsLabel (-1) neg_one_sq) h2
  rwa [dsLabel_neg_pairPt, dsLabel_neg_pairPt] at h3

/-! ## 3. The candidate leaf `S_v` -/

/-- **The set `S_v`**: the point `ℓpt v` of the cut leaf and the points of the band (over
`dS² ∩ {X > 0}`) whose fixed label `ι₋₁` is `B_ζ v`. -/
def leafSet (v : HS.piece 2 .bdPlus) (hv : v ≠ u₀) : Set (Space hζ hu₀ hP) :=
  {leafPt hζ hu₀ hP v hv} ∪
    {p | ∃ σ : HS.piece 2 .deSitter, 0 < hsTorusX (σ : HS 2) ∧
      dsLabel (-1) neg_one_sq σ = HS.boost (1 : Fin 2) ζ • v ∧
      ∃ h : InBand ζ u₀ (σ : HS 2), p = bandMap hζ hu₀ hP (bandPt h)}

theorem leafSet_subset_dsBand {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀) :
    leafSet hζ hu₀ hP v hv ⊆ dsBand hζ hu₀ hP := by
  rintro p (rfl | ⟨σ, hX, -, h, rfl⟩)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨σ, σ.2, hX, h, rfl⟩

/-- The cut leaf meets `S_v` at `ℓpt v` only. -/
theorem leafPt_mem_leafSet_iff {v w : HS.piece 2 .bdPlus} (hv : v ≠ u₀) (hw : w ≠ u₀) :
    leafPt hζ hu₀ hP w hw ∈ leafSet hζ hu₀ hP v hv ↔ w = v := by
  constructor
  · rintro (h | ⟨σ, -, -, h, e⟩)
    · exact leafPt_injective hζ hu₀ hP h
    · exact absurd e.symm (bandMap_ne_leafPt hζ hu₀ hP _ hw)
  · rintro rfl; exact Or.inl rfl

variable {hζ hu₀ hP} in
/-- **The points of the strip with fixed label `v`, a fixed label of the return map, are in
`S_v`**: above the cut leaf the twist is `P`, below it is `B_ζ`, and `P v = B_ζ v`. -/
theorem strip_mem_leafSet {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀)
    (hfix : (HS.boost (1 : Fin 2) ζ)⁻¹ • P • v = v) {σ : HS 2} (h : σ ∈ V hζ hu₀ hP)
    (hd : σ ∈ HS.piece 2 .deSitter) (hl : dsLabel (-1) neg_one_sq ⟨σ, hd⟩ = v) :
    k₂ hζ hu₀ hP ⟨σ, h⟩ ∈ leafSet hζ hu₀ hP v hv := by
  have hPv : P • v = HS.boost (1 : Fin 2) ζ • v := inv_smul_eq_iff.1 hfix
  rcases id h with (hσ | hσ) | hσ
  · obtain ⟨h', e⟩ := ι₂_of_VMinus hζ hu₀ hP hσ
    obtain ⟨c, hc0, hcX⟩ := hsTorusX_boost ζ (mem_closedDS_of_mem_deSitter hσ.1)
    set ρ : HS.piece 2 .deSitter := HS.boost (1 : Fin 2) ζ • ⟨σ, hd⟩ with hρ
    have e1 : (ρ : HS 2) = HS.boost (1 : Fin 2) ζ • σ := coe_smul_piece _ _
    have h'' : InBand ζ u₀ (ρ : HS 2) := by rw [e1]; exact h'
    refine Or.inr ⟨ρ, by rw [e1, hcX]; exact mul_pos hc0 hσ.2.1, ?_, h'', ?_⟩
    · rw [hρ, dsLabel_smul, hl]
    · exact e.trans (bandMap_congr hζ hu₀ hP h' h'' e1.symm)
  · obtain ⟨_, hd', hl1⟩ := hσ
    refine Or.inl (congrArg _ (Subtype.ext ?_))
    show σ = (pairPt u₀ v hv.symm : HS 2)
    exact congrArg Subtype.val (eq_pairPt (σ := ⟨σ, hd⟩) hv.symm hl1 hl)
  · obtain ⟨h', e⟩ := ι₂_of_VPlus hζ hu₀ hP hσ
    set ρ : HS.piece 2 .deSitter := P • ⟨σ, hd⟩ with hρ
    have e1 : (ρ : HS 2) = P • σ := coe_smul_piece _ _
    have h'' : InBand ζ u₀ (ρ : HS 2) := by rw [e1]; exact h'
    refine Or.inr ⟨ρ, by rw [e1]; exact hσ.2.2.1, ?_, h'', ?_⟩
    · rw [hρ, dsLabel_smul, hl, hPv]
    · exact e.trans (bandMap_congr hζ hu₀ hP h' h'' e1.symm)

variable {hζ hu₀ hP} in
/-- **`S_v` is stable under short steps along the `1`-plaques of every chart.** -/
theorem leafSet_local {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀)
    (hfix : (HS.boost (1 : Fin 2) ζ)⁻¹ • P • v = v) {p : Space hζ hu₀ hP}
    (hp : p ∈ leafSet hζ hu₀ hP v hv) {e : OpenPartialHomeomorph (Space hζ hu₀ hP) (HS 2)}
    (he : e ∈ (surgered hζ hu₀ hP).atlas) (hpe : p ∈ e.source) :
    ∀ᶠ q in 𝓝 p, q ∈ e.source → e q ∈ isoLeaf 1 (e p) → q ∈ leafSet hζ hu₀ hP v hv := by
  rcases hp with rfl | ⟨σ₀, hX, hl, h, rfl⟩
  · set d := leafPt hζ hu₀ hP v hv
    have hV := (ℓV hζ hu₀ hP v hv).2
    set σ₀ : HS.piece 2 .deSitter := pairPt u₀ v hv.symm
    have hF : stripExt hζ hu₀ hP d (σ₀ : HS 2) = d := stripExt_of_mem hζ hu₀ hP d hV
    obtain ⟨g, hg⟩ := strip_reading hζ hu₀ hP d hV he hpe
    have h0 : e d = g • (σ₀ : HS 2) := by
      have := hg.self_of_nhds.2; exact (congrArg e hF).symm.trans this
    have key := eventually_reading_inv hg ((V hζ hu₀ hP).isOpen.mem_nhds hV)
    rw [show stripExt hζ hu₀ hP d (ℓV hζ hu₀ hP v hv : HS 2) = d from hF] at key
    filter_upwards [key] with q hq hqs hql
    rw [h0] at hql
    obtain ⟨hd, hl⟩ := label_eq_of_mem_isoLeaf hql
    rw [dsLabel_neg_pairPt] at hl
    have hqV : g⁻¹ • e q ∈ V hζ hu₀ hP := hq.2.2
    have := strip_mem_leafSet hv hfix hqV hd hl
    rwa [← stripExt_of_mem hζ hu₀ hP d hqV, hq.2.1] at this
  · set d := leafPt hζ hu₀ hP v hv
    have hF : bandExt hζ hu₀ hP d (σ₀ : HS 2) = bandMap hζ hu₀ hP (bandPt h) :=
      bandExt_of_mem hζ hu₀ hP d h
    obtain ⟨g, hg⟩ := band_reading hζ hu₀ hP d h he hpe
    have h0 : e (bandMap hζ hu₀ hP (bandPt h)) = g • (σ₀ : HS 2) := by
      have := hg.self_of_nhds.2; rwa [hF] at this
    have hB : ∀ᶠ σ in 𝓝 (σ₀ : HS 2), InBand ζ u₀ σ := (isOpen_inBand ζ u₀).mem_nhds h
    have hX' : ∀ᶠ σ in 𝓝 (σ₀ : HS 2), 0 < hsTorusX σ :=
      (isOpen_lt continuous_const continuous_hsTorusX).mem_nhds hX
    have key := eventually_reading_inv hg (hB.and hX')
    rw [hF] at key
    filter_upwards [key] with q hq hqs hql
    rw [h0] at hql
    obtain ⟨hd, hl'⟩ := label_eq_of_mem_isoLeaf hql
    have hqB : InBand ζ u₀ (g⁻¹ • e q) := hq.2.2.1
    refine Or.inr ⟨⟨_, hd⟩, hq.2.2.2, hl'.trans hl, hqB, ?_⟩
    rw [← bandExt_of_mem hζ hu₀ hP d hqB, hq.2.1]

end Reading

/-! ## 4. The loop -/

/-- The curve of `HS²` over the fixed label `bdPt β`: for `t ∈ ]β − 1, β[` it is the point with
labels `bdPt t`, `bdPt β` (`pv_eq`). -/
def pv (β t : ℝ) : HS 2 := rayNormalize (HS.pole 2) (pairVec β t)

theorem continuous_pv (β : ℝ) : Continuous (pv β) := by
  have hc : Continuous (pairVec β) := by
    unfold pairVec
    exact continuous_mink3 (by fun_prop) (by fun_prop) (by fun_prop)
  exact continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := rayNormalize (HS.pole 2)) (f := pairVec β)
      (continuousAt_rayNormalize _ (pairVec_ne_zero β t)) hc.continuousAt

theorem pv_eq {β t : ℝ} (ht : t ∈ Ioo (β - 1) β) :
    pv β t = (pairPt (bdPt t) (bdPt β) (bdPt_ne_of_mem ht) : HS 2) := (coe_pairPt_eq ht).symm

theorem dsLe_pv {β t t' : ℝ} (ht : t ∈ Ioo (β - 1) β) (ht' : t' ∈ Ioo (β - 1) β) (h : t ≤ t') :
    DSLe (pv β t) (pv β t') := by
  obtain ⟨s, hs, he, -⟩ := exists_leaf_param ht ht' h
  rw [pv_eq ht, pv_eq ht', ← he]
  nth_rw 1 [← isoCurve_zero 1 (pairPt (bdPt t) (bdPt β) (bdPt_ne_of_mem ht) : HS 2)]
  exact (dsLe_isoCurve_iff (one_pow 2) (pairPt _ _ _).2).2 hs

/-- The lifted angles of a fixed label `v`: `bdPt t₀ = u₀`, `bdPt t₂ = B_ζ u₀` in the window,
`bdPt β = B_ζ v = P v` with `t₀ < t₂ < β < t₀ + 1`. -/
structure LoopData (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2)
    (v : HS.piece 2 .bdPlus) (t₀ t₂ β : ℝ) : Prop where
  ht₀ : t₀ ∈ Win
  ht₀u : bdPt t₀ = u₀
  ht₂ : t₂ ∈ Win
  ht₂u : bdPt t₂ = HS.boost (1 : Fin 2) ζ • u₀
  h02 : t₀ < t₂
  h2β : t₂ < β
  hβ : β < t₀ + 1
  hβB : bdPt β = HS.boost (1 : Fin 2) ζ • v
  hβP : bdPt β = P • v

theorem exists_loopData (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀) (hfix : (HS.boost (1 : Fin 2) ζ)⁻¹ • P • v = v)
    (hexit : ((P • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ u₀) :
    ∃ t₀ t₂ β : ℝ, LoopData ζ u₀ P v t₀ t₂ β := by
  have hmono := strictMonoOn_angF
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hu₀
  have hF₀ : angF t₀ = hsTorusF (u₀ : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
  obtain ⟨hX2, hF2⟩ := boost_smul_u₀ (ζ := ζ) hu₀
  obtain ⟨t₂, ht₂, ht₂u⟩ := PosposLeaf.exists_window hX2
  have hF₂ : angF t₂ = hsTorusF (u₀ : HS 2) + 2 * ζ := by rw [← (window_bdPt ht₂).2, ht₂u, hF2]
  have h02 : t₀ < t₂ := (hmono.lt_iff_lt ht₀ ht₂).1 (by linarith)
  have hPu : P • u₀ = u₀ := Subtype.ext hP
  have hPv : P • v ≠ bdPt t₀ := by
    rw [ht₀u]; intro h; exact hv (smul_left_cancel P (h.trans hPu.symm))
  obtain ⟨β, hβ, hβv⟩ := exists_bdPt_eq hPv
  refine ⟨t₀, t₂, β, ht₀, ht₀u, ht₂, ht₂u, h02, ?_, hβ.2, ?_, hβv⟩
  · by_contra hle
    push Not at hle
    have hβw : β ∈ Win := ⟨by linarith [ht₀.1, hβ.1], by linarith [ht₂.2]⟩
    obtain ⟨hX, hF⟩ := window_bdPt hβw
    apply hexit
    rw [← hβv]
    exact ⟨bdPlus_mem_closedDS _, hX, by rw [hF, ← hF₀]; exact (hmono ht₀ hβw hβ.1).le,
      by rw [hF, ← hF₂]; exact hmono.monotoneOn hβw ht₂ hle⟩
  · rw [hβv]; exact inv_smul_eq_iff.1 hfix

namespace LoopData

variable {v : HS.piece 2 .bdPlus} {t₀ t₂ β : ℝ}

theorem mem (D : LoopData ζ u₀ P v t₀ t₂ β) {t : ℝ} (ht : t ∈ Icc t₀ t₂) : t ∈ Ioo (β - 1) β :=
  ⟨by linarith [D.hβ, ht.1], by linarith [D.h2β, ht.2]⟩

theorem win (D : LoopData ζ u₀ P v t₀ t₂ β) {t : ℝ} (ht : t ∈ Icc t₀ t₂) : t ∈ Win :=
  ⟨by linarith [D.ht₀.1, ht.1], by linarith [D.ht₂.2, ht.2]⟩

theorem pos (D : LoopData ζ u₀ P v t₀ t₂ β) : 0 < hsTorusX (u₀ : HS 2) := by
  rw [← D.ht₀u]; exact (window_bdPt D.ht₀).1

theorem F₀ (D : LoopData ζ u₀ P v t₀ t₂ β) : angF t₀ = hsTorusF (u₀ : HS 2) := by
  rw [← (window_bdPt D.ht₀).2, D.ht₀u]

theorem F₂ (D : LoopData ζ u₀ P v t₀ t₂ β) : angF t₂ = hsTorusF (u₀ : HS 2) + 2 * ζ := by
  rw [← (window_bdPt D.ht₂).2, D.ht₂u, (boost_smul_u₀ (ζ := ζ) D.pos).2]

theorem X_pv (D : LoopData ζ u₀ P v t₀ t₂ β) {t : ℝ} (ht : t ∈ Icc t₀ t₂) :
    0 < hsTorusX (pv β t) ∧ hsTorusF (pv β t) = angF t ∧ pv β t ∈ HS.piece 2 .deSitter := by
  rw [pv_eq (D.mem ht)]
  exact ⟨(window_pairPt (D.win ht) _ _).1, (window_pairPt (D.win ht) _ _).2, (pairPt _ _ _).2⟩

theorem inBand (D : LoopData ζ u₀ P v t₀ t₂ β) {t : ℝ} (ht : t ∈ Ioo t₀ t₂) :
    InBand ζ u₀ (pv β t) := by
  rw [pv_eq (D.mem (Ioo_subset_Icc_self ht))]
  exact inBand_pairPt D.ht₀ D.ht₀u D.ht₂ D.ht₂u ht.1 ht.2 _ _

theorem not_inBand_left (D : LoopData ζ u₀ P v t₀ t₂ β) : ¬ InBand ζ u₀ (pv β t₀) := fun h => by
  have := h.2.1
  rw [(D.X_pv ⟨le_rfl, D.h02.le⟩).2.1, D.F₀] at this
  exact lt_irrefl _ this

variable (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)

/-- The parameter `t₀ + (t₂ − t₀) {s}`. -/
def par (t₀ t₂ s : ℝ) : ℝ := t₀ + (t₂ - t₀) * Int.fract s

/-- **The loop of the fixed label `v`**: `ℓpt v` at the integers, and over `]0, 1[` the points with
labels `bdPt t`, `B_ζ v`, `t` running from `t₀` to `t₂`. -/
def loop (hv : v ≠ u₀) (t₀ t₂ β s : ℝ) : Space hζ hu₀ hP :=
  bandExt hζ hu₀ hP (leafPt hζ hu₀ hP v hv) (pv β (par t₀ t₂ s))

theorem par_mem (D : LoopData ζ u₀ P v t₀ t₂ β) (s : ℝ) : par t₀ t₂ s ∈ Ico t₀ t₂ := by
  have h1 := Int.fract_nonneg s
  have h2 := Int.fract_lt_one s
  have h3 := D.h02
  constructor <;> unfold par <;> nlinarith

theorem loop_periodic (hv : v ≠ u₀) (t₀ t₂ β : ℝ) :
    Function.Periodic (loop hζ hu₀ hP hv t₀ t₂ β) 1 := fun s => by
  simp only [loop, par, Int.fract_add_one]

theorem loop_of_par_eq (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) {s : ℝ}
    (hs : par t₀ t₂ s = t₀) : loop hζ hu₀ hP hv t₀ t₂ β s = leafPt hζ hu₀ hP v hv := by
  rw [loop, hs, bandExt, dif_neg D.not_inBand_left]

theorem loop_of_par_mem (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) {s : ℝ}
    (hs : par t₀ t₂ s ∈ Ioo t₀ t₂) : loop hζ hu₀ hP hv t₀ t₂ β s =
      bandMap hζ hu₀ hP (bandPt (D.inBand hs)) :=
  bandExt_of_mem hζ hu₀ hP _ _

theorem par_zero (t₀ t₂ : ℝ) : par t₀ t₂ 0 = t₀ := by simp [par]

theorem loop_zero (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) :
    loop hζ hu₀ hP hv t₀ t₂ β 0 = leafPt hζ hu₀ hP v hv :=
  D.loop_of_par_eq hζ hu₀ hP hv (par_zero _ _)

/-- **The range of the loop is `S_v`.** -/
theorem range_loop (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) :
    range (loop hζ hu₀ hP hv t₀ t₂ β) = leafSet hζ hu₀ hP v hv := by
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    rcases (D.par_mem s).1.eq_or_lt with h | h
    · exact Or.inl (D.loop_of_par_eq hζ hu₀ hP hv h.symm)
    · have hs : par t₀ t₂ s ∈ Ioo t₀ t₂ := ⟨h, (D.par_mem s).2⟩
      have hI := Ioo_subset_Icc_self hs
      have e := pv_eq (D.mem hI)
      have hB : InBand ζ u₀ (pairPt (bdPt (par t₀ t₂ s)) (bdPt β)
        (bdPt_ne_of_mem (D.mem hI)) : HS 2) := by rw [← e]; exact D.inBand hs
      refine Or.inr ⟨_, ?_, ?_, hB, ?_⟩
      · rw [← e]; exact (D.X_pv hI).1
      · rw [dsLabel_neg_pairPt, D.hβB]
      · rw [D.loop_of_par_mem hζ hu₀ hP hv hs]
        exact bandMap_congr hζ hu₀ hP _ _ e
  · rintro p (rfl | ⟨σ, hX, hl, h, rfl⟩)
    · exact ⟨0, D.loop_zero hζ hu₀ hP hv⟩
    · obtain ⟨a₀, ha₀, a₂, ha₂, t, b, ha₀u, ha₂u, h0, h2, htb, hbt, hbu, hF, hne, hσ⟩ :=
        exists_angles hu₀ hX h
      have e0 : a₀ = t₀ := eq_of_bdPt_eq (ha₀u.trans D.ht₀u.symm)
        (by linarith [ha₀.1, D.ht₀.2]) (by linarith [ha₀.2, D.ht₀.1])
      have e2 : a₂ = t₂ := eq_of_bdPt_eq (ha₂u.trans D.ht₂u.symm)
        (by linarith [ha₂.1, D.ht₂.2]) (by linarith [ha₂.2, D.ht₂.1])
      subst e0 e2
      have h02 := D.h02
      have ht : t ∈ Icc a₀ a₂ := ⟨h0.le, h2.le⟩
      set s := (t - a₀) / (a₂ - a₀) with hs
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hs1 : s < 1 := (div_lt_one (by linarith)).2 (by linarith)
      have hp : par a₀ a₂ s = t := by
        rw [par, Int.fract_eq_self.2 ⟨hs0, hs1⟩, hs, mul_div_cancel₀ _ (by linarith)]; ring
      refine ⟨s, ?_⟩
      have hps : par a₀ a₂ s ∈ Ioo a₀ a₂ := by rw [hp]; exact ⟨h0, h2⟩
      rw [D.loop_of_par_mem hζ hu₀ hP hv hps]
      refine bandMap_congr hζ hu₀ hP _ _ ?_
      rw [hp, pv_eq (D.mem ht), hσ]
      exact congrArg Subtype.val (pairPt_congr _ rfl (by rw [D.hβB, ← hl, hbu]))

/-- **The loop is injective over one period.** -/
theorem injOn_loop (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) :
    InjOn (loop hζ hu₀ hP hv t₀ t₂ β) (Ico 0 1) := by
  have hpar : ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1, par t₀ t₂ a = par t₀ t₂ b → a = b := by
    intro a ha b hb h
    rw [par, par, Int.fract_eq_self.2 ha, Int.fract_eq_self.2 hb] at h
    exact mul_left_cancel₀ (sub_ne_zero.2 D.h02.ne') (add_left_cancel h)
  intro a ha b hb h
  apply hpar a ha b hb
  rcases (D.par_mem a).1.eq_or_lt with h1 | h1 <;> rcases (D.par_mem b).1.eq_or_lt with h2 | h2
  · rw [← h1, ← h2]
  · rw [D.loop_of_par_eq hζ hu₀ hP hv h1.symm,
      D.loop_of_par_mem hζ hu₀ hP hv ⟨h2, (D.par_mem b).2⟩] at h
    exact absurd h.symm (bandMap_ne_leafPt hζ hu₀ hP _ hv)
  · rw [D.loop_of_par_eq hζ hu₀ hP hv h2.symm,
      D.loop_of_par_mem hζ hu₀ hP hv ⟨h1, (D.par_mem a).2⟩] at h
    exact absurd h (bandMap_ne_leafPt hζ hu₀ hP _ hv)
  · have ha' : par t₀ t₂ a ∈ Icc t₀ t₂ := ⟨h1.le, (D.par_mem a).2.le⟩
    have hb' : par t₀ t₂ b ∈ Icc t₀ t₂ := ⟨h2.le, (D.par_mem b).2.le⟩
    rw [D.loop_of_par_mem hζ hu₀ hP hv ⟨h1, (D.par_mem a).2⟩,
      D.loop_of_par_mem hζ hu₀ hP hv ⟨h2, (D.par_mem b).2⟩] at h
    have e : pv β (par t₀ t₂ a) = pv β (par t₀ t₂ b) :=
      congrArg (fun x : band ζ u₀ => (x : HSTorus ζ).val) (bandMap_injective hζ hu₀ hP h)
    have := congrArg hsTorusF e
    rw [(D.X_pv ha').2.1, (D.X_pv hb').2.1] at this
    exact strictMonoOn_angF.injOn (D.win ha') (D.win hb') this

/-- The two ends of the loop, read in the strip: `B_ζ⁻¹ · pv β (t₂ + w)` for `w ≤ 0`,
`P⁻¹ · pv β (t₀ + w)` for `w ≥ 0`. -/
def junction (ζ : ℝ) (P : Causal.Flat.lorentz 2) (t₀ t₂ β w : ℝ) : HS 2 :=
  if w ≤ 0 then (HS.boost (1 : Fin 2) ζ)⁻¹ • pv β (t₂ + w) else P⁻¹ • pv β (t₀ + w)

theorem junction_left (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) :
    (HS.boost (1 : Fin 2) ζ)⁻¹ • pv β t₂ = (pairPt u₀ v hv.symm : HS 2) := by
  have ht : t₂ ∈ Icc t₀ t₂ := ⟨D.h02.le, le_rfl⟩
  rw [pv_eq (D.mem ht), ← coe_smul_piece, smul_pairPt]
  exact congrArg Subtype.val (pairPt_congr _ (by rw [D.ht₂u, inv_smul_smul])
    (by rw [D.hβB, inv_smul_smul]))

include hP in
theorem junction_right (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) :
    P⁻¹ • pv β t₀ = (pairPt u₀ v hv.symm : HS 2) := by
  have ht : t₀ ∈ Icc t₀ t₂ := ⟨le_rfl, D.h02.le⟩
  have hPu : P • u₀ = u₀ := Subtype.ext hP
  rw [pv_eq (D.mem ht), ← coe_smul_piece, smul_pairPt]
  exact congrArg Subtype.val (pairPt_congr _ (by rw [D.ht₀u, inv_smul_eq_iff, hPu])
    (by rw [D.hβP, inv_smul_smul]))

include hP in
theorem continuous_junction (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) :
    Continuous (junction ζ P t₀ t₂ β) := by
  have h1 : Continuous fun w => (HS.boost (1 : Fin 2) ζ)⁻¹ • pv β (t₂ + w) :=
    (continuous_const_smul _).comp ((continuous_pv β).comp (continuous_const.add continuous_id))
  have h2 : Continuous fun w => P⁻¹ • pv β (t₀ + w) :=
    (continuous_const_smul _).comp ((continuous_pv β).comp (continuous_const.add continuous_id))
  refine Continuous.if_le h1 h2 continuous_id continuous_const fun w hw => ?_
  change w = 0 at hw
  subst hw
  rw [add_zero, add_zero, D.junction_left hv, D.junction_right hP hv]

theorem junction_zero (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) :
    junction ζ P t₀ t₂ β 0 = (pairPt u₀ v hv.symm : HS 2) := by
  rw [junction, if_pos le_rfl, add_zero, D.junction_left hv]

include hP in
/-- The junction curve increases for `DSLe` near `0`. -/
theorem dsLe_junction (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) {a b : ℝ}
    (ha : a ∈ Ioo (-(t₂ - t₀)) (t₂ - t₀)) (hb : b ∈ Ioo (-(t₂ - t₀)) (t₂ - t₀)) (hab : a ≤ b) :
    DSLe (junction ζ P t₀ t₂ β a) (junction ζ P t₀ t₂ β b) := by
  have hneg : ∀ {a b : ℝ}, -(t₂ - t₀) < a → b ≤ 0 → a ≤ b →
      DSLe (junction ζ P t₀ t₂ β a) (junction ζ P t₀ t₂ β b) := by
    intro a b h1 h2 h3
    rw [junction, junction, if_pos (h3.trans h2), if_pos h2, dsLe_smul_iff]
    exact dsLe_pv (D.mem ⟨by linarith, by linarith⟩) (D.mem ⟨by linarith, by linarith⟩)
      (by linarith)
  have hform : ∀ {c : ℝ}, 0 ≤ c → junction ζ P t₀ t₂ β c = P⁻¹ • pv β (t₀ + c) := by
    intro c hc
    rcases hc.eq_or_lt with h | h
    · subst h; rw [D.junction_zero hv, add_zero, D.junction_right hP hv]
    · rw [junction, if_neg (not_le.2 h)]
  have hpos : ∀ {a b : ℝ}, 0 ≤ a → b < t₂ - t₀ → a ≤ b →
      DSLe (junction ζ P t₀ t₂ β a) (junction ζ P t₀ t₂ β b) := by
    intro a b h1 h2 h3
    rw [hform h1, hform (h1.trans h3), dsLe_smul_iff]
    exact dsLe_pv (D.mem ⟨by linarith, by linarith⟩) (D.mem ⟨by linarith, by linarith⟩)
      (by linarith)
  rcases le_total b 0 with h | h
  · exact hneg ha.1 h hab
  · rcases le_total a 0 with h' | h'
    · exact dsLe_trans (hneg ha.1 le_rfl h') (hpos le_rfl hb.2 h)
    · exact hpos h' hb.2 hab

/-- Near an integer the loop is the junction curve, read by `ι₂`. -/
theorem loop_eq_junction (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) (n : ℤ) :
    ∀ᶠ s in 𝓝 (n : ℝ), loop hζ hu₀ hP hv t₀ t₂ β s =
      stripExt hζ hu₀ hP (leafPt hζ hu₀ hP v hv) (junction ζ P t₀ t₂ β ((t₂ - t₀) * (s - n))) := by
  have h02 := D.h02
  have hF₀ := D.F₀
  have hF₂ := D.F₂
  have hPinv : P⁻¹ • (u₀ : HS 2) = u₀ := by rw [inv_smul_eq_iff, hP]
  obtain ⟨δ, hδ, hside⟩ := side hζ hu₀ hPinv
  have hcF : ∀ {t : ℝ}, t ∈ Win → ContinuousAt angF t := fun ht =>
    continuousOn_angF.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hw : Tendsto (fun s : ℝ => (t₂ - t₀) * (s - n)) (𝓝 (n : ℝ)) (𝓝 0) := by
    have : Continuous fun s : ℝ => (t₂ - t₀) * (s - n) := by fun_prop
    simpa using this.tendsto (n : ℝ)
  have hadd : ∀ a : ℝ, Tendsto (fun w : ℝ => a + w) (𝓝 0) (𝓝 a) := fun a => by
    have : Continuous fun w : ℝ => a + w := by fun_prop
    simpa using this.tendsto 0
  have E1 : ∀ᶠ w in 𝓝 (0 : ℝ), w ∈ Ioo (-(t₂ - t₀)) (t₂ - t₀) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have E2 : ∀ᶠ w in 𝓝 (0 : ℝ), hsTorusF (u₀ : HS 2) + ζ < angF (t₂ + w) :=
    ((hcF D.ht₂).tendsto.comp (hadd t₂)).eventually_const_lt (by rw [hF₂]; linarith)
  have E3 : ∀ᶠ w in 𝓝 (0 : ℝ), angF (t₀ + w) < hsTorusF (u₀ : HS 2) + min δ ζ :=
    ((hcF D.ht₀).tendsto.comp (hadd t₀)).eventually_lt_const
      (by rw [hF₀]; linarith [lt_min hδ hζ])
  filter_upwards [hw.eventually (E1.and (E2.and E3))] with s ⟨h1, h2, h3⟩
  set w := (t₂ - t₀) * (s - n) with hwdef
  have hd0 : 0 < t₂ - t₀ := by linarith
  rcases lt_trichotomy w 0 with hneg | hz | hpos
  · have hsn : s - n < 0 := by
      by_contra h; push Not at h; exact absurd (mul_nonneg hd0.le h) (not_le.2 hneg)
    have hsn' : -1 < s - n := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_left h hd0.le
      linarith [h1.1]
    have hfr : Int.fract s = s - (n - 1) := by
      rw [Int.fract, show ⌊s⌋ = n - 1 from
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩]
      push_cast; ring
    have hpar : par t₀ t₂ s = t₂ + w := by rw [par, hfr, hwdef]; ring
    have hI : t₂ + w ∈ Ioo t₀ t₂ := ⟨by linarith [h1.1], by linarith⟩
    obtain ⟨x1, x2, x3⟩ := D.X_pv (Ioo_subset_Icc_self hI)
    have hρ : (HS.boost (1 : Fin 2) ζ)⁻¹ • pv β (t₂ + w) ∈ VMinus ζ u₀ := by
      have hc := mem_closedDS_of_mem_deSitter x3
      have hF := hsTorusF_boost (-ζ) ((mem_hsTorusOmega_iff_of_mem_closedDS hc).2 x1.ne')
      obtain ⟨c, hc0, hcX⟩ := hsTorusX_boost (-ζ) hc
      rw [boost_inv]
      refine ⟨(HS.smul_mem_piece_iff _).2 x3, by rw [hcX]; exact mul_pos hc0 x1, ?_, ?_⟩
      · show hsTorusF (u₀ : HS 2) - ζ < _
        rw [hF, x2]; linarith
      · show _ < hsTorusF (u₀ : HS 2)
        have := strictMonoOn_angF (D.win (Ioo_subset_Icc_self hI)) D.ht₂ hI.2
        rw [hF, x2]; linarith
    obtain ⟨h', e⟩ := ι₂_of_VMinus hζ hu₀ hP hρ
    rw [junction, if_pos hneg.le, stripExt_of_mem hζ hu₀ hP _ (Or.inl (Or.inl hρ))]
    refine Eq.trans ?_ e.symm
    rw [D.loop_of_par_mem hζ hu₀ hP hv (by rw [hpar]; exact hI)]
    exact bandMap_congr hζ hu₀ hP _ _ (by rw [hpar, smul_inv_smul])
  · have hsn : s = n := by
      have := (mul_eq_zero.1 (hwdef.symm.trans hz)).resolve_left hd0.ne'
      linarith
    rw [hz, D.junction_zero hv,
      D.loop_of_par_eq hζ hu₀ hP hv (by rw [hsn, par, Int.fract_intCast, mul_zero, add_zero])]
    exact (stripExt_of_mem hζ hu₀ hP _ (ℓV hζ hu₀ hP v hv).2).symm
  · have hsn : 0 < s - n := by
      by_contra h; push Not at h
      exact absurd (mul_nonpos_of_nonneg_of_nonpos hd0.le h) (not_le.2 hpos)
    have hsn' : s - n < 1 := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_left h hd0.le
      linarith [h1.2]
    have hfr : Int.fract s = s - n := by
      rw [Int.fract, show ⌊s⌋ = n from Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
    have hpar : par t₀ t₂ s = t₀ + w := by rw [par, hfr]
    have hI : t₀ + w ∈ Ioo t₀ t₂ := ⟨by linarith, by linarith [h1.2]⟩
    obtain ⟨x1, x2, x3⟩ := D.X_pv (Ioo_subset_Icc_self hI)
    have hlo : hsTorusF (u₀ : HS 2) < hsTorusF (pv β (t₀ + w)) := by
      rw [x2, ← hF₀]
      exact strictMonoOn_angF D.ht₀ (D.win (Ioo_subset_Icc_self hI)) hI.1
    have hhi : hsTorusF (pv β (t₀ + w)) < hsTorusF (u₀ : HS 2) + min δ ζ := by rw [x2]; exact h3
    obtain ⟨r1, r2, r3⟩ := hside _ x3 x1 hlo (by linarith [min_le_left δ ζ])
    have hρ : P⁻¹ • pv β (t₀ + w) ∈ VPlus ζ u₀ P := by
      refine ⟨⟨(HS.smul_mem_piece_iff _).2 x3, r1, r2, r3⟩, ?_⟩
      rw [mem_preimage]
      simp only [smul_inv_smul]
      exact ⟨x3, x1, hlo, by linarith [min_le_right δ ζ]⟩
    obtain ⟨h', e⟩ := ι₂_of_VPlus hζ hu₀ hP hρ
    rw [junction, if_neg (not_le.2 hpos), stripExt_of_mem hζ hu₀ hP _ (Or.inr hρ)]
    refine Eq.trans ?_ e.symm
    rw [D.loop_of_par_mem hζ hu₀ hP hv (by rw [hpar]; exact hI)]
    exact bandMap_congr hζ hu₀ hP _ _ (by rw [hpar, smul_inv_smul])

/-- **The loop is a closed causal curve.** -/
theorem isClosedCausalCurve_loop (D : LoopData ζ u₀ P v t₀ t₂ β) (hv : v ≠ u₀) :
    (surgered hζ hu₀ hP).IsClosedCausalCurve (loop hζ hu₀ hP hv t₀ t₂ β) := by
  have h02 := D.h02
  have hd0 : 0 < t₂ - t₀ := by linarith
  set γ := loop hζ hu₀ hP hv t₀ t₂ β with hγ
  have key : ∀ s, ContinuousAt γ s ∧ ∃ e ∈ (surgered hζ hu₀ hP).atlas, ∃ ε > 0,
      ∀ s₁ ∈ Ioo (s - ε) (s + ε), γ s₁ ∈ e.source ∧
        ∀ s₂ ∈ Ioo (s - ε) (s + ε), s₁ ≤ s₂ → DSLe (e (γ s₁)) (e (γ s₂)) := by
    intro s
    obtain ⟨e, he, hse⟩ := (surgered hζ hu₀ hP).exists_chart (x := γ s)
      (by rw [surgered_sing]; exact notMem_empty _)
    rcases (Int.fract_nonneg s).eq_or_lt with h0 | h0
    · -- an integer: the junction curve, in the strip
      obtain ⟨n, hn⟩ : ∃ n : ℤ, s = n := ⟨⌊s⌋, by have := Int.self_sub_floor s; linarith⟩
      subst hn
      set d := leafPt hζ hu₀ hP v hv
      set x : ℝ → HS 2 := fun t => junction ζ P t₀ t₂ β ((t₂ - t₀) * (t - n)) with hx
      have hxc : Continuous x := (D.continuous_junction hP hv).comp (by fun_prop)
      have hx0 : x n = (ℓV hζ hu₀ hP v hv : HS 2) := by
        rw [hx]; simp only [sub_self, mul_zero]; exact D.junction_zero hv
      have hγn : γ n = k₂ hζ hu₀ hP ⟨_, (ℓV hζ hu₀ hP v hv).2⟩ :=
        D.loop_of_par_eq hζ hu₀ hP hv (by rw [par, Int.fract_intCast, mul_zero, add_zero])
      obtain ⟨g, hg⟩ := strip_reading hζ hu₀ hP d (ℓV hζ hu₀ hP v hv).2 he (hγn ▸ hse)
      refine causalAt_of_reading he (g := g) (x := x) hxc.continuousAt ?_ ⟨1, one_pos, ?_⟩
      · have ht : Tendsto x (𝓝 (n : ℝ)) (𝓝 (ℓV hζ hu₀ hP v hv : HS 2)) := hx0 ▸ hxc.tendsto _
        filter_upwards [ht.eventually hg, D.loop_eq_junction hζ hu₀ hP hv n] with t h1 h2
        rw [hγ, h2]; exact h1
      · intro a ha b hb hab
        refine D.dsLe_junction hP hv ?_ ?_ (mul_le_mul_of_nonneg_left (by linarith) hd0.le) <;>
          constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
    · -- off the integers: the curve over the fixed label, in the band
      set n := ⌊s⌋ with hn
      have hfl : (n : ℝ) < s := by have := Int.self_sub_floor s; linarith
      have hfl' : s < n + 1 := Int.lt_floor_add_one s
      set d := leafPt hζ hu₀ hP v hv
      set x : ℝ → HS 2 := fun t => pv β (t₀ + (t₂ - t₀) * (t - n)) with hx
      have hxc : Continuous x := (continuous_pv β).comp (by fun_prop)
      have hfr : ∀ t ∈ Ioo (n : ℝ) (n + 1), Int.fract t = t - n := fun t ht => by
        rw [Int.fract, show ⌊t⌋ = n from Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩]
      have hI : ∀ t ∈ Ioo (n : ℝ) (n + 1), t₀ + (t₂ - t₀) * (t - n) ∈ Ioo t₀ t₂ := fun t ht =>
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have hγx : ∀ t ∈ Ioo (n : ℝ) (n + 1), γ t = bandExt hζ hu₀ hP d (x t) := fun t ht => by
        rw [hγ, loop, par, hfr t ht]
      have hB : InBand ζ u₀ (x s) := D.inBand (hI s ⟨hfl, hfl'⟩)
      have hγs : γ s = bandMap hζ hu₀ hP (bandPt hB) := by
        rw [hγx s ⟨hfl, hfl'⟩, bandExt_of_mem hζ hu₀ hP d hB]
      obtain ⟨g, hg⟩ := band_reading hζ hu₀ hP d hB he (hγs ▸ hse)
      refine causalAt_of_reading he (g := g) (x := x) hxc.continuousAt ?_
        ⟨min (s - n) (n + 1 - s), lt_min (by linarith) (by linarith), ?_⟩
      · filter_upwards [hxc.continuousAt.eventually hg, Ioo_mem_nhds hfl hfl'] with t h1 h2
        rw [hγx t h2]; exact h1
      · have m1 := min_le_left (s - n) (n + 1 - s)
        have m2 := min_le_right (s - n) (n + 1 - s)
        intro a ha b hb hab
        have ha' : a ∈ Ioo (n : ℝ) (n + 1) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
        have hb' : b ∈ Ioo (n : ℝ) (n + 1) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
        exact dsLe_pv (D.mem (Ioo_subset_Icc_self (hI a ha')))
          (D.mem (Ioo_subset_Icc_self (hI b hb'))) (by nlinarith)
  refine ⟨⟨continuous_iff_continuousAt.2 fun s => (key s).1, fun s => (key s).2⟩,
    loop_periodic hζ hu₀ hP hv t₀ t₂ β, 0, 1 / 2, fun h => ?_⟩
  have := D.injOn_loop hζ hu₀ hP hv ⟨le_rfl, one_pos⟩ ⟨by norm_num, by norm_num⟩ h
  norm_num at this

end LoopData

/-! ## 5. The leaf of a fixed label -/

/-- **The `1`-leaf through a point of the cut leaf whose label is fixed by the return map**: for
`v ≠ u₀` with `B_ζ⁻¹ P v = v` and `P v` off the exit arc, the `1`-leaf `isoFolLeaf 1 (ℓpt v)` of the
surgered surface **is** `S_v` (`leafSet`); it is compact; and it is the range of a closed causal
curve `γ`, with `γ 0 = ℓpt v`, injective on `[0, 1[`. -/
theorem isoFolLeaf_of_returnFixed (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀)
    (hfix : (HS.boost (1 : Fin 2) ζ)⁻¹ • P • v = v)
    (hexit : ((P • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ u₀) :
    (surgered hζ hu₀ hP).isoFolLeaf 1 (leafPt hζ hu₀ hP v hv) = leafSet hζ hu₀ hP v hv ∧
      IsCompact (leafSet hζ hu₀ hP v hv) ∧
      ∃ γ : ℝ → Space hζ hu₀ hP, (surgered hζ hu₀ hP).IsClosedCausalCurve γ ∧
        γ 0 = leafPt hζ hu₀ hP v hv ∧ range γ = leafSet hζ hu₀ hP v hv ∧ InjOn γ (Ico 0 1) := by
  haveI := PosposGlue.t2Space hζ hu₀ hP
  obtain ⟨t₀, t₂, β, D⟩ := exists_loopData hζ hu₀ hP hv hfix hexit
  have hccc := D.isClosedCausalCurve_loop hζ hu₀ hP hv
  have hr := D.range_loop hζ hu₀ hP hv
  have hK : IsCompact (leafSet hζ hu₀ hP v hv) := by
    rw [← hr, ← (LoopData.loop_periodic hζ hu₀ hP hv t₀ t₂ β).image_Icc one_pos 0]
    exact isCompact_Icc.image hccc.1.1
  refine ⟨Subset.antisymm ?_ ?_, hK, _, hccc, D.loop_zero hζ hu₀ hP hv, hr,
    D.injOn_loop hζ hu₀ hP hv⟩
  · exact isoFolLeaf_subset_of_local (one_pow 2) hK.isClosed
      (fun p hp e he hpe => leafSet_local hv hfix hp he hpe) (Or.inl rfl)
  · rintro p (rfl | ⟨σ, hX, hl, h, rfl⟩)
    · exact (cutLeaf_rel_refl hζ hu₀ hP hv).isoLeafRel
    · have hPl : P⁻¹ • dsLabel (-1) neg_one_sq σ = v := by
        rw [hl, inv_smul_eq_iff]; exact (inv_smul_eq_iff.1 hfix).symm
      obtain ⟨hv', hrel⟩ := band_from_cutLeaf hζ hu₀ hP hX h fun h' => absurd h' (by
        rw [hl, ← inv_smul_eq_iff.1 hfix]; exact hexit)
      rw [ℓV_congr hζ hu₀ hP hPl hv' hv] at hrel
      exact hrel.isoLeafRel

/-- **Two distinct fixed labels have disjoint leaves.** -/
theorem disjoint_leafSet (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {v w : HS.piece 2 .bdPlus} (hv : v ≠ u₀) (hw : w ≠ u₀)
    (hvw : v ≠ w) : Disjoint (leafSet hζ hu₀ hP v hv) (leafSet hζ hu₀ hP w hw) := by
  rw [Set.disjoint_left]
  rintro p (rfl | ⟨σ, -, hl, h, rfl⟩) h2
  · exact hvw ((leafPt_mem_leafSet_iff hζ hu₀ hP hw hv).1 h2)
  · rcases h2 with h2 | ⟨σ', -, hl', h', e⟩
    · exact bandMap_ne_leafPt hζ hu₀ hP _ hw h2
    · have e1 : σ = σ' := Subtype.ext
        (congrArg (fun x : band ζ u₀ => (x : HSTorus ζ).val) (bandMap_injective hζ hu₀ hP e))
      subst e1
      exact hvw (smul_left_cancel _ (hl.symm.trans hl'))

/-! ## 6. CCC leaves, and their transport -/

/-- **A CCC which is a leaf of `𝓕₂`**: `L` is the `1`-leaf `isoFolLeaf 1 x` through a regular
de Sitter point `x`, it is compact, and it is the range of a closed causal curve injective on
`[0, 1[`. -/
def IsCCCLeaf {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) (L : Set M) : Prop :=
  (∃ x ∈ A.regDeSitter, A.isoFolLeaf 1 x = L) ∧ IsCompact L ∧
    ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ = L ∧ InjOn γ (Ico 0 1)

section Transport

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M}
  {B : SingularHSStructure N} {Φ : OpenPartialHomeomorph M N}

/-- **An HS-isomorphism from the whole surface onto the regular part of another maps leaves onto
leaves** (the target need not be the whole surface, as in `SingularHSStructure.IsIso.image_isoFolLeaf`:
a leaf has no singular point). -/
theorem image_isoFolLeaf_of_target_regular {ε : ℝ} (hΦ : A.IsIso B Φ) (hε : ε ^ 2 = 1)
    (hsrc : Φ.source = univ) (htgt : Φ.target = B.singᶜ) (x : M) :
    Φ '' A.isoFolLeaf ε x = B.isoFolLeaf ε (Φ x) := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact hΦ.isoLeafRel_map hε hsrc hy
  · have hinv : ∀ y, Φ.symm (Φ y) = y := fun y => Φ.left_inv (hsrc ▸ mem_univ y)
    have step : ∀ p q, B.IsoArc ε p q → p ∈ Φ.target →
        q ∈ Φ.target ∧ A.IsoLeafRel ε (Φ.symm p) (Φ.symm q) := by
      rintro p q ⟨e, he, hd, c, a, b, hc, rfl, rfl, hl⟩ -
      have ht : ∀ t ∈ uIcc a b, c t ∈ Φ.target := fun t ht => by
        rw [htgt]
        intro hs
        have : c t ∈ GX.support B.atlas :=
          GX.mem_support.2 ⟨e, he, (hl t ht).1⟩
        rw [B.support_eq] at this
        exact this hs
      exact ⟨ht b right_mem_uIcc, hΦ.symm.isoLeafRel_of_arc hε he hc hd fun t h =>
        ⟨by rw [OpenPartialHomeomorph.symm_source]; exact ht t h, hl t h⟩⟩
    intro w hw
    have hx : Φ x ∈ Φ.target := Φ.map_source (hsrc ▸ mem_univ x)
    have key : w ∈ Φ.target ∧ A.IsoLeafRel ε (Φ.symm (Φ x)) (Φ.symm w) := by
      induction hw with
      | single h => exact step _ _ h hx
      | tail _ h ih =>
        obtain ⟨h1, h2⟩ := step _ _ h ih.1
        exact ⟨h1, SingularHSStructure.isoLeafRel_trans ih.2 h2⟩
    rw [hinv] at key
    exact ⟨_, key.2, Φ.right_inv key.1⟩

theorem IsCCCLeaf.image {L : Set M} (h : IsCCCLeaf A L) (hΦ : A.IsIso B Φ)
    (hsrc : Φ.source = univ) (htgt : Φ.target = B.singᶜ) : IsCCCLeaf B (Φ '' L) := by
  obtain ⟨⟨x, hx, rfl⟩, hK, γ, hγ, hr, hinj⟩ := h
  have hΦc : Continuous Φ := by rw [← continuousOn_univ, ← hsrc]; exact Φ.continuousOn
  refine ⟨⟨Φ x, (SingularHSStructure.isoLeafRel_regDeSitter (one_pow 2) (hΦ.isoLeafRel_map
    (one_pow 2) hsrc (SingularHSStructure.isoLeafRel_refl hx))).1,
    (image_isoFolLeaf_of_target_regular hΦ (one_pow 2) hsrc htgt x).symm⟩, hK.image hΦc, Φ ∘ γ,
    isClosedCausalCurve_comp_of_isIso hΦ hsrc hγ, by rw [range_comp, hr], fun a ha b hb hab =>
      hinj ha hb (Φ.injOn (by rw [hsrc]; trivial) (by rw [hsrc]; trivial) hab)⟩

end Transport

/-! ## 7. The headline: two CCC, leaves of `𝓕₂`, for `λ > −tanh(ζ/4)` -/

/-- The leaf of a fixed label is a CCC leaf. -/
theorem isCCCLeaf_leafSet (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀)
    (hfix : (HS.boost (1 : Fin 2) ζ)⁻¹ • P • v = v)
    (hexit : ((P • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ u₀) :
    IsCCCLeaf (surgered hζ hu₀ hP) (leafSet hζ hu₀ hP v hv) := by
  obtain ⟨h1, h2, γ, h3, -, h4, h5⟩ := isoFolLeaf_of_returnFixed hζ hu₀ hP hv hfix hexit
  exact ⟨⟨_, (SingularHSStructure.isoLeafRel_regDeSitter (one_pow 2)
    (cutLeaf_rel_refl hζ hu₀ hP hv).isoLeafRel).1, h1⟩, h2, γ, h3, h4, h5⟩

theorem leafSet_subset_region (hζ : 0 < ζ) (l : ℝ) {v : HS.piece 2 .bdPlus} (hv : v ≠ baseU) :
    leafSet hζ hsTorusX_baseU (parab_smul_baseU l) v hv ⊆ region hζ l := by
  rw [region_eq_dsBand]; exact leafSet_subset_dsBand _ _ _ hv

/-- A fixed point `w ∉ E` of `R_{−λ}` gives a label `v = C⁻¹ w`, `v ≠ u₀`, fixed by the return map
and with `P_λ v` off the exit arc. -/
theorem fixedLabel_of_fixed (hζ : 0 < ζ) (l : ℝ) {w : RP1} (hw : w ∉ Pospos.E ζ 1)
    (hfix : Pospos.R ζ 1 (-l) • w = w) :
    rp1ToBdPlus (frameC⁻¹ • w) ≠ baseU ∧
      (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • rp1ToBdPlus (frameC⁻¹ • w) =
        rp1ToBdPlus (frameC⁻¹ • w) ∧
      ((PosposGlue.parab l • rp1ToBdPlus (frameC⁻¹ • w) : HS.piece 2 .bdPlus) : HS 2) ∉
        exitArc ζ baseU :=
  ⟨ne_baseU_of_fixed hζ l (returnLabel_fixed ζ l hfix), returnLabel_fixed ζ l hfix,
    (mem_exitArc_baseU_iff' ζ _).not.2 (exit_of_fixed ζ l hfix hw)⟩

/-- **(Headline) For `λ > −tanh(ζ/4)` the surgered de Sitter region has two disjoint CCC, leaves of
`𝓕₂`** (l.2168–2169): two photons `v₁ ≠ v₂`, both `≠ u₀` and fixed by the return map
`B_ζ⁻¹ P_λ`, such that the `1`-leaves `isoFolLeaf 1 (ℓpt v₁)` and `isoFolLeaf 1 (ℓpt v₂)` are
disjoint, lie in the region `D′`, are the explicit sets `S_{v₁}`, `S_{v₂}`, and are CCC leaves
(`IsCCCLeaf`: compact, and each the range of a closed causal curve injective on `[0, 1[`). -/
theorem exists_two_closed_leaves (hζ : 0 < ζ) {l : ℝ} (hl : -Real.tanh (ζ / 4) < l) :
    ∃ v₁ v₂ : HS.piece 2 .bdPlus, ∃ (hv₁ : v₁ ≠ baseU) (hv₂ : v₂ ≠ baseU), v₁ ≠ v₂ ∧
      (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v₁ = v₁ ∧
      (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v₂ = v₂ ∧
      Disjoint ((Surf hζ l).isoFolLeaf 1 (cutPt hζ l v₁ hv₁))
        ((Surf hζ l).isoFolLeaf 1 (cutPt hζ l v₂ hv₂)) ∧
      ((Surf hζ l).isoFolLeaf 1 (cutPt hζ l v₁ hv₁) ⊆ region hζ l ∧
        (Surf hζ l).isoFolLeaf 1 (cutPt hζ l v₁ hv₁) =
          leafSet hζ hsTorusX_baseU (parab_smul_baseU l) v₁ hv₁ ∧
        IsCCCLeaf (Surf hζ l) ((Surf hζ l).isoFolLeaf 1 (cutPt hζ l v₁ hv₁))) ∧
      ((Surf hζ l).isoFolLeaf 1 (cutPt hζ l v₂ hv₂) ⊆ region hζ l ∧
        (Surf hζ l).isoFolLeaf 1 (cutPt hζ l v₂ hv₂) =
          leafSet hζ hsTorusX_baseU (parab_smul_baseU l) v₂ hv₂ ∧
        IsCCCLeaf (Surf hζ l) ((Surf hζ l).isoFolLeaf 1 (cutPt hζ l v₂ hv₂))) := by
  obtain ⟨-, w₁, w₂, hne, hfixiff, hw₁, hw₂⟩ :=
    Pospos.survival hζ one_pos (l := -l) (by rw [mul_one]; linarith)
  obtain ⟨hv₁, hf₁, hx₁⟩ := fixedLabel_of_fixed hζ l hw₁ ((hfixiff w₁).2 (Or.inl rfl))
  obtain ⟨hv₂, hf₂, hx₂⟩ := fixedLabel_of_fixed hζ l hw₂ ((hfixiff w₂).2 (Or.inr rfl))
  have hvne : rp1ToBdPlus (frameC⁻¹ • w₁) ≠ rp1ToBdPlus (frameC⁻¹ • w₂) := fun h =>
    hne (smul_left_cancel _ (rp1ToBdPlus.injective h))
  have e₁ := (isoFolLeaf_of_returnFixed hζ hsTorusX_baseU (parab_smul_baseU l) hv₁ hf₁ hx₁).1
  have e₂ := (isoFolLeaf_of_returnFixed hζ hsTorusX_baseU (parab_smul_baseU l) hv₂ hf₂ hx₂).1
  refine ⟨_, _, hv₁, hv₂, hvne, hf₁, hf₂, ?_, ⟨?_, e₁, ?_⟩, ⟨?_, e₂, ?_⟩⟩
  · rw [e₁, e₂]; exact disjoint_leafSet hζ _ _ hv₁ hv₂ hvne
  · rw [e₁]; exact leafSet_subset_region hζ l hv₁
  · rw [e₁]; exact isCCCLeaf_leafSet hζ _ _ hv₁ hf₁ hx₁
  · rw [e₂]; exact leafSet_subset_region hζ l hv₂
  · rw [e₂]; exact isCCCLeaf_leafSet hζ _ _ hv₂ hf₂ hx₂

/-! ## 8. The completed surface -/

open PosposComplete PosposLink in
/-- **The same on the completed surface** (`λ ≠ 0`, `λ > −tanh(ζ/4)`): there is a compact
completed surface (one cut chart `D` of one light-like circle, from
`GX.PosposIso.pospos_complete_iso`), singular exactly at `x̄` and `ȳ`, with two disjoint CCC leaves
contained in `Φ (D′)`. Two clauses tie it to `λ`: `Φ` is an HS-isomorphism from `Surf hζ λ` onto the
complement of `{x̄, ȳ}`, and the link has type `.lightlike false true 2` iff `λ < 0`,
`.lightlike false false 2` iff `0 < λ`. -/
theorem completed_exists_two_closed_leaves (hζ : 0 < ζ) {l : ℝ} (hl0 : l ≠ 0)
    (hl : -Real.tanh (ζ / 4) < l) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L)
      (D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU),
      ((GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false true 2) ↔ l < 0) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false false 2) ↔ 0 < l) ∧
      CompactSpace (D.Space hζ hsTorusX_baseU) ∧
      IsSingularHSSurface (D.Space hζ hsTorusX_baseU) (D.completed hζ hsTorusX_baseU) ∧
      (D.completed hζ hsTorusX_baseU).sing =
        {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU} ∧
      ∃ Φ : OpenPartialHomeomorph (Sp hζ l) (D.Space hζ hsTorusX_baseU),
        Φ.source = univ ∧ Φ.target = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU}ᶜ ∧
        (Surf hζ l).IsIso (D.completed hζ hsTorusX_baseU) Φ ∧
        ∃ L₁ L₂ : Set (D.Space hζ hsTorusX_baseU), Disjoint L₁ L₂ ∧
          L₁ ⊆ Φ '' region hζ l ∧ L₂ ⊆ Φ '' region hζ l ∧
          IsCCCLeaf (D.completed hζ hsTorusX_baseU) L₁ ∧
          IsCCCLeaf (D.completed hζ hsTorusX_baseU) L₂ := by
  obtain ⟨L, tL, cs, hcs, hL, -, -, -, -, -, -, -, -, ht₁, ht₂, D, hcpt, hsurf, hsing, Φ, hsrc, htgt,
    hiso, -, -⟩ := PosposIso.pospos_complete_iso hζ hl0
  obtain ⟨v₁, v₂, hv₁, hv₂, -, -, -, hd, ⟨r₁, -, c₁⟩, ⟨r₂, -, c₂⟩⟩ := exists_two_closed_leaves hζ hl
  have ht : Φ.target = (D.completed hζ hsTorusX_baseU).singᶜ := by rw [htgt, hsing]
  exact ⟨L, tL, cs, hcs, hL, D, ht₁, ht₂, hcpt, hsurf, hsing, Φ, hsrc, htgt, hiso, _, _,
    (Set.disjoint_image_iff (fun a b h =>
      Φ.injOn (by rw [hsrc]; trivial) (by rw [hsrc]; trivial) h)).2 hd,
    image_mono r₁, image_mono r₂, c₁.image hiso hsrc ht, c₂.image hiso hsrc ht⟩

/-! ## 9. There are no others: the compact leaves of the region -/

section Classification

/-- A curve of the band converging to a point off `dS²` has no cluster point in the region: read in
the band and in the strip, the region is locally `dS²`. -/
theorem not_clusterPt_of_tendsto (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {ι : Type*} {f : Filter ι} {x : ι → HS 2} {z : HS 2}
    (hx : Tendsto x f (𝓝 z)) (hz : z ∉ HS.piece 2 .deSitter) (hB : ∀ᶠ i in f, InBand ζ u₀ (x i))
    (d : Space hζ hu₀ hP) {q : Space hζ hu₀ hP} (hq : q ∈ dsBand hζ hu₀ hP) :
    ¬ ClusterPt q (Filter.map (fun i => bandExt hζ hu₀ hP d (x i)) f) := by
  intro hcl
  have hinj : ∀ {σ τ : HS 2} (h : InBand ζ u₀ σ) (h' : InBand ζ u₀ τ),
      bandMap hζ hu₀ hP (bandPt h) = bandMap hζ hu₀ hP (bandPt h') → σ = τ := fun h h' e =>
    congrArg (fun x : band ζ u₀ => (x : HSTorus ζ).val) (bandMap_injective hζ hu₀ hP e)
  obtain ⟨e, he, hqe⟩ := (surgered hζ hu₀ hP).exists_chart (x := q)
    (by rw [surgered_sing]; exact notMem_empty _)
  have hsep : ∀ {σ : HS 2}, σ ∈ HS.piece 2 .deSitter → ∃ U N : Set (HS 2),
      IsOpen U ∧ IsOpen N ∧ σ ∈ U ∧ z ∈ N ∧ Disjoint U N := fun hσ =>
    t2_separation fun h => hz (h ▸ hσ)
  rcases dsBand_cases hζ hu₀ hP hq with ⟨w, hw, rfl⟩ | ⟨σ, hd, -, h, rfl⟩
  · have hV := (ℓV hζ hu₀ hP w hw).2
    set σ : HS 2 := (ℓV hζ hu₀ hP w hw : HS 2) with hσdef
    have hd : σ ∈ HS.piece 2 .deSitter := (pairPt u₀ w hw.symm).2
    obtain ⟨g, hg⟩ := strip_reading hζ hu₀ hP d hV he hqe
    obtain ⟨U, N, hU, hN, hσU, hzN, hUN⟩ :=
      hsep ((HS.smul_mem_piece_iff (HS.boost (1 : Fin 2) ζ)).2 hd)
    obtain ⟨U', N', hU', hN', hσU', hzN', hUN'⟩ := hsep ((HS.smul_mem_piece_iff P).2 hd)
    have E1 : ∀ᶠ y in 𝓝 σ, y ∈ V hζ hu₀ hP := (V hζ hu₀ hP).isOpen.mem_nhds hV
    have E2 : ∀ᶠ y in 𝓝 σ, HS.boost (1 : Fin 2) ζ • y ∈ U :=
      (continuous_const_smul _).continuousAt.eventually (hU.mem_nhds hσU)
    have E3 : ∀ᶠ y in 𝓝 σ, P • y ∈ U' :=
      (continuous_const_smul _).continuousAt.eventually (hU'.mem_nhds hσU')
    have key := eventually_reading_inv hg (E1.and (E2.and E3))
    rw [show stripExt hζ hu₀ hP d σ = leafPt hζ hu₀ hP w hw from
      stripExt_of_mem hζ hu₀ hP d hV] at key
    obtain ⟨i, ⟨-, h1, h2, h3, h4⟩, hiB, hiN, hiN'⟩ := ((frequently_map.1 (hcl.frequently
      key)).and_eventually (hB.and ((hx.eventually (hN.mem_nhds hzN)).and
        (hx.eventually (hN'.mem_nhds hzN'))))).exists
    rw [bandExt_of_mem hζ hu₀ hP d hiB] at h1 h2 h3 h4
    set y := g⁻¹ • e (bandMap hζ hu₀ hP (bandPt hiB))
    rw [stripExt_of_mem hζ hu₀ hP d h2] at h1
    rcases id h2 with (hy | hy) | hy
    · obtain ⟨h', e'⟩ := ι₂_of_VMinus hζ hu₀ hP hy
      have := hinj h' hiB (e'.symm.trans h1)
      exact Set.disjoint_left.1 hUN (this ▸ h3) hiN
    · have hyW : y ∉ W ζ u₀ P := fun h => Set.disjoint_left.1 (leaf_disjoint_W hu₀ ζ P) hy h
      have hr : k₂ hζ hu₀ hP ⟨y, h2⟩ ∈ range (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) := by
        rw [h1]; exact ⟨_, rfl⟩
      obtain ⟨m, hm⟩ := hr
      obtain ⟨w', -, hw'⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff (isOpenEmbedding_j₁ hζ hu₀).injective
        (isOpenEmbedding_opensIncl (W_le_V hζ hu₀ hP)).injective).1 hm
      have : (w' : HS 2) = y := congrArg Subtype.val hw'
      exact hyW (this ▸ w'.2)
    · obtain ⟨h', e'⟩ := ι₂_of_VPlus hζ hu₀ hP hy
      have := hinj h' hiB (e'.symm.trans h1)
      exact Set.disjoint_left.1 hUN' (this ▸ h4) hiN'
  · obtain ⟨g, hg⟩ := band_reading hζ hu₀ hP d h he hqe
    obtain ⟨U, N, hU, hN, hσU, hzN, hUN⟩ := hsep hd
    have E1 : ∀ᶠ y in 𝓝 σ, InBand ζ u₀ y := (isOpen_inBand ζ u₀).mem_nhds h
    have E2 : ∀ᶠ y in 𝓝 σ, y ∈ U := hU.mem_nhds hσU
    have key := eventually_reading_inv hg (E1.and E2)
    rw [bandExt_of_mem hζ hu₀ hP d h] at key
    obtain ⟨i, ⟨-, h1, h2, h3⟩, hiB, hiN⟩ := ((frequently_map.1 (hcl.frequently
      key)).and_eventually (hB.and (hx.eventually (hN.mem_nhds hzN)))).exists
    rw [bandExt_of_mem hζ hu₀ hP d hiB] at h1 h2 h3
    rw [bandExt_of_mem hζ hu₀ hP d h2] at h1
    exact Set.disjoint_left.1 hUN (hinj h2 hiB h1 ▸ h3) hiN

variable (hζ : 0 < ζ) (l : ℝ)

/-- **A compact leaf has no ray converging off `dS²`.** -/
theorem false_of_ray {p : Sp hζ l} (hK : IsCompact ((Surf hζ l).isoFolLeaf 1 p)) {ι : Type*}
    {f : Filter ι} [f.NeBot] {x : ι → HS 2} {z : HS 2} (hx : Tendsto x f (𝓝 z))
    (hz : z ∉ HS.piece 2 .deSitter)
    (hB : ∀ᶠ i in f, InBand ζ baseU (x i) ∧ x i ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX (x i))
    (d : Sp hζ l) (hL : ∀ᶠ i in f, bandExt hζ hsTorusX_baseU (parab_smul_baseU l) d (x i) ∈
      (Surf hζ l).isoFolLeaf 1 p) : False := by
  set F := fun i => bandExt hζ hsTorusX_baseU (parab_smul_baseU l) d (x i) with hF
  obtain ⟨q, hq, hcl⟩ := hK (f := Filter.map F f) (le_principal_iff.2 hL)
  have hreg : ∀ᶠ i in f, F i ∈ region hζ l := hB.mono fun i hi => by
    rw [region_eq_dsBand, hF]
    exact Or.inr ⟨x i, hi.2.1, hi.2.2, hi.1, bandExt_of_mem _ _ _ _ hi.1⟩
  obtain ⟨e, he, hqe, hqd⟩ := SingularHSStructure.isoFolLeaf_subset_regDeSitter (one_pow 2) hq
  rcases cover_region hζ l he hqe hqd with h | h
  · rw [region_eq_dsBand] at h
    exact not_clusterPt_of_tendsto hζ hsTorusX_baseU (parab_smul_baseU l) hx hz
      (hB.mono fun i hi => hi.1) d h hcl
  · obtain ⟨i, h1, h2⟩ := ((frequently_map.1 (hcl.frequently
      ((isOpen_regionMinus hζ l).mem_nhds h))).and_eventually hreg).exists
    exact Set.disjoint_left.1 (disjoint_region hζ l) h2 h1

variable {hζ l}

/-- **At a cut-leaf point of a compact leaf the future does not exit**: `P_λ w` is off the exit
arc. -/
theorem notMem_exitArc_of_compact {p : Sp hζ l} (hK : IsCompact ((Surf hζ l).isoFolLeaf 1 p))
    {w : HS.piece 2 .bdPlus} (hw : w ≠ baseU) (hwL : cutPt hζ l w hw ∈ (Surf hζ l).isoFolLeaf 1 p) :
    ((PosposGlue.parab l • w : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ baseU := by
  intro hb
  have hP := parab_smul_baseU l
  have hmono := strictMonoOn_angF
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hsTorusX_baseU
  have hF₀ : angF t₀ = hsTorusF (baseU : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
  obtain ⟨hX2, hF2⟩ := boost_smul_u₀ (ζ := ζ) hsTorusX_baseU
  obtain ⟨t₂, ht₂, ht₂u⟩ := PosposLeaf.exists_window hX2
  have hF₂ : angF t₂ = hsTorusF (baseU : HS 2) + 2 * ζ := by
    rw [← (window_bdPt ht₂).2, ht₂u, hF2]
  obtain ⟨s, hs, hsu⟩ := PosposLeaf.exists_window hb.2.1
  have hFs : hsTorusF ((PosposGlue.parab l • w : HS.piece 2 .bdPlus) : HS 2) = angF s := by
    rw [← hsu, (window_bdPt hs).2]
  have hs0 : t₀ ≤ s := (hmono.le_iff_le ht₀ hs).1 (by rw [hF₀, ← hFs]; exact hb.2.2.1)
  have hs2 : s ≤ t₂ := (hmono.le_iff_le hs ht₂).1 (by rw [hF₂, ← hFs]; exact hb.2.2.2)
  have hs0' : t₀ < s := lt_of_le_of_ne hs0 fun h => by
    have hPu : PosposGlue.parab l • baseU = baseU := Subtype.ext hP
    exact hw (smul_left_cancel (PosposGlue.parab l) (by rw [← hsu, ← h, ht₀u, hPu]))
  obtain ⟨c, hc0, hcs⟩ := exists_between hs0'
  obtain ⟨ta, -, hta0, htac, hβa, ha, hrel⟩ := leaf_to_band_lt hζ hsTorusX_baseU hP hw ht₀ ht₀u
    (c := c) (β := s) ⟨by linarith [ht₀.1], by linarith [hs.2]⟩ hc0 hcs
    (by linarith [ht₀.1, hs.2]) hsu.symm
  set d := cutPt hζ l w hw
  have hray := futRay_ray hζ hsTorusX_baseU hP ht₀ ht₀u ht₂ ht₂u hta0 (by linarith) hs2 _ ha d
  have hI : ∀ᶠ t in 𝓝[<] s, t ∈ Ioo ta s := Ioo_mem_nhdsLT (by linarith)
  refine false_of_ray hζ l hK (f := 𝓝[<] s) (x := pv s)
    ((tendsto_pairVec s).mono_left nhdsWithin_le_nhds) (fun h => ?_) (hI.mono fun t ht => ?_) d
    (hI.mono fun t ht => ?_)
  · exact Set.disjoint_left.1 (HS.pairwise_disjoint_piece (d := 2) (by decide)) (bdPt s).2 h
  · have hm : t ∈ Ioo (s - 1) s := ⟨by linarith [ht.1, ht₀.1, hs.2], ht.2⟩
    rw [pv_eq hm]
    exact ⟨inBand_pairPt ht₀ ht₀u ht₂ ht₂u (by linarith [ht.1]) (by linarith [ht.2]) _ _,
      (pairPt _ _ _).2, (window_pairPt ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2, hs.2]⟩ _ _).1⟩
  · exact SingularHSStructure.isoLeafRel_trans hwL (SingularHSStructure.isoLeafRel_trans
      hrel.isoLeafRel (hray.rel t ⟨ht.1.le, ht.2⟩).isoLeafRel)

/-- **… and the past does not exit**: `B_ζ w` is off the exit arc. -/
theorem boost_notMem_exitArc_of_compact {p : Sp hζ l}
    (hK : IsCompact ((Surf hζ l).isoFolLeaf 1 p)) {w : HS.piece 2 .bdPlus} (hw : w ≠ baseU)
    (hwL : cutPt hζ l w hw ∈ (Surf hζ l).isoFolLeaf 1 p) :
    ((HS.boost (1 : Fin 2) ζ • w : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ baseU := by
  intro hb
  have hP := parab_smul_baseU l
  have hmono := strictMonoOn_angF
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hsTorusX_baseU
  have hF₀ : angF t₀ = hsTorusF (baseU : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
  obtain ⟨hX2, hF2⟩ := boost_smul_u₀ (ζ := ζ) hsTorusX_baseU
  obtain ⟨t₂, ht₂, ht₂u⟩ := PosposLeaf.exists_window hX2
  have hF₂ : angF t₂ = hsTorusF (baseU : HS 2) + 2 * ζ := by
    rw [← (window_bdPt ht₂).2, ht₂u, hF2]
  obtain ⟨s, hs, hsu⟩ := PosposLeaf.exists_window hb.2.1
  have hFs : hsTorusF ((HS.boost (1 : Fin 2) ζ • w : HS.piece 2 .bdPlus) : HS 2) = angF s := by
    rw [← hsu, (window_bdPt hs).2]
  have hs0 : t₀ ≤ s := (hmono.le_iff_le ht₀ hs).1 (by rw [hF₀, ← hFs]; exact hb.2.2.1)
  have hs2 : s ≤ t₂ := (hmono.le_iff_le hs ht₂).1 (by rw [hF₂, ← hFs]; exact hb.2.2.2)
  have hs2' : s < t₂ := lt_of_le_of_ne hs2 fun h =>
    hw (smul_left_cancel (HS.boost (1 : Fin 2) ζ) (by rw [← hsu, h, ht₂u]))
  have hs1 : bdPt (s + 1) = bdPt s := bdPt_eq_bdPt_iff.2 ⟨1, by push_cast; ring⟩
  -- `tb ∈ ]s, t₂[` with `F₀ + ζ < angF tb`
  set y := max (angF s) (hsTorusF (baseU : HS 2) + ζ) with hy
  have hy1 : angF s ≤ y := le_max_left _ _
  have hy2 : hsTorusF (baseU : HS 2) + ζ ≤ y := le_max_right _ _
  have hy3 : y < angF t₂ := max_lt (hmono hs ht₂ hs2') (by linarith)
  obtain ⟨tb, htb, htbF⟩ := intermediate_value_Ioo hs2'.le
    (continuousOn_angF.mono fun x hx => ⟨by linarith [hs.1, hx.1], by linarith [ht₂.2, hx.2]⟩)
    (show (y + angF t₂) / 2 ∈ Ioo (angF s) (angF t₂) from ⟨by linarith, by linarith⟩)
  have htbw : tb ∈ Win := ⟨by linarith [hs.1, htb.1], by linarith [ht₂.2, htb.2]⟩
  have hβb : tb ∈ Ioo (s + 1 - 1) (s + 1) := ⟨by linarith [htb.1], by linarith [htbw.2, hs.1]⟩
  have hbb : InBand ζ baseU (pairPt (bdPt tb) (bdPt (s + 1)) (bdPt_ne_of_mem hβb) : HS 2) :=
    inBand_pairPt ht₀ ht₀u ht₂ ht₂u (by linarith [htb.1]) htb.2 _ _
  have hrel := band_to_leaf_of_lt hζ hsTorusX_baseU hP hw ht₂ ht₂u (β := s + 1)
    (by linarith [ht₂.2, hs.1]) (by rw [hs1, hsu]) htbw hβb (by linarith) (by linarith) hbb
  set d := cutPt hζ l w hw
  have hray := pastRay_ray hζ hsTorusX_baseU hP ht₀ ht₀u ht₂ ht₂u (β := s + 1) (by linarith)
    hβb.1 htb.2 _ hbb d
  have hI : ∀ᶠ t in 𝓝[>] (s + 1 - 1), t ∈ Ioo (s + 1 - 1) tb := Ioo_mem_nhdsGT hβb.1
  refine false_of_ray hζ l hK (f := 𝓝[>] (s + 1 - 1)) (x := pv (s + 1))
    ((tendsto_pairVec_sub_one (s + 1)).mono_left nhdsWithin_le_nhds) (fun h => ?_)
    (hI.mono fun t ht => ?_) d (hI.mono fun t ht => ?_)
  · exact Set.disjoint_left.1 (HS.pairwise_disjoint_piece (d := 2) (by decide))
      (HS.neg_mem_bdMinus_iff.2 (bdPt (s + 1)).2) h
  · have hm : t ∈ Ioo (s + 1 - 1) (s + 1) := ⟨ht.1, by linarith [ht.2, hβb.2]⟩
    rw [pv_eq hm]
    exact ⟨inBand_pairPt ht₀ ht₀u ht₂ ht₂u (by linarith [ht.1]) (by linarith [ht.2, htb.2]) _ _,
      (pairPt _ _ _).2,
      (window_pairPt ⟨by linarith [ht.1, hs.1], by linarith [ht.2, htbw.2]⟩ _ _).1⟩
  · exact SingularHSStructure.isoLeafRel_trans hwL (SingularHSStructure.isoLeafRel_symm (one_pow 2)
      (SingularHSStructure.isoLeafRel_trans (hray.rel t ⟨ht.1, ht.2.le⟩).isoLeafRel
        hrel.isoLeafRel))

/-- The return map preserves the labels of the cut-leaf points of a compact leaf … -/
theorem return_mem_of_compact {p : Sp hζ l} (hK : IsCompact ((Surf hζ l).isoFolLeaf 1 p))
    {w : HS.piece 2 .bdPlus} (hw : w ≠ baseU) (hwL : cutPt hζ l w hw ∈ (Surf hζ l).isoFolLeaf 1 p) :
    ∃ w', ∃ hw' : w' ≠ baseU, cutPt hζ l w' hw' ∈ (Surf hζ l).isoFolLeaf 1 p ∧
      HS.boost (1 : Fin 2) ζ • w' = PosposGlue.parab l • w :=
  ⟨_, _, SingularHSStructure.isoLeafRel_trans hwL (leafReturn hζ hsTorusX_baseU (parab_smul_baseU l)
    hw (notMem_exitArc_of_compact hK hw hwL)).isoLeafRel, smul_inv_smul _ _⟩

/-- … and so does its inverse. -/
theorem return_inv_mem_of_compact {p : Sp hζ l} (hK : IsCompact ((Surf hζ l).isoFolLeaf 1 p))
    {w : HS.piece 2 .bdPlus} (hw : w ≠ baseU) (hwL : cutPt hζ l w hw ∈ (Surf hζ l).isoFolLeaf 1 p) :
    ∃ w', ∃ hw' : w' ≠ baseU, cutPt hζ l w' hw' ∈ (Surf hζ l).isoFolLeaf 1 p ∧
      PosposGlue.parab l • w' = HS.boost (1 : Fin 2) ζ • w := by
  have hP := parab_smul_baseU l
  have hoff := boost_notMem_exitArc_of_compact hK hw hwL
  -- a point of the band with fixed label `B_ζ w`: moving label `B_{ζ/2} u₀`
  obtain ⟨hX, hF⟩ := boost_smul_u₀ (ζ := ζ / 2) hsTorusX_baseU
  set m : HS.piece 2 .bdPlus := HS.boost (1 : Fin 2) (ζ / 2) • baseU
  have hne : m ≠ HS.boost (1 : Fin 2) ζ • w := fun h => hoff (by
    rw [← h]
    exact ⟨bdPlus_mem_closedDS _, hX, by rw [hF]; linarith, by rw [hF]; linarith⟩)
  obtain ⟨t, ht, htu⟩ := PosposLeaf.exists_window hX
  have hne' : bdPt t ≠ HS.boost (1 : Fin 2) ζ • w := by rw [htu]; exact hne
  obtain ⟨hXσ, hFσ⟩ := window_pairPt ht _ hne'
  set σ := pairPt (bdPt t) (HS.boost (1 : Fin 2) ζ • w) hne'
  have hFt : angF t = hsTorusF (baseU : HS 2) + 2 * (ζ / 2) := by
    rw [← (window_bdPt ht).2, htu, hF]
  have hσB : InBand ζ baseU (σ : HS 2) :=
    ⟨(mem_hsTorusOmega_iff_of_mem_closedDS (mem_closedDS_of_mem_deSitter σ.2)).2 hXσ.ne',
      by rw [hFσ, hFt]; linarith, by rw [hFσ, hFt]; linarith⟩
  have hlab : dsLabel (-1) neg_one_sq σ = HS.boost (1 : Fin 2) ζ • w := dsLabel_neg_pairPt _ _ _
  obtain ⟨h1, r1⟩ := band_from_cutLeaf hζ hsTorusX_baseU hP hXσ hσB
    fun h => absurd h (by rw [hlab]; exact hoff)
  obtain ⟨h2, r2⟩ := band_to_cutLeaf hζ hsTorusX_baseU hP hXσ hσB
    fun h => absurd h (by rw [hlab]; exact hoff)
  rw [ℓV_congr hζ hsTorusX_baseU hP (by rw [hlab, inv_smul_smul]) h2 hw] at r2
  refine ⟨_, h1, ?_, by rw [smul_inv_smul, hlab]⟩
  exact SingularHSStructure.isoLeafRel_trans hwL (SingularHSStructure.isoLeafRel_symm (one_pow 2)
    (SingularHSStructure.isoLeafRel_trans r1.isoLeafRel r2.isoLeafRel))

theorem bdPt_zero : bdPt 0 = baseU := by
  show rp1ToBdPlus (RP1.proj 0) = rp1ToBdPlus 1
  congr 1
  simp [RP1.proj]

/-- The lifted fixed label of `ℓpt w` lies in `]0, 1[`. -/
theorem vL_ℓV (hζ : 0 < ζ) (l : ℝ) {w : HS.piece 2 .bdPlus} (hw : w ≠ baseU) :
    vL (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) w hw : HS 2) ∈ Ioo (0 : ℝ) 1 ∧
      bdPt (vL (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) w hw : HS 2)) = w := by
  set σ : HS.piece 2 .deSitter := pairPt baseU w hw.symm
  show vL (σ : HS 2) ∈ _ ∧ bdPt (vL (σ : HS 2)) = w
  have hX : 0 < hsTorusX (σ : HS 2) := by rw [hsTorusX_pairPt]; exact hsTorusX_baseU
  have h1 : bdPt (uL (σ : HS 2)) = bdPt 0 := by
    rw [bdPt_uL σ.2 hX, bdPt_zero]; exact dsLabel_pairPt _ _ _
  have hW := (uL_spec (mem_closedDS_of_mem_deSitter σ.2) hX).1
  have h0 : uL (σ : HS 2) = 0 := eq_of_bdPt_eq h1 (by linarith [hW.1]) (by linarith [hW.2])
  have hd := dL_mem σ.2
  refine ⟨by rw [vL, h0, zero_add]; exact hd, ?_⟩
  rw [bdPt_vL σ.2 hX]; exact dsLabel_neg_pairPt _ _ _

/-- **Every compact leaf of the region is the leaf of a fixed label** (every `ζ > 0`, every `λ`): for
`p ∈ D′` with `isoFolLeaf 1 p` compact there is `v ≠ u₀` with `B_ζ⁻¹ P_λ v = v`, `P_λ v` off the exit
arc, and `isoFolLeaf 1 p = S_v`. (The largest lifted label of the leaf on the cut leaf is fixed: the
return map is increasing and permutes these labels.) -/
theorem compact_leaf_eq_leafSet {p : Sp hζ l} (hp : p ∈ region hζ l)
    (hK : IsCompact ((Surf hζ l).isoFolLeaf 1 p)) :
    ∃ v, ∃ hv : v ≠ baseU, (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v = v ∧
      ((PosposGlue.parab l • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ baseU ∧
      (Surf hζ l).isoFolLeaf 1 p = leafSet hζ hsTorusX_baseU (parab_smul_baseU l) v hv := by
  have hP := parab_smul_baseU l
  set L := (Surf hζ l).isoFolLeaf 1 p with hLdef
  -- the leaf meets the cut leaf
  obtain ⟨w₀, hw₀, hw₀L⟩ : ∃ w, ∃ hw : w ≠ baseU, cutPt hζ l w hw ∈ L := by
    obtain ⟨w, hw, h | h⟩ := region_leaf_cover hζ l hp
    · exact ⟨w, hw, SingularHSStructure.isoLeafRel_symm (one_pow 2) h.isoLeafRel⟩
    · exact ⟨w, hw, h.isoLeafRel⟩
  -- the trace of the leaf on the cut leaf, read in the strip, is compact
  set C : Set (V hζ hsTorusX_baseU hP) := i₂ hζ l ⁻¹' (L ∩ (range (i₁ hζ l))ᶜ) with hC
  have hCK : IsCompact C := by
    refine (isOpenEmbedding_i₂ hζ l).isInducing.isCompact_preimage_iff ?_ |>.2
      (hK.inter_right (isOpenEmbedding_i₁ hζ l).isOpen_range.isClosed_compl)
    rintro q ⟨-, hq⟩
    rcases Causal.Gluing.exists_ι q with ⟨m, rfl⟩ | ⟨y, rfl⟩
    · exact absurd ⟨m, rfl⟩ hq
    · exact ⟨y, rfl⟩
  have hmem : ∀ {w} (hw : w ≠ baseU), cutPt hζ l w hw ∈ L →
      ℓV hζ hsTorusX_baseU hP w hw ∈ C := fun hw h =>
    ⟨h, ι₂_ℓV_notMem_range_ι₁ hζ hsTorusX_baseU hP hw⟩
  have hcont : ContinuousOn (fun y : V hζ hsTorusX_baseU hP => vL (y : HS 2)) C := fun y _ => by
    obtain ⟨hd, hX⟩ := V_sub l y
    have h1 : ContinuousAt vL (y : HS 2) := (continuousAt_uL hd hX).add continuous_dL.continuousAt
    exact (ContinuousAt.comp (g := vL) (f := Subtype.val) h1
      continuous_subtype_val.continuousAt).continuousWithinAt
  obtain ⟨y, hyC, hmax⟩ := hCK.exists_isMaxOn ⟨_, hmem hw₀ hw₀L⟩ hcont
  -- the maximum is some `ℓpt v`
  obtain ⟨v, hv, rfl⟩ : ∃ v, ∃ hv : v ≠ baseU, y = ℓV hζ hsTorusX_baseU hP v hv := by
    have hyl : (y : HS 2) ∈ leaf baseU := by
      refine mem_leaf_of_mem_V_notMem_W y.2 fun hW => hyC.2 ?_
      exact ⟨j₁ hζ hsTorusX_baseU ⟨(y : HS 2), hW⟩,
        Causal.Gluing.ι₁_j₁ (j₁ := j₁ hζ hsTorusX_baseU) (j₂ := j₂ hζ hsTorusX_baseU hP) _⟩
    obtain ⟨_, hd, hl⟩ := hyl
    have hne : baseU ≠ dsLabel (-1) neg_one_sq ⟨(y : HS 2), hd⟩ := fun e =>
      dsLabel_ne (one_pow 2) ⟨(y : HS 2), hd⟩ (hl.trans e)
    refine ⟨_, hne.symm, Subtype.ext ?_⟩
    show (y : HS 2) = (pairPt baseU _ hne : HS 2)
    exact congrArg Subtype.val (eq_pairPt (σ := ⟨(y : HS 2), hd⟩) hne hl rfl)
  have hvL : cutPt hζ l v hv ∈ L := hyC.1
  set a : ∀ w, w ≠ baseU → ℝ := fun w hw => vL (ℓV hζ hsTorusX_baseU hP w hw : HS 2) with ha
  have ha1 : ∀ w (hw : w ≠ baseU), a w hw ∈ Ioo (0 : ℝ) 1 := fun w hw => (vL_ℓV hζ l hw).1
  have ha2 : ∀ w (hw : w ≠ baseU), bdPt (a w hw) = w := fun w hw => (vL_ℓV hζ l hw).2
  have hle : ∀ w (hw : w ≠ baseU), cutPt hζ l w hw ∈ L → a w hw ≤ a v hv := fun w hw h =>
    hmax (hmem hw h)
  -- the lifts
  obtain ⟨hb, -⟩ := bL_spec ζ
  obtain ⟨hp', hp0⟩ := pL_spec l
  have hbB : ∀ t, bdPt (bL ζ t) = HS.boost (1 : Fin 2) ζ • bdPt t := fun t => by
    rw [bdPt_lift hb, spinLorentz_boostSL1]
  have hpP : ∀ t, bdPt (pL l t) = PosposGlue.parab l • bdPt t := fun t => bdPt_lift hp' t
  have hp01 : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → pL l t ∈ Ioo (0 : ℝ) 1 := fun {t} ht => by
    have h1 := hp'.strictMono ht.1
    have h2 := hp'.strictMono (show t < 0 + 1 by linarith [ht.2])
    rw [hp'.add_one, hp0] at h2
    rw [hp0] at h1
    exact ⟨h1, by linarith⟩
  set b := bL ζ 0 with hbdef
  have hbW : b ∈ Win := bL_mem_Win ζ ⟨by norm_num, by norm_num⟩
  have hbF : angF b = 2 * ζ := by
    have h := (window_bdPt hbW).2
    rw [hbB, bdPt_zero, (boost_smul_u₀ (ζ := ζ) hsTorusX_baseU).2, hsTorusF_baseU, zero_add] at h
    exact h.symm
  have h00 : angF 0 = 0 := by
    have h := (window_bdPt (t := 0) ⟨by norm_num, by norm_num⟩).2
    rw [bdPt_zero, hsTorusF_baseU] at h; exact h.symm
  have harc : ∀ {t : ℝ}, 0 ≤ t → t ≤ b → ((bdPt t : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ baseU :=
    fun {t} h1 h2 => by
      have htW : t ∈ Win := ⟨by linarith, by linarith [hbW.2]⟩
      obtain ⟨hX, hF⟩ := window_bdPt htW
      refine ⟨bdPlus_mem_closedDS _, hX, ?_, ?_⟩
      · rw [hF, hsTorusF_baseU, ← h00]
        exact strictMonoOn_angF.monotoneOn ⟨by norm_num, by norm_num⟩ htW h1
      · rw [hF, hsTorusF_baseU, zero_add, ← hbF]
        exact strictMonoOn_angF.monotoneOn htW hbW h2
  have hbI : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → bL ζ t ∈ Ioo b (b + 1) := fun {t} ht => by
    have h1 := hb.strictMono ht.1
    have h2 := hb.strictMono (show t < 0 + 1 by linarith [ht.2])
    rw [hb.add_one] at h2
    exact ⟨h1, h2⟩
  have hb0 : 0 < b := by
    refine (strictMonoOn_angF.lt_iff_lt ⟨by norm_num, by norm_num⟩ hbW).1 ?_
    rw [h00, hbF]; linarith
  have hex := notMem_exitArc_of_compact hK hv hvL
  have hex' := boost_notMem_exitArc_of_compact hK hv hvL
  -- the image of the maximum
  obtain ⟨w', hw', hw'L, e1⟩ := return_mem_of_compact hK hv hvL
  obtain ⟨w'', hw'', hw''L, e2⟩ := return_inv_mem_of_compact hK hv hvL
  have q1 : bL ζ (a w' hw') = pL l (a v hv) := by
    have i1 := hbI (ha1 w' hw')
    have i2 := hp01 (ha1 v hv)
    have i3 : b < pL l (a v hv) := by
      by_contra h; push Not at h
      exact hex (by rw [← ha2 v hv, ← hpP]; exact harc i2.1.le h)
    refine eq_of_bdPt_eq (by rw [hbB, hpP, ha2, ha2, e1]) (by linarith [i1.1, i2.2])
      (by linarith [i1.2])
  have q2 : pL l (a w'' hw'') = bL ζ (a v hv) := by
    have i1 := hbI (ha1 v hv)
    have i2 := hp01 (ha1 w'' hw'')
    have i3 : bL ζ (a v hv) < 1 := by
      by_contra h; push Not at h
      refine hex' ?_
      have e : bdPt (bL ζ (a v hv) - 1) = HS.boost (1 : Fin 2) ζ • v := by
        have h1 : bdPt (bL ζ (a v hv)) = HS.boost (1 : Fin 2) ζ • v := by rw [hbB, ha2]
        rw [← h1]
        exact bdPt_eq_bdPt_iff.2 ⟨-1, by push_cast; ring⟩
      rw [← e]
      exact harc (by linarith) (by linarith [i1.2])
    refine eq_of_bdPt_eq (by rw [hbB, hpP, ha2, ha2, e2]) (by linarith [i2.1])
      (by linarith [i1.1, i2.2])
  have q3 : pL l (a v hv) = bL ζ (a v hv) := le_antisymm
    (by rw [← q1]; exact hb.strictMono.monotone (hle _ _ hw'L))
    (by rw [← q2]; exact hp'.strictMono.monotone (hle _ _ hw''L))
  have hfix : (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v = v := by
    rw [inv_smul_eq_iff]
    have := congrArg bdPt q3
    rwa [hbB, hpP, ha2] at this
  refine ⟨v, hv, hfix, hex, ?_⟩
  rw [hLdef, ← SingularHSStructure.isoFolLeaf_eq_of_mem (one_pow 2) hvL]
  exact (isoFolLeaf_of_returnFixed hζ hsTorusX_baseU hP hv hfix hex).1

/-! ### The count -/

/-- The compact `1`-leaves through the points of the surgered de Sitter region `D′`. -/
def compactLeaves (hζ : 0 < ζ) (l : ℝ) : Set (Set (Sp hζ l)) :=
  {L | ∃ p ∈ region hζ l, (Surf hζ l).isoFolLeaf 1 p = L ∧ IsCompact L}

/-- **The compact leaves of the region are the leaves of the fixed labels off the exit arc.** -/
theorem mem_compactLeaves_iff {L : Set (Sp hζ l)} : L ∈ compactLeaves hζ l ↔
    ∃ v, ∃ hv : v ≠ baseU, (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v = v ∧
      ((PosposGlue.parab l • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ baseU ∧
      L = leafSet hζ hsTorusX_baseU (parab_smul_baseU l) v hv := by
  constructor
  · rintro ⟨p, hp, rfl, hK⟩
    exact compact_leaf_eq_leafSet hp hK
  · rintro ⟨v, hv, hfix, hex, rfl⟩
    obtain ⟨h1, h2, -⟩ := isoFolLeaf_of_returnFixed hζ hsTorusX_baseU (parab_smul_baseU l) hv hfix hex
    exact ⟨_, mem_region_cutPt hζ hv, h1, h2⟩

/-- **Every compact leaf of the region is a CCC leaf contained in the region.** -/
theorem isCCCLeaf_of_mem_compactLeaves {L : Set (Sp hζ l)} (hL : L ∈ compactLeaves hζ l) :
    IsCCCLeaf (Surf hζ l) L ∧ L ⊆ region hζ l := by
  obtain ⟨v, hv, hfix, hex, rfl⟩ := mem_compactLeaves_iff.1 hL
  exact ⟨isCCCLeaf_leafSet hζ _ _ hv hfix hex, leafSet_subset_region hζ l hv⟩

/-- A fixed label of the return map is, in the frame `C`, a fixed point of `R_{−λ}`. -/
theorem fixed_of_fixedLabel {v : HS.piece 2 .bdPlus}
    (hfix : (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v = v) :
    Pospos.R ζ 1 (-l) • frameC • rp1ToBdPlus.symm v = frameC • rp1ToBdPlus.symm v := by
  have h := returnLabel_rp1 ζ l v
  rw [hfix, mul_smul, mul_smul, eq_inv_smul_iff] at h
  exact (eq_inv_smul_iff.1 h)

theorem label_eq {v : HS.piece 2 .bdPlus} {w : RP1} (h : frameC • rp1ToBdPlus.symm v = w) :
    v = rp1ToBdPlus (frameC⁻¹ • w) := by
  rw [← h, inv_smul_smul, Homeomorph.apply_symm_apply]

/-- **For `λ > −tanh(ζ/4)` the region has exactly two compact leaves**, and they are disjoint. -/
theorem compactLeaves_eq_pair (hζ : 0 < ζ) {l : ℝ} (hl : -Real.tanh (ζ / 4) < l) :
    ∃ L₁ L₂ : Set (Sp hζ l), L₁ ≠ L₂ ∧ Disjoint L₁ L₂ ∧ compactLeaves hζ l = {L₁, L₂} := by
  obtain ⟨-, w₁, w₂, hne, hfixiff, hw₁, hw₂⟩ :=
    Pospos.survival hζ one_pos (l := -l) (by rw [mul_one]; linarith)
  obtain ⟨hv₁, hf₁, hx₁⟩ := fixedLabel_of_fixed hζ l hw₁ ((hfixiff w₁).2 (Or.inl rfl))
  obtain ⟨hv₂, hf₂, hx₂⟩ := fixedLabel_of_fixed hζ l hw₂ ((hfixiff w₂).2 (Or.inr rfl))
  have hvne : rp1ToBdPlus (frameC⁻¹ • w₁) ≠ rp1ToBdPlus (frameC⁻¹ • w₂) := fun h =>
    hne (smul_left_cancel _ (rp1ToBdPlus.injective h))
  have hd := disjoint_leafSet hζ hsTorusX_baseU (parab_smul_baseU l) hv₁ hv₂ hvne
  refine ⟨_, _, fun h => ?_, hd, ?_⟩
  · have hm : leafPt hζ hsTorusX_baseU (parab_smul_baseU l) _ hv₁ ∈
        leafSet hζ hsTorusX_baseU (parab_smul_baseU l) _ hv₁ := Or.inl rfl
    exact Set.disjoint_left.1 hd hm (h ▸ hm)
  · ext L
    rw [mem_compactLeaves_iff]
    constructor
    · rintro ⟨v, hv, hf, -, rfl⟩
      rcases (hfixiff _).1 (fixed_of_fixedLabel hf) with h | h
      · obtain rfl := label_eq h; exact Or.inl rfl
      · obtain rfl := label_eq h; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨_, hv₁, hf₁, hx₁, rfl⟩
      · exact ⟨_, hv₂, hf₂, hx₂, rfl⟩

/-- At the threshold `λz₀ = tanh(ζ/4)`, `R_λ` has at most one fixed point. -/
theorem fixed_unique_of_threshold {m : ℝ} (hζ : 0 < ζ) (hm : m = Real.tanh (ζ / 4)) {w w' : RP1}
    (hw : Pospos.R ζ 1 m • w = w) (hw' : Pospos.R ζ 1 m • w' = w') : w = w' := by
  have hm0 : 0 < m := by rw [hm]; exact Pospos.tanh_quarter_pos hζ
  have hA : 0 < Real.exp (-(ζ / 2)) := Real.exp_pos _
  have hD : discrim (m * Real.exp (-ζ)) ((1 - Real.exp (-ζ)) - m * 1 * (1 + Real.exp (-ζ)))
      (m * 1 ^ 2) = 0 := by
    rw [Pospos.discrim_quad_eq_mul]
    have : (1 + Real.exp (-(ζ / 2))) * (m * 1) - (1 - Real.exp (-(ζ / 2))) = 0 := by
      rw [hm, Pospos.tanh_quarter]; field_simp; ring
    rw [this]; ring
  have key : ∀ {w : RP1}, Pospos.R ζ 1 m • w = w → w = Pospos.pt
      (-((1 - Real.exp (-ζ)) - m * 1 * (1 + Real.exp (-ζ))) / (2 * (m * Real.exp (-ζ)))) := by
    intro w hw
    rcases Pospos.eq_inf_or_pt w with rfl | ⟨z, rfl⟩
    · exact absurd ((Pospos.R_smul_inf_eq_iff _ _ _).1 hw) hm0.ne'
    · have hq := (Pospos.R_smul_pt_eq_iff _ _ _ _).1 hw
      congr 1
      refine (quadratic_eq_zero_iff_of_discrim_eq_zero (mul_pos hm0 (Real.exp_pos _)).ne' hD z).1 ?_
      rw [Pospos.quad] at hq; linear_combination hq
  rw [key hw, key hw']

/-- **For `λ = −tanh(ζ/4)` the region has exactly one compact leaf.** -/
theorem compactLeaves_eq_singleton (hζ : 0 < ζ) {l : ℝ} (hl : l = -Real.tanh (ζ / 4)) :
    ∃ L : Set (Sp hζ l), compactLeaves hζ l = {L} := by
  obtain ⟨w, hw, hfix⟩ := Pospos.exists_fixed_notMem_E hζ one_pos (l := -l)
    (by rw [mul_one, hl, neg_neg])
  obtain ⟨hv, hf, hx⟩ := fixedLabel_of_fixed hζ l hw hfix
  refine ⟨leafSet hζ hsTorusX_baseU (parab_smul_baseU l) _ hv, Set.ext fun L => ?_⟩
  rw [mem_compactLeaves_iff]
  constructor
  · rintro ⟨v, hv', hf', -, rfl⟩
    obtain rfl := label_eq (fixed_unique_of_threshold hζ (by rw [hl, neg_neg])
      (fixed_of_fixedLabel hf') hfix)
    exact rfl
  · rintro rfl
    exact ⟨_, hv, hf, hx, rfl⟩

/-- **For `λ < −tanh(ζ/4)` the region has no compact leaf.** -/
theorem compactLeaves_eq_empty (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4)) :
    compactLeaves hζ l = ∅ := by
  refine eq_empty_of_forall_notMem fun L hL => ?_
  obtain ⟨⟨-, -, γ, hγ, hr, -⟩, hD⟩ := isCCCLeaf_of_mem_compactLeaves hL
  exact ccc_avoids_region hζ l hl γ hγ 0 (hD (hr ▸ ⟨0, rfl⟩))

/-- `compactLeaves` is also the set of the CCC leaves contained in the region. -/
theorem mem_compactLeaves_iff_isCCCLeaf {L : Set (Sp hζ l)} :
    L ∈ compactLeaves hζ l ↔ IsCCCLeaf (Surf hζ l) L ∧ L ⊆ region hζ l := by
  refine ⟨isCCCLeaf_of_mem_compactLeaves, ?_⟩
  rintro ⟨⟨⟨x, hx, rfl⟩, hK, -⟩, hD⟩
  exact ⟨x, hD (SingularHSStructure.mem_isoFolLeaf_self hx), rfl, hK⟩

/-- **The count**: the number of compact leaves of the region is `2`, `1` or `0` as `λ` is larger
than, equal to or smaller than `−tanh(ζ/4)`. -/
theorem encard_compactLeaves (hζ : 0 < ζ) (l : ℝ) :
    (-Real.tanh (ζ / 4) < l → (compactLeaves hζ l).encard = 2) ∧
    (l = -Real.tanh (ζ / 4) → (compactLeaves hζ l).encard = 1) ∧
    (l < -Real.tanh (ζ / 4) → (compactLeaves hζ l).encard = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨L₁, L₂, hne, -, he⟩ := compactLeaves_eq_pair hζ h
    rw [he, Set.encard_pair hne]
  · obtain ⟨L, he⟩ := compactLeaves_eq_singleton hζ h
    rw [he, Set.encard_singleton]
  · rw [compactLeaves_eq_empty hζ h, Set.encard_empty]

end Classification

/-! ## 10. The instance `ζ = 1`, `λ = 1` -/

/-- **Instance** `ζ = 1`, `λ = 1` (`−tanh(1/4) < 1`): the region has two disjoint CCC leaves and no
other compact leaf; and at `λ = −1` (`−1 < −tanh(1/4)`) it has no compact leaf. -/
theorem closed_leaves_one_instance :
    (∃ L₁ L₂ : Set (Sp one_pos 1), L₁ ≠ L₂ ∧ Disjoint L₁ L₂ ∧
      L₁ ⊆ region one_pos 1 ∧ L₂ ⊆ region one_pos 1 ∧
      IsCCCLeaf (Surf one_pos 1) L₁ ∧ IsCCCLeaf (Surf one_pos 1) L₂ ∧
      compactLeaves one_pos 1 = {L₁, L₂}) ∧
    compactLeaves one_pos (-1) = ∅ := by
  have h := Pospos.tanh_quarter_pos (ζ := 1) one_pos
  have h' := Pospos.tanh_quarter_one_lt_one
  obtain ⟨L₁, L₂, hne, hd, he⟩ := compactLeaves_eq_pair one_pos (l := 1) (by linarith)
  obtain ⟨c₁, r₁⟩ := isCCCLeaf_of_mem_compactLeaves (he ▸ Or.inl rfl : L₁ ∈ compactLeaves one_pos 1)
  obtain ⟨c₂, r₂⟩ := isCCCLeaf_of_mem_compactLeaves (he ▸ Or.inr rfl : L₂ ∈ compactLeaves one_pos 1)
  exact ⟨⟨L₁, L₂, hne, hd, r₁, r₂, c₁, c₂, he⟩, compactLeaves_eq_empty one_pos (by linarith)⟩

open PosposComplete PosposLink in
/-- **`completed_exists_two_closed_leaves` at `ζ = 1`, `λ = 1`**: a compact completed surface, singular
exactly at `x̄` and `ȳ`, with link of type `.lightlike false false 2`, the HS-isomorphism `Φ` from
`Surf one_pos 1` onto the complement of `{x̄, ȳ}`, and two disjoint CCC leaves in `Φ (D′)`. -/
theorem completed_one_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L)
      (D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU),
      (GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false false 2) ∧
      CompactSpace (D.Space one_pos hsTorusX_baseU) ∧
      IsSingularHSSurface (D.Space one_pos hsTorusX_baseU) (D.completed one_pos hsTorusX_baseU) ∧
      (D.completed one_pos hsTorusX_baseU).sing =
        {D.xBar one_pos hsTorusX_baseU, D.yBar one_pos hsTorusX_baseU} ∧
      ∃ Φ : OpenPartialHomeomorph (Sp one_pos 1) (D.Space one_pos hsTorusX_baseU),
        Φ.source = univ ∧
        Φ.target = {D.xBar one_pos hsTorusX_baseU, D.yBar one_pos hsTorusX_baseU}ᶜ ∧
        (Surf one_pos 1).IsIso (D.completed one_pos hsTorusX_baseU) Φ ∧
        ∃ L₁ L₂ : Set (D.Space one_pos hsTorusX_baseU), Disjoint L₁ L₂ ∧
          L₁ ⊆ Φ '' region one_pos 1 ∧ L₂ ⊆ Φ '' region one_pos 1 ∧
          IsCCCLeaf (D.completed one_pos hsTorusX_baseU) L₁ ∧
          IsCCCLeaf (D.completed one_pos hsTorusX_baseU) L₂ := by
  have h := Pospos.tanh_quarter_pos (ζ := 1) one_pos
  obtain ⟨L, tL, cs, hcs, hL, D, -, ht, hrest⟩ :=
    completed_exists_two_closed_leaves one_pos (l := 1) one_ne_zero (by linarith)
  exact ⟨L, tL, cs, hcs, hL, D, ht.2 one_pos, hrest⟩

/-- **The hypotheses of `isoFolLeaf_of_returnFixed` are met** (`ζ = 1`, `u₀ = baseU`,
`P = parab 1`): a photon `v ≠ u₀` with `B₁⁻¹ P v = v` and `P v` off the exit arc; and its leaf is
`S_v`. -/
theorem isoFolLeaf_one_instance :
    ∃ v, ∃ hv : v ≠ baseU, (HS.boost (1 : Fin 2) 1)⁻¹ • PosposGlue.parab 1 • v = v ∧
      ((PosposGlue.parab 1 • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc 1 baseU ∧
      (Surf one_pos 1).isoFolLeaf 1 (cutPt one_pos 1 v hv) =
        leafSet one_pos hsTorusX_baseU (parab_smul_baseU 1) v hv := by
  obtain ⟨v, hv, hfix, hex⟩ := returnFixed_one_instance
  exact ⟨v, hv, hfix, hex,
    (isoFolLeaf_of_returnFixed one_pos hsTorusX_baseU (parab_smul_baseU 1) hv hfix hex).1⟩

end PosposClosedLeaves

end GX
