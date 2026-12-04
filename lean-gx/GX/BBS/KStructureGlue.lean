import GX.BTZ.GluingTransitions
import GX.BBS.CauchyEmbedding
import GX.BBS.RestrictOpen
import GX.BBS.AdSCoverCausality

/-!
# Gluings of singular `(G, X)`-chart structures along open embeddings: the structure on `Causal.Gluing j₁ j₂`, `ι₁`, `ι₂` isometric embeddings, the Hausdorff criterion, and two instances in `ũAdS₃`

Target `T-bbs-kstructure-glue` (`roadmap/roadmap.toml`; research, no ledger label of its own;
`papers/bbs/NOTES-3+1.md` N25 § 2; DEC-213 « definitional choices are free », DEC-214). It is the
construction `bbsprop:extension2` uses (`colI_v1.tex` l.2707–2708, l.2751); that label is not
marked here: its Hausdorffness argument (maximality excludes a corresponding pair, l.2708–2750)
stays with T-bbs-s6-extension.

> Define $\widehat{M}$ as the union of $(\widehat{M}_1, S_1)$ and $(\widehat{M}_2, S_2)$,
> identified along their respective embedded copies of $(M', S')$, through
> $\varphi:=\varphi_2 \circ \varphi_1^{-1}$, equipped with the quotient topology.
> (`colI_v1.tex` l.2707–2708)
>
> It is a manifold, and the singular AdS metrics on $\widehat{M}_1$, $\widehat{M}_2$ induce a
> singular AdS metric on $\widehat{M}$. (l.2751)

## Main declarations

* **The hypothesis** `GX.SingularChartStructure.IsIsoEmbedding B A j`: `j` is an open partial
  homeomorphism with source all of `W` along which `B` and `A` are isomorphic (`IsIso`); for
  κ-structures it is `IsIsometricEmbedding` verbatim (`isIsometricEmbedding_iff_isIsoEmbedding`,
  `Iff.rfl`). Instance: `adsCoverStructure.isIsoEmbedding_opensIncl adsGlueMid_le_left`, and in
  general `isIsoEmbedding_opensIncl` (the inclusion of open sets `V ≤ U` between restrictions).
* **The gluing** `GX.SingularChartStructure.glue h₁ h₂` on lean-causal's `Causal.Gluing j₁ j₂`
  (the quotient topology), for `h₁ : B.IsIsoEmbedding A₁ j₁`, `h₂ : B.IsIsoEmbedding A₂ j₂`:
  `sing = ι₁ '' A₁.sing ∪ ι₂ '' A₂.sing` (`glue_sing`), the atlas the charts of `A₁` read through
  `ι₁⁻¹` and those of `A₂` through `ι₂⁻¹` (`glue_atlas`, `glueAtlas`, `transChart`). The chart
  changes across the glued part are `e′ ∘ j₂ ∘ j₁⁻¹ ∘ e⁻¹`, in `G` by the two `IsIso` hypotheses
  (`exists_smul_eq_of_isIsoEmbedding_pair`, `transChart_compat_cross`); the singular set is well
  defined because `IsIso` preserves and reflects it (`ι₁_mem_glueSing_iff`, `ι₂_mem_glueSing_iff`).
* **`ι₁`, `ι₂` are isomorphisms onto open sets** (`isIso_glue_ι₁`, `isIso_glue_ι₂`), embeddings of
  structures (`isIsoEmbedding_glue_ι₁`, `isIsoEmbedding_glue_ι₂`), with `ι₁ ∘ j₁ = ι₂ ∘ j₂`
  (`glue_ι₁_comp_j₁`); for κ-structures, **isometric embeddings** (`isIsometricEmbedding_glue`).
* **The Hausdorff criterion**: `GX.t2Space_gluing_iff` (any open embeddings) and
  `GX.SingularChartStructure.t2Space_glue_iff`: Hausdorff iff `M₁`, `M₂` are and no pair of
  corresponding boundary points exists (Sbierski Def 3.5; lean-causal's
  `Causal.Gluing.IsCorrespondingBoundaryPair` unfolded). `GX.t2Space_gluing_opens`: two open
  subsets of a Hausdorff space glued along their intersection; `GX.nonT2_gluing_self`: an open set
  glued to itself along an open subset with a frontier point.
* **Instances in `ũAdS₃`** (`κ = −1`, `adsCoverStructure`): `GX.adsGlueHausdorff`, `{θ < 1}` and
  `{θ > 0}` along `{0 < θ < 1}`, Hausdorff (`GX.t2Space_adsGlueHausdorff`); `GX.adsGlueDoubled`,
  two copies of `{θ < 1}` along `{θ < 0}`, not Hausdorff (`GX.adsGlueDoubled_nonT2`, at the
  frontier point `(0, 0)`: `GX.adsGlue_origin_mem_frontier`); both with `ι₁`, `ι₂` isometric
  embeddings (`adsGlueHausdorff_isIsometricEmbedding`, `adsGlueDoubled_isIsometricEmbedding`).

## Hypothesis checklist

| roadmap / l.2707–2708 | here |
|---|---|
| `A₁` on `M₁`, `A₂` on `M₂`, `B` on `W` (« embedded copies of $(M', S')$ ») | ✓ any group `G` acting on `X` (`SingularChartStructure`), κ-structures by abbreviation |
| `j₁`, `j₂` open embeddings, isomorphisms of `B` onto open sets | ✓ `IsIsoEmbedding` (= `IsIsometricEmbedding` for κ) |
| « equipped with the quotient topology » | ✓ `Causal.Gluing j₁ j₂` |
| Hausdorff iff no corresponding boundary pair | ✓ `t2Space_gluing_iff`, no separation hypothesis |
| `ι₁`, `ι₂` isometric embeddings, `ι₁ ∘ j₁ = ι₂ ∘ j₂` | ⚠ strengthened: `[Nonempty M_i]` for `ι_i`, harmless (it holds whenever `W` is nonempty, and without it no open partial homeomorphism exists out of an empty `M_i` into a nonempty gluing) |

## SCOPE (disclosed)

* Proved here: the glued structure (`glue`), the embeddings `ι₁`, `ι₂` with `ι₁ ∘ j₁ = ι₂ ∘ j₂`,
  and the Hausdorff criterion (with its two `ũAdS₃` instances). **Not proved**: the quoted
  l.2751 clause « It is a manifold » (no topological-manifold statement about the gluing is
  made; for the Hausdorff part see the criterion).
* Definitional choice (DEC-213): the paper prints no definition of the induced « singular AdS
  metric » (l.2751); the structure of record is the union of the transported atlases. It is not
  shown maximal; the paper's `\widehat{M}` is the gluing along `φ₁(M′)`, `φ₂(M′)`, which is this
  construction with `B` the structure of `M′` and `j_i = φ_i`.
* The criterion is stated with Sbierski's condition unfolded: lean-causal's
  `Causal.GluingHausdorff` (where `IsCorrespondingBoundaryPair` and the same criterion live) is
  imported by no strict lean-gx module at the pin and is outside DEC-33's directories for `BBS/`,
  so the proof here goes through `Causal.Pushout`'s `t2Space_iff`, `Cdist_eq`,
  `Cdist_subset_frontier` (reached through the strict `GX.BTZ.GluingTransitions`).
* Not here: a `Causality` on the gluing, global hyperbolicity of `\widehat{M}` (l.2752–2765), and the
  maximality argument of `bbsprop:extension2` (T-bbs-s6-extension).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal (`Causal.Pushout`)
through the strict `GX.BTZ.GluingTransitions`.
-/

noncomputable section

open Set Filter Topology

namespace GX

namespace SingularChartStructure

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

section Embedding

variable {W M M' : Type*} [TopologicalSpace W] [TopologicalSpace M] [TopologicalSpace M']

/-- An embedding of singular `(G, X)`-structures. -/
def IsIsoEmbedding (B : SingularChartStructure G X W) (A : SingularChartStructure G X M)
    (j : W → M) : Prop :=
  ∃ ψ : OpenPartialHomeomorph W M, ψ.source = univ ∧ (ψ : W → M) = j ∧ B.IsIso A ψ

theorem isIsometricEmbedding_iff_isIsoEmbedding {κ : ℝ} (B : SingularKStructure κ W)
    (A : SingularKStructure κ M) (j : W → M) :
    B.IsIsometricEmbedding A j ↔ B.IsIsoEmbedding A j :=
  Iff.rfl

variable {B : SingularChartStructure G X W} {A : SingularChartStructure G X M}
  {A' : SingularChartStructure G X M'} {j : W → M} {j' : W → M'}

/-- An embedding of structures is an open embedding. -/
theorem IsIsoEmbedding.isOpenEmbedding (h : B.IsIsoEmbedding A j) : IsOpenEmbedding j := by
  obtain ⟨ψ, hs, rfl, -⟩ := h
  exact ψ.to_isOpenEmbedding hs

/-- An embedding of structures preserves and reflects the singular set. -/
theorem IsIsoEmbedding.mem_sing_iff (h : B.IsIsoEmbedding A j) (w : W) :
    j w ∈ A.sing ↔ w ∈ B.sing := by
  obtain ⟨ψ, hs, rfl, hI⟩ := h
  exact hI.1 w (hs ▸ mem_univ w)

/-- An embedding of structures reads, near every regular point, as an element of `G`. -/
theorem IsIsoEmbedding.exists_smul_eq (h : B.IsIsoEmbedding A j) {w : W} (hw : w ∉ B.sing)
    {b : OpenPartialHomeomorph W X} (hb : b ∈ B.atlas) (hwb : w ∈ b.source)
    {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas) (hwe : j w ∈ e.source) :
    ∃ g : G, ∀ᶠ w' in 𝓝 w, e (j w') = g • b w' := by
  obtain ⟨ψ, hs, rfl, hI⟩ := h
  exact hI.2 w (hs ▸ mem_univ w) hw b hb hwb e he hwe

/-- **The chart change across the glued part**: for two embeddings `j`, `j'` of one structure
`B`, a chart `e` of `A` at `j w` and a chart `e'` of `A'` at `j' w` (`w` regular) differ near `w`
by an element of `G`: `e' ∘ j' = g • (e ∘ j)`. -/
theorem exists_smul_eq_of_isIsoEmbedding_pair (h : B.IsIsoEmbedding A j)
    (h' : B.IsIsoEmbedding A' j') {w : W} (hw : w ∉ B.sing)
    {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas) (hwe : j w ∈ e.source)
    {e' : OpenPartialHomeomorph M' X} (he' : e' ∈ A'.atlas) (hwe' : j' w ∈ e'.source) :
    ∃ g : G, ∀ᶠ w' in 𝓝 w, e' (j' w') = g • e (j w') := by
  obtain ⟨b, hb, hwb⟩ := B.exists_chart hw
  obtain ⟨g₁, hg₁⟩ := h.exists_smul_eq hw hb hwb he hwe
  obtain ⟨g₂, hg₂⟩ := h'.exists_smul_eq hw hb hwb he' hwe'
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  filter_upwards [hg₁, hg₂] with w' h1 h2
  rw [h2, h1, smul_smul, inv_mul_cancel_right]

/-- A point of a chart's source is regular. -/
theorem notMem_sing_of_mem_chartSource (A : SingularChartStructure G X M)
    {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas) {x : M} (hx : x ∈ e.source) :
    x ∉ A.sing := by
  have : x ∈ support A.atlas := mem_support.2 ⟨e, he, hx⟩
  rwa [A.support_eq] at this

end Embedding

/-! ## 2. Charts transported along an open embedding -/

section Transport

variable {M Z : Type*} [TopologicalSpace M] [TopologicalSpace Z] {k : M → Z}

/-- The chart `e ∘ k⁻¹` of `Z`, for an open embedding `k : M → Z` and a chart `e` of `M`. -/
def transChart (hk : IsOpenEmbedding k) (hn : Nonempty M) (e : OpenPartialHomeomorph M X) :
    OpenPartialHomeomorph Z X :=
  haveI := hn
  (hk.toOpenPartialHomeomorph k).symm.trans e

theorem transChart_apply (hk : IsOpenEmbedding k) (hn : Nonempty M)
    (e : OpenPartialHomeomorph M X) (x : M) : transChart hk hn e (k x) = e x := by
  haveI := hn
  simp only [transChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    hk.toOpenPartialHomeomorph_left_inv]

theorem mem_transChart_source_iff (hk : IsOpenEmbedding k) (hn : Nonempty M)
    (e : OpenPartialHomeomorph M X) {x : M} : k x ∈ (transChart hk hn e).source ↔ x ∈ e.source := by
  haveI := hn
  simp only [transChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_range_self, true_and,
    mem_preimage, hk.toOpenPartialHomeomorph_left_inv]

theorem exists_of_mem_transChart_source (hk : IsOpenEmbedding k) (hn : Nonempty M)
    (e : OpenPartialHomeomorph M X) {z : Z} (hz : z ∈ (transChart hk hn e).source) :
    ∃ x ∈ e.source, k x = z := by
  haveI := hn
  simp only [transChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage] at hz
  obtain ⟨⟨x, rfl⟩, hx⟩ := hz
  rw [hk.toOpenPartialHomeomorph_left_inv] at hx
  exact ⟨x, hx, rfl⟩

/-- Two charts of one structure transported along one open embedding are compatible. -/
theorem transChart_compat_self (hk : IsOpenEmbedding k) (hn hn' : Nonempty M)
    {e e' : OpenPartialHomeomorph M X} (hee' : e.symm.trans e' ∈ gxGroupoid G X) {z : Z}
    (hz : z ∈ (transChart hk hn e).source ∩ (transChart hk hn' e').source) :
    ∃ g : G, ∀ᶠ z' in 𝓝 z, transChart hk hn' e' z' = g • transChart hk hn e z' := by
  obtain ⟨x, hx, rfl⟩ := exists_of_mem_transChart_source hk hn e hz.1
  have hx' := (mem_transChart_source_iff hk hn' e').1 hz.2
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid hee' hx hx'
  refine ⟨g, ?_⟩
  rw [← hk.map_nhds_eq, eventually_map]
  filter_upwards [hg] with x' hx''
  rw [transChart_apply, transChart_apply, hx'']

end Transport

/-! ## 3. The glued structure -/

section Glue

variable {W M₁ M₂ : Type*} [TopologicalSpace W] [TopologicalSpace M₁] [TopologicalSpace M₂]
  {B : SingularChartStructure G X W} {A₁ : SingularChartStructure G X M₁}
  {A₂ : SingularChartStructure G X M₂} {j₁ : W → M₁} {j₂ : W → M₂}

/-- The cross chart change: a chart transported from the first piece and one from the second
differ near every common point by an element of `G`. Stated for two open embeddings `k₁`, `k₂`
into one space forming a push-out of `j₁`, `j₂`, so that it serves both orders. -/
theorem transChart_compat_cross {Z : Type*} [TopologicalSpace Z] {k₁ : M₁ → Z} {k₂ : M₂ → Z}
    (h₁ : B.IsIsoEmbedding A₁ j₁) (h₂ : B.IsIsoEmbedding A₂ j₂) (hk₁ : IsOpenEmbedding k₁)
    (hk₂ : IsOpenEmbedding k₂) (hcomm : ∀ w, k₁ (j₁ w) = k₂ (j₂ w))
    (hglue : ∀ x y, k₁ x = k₂ y → ∃ w, j₁ w = x ∧ j₂ w = y) (hn₁ : Nonempty M₁)
    (hn₂ : Nonempty M₂) {e : OpenPartialHomeomorph M₁ X} (he : e ∈ A₁.atlas)
    {e' : OpenPartialHomeomorph M₂ X} (he' : e' ∈ A₂.atlas) {z : Z}
    (hz : z ∈ (transChart hk₁ hn₁ e).source ∩ (transChart hk₂ hn₂ e').source) :
    ∃ g : G, ∀ᶠ z' in 𝓝 z, transChart hk₂ hn₂ e' z' = g • transChart hk₁ hn₁ e z' := by
  obtain ⟨x, hx, rfl⟩ := exists_of_mem_transChart_source hk₁ hn₁ e hz.1
  obtain ⟨y, hy, hxy⟩ := exists_of_mem_transChart_source hk₂ hn₂ e' hz.2
  obtain ⟨w, rfl, rfl⟩ := hglue x y hxy.symm
  have hw : w ∉ B.sing := fun hw => A₁.notMem_sing_of_mem_chartSource he hx ((h₁.mem_sing_iff w).2 hw)
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isIsoEmbedding_pair h₁ h₂ hw he hx he' hy
  refine ⟨g, ?_⟩
  have hk : IsOpenEmbedding (k₁ ∘ j₁) := hk₁.comp h₁.isOpenEmbedding
  rw [show k₁ (j₁ w) = (k₁ ∘ j₁) w from rfl, ← hk.map_nhds_eq, eventually_map]
  filter_upwards [hg] with w' hw'
  simp only [Function.comp_apply]
  rw [transChart_apply, hcomm, transChart_apply, hw']

variable (h₁ : B.IsIsoEmbedding A₁ j₁) (h₂ : B.IsIsoEmbedding A₂ j₂)

include h₁ h₂ in
theorem isOpenEmbedding_glue_ι₁ : IsOpenEmbedding (Causal.Gluing.ι₁ j₁ j₂) :=
  Causal.Gluing.isOpenEmbedding_ι₁ h₁.isOpenEmbedding h₂.isOpenEmbedding

include h₁ h₂ in
theorem isOpenEmbedding_glue_ι₂ : IsOpenEmbedding (Causal.Gluing.ι₂ j₁ j₂) :=
  Causal.Gluing.isOpenEmbedding_ι₂ h₁.isOpenEmbedding h₂.isOpenEmbedding

variable (A₁ A₂ j₁ j₂) in
/-- The singular set of the gluing: the images of the two singular sets. -/
def glueSing : Set (Causal.Gluing j₁ j₂) :=
  Causal.Gluing.ι₁ j₁ j₂ '' A₁.sing ∪ Causal.Gluing.ι₂ j₁ j₂ '' A₂.sing

include h₁ h₂ in
/-- `ι₁` preserves and reflects the singular set (`IsIso` preserves it along `j₁`, `j₂`). -/
theorem ι₁_mem_glueSing_iff (x : M₁) :
    Causal.Gluing.ι₁ j₁ j₂ x ∈ glueSing A₁ A₂ j₁ j₂ ↔ x ∈ A₁.sing := by
  have i₁ := h₁.isOpenEmbedding.injective
  have i₂ := h₂.isOpenEmbedding.injective
  refine ⟨?_, fun hx => Or.inl ⟨x, hx, rfl⟩⟩
  rintro (⟨x', hx', hxx'⟩ | ⟨y, hy, hyx⟩)
  · rwa [← Causal.Gluing.injective_ι₁ i₁ i₂ hxx']
  · obtain ⟨w, rfl, rfl⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 hyx.symm
    exact (h₁.mem_sing_iff w).2 ((h₂.mem_sing_iff w).1 hy)

include h₁ h₂ in
/-- `ι₂` preserves and reflects the singular set. -/
theorem ι₂_mem_glueSing_iff (y : M₂) :
    Causal.Gluing.ι₂ j₁ j₂ y ∈ glueSing A₁ A₂ j₁ j₂ ↔ y ∈ A₂.sing := by
  have i₁ := h₁.isOpenEmbedding.injective
  have i₂ := h₂.isOpenEmbedding.injective
  refine ⟨?_, fun hy => Or.inr ⟨y, hy, rfl⟩⟩
  rintro (⟨x, hx, hxy⟩ | ⟨y', hy', hyy'⟩)
  · obtain ⟨w, rfl, rfl⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 hxy
    exact (h₂.mem_sing_iff w).2 ((h₁.mem_sing_iff w).1 hx)
  · rwa [← Causal.Gluing.injective_ι₂ i₁ i₂ hyy']

/-- The atlas of the gluing: the charts of `A₁` read through `ι₁⁻¹` and those of `A₂` read
through `ι₂⁻¹`. -/
def glueAtlas : Set (OpenPartialHomeomorph (Causal.Gluing j₁ j₂) X) :=
  {c | ∃ e ∈ A₁.atlas, ∃ hn : Nonempty M₁, c = transChart (isOpenEmbedding_glue_ι₁ h₁ h₂) hn e} ∪
    {c | ∃ e ∈ A₂.atlas, ∃ hn : Nonempty M₂, c = transChart (isOpenEmbedding_glue_ι₂ h₁ h₂) hn e}

/-- **The gluing of two singular `(G, X)`-structures along open embeddings of a third**
(`colI_v1.tex` l.2707–2708, l.2751): on lean-causal's `Causal.Gluing j₁ j₂` (the quotient
topology), the singular set `ι₁ '' A₁.sing ∪ ι₂ '' A₂.sing` and the charts of both pieces. -/
def glue : SingularChartStructure G X (Causal.Gluing j₁ j₂) where
  sing := glueSing A₁ A₂ j₁ j₂
  atlas := glueAtlas h₁ h₂
  compatible := by
    have i₁ := h₁.isOpenEmbedding.injective
    have i₂ := h₂.isOpenEmbedding.injective
    rintro c hc c' hc'
    refine symm_trans_mem_gxGroupoid fun z hz => ?_
    rcases hc with ⟨e, he, hn, rfl⟩ | ⟨e, he, hn, rfl⟩ <;>
      rcases hc' with ⟨e', he', hn', rfl⟩ | ⟨e', he', hn', rfl⟩
    · exact transChart_compat_self _ hn hn' (A₁.compatible e he e' he') hz
    · exact transChart_compat_cross h₁ h₂ _ _ Causal.Gluing.ι₁_j₁
        (fun x y hxy => (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 hxy) hn hn' he he' hz
    · exact transChart_compat_cross h₂ h₁ _ _ (fun w => (Causal.Gluing.ι₁_j₁ w).symm)
        (fun y x hxy => by
          obtain ⟨w, h1, h2⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 hxy.symm
          exact ⟨w, h2, h1⟩) hn hn' he he' hz
    · exact transChart_compat_self _ hn hn' (A₂.compatible e he e' he') hz
  support_eq := by
    ext z
    rw [mem_support, mem_compl_iff]
    constructor
    · rintro ⟨c, ⟨e, he, hn, rfl⟩ | ⟨e, he, hn, rfl⟩, hz⟩
      · obtain ⟨x, hx, rfl⟩ := exists_of_mem_transChart_source _ hn e hz
        rw [ι₁_mem_glueSing_iff h₁ h₂]
        exact A₁.notMem_sing_of_mem_chartSource he hx
      · obtain ⟨y, hy, rfl⟩ := exists_of_mem_transChart_source _ hn e hz
        rw [ι₂_mem_glueSing_iff h₁ h₂]
        exact A₂.notMem_sing_of_mem_chartSource he hy
    · intro hz
      rcases Causal.Gluing.exists_ι z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [ι₁_mem_glueSing_iff h₁ h₂] at hz
        obtain ⟨e, he, hxe⟩ := A₁.exists_chart hz
        exact ⟨_, Or.inl ⟨e, he, ⟨x⟩, rfl⟩, (mem_transChart_source_iff _ _ e).2 hxe⟩
      · rw [ι₂_mem_glueSing_iff h₁ h₂] at hz
        obtain ⟨e, he, hye⟩ := A₂.exists_chart hz
        exact ⟨_, Or.inr ⟨e, he, ⟨y⟩, rfl⟩, (mem_transChart_source_iff _ _ e).2 hye⟩

@[simp] theorem glue_sing :
    (glue h₁ h₂).sing = Causal.Gluing.ι₁ j₁ j₂ '' A₁.sing ∪ Causal.Gluing.ι₂ j₁ j₂ '' A₂.sing :=
  rfl

theorem glue_atlas : (glue h₁ h₂).atlas = glueAtlas h₁ h₂ := rfl

omit [TopologicalSpace W] [TopologicalSpace M₁] [TopologicalSpace M₂] in
/-- **The square commutes**: `ι₁ ∘ j₁ = ι₂ ∘ j₂`. -/
theorem glue_ι₁_comp_j₁ :
    Causal.Gluing.ι₁ j₁ j₂ ∘ j₁ = Causal.Gluing.ι₂ j₁ j₂ ∘ j₂ :=
  funext Causal.Gluing.ι₁_j₁

/-- **`ι₁` is an isomorphism of `A₁` onto its image in the gluing.** -/
theorem isIso_glue_ι₁ [Nonempty M₁] :
    A₁.IsIso (glue h₁ h₂) ((isOpenEmbedding_glue_ι₁ h₁ h₂).toOpenPartialHomeomorph _) := by
  refine ⟨fun x _ => ?_, fun x _ hx e he hxe c hc hxc => ?_⟩
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    exact ι₁_mem_glueSing_iff h₁ h₂ x
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hxc ⊢
    have hc0 : transChart (isOpenEmbedding_glue_ι₁ h₁ h₂) ⟨x⟩ e ∈ (glue h₁ h₂).atlas :=
      Or.inl ⟨e, he, ⟨x⟩, rfl⟩
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid
      ((glue h₁ h₂).compatible _ hc0 c hc) ((mem_transChart_source_iff _ _ e).2 hxe) hxc
    refine ⟨g, ?_⟩
    filter_upwards [(Causal.Gluing.continuous_ι₁.tendsto x).eventually hg] with y hy
    rw [hy, transChart_apply]

/-- **`ι₂` is an isomorphism of `A₂` onto its image in the gluing.** -/
theorem isIso_glue_ι₂ [Nonempty M₂] :
    A₂.IsIso (glue h₁ h₂) ((isOpenEmbedding_glue_ι₂ h₁ h₂).toOpenPartialHomeomorph _) := by
  refine ⟨fun y _ => ?_, fun y _ hy e he hye c hc hyc => ?_⟩
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    exact ι₂_mem_glueSing_iff h₁ h₂ y
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hyc ⊢
    have hc0 : transChart (isOpenEmbedding_glue_ι₂ h₁ h₂) ⟨y⟩ e ∈ (glue h₁ h₂).atlas :=
      Or.inr ⟨e, he, ⟨y⟩, rfl⟩
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid
      ((glue h₁ h₂).compatible _ hc0 c hc) ((mem_transChart_source_iff _ _ e).2 hye) hyc
    refine ⟨g, ?_⟩
    filter_upwards [(Causal.Gluing.continuous_ι₂.tendsto y).eventually hg] with y' hy'
    rw [hy', transChart_apply]

/-- **`ι₁` is an embedding of structures** `A₁ → A₁.glue A₂`. -/
theorem isIsoEmbedding_glue_ι₁ [Nonempty M₁] :
    A₁.IsIsoEmbedding (glue h₁ h₂) (Causal.Gluing.ι₁ j₁ j₂) :=
  ⟨_, IsOpenEmbedding.toOpenPartialHomeomorph_source _ _,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _, isIso_glue_ι₁ h₁ h₂⟩

/-- **`ι₂` is an embedding of structures** `A₂ → A₁.glue A₂`. -/
theorem isIsoEmbedding_glue_ι₂ [Nonempty M₂] :
    A₂.IsIsoEmbedding (glue h₁ h₂) (Causal.Gluing.ι₂ j₁ j₂) :=
  ⟨_, IsOpenEmbedding.toOpenPartialHomeomorph_source _ _,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _, isIso_glue_ι₂ h₁ h₂⟩

end Glue

/-! ## 4. κ-structures: isometric embeddings -/

section Kappa

variable {κ : ℝ} {W M₁ M₂ : Type*} [TopologicalSpace W] [TopologicalSpace M₁]
  [TopologicalSpace M₂] {B : SingularKStructure κ W} {A₁ : SingularKStructure κ M₁}
  {A₂ : SingularKStructure κ M₂} {j₁ : W → M₁} {j₂ : W → M₂}

/-- **The gluing of two singular κ-structures along isometric embeddings of a third**, with
`ι₁`, `ι₂` isometric embeddings and `ι₁ ∘ j₁ = ι₂ ∘ j₂` (`bbsprop:extension2`'s construction,
l.2707–2708, l.2751). -/
theorem isIsometricEmbedding_glue (h₁ : B.IsIsometricEmbedding A₁ j₁)
    (h₂ : B.IsIsometricEmbedding A₂ j₂) [Nonempty M₁] [Nonempty M₂] :
    A₁.IsIsometricEmbedding (glue h₁ h₂) (Causal.Gluing.ι₁ j₁ j₂) ∧
      A₂.IsIsometricEmbedding (glue h₁ h₂) (Causal.Gluing.ι₂ j₁ j₂) ∧
      Causal.Gluing.ι₁ j₁ j₂ ∘ j₁ = Causal.Gluing.ι₂ j₁ j₂ ∘ j₂ :=
  ⟨isIsoEmbedding_glue_ι₁ h₁ h₂, isIsoEmbedding_glue_ι₂ h₁ h₂, glue_ι₁_comp_j₁⟩

end Kappa

end SingularChartStructure

/-! ## 5. The Hausdorff criterion -/

section Hausdorff

variable {W M₁ M₂ : Type*} [TopologicalSpace W] [TopologicalSpace M₁] [TopologicalSpace M₂]
  {j₁ : W → M₁} {j₂ : W → M₂}

/-- **The gluing along open embeddings is Hausdorff iff both pieces are and no pair of
corresponding boundary points exists** (Sbierski Def 3.5; the condition is lean-causal's
`Causal.Gluing.IsCorrespondingBoundaryPair j₁ j₂ x y` unfolded, whose module
`Causal.GluingHausdorff` is not reachable from a strict lean-gx module at the pin). -/
theorem t2Space_gluing_iff (hj₁ : IsOpenEmbedding j₁) (hj₂ : IsOpenEmbedding j₂) :
    T2Space (Causal.Gluing j₁ j₂) ↔ T2Space M₁ ∧ T2Space M₂ ∧
      ∀ x y, ¬ (x ∈ frontier (range j₁) ∧ y ∈ frontier (range j₂) ∧
        ∀ V ∈ 𝓝 x, ∀ V' ∈ 𝓝 y, ∃ w, j₁ w ∈ V ∧ j₂ w ∈ V') := by
  have hcl : ∀ {x y}, (∀ V ∈ 𝓝 x, ∀ V' ∈ 𝓝 y, ∃ w, j₁ w ∈ V ∧ j₂ w ∈ V') ↔
      (x, y) ∈ closure (Causal.Gluing.graph j₁ j₂) := by
    intro x y
    rw [mem_closure_iff_nhds]
    constructor
    · intro h t ht
      obtain ⟨V, hV, V', hV', hsub⟩ := mem_nhds_prod_iff.1 ht
      obtain ⟨w, h1, h2⟩ := h V hV V' hV'
      exact ⟨(j₁ w, j₂ w), hsub ⟨h1, h2⟩, w, rfl⟩
    · intro h V hV V' hV'
      obtain ⟨_, ⟨h1, h2⟩, w, rfl⟩ := h _ (prod_mem_nhds hV hV')
      exact ⟨w, h1, h2⟩
  rw [Causal.Gluing.t2Space_iff hj₁ hj₂]
  constructor
  · rintro ⟨hX, hY, hG⟩
    refine ⟨hX, hY, fun x y ⟨hx, _, hn⟩ => ?_⟩
    have hxy := hcl.1 hn
    rw [hG.closure_eq] at hxy
    obtain ⟨w, hw⟩ := hxy
    rw [hj₁.isOpen_range.frontier_eq] at hx
    exact hx.2 ⟨w, congrArg Prod.fst hw⟩
  · rintro ⟨hX, hY, hn⟩
    refine ⟨hX, hY, ?_⟩
    rw [← closure_subset_iff_isClosed]
    rintro ⟨x, y⟩ hxy
    by_contra hg
    have hC : (x, y) ∈ Causal.Gluing.Cdist j₁ j₂ := by
      rw [Causal.Gluing.Cdist_eq hj₁ hj₂]; exact ⟨hxy, hg⟩
    obtain ⟨hx, hy⟩ := Causal.Gluing.Cdist_subset_frontier hj₁ hj₂ hC
    exact hn x y ⟨hx, hy, hcl.2 hxy⟩

namespace SingularChartStructure

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {B : SingularChartStructure G X W}
  {A₁ : SingularChartStructure G X M₁} {A₂ : SingularChartStructure G X M₂}

/-- **The glued structure lives on a Hausdorff space iff `M₁`, `M₂` are Hausdorff and there is no
pair of corresponding boundary points.** -/
theorem t2Space_glue_iff (h₁ : B.IsIsoEmbedding A₁ j₁) (h₂ : B.IsIsoEmbedding A₂ j₂) :
    T2Space (Causal.Gluing j₁ j₂) ↔ T2Space M₁ ∧ T2Space M₂ ∧
      ∀ x y, ¬ (x ∈ frontier (range j₁) ∧ y ∈ frontier (range j₂) ∧
        ∀ V ∈ 𝓝 x, ∀ V' ∈ 𝓝 y, ∃ w, j₁ w ∈ V ∧ j₂ w ∈ V') :=
  t2Space_gluing_iff h₁.isOpenEmbedding h₂.isOpenEmbedding

end SingularChartStructure

/-- **Gluing an open set to itself along an open subset with a frontier point is not
Hausdorff**: a frontier point `x` of `range j` gives the corresponding pair `(x, x)`. -/
theorem nonT2_gluing_self {U : Type*} [TopologicalSpace U] {j : W → U}
    (hj : IsOpenEmbedding j) {x : U} (hx : x ∈ frontier (range j)) :
    ¬ T2Space (Causal.Gluing j j) := by
  rw [t2Space_gluing_iff hj hj]
  rintro ⟨-, -, h⟩
  refine h x x ⟨hx, hx, fun V hV V' hV' => ?_⟩
  obtain ⟨_, ⟨h1, h2⟩, w, rfl⟩ :=
    mem_closure_iff_nhds.1 (frontier_subset_closure hx) (V ∩ V') (inter_mem hV hV')
  exact ⟨w, h1, h2⟩

end Hausdorff

/-! ## 6. Open subsets -/

section Opens

open TopologicalSpace

variable {M : Type*} [TopologicalSpace M]

/-- The inclusion `V → U` of open sets `V ≤ U`. -/
abbrev opensIncl {U V : Opens M} (h : V ≤ U) : V → U :=
  Set.inclusion (SetLike.coe_subset_coe.2 h)

theorem isOpenEmbedding_opensIncl {U V : Opens M} (h : V ≤ U) :
    IsOpenEmbedding (opensIncl h) :=
  Opens.isOpenEmbedding_of_le h

/-- **Two open subsets of a Hausdorff space glued along their intersection give a Hausdorff
space.** -/
theorem t2Space_gluing_opens [T2Space M] {U₁ U₂ V : Opens M} (hV₁ : V ≤ U₁) (hV₂ : V ≤ U₂)
    (hV : (V : Set M) = (U₁ : Set M) ∩ U₂) : T2Space (Causal.Gluing (opensIncl hV₁) (opensIncl hV₂)) := by
  refine (t2Space_gluing_iff (isOpenEmbedding_opensIncl hV₁)
    (isOpenEmbedding_opensIncl hV₂)).2 ⟨inferInstance, inferInstance, ?_⟩
  rintro x y ⟨hx, -, hn⟩
  have hxy : (x : M) = y := by
    by_contra hne
    obtain ⟨O, O', hO, hO', hxO, hyO', hd⟩ := t2_separation hne
    obtain ⟨w, h1, h2⟩ := hn _ (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hO.mem_nhds hxO)) _ (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hO'.mem_nhds hyO'))
    exact Set.disjoint_left.1 hd h1 h2
  have hxV : (x : M) ∈ (V : Set M) := by
    rw [hV]; exact ⟨x.2, hxy ▸ y.2⟩
  rw [(isOpenEmbedding_opensIncl hV₁).isOpen_range.frontier_eq] at hx
  exact hx.2 ⟨⟨x, hxV⟩, rfl⟩

namespace SingularChartStructure

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- **The inclusion of open sets `V ≤ U` is an embedding of the restricted structures.** -/
theorem isIsoEmbedding_opensIncl (A : SingularChartStructure G X M) {U V : Opens M}
    (hVU : V ≤ U) [Nonempty V] :
    (A.restrictOpens V).IsIsoEmbedding (A.restrictOpens U) (opensIncl hVU) := by
  refine ⟨(isOpenEmbedding_opensIncl hVU).toOpenPartialHomeomorph _,
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ _,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _, fun x _ => ?_, ?_⟩
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]; exact Iff.rfl
  · rintro x - - _ ⟨e, he, hn, rfl⟩ hxe _ ⟨e', he', hn', rfl⟩ hxe'
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hxe' ⊢
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hxe hxe'
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hxe hxe'
    refine ⟨g, (continuous_subtype_val.continuousAt.eventually hg).mono fun y hy => ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_coe, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hy

end SingularChartStructure

end Opens

/-! ## 7. Instances in `ũAdS₃` -/

section AdS

open TopologicalSpace AdSCover

/-- `{θ < 1}` in `ũAdS₃`. -/
def adsGlueLeft : Opens (AdSCover 2) :=
  ⟨{z | z.angle < 1}, isOpen_lt continuous_angle continuous_const⟩

/-- `{θ > 0}` in `ũAdS₃`. -/
def adsGlueRight : Opens (AdSCover 2) :=
  ⟨{z | 0 < z.angle}, isOpen_lt continuous_const continuous_angle⟩

/-- `{0 < θ < 1}` in `ũAdS₃`. -/
def adsGlueMid : Opens (AdSCover 2) :=
  ⟨{z | 0 < z.angle ∧ z.angle < 1}, (isOpen_lt continuous_const continuous_angle).inter
    (isOpen_lt continuous_angle continuous_const)⟩

/-- `{θ < 0}` in `ũAdS₃`. -/
def adsGlueNeg : Opens (AdSCover 2) :=
  ⟨{z | z.angle < 0}, isOpen_lt continuous_angle continuous_const⟩

theorem adsGlueMid_le_left : adsGlueMid ≤ adsGlueLeft := fun _ h => h.2

theorem adsGlueMid_le_right : adsGlueMid ≤ adsGlueRight := fun _ h => h.1

theorem adsGlueNeg_le_left : adsGlueNeg ≤ adsGlueLeft := fun z (h : z.angle < 0) =>
  (show z.angle < 1 by linarith)

instance : Nonempty adsGlueMid := ⟨⟨mk (1 / 2) 0, show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 by norm_num⟩⟩

instance : Nonempty adsGlueNeg := ⟨⟨mk (-1) 0, show (-1 : ℝ) < 0 by norm_num⟩⟩

instance : Nonempty adsGlueLeft := ⟨⟨mk 0 0, show (0 : ℝ) < 1 by norm_num⟩⟩

instance : Nonempty adsGlueRight := ⟨⟨mk 1 0, show (0 : ℝ) < 1 by norm_num⟩⟩

/-- **The Hausdorff instance**: `{θ < 1}` and `{θ > 0}` of `ũAdS₃` glued along `{0 < θ < 1}`. -/
def adsGlueHausdorff : SingularKStructure (-1)
    (Causal.Gluing (opensIncl adsGlueMid_le_left) (opensIncl adsGlueMid_le_right)) :=
  SingularChartStructure.glue
    (adsCoverStructure.isIsoEmbedding_opensIncl adsGlueMid_le_left)
    (adsCoverStructure.isIsoEmbedding_opensIncl adsGlueMid_le_right)

/-- Its two pieces embed isometrically, and the square commutes. -/
theorem adsGlueHausdorff_isIsometricEmbedding :
    (adsCoverStructure.restrictOpens adsGlueLeft).IsIsometricEmbedding adsGlueHausdorff
        (Causal.Gluing.ι₁ _ _) ∧
      (adsCoverStructure.restrictOpens adsGlueRight).IsIsometricEmbedding adsGlueHausdorff
        (Causal.Gluing.ι₂ _ _) ∧
      Causal.Gluing.ι₁ (opensIncl adsGlueMid_le_left) (opensIncl adsGlueMid_le_right) ∘
          opensIncl adsGlueMid_le_left =
        Causal.Gluing.ι₂ _ _ ∘ opensIncl adsGlueMid_le_right :=
  SingularChartStructure.isIsometricEmbedding_glue _ _

/-- **The Hausdorff instance is Hausdorff.** -/
theorem t2Space_adsGlueHausdorff :
    T2Space (Causal.Gluing (opensIncl adsGlueMid_le_left) (opensIncl adsGlueMid_le_right)) :=
  t2Space_gluing_opens _ _ (by ext z; exact and_comm)

/-- **The non-Hausdorff instance**: two copies of `{θ < 1}` of `ũAdS₃` glued along `{θ < 0}`. -/
def adsGlueDoubled : SingularKStructure (-1)
    (Causal.Gluing (opensIncl adsGlueNeg_le_left) (opensIncl adsGlueNeg_le_left)) :=
  SingularChartStructure.glue
    (adsCoverStructure.isIsoEmbedding_opensIncl adsGlueNeg_le_left)
    (adsCoverStructure.isIsoEmbedding_opensIncl adsGlueNeg_le_left)

/-- Its two pieces embed isometrically, and the square commutes. -/
theorem adsGlueDoubled_isIsometricEmbedding :
    (adsCoverStructure.restrictOpens adsGlueLeft).IsIsometricEmbedding adsGlueDoubled
        (Causal.Gluing.ι₁ _ _) ∧
      (adsCoverStructure.restrictOpens adsGlueLeft).IsIsometricEmbedding adsGlueDoubled
        (Causal.Gluing.ι₂ _ _) ∧
      Causal.Gluing.ι₁ (opensIncl adsGlueNeg_le_left) (opensIncl adsGlueNeg_le_left) ∘
          opensIncl adsGlueNeg_le_left =
        Causal.Gluing.ι₂ _ _ ∘ opensIncl adsGlueNeg_le_left :=
  SingularChartStructure.isIsometricEmbedding_glue _ _

/-- The point `(θ, y) = (0, 0)` of `{θ < 1}` is a frontier point of `{θ < 0}`. -/
theorem adsGlue_origin_mem_frontier :
    (⟨mk 0 0, show (0 : ℝ) < 1 by norm_num⟩ : adsGlueLeft) ∈
      frontier (range (opensIncl adsGlueNeg_le_left)) := by
  rw [(isOpenEmbedding_opensIncl adsGlueNeg_le_left).isOpen_range.frontier_eq]
  refine ⟨?_, ?_⟩
  · let f : ℝ → adsGlueLeft := fun t => ⟨mk (min t 0) 0, show min t 0 < 1 from
      (min_le_right t 0).trans_lt (by norm_num)⟩
    have hf : Continuous f := (continuous_mk.comp
      ((continuous_id.min continuous_const).prodMk continuous_const)).subtype_mk _
    have hf0 : f 0 = ⟨mk 0 0, show (0 : ℝ) < 1 by norm_num⟩ := by
      simp only [f, min_self]
    refine mem_closure_of_tendsto (f := f) (b := 𝓝[<] (0 : ℝ)) ?_ ?_
    · rw [← hf0]; exact (hf.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      exact ⟨⟨mk t 0, show t < 0 from ht⟩, Subtype.ext (by simp [f, min_eq_left ht.le])⟩
  · rintro ⟨w, hw⟩
    have h1 : (w : AdSCover 2).angle < 0 := w.2
    have h2 : (w : AdSCover 2) = mk 0 0 := congrArg Subtype.val hw
    rw [h2, angle_mk] at h1
    exact lt_irrefl _ h1

/-- **The non-Hausdorff instance is not Hausdorff**: the two copies of `(0, 0)` are not
separated. -/
theorem adsGlueDoubled_nonT2 :
    ¬ T2Space (Causal.Gluing (opensIncl adsGlueNeg_le_left) (opensIncl adsGlueNeg_le_left)) :=
  nonT2_gluing_self (isOpenEmbedding_opensIncl adsGlueNeg_le_left) adsGlue_origin_mem_frontier

end AdS

end GX
