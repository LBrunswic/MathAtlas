import GX.BBS.KStructureGlue
import GX.BBS.ClosureAchronal
import GX.BTZ.CBG

/-!
# Gluings of families of singular `(G, X)`-chart structures on lean-causal's `FamilyGlueData`: the glued structure, the `ι i` isometric embeddings, the Hausdorff and second-countability criteria, the sequence case `ofSeq`, and the union of `{θ < n}` in `ũAdS₃`

Target `T-bbs-kstructure-family-glue` (`roadmap/roadmap.toml`; research, no ledger label of its
own; `papers/bbs/NOTES-3+1.md` N27 § 2; DEC-213 « definitional choices are free », DEC-214). It
generalises the pair gluing of `GX.BBS.KStructureGlue` (T-bbs-kstructure-glue) from two pieces to
any index type, on lean-causal's `Causal.CBG.FamilyGlueData` (reached through the strict
`GX.BTZ.CBG`). The sequence case is the upper bound of an increasing sequence of extensions, the
sequence half of `bbsprop:extension1`'s « inverse limit »; that label is not marked here (the
Causality and the Cauchy surface of the union are T-bbs-s6-extension-seq).

> Now, any totally ordered subset $A$ of $\overline{\mathcal M}$ admits an upper bound in $A$:
> the inverse limit of (representants of) the elements of $A$. (`colI_v1.tex` l.2672–2674)

> Second countability: `secondCountableTopology` for `I` countable and every `M i` second
> countable. (`lean-causal/Causal/CBG/FamilyGluing.lean` l.44–45)

## Main declarations

* **The hypothesis** `GX.SingularChartStructure.IsFamilyIso D A`: for every `i j` with `U i j`
  nonempty, `φ i j` is an embedding of structures (`IsIsoEmbedding`) of the restriction of `A i`
  to `U i j` into `A j`. Equivalently (`isFamilyIso_iff`), `t i j : U i j → U j i` is an
  embedding of the restriction of `A i` to `U i j` into that of `A j` to `U j i` (the roadmap's
  form). Instance: `GX.SeqGlue.isFamilyIso_ofSeq adsThetaLt_isIsoEmbedding`.
* **The glued structure** `GX.SingularChartStructure.familyGlue A hA` on `D.Glued`:
  `sing = ⋃ i, ι i '' (A i).sing` (`familyGlue_sing`), the atlas the charts of every `A i` read
  through `ι i⁻¹` (`familyAtlas`, `transChart`); the chart changes are in `G`
  (`familyAtlas_compat`, through `KStructureGlue.transChart_compat_cross`), and the singular set
  is well defined because `IsIso` preserves and reflects it (`ι_mem_familySing_iff`).
* **Each `ι i` is an isomorphism onto an open set** (`isIso_familyGlue_ι`), an embedding of
  structures (`isIsoEmbedding_familyGlue_ι`); for κ-structures an **isometric embedding**
  (`isIsometricEmbedding_familyGlue_ι`). A family gluing of particle structures is a particle
  structure, for every κ, `κ = −1` included (`IsParticleStructure.familyGlue`).
* **The pair gluing is the case of two pieces, as an open sub-structure**
  (`isIsoEmbedding_pair`): KStructureGlue's `glue` of `A i` and `A j` along `U i j` lives on
  lean-causal's `D.PairGluing i j`, and `D.pair i j` embeds it, as structures, in `familyGlue`.
* **Topology**: `GX.familyGlue_t2Space_iff` (Hausdorff iff every pair gluing is, each pair
  criterion unfolded as in `t2Space_gluing_iff`), `GX.familyGlue_secondCountable` (countable `I`,
  second-countable pieces).
* **The sequence case** `GX.SeqGlue.ofSeq hf`, for open embeddings `f n : N n → N (n + 1)`: a
  `FamilyGlueData ℕ N` with `U m n = ⊤` and `φ m n` the composite `map f` for `m ≤ n`
  (`ofSeq_U_of_le`, `ofSeq_φ_of_le`), `U m n` the range of the composite and `φ m n` its inverse
  for `n ≤ m` (`ofSeq_U_of_ge`, `map_ofSeq_φ_of_ge`); `Glued` in the universe of the `N n`
  (`SeqGlued : Type u`); `ι (n + 1) ∘ f n = ι n` (`ofSeq_ι_succ_comp`, `ofSeq_ι_comp_map`);
  Hausdorff when every `N n` is (`t2Space_ofSeq`, through `t2Space_iff_isClosed_graph`: each
  graph is an equaliser into `N (max m n)`, `ofSeq_graph`), second countable when every `N n` is
  (`secondCountableTopology_ofSeq`). For embeddings of structures `A n → A (n + 1)`:
  `isFamilyIso_ofSeq`, the structure `seqGlue`, and `isIsoEmbedding_seqGlue_ι`.
* **The instance in `ũAdS₃`** (`κ = −1`): the opens `adsThetaLt n = {θ < n}` with their
  inclusions (`adsThetaLt_isIsoEmbedding`, from `isIsoEmbedding_opensIncl`), the glued structure
  `adsSeqStructure`, every `{θ < n}` isometrically embedded compatibly with the inclusions
  (`adsSeqStructure_isIsometricEmbedding`), the union Hausdorff (`t2Space_adsSeq`), second
  countable (`secondCountableTopology_adsSeq`) and a particle structure
  (`adsSeqStructure_isParticleStructure`).
* Tools of general use: `isIsoEmbedding_of_forall`, `isIsoEmbedding_id`, `IsIsoEmbedding.comp`,
  `isIsoEmbedding_restrictOpens_val` (any `G`), `IsIsoEmbedding.of_comp` (cancellation on the
  left), `IsIsoEmbedding.exists_smul_eq_of_comp` (locality on the right).

## Hypothesis checklist

| roadmap (N27 § 2) | here |
|---|---|
| `FamilyGlueData I M`, structures `A i` on `M i` | ✓ any index type, any group `G` acting on `X`; κ-structures by abbreviation |
| each `φ i j` an isomorphism of `A i ∣ U i j` onto `A j ∣ U j i` | ✓ `IsFamilyIso`, equivalent to the printed form by `isFamilyIso_iff`; guarded by `Nonempty (U i j)` (see SCOPE) |
| `ι i` isometric embeddings | ⚠ `[Nonempty (M i)]`, as for `KStructureGlue`'s `ι₁`, `ι₂` (no open partial homeomorphism out of an empty space into a nonempty one) |
| Hausdorff iff every pair gluing is | ✓ no separation hypothesis |
| second countable for countable `I` | ✓ |
| at κ = −1 a particle structure when every `A i` is | ⚠ weakened: every κ |
| `ofSeq` for `IsIsoEmbedding f n` | ⚠ weakened for the topology: open embeddings suffice; the structure needs `IsIsoEmbedding` |
| `Glued` in the universe of the `N n` | ✓ `SeqGlued : Type u` |
| Hausdorff / second countable when every `N n` is | ✓ |

## SCOPE (disclosed)

* Definitional choice (DEC-213): the compatibility hypothesis asks `IsIsoEmbedding` only for
  nonempty overlaps; unguarded, it would fail for every empty `U i j` with `M j` nonempty, since
  `IsIsoEmbedding` asks for an `OpenPartialHomeomorph`, which needs an inverse function. The
  glued structure is the union of the transported atlases; it is not shown maximal.
* The two-piece gluing of `KStructureGlue` is not literally an instance of `familyGlue` (it glues
  along embeddings of a third space `W`, not along an open of one piece); the relation is
  `isIsoEmbedding_pair`, which shows each pair gluing as an open sub-structure of the family.
* `ofSeq` identifies points by agreement at a common level (`SeqGlue.Rel`), so `U m n`, `φ m n`
  are defined uniformly; the roadmap's case split (`⊤` and the composite for `m ≤ n`, the range
  and the inverse for `m > n`) is proved (`ofSeq_U_of_le`, `ofSeq_φ_of_le`, `ofSeq_U_of_ge`,
  `map_ofSeq_φ_of_ge`), not definitional.
* `adsSeqStructure_isParticleStructure` is trivially true on the instance: `ũAdS₃` has
  `adsCoverStructure.sing = ∅`, so the glued singular set is empty and the particle clause is
  vacuous there. The general `IsParticleStructure.familyGlue` is a genuine transport: a singular
  point `ι i x` gets the local model of `x`, composed with `ι i⁻¹` (`isIso_familyGlue_ι` inverted).
* Not here: a Causality on the union, its Cauchy surface, the chain bound of
  `bbsprop:extension1` (T-bbs-s6-extension-seq, T-bbs-s6-extension-zorn); the identification of
  the `ũAdS₃` union with `ũAdS₃` itself.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal
(`Causal.CBG.FamilyGluing`, `Causal.Pushout`) through the strict `GX.BTZ.CBG` and
`GX.BBS.KStructureGlue`.
-/

noncomputable section

open Set Filter Topology

namespace GX

namespace SingularChartStructure

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-! ## 1. Embeddings of structures: identity, composition, restriction, cancellation -/

section EmbeddingTools

variable {W P M M' : Type*} [TopologicalSpace W] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace M']

/-- An open embedding satisfying the two clauses of `IsIso` pointwise is an embedding of
structures. -/
theorem isIsoEmbedding_of_forall [Nonempty W] {B : SingularChartStructure G X W}
    {A : SingularChartStructure G X M} {j : W → M} (hj : IsOpenEmbedding j)
    (hs : ∀ w, j w ∈ A.sing ↔ w ∈ B.sing)
    (hc : ∀ w, w ∉ B.sing → ∀ b ∈ B.atlas, w ∈ b.source → ∀ e ∈ A.atlas, j w ∈ e.source →
      ∃ g : G, ∀ᶠ w' in 𝓝 w, e (j w') = g • b w') :
    B.IsIsoEmbedding A j := by
  refine ⟨hj.toOpenPartialHomeomorph j, IsOpenEmbedding.toOpenPartialHomeomorph_source _ _,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _, fun w _ => ?_,
    fun w _ hw b hb hwb e he hwe => ?_⟩
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]; exact hs w
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hwe ⊢
    exact hc w hw b hb hwb e he hwe

/-- The identity is an embedding of structures. -/
theorem isIsoEmbedding_id (A : SingularChartStructure G X M) : A.IsIsoEmbedding A id :=
  ⟨OpenPartialHomeomorph.refl M, rfl,
    rfl, A.isIso_refl⟩

/-- Embeddings of structures compose. -/
theorem IsIsoEmbedding.comp {B : SingularChartStructure G X W}
    {A : SingularChartStructure G X M} {A' : SingularChartStructure G X M'} {j : W → M}
    {k : M → M'} (hj : B.IsIsoEmbedding A j) (hk : A.IsIsoEmbedding A' k) :
    B.IsIsoEmbedding A' (k ∘ j) := by
  obtain ⟨ψ, hψs, rfl, hψ⟩ := hj
  obtain ⟨χ, hχs, rfl, hχ⟩ := hk
  refine ⟨ψ.trans χ, ?_, OpenPartialHomeomorph.coe_trans _ _, hψ.trans hχ⟩
  rw [OpenPartialHomeomorph.trans_source, hψs, hχs, preimage_univ, inter_univ]

/-- The inclusion of an open set is an embedding of the restricted structure (any `G`; the
κ-form is `isIsometricEmbedding_restrictOpens`). -/
theorem isIsoEmbedding_restrictOpens_val (A : SingularChartStructure G X M)
    (U : TopologicalSpace.Opens M) [h : Nonempty U] :
    (A.restrictOpens U).IsIsoEmbedding A (Subtype.val : U → M) :=
  ⟨U.openPartialHomeomorphSubtypeCoe h, U.openPartialHomeomorphSubtypeCoe_source h,
    U.openPartialHomeomorphSubtypeCoe_coe h, A.isIso_restrictOpens_incl U h⟩

/-- **Cancellation on the left**: if `b` and `b ∘ φ` are embeddings of structures and `φ` is an
open embedding, then `φ` is one. -/
theorem IsIsoEmbedding.of_comp [Nonempty W] {B : SingularChartStructure G X W}
    {A : SingularChartStructure G X M} {A' : SingularChartStructure G X M'} {φ : W → M'}
    {b : M' → M} (hb : A'.IsIsoEmbedding A b) (hbφ : B.IsIsoEmbedding A (b ∘ φ))
    (hφ : IsOpenEmbedding φ) : B.IsIsoEmbedding A' φ := by
  refine isIsoEmbedding_of_forall hφ (fun w => ?_) fun w hw c hc hwc e he hwe => ?_
  · rw [← hb.mem_sing_iff (φ w)]; exact hbφ.mem_sing_iff w
  · have hsw : φ w ∈ A'.sing ↔ w ∈ B.sing := by
      rw [← hb.mem_sing_iff (φ w)]; exact hbφ.mem_sing_iff w
    have hφw : φ w ∉ A'.sing := fun h => hw (hsw.1 h)
    have hbw : b (φ w) ∉ A.sing := fun h => hφw ((hb.mem_sing_iff _).1 h)
    obtain ⟨d, hd, hwd⟩ := A.exists_chart hbw
    obtain ⟨g₁, hg₁⟩ := hbφ.exists_smul_eq hw hc hwc hd hwd
    obtain ⟨g₂, hg₂⟩ := hb.exists_smul_eq hφw he hwe hd hwd
    refine ⟨g₂⁻¹ * g₁, ?_⟩
    filter_upwards [hg₁, hφ.continuous.continuousAt.eventually hg₂] with w' h1 h2
    have h3 : g₂ • e (φ w') = g₁ • c w' := h2.symm.trans h1
    rw [mul_smul, ← h3, inv_smul_smul]

/-- **Locality on the right**: if `k` and `f ∘ k` are embeddings of structures, then at every
regular point `k p` the charts of the target read `f` as an element of `G`. -/
theorem IsIsoEmbedding.exists_smul_eq_of_comp {C : SingularChartStructure G X P}
    {B : SingularChartStructure G X W} {A : SingularChartStructure G X M} {k : P → W}
    {f : W → M} (hk : C.IsIsoEmbedding B k) (hfk : C.IsIsoEmbedding A (f ∘ k)) {p : P}
    (hp : k p ∉ B.sing) {b : OpenPartialHomeomorph W X} (hb : b ∈ B.atlas)
    (hpb : k p ∈ b.source) {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas)
    (hpe : f (k p) ∈ e.source) : ∃ g : G, ∀ᶠ z in 𝓝 (k p), e (f z) = g • b z := by
  have hp' : p ∉ C.sing := fun h => hp ((hk.mem_sing_iff p).2 h)
  obtain ⟨c, hc, hpc⟩ := C.exists_chart hp'
  obtain ⟨g₁, hg₁⟩ := hk.exists_smul_eq hp' hc hpc hb hpb
  obtain ⟨g₂, hg₂⟩ := hfk.exists_smul_eq hp' hc hpc he hpe
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  rw [← hk.isOpenEmbedding.map_nhds_eq, eventually_map]
  filter_upwards [hg₁, hg₂] with p' h1 h2
  have h2' : e (f (k p')) = g₂ • c p' := h2
  rw [h2', h1, mul_smul, inv_smul_smul]

end EmbeddingTools

/-! ## 2. The glued structure on `Causal.CBG.FamilyGlueData.Glued` -/

section FamilyGlue

variable {I : Type*} {M : I → Type*} [∀ i, TopologicalSpace (M i)]

/-- **The compatibility hypothesis of a family gluing**: every transition `φ i j` is an
isomorphism of the restriction of `A i` to `U i j` onto its image in `A j` (an embedding of
structures). It is asked only when `U i j` is nonempty: an embedding of structures out of an
empty space into a nonempty one does not exist (no open partial homeomorphism), so the unguarded
form would forbid disjoint pieces. -/
def IsFamilyIso (D : Causal.CBG.FamilyGlueData I M)
    (A : ∀ i, SingularChartStructure G X (M i)) : Prop :=
  ∀ i j, Nonempty (D.U i j) → ((A i).restrictOpens (D.U i j)).IsIsoEmbedding (A j) (D.φ i j)

variable (D : Causal.CBG.FamilyGlueData I M) (A : ∀ i, SingularChartStructure G X (M i))

/-- **The roadmap's form of the hypothesis**: `IsFamilyIso` holds iff every transition
`t i j : U i j → U j i` is an embedding of the restriction of `A i` to `U i j` into the
restriction of `A j` to `U j i` (it is then onto, `t i j` being a homeomorphism). -/
theorem isFamilyIso_iff {D : Causal.CBG.FamilyGlueData I M}
    {A : ∀ i, SingularChartStructure G X (M i)} : IsFamilyIso D A ↔ ∀ i j, Nonempty (D.U i j) →
      ((A i).restrictOpens (D.U i j)).IsIsoEmbedding ((A j).restrictOpens (D.U j i)) (D.t i j) := by
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun hne => ?_
  haveI := hne
  obtain ⟨x⟩ := hne
  haveI : Nonempty (D.U j i) := ⟨D.t i j x⟩
  have hval := (A j).isIsoEmbedding_restrictOpens_val (D.U j i)
  constructor
  · intro h
    exact hval.of_comp h (D.tHomeo i j).isOpenEmbedding
  · intro h
    exact h.comp hval


/-- The singular set of the family gluing: the union of the images of the singular sets. -/
def familySing : Set D.Glued := ⋃ i, D.ι i '' (A i).sing

/-- The atlas of the family gluing: the charts of every `A i` read through `ι i⁻¹`. -/
def familyAtlas : Set (OpenPartialHomeomorph D.Glued X) :=
  {c | ∃ i, ∃ e ∈ (A i).atlas, ∃ hn : Nonempty (M i),
    c = transChart (D.isOpenEmbedding_ι i) hn e}

variable {D A}

/-- `ι i` preserves and reflects the singular set (`IsIso` preserves it along the transitions). -/
theorem ι_mem_familySing_iff (hA : IsFamilyIso D A) (i : I) (x : M i) :
    D.ι i x ∈ familySing D A ↔ x ∈ (A i).sing := by
  refine ⟨fun h => ?_, fun hx => mem_iUnion.2 ⟨i, x, hx, rfl⟩⟩
  obtain ⟨j, y, hy, hyx⟩ := mem_iUnion.1 h
  obtain ⟨hU, hφ⟩ := D.ι_eq_ι_iff.1 hyx
  have hiso := hA j i ⟨⟨y, hU⟩⟩
  rw [← hφ]
  exact (hiso.mem_sing_iff ⟨y, hU⟩).2 hy

/-- The chart change across a glued part: transported charts of `A i` and `A j` differ near
every common point by an element of `G`. -/
theorem familyAtlas_compat (hA : IsFamilyIso D A) {i j : I} (hn : Nonempty (M i))
    (hn' : Nonempty (M j)) {e : OpenPartialHomeomorph (M i) X} (he : e ∈ (A i).atlas)
    {e' : OpenPartialHomeomorph (M j) X} (he' : e' ∈ (A j).atlas) {z : D.Glued}
    (hz : z ∈ (transChart (D.isOpenEmbedding_ι i) hn e).source ∩
      (transChart (D.isOpenEmbedding_ι j) hn' e').source) :
    ∃ g : G, ∀ᶠ z' in 𝓝 z, transChart (D.isOpenEmbedding_ι j) hn' e' z' =
      g • transChart (D.isOpenEmbedding_ι i) hn e z' := by
  obtain ⟨x, -, rfl⟩ := exists_of_mem_transChart_source _ hn e hz.1
  obtain ⟨y, -, hxy⟩ := exists_of_mem_transChart_source _ hn' e' hz.2
  obtain ⟨hU, -⟩ := D.ι_eq_ι_iff.1 hxy.symm
  haveI : Nonempty (D.U i j) := ⟨⟨x, hU⟩⟩
  exact transChart_compat_cross ((A i).isIsoEmbedding_restrictOpens_val (D.U i j))
    (hA i j inferInstance) _ _ (fun w => (D.ι_φ i j w).symm)
    (fun x y h => by
      obtain ⟨h1, h2⟩ := D.ι_eq_ι_iff.1 h
      exact ⟨⟨x, h1⟩, rfl, h2⟩) hn hn' he he' hz

variable (A) in
/-- **The gluing of a family of singular `(G, X)`-structures** along a
`Causal.CBG.FamilyGlueData`: on the glued space `D.Glued` (the quotient topology), the singular
set `⋃ i, ι i '' (A i).sing` and the charts of every piece read through `ι i⁻¹`. -/
def familyGlue (hA : IsFamilyIso D A) : SingularChartStructure G X D.Glued where
  sing := familySing D A
  atlas := familyAtlas D A
  compatible := by
    rintro c ⟨i, e, he, hn, rfl⟩ c' ⟨j, e', he', hn', rfl⟩
    exact symm_trans_mem_gxGroupoid fun z hz => familyAtlas_compat hA hn hn' he he' hz
  support_eq := by
    ext z
    rw [mem_support, mem_compl_iff]
    constructor
    · rintro ⟨c, ⟨i, e, he, hn, rfl⟩, hz⟩
      obtain ⟨x, hx, rfl⟩ := exists_of_mem_transChart_source _ hn e hz
      rw [ι_mem_familySing_iff hA]
      exact (A i).notMem_sing_of_mem_chartSource he hx
    · intro hz
      obtain ⟨i, x, rfl⟩ := D.exists_ι z
      rw [ι_mem_familySing_iff hA] at hz
      obtain ⟨e, he, hxe⟩ := (A i).exists_chart hz
      exact ⟨_, ⟨i, e, he, ⟨x⟩, rfl⟩, (mem_transChart_source_iff _ _ e).2 hxe⟩

variable (hA : IsFamilyIso D A)

@[simp] theorem familyGlue_sing : (familyGlue A hA).sing = ⋃ i, D.ι i '' (A i).sing := rfl

theorem familyGlue_atlas : (familyGlue A hA).atlas = familyAtlas D A := rfl

include hA in
theorem ι_mem_familyGlue_sing_iff (i : I) (x : M i) :
    D.ι i x ∈ (familyGlue A hA).sing ↔ x ∈ (A i).sing :=
  ι_mem_familySing_iff hA i x

/-- **`ι i` is an isomorphism of `A i` onto its image in the family gluing.** -/
theorem isIso_familyGlue_ι (i : I) [Nonempty (M i)] :
    (A i).IsIso (familyGlue A hA) ((D.isOpenEmbedding_ι i).toOpenPartialHomeomorph _) := by
  refine ⟨fun x _ => ?_, fun x _ hx e he hxe c hc hxc => ?_⟩
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    exact ι_mem_familySing_iff hA i x
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hxc ⊢
    have hc0 : transChart (D.isOpenEmbedding_ι i) ⟨x⟩ e ∈ (familyGlue A hA).atlas :=
      ⟨i, e, he, ⟨x⟩, rfl⟩
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid
      ((familyGlue A hA).compatible _ hc0 c hc) ((mem_transChart_source_iff _ _ e).2 hxe) hxc
    refine ⟨g, ?_⟩
    filter_upwards [((D.continuous_ι i).tendsto x).eventually hg] with y hy
    rw [hy, transChart_apply]

/-- **`ι i` is an embedding of structures** `A i → familyGlue A hA`. -/
theorem isIsoEmbedding_familyGlue_ι (i : I) [Nonempty (M i)] :
    (A i).IsIsoEmbedding (familyGlue A hA) (D.ι i) :=
  ⟨_, IsOpenEmbedding.toOpenPartialHomeomorph_source _ _,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _, isIso_familyGlue_ι hA i⟩

/-- **The pair gluing embeds in the family gluing** (the relation to `KStructureGlue`): the
two-piece gluing `glue` of `A i` and `A j` along `U i j` (with `B` the restriction of `A i` to
`U i j`, `j₁` the inclusion, `j₂ = φ i j`), lives on `D.PairGluing i j`, and lean-causal's
`D.pair i j : D.PairGluing i j → D.Glued` is an embedding of structures. -/
theorem isIsoEmbedding_pair (i j : I) [Nonempty (D.U i j)] :
    (glue ((A i).isIsoEmbedding_restrictOpens_val (D.U i j)) (hA i j inferInstance)).IsIsoEmbedding
      (familyGlue A hA) (D.pair i j) := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := (inferInstance : Nonempty (D.U i j))
  haveI : Nonempty (M i) := ⟨x₀⟩
  haveI : Nonempty (M j) := ⟨D.φ i j ⟨x₀, hx₀⟩⟩
  haveI : Nonempty (D.PairGluing i j) := ⟨Causal.Gluing.ι₁ _ _ x₀⟩
  set h₁ := (A i).isIsoEmbedding_restrictOpens_val (D.U i j)
  set h₂ := hA i j inferInstance
  have k₁ := isIsoEmbedding_glue_ι₁ h₁ h₂
  have k₂ := isIsoEmbedding_glue_ι₂ h₁ h₂
  have f₁ : (A i).IsIsoEmbedding (familyGlue A hA) (D.pair i j ∘ Causal.Gluing.ι₁ _ _) :=
    isIsoEmbedding_familyGlue_ι hA i
  have f₂ : (A j).IsIsoEmbedding (familyGlue A hA) (D.pair i j ∘ Causal.Gluing.ι₂ _ _) :=
    isIsoEmbedding_familyGlue_ι hA j
  refine isIsoEmbedding_of_forall (D.isOpenEmbedding_pair i j) (fun z => ?_)
    fun z hz b hb hzb e he hze => ?_
  · rcases Causal.Gluing.exists_ι z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact (f₁.mem_sing_iff x).trans (k₁.mem_sing_iff x).symm
    · exact (f₂.mem_sing_iff y).trans (k₂.mem_sing_iff y).symm
  · rcases Causal.Gluing.exists_ι z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact k₁.exists_smul_eq_of_comp f₁ hz hb hzb he hze
    · exact k₂.exists_smul_eq_of_comp f₂ hz hb hzb he hze

end FamilyGlue

/-! ## 3. κ-structures: isometric embeddings, particle structures -/

section Kappa

variable {κ : ℝ} {I : Type*} {M : I → Type*} [∀ i, TopologicalSpace (M i)]
  {D : Causal.CBG.FamilyGlueData I M} {A : ∀ i, SingularKStructure κ (M i)}

/-- **For κ-structures the `ι i` are isometric embeddings.** -/
theorem isIsometricEmbedding_familyGlue_ι (hA : IsFamilyIso D A) (i : I) [Nonempty (M i)] :
    (A i).IsIsometricEmbedding (familyGlue A hA) (D.ι i) :=
  isIsoEmbedding_familyGlue_ι hA i

/-- **A family gluing of particle structures is a particle structure** (any κ, `κ = −1`
included): a singular point `ι i x` is read at the vertex of the local model of `x`, through
`ι i⁻¹`. -/
theorem IsParticleStructure.familyGlue (hA : IsFamilyIso D A)
    (hP : ∀ i, (A i).IsParticleStructure) : (familyGlue A hA).IsParticleStructure := by
  intro z hz
  obtain ⟨i, x, rfl⟩ := D.exists_ι z
  rw [ι_mem_familyGlue_sing_iff hA] at hz
  obtain ⟨L, tL, C, Δ, ⟨φ, hxφ, hO, hφ⟩, hp⟩ := hP i x hz
  haveI : Nonempty (M i) := ⟨x⟩
  set ψ := (D.isOpenEmbedding_ι i).toOpenPartialHomeomorph (D.ι i)
  have hψx : ψ x = D.ι i x := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  have hsymm : ψ.symm (D.ι i x) = x := by
    rw [← hψx]; exact ψ.left_inv (by
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
  refine ⟨L, tL, C, Δ, ⟨ψ.symm.trans φ, ?_, ?_, (isIso_familyGlue_ι hA i).symm.trans hφ⟩, hp⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.symm_source, ← hψx]
      exact ψ.map_source (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
    · show ψ.symm (D.ι i x) ∈ φ.source
      rw [hsymm]; exact hxφ
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsymm]; exact hO

end Kappa

end SingularChartStructure

/-! ## 4. The topology of a family gluing: Hausdorff, second countable -/

section FamilyTopology

variable {I : Type*} {M : I → Type*} [∀ i, TopologicalSpace (M i)]
  (D : Causal.CBG.FamilyGlueData I M)

/-- **The family gluing is Hausdorff iff every pair gluing is** (lean-causal's
`FamilyGlueData.t2Space_iff`), each pair criterion unfolded as in `t2Space_gluing_iff`: `M i`,
`M j` Hausdorff and no pair of corresponding boundary points of `U i j ⊆ M i` and
`φ i j (U i j) ⊆ M j`. -/
theorem familyGlue_t2Space_iff : T2Space D.Glued ↔ ∀ i j, T2Space (M i) ∧ T2Space (M j) ∧
    ∀ x y, ¬ (x ∈ frontier (range (Subtype.val : D.U i j → M i)) ∧
      y ∈ frontier (range (D.φ i j)) ∧
      ∀ V ∈ 𝓝 x, ∀ V' ∈ 𝓝 y, ∃ w : D.U i j, (w : M i) ∈ V ∧ D.φ i j w ∈ V') := by
  rw [D.t2Space_iff]
  exact forall_congr' fun i => forall_congr' fun j =>
    t2Space_gluing_iff (D.isOpenEmbedding_val i j) (D.isOpenEmbedding_φ i j)

/-- **A countable family gluing of second-countable pieces is second countable**
(lean-causal's `FamilyGlueData.secondCountableTopology`). -/
theorem familyGlue_secondCountable [Countable I] [∀ i, SecondCountableTopology (M i)] :
    SecondCountableTopology D.Glued :=
  D.secondCountableTopology

end FamilyTopology

/-! ## 5. The sequence case `ofSeq` -/

namespace SeqGlue

universe u

variable {N : ℕ → Type u} (f : ∀ n, N n → N (n + 1))

/-- The composite `N m → N n` of the `f k`, `m ≤ k < n`. -/
def map {m n : ℕ} (h : m ≤ n) : N m → N n :=
  @Nat.leRecOn N m n h (fun {k} x => f k x)

theorem map_self (m : ℕ) (x : N m) : map f (le_refl m) x = x :=
  Nat.leRecOn_self x

theorem map_succ {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1) (x : N m) :
    map f h' x = f n (map f h x) :=
  Nat.leRecOn_succ h x

theorem map_succ_self (n : ℕ) (x : N n) : map f (Nat.le_succ n) x = f n x :=
  Nat.leRecOn_succ' x

theorem map_trans {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) (h : m ≤ k) (x : N m) :
    map f h x = map f h₂ (map f h₁ x) :=
  Nat.leRecOn_trans h₁ h₂ x

/-- Two points of `N m`, `N n` are identified when their images agree at some level `L`. -/
def Rel {m n : ℕ} (x : N m) (y : N n) : Prop :=
  ∃ L, ∃ (h₁ : m ≤ L) (h₂ : n ≤ L), map f h₁ x = map f h₂ y

variable {f}

theorem rel_refl {m : ℕ} (x : N m) : Rel f x x := ⟨m, le_rfl, le_rfl, rfl⟩

theorem Rel.symm {m n : ℕ} {x : N m} {y : N n} (h : Rel f x y) : Rel f y x := by
  obtain ⟨L, h₁, h₂, e⟩ := h
  exact ⟨L, h₂, h₁, e.symm⟩

variable [∀ n, TopologicalSpace (N n)]

theorem isOpenEmbedding_map (hf : ∀ n, IsOpenEmbedding (f n)) {m n : ℕ} (h : m ≤ n) :
    IsOpenEmbedding (map f h) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [show map f _ = (id : N m → N m) from funext (map_self f m)]
    exact IsOpenEmbedding.id
  | succ n hmn ih =>
    have : map f (hmn.trans (Nat.le_succ n)) = f n ∘ map f hmn := funext (map_succ f hmn _)
    rw [this]; exact (hf n).comp ih

theorem injective_map (hf : ∀ n, IsOpenEmbedding (f n)) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (map f h) :=
  (isOpenEmbedding_map hf h).injective

/-- The identification does not depend on the level. -/
theorem rel_iff (hf : ∀ n, IsOpenEmbedding (f n)) {m n L : ℕ} (h₁ : m ≤ L) (h₂ : n ≤ L)
    (x : N m) (y : N n) : Rel f x y ↔ map f h₁ x = map f h₂ y := by
  refine ⟨fun ⟨K, k₁, k₂, hK⟩ => ?_, fun h => ⟨L, h₁, h₂, h⟩⟩
  have hL : L ≤ max L K := le_max_left _ _
  have hK' : K ≤ max L K := le_max_right _ _
  apply injective_map hf hL
  rw [← map_trans f h₁ hL (h₁.trans hL), ← map_trans f h₂ hL (h₂.trans hL),
    map_trans f k₁ hK' (h₁.trans hL), map_trans f k₂ hK' (h₂.trans hL), hK]

theorem Rel.trans (hf : ∀ n, IsOpenEmbedding (f n)) {m n k : ℕ} {x : N m} {y : N n} {z : N k}
    (hxy : Rel f x y) (hyz : Rel f y z) : Rel f x z := by
  set L := max m (max n k)
  have hm : m ≤ L := le_max_left _ _
  have hn : n ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hk : k ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨L, hm, hk, ((rel_iff hf hm hn x y).1 hxy).trans ((rel_iff hf hn hk y z).1 hyz)⟩

theorem Rel.eq (hf : ∀ n, IsOpenEmbedding (f n)) {m n : ℕ} {x : N m} {y y' : N n}
    (h : Rel f x y) (h' : Rel f x y') : y = y' := by
  have hm : m ≤ max m n := le_max_left _ _
  have hn : n ≤ max m n := le_max_right _ _
  exact injective_map hf hn (((rel_iff hf hm hn x y).1 h).symm.trans ((rel_iff hf hm hn x y').1 h'))

/-- The part of `N m` glued to `N n`: the points with a partner in `N n`. -/
def U (hf : ∀ n, IsOpenEmbedding (f n)) (m n : ℕ) : TopologicalSpace.Opens (N m) :=
  ⟨{x | ∃ y : N n, Rel f x y}, by
    have hm : m ≤ max m n := le_max_left _ _
    have hn : n ≤ max m n := le_max_right _ _
    have : {x : N m | ∃ y : N n, Rel f x y} = map f hm ⁻¹' range (map f hn) := by
      ext x
      simp only [mem_setOf_eq, mem_preimage, mem_range, rel_iff hf hm hn, eq_comm]
    rw [this]
    exact (isOpenEmbedding_map hf hm).continuous.isOpen_preimage _
      (isOpenEmbedding_map hf hn).isOpen_range⟩

/-- The transition: the partner in `N n`. -/
def φ (hf : ∀ n, IsOpenEmbedding (f n)) (m n : ℕ) (x : U hf m n) : N n :=
  Classical.choose x.2

theorem rel_φ (hf : ∀ n, IsOpenEmbedding (f n)) {m n : ℕ} (x : U hf m n) :
    Rel f (x : N m) (φ hf m n x) :=
  Classical.choose_spec x.2

theorem φ_eq_of_rel (hf : ∀ n, IsOpenEmbedding (f n)) {m n : ℕ} (x : U hf m n) {y : N n}
    (h : Rel f (x : N m) y) : φ hf m n x = y :=
  (rel_φ hf x).eq hf h

/-- **The sequence case of a family gluing** (`ofSeq`): for open embeddings
`f n : N n → N (n + 1)`, the `FamilyGlueData ℕ N` identifying `x ∈ N m` with `y ∈ N n` when
their images agree far enough. For `m ≤ n`, `U m n = ⊤` and `φ m n` is the composite
(`ofSeq_U_of_le`, `ofSeq_φ_of_le`); for `m > n`, `U m n` is the range of the composite and
`φ m n` its inverse (`ofSeq_U_of_ge`, `map_ofSeq_φ_of_ge`). -/
def ofSeq (hf : ∀ n, IsOpenEmbedding (f n)) : Causal.CBG.FamilyGlueData ℕ N where
  U := U hf
  φ := φ hf
  continuous_φ m n := by
    have hm : m ≤ max m n := le_max_left _ _
    have hn : n ≤ max m n := le_max_right _ _
    rw [(isOpenEmbedding_map hf hn).isInducing.continuous_iff]
    have : map f hn ∘ φ hf m n = map f hm ∘ Subtype.val :=
      funext fun x => ((rel_iff hf hm hn _ _).1 (rel_φ hf x)).symm
    rw [this]
    exact (isOpenEmbedding_map hf hm).continuous.comp continuous_subtype_val
  φ_mem m n x := ⟨x, (rel_φ hf x).symm⟩
  U_self m := by
    ext x
    simp only [TopologicalSpace.Opens.coe_top, mem_univ, iff_true]
    exact (show ∃ y : N m, Rel f x y from ⟨x, rel_refl x⟩)
  φ_self m x := φ_eq_of_rel hf x (rel_refl _)
  cocycle i j k x h :=
    have hxz : Rel f (x : N i) (φ hf j k ⟨φ hf i j x, h⟩) :=
      (rel_φ hf x).trans hf (rel_φ hf ⟨φ hf i j x, h⟩)
    ⟨⟨_, hxz⟩, (φ_eq_of_rel hf (⟨x, ⟨_, hxz⟩⟩ : U hf i k) hxz).symm⟩

variable (hf : ∀ n, IsOpenEmbedding (f n))

/-- **The glued space lives in the universe of the `N n`** (`Type (max u 0) = Type u`): the
union of the sequence needs no shrinking. -/
def SeqGlued : Type u := (ofSeq hf).Glued

/-- For `m ≤ n`, the whole of `N m` is glued to `N n`. -/
theorem ofSeq_U_of_le {m n : ℕ} (h : m ≤ n) : (ofSeq hf).U m n = ⊤ := by
  ext x
  simp only [TopologicalSpace.Opens.coe_top, mem_univ, iff_true]
  exact (show ∃ y : N n, Rel f x y from ⟨map f h x, n, h, le_rfl, (map_self f n _).symm⟩)

/-- For `m ≤ n`, the transition is the composite. -/
theorem ofSeq_φ_of_le {m n : ℕ} (h : m ≤ n) (x : (ofSeq hf).U m n) :
    (ofSeq hf).φ m n x = map f h x :=
  φ_eq_of_rel hf x ⟨n, h, le_rfl, (map_self f n _).symm⟩

/-- For `n ≤ m`, the part of `N m` glued to `N n` is the range of the composite. -/
theorem ofSeq_U_of_ge {m n : ℕ} (h : n ≤ m) :
    ((ofSeq hf).U m n : Set (N m)) = range (map f h) := by
  ext x
  change (∃ y : N n, Rel f x y) ↔ _
  simp only [rel_iff hf le_rfl h, map_self, mem_range, eq_comm]

/-- For `n ≤ m`, the transition is the inverse of the composite. -/
theorem map_ofSeq_φ_of_ge {m n : ℕ} (h : n ≤ m) (x : (ofSeq hf).U m n) :
    map f h ((ofSeq hf).φ m n x) = x := by
  have := (rel_iff hf le_rfl h _ _).1 (rel_φ hf x)
  rw [map_self] at this
  exact this.symm

/-- **The square commutes**: `ι (n + 1) ∘ f n = ι n`. -/
theorem ofSeq_ι_succ_comp (n : ℕ) : (ofSeq hf).ι (n + 1) ∘ f n = (ofSeq hf).ι n := by
  funext x
  refine ((ofSeq hf).ι_eq_ι_iff.2 ⟨by rw [ofSeq_U_of_le hf (Nat.le_succ n)]; trivial, ?_⟩).symm
  rw [ofSeq_φ_of_le hf (Nat.le_succ n), map_succ_self]

/-- More generally `ι n ∘ map f h = ι m` for `m ≤ n`. -/
theorem ofSeq_ι_comp_map {m n : ℕ} (h : m ≤ n) : (ofSeq hf).ι n ∘ map f h = (ofSeq hf).ι m := by
  funext x
  refine ((ofSeq hf).ι_eq_ι_iff.2 ⟨by rw [ofSeq_U_of_le hf h]; trivial, ?_⟩).symm
  rw [ofSeq_φ_of_le hf h]

/-- The graph of a transition is the set of identified pairs, at any common level. -/
theorem ofSeq_graph {m n L : ℕ} (h₁ : m ≤ L) (h₂ : n ≤ L) :
    Causal.Gluing.graph (Subtype.val : (ofSeq hf).U m n → N m) ((ofSeq hf).φ m n) =
      {p : N m × N n | map f h₁ p.1 = map f h₂ p.2} := by
  ext ⟨x, y⟩
  simp only [Causal.Gluing.graph, mem_range, mem_setOf_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    exact (rel_iff hf h₁ h₂ _ _).1 (rel_φ hf w)
  · intro hxy
    have hr : Rel f x y := (rel_iff hf h₁ h₂ x y).2 hxy
    exact ⟨⟨x, y, hr⟩, rfl, φ_eq_of_rel hf ⟨x, y, hr⟩ hr⟩

/-- **The union of a sequence of Hausdorff spaces along open embeddings is Hausdorff**: every
transition graph is closed (lean-causal's `t2Space_iff_isClosed_graph`), as an equaliser of two
continuous maps into the Hausdorff `N (max m n)`. -/
theorem t2Space_ofSeq [∀ n, T2Space (N n)] : T2Space (ofSeq hf).Glued := by
  rw [(ofSeq hf).t2Space_iff_isClosed_graph]
  intro m n
  rw [ofSeq_graph hf (le_max_left m n) (le_max_right m n)]
  exact isClosed_eq ((isOpenEmbedding_map hf _).continuous.comp continuous_fst)
    ((isOpenEmbedding_map hf _).continuous.comp continuous_snd)

/-- **The union of a sequence of second-countable spaces is second countable.** -/
theorem secondCountableTopology_ofSeq [∀ n, SecondCountableTopology (N n)] :
    SecondCountableTopology (ofSeq hf).Glued :=
  (ofSeq hf).secondCountableTopology

/-! ### The structure on the union of a sequence -/

section SeqStructure

open SingularChartStructure

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : ∀ n, SingularChartStructure G X (N n)}

omit hf in
/-- The composites of embeddings of structures are embeddings of structures. -/
theorem isIsoEmbedding_map (hA : ∀ n, (A n).IsIsoEmbedding (A (n + 1)) (f n)) {m n : ℕ}
    (h : m ≤ n) : (A m).IsIsoEmbedding (A n) (map f h) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [show map f _ = (id : N m → N m) from funext (map_self f m)]
    exact isIsoEmbedding_id (A m)
  | succ n hmn ih =>
    have : map f (hmn.trans (Nat.le_succ n)) = f n ∘ map f hmn := funext (map_succ f hmn _)
    rw [this]; exact ih.comp (hA n)

omit hf in
/-- **The compatibility hypothesis holds for a sequence of embeddings of structures.** -/
theorem isFamilyIso_ofSeq (hA : ∀ n, (A n).IsIsoEmbedding (A (n + 1)) (f n)) :
    IsFamilyIso (ofSeq fun n => (hA n).isOpenEmbedding) A := by
  intro i j hne
  have hf : ∀ n, IsOpenEmbedding (f n) := fun n => (hA n).isOpenEmbedding
  have hi : i ≤ max i j := le_max_left _ _
  have hj : j ≤ max i j := le_max_right _ _
  have hcomm : map f hj ∘ (ofSeq hf).φ i j = map f hi ∘ Subtype.val :=
    funext fun x => ((rel_iff hf hi hj _ _).1 (rel_φ hf x)).symm
  have hbφ : ((A i).restrictOpens ((ofSeq hf).U i j)).IsIsoEmbedding (A (max i j))
      (map f hj ∘ (ofSeq hf).φ i j) := by
    rw [hcomm]
    exact ((A i).isIsoEmbedding_restrictOpens_val _).comp (isIsoEmbedding_map hA hi)
  exact (isIsoEmbedding_map hA hj).of_comp hbφ ((ofSeq hf).isOpenEmbedding_φ i j)

omit hf in
/-- **The structure on the union of an increasing sequence** `A 0 → A 1 → …` of embeddings of
singular `(G, X)`-structures: the family gluing on `ofSeq`. -/
def seqGlue (hA : ∀ n, (A n).IsIsoEmbedding (A (n + 1)) (f n)) :
    SingularChartStructure G X (ofSeq fun n => (hA n).isOpenEmbedding).Glued :=
  familyGlue A (isFamilyIso_ofSeq hA)

omit hf in
/-- **Each `N n` embeds in the union, and the embeddings commute with the `f n`.** -/
theorem isIsoEmbedding_seqGlue_ι (hA : ∀ n, (A n).IsIsoEmbedding (A (n + 1)) (f n)) (n : ℕ)
    [Nonempty (N n)] :
    (A n).IsIsoEmbedding (seqGlue hA) ((ofSeq fun n => (hA n).isOpenEmbedding).ι n) ∧
      (ofSeq fun n => (hA n).isOpenEmbedding).ι (n + 1) ∘ f n =
        (ofSeq fun n => (hA n).isOpenEmbedding).ι n :=
  ⟨isIsoEmbedding_familyGlue_ι _ n, ofSeq_ι_succ_comp _ n⟩

end SeqStructure

end SeqGlue

/-! ## 6. The instance in `ũAdS₃`: the opens `{θ < n}` -/

section AdS

open TopologicalSpace AdSCover SeqGlue

/-- `{θ < n}` in `ũAdS₃`. -/
def adsThetaLt (n : ℕ) : Opens (AdSCover 2) :=
  ⟨{z | z.angle < n}, isOpen_lt continuous_angle continuous_const⟩

theorem adsThetaLt_le (n : ℕ) : adsThetaLt n ≤ adsThetaLt (n + 1) := fun z (h : z.angle < n) =>
  show z.angle < ((n + 1 : ℕ) : ℝ) by push_cast; linarith

instance (n : ℕ) : Nonempty (adsThetaLt n) :=
  ⟨⟨mk (-1) 0, show (-1 : ℝ) < n by have := n.cast_nonneg (α := ℝ); linarith⟩⟩

/-- The structure `ũAdS₃` restricted to `{θ < n}`. -/
abbrev adsThetaLtStructure (n : ℕ) : SingularKStructure (-1) (adsThetaLt n) :=
  adsCoverStructure.restrictOpens (adsThetaLt n)

/-- The inclusions `{θ < n} ⊆ {θ < n + 1}` are isometric embeddings. -/
theorem adsThetaLt_isIsoEmbedding (n : ℕ) :
    (adsThetaLtStructure n).IsIsoEmbedding (adsThetaLtStructure (n + 1))
      (opensIncl (adsThetaLt_le n)) :=
  adsCoverStructure.isIsoEmbedding_opensIncl (adsThetaLt_le n)

/-- **The instance**: the union of `{θ < 0} ⊆ {θ < 1} ⊆ …` in `ũAdS₃`, as the family gluing of
the sequence of inclusions, with its singular `AdS` structure. -/
def adsSeqStructure : SingularKStructure (-1)
    (ofSeq fun n => (adsThetaLt_isIsoEmbedding n).isOpenEmbedding).Glued :=
  seqGlue adsThetaLt_isIsoEmbedding

/-- Every `{θ < n}` embeds isometrically in the union, compatibly with the inclusions. -/
theorem adsSeqStructure_isIsometricEmbedding (n : ℕ) :
    (adsThetaLtStructure n).IsIsometricEmbedding adsSeqStructure
        ((ofSeq fun n => (adsThetaLt_isIsoEmbedding n).isOpenEmbedding).ι n) ∧
      (ofSeq fun n => (adsThetaLt_isIsoEmbedding n).isOpenEmbedding).ι (n + 1) ∘
          opensIncl (adsThetaLt_le n) =
        (ofSeq fun n => (adsThetaLt_isIsoEmbedding n).isOpenEmbedding).ι n :=
  isIsoEmbedding_seqGlue_ι adsThetaLt_isIsoEmbedding n

/-- **The union is Hausdorff.** -/
theorem t2Space_adsSeq :
    T2Space (ofSeq fun n => (adsThetaLt_isIsoEmbedding n).isOpenEmbedding).Glued :=
  t2Space_ofSeq _

/-- **The union is second countable.** -/
theorem secondCountableTopology_adsSeq :
    SecondCountableTopology (ofSeq fun n => (adsThetaLt_isIsoEmbedding n).isOpenEmbedding).Glued :=
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  secondCountableTopology_ofSeq _

/-- **The union carries a particle structure** (`κ = −1`). -/
theorem adsSeqStructure_isParticleStructure : adsSeqStructure.IsParticleStructure :=
  SingularChartStructure.IsParticleStructure.familyGlue (isFamilyIso_ofSeq adsThetaLt_isIsoEmbedding) fun _ =>
    SingularChartStructure.IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure

end AdS

end GX
