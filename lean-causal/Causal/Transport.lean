import Causal.DeuxPushup
import Causal.GXSingular
import Causal.LocalPlainness
import Mathlib.Topology.Covering.Quotient

/-!
# Transport of a causality: atlases, quotients, `(G,X)`-manifolds, plainness

Target `T-abs-transport-of-causality` (layer 1: no model, no metric, no curve). The gluing theorem,
with the gluing field of every causality (DEC-167, DEC-308), gives a causality to every space made
of open pieces of causalities by local isomorphisms. No statement of a paper is marked here;
`Causal.GluingCausality` and `Causal.GXStructure` hold the formalizations of record of `ETT.tex`.
The corollary « Transport » of the lecture notes (`lectures/ett/01-causalities.tex`) is
`existsUnique_gluedCausality_localIsomorphism` (`Causal.GluingCausality`) for the coverings, and here
`existsUnique_causality_quotient` for the quotients, `existsUnique_causality_GX_atlas` and
`existsUnique_causality_GX_of_strongMorphism` for the `(G,X)`-manifolds.

## What is proved (no `sorry` in this file)

* **Atlases** (`existsUnique_causality_of_charts`). Charts `e i` of `M`, with values in spaces with
  causalities `D i`, whose sources cover `M`, and whose transitions are, near each point of an
  overlap, isomorphisms for the causalities: one and only one causality on `M` makes every chart an
  isomorphism. The other existence theorems of the file are corollaries. A disjoint union is the
  case where the charts are the inverses of the inclusions.
* **(1), general form** (`existsUnique_causality_of_isLocalHomeomorph`). `π : N → M` a surjective
  local homeomorphism, `C` a causality on `N`; any two points of a fibre are exchanged by an
  isomorphism `h` between open neighbourhoods with `π ∘ h = π`. Then `M` has one and only one
  causality for which `π` is a local isomorphism (`LocalIsomorphism`).
  - The condition on the fibres is **necessary** (`LocalIsomorphism.exists_deck`), hence the
    equivalence `exists_localIsomorphism_iff`.
  - The uniqueness holds for every surjective local isomorphism, without the condition
    (`LocalIsomorphism.eq_of_surjective`).
* **(1), quotient** (`existsUnique_causality_quotient`). `Γ` acts on `N` by isomorphisms of `C`,
  each point of `N` having an open neighbourhood `O` with `γ O ∩ O = ∅` for `γ ≠ 1`: the quotient
  has one and only one causality for which the projection is a local isomorphism.
  `existsUnique_causality_quotient_of_strongMorphism`: the same, `Γ` acting by strong morphisms.
* **(2)** (`existsUnique_causality_GX_of_strongMorphism`). A `(G,X)`-manifold, `G` acting on `X` by
  strong morphisms of the causality `D`: one and only one causality on `M` for which every chart of
  the maximal atlas is an isomorphism; `existsUnique_causality_GX_atlas`, the same over the charts
  of the given atlas. This is `Causal.existsUnique_gluedCausality_GX` **without**
  `D.CausallyArcConnected`.
* **(3)** `Causality.causallyPlain_of_forall_chartIso`, `Causality.pushUp_of_forall_chartIso`: if
  each point of a `T1` space has an open neighbourhood isomorphic to an open set of a space with a
  causally plain causality (the space depending on the point), then `M` is causally plain and has
  push-up.
  - `LocalIsomorphism.causallyPlain`, `LocalIsomorphism.pushUp`: the image of a causally plain `T1`
    space under a surjective local isomorphism is causally plain and has push-up (it is `T1`:
    `t1Space_of_isLocalHomeomorph`). It applies to the quotients of (1).
  - **`T1` cannot be dropped from the plainness**: `Causal.Transport.PlainNotLocal`, a `T0`
    space with five points.
  - `Causality.causallyPlain_of_forall_plainAround_of_pushUp`: with push-up assumed, plainness is
    local with no separation axiom. So `T1` serves push-up only, and plainness through it.
  - `Causality.pushUp_of_forall_chartIso_of_pushUp`, `LocalIsomorphism.pushUp_of_pushUp`: push-up
    from push-up of the pieces, with no plainness. Here too `T1` cannot be dropped: the vee,
    `Causal.veeCausality` (`Causal.PushUpOfMinimalLocal`).
* **Instances**: `Causal.Transport.Circle` (the timelike line by the integers, a time loop),
  `Causal.Model.Transport` (Minkowski space).

## Hypothesis checklist

| dispatched hypothesis | here |
|---|---|
| (1) `γ` a homeomorphism | ✓ `ContinuousConstSMul Γ N`; no topology on `Γ` |
| (1) `x ≤_U y ↔ γx ≤_{γU} γy`, same for `≪` | ✓ `hΓ`, `γU` being `smulOpens γ U` |
| (1) free and discontinuous | ✓ as dispatched, by open sets |
| (2) `X` causally arc-connected | removed |
| (3) points are closed | needed for the plainness too, not only for push-up |

## Separation

* (1) and (2) use none. The quotient of (1) may be non-Hausdorff, and nothing is said about it.
* (3) uses `T1` for both conclusions.

## SCOPE (disclosed)

* "Local isomorphism" is the library's `LocalIsomorphism`; "isomorphism of an open set of `M` onto
  an open set of `X`" is `ChartIso`. Both read all the open subsets of the piece.
* In (2) `G` acts by strong morphisms, in the form of the library's theorem: each `g` is then an
  isomorphism (`smul_rel_iff`).
* The file does not import `Causal.GluingCausality`, whose theorem on `(G,X)`-manifolds,
  `existsUnique_gluedCausality_GX`, is a corollary of (2).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v w v'

/-! ### Atlases whose transitions are local isomorphisms -/

section Atlas

variable {M : Type u} [TopologicalSpace M]

/-- Two causalities which agree near every point are equal. -/
theorem Causality.eq_of_agreeOn_nhds {C₁ C₂ : Causality M}
    (h : ∀ x : M, ∃ O : Opens M, x ∈ O ∧ AgreeOn C₁ C₂ O) : C₁ = C₂ := by
  choose O hxO hO using h
  obtain ⟨C₀, -, -, huniq⟩ := existsUnique_absolutelyMinimal_of_agree_locally (U := O)
    (C := fun _ => C₂) (fun x => ⟨x, hxO x⟩) (fun _ W _ => C₂.absolutelyMinimalOn W)
    fun i _ x hx => ⟨O i, hx.1, fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  rw [huniq C₁ hO C₁.absolutelyMinimal,
    huniq C₂ (fun _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩) C₂.absolutelyMinimal]

/-- Two charts, isomorphisms for `C₁` and `C₂`, whose transition is near `x` an isomorphism `ψ` of
the causalities of the models: `C₁` and `C₂` agree near `x`. -/
theorem ChartIso.exists_agreeOn {Y : Type v} {Y' : Type v'} [TopologicalSpace Y]
    [TopologicalSpace Y'] {D : Causality Y} {D' : Causality Y'} {C₁ C₂ : Causality M}
    {e₁ : OpenPartialHomeomorph M Y} {e₂ : OpenPartialHomeomorph M Y'} (h₁ : ChartIso C₁ D e₁)
    (h₂ : ChartIso C₂ D' e₂) {ψ : OpenPartialHomeomorph Y Y'} (hψ : ChartIso D D' ψ) {x : M}
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) (hxψ : e₁ x ∈ ψ.source)
    (heq : ∀ᶠ z in 𝓝 x, ψ (e₁ z) = e₂ z) : ∃ O : Opens M, x ∈ O ∧ AgreeOn C₁ C₂ O := by
  have hev : ∀ᶠ z in 𝓝 x, z ∈ e₁.source ∧ z ∈ e₂.source ∧ e₁ z ∈ ψ.source ∧ ψ (e₁ z) = e₂ z := by
    filter_upwards [e₁.open_source.mem_nhds hx₁, e₂.open_source.mem_nhds hx₂,
      (e₁.continuousAt hx₁).eventually (ψ.open_source.mem_nhds hxψ), heq] with z h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.mem_nhds_iff.1 hev
  exact ⟨⟨O, hOo⟩, hxO, h₁.agreeOn_of_localIso h₂ hψ (fun z hz => ⟨(hO hz).1, (hO hz).2.1⟩)
    fun z hz => (hO hz).2.2⟩

/-- **A causality from an atlas.** Let `(e i)` be charts of `M`, with values in spaces `X i` with
causalities `D i`, whose sources cover `M`; suppose that near each point of an overlap the
transition from `e i` to `e j` is an isomorphism for `D i` and `D j`. Then there is one and only one
causality on `M` for which every `e i` is an isomorphism. No separation axiom. -/
theorem existsUnique_causality_of_charts {ι : Type w} {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] (D : ∀ i, Causality (X i))
    (e : ∀ i, OpenPartialHomeomorph M (X i)) (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (htrans : ∀ i j, ∀ x ∈ (e i).source ∩ (e j).source, ∃ ψ : OpenPartialHomeomorph (X i) (X j),
      ChartIso (D i) (D j) ψ ∧ e i x ∈ ψ.source ∧ ∀ᶠ z in 𝓝 x, ψ (e i z) = e j z) :
    ∃! C : Causality M, ∀ i, ChartIso C (D i) (e i) := by
  have hiso : ∀ i, ChartIso ((D i).chartTransport (e i)) (D i) (e i) := fun i =>
    (D i).chartTransport_chartIso (e i)
  obtain ⟨C, hC, -, huniq⟩ := existsUnique_absolutelyMinimal_of_agree_locally
    (U := fun i => chartSource (e i)) (C := fun i => (D i).chartTransport (e i)) hcover
    (fun i W _ => Causality.absolutelyMinimalOn _ W) (fun i j x hx => by
      obtain ⟨ψ, hψ, hxψ, heq⟩ := htrans i j x hx
      exact (hiso i).exists_agreeOn (hiso j) hψ hx.1 hx.2 hxψ heq)
  exact ⟨C, fun i => (hiso i).congr (hC i), fun C' hC' =>
    huniq C' (fun i V hV x y => (hC' i).agree (hiso i) hV x y) C'.absolutelyMinimal⟩

end Atlas

/-! ### (1) The quotient by local isomorphisms -/

section LocalHomeomorph

variable {N : Type v} {M : Type u} [TopologicalSpace N] [TopologicalSpace M] {π : N → M}

/-- Sections `e₁`, `e₂` of a local homeomorphism and a map `h` over the identity which sends
`e₁ m` to `e₂ m`: `h ∘ e₁ = e₂` near `m`. -/
theorem eventuallyEq_section {e₁ e₂ : OpenPartialHomeomorph M N}
    (h₁ : ∀ z ∈ e₁.source, π (e₁ z) = z) (h₂ : ∀ z ∈ e₂.source, π (e₂ z) = z)
    {h : OpenPartialHomeomorph N N} (hh : ∀ z ∈ h.source, π (h z) = π z) {m : M}
    (hm₁ : m ∈ e₁.source) (hm₂ : m ∈ e₂.source) (hmh : e₁ m ∈ h.source) (hm : h (e₁ m) = e₂ m) :
    ∀ᶠ z in 𝓝 m, h (e₁ z) = e₂ z := by
  have hc₁ : ContinuousAt e₁ m := e₁.continuousAt hm₁
  have hc : ContinuousAt (fun z => h (e₁ z)) m := (h.continuousAt hmh).comp hc₁
  have ht : e₂.target ∈ 𝓝 (h (e₁ m)) := by
    rw [hm]; exact e₂.open_target.mem_nhds (e₂.map_source hm₂)
  filter_upwards [e₁.open_source.mem_nhds hm₁, hc₁.eventually (h.open_source.mem_nhds hmh),
    hc.eventually ht] with z hz₁ hzh hzt
  have hs := e₂.map_target hzt
  have e : e₂.symm (h (e₁ z)) = z := by
    rw [← h₂ _ hs, e₂.right_inv hzt, hh _ hzh, h₁ z hz₁]
  rw [← e₂.right_inv hzt, e]

/-- A local isomorphism has, at each point, a local section which is an isomorphism. -/
theorem LocalIsomorphism.exists_section {C : Causality N} {D : Causality M}
    (h : LocalIsomorphism C D π) (x : N) : ∃ e : OpenPartialHomeomorph M N, π x ∈ e.source ∧
      e (π x) = x ∧ (∀ z ∈ e.source, π (e z) = z) ∧ ChartIso D C e := by
  obtain ⟨f, hxf, hf⟩ := h.1 x
  obtain ⟨V, hxV, -, hV⟩ := h.2 x
  let g := f.restrOpen V V.isOpen
  have hg : ∀ z, g z = π z := fun z => by rw [hf]; rfl
  have hgs : g.source = f.source ∩ V := f.restrOpen_source V V.isOpen
  have hxg : x ∈ g.source := by rw [hgs]; exact ⟨hxf, hxV⟩
  have hsec : ∀ z ∈ g.symm.source, π (g.symm z) = z := fun z hz => by
    rw [← hg]; exact g.right_inv hz
  refine ⟨g.symm, by rw [← hg]; exact g.map_source hxg,
    by rw [← hg]; exact g.left_inv hxg, hsec, ?_⟩
  intro U hU y hy z hz
  have hW : chartImage g.symm U ≤ V := by
    intro p hp
    obtain ⟨q, hq, -, rfl, -⟩ := exists_of_mem_chartImage hp
    have := g.map_target hq
    rw [hgs] at this
    exact this.2
  have hUW : (U : Set M) = π '' (chartImage g.symm U) := by
    rw [coe_chartImage_of_le hU, image_image]
    ext q
    exact ⟨fun hq => ⟨q, hq, hsec q (hU hq)⟩, by
      rintro ⟨q', hq', rfl⟩; simpa only [hsec q' (hU hq')] using hq'⟩
  have := hV _ hW U hUW _ (mem_chartImage_of_mem (hU hy) hy) _ (mem_chartImage_of_mem (hU hz) hz)
  rw [hsec y (hU hy), hsec z (hU hz)] at this
  exact ⟨this.1.symm, this.2.symm⟩

/-- A local homeomorphism with, at each point, a local section which is an isomorphism is a local
isomorphism. -/
theorem localIsomorphism_of_sections {C : Causality N} {D : Causality M} (hπ : IsLocalHomeomorph π)
    (h : ∀ x, ∃ e : OpenPartialHomeomorph M N, π x ∈ e.source ∧ e (π x) = x ∧
      (∀ z ∈ e.source, π (e z) = z) ∧ ChartIso D C e) : LocalIsomorphism C D π := by
  refine ⟨hπ, fun x => ?_⟩
  obtain ⟨e, hx, hex, hsec, he⟩ := h x
  have hinv : ∀ y ∈ e.target, π y ∈ e.source ∧ e (π y) = y := fun y hy => by
    have hy' := hsec _ (e.map_target hy)
    rw [e.right_inv hy] at hy'
    rw [hy']
    exact ⟨e.map_target hy, e.right_inv hy⟩
  refine ⟨⟨e.target, e.open_target⟩, by simpa [hex] using e.map_source hx, fun y hy z hz hyz => ?_,
    fun V' hV' U hU y hy z hz => ?_⟩
  · rw [← (hinv y hy).2, ← (hinv z hz).2, hyz]
  · have hUs : U ≤ chartSource e := by
      intro p hp
      rw [← SetLike.mem_coe, hU] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact (hinv q (hV' hq)).1
    have himg : chartImage e U = V' := by
      apply SetLike.coe_injective
      rw [coe_chartImage_of_le hUs, hU, image_image]
      ext q
      exact ⟨by rintro ⟨q', hq', rfl⟩; simpa only [(hinv q' (hV' hq')).2] using hq',
        fun hq => ⟨q, hq, (hinv q (hV' hq)).2⟩⟩
    have hyU : π y ∈ U := by rw [← SetLike.mem_coe, hU]; exact mem_image_of_mem _ hy
    have hzU : π z ∈ U := by rw [← SetLike.mem_coe, hU]; exact mem_image_of_mem _ hz
    have := he U hUs _ hyU _ hzU
    rw [himg, (hinv y (hV' hy)).2, (hinv z (hV' hz)).2] at this
    exact ⟨this.1.symm, this.2.symm⟩

/-- **Uniqueness on the target**: along a surjective map, at most one causality of `M` makes `π` a
local isomorphism from `(N, C)`. -/
theorem LocalIsomorphism.eq_of_surjective {C : Causality N} {D₁ D₂ : Causality M}
    (h₁ : LocalIsomorphism C D₁ π) (h₂ : LocalIsomorphism C D₂ π) (hs : Function.Surjective π) :
    D₁ = D₂ := by
  refine Causality.eq_of_agreeOn_nhds fun m => ?_
  obtain ⟨x, rfl⟩ := hs m
  obtain ⟨e₁, hx₁, hex₁, hsec₁, he₁⟩ := h₁.exists_section x
  obtain ⟨e₂, hx₂, hex₂, hsec₂, he₂⟩ := h₂.exists_section x
  exact he₁.exists_agreeOn he₂ (chartIso_refl C) hx₁ hx₂ trivial
    (eventuallyEq_section hsec₁ hsec₂ (h := OpenPartialHomeomorph.refl N) (fun _ _ => rfl) hx₁ hx₂
      trivial (hex₁.trans hex₂.symm))

/-- **The condition on the fibres is necessary.** If `π` is a local isomorphism, any two points of a
fibre are exchanged by an isomorphism `h` between open neighbourhoods with `π ∘ h = π`. -/
theorem LocalIsomorphism.exists_deck {C : Causality N} {D : Causality M}
    (h : LocalIsomorphism C D π) {x x' : N} (hx : π x = π x') :
    ∃ g : OpenPartialHomeomorph N N, x ∈ g.source ∧ g x = x' ∧ (∀ z ∈ g.source, π (g z) = π z) ∧
      ChartIso C C g := by
  obtain ⟨e₁, hx₁, hex₁, hsec₁, he₁⟩ := h.exists_section x
  obtain ⟨e₂, hx₂, hex₂, hsec₂, he₂⟩ := h.exists_section x'
  have hxt : x ∈ e₁.target := by simpa [hex₁] using e₁.map_source hx₁
  have hsx : e₁.symm x = π x := by rw [← hex₁, e₁.left_inv hx₁, hex₁]
  have hsymm : ∀ z ∈ e₁.target, e₁.symm z = π z := fun z hz => by
    rw [← hsec₁ _ (e₁.map_target hz), e₁.right_inv hz]
  refine ⟨e₁.symm.trans e₂, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hxt, by rw [mem_preimage, hsx, hx]; exact hx₂⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsx, hx, hex₂]
  · intro z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsec₂ _ hz.2, hsymm z hz.1]
  · intro U hU y hy z hz
    have hU' : ∀ p ∈ U, p ∈ e₁.target ∧ e₁.symm p ∈ e₂.source := fun p hp => by
      have := hU hp
      rwa [mem_chartSource, OpenPartialHomeomorph.trans_source] at this
    -- the image `W` of `U` in `M`
    let W : Opens M := chartImage e₁.symm U
    have hW₁ : W ≤ chartSource e₁ := by
      intro p hp
      obtain ⟨q, hq, -, rfl, -⟩ := exists_of_mem_chartImage hp
      exact e₁.map_target hq
    have hWc : (W : Set M) = e₁.symm '' U := coe_chartImage_of_le fun p hp => (hU' p hp).1
    have hW₂ : W ≤ chartSource e₂ := by
      intro p hp
      rw [← SetLike.mem_coe, hWc] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact (hU' q hq).2
    have hi₁ : chartImage e₁ W = U := by
      apply SetLike.coe_injective
      rw [coe_chartImage_of_le hW₁, hWc, image_image]
      ext q
      exact ⟨by rintro ⟨q', hq', rfl⟩; simpa only [e₁.right_inv (hU' q' hq').1] using hq',
        fun hq => ⟨q, hq, e₁.right_inv (hU' q hq).1⟩⟩
    have hi₂ : chartImage e₂ W = chartImage (e₁.symm.trans e₂) U := by
      apply SetLike.coe_injective
      rw [coe_chartImage_of_le hW₂, hWc, image_image, coe_chartImage_of_le hU]
      rfl
    have hyW : e₁.symm y ∈ W := by rw [← SetLike.mem_coe, hWc]; exact mem_image_of_mem _ hy
    have hzW : e₁.symm z ∈ W := by rw [← SetLike.mem_coe, hWc]; exact mem_image_of_mem _ hz
    have a₁ := he₁ W hW₁ _ hyW _ hzW
    have a₂ := he₂ W hW₂ _ hyW _ hzW
    rw [hi₁, e₁.right_inv (hU' y hy).1, e₁.right_inv (hU' z hz).1] at a₁
    rw [hi₂] at a₂
    exact ⟨a₁.1.symm.trans a₂.1, a₁.2.symm.trans a₂.2⟩

/-- **(1), general form.** Let `π : N → M` be a surjective local homeomorphism and `C` a causality
on `N`. Suppose that for `π x = π x'` some isomorphism `h` of `C`, from an open neighbourhood of `x`
onto an open neighbourhood of `x'`, satisfies `h x = x'` and `π ∘ h = π`. Then `M` has one and only
one causality for which `π` is a local isomorphism. No separation axiom. -/
theorem existsUnique_causality_of_isLocalHomeomorph (C : Causality N) (hπ : IsLocalHomeomorph π)
    (hs : Function.Surjective π)
    (hdeck : ∀ x x' : N, π x = π x' → ∃ h : OpenPartialHomeomorph N N, x ∈ h.source ∧ h x = x' ∧
      (∀ z ∈ h.source, π (h z) = π z) ∧ ChartIso C C h) :
    ∃! D : Causality M, LocalIsomorphism C D π := by
  choose f hxf hf using hπ
  have hval : ∀ x z, f x z = π z := fun x z => by conv_rhs => rw [hf x]
  have hsec : ∀ x, ∀ z ∈ (f x).symm.source, π ((f x).symm z) = z := fun x z hz => by
    rw [← hval x]; exact (f x).right_inv hz
  obtain ⟨D, hD, -⟩ := existsUnique_causality_of_charts (fun _ : N => C) (fun x => (f x).symm)
    (fun m => by
      obtain ⟨x, rfl⟩ := hs m
      exact ⟨x, by rw [← hval x]; exact (f x).map_source (hxf x)⟩)
    fun i j m hm => by
      obtain ⟨h, hh, hhe, hhπ, hiso⟩ := hdeck _ _ ((hsec i m hm.1).trans (hsec j m hm.2).symm)
      exact ⟨h, hiso, hh, eventuallyEq_section (hsec i) (hsec j) hhπ hm.1 hm.2 hh hhe⟩
  have hDπ : LocalIsomorphism C D π := localIsomorphism_of_sections
    (fun x => ⟨f x, hxf x, hf x⟩) fun x => ⟨(f x).symm,
      by rw [← hval x]; exact (f x).map_source (hxf x),
      by rw [← hval x]; exact (f x).left_inv (hxf x), hsec x, hD x⟩
  exact ⟨D, hDπ, fun D' hD' => hD'.eq_of_surjective hDπ hs⟩

/-- For a surjective local homeomorphism, the condition on the fibres is **equivalent** to the
existence of a causality on `M` for which `π` is a local isomorphism. -/
theorem exists_localIsomorphism_iff (C : Causality N) (hπ : IsLocalHomeomorph π)
    (hs : Function.Surjective π) :
    (∃ D : Causality M, LocalIsomorphism C D π) ↔
      ∀ x x' : N, π x = π x' → ∃ h : OpenPartialHomeomorph N N, x ∈ h.source ∧ h x = x' ∧
        (∀ z ∈ h.source, π (h z) = π z) ∧ ChartIso C C h :=
  ⟨fun ⟨_, hD⟩ _ _ hx => hD.exists_deck hx,
    fun h => (existsUnique_causality_of_isLocalHomeomorph C hπ hs h).exists⟩

end LocalHomeomorph

section Quotient

variable {N : Type v} [TopologicalSpace N] {Γ : Type w} [Group Γ] [MulAction Γ N]
  [ContinuousConstSMul Γ N]

/-- An element of `Γ` which matches the relations of `U` with those of `γU`, for every `U`, is an
isomorphism, as a chart of `N` with values in `N`. -/
theorem chartIso_smul {C : Causality N} {γ : Γ} (hγ : ∀ (U : Opens N) (x y : N),
    (C.le U x y ↔ C.le (smulOpens γ U) (γ • x) (γ • y)) ∧
      (C.lt U x y ↔ C.lt (smulOpens γ U) (γ • x) (γ • y))) :
    ChartIso C C (Homeomorph.smul γ).toOpenPartialHomeomorph := by
  intro U hU x _ y _
  have : chartImage (Homeomorph.smul γ).toOpenPartialHomeomorph U = smulOpens γ U := by
    apply SetLike.coe_injective
    rw [coe_chartImage_of_le hU]
    rfl
  rw [this]
  exact hγ U x y

/-- The projection onto the quotient by a free and discontinuous action is a local
homeomorphism. -/
theorem isLocalHomeomorph_quotientMk
    (hdisc : ∀ x : N, ∃ O : Opens N, x ∈ O ∧ ∀ γ : Γ, γ ≠ 1 → Disjoint ((γ • ·) '' (O : Set N)) O) :
    IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel Γ N)) := by
  have hq : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ N)) Γ :=
    { isQuotientMap_quotient_mk' with
      continuous_const_smul := fun γ => continuous_const_smul γ
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun x => by
        obtain ⟨O, hxO, hO⟩ := hdisc x
        refine ⟨O, O.isOpen.mem_nhds hxO, fun γ hγ => ?_⟩
        by_contra hne
        exact Set.not_disjoint_iff_nonempty_inter.2 hγ (hO γ hne) }
  exact hq.isCoveringMap.isLocalHomeomorph

/-- **(1) The causality of a quotient.** Let `C` be a causality on `N` and `Γ` a group acting on `N`
by isomorphisms of `C`: homeomorphisms such that `x ≤_U y` iff `γx ≤_{γU} γy`, and the same for `≪`.
Suppose that each point of `N` has an open neighbourhood `O` with `γO ∩ O = ∅` for `γ ≠ 1`. Then the
quotient `N/Γ` has one and only one causality for which the projection is a local isomorphism. No
separation axiom, on `N` or on the quotient. -/
theorem existsUnique_causality_quotient (C : Causality N)
    (hΓ : ∀ (γ : Γ) (U : Opens N) (x y : N),
      (C.le U x y ↔ C.le (smulOpens γ U) (γ • x) (γ • y)) ∧
        (C.lt U x y ↔ C.lt (smulOpens γ U) (γ • x) (γ • y)))
    (hdisc : ∀ x : N, ∃ O : Opens N, x ∈ O ∧
      ∀ γ : Γ, γ ≠ 1 → Disjoint ((γ • ·) '' (O : Set N)) O) :
    ∃! D : Causality (MulAction.orbitRel.Quotient Γ N),
      LocalIsomorphism C D (Quotient.mk (MulAction.orbitRel Γ N)) := by
  refine existsUnique_causality_of_isLocalHomeomorph C (isLocalHomeomorph_quotientMk hdisc)
    Quotient.mk_surjective fun x x' hx => ?_
  obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hx.symm)
  exact ⟨(Homeomorph.smul γ).toOpenPartialHomeomorph, trivial, hγ,
    fun z _ => Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩), chartIso_smul (hΓ γ)⟩

/-- The same, `Γ` acting by strong morphisms of `C`. -/
theorem existsUnique_causality_quotient_of_strongMorphism (C : Causality N)
    (hΓ : ∀ γ : Γ, StrongMorphism C C fun p => γ • p)
    (hdisc : ∀ x : N, ∃ O : Opens N, x ∈ O ∧
      ∀ γ : Γ, γ ≠ 1 → Disjoint ((γ • ·) '' (O : Set N)) O) :
    ∃! D : Causality (MulAction.orbitRel.Quotient Γ N),
      LocalIsomorphism C D (Quotient.mk (MulAction.orbitRel Γ N)) :=
  existsUnique_causality_quotient C (fun γ U x y => ⟨(smul_rel_iff hΓ γ U x y).1.symm,
    (smul_rel_iff hΓ γ U x y).2.symm⟩) hdisc

end Quotient

/-! ### (2) `(G,X)`-manifolds -/

section GX

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]
  {G : Type w} [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- Charts of `M` with values in `X`, any two of them compatible for the groupoid of `G`, and whose
sources cover `M`: one and only one causality makes each of them an isomorphism. -/
theorem existsUnique_causality_of_mem_gxGroupoid (D : Causality X)
    (hG : ∀ g : G, StrongMorphism D D fun p => g • p) (A : Set (OpenPartialHomeomorph M X))
    (hcover : ∀ x : M, ∃ e ∈ A, x ∈ e.source)
    (hA : ∀ e ∈ A, ∀ e' ∈ A, e.symm.trans e' ∈ gxGroupoid G X) :
    ∃! C : Causality M, ∀ e ∈ A, ChartIso C D e := by
  have := existsUnique_causality_of_charts (fun _ : A => D) (fun e : A => e.1)
    (fun x => by obtain ⟨e, he, hx⟩ := hcover x; exact ⟨⟨e, he⟩, hx⟩) fun i j x hx => by
      obtain ⟨g, O, hxO, -, heq⟩ := exists_smul_eq_of_mem_gxGroupoid
        (hA i.1 i.2 j.1 j.2) hx.1 hx.2
      exact ⟨(Homeomorph.smul g).toOpenPartialHomeomorph, chartIso_smul fun U a b =>
        ⟨(smul_rel_iff hG g U a b).1.symm, (smul_rel_iff hG g U a b).2.symm⟩, trivial, by
          filter_upwards [O.isOpen.mem_nhds hxO] with z hz using (heq z hz).symm⟩
  simpa only [Subtype.forall] using this

variable [ChartedSpace X M] [HasGroupoid M (gxGroupoid G X)]

/-- **(2) The causality of a `(G,X)`-manifold.** Let `D` be a causality on `X`, `G` a group acting
on `X` by strong morphisms of `D`, and `M` a `(G,X)`-manifold. Then `M` has one and only one
causality for which every chart of the maximal atlas is an isomorphism. This is
`Causal.existsUnique_gluedCausality_GX` without the causal arc-connectedness of `X`. -/
theorem existsUnique_causality_GX_of_strongMorphism (D : Causality X)
    (hG : ∀ g : G, StrongMorphism D D fun p => g • p) :
    ∃! C : Causality M, ∀ e ∈ (gxGroupoid G X).maximalAtlas M, ChartIso C D e :=
  existsUnique_causality_of_mem_gxGroupoid D hG _
    (fun x => ⟨chartAt X x, (gxGroupoid G X).chart_mem_maximalAtlas x, mem_chart_source X x⟩)
    fun _ he _ he' => (gxGroupoid G X).compatible_of_mem_maximalAtlas he he'

/-- The same over the charts of the given atlas: existence is weaker, uniqueness stronger. -/
theorem existsUnique_causality_GX_atlas (D : Causality X)
    (hG : ∀ g : G, StrongMorphism D D fun p => g • p) :
    ∃! C : Causality M, ∀ e ∈ atlas X M, ChartIso C D e :=
  existsUnique_causality_of_mem_gxGroupoid D hG _
    (fun x => ⟨chartAt X x, chart_mem_atlas X x, mem_chart_source X x⟩)
    fun _ he _ he' => HasGroupoid.compatible (G := gxGroupoid G X) he he'

end GX

/-! ### (3) Causal plainness and push-up from the pieces -/

section Plain

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]

/-- Time reversal of a chart isomorphism (`Causal.ChartIso.dual` of `Causal.MeasureTransfer`, not
imported here). -/
private theorem ChartIso.dual_aux {C : Causality M} {D : Causality X} {e : OpenPartialHomeomorph M X}
    (h : ChartIso C D e) : ChartIso C.dual D.dual e :=
  fun U hU x hx y hy => h U hU y hy x hx

private theorem ChartIso.interior_Jplus_subset {C : Causality M} {D : Causality X}
    {e : OpenPartialHomeomorph M X} (h : ChartIso C D e) {U : Opens M} (hU : U ≤ chartSource e)
    (A : Set M) (hD : interior (D.Jplus (chartImage e U) (e '' (A ∩ U))) ⊆
      closure (D.Iplus (chartImage e U) (e '' (A ∩ U)))) :
    interior (C.Jplus U A) ⊆ closure (C.Iplus U A) := by
  intro y hy
  have hyU : y ∈ U := Precausality.Jplus_subset_carrier (interior_subset hy)
  have hsub : e '' interior (C.Jplus U A) ⊆ D.Jplus (chartImage e U) (e '' (A ∩ U)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, haz⟩ := interior_subset hz
    have haU := C.le_mem_left haz
    exact ⟨e a, mem_image_of_mem _ ⟨ha, haU⟩, ((h U hU a haU z (C.le_mem_right haz)).1).1 haz⟩
  have hopen : IsOpen (e '' interior (C.Jplus U A)) :=
    e.isOpen_image_of_subset_source isOpen_interior fun z hz =>
      hU (Precausality.Jplus_subset_carrier (interior_subset hz))
  have hey := hD (interior_maximal hsub hopen (mem_image_of_mem e hy))
  rw [mem_closure_iff] at hey ⊢
  intro O hO hyO
  obtain ⟨_, ⟨z, hz, rfl⟩, _, ⟨a, ⟨ha, haU⟩, rfl⟩, haz⟩ := hey (e '' (O ∩ U))
    (e.isOpen_image_of_subset_source (hO.inter U.isOpen) fun z hz => hU hz.2) ⟨y, ⟨hyO, hyU⟩, rfl⟩
  exact ⟨z, hz.1, a, ha, ((h U hU a haU z hz.2).2).2 haz⟩

/-- An open set isomorphic to a causally plain open set is causally plain. -/
theorem ChartIso.causallyPlainOn {C : Causality M} {D : Causality X}
    {e : OpenPartialHomeomorph M X} (h : ChartIso C D e) {W : Opens M} (hW : W ≤ chartSource e)
    (hD : D.CausallyPlainOn (chartImage e W)) : C.CausallyPlainOn W := fun _ hU A =>
  ⟨h.interior_Jplus_subset (hU.trans hW) A (hD _ (chartImage_mono hU) _).1,
    h.dual_aux.interior_Jplus_subset (hU.trans hW) A (hD _ (chartImage_mono hU) _).2⟩

/-- An open set isomorphic to an open set of a space with push-up has push-up. -/
theorem ChartIso.pushUpOn_chartSource {C : Causality M} {D : Causality X}
    {e : OpenPartialHomeomorph M X} (h : ChartIso C D e) (hD : D.PushUp) :
    C.PushUpOn (chartSource e) := fun U hU _ _ _ =>
  ⟨fun h₁ h₂ => (h U hU _ (C.lt_mem_left h₁) _ (C.le_mem_right h₂)).2.2
      ((Causality.pushUp_iff.1 hD _).1 ((h U hU _ (C.lt_mem_left h₁) _ (C.lt_mem_right h₁)).2.1 h₁)
        ((h U hU _ (C.le_mem_left h₂) _ (C.le_mem_right h₂)).1.1 h₂)),
    fun h₁ h₂ => (h U hU _ (C.le_mem_left h₁) _ (C.lt_mem_right h₂)).2.2
      ((Causality.pushUp_iff.1 hD _).2 ((h U hU _ (C.le_mem_left h₁) _ (C.le_mem_right h₁)).1.1 h₁)
        ((h U hU _ (C.lt_mem_left h₂) _ (C.lt_mem_right h₂)).2.1 h₂))⟩

namespace Causality

variable {C : Causality M}

/-- With push-up, causal plainness is local, **without separation axiom**: in
`causallyPlain_iff_forall_plainAround`, `T1` gives push-up and nothing else. -/
theorem causallyPlain_of_forall_plainAround_of_pushUp (hP : C.PushUp)
    (h : ∀ x, C.CausallyPlainAround x) : C.CausallyPlain := by
  have key : ∀ {C : Causality M}, C.PushUp → (∀ x, C.CausallyPlainAround x) → ∀ (U : Opens M)
      (A : Set M), interior (C.Jplus U A) ⊆ closure (C.Iplus U A) := by
    intro C hP h U A y hy
    obtain ⟨O, hyO, hO⟩ := h y
    have hsub : interior (C.Jplus U A) ∩ O ⊆ C.Jplus (U ⊓ O) (C.Jplus U A) := fun z hz =>
      ⟨z, interior_subset hz.1, C.le_refl
        ⟨Precausality.Jplus_subset_carrier (interior_subset hz.1), hz.2⟩⟩
    refine closure_mono ?_ ((hO (U ⊓ O) inf_le_right (C.Jplus U A)).1
      (interior_maximal hsub (isOpen_interior.inter O.isOpen) ⟨hy, hyO⟩))
    rintro z ⟨b, ⟨a, ha, hab⟩, hbz⟩
    exact ⟨a, ha, by simpa using (hP U a).2.1 ⟨b, by simpa using hab, C.lt_mono inf_le_left hbz⟩⟩
  have hP' : C.dual.PushUp := fun U x => ⟨(hP U x).1.symm, (hP U x).2.symm⟩
  intro U A
  exact ⟨key hP h U A, key hP' (fun x => dual_causallyPlainAround.2 (h x)) U A⟩

/-- `C` is causally plain around `x` as soon as an open neighbourhood of `x` is isomorphic to an
open set of a space with a causally plain causality. No separation axiom. -/
theorem causallyPlainAround_of_chartIso {D : Causality X} (hD : D.CausallyPlain)
    {e : OpenPartialHomeomorph M X} (he : ChartIso C D e) {x : M} (hx : x ∈ e.source) :
    C.CausallyPlainAround x :=
  ⟨chartSource e, hx, he.causallyPlainOn le_rfl (hD.causallyPlainOn _)⟩

/-- **(3), plainness.** On a `T1` space, if each point of `M` has an open neighbourhood isomorphic,
for the relations, to an open set of a space `X` with a causally plain causality `D` (`X` and `D`
depending on the point), then `M` is causally plain. `T1` cannot be dropped
(`Causal.Transport.PlainNotLocal`). -/
theorem causallyPlain_of_forall_chartIso [T1Space M]
    (h : ∀ x : M, ∃ (X : Type v) (_ : TopologicalSpace X) (D : Causality X)
      (e : OpenPartialHomeomorph M X), D.CausallyPlain ∧ x ∈ e.source ∧ ChartIso C D e) :
    C.CausallyPlain :=
  causallyPlain_iff_forall_plainAround.2 fun x => by
    obtain ⟨X, _, D, e, hD, hx, he⟩ := h x
    exact causallyPlainAround_of_chartIso hD he hx

/-- **(3), push-up.** Under the same hypotheses `M` has the push-up property. -/
theorem pushUp_of_forall_chartIso [T1Space M]
    (h : ∀ x : M, ∃ (X : Type v) (_ : TopologicalSpace X) (D : Causality X)
      (e : OpenPartialHomeomorph M X), D.CausallyPlain ∧ x ∈ e.source ∧ ChartIso C D e) :
    C.PushUp :=
  pushUp_of_causallyPlain_of_absolutelyMinimal C.absolutelyMinimal
    (causallyPlain_of_forall_chartIso h)

/-- **Push-up from push-up of the pieces**: on a `T1` space, if each point has an open neighbourhood
isomorphic to an open set of a space whose causality has push-up, `M` has push-up. -/
theorem pushUp_of_forall_chartIso_of_pushUp [T1Space M]
    (h : ∀ x : M, ∃ (X : Type v) (_ : TopologicalSpace X) (D : Causality X)
      (e : OpenPartialHomeomorph M X), D.PushUp ∧ x ∈ e.source ∧ ChartIso C D e) : C.PushUp :=
  AbsolutelyMinimal.pushUp_of_locallyPushUp C.absolutelyMinimal fun x => by
    obtain ⟨X, _, D, e, hD, hx, he⟩ := h x
    exact ⟨chartSource e, hx, he.pushUpOn_chartSource hD⟩

end Causality

/-- The image of a `T1` space by a surjective local homeomorphism is `T1`. -/
theorem t1Space_of_isLocalHomeomorph {N : Type v} [TopologicalSpace N] [T1Space N] {π : N → M}
    (hπ : IsLocalHomeomorph π) (hs : Function.Surjective π) : T1Space M := by
  refine ⟨fun m => isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun m' hm' => ?_)⟩
  obtain ⟨x, rfl⟩ := hs m'
  obtain ⟨f, hx, hf⟩ := hπ x
  have hval : ∀ z, f z = π z := fun z => by rw [hf]
  by_cases hm : ∃ y ∈ f.source, π y = m
  · obtain ⟨y, hy, rfl⟩ := hm
    have hxy : x ≠ y := fun h => hm' (by rw [h]; rfl)
    refine Filter.mem_of_superset ((f.isOpen_image_of_subset_source
      (f.open_source.inter isOpen_compl_singleton) inter_subset_left).mem_nhds
        ⟨x, ⟨hx, hxy⟩, hval x⟩) ?_
    rintro _ ⟨z, ⟨hz, hzy⟩, rfl⟩ h
    exact hzy (f.injOn hz hy ((h : f z = π y).trans (hval y).symm))
  · refine Filter.mem_of_superset (f.open_target.mem_nhds (by rw [← hval]; exact f.map_source hx))
      fun z hz h => hm ⟨f.symm z, f.map_target hz, ?_⟩
    rw [← hval, f.right_inv hz]
    exact h

/-- **Plainness descends**: the image of a causally plain `T1` space by a surjective local
isomorphism is causally plain. It applies to the quotients of (1). -/
theorem LocalIsomorphism.causallyPlain {N : Type v} [TopologicalSpace N] [T1Space N] {π : N → M}
    {C : Causality N} {D : Causality M} (h : LocalIsomorphism C D π)
    (hs : Function.Surjective π) (hC : C.CausallyPlain) : D.CausallyPlain := by
  have := t1Space_of_isLocalHomeomorph h.1 hs
  refine Causality.causallyPlain_of_forall_chartIso fun m => ?_
  obtain ⟨x, rfl⟩ := hs m
  obtain ⟨e, hx, -, -, he⟩ := h.exists_section x
  exact ⟨N, _, C, e, hC, hx, he⟩

/-- Push-up of the image, under the same hypotheses. -/
theorem LocalIsomorphism.pushUp {N : Type v} [TopologicalSpace N] [T1Space N] {π : N → M}
    {C : Causality N} {D : Causality M} (h : LocalIsomorphism C D π)
    (hs : Function.Surjective π) (hC : C.CausallyPlain) : D.PushUp := by
  have := t1Space_of_isLocalHomeomorph h.1 hs
  exact Causality.pushUp_of_causallyPlain_of_absolutelyMinimal D.absolutelyMinimal
    (h.causallyPlain hs hC)

/-- **Push-up descends**: the image of a `T1` space with push-up by a surjective local isomorphism
has push-up. -/
theorem LocalIsomorphism.pushUp_of_pushUp {N : Type v} [TopologicalSpace N] [T1Space N] {π : N → M}
    {C : Causality N} {D : Causality M} (h : LocalIsomorphism C D π)
    (hs : Function.Surjective π) (hC : C.PushUp) : D.PushUp := by
  have := t1Space_of_isLocalHomeomorph h.1 hs
  refine Causality.pushUp_of_forall_chartIso_of_pushUp fun m => ?_
  obtain ⟨x, rfl⟩ := hs m
  obtain ⟨e, hx, -, -, he⟩ := h.exists_section x
  exact ⟨N, _, C, e, hC, hx, he⟩

end Plain

end Causal
