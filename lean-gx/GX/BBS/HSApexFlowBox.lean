import GX.BBS.HSIsotropicApexOrient
import GX.BBS.HSLeafSink
import GX.BBS.HSRegions

/-!
# The flow box of the two isotropic foliations at a space-like point of degree `2` of a singular HS-surface

Research target `T-bbs-apex-flow-box` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 2), BBS
§ 5.2, `papers/bbs/legacy/labeled/colI_v1.tex` l.2026–2028. **No label is marked**: the sentence has no
label, and part of it is not treated (SCOPE (a), (b)). 0 `sorry`, standard axioms only.

> Future oriented isotropic directions defines two oriented line fields
> on the regular part of $T$, defining two oriented foliations. Since we assume that $\Sigma$ is causal, space-like singularities
> have degree $2$, and these foliations extend continuously on sigularities (but not differentially) as regular oriented foliations.
> (l.2026–2028)

## Main declarations

`A` is a singular HS-structure on `M`, `ε = ±1` the foliation, `x →⁺ y` is `A.IsoFutLeafRel ε x y`.
`A.IsoFutArcIn ε W y y'` is a future `ε`-arc (`IsoFutArc`) contained in `W`. `FutureEnd A ε p x` and
`PastEnd A ε p x` (`GX.BBS.HSLeafEndsRegular`): the future, resp. past, `ε`-half-leaf of `p` converges
to `x`.

* **The theorem** `apex_flowBox`: `x` with a link `C`, `C.pt ∈ dS²`, of degree `2`, and `V ∈ 𝓝 x`. An open
  `W`, `x ∈ W ⊆ V`, and `h : W ≃ₜ ]−1, 1[ × ]−1, 1[`, `h x = (0, 0)`, `W ∖ {x} ⊆ A.regDeSitter`, with
  (a), (b) the plaques are in the leaves, with their order; (c) the behaviour of the coordinates along
  the arcs inside `W`; (c′) the pairs joined by chains of arcs inside `W`, exactly; (d) for `M`
  Hausdorff, the future and past half-leaves, of both foliations, that end at `x`: those that contain a
  point of `W` on the plaque of `x`, before `x` for the future ones, after `x` for the past ones.
* **The same as a chart** `H` of `M`: the predicate `IsFlowBox A ε x H`, and `exists_isFlowBox`. Its
  consequences, for any such `H`: `IsFlowBox.chain` (a), `IsFlowBox.swap` (exchange of `ε` and `−ε`),
  `IsFlowBox.side_of_arc`, `IsFlowBox.of_chain`, `IsFlowBox.chain_iff` (c′), `IsFlowBox.futureEnd_iff`,
  `IsFlowBox.pastEnd_iff` (d), `IsFlowBox.ends_unique` (two future `ε`-half-leaves that end at `x` meet,
  and so do two past ones), `IsFlowBox.exists_axis`.
* **Passing beside `x`**: `IsFlowBox.pass_beside`, `IsFlowBox.futPathRel_beside`: from `(a, b)` to
  `(a′, b′)`, `a ≤ a′`, `b ≤ b′`, `a ≠ 0`, `b′ ≠ 0`, along `(−ε)` and then along `ε`: the first gives chains
  of arcs inside `W`, which avoid `x`, the second only a future causal path of `A`.
* **The model**: `exists_isFlowBox_susp`, at `p̄` in `𝔢(L)`; `IsFlowBox.of_isIso`, the transport by an
  HS-isomorphism; `chain_map`, `chain_of_interval`, tools on chains of arcs inside a set.
* **The types**: `degree_two_types`: a link at a point of `dS²` has degree `2` iff its type is
  `.spacelike true 2`, `.spacelike false 2` or `.trivialHolonomy 2`. The theorem is about all three.
* **Instances.** `flowBox_susp`: any circle of degree `2` at a point of `dS²`, every developing data, `p̄` in
  its suspension, both `ε`: every hypothesis holds, the box exists in every neighbourhood of `p̄`, which
  contains points whose future, resp. past, half-leaf ends at `p̄`. `flowBox_instance`: the same for a circle
  of each of the three types at `isoBasePt`.

## Proof

In `𝔢(L)` the pair of labels, read over a period, is a chart at `p̄`
(`GX.GammaLinkCircle.DevData.ApexChartData.exists_isOpenEmbedding`); each label has a real lift there,
monotone along the future arcs of one foliation (`…IsApexRadius.lift_le_of_isoFutArcIn`, used for `ε`
and for `−ε`) and constant along those of the other (`…periodLabel_eq_of_isoArcBelow`). The two lifts
are the coordinates. (a) follows from (c): near a regular point the arc of the leaf fills the plaque, by
the intermediate value theorem and the injectivity of `h`, and the plaque is connected. (d): the
half-plaque is a leaf ray that converges to `x` (`GX.LeafSink.IsLeafRay.futureEnd`); conversely a
convergent half-leaf is in `W` after some point, and there its coordinates are monotone with limit
`(0, 0)`.

## Hypothesis checklist

| roadmap (T-bbs-apex-flow-box) / l.2022–2028 | here |
|---|---|
| `x` with a link `C` at `p̄`, `C.pt ∈ dS²`, `C.linkType.degree = 2` | ✓ carried |
| `ε² = 1`, every `V ∈ 𝓝 x` | ✓ |
| `y, y′ ∈ W ∖ {x}`, `a ≤ a′`, `b ≠ 0` or `a a′ > 0` in (a) | ✓; (c′) shows that the condition is the exact one for chains of arcs inside `W` |
| (c) for the arcs inside `W` | ✓, and for their chains |
| « `M` Hausdorff » for the corollaries | ✓ only for (d); « a future half-leaf that ends at `x` contains such a point » does not use it (`IsFlowBox.exists_of_futureEnd`) |
| « `y` with `h y = (a, 0)` has `FutureEnd` if `a < 0` and `PastEnd` if `a > 0`, and only the half-leaves that contain such a point end at `x` » | ✓ (d), as equivalences, and for `−ε` too |
| `Σ` closed, connected, positive, causal (l.1862, l.2022–2024) | ⚠ weakened: not used; the degree `2`, which the paper gets from causality (l.2027–2028), is a hypothesis |

## SCOPE (disclosed)

* **(a) The leaves are those of the regular part** (OQ-139 (a), as taken by DEC-231): the relations
  `IsoFutLeafRel`, `IsoFutArcIn`, `FutureEnd`, `PastEnd` are about curves in `A.regDeSitter`, and a leaf
  stops at `x`. The paper continues it through `x` (l.2027–2028). Here the continued foliations appear only
  as the plaques `{b = const}` and `{a = const}` of `h`, those through `x` included; no extended leaf
  relation is defined, and no statement is made about a leaf continued through `x` (both are in
  `GX.BBS.HSLeafExtended`).
* **(b) « but not differentially »** (l.2028) is not treated.
* **(c) Outside `W`.** (c′) is about chains of arcs inside `W`. Two points of `W` can a priori be on one
  leaf by a path that leaves `W`; nothing is said about that, in particular not for `(a, 0)` and
  `(a′, 0)` with `a < 0 < a′`. Nor is anything said about a half-leaf that has `x` in its closure without
  ending at `x`, for instance one that comes back to `W` on plaques `b ≠ 0` that tend to `b = 0`.
* **(d) Trivial holonomy.** `A.sing` may contain points whose link has trivial holonomy. Those of type
  `.trivialHolonomy 2` over `dS²` satisfy the hypotheses and are covered; the paper's space-like
  singularities of degree `2` (l.893–915) are the two other types.
* **(e) Links.** The link is read at `p̄` (`GX.SingularHSStructure.IsApexLink`); a point `−p̄` is covered
  by its own link, `C.antipode`. Degrees other than `2` are not treated.
* **(f) Signs.** The statement is the same for the two signs of the singularity: positivity, in either
  convention, does not enter.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSIsotropicApexOrient`, `GX.BBS.HSLeafSink` and `GX.BBS.HSRegions`; lean-causal only through them
(DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSink GX.SingularHSStructure

namespace GX

namespace ApexFlowBox

/-! ## 1. Chains of future arcs inside a set -/

section Chains

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M}
  {B : SingularHSStructure N} {ε : ℝ} {S : Set M} {x y z : M}

/-- A chain of future `ε`-arcs inside `S` is a chain for the oriented leaf relation. -/
theorem isoFutLeafRel_of_chain (h : Relation.TransGen (A.IsoFutArcIn ε S) x y) :
    A.IsoFutLeafRel ε x y :=
  Relation.TransGen.mono (fun _ _ h => h.isoFutArc) h

/-- The points of a future `ε`-arc inside `S`: each is joined to the two ends by the two pieces of
the arc, which are inside `S`. -/
theorem isoFutArcIn_split (hε : ε ^ 2 = 1) {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas)
    {c : ℝ → M} {a b : ℝ} (hd : e (c a) ∈ HS.piece 2 .deSitter) (hc : ContinuousOn c (Icc a b))
    (hl : ∀ t ∈ Icc a b, c t ∈ e.source ∧ e (c t) ∈ isoLeaf ε (e (c a)))
    (hDS : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' → DSLe (e (c t)) (e (c t')))
    (hS : MapsTo c (Icc a b) S) {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) (htt : t ≤ t') :
    A.IsoFutArcIn ε S (c t) (c t') := by
  have hsub : Icc t t' ⊆ Icc a b := Icc_subset_Icc ht.1 ht'.2
  refine ⟨e, he, isoLeaf_subset_deSitter hε hd (hl t ht).2, c, t, t', htt, hc.mono hsub, rfl, rfl,
    fun u hu => ⟨(hl u (hsub hu)).1, ?_⟩, fun u hu v hv => hDS u (hsub hu) v (hsub hv),
    hS.mono_left hsub⟩
  rw [isoLeaf_eq_of_mem hε hd (hl t ht).2]
  exact (hl u (hsub hu)).2

/-- A chain of future arcs all of whose intermediate points (for the oriented leaf relation) are in
`S` is a chain of future arcs inside `S`. -/
theorem chain_of_interval (hε : ε ^ 2 = 1) (h : A.IsoFutLeafRel ε x y)
    (hS : ∀ w, A.IsoFutLeafRel ε x w → A.IsoFutLeafRel ε w y → w ∈ S) :
    Relation.TransGen (A.IsoFutArcIn ε S) x y := by
  have step : ∀ {x u y : M}, A.IsoFutArc ε x u → (u = y ∨ A.IsoFutLeafRel ε u y) →
      (∀ w, A.IsoFutLeafRel ε x w → A.IsoFutLeafRel ε w y → w ∈ S) → A.IsoFutArcIn ε S x u := by
    intro x u y hxu huy hS
    obtain ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, hl, hDS⟩ := hxu
    refine ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, hl, hDS, fun t ht => ?_⟩
    have h1 := (isoFutArcIn_split hε he hd hc hl hDS (mapsTo_univ _ _) ⟨le_rfl, hab⟩ ht
      ht.1).isoFutArc
    have h2 := (isoFutArcIn_split hε he hd hc hl hDS (mapsTo_univ _ _) ht ⟨hab, le_rfl⟩
      ht.2).isoFutArc
    refine hS _ (.single h1) ?_
    rcases huy with rfl | h
    · exact .single h2
    · exact .head h2 h
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact .single (step h (Or.inl rfl) hS)
  | head h h' ih => exact .head (step h (Or.inr h') hS) (ih fun w h1 h2 => hS w (.head h h1) h2)

/-- **An HS-isomorphism carries a future arc inside `S ⊆ φ.source` to a chain of future arcs inside
any set that contains the image of `S`.** -/
theorem chain_map {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso B φ) (hε : ε ^ 2 = 1)
    {S' : Set N} (hS : S ⊆ φ.source) (hS' : MapsTo φ S S') (h : A.IsoFutArcIn ε S x y) :
    Relation.TransGen (B.IsoFutArcIn ε S') (φ x) (φ y) := by
  obtain ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, hl, hle, hcS⟩ := h
  refine rel_of_local_Icc (R := Relation.TransGen (B.IsoFutArcIn ε S')) (f := fun t => φ (c t))
    (fun h₁ h₂ => h₁.trans h₂) hab (fun t₀ ht₀ => ?_)
  set z := c t₀ with hz_def
  have hzφ : z ∈ φ.source := hS (hcS ht₀)
  have hz := hl t₀ ht₀
  have hzd : e z ∈ HS.piece 2 .deSitter := isoLeaf_subset_deSitter hε hd hz.2
  have hzA : z ∉ A.sing := ((A.mem_regDeSitter_iff).1 ⟨e, he, hz.1, hzd⟩).1
  have hzB : φ z ∉ B.sing := by rw [hφ.1 z hzφ]; exact hzA
  obtain ⟨e', he', hze'⟩ := B.exists_chart hzB
  obtain ⟨g, hg⟩ := hφ.2 z hzφ hzA e he hz.1 e' he' hze'
  have hW : ∀ᶠ y in 𝓝 z, φ y ∈ e'.source ∧ e' (φ y) = g • e y :=
    ((φ.continuousAt hzφ).eventually (e'.open_source.mem_nhds hze')).and hg
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc t₀ ht₀) hW)
  refine ⟨δ, hδ, fun u hu v hv hut hvt huv => ?_⟩
  have hIv : ∀ w ∈ Icc u v, w ∈ Icc a b ∧ φ (c w) ∈ e'.source ∧ e' (φ (c w)) = g • e (c w) := by
    intro w hw
    have hwI : w ∈ Icc a b := ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩
    refine ⟨hwI, hball ⟨?_, hwI⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.2 ⟨by linarith [(abs_lt.1 hut).1, hw.1], by linarith [(abs_lt.1 hvt).2, hw.2]⟩
  have hgd : g • e (c a) ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff g).2 hd
  have hleaf : ∀ w ∈ Icc u v, e' (φ (c w)) ∈ isoLeaf ε (g • e (c a)) := fun w hw => by
    rw [(hIv w hw).2.2, ← smul_isoLeaf hε g hd]
    exact mem_image_of_mem _ (hl w (hIv w hw).1).2
  have hul := hleaf u ⟨le_rfl, huv⟩
  refine .single ⟨e', he', isoLeaf_subset_deSitter hε hgd hul, φ ∘ c, u, v, huv, ?_, rfl, rfl,
    fun w hw => ⟨(hIv w hw).2.1, ?_⟩, fun w hw w' hw' hww => ?_,
    fun w hw => hS' (hcS (hIv w hw).1)⟩
  · exact φ.continuousOn.comp (hc.mono fun w hw => (hIv w hw).1)
      fun w hw => hS (hcS (hIv w hw).1)
  · simp only [Function.comp_apply]
    rw [isoLeaf_eq_of_mem hε hgd hul]
    exact hleaf w hw
  · simp only [Function.comp_apply]
    rw [(hIv w hw).2.2, (hIv w' hw').2.2, dsLe_smul_iff]
    exact hle w (hIv w hw).1 w' (hIv w' hw').1 hww

end Chains

/-! ## 2. Flow boxes -/

section Box

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M}
  {B : SingularHSStructure N} {ε : ℝ} {x y y' : M} {H : OpenPartialHomeomorph M (ℝ × ℝ)}

/-- **A flow box of the two isotropic foliations at a point `x` outside `A.regDeSitter`**: a chart `H`
of `M` at `x`, from its source onto `]−1, 1[ × ]−1, 1[`, `H x = (0, 0)`, whose source has only
regular de Sitter points besides `x`, such that along a future `ε`-arc inside the source the second
coordinate is constant and the first does not decrease, and along a future `(−ε)`-arc inside the
source the first is constant and the second does not decrease. (Not to be confused with
`GX.LeafNotTrapped.exists_flowBox`, which is about a regular de Sitter point and gives a map along the
leaves to a transversal, not a chart.) -/
structure IsFlowBox (A : SingularHSStructure M) (ε : ℝ) (x : M)
    (H : OpenPartialHomeomorph M (ℝ × ℝ)) : Prop where
  target_eq : H.target = Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  mem : x ∈ H.source
  center : H x = (0, 0)
  reg : ∀ y ∈ H.source, y ≠ x → y ∈ A.regDeSitter
  notReg : x ∉ A.regDeSitter
  arc : ∀ y y', A.IsoFutArcIn ε H.source y y' → (H y').2 = (H y).2 ∧ (H y).1 ≤ (H y').1
  arc_neg : ∀ y y', A.IsoFutArcIn (-ε) H.source y y' → (H y').1 = (H y).1 ∧ (H y).2 ≤ (H y').2

theorem IsFlowBox.mem_target (h : IsFlowBox A ε x H) {a b : ℝ} :
    (a, b) ∈ H.target ↔ (-1 < a ∧ a < 1) ∧ -1 < b ∧ b < 1 := by
  rw [h.target_eq]; exact Iff.rfl

theorem IsFlowBox.eq_center (h : IsFlowBox A ε x H) (hy : y ∈ H.source) (h1 : (H y).1 = 0)
    (h2 : (H y).2 = 0) : y = x :=
  H.injOn hy h.mem ((Prod.ext h1 h2).trans h.center.symm)

/-- **The two foliations play the same role**: the box with its two coordinates exchanged is a flow
box for `−ε`. -/
theorem IsFlowBox.swap (h : IsFlowBox A ε x H) :
    IsFlowBox A (-ε) x (H.transHomeomorph (Homeomorph.prodComm ℝ ℝ)) where
  target_eq := by
    ext ⟨a, b⟩
    show (b, a) ∈ H.target ↔ _
    rw [h.mem_target]
    exact and_comm
  mem := h.mem
  center := by
    show Prod.swap (H x) = _
    rw [h.center]; rfl
  reg := h.reg
  notReg := h.notReg
  arc := h.arc_neg
  arc_neg := by rw [neg_neg]; exact h.arc

/-- **The `ε`-leaf near a regular point of the box is the horizontal plaque**, read in one chart, in
the increasing order. -/
theorem IsFlowBox.exists_local (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1) (hy : y ∈ H.source)
    (hyx : y ≠ x) : ∃ e ∈ A.atlas, y ∈ e.source ∧ e y ∈ HS.piece 2 .deSitter ∧ ∃ η > 0,
      (∀ s, |s - (H y).1| < η → H.symm (s, (H y).2) ∈ e.source ∧
        e (H.symm (s, (H y).2)) ∈ isoLeaf ε (e y)) ∧
      ∀ s s', |s - (H y).1| < η → |s' - (H y).1| < η → s ≤ s' →
        DSLe (e (H.symm (s, (H y).2))) (e (H.symm (s', (H y).2))) ∧
          A.IsoFutArcIn ε H.source (H.symm (s, (H y).2)) (H.symm (s', (H y).2)) := by
  obtain ⟨e, he, hye, hd⟩ := h.reg y hy hyx
  refine ⟨e, he, hye, hd, ?_⟩
  set g : ℝ → M := fun t => e.symm (isoCurve ε (e y) t) with hg
  have hcur := continuous_isoCurve hε hd (ε := ε)
  have hT0 : isoCurve ε (e y) 0 ∈ e.target := by rw [isoCurve_zero]; exact e.map_source hye
  have hg0 : g 0 = y := by simp only [g, isoCurve_zero, e.left_inv hye]
  have hgc : ContinuousAt g 0 :=
    ContinuousAt.comp (g := e.symm) (e.continuousAt_symm hT0) hcur.continuousAt
  have ev1 : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve ε (e y) s ∈ e.target :=
    hcur.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hT0)
  have ev2 : ∀ᶠ s in 𝓝 (0 : ℝ), g s ∈ H.source :=
    hgc.preimage_mem_nhds (by rw [hg0]; exact H.open_source.mem_nhds hy)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  set r := r₀ / 2
  have hr : 0 < r := by simp only [r]; linarith
  have hin : ∀ t ∈ Icc (-r) r, isoCurve ε (e y) t ∈ e.target ∧ g t ∈ H.source := fun t ht =>
    hball (by rw [Real.dist_eq, sub_zero, abs_lt]; simp only [r] at ht hr; constructor <;>
      linarith [ht.1, ht.2])
  have hrr : -r ≤ r := by linarith
  have h0I : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have harc : ∀ t ∈ Icc (-r) r, ∀ t' ∈ Icc (-r) r, t ≤ t' →
      A.IsoFutArcIn ε H.source (g t) (g t') := fun t ht t' ht' htt =>
    isoFutArcIn_isoCurve hε he hd htt
      (fun s hs => (hin s ⟨ht.1.trans hs.1, hs.2.trans ht'.2⟩).1)
      fun s hs => (hin s ⟨ht.1.trans hs.1, hs.2.trans ht'.2⟩).2
  have hb : ∀ t ∈ Icc (-r) r, (H (g t)).2 = (H y).2 := fun t ht => by
    rcases le_total 0 t with h0 | h0
    · rw [(h.arc _ _ (harc 0 h0I t ht h0)).1, hg0]
    · rw [← (h.arc _ _ (harc t ht 0 h0I h0)).1, hg0]
  set α : ℝ → ℝ := fun t => (H (g t)).1 with hα
  have hgr : ContinuousOn g (Icc (-r) r) :=
    e.continuousOn_symm.comp hcur.continuousOn fun t ht => (hin t ht).1
  have hαc : ContinuousOn α (Icc (-r) r) :=
    continuous_fst.comp_continuousOn (H.continuousOn.comp hgr fun t ht => (hin t ht).2)
  have hαinj : InjOn α (Icc (-r) r) := fun t ht t' ht' htt => by
    have h1 : H (g t) = H (g t') := Prod.ext htt ((hb t ht).trans (hb t' ht').symm)
    have h2 := H.injOn (hin t ht).2 (hin t' ht').2 h1
    exact isoCurve_injective hε hd (e.symm.injOn (hin t ht).1 (hin t' ht').1 h2)
  have hαm : StrictMonoOn α (Icc (-r) r) := fun t ht t' ht' htt =>
    lt_of_le_of_ne (h.arc _ _ (harc t ht t' ht' htt.le)).2 fun he => htt.ne (hαinj ht ht' he)
  have hα0 : α 0 = (H y).1 := by simp only [α, hg0]
  have h1 : α (-r) < (H y).1 := hα0 ▸ hαm ⟨le_rfl, hrr⟩ h0I (by linarith)
  have h2 : (H y).1 < α r := hα0 ▸ hαm h0I ⟨hrr, le_rfl⟩ hr
  have hpar : ∀ s, |s - (H y).1| < min ((H y).1 - α (-r)) (α r - (H y).1) →
      ∃ t ∈ Icc (-r) r, α t = s ∧ H.symm (s, (H y).2) = g t := fun s hs => by
    obtain ⟨h3, h4⟩ := abs_lt.1 hs
    have h5 := min_le_left ((H y).1 - α (-r)) (α r - (H y).1)
    have h6 := min_le_right ((H y).1 - α (-r)) (α r - (H y).1)
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hrr hαc
      (show s ∈ Icc (α (-r)) (α r) from ⟨by linarith, by linarith⟩)
    refine ⟨t, ht, hts, ?_⟩
    have : ((s, (H y).2) : ℝ × ℝ) = H (g t) := Prod.ext hts.symm (hb t ht).symm
    rw [this, H.left_inv (hin t ht).2]
  refine ⟨_, lt_min (sub_pos.2 h1) (sub_pos.2 h2), fun s hs => ?_, fun s s' hs hs' hss => ?_⟩
  · obtain ⟨t, ht, -, he'⟩ := hpar s hs
    rw [he']
    refine ⟨e.map_target (hin t ht).1, ?_⟩
    rw [e.right_inv (hin t ht).1]; exact isoCurve_mem_isoLeaf ε _ t
  · obtain ⟨t, ht, rfl, he'⟩ := hpar s hs
    obtain ⟨t', ht', rfl, he''⟩ := hpar s' hs'
    have htt := (hαm.le_iff_le ht ht').1 hss
    rw [he', he'']
    refine ⟨?_, harc t ht t' ht' htt⟩
    rw [e.right_inv (hin t ht).1, e.right_inv (hin t' ht').1]
    exact (dsLe_isoCurve_iff hε hd).2 htt

/-- **(a) Along a horizontal plaque**, on one side of `x` if the plaque is the one of `x`, the points
are joined by chains of future `ε`-arcs inside the box, from the left to the right. -/
theorem IsFlowBox.chain (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1) (hy : y ∈ H.source)
    (hy' : y' ∈ H.source) (hb : (H y').2 = (H y).2) (ha : (H y).1 ≤ (H y').1)
    (h0 : (H y).2 ≠ 0 ∨ 0 < (H y).1 * (H y').1) :
    Relation.TransGen (A.IsoFutArcIn ε H.source) y y' := by
  have hT := h.mem_target.1 (H.map_source hy)
  have hT' := h.mem_target.1 (H.map_source hy')
  have key := rel_of_local_Icc (R := Relation.TransGen (A.IsoFutArcIn ε H.source))
    (f := fun s => H.symm (s, (H y).2)) (fun h₁ h₂ => h₁.trans h₂) ha (fun t ht => ?_)
  · have e1 : H.symm ((H y).1, (H y).2) = y := H.left_inv hy
    have e2 : H.symm ((H y').1, (H y).2) = y' := by rw [← hb]; exact H.left_inv hy'
    simp only [e1, e2] at key
    exact key
  · have htT : (t, (H y).2) ∈ H.target :=
      h.mem_target.2 ⟨⟨hT.1.1.trans_le ht.1, ht.2.trans_lt hT'.1.2⟩, hT.2⟩
    have hHt := H.right_inv htT
    have hne : H.symm (t, (H y).2) ≠ x := fun he => by
      rw [he, h.center] at hHt
      have h1 : t = 0 := (congrArg Prod.fst hHt).symm
      have h2 : (H y).2 = 0 := (congrArg Prod.snd hHt).symm
      rw [h1] at ht
      rcases h0 with h0 | h0
      · exact h0 h2
      · nlinarith [ht.1, ht.2, mul_nonneg (neg_nonneg.2 ht.1) ht.2]
    obtain ⟨e, -, -, -, η, hη, -, hloc⟩ := h.exists_local hε (H.map_target htT) hne
    rw [hHt] at hloc
    exact ⟨η, hη, fun u _ v _ hu hv huv => .single (hloc u v hu hv huv).2⟩

/-- **(c) with the plaque of `x`**: a future `ε`-arc inside the box does not pass from one side of
`x` to the other. -/
theorem IsFlowBox.side_of_arc (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1)
    (hyy : A.IsoFutArcIn ε H.source y y') : (H y).2 ≠ 0 ∨ 0 < (H y).1 * (H y').1 := by
  by_contra hcon
  obtain ⟨h0, h1⟩ := not_or.1 hcon
  rw [not_not] at h0
  rw [not_lt] at h1
  obtain ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, hl, hDS, hS⟩ := hyy
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hsnd : ∀ t ∈ Icc a b, (H (c t)).2 = 0 := fun t ht =>
    (h.arc _ _ (isoFutArcIn_split hε he hd hc hl hDS hS haI ht ht.1)).1.trans h0
  have hne : ∀ t ∈ Icc a b, (H (c t)).1 ≠ 0 := fun t ht h2 => h.notReg <| by
    rw [← h.eq_center (hS ht) h2 (hsnd t ht)]
    exact ⟨e, he, (hl t ht).1, isoLeaf_subset_deSitter hε hd (hl t ht).2⟩
  have hle := (h.arc _ _ (isoFutArcIn_split hε he hd hc hl hDS hS haI hbI hab)).2
  have hcont : ContinuousOn (fun t => (H (c t)).1) (Icc a b) :=
    continuous_fst.comp_continuousOn (H.continuousOn.comp hc hS)
  have h2 : (H (c a)).1 ≤ 0 := by
    by_contra h3
    rw [not_le] at h3
    nlinarith [mul_pos h3 (h3.trans_le hle)]
  have h3 : 0 ≤ (H (c b)).1 := by
    by_contra h3
    rw [not_le] at h3
    nlinarith [mul_pos_of_neg_of_neg (hle.trans_lt h3) h3]
  obtain ⟨t, ht, h4⟩ := intermediate_value_Icc hab hcont ⟨h2, h3⟩
  exact hne t ht h4

/-- **(c) for chains inside the box**: the second coordinate is constant, the first does not decrease,
and on the plaque of `x` the chain stays on one side of `x`. -/
theorem IsFlowBox.of_chain (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1)
    (hyy : Relation.TransGen (A.IsoFutArcIn ε H.source) y y') :
    (H y').2 = (H y).2 ∧ (H y).1 ≤ (H y').1 ∧ ((H y).2 ≠ 0 ∨ 0 < (H y).1 * (H y').1) := by
  induction hyy with
  | single h1 => exact ⟨(h.arc _ _ h1).1, (h.arc _ _ h1).2, h.side_of_arc hε h1⟩
  | @tail u v _ h1 ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have j1 := h.arc _ _ h1
    refine ⟨j1.1.trans i1, i2.trans j1.2, ?_⟩
    rcases i3 with i3 | i3
    · exact Or.inl i3
    · rcases h.side_of_arc hε h1 with j3 | j3
      · exact Or.inl (i1 ▸ j3)
      · right
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos i3 with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact mul_pos k1 ((mul_pos_iff_of_pos_left k2).1 j3)
        · exact mul_pos_of_neg_of_neg k1 (neg_of_mul_pos_right j3 k2.le)

/-- **The `ε`-leaves inside the box, with their orientation, are the horizontal plaques, that of `x`
being cut at `x`.** -/
theorem IsFlowBox.chain_iff (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1) (hy : y ∈ H.source)
    (hy' : y' ∈ H.source) : Relation.TransGen (A.IsoFutArcIn ε H.source) y y' ↔
      (H y').2 = (H y).2 ∧ (H y).1 ≤ (H y').1 ∧ ((H y).2 ≠ 0 ∨ 0 < (H y).1 * (H y').1) :=
  ⟨h.of_chain hε, fun h1 => h.chain hε hy hy' h1.1 h1.2.1 h1.2.2⟩

/-- **Passing beside `x`**: from `y = (a, b)`, `a ≠ 0`, to `y′ = (a′, b′)`, `b′ ≠ 0`, `a ≤ a′`, `b ≤ b′`,
a chain of future `(−ε)`-arcs and then a chain of future `ε`-arcs, inside the box, meeting at
`(a, b′)`. For `a < 0 = b < b′` and `0 < a′` this goes from the left of `x`, on its plaque, to
its right, on a plaque above. -/
theorem IsFlowBox.pass_beside (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1) (hy : y ∈ H.source)
    (hy' : y' ∈ H.source) (ha : (H y).1 ≤ (H y').1) (hb : (H y).2 ≤ (H y').2) (ha0 : (H y).1 ≠ 0)
    (hb0 : (H y').2 ≠ 0) : ∃ w ∈ H.source, w ≠ x ∧ H w = ((H y).1, (H y').2) ∧
      Relation.TransGen (A.IsoFutArcIn (-ε) H.source) y w ∧
        Relation.TransGen (A.IsoFutArcIn ε H.source) w y' := by
  have hT : ((H y).1, (H y').2) ∈ H.target :=
    h.mem_target.2 ⟨(h.mem_target.1 (H.map_source hy)).1, (h.mem_target.1 (H.map_source hy')).2⟩
  have hw := H.right_inv hT
  refine ⟨H.symm ((H y).1, (H y').2), H.map_target hT, fun he => ha0 ?_, hw, ?_, ?_⟩
  · rw [he, h.center] at hw
    exact (congrArg Prod.fst hw).symm
  · refine h.swap.chain (neg_sq_eq_one hε) hy (H.map_target hT) ?_ ?_ (Or.inl ha0)
    · show (H _).1 = (H y).1
      rw [hw]
    · show (H y).2 ≤ (H _).2
      rw [hw]; exact hb
  · refine h.chain hε (H.map_target hT) hy' ?_ ?_ (Or.inl ?_)
    · rw [hw]
    · rw [hw]; exact ha
    · rw [hw]; exact hb0

/-- The same as a future causal path. -/
theorem IsFlowBox.futPathRel_beside (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1) (hy : y ∈ H.source)
    (hy' : y' ∈ H.source) (ha : (H y).1 ≤ (H y').1) (hb : (H y).2 ≤ (H y').2) (ha0 : (H y).1 ≠ 0)
    (hb0 : (H y').2 ≠ 0) : A.FutPathRel y y' := by
  obtain ⟨w, -, -, -, h1, h2⟩ := h.pass_beside hε hy hy' ha hb ha0 hb0
  exact (isoFutLeafRel_of_chain h1).futPathRel.trans (isoFutLeafRel_of_chain h2).futPathRel

/-- **Transport by an HS-isomorphism.** -/
theorem IsFlowBox.of_isIso {φ : OpenPartialHomeomorph M N} {H : OpenPartialHomeomorph N (ℝ × ℝ)}
    (hφ : A.IsIso B φ) (hε : ε ^ 2 = 1) (hx : x ∈ φ.source) (hxd : x ∉ A.regDeSitter)
    (h : IsFlowBox B ε (φ x) H) (hH : H.source ⊆ φ.target) : IsFlowBox A ε x (φ.trans H) := by
  have hs : (φ.trans H).source ⊆ φ.source := inter_subset_left
  have hm : MapsTo φ (φ.trans H).source H.source := fun y hy => hy.2
  refine ⟨?_, ⟨hx, h.mem⟩, h.center, fun y hy hyx => ?_, hxd, fun y y' hyy => ?_, fun y y' hyy => ?_⟩
  · rw [← h.target_eq]
    exact inter_eq_left.2 fun q hq => hH (H.map_target hq)
  · exact mem_regDeSitter_of_isIso hφ hy.1
      (h.reg _ hy.2 fun he => hyx (φ.injOn hy.1 hx he))
  · have := h.of_chain hε (chain_map hφ hε hs hm hyy)
    exact ⟨this.1, this.2.1⟩
  · have := h.swap.of_chain (neg_sq_eq_one hε) (chain_map hφ (neg_sq_eq_one hε) hs hm hyy)
    exact ⟨this.1, this.2.1⟩

end Box

/-! ## 3. The half-leaves that end at `x` -/

section Ends

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {p x y : M}
  {H : OpenPartialHomeomorph M (ℝ × ℝ)}

/-- The half-plaque of `y = (a, 0)`, `a ≠ 0`, towards `x`, `s ↦ (a / (1 + s), 0)`: a leaf ray, future
if `a < 0` (`κ = −1`) and past if `a > 0` (`κ = 1`), that converges to `x`. -/
theorem IsFlowBox.exists_isLeafRay (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1) (hy : y ∈ H.source)
    (h2 : (H y).2 = 0) {κ : ℝ} (hm : κ = -1 → (H y).1 < 0) (hκ : κ = 1 → 0 < (H y).1)
    (h1 : (H y).1 ≠ 0) :
    ∃ c, IsLeafRay A κ ε c ∧ c 0 = y ∧ Tendsto c atTop (𝓝 x) := by
  set a := (H y).1 with ha
  have hT := h.mem_target.1 (H.map_source hy)
  set f : ℝ → ℝ := fun s => a / (1 + s) with hf
  have hfT : ∀ s, 0 ≤ s → ((f s, 0) : ℝ × ℝ) ∈ H.target := fun s hs => by
    have h3 : |f s| ≤ |a| := by
      simp only [f]
      rw [abs_div, abs_of_pos (show 0 < 1 + s by linarith)]
      exact div_le_self (abs_nonneg _) (by linarith)
    have h4 : |a| < 1 := abs_lt.2 hT.1
    exact h.mem_target.2 ⟨abs_lt.1 (h3.trans_lt h4), by norm_num, by norm_num⟩
  have hf0 : ∀ s, 0 ≤ s → f s ≠ 0 := fun s hs => div_ne_zero h1 (by linarith)
  have hfc : ContinuousOn f (Ici 0) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun s hs => ?_
    have : (0 : ℝ) ≤ s := hs
    linarith
  have hx0 : H.symm (0, 0) = x := by rw [← h.center, H.left_inv h.mem]
  have h0T : ((0, 0) : ℝ × ℝ) ∈ H.target := h.center ▸ H.map_source h.mem
  refine ⟨fun s => H.symm (f s, 0), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact H.continuousOn_symm.comp (hfc.prodMk continuousOn_const) hfT
  · intro s hs s' hs' he
    have hs0 : (0 : ℝ) ≤ s := hs
    have hs0' : (0 : ℝ) ≤ s' := hs'
    have h3 : f s = f s' := congrArg Prod.fst (H.symm.injOn (hfT s hs) (hfT s' hs') he)
    simp only [f] at h3
    rw [div_eq_div_iff (by linarith) (by linarith)] at h3
    have := mul_left_cancel₀ h1 h3
    linarith
  · intro s hs
    have hr := H.right_inv (hfT s hs)
    have hne : H.symm (f s, 0) ≠ x := fun he => by
      rw [he, h.center] at hr
      exact hf0 s hs (congrArg Prod.fst hr).symm
    obtain ⟨e, he, hse, hd, η, hη, h3, h4⟩ := h.exists_local hε (H.map_target (hfT s hs)) hne
    rw [hr] at h3 h4
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.1 hfc s hs η hη
    refine ⟨e, he, hse, hd, δ, hδ, fun t ht hts => ?_⟩
    have h5 : |f t - f s| < η := hball t ht hts
    refine ⟨(h3 _ h5).1, (h3 _ h5).2, fun t' htt hts' => ?_⟩
    have ht' : 0 ≤ t' := ht.trans htt
    have h6 : |f t' - f s| < η := hball t' ht' hts'
    refine ⟨fun hk => (h4 _ _ h5 h6 ?_).1, fun hk => (h4 _ _ h6 h5 ?_).1⟩
    · have := hm hk
      simp only [f]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · have := hκ hk
      simp only [f]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  · have : ((f 0, 0) : ℝ × ℝ) = H y := Prod.ext (by simp only [f, add_zero, div_one, ha]) h2.symm
    simp only [this, H.left_inv hy]
  · have hf1 : Tendsto f atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have h3 := (H.continuousAt_symm h0T).tendsto.comp (hf1.prodMk_nhds tendsto_const_nhds)
    rw [hx0] at h3
    exact h3

/-- **The point `(a, 0)`, `a < 0`, of the box has a future `ε`-half-leaf that converges to `x`.** -/
theorem IsFlowBox.futureEnd [T2Space M] (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1)
    (hy : y ∈ H.source) (h1 : (H y).1 < 0) (h2 : (H y).2 = 0) : FutureEnd A ε y x := by
  obtain ⟨c, hc, rfl, hlim⟩ := h.exists_isLeafRay hε hy h2 (κ := -1) (fun _ => h1)
    (fun h => by norm_num at h) h1.ne
  exact hc.futureEnd hε hlim h.notReg

/-- **The point `(a, 0)`, `a > 0`, of the box has a past `ε`-half-leaf that converges to `x`.** -/
theorem IsFlowBox.pastEnd [T2Space M] (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1)
    (hy : y ∈ H.source) (h1 : 0 < (H y).1) (h2 : (H y).2 = 0) : PastEnd A ε y x := by
  obtain ⟨c, hc, rfl, hlim⟩ := h.exists_isLeafRay hε hy h2 (κ := 1)
    (fun h => by norm_num at h) (fun _ => h1) h1.ne'
  rw [pastEnd_eq hε]
  exact (hc.antipodal hε).futureEnd (neg_sq_eq_one hε) hlim
    (by rw [regDeSitter_antipodal]; exact h.notReg)

/-- **A future `ε`-half-leaf that ends at `x` contains a point `(a, 0)`, `a < 0`, of the box.** -/
theorem IsFlowBox.exists_of_futureEnd (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1)
    (hp : FutureEnd A ε p x) :
    ∃ y ∈ H.source, (H y).1 < 0 ∧ (H y).2 = 0 ∧ A.IsoFutLeafRel ε p y := by
  obtain ⟨c, hc, hc0, hle, him, hlim⟩ := hp
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (H.open_source.mem_nhds h.mem))
  set N := max 0 N₀
  have hN0 : 0 ≤ N := le_max_left _ _
  have hN : ∀ s, N ≤ s → c s ∈ H.source := fun s hs => hN₀ s ((le_max_right _ _).trans hs)
  have hpN : A.IsoFutLeafRel ε p (c N) := hc0 ▸ (hle 0 le_rfl N hN0).2 hN0
  have key : ∀ s, N ≤ s → Relation.TransGen (A.IsoFutArcIn ε H.source) (c N) (c s) := fun s hs => by
    refine chain_of_interval hε ((hle N hN0 s (hN0.trans hs)).2 hs) fun w hw _ => ?_
    have : w ∈ c '' Ici 0 := him ▸ isoFutLeafRel_trans hpN hw
    obtain ⟨t, ht, rfl⟩ := this
    exact hN t ((hle N hN0 t ht).1 hw)
  have hH : Tendsto (fun s => H (c s)) atTop (𝓝 (0, 0)) :=
    h.center ▸ (H.continuousAt h.mem).tendsto.comp hlim
  have l1 : Tendsto (fun s => (H (c s)).1) atTop (𝓝 0) := (continuous_fst.tendsto _).comp hH
  have l2 : Tendsto (fun s => (H (c s)).2) atTop (𝓝 0) := (continuous_snd.tendsto _).comp hH
  have e2 : (H (c N)).2 = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop N] with s hs
      exact (h.of_chain hε (key s hs)).1.symm)) l2
  have e1 : (H (c N)).1 ≤ 0 := ge_of_tendsto l1 (by
    filter_upwards [eventually_ge_atTop N] with s hs
    exact (h.of_chain hε (key s hs)).2.1)
  have e3 := (h.of_chain hε (key N le_rfl)).2.2.resolve_left fun h => h e2
  exact ⟨c N, hN N le_rfl, lt_of_le_of_ne e1 fun h0 => by rw [h0] at e3; simp at e3, e2, hpN⟩

/-- **A past `ε`-half-leaf that ends at `x` contains a point `(a, 0)`, `a > 0`, of the box.** -/
theorem IsFlowBox.exists_of_pastEnd (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1)
    (hp : PastEnd A ε p x) :
    ∃ y ∈ H.source, 0 < (H y).1 ∧ (H y).2 = 0 ∧ A.IsoFutLeafRel ε y p := by
  obtain ⟨c, hc, hc0, hle, him, hlim⟩ := hp
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually (H.open_source.mem_nhds h.mem))
  set N := max 0 N₀
  have hN0 : 0 ≤ N := le_max_left _ _
  have hN : ∀ s, N ≤ s → c s ∈ H.source := fun s hs => hN₀ s ((le_max_right _ _).trans hs)
  have hpN : A.IsoFutLeafRel ε (c N) p := hc0 ▸ (hle 0 le_rfl N hN0).2 hN0
  have key : ∀ s, N ≤ s → Relation.TransGen (A.IsoFutArcIn ε H.source) (c s) (c N) := fun s hs => by
    refine chain_of_interval hε ((hle N hN0 s (hN0.trans hs)).2 hs) fun w _ hw => ?_
    have : w ∈ c '' Ici 0 := him ▸ isoFutLeafRel_trans hw hpN
    obtain ⟨t, ht, rfl⟩ := this
    exact hN t ((hle N hN0 t ht).1 hw)
  have hH : Tendsto (fun s => H (c s)) atTop (𝓝 (0, 0)) :=
    h.center ▸ (H.continuousAt h.mem).tendsto.comp hlim
  have l1 : Tendsto (fun s => (H (c s)).1) atTop (𝓝 0) := (continuous_fst.tendsto _).comp hH
  have l2 : Tendsto (fun s => (H (c s)).2) atTop (𝓝 0) := (continuous_snd.tendsto _).comp hH
  have e2 : (H (c N)).2 = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop N] with s hs
      exact (h.of_chain hε (key s hs)).1)) l2
  have e1 : 0 ≤ (H (c N)).1 := le_of_tendsto l1 (by
    filter_upwards [eventually_ge_atTop N] with s hs
    exact (h.of_chain hε (key s hs)).2.1)
  have e3 := (h.of_chain hε (key N le_rfl)).2.2.resolve_left fun h => h e2
  exact ⟨c N, hN N le_rfl, lt_of_le_of_ne e1 fun h0 => by rw [← h0] at e3; simp at e3, e2, hpN⟩

/-- **The future `ε`-half-leaves that end at `x`** are those that contain a point `(a, 0)`, `a < 0`,
of the box. -/
theorem IsFlowBox.futureEnd_iff [T2Space M] (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1) :
    FutureEnd A ε p x ↔
      ∃ y ∈ H.source, (H y).1 < 0 ∧ (H y).2 = 0 ∧ A.IsoFutLeafRel ε p y :=
  ⟨h.exists_of_futureEnd hε, fun ⟨_, hy, h1, h2, h3⟩ =>
    futureEnd_of_rel hε h.notReg h3 (h.futureEnd hε hy h1 h2)⟩

/-- **The past `ε`-half-leaves that end at `x`** are those that contain a point `(a, 0)`, `a > 0`,
of the box. -/
theorem IsFlowBox.pastEnd_iff [T2Space M] (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1) :
    PastEnd A ε p x ↔
      ∃ y ∈ H.source, 0 < (H y).1 ∧ (H y).2 = 0 ∧ A.IsoFutLeafRel ε y p := by
  refine ⟨h.exists_of_pastEnd hε, fun ⟨y, hy, h1, h2, h3⟩ => ?_⟩
  have h4 := h.pastEnd hε hy h1 h2
  rw [pastEnd_eq hε] at h4 ⊢
  refine futureEnd_of_rel (neg_sq_eq_one hε) (by rw [regDeSitter_antipodal]; exact h.notReg) ?_ h4
  rw [isoFutLeafRel_antipodal hε]
  exact h3

/-- **At most one leaf arrives at `x` and at most one leaves from it**, for the `ε`-foliation: two future
half-leaves that end at `x` have a common point, and so do two past ones. (For `M` Hausdorff there is one of
each: `IsFlowBox.exists_axis` with `IsFlowBox.futureEnd` and `IsFlowBox.pastEnd`.) -/
theorem IsFlowBox.ends_unique (h : IsFlowBox A ε x H) (hε : ε ^ 2 = 1) {p' : M} :
    (FutureEnd A ε p x → FutureEnd A ε p' x →
        ∃ q, A.IsoFutLeafRel ε p q ∧ A.IsoFutLeafRel ε p' q) ∧
      (PastEnd A ε p x → PastEnd A ε p' x →
        ∃ q, A.IsoFutLeafRel ε q p ∧ A.IsoFutLeafRel ε q p') := by
  constructor
  · intro hp hp'
    obtain ⟨y, hy, h1, h2, h3⟩ := h.exists_of_futureEnd hε hp
    obtain ⟨y', hy', h1', h2', h3'⟩ := h.exists_of_futureEnd hε hp'
    rcases le_total (H y).1 (H y').1 with hl | hl
    · exact ⟨y', isoFutLeafRel_trans h3 (isoFutLeafRel_of_chain (h.chain hε hy hy'
        (h2'.trans h2.symm) hl (Or.inr (mul_pos_of_neg_of_neg h1 h1')))), h3'⟩
    · exact ⟨y, h3, isoFutLeafRel_trans h3' (isoFutLeafRel_of_chain (h.chain hε hy' hy
        (h2.trans h2'.symm) hl (Or.inr (mul_pos_of_neg_of_neg h1' h1))))⟩
  · intro hp hp'
    obtain ⟨y, hy, h1, h2, h3⟩ := h.exists_of_pastEnd hε hp
    obtain ⟨y', hy', h1', h2', h3'⟩ := h.exists_of_pastEnd hε hp'
    rcases le_total (H y).1 (H y').1 with hl | hl
    · exact ⟨y, h3, isoFutLeafRel_trans (isoFutLeafRel_of_chain (h.chain hε hy hy'
        (h2'.trans h2.symm) hl (Or.inr (mul_pos h1 h1')))) h3'⟩
    · exact ⟨y', isoFutLeafRel_trans (isoFutLeafRel_of_chain (h.chain hε hy' hy
        (h2.trans h2'.symm) hl (Or.inr (mul_pos h1' h1)))) h3, h3'⟩

/-- The box has points `(a, 0)` on both sides of `x`. -/
theorem IsFlowBox.exists_axis (h : IsFlowBox A ε x H) :
    (∃ y ∈ H.source, (H y).1 < 0 ∧ (H y).2 = 0) ∧ ∃ y ∈ H.source, 0 < (H y).1 ∧ (H y).2 = 0 := by
  have h1 : ((-(1 / 2), 0) : ℝ × ℝ) ∈ H.target := h.mem_target.2 (by norm_num)
  have h2 : ((1 / 2, 0) : ℝ × ℝ) ∈ H.target := h.mem_target.2 (by norm_num)
  refine ⟨⟨_, H.map_target h1, ?_⟩, _, H.map_target h2, ?_⟩
  · rw [H.right_inv h1]; norm_num
  · rw [H.right_inv h2]; norm_num

end Ends

/-! ## 4. The flow box at `p̄` in `𝔢(L)` -/

section Model

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {ε : ℝ}

open GammaLinkCircle GammaLinkCircle.DevData

/-- The angle chart of `∂ℍ²₊` is continuous. -/
theorem continuous_bdAngle : Continuous bdAngle :=
  rp1ToBdPlus.continuous.comp RP1.continuous_proj

/-- Two angles of one point at distance `< 1` are equal. -/
theorem eq_of_bdAngle_eq {u v : ℝ} (h : bdAngle u = bdAngle v) (huv : |u - v| < 1) : u = v := by
  obtain ⟨n, hn⟩ := bdAngle_eq_bdAngle_iff.1 h
  rw [hn, add_sub_cancel_left, ← Int.cast_abs] at huv
  have h1 : |n| < 1 := by exact_mod_cast huv
  rw [Int.abs_lt_one_iff.1 h1] at hn
  simpa using hn

/-- A future `(−η)`-arc below `δ` keeps the `η`-label read over a period. -/
theorem periodLabel_eq_of_isoFutArcIn {η s δ : ℝ} {hη : η ^ 2 = 1} (h : Δ.IsApexRadius η hη s δ)
    {V : Set (BiSusp L)} (hV : V ⊆ {x | BiSusp.ht x < δ}) {x y : BiSusp L}
    (hxy : Δ.suspStructure.IsoFutArcIn (-η) V x y) :
    Δ.periodLabel η hη s δ y = Δ.periodLabel η hη s δ x := by
  obtain ⟨ε, rfl⟩ : ∃ ε, η = -ε := ⟨-η, (neg_neg η).symm⟩
  rw [neg_neg] at hxy
  have hε : ε ^ 2 = 1 := by rw [← neg_sq]; exact hη
  obtain ⟨e, he, hd, c, a, b, hab, hc, hca, hcb, hl, -, hcV⟩ := hxy
  refine h.periodLabel_eq_of_isoArcBelow hε ⟨e, he, hd, c, a, b, ?_, hca, hcb, fun t ht => ?_⟩
  · rwa [uIcc_of_le hab]
  · rw [uIcc_of_le hab] at ht
    exact ⟨(hl t ht).1, (hl t ht).2, hV (hcV ht)⟩

/-- **The flow box at `p̄`**, `p ∈ dS²`, `L` of degree `2`, inside a given neighbourhood: the two
coordinates are, up to a common factor, `ε (Θ₁ − Θ₁ p̄)` and `−ε (Θ₂ − Θ₂ p̄)`, where `Θ₁`, `Θ₂` are
real lifts of the two factors of the apex chart `GX.GammaLinkCircle.DevData.apexLabelPair`. -/
theorem exists_isFlowBox_susp (hε : ε ^ 2 = 1) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hdeg : C.linkType.degree = 2) {V : Set (BiSusp L)} (hV : V ∈ 𝓝 C.apexNorth) :
    ∃ H : OpenPartialHomeomorph (BiSusp L) (ℝ × ℝ),
      IsFlowBox Δ.suspStructure ε C.apexNorth H ∧ H.source ⊆ V := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  have hεε : ε * ε = 1 := by rw [← sq]; exact hε
  obtain ⟨s₀, s₁, δ, -, h⟩ := Δ.exists_apexChartData hε hp hdeg one_pos
  obtain ⟨U, hUo, hU0, hUδ, hemb⟩ := h.exists_isOpenEmbedding hdeg
  set Φ := Δ.apexLabelPair ε hε s₀ s₁ δ with hΦ
  have hlift : ∀ q : HS.piece 2 .bdPlus, ∃ θ, bdAngle θ = q := fun q => by
    obtain ⟨w, hw⟩ := rp1ToBdPlus.surjective q
    obtain ⟨θ, hθ⟩ := RP1.proj_surjective w
    exact ⟨θ, by rw [bdAngle, hθ, hw]⟩
  obtain ⟨θ₁, hθ₁⟩ := hlift (Δ.periodLabel ε hε s₀ δ C.apexNorth)
  obtain ⟨θ₂, hθ₂⟩ := hlift (Δ.periodLabel (-ε) hε' s₁ δ C.apexNorth)
  obtain ⟨V₁, hV₁o, hV₁, Θ₁, hΘ₁c, hΘ₁0, hΘ₁⟩ :=
    exists_bdAngle_lift (continuous_periodLabel h.r₀) hθ₁
  obtain ⟨V₂, hV₂o, hV₂, Θ₂, hΘ₂c, hΘ₂0, hΘ₂⟩ :=
    exists_bdAngle_lift (continuous_periodLabel h.r₁) hθ₂
  -- an open neighbourhood of `p̄` on which the two lifts are near their values at `p̄`
  have near : ∀ {Θ : BiSusp L → ℝ} {V' : Set (BiSusp L)} {θ : ℝ}, ContinuousOn Θ V' →
      V' ∈ 𝓝 C.apexNorth → Θ C.apexNorth = θ → ∀ᶠ y in 𝓝 C.apexNorth, |Θ y - θ| < 1 / 2 := by
    intro Θ V' θ hc hn h0
    have : ∀ᶠ y in 𝓝 C.apexNorth, Θ y ∈ Metric.ball θ (1 / 2) :=
      (hc.continuousAt hn).eventually (by rw [h0]; exact Metric.ball_mem_nhds _ (by norm_num))
    simpa [Real.dist_eq] using this
  obtain ⟨O, hO, hOo, hO0⟩ := mem_nhds_iff.1 (inter_mem (hUo.mem_nhds hU0) (inter_mem hV
    (inter_mem (hV₁o.mem_nhds hV₁) (inter_mem (hV₂o.mem_nhds hV₂)
      (inter_mem (near hΘ₁c (hV₁o.mem_nhds hV₁) hΘ₁0) (near hΘ₂c (hV₂o.mem_nhds hV₂) hΘ₂0))))))
  have oU : O ⊆ U := fun y hy => (hO hy).1
  have o1 : ∀ y ∈ O, bdAngle (Θ₁ y) = Δ.periodLabel ε hε s₀ δ y := fun y hy =>
    hΘ₁ y (hO hy).2.2.1
  have o2 : ∀ y ∈ O, bdAngle (Θ₂ y) = Δ.periodLabel (-ε) hε' s₁ δ y := fun y hy =>
    hΘ₂ y (hO hy).2.2.2.1
  have n1 : ∀ y ∈ O, |Θ₁ y - θ₁| < 1 / 2 := fun y hy => (hO hy).2.2.2.2.1
  have n2 : ∀ y ∈ O, |Θ₂ y - θ₂| < 1 / 2 := fun y hy => (hO hy).2.2.2.2.2
  have c1 : ContinuousOn Θ₁ O := hΘ₁c.mono fun y hy => (hO hy).2.2.1
  have c2 : ContinuousOn Θ₂ O := hΘ₂c.mono fun y hy => (hO hy).2.2.2.1
  -- the coordinates and the label pair they determine
  set F : BiSusp L → ℝ × ℝ := fun y => (ε * (Θ₁ y - θ₁), -ε * (Θ₂ y - θ₂)) with hF
  set ψ : ℝ × ℝ → HS.piece 2 .bdPlus × HS.piece 2 .bdPlus :=
    fun q => (bdAngle (θ₁ + ε * q.1), bdAngle (θ₂ - ε * q.2)) with hψ
  have hψc : Continuous ψ :=
    (continuous_bdAngle.comp (by fun_prop)).prodMk (continuous_bdAngle.comp (by fun_prop))
  have hψF : ∀ y ∈ O, ψ (F y) = Φ y := fun y hy => by
    refine Prod.ext ?_ ?_
    · show bdAngle (θ₁ + ε * (ε * (Θ₁ y - θ₁))) = Δ.periodLabel ε hε s₀ δ y
      rw [← o1 y hy, ← mul_assoc, hεε, one_mul, add_sub_cancel]
    · show bdAngle (θ₂ - ε * (-ε * (Θ₂ y - θ₂))) = Δ.periodLabel (-ε) hε' s₁ δ y
      rw [← o2 y hy]
      congr 1
      linear_combination (Θ₂ y - θ₂) * hεε
  have hF0 : F C.apexNorth = (0, 0) := by simp only [F, hΘ₁0, hΘ₂0, sub_self, mul_zero]
  have hFc : ContinuousOn F O :=
    (continuousOn_const.mul (c1.sub continuousOn_const)).prodMk
      (continuousOn_const.mul (c2.sub continuousOn_const))
  -- the inverse of the chart
  haveI : Nonempty U := ⟨⟨_, hU0⟩⟩
  set P := hemb.toOpenPartialHomeomorph with hP
  set G : ℝ × ℝ → BiSusp L := fun q => (P.symm (ψ q) : BiSusp L) with hG
  have hGF : ∀ y (hy : y ∈ O), ∀ q, ψ q = Φ y → G q = y := fun y hy q hq => by
    have h1 : P ⟨y, oU hy⟩ = Φ y := rfl
    have h2 : P.symm (P ⟨y, oU hy⟩) = ⟨y, oU hy⟩ := P.left_inv (mem_univ _)
    simp only [G]
    rw [hq, ← h1, h2]
  have hOim : IsOpen (Φ '' O) := by
    have : Φ '' O = U.restrict Φ '' (Subtype.val ⁻¹' O) := by
      ext q; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, oU hy⟩, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    rw [this]
    exact hemb.isOpenMap _ (hOo.preimage continuous_subtype_val)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (hψc.continuousAt.preimage_mem_nhds
    (hOim.mem_nhds (show ψ (0, 0) ∈ Φ '' O from ⟨_, hO0, by rw [← hF0, hψF _ hO0]⟩)))
  set r := min r₀ (1 / 2) with hr
  have hr0 : 0 < r := lt_min hr₀ (by norm_num)
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  have habs : ∀ v : ℝ, |ε * v| = |v| := fun v => by
    have h1 : |ε| = 1 := by
      rcases eq_one_or_neg_one hε with rfl | rfl <;> simp
    rw [abs_mul, h1, one_mul]
  have hsurj : ∀ q : ℝ × ℝ, |q.1| < r → |q.2| < r → G q ∈ O ∧ F (G q) = q ∧ ψ q ∈ Φ '' O := by
    intro q h1 h2
    have hq : ψ q ∈ Φ '' O := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _)))
    obtain ⟨y, hy, hyq⟩ := hq
    have hGy := hGF y hy q hyq.symm
    refine ⟨hGy ▸ hy, ?_, y, hy, hyq⟩
    rw [hGy]
    have e1 : Θ₁ y = θ₁ + ε * q.1 := eq_of_bdAngle_eq ((o1 y hy).trans (congrArg Prod.fst hyq)) (by
      have h3 := abs_sub (Θ₁ y - θ₁) (ε * q.1)
      rw [habs] at h3
      rw [← sub_sub]
      linarith [n1 y hy])
    have e2 : Θ₂ y = θ₂ - ε * q.2 := eq_of_bdAngle_eq ((o2 y hy).trans (congrArg Prod.snd hyq)) (by
      have h3 := abs_add_le (Θ₂ y - θ₂) (ε * q.2)
      rw [habs] at h3
      rw [← sub_add]
      linarith [n2 y hy])
    refine Prod.ext ?_ ?_
    · show ε * (Θ₁ y - θ₁) = q.1
      rw [e1]; linear_combination q.1 * hεε
    · show -ε * (Θ₂ y - θ₂) = q.2
      rw [e2]; linear_combination q.2 * hεε
  -- the chart
  set W : Set (BiSusp L) := O ∩ F ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) with hW
  have hWo : IsOpen W := hFc.isOpen_inter_preimage hOo (isOpen_Ioo.prod isOpen_Ioo)
  have hbox : ∀ q ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, |r * q.1| < r ∧ |r * q.2| < r := fun q hq => by
    rw [abs_mul, abs_mul, abs_of_pos hr0]
    exact ⟨mul_lt_of_lt_one_right hr0 (abs_lt.2 hq.1), mul_lt_of_lt_one_right hr0 (abs_lt.2 hq.2)⟩
  have hrinv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
  let H : OpenPartialHomeomorph (BiSusp L) (ℝ × ℝ) :=
    { toFun := fun y => (r⁻¹ * (F y).1, r⁻¹ * (F y).2)
      invFun := fun q => G (r * q.1, r * q.2)
      source := W
      target := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
      map_source' := fun y hy => by
        have key : ∀ v ∈ Ioo (-r) r, r⁻¹ * v ∈ Ioo (-1 : ℝ) 1 := fun v hv => by
          rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos (inv_pos.2 hr0), ← hrinv]
          exact mul_lt_mul_of_pos_left (abs_lt.2 hv) (inv_pos.2 hr0)
        exact ⟨key _ hy.2.1, key _ hy.2.2⟩
      map_target' := fun q hq => by
        obtain ⟨h1, h2, -⟩ := hsurj (r * q.1, r * q.2) (hbox q hq).1 (hbox q hq).2
        refine ⟨h1, ?_⟩
        rw [mem_preimage, h2]
        exact ⟨abs_lt.1 (hbox q hq).1, abs_lt.1 (hbox q hq).2⟩
      left_inv' := fun y hy => by
        have : ((r * (r⁻¹ * (F y).1), r * (r⁻¹ * (F y).2)) : ℝ × ℝ) = F y := by
          rw [mul_inv_cancel_left₀ hr0.ne', mul_inv_cancel_left₀ hr0.ne']
        show G (r * (r⁻¹ * (F y).1), r * (r⁻¹ * (F y).2)) = y
        rw [this]
        exact hGF y hy.1 _ (hψF y hy.1)
      right_inv' := fun q hq => by
        obtain ⟨-, h2, -⟩ := hsurj (r * q.1, r * q.2) (hbox q hq).1 (hbox q hq).2
        show (r⁻¹ * (F (G (r * q.1, r * q.2))).1, r⁻¹ * (F (G (r * q.1, r * q.2))).2) = q
        rw [h2, ← mul_assoc, ← mul_assoc, hrinv, one_mul, one_mul]
      open_source := hWo
      open_target := isOpen_Ioo.prod isOpen_Ioo
      continuousOn_toFun := by
        have := hFc.mono (inter_subset_left : W ⊆ O)
        exact (continuousOn_const.mul (continuous_fst.comp_continuousOn this)).prodMk
          (continuousOn_const.mul (continuous_snd.comp_continuousOn this))
      continuousOn_invFun := by
        refine continuous_subtype_val.comp_continuousOn (P.continuousOn_symm.comp
          (hψc.comp (by fun_prop)).continuousOn fun q hq => ?_)
        obtain ⟨-, -, y, hy, hyq⟩ := hsurj (r * q.1, r * q.2) (hbox q hq).1 (hbox q hq).2
        show ψ (r * q.1, r * q.2) ∈ P.target
        rw [← hyq]
        exact P.map_source (x := ⟨y, oU hy⟩) (mem_univ _) }
  have hWδ : W ⊆ {x | BiSusp.ht x < δ} := fun y hy => hUδ (oU hy.1)
  have hWO : W ⊆ O := inter_subset_left
  have eq_of : ∀ {Θ : BiSusp L → ℝ} {θ : ℝ} {y y' : BiSusp L}, |Θ y - θ| < 1 / 2 →
      |Θ y' - θ| < 1 / 2 → bdAngle (Θ y') = bdAngle (Θ y) → Θ y' = Θ y := by
    intro Θ θ y y' h1 h2 he
    refine eq_of_bdAngle_eq he ?_
    have := abs_sub_le (Θ y') θ (Θ y)
    rw [abs_sub_comm θ] at this
    linarith
  refine ⟨H, ⟨rfl, ⟨hO0, ?_⟩, ?_, fun y hy hyx => ?_, ?_, fun y y' hyy => ?_, fun y y' hyy => ?_⟩,
    fun y hy => (hO (hWO hy)).2.1⟩
  · rw [mem_preimage, hF0]
    exact ⟨⟨neg_lt_zero.2 hr0, hr0⟩, neg_lt_zero.2 hr0, hr0⟩
  · show (r⁻¹ * (F C.apexNorth).1, r⁻¹ * (F C.apexNorth).2) = (0, 0)
    rw [hF0, mul_zero]
  · rcases exists_rep_of_ht_le (Δ := Δ) s₀ (le_of_lt (hWδ hy)) with h1 | ⟨s, -, t, ht0, htδ, rfl⟩
    · exact absurd h1 hyx
    · exact h.r₀.mk_mem_regDeSitter s t ht0 htδ
  · haveI := C.nonempty
    exact notMem_regDeSitter_of_isApexLink (C := C)
      (show Δ.suspStructure.IsApexLink C.apexNorth C from
        ⟨Δ, OpenPartialHomeomorph.refl _, mem_univ _, Δ.suspStructure.isIso_refl, rfl⟩)
  · obtain ⟨hy, hy'⟩ : y ∈ W ∧ y' ∈ W := by
      obtain ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, hl, hDS, hcW⟩ := hyy
      exact ⟨hcW ⟨le_rfl, hab⟩, hcW ⟨hab, le_rfl⟩⟩
    have m1 := (h.r₀.lift_le_of_isoFutArcIn (c1.mono hWO) (fun z hz => o1 z (hWO hz)) hWδ hyy).1
    have m2 := periodLabel_eq_of_isoFutArcIn (η := -ε) h.r₁ hWδ (by rw [neg_neg]; exact hyy)
    have m3 : Θ₂ y' = Θ₂ y := eq_of (n2 y (hWO hy)) (n2 y' (hWO hy'))
      (by rw [o2 y (hWO hy), o2 y' (hWO hy'), m2])
    constructor
    · show r⁻¹ * (-ε * (Θ₂ y' - θ₂)) = r⁻¹ * (-ε * (Θ₂ y - θ₂))
      rw [m3]
    · show r⁻¹ * (ε * (Θ₁ y - θ₁)) ≤ r⁻¹ * (ε * (Θ₁ y' - θ₁))
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hr0.le)
  · obtain ⟨hy, hy'⟩ : y ∈ W ∧ y' ∈ W := by
      obtain ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, hl, hDS, hcW⟩ := hyy
      exact ⟨hcW ⟨le_rfl, hab⟩, hcW ⟨hab, le_rfl⟩⟩
    have m1 := (h.r₁.lift_le_of_isoFutArcIn (c2.mono hWO) (fun z hz => o2 z (hWO hz)) hWδ hyy).1
    have m2 := periodLabel_eq_of_isoFutArcIn (η := ε) h.r₀ hWδ hyy
    have m3 : Θ₁ y' = Θ₁ y := eq_of (n1 y (hWO hy)) (n1 y' (hWO hy'))
      (by rw [o1 y (hWO hy), o1 y' (hWO hy'), m2])
    constructor
    · show r⁻¹ * (ε * (Θ₁ y' - θ₁)) = r⁻¹ * (ε * (Θ₁ y - θ₁))
      rw [m3]
    · show r⁻¹ * (-ε * (Θ₂ y - θ₂)) ≤ r⁻¹ * (-ε * (Θ₂ y' - θ₂))
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hr0.le)

end Model

/-! ## 5. The theorem on a singular HS-surface -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x : M}
  {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The flow box at a singular point with a link of degree `2` at a point of `dS²`**, inside a given
neighbourhood, as a chart `H` of `M` (`IsFlowBox`). -/
theorem exists_isFlowBox (hx : A.IsApexLink x C) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hdeg : C.linkType.degree = 2) (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ H : OpenPartialHomeomorph M (ℝ × ℝ), IsFlowBox A ε x H ∧ H.source ⊆ V := by
  have hxd := notMem_regDeSitter_of_isApexLink hx
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := hx
  haveI := C.nonempty
  have hN : φ x = C.apexNorth := by
    rw [BiSusp.eq_north_of_ht h0]
    exact (BiSusp.eq_north_of_ht (x := C.apexNorth) rfl).symm
  have hV' : φ.target ∩ φ.symm ⁻¹' V ∈ 𝓝 C.apexNorth := by
    rw [← hN]
    refine inter_mem (φ.open_target.mem_nhds (φ.map_source hxφ))
      ((φ.continuousAt_symm (φ.map_source hxφ)).preimage_mem_nhds ?_)
    rwa [φ.left_inv hxφ]
  obtain ⟨H, hH, hHV⟩ := exists_isFlowBox_susp (Δ := Δ) hε hp hdeg hV'
  refine ⟨φ.trans H, IsFlowBox.of_isIso hφ hε hxφ hxd (hN.symm ▸ hH) fun y hy => (hHV hy).1,
    fun y hy => ?_⟩
  have h1 : φ.symm (φ y) ∈ V := (hHV hy.2).2
  rwa [φ.left_inv hy.1] at h1

/-- **The flow box at a space-like point of degree `2`** (l.2027–2028 on a surface, for the leaves of
the regular part). `x` has a link `C` at `p̄` with `C.pt ∈ dS²` of degree `2`, `ε² = 1`, `V` a
neighbourhood of `x`. There are an open `W`, `x ∈ W ⊆ V`, and a homeomorphism
`h : W ≃ₜ ]−1, 1[ × ]−1, 1[`, `h x = (0, 0)`, `W ∖ {x} ⊆ A.regDeSitter`, such that, for `y, y′ ∈ W ∖ {x}`:
* **(a)** if `h y = (a, b)`, `h y′ = (a′, b)`, `a ≤ a′`, and `b ≠ 0` or `a a′ > 0`, then `y′` is on the future
  `ε`-half-leaf of `y`;
* **(b)** the same for `−ε` with the two coordinates exchanged;
* **(c)** along a future `ε`-arc inside `W` the second coordinate is constant and the first does not
  decrease; along a future `(−ε)`-arc the first is constant and the second does not decrease;
* **(c′)** the chains of future `ε`-arcs inside `W` join exactly the pairs of (a), and those of future
  `(−ε)`-arcs exactly the pairs of (b);
* **(d)** if `M` is Hausdorff, a future `ε`-half-leaf ends at `x` iff it contains a point `(a, 0)`,
  `a < 0`, of `W`, and a past one iff it contains a point `(a, 0)`, `a > 0`; the same for `−ε` with
  `(0, b)`. -/
theorem apex_flowBox (hx : A.IsApexLink x C) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hdeg : C.linkType.degree = 2) (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ (W : Set M) (h : W ≃ₜ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 : Set (ℝ × ℝ))),
      IsOpen W ∧ W ⊆ V ∧ (∃ hxW : x ∈ W, (h ⟨x, hxW⟩ : ℝ × ℝ) = (0, 0)) ∧
      W \ {x} ⊆ A.regDeSitter ∧
      -- (a)
      (∀ y y' : W, (y : M) ≠ x → (y' : M) ≠ x → (h y').1.2 = (h y).1.2 → (h y).1.1 ≤ (h y').1.1 →
        ((h y).1.2 ≠ 0 ∨ 0 < (h y).1.1 * (h y').1.1) → A.IsoFutLeafRel ε y y') ∧
      -- (b)
      (∀ y y' : W, (y : M) ≠ x → (y' : M) ≠ x → (h y').1.1 = (h y).1.1 → (h y).1.2 ≤ (h y').1.2 →
        ((h y).1.1 ≠ 0 ∨ 0 < (h y).1.2 * (h y').1.2) → A.IsoFutLeafRel (-ε) y y') ∧
      -- (c)
      (∀ y y' : W, A.IsoFutArcIn ε W y y' →
        (h y').1.2 = (h y).1.2 ∧ (h y).1.1 ≤ (h y').1.1) ∧
      (∀ y y' : W, A.IsoFutArcIn (-ε) W y y' →
        (h y').1.1 = (h y).1.1 ∧ (h y).1.2 ≤ (h y').1.2) ∧
      -- (c')
      (∀ y y' : W, Relation.TransGen (A.IsoFutArcIn ε W) y y' ↔ (h y').1.2 = (h y).1.2 ∧
        (h y).1.1 ≤ (h y').1.1 ∧ ((h y).1.2 ≠ 0 ∨ 0 < (h y).1.1 * (h y').1.1)) ∧
      (∀ y y' : W, Relation.TransGen (A.IsoFutArcIn (-ε) W) y y' ↔ (h y').1.1 = (h y).1.1 ∧
        (h y).1.2 ≤ (h y').1.2 ∧ ((h y).1.1 ≠ 0 ∨ 0 < (h y).1.2 * (h y').1.2)) ∧
      -- (d)
      (T2Space M → ∀ p : M,
        (FutureEnd A ε p x ↔
          ∃ y : W, (h y).1.1 < 0 ∧ (h y).1.2 = 0 ∧ A.IsoFutLeafRel ε p y) ∧
        (PastEnd A ε p x ↔
          ∃ y : W, 0 < (h y).1.1 ∧ (h y).1.2 = 0 ∧ A.IsoFutLeafRel ε y p) ∧
        (FutureEnd A (-ε) p x ↔
          ∃ y : W, (h y).1.2 < 0 ∧ (h y).1.1 = 0 ∧ A.IsoFutLeafRel (-ε) p y) ∧
        (PastEnd A (-ε) p x ↔
          ∃ y : W, 0 < (h y).1.2 ∧ (h y).1.1 = 0 ∧ A.IsoFutLeafRel (-ε) y p)) := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  obtain ⟨H, hH, hHV⟩ := exists_isFlowBox hx hp hdeg hε hV
  have hs := hH.swap
  refine ⟨H.source, H.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hH.target_eq),
    H.open_source, hHV, ⟨hH.mem, hH.center⟩, fun y hy => hH.reg y hy.1 hy.2,
    fun y y' _ _ h1 h2 h3 => isoFutLeafRel_of_chain (hH.chain hε y.2 y'.2 h1 h2 h3),
    fun y y' _ _ h1 h2 h3 => isoFutLeafRel_of_chain (hs.chain hε' y.2 y'.2 h1 h2 h3),
    fun y y' h1 => hH.arc _ _ h1, fun y y' h1 => hH.arc_neg _ _ h1,
    fun y y' => hH.chain_iff hε y.2 y'.2, fun y y' => hs.chain_iff hε' y.2 y'.2,
    fun _ p => ⟨(hH.futureEnd_iff hε).trans ?_, (hH.pastEnd_iff hε).trans ?_,
      (hs.futureEnd_iff hε').trans ?_, (hs.pastEnd_iff hε').trans ?_⟩⟩
  all_goals exact ⟨fun ⟨y, hy, h1⟩ => ⟨⟨y, hy⟩, h1⟩, fun ⟨y, h1⟩ => ⟨y, y.2, h1⟩⟩

end Main

/-! ## 6. The types, and instances -/

section Instances

/-- **The types of link of the theorem**: at a point of `dS²`, degree `2` is one of the three types
`.spacelike true 2`, `.spacelike false 2` (l.893–915) and `.trivialHolonomy 2`. -/
theorem degree_two_types {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} :
    (C.pt ∈ HS.piece 2 .deSitter ∧ C.linkType.degree = 2) ↔
      C.HasType (.spacelike true 2) ∨ C.HasType (.spacelike false 2) ∨
        (C.pt ∈ HS.piece 2 .deSitter ∧ C.HasType (.trivialHolonomy 2)) := by
  constructor
  · rintro ⟨hp, hd⟩
    have hr := HS.region_eq_of_mem hp
    have hT := C.hasType_linkType
    generalize C.linkType = t at hd hT
    rcases t with ⟨_, _⟩ | _ | _ | _ | _ | _ | ⟨_ | _, k⟩ | ⟨b, s, k⟩ | k
    all_goals first
      | exact absurd (show (0 : ℤ) = 2 from hd) (by norm_num) | skip
    · obtain rfl : k = 2 := hd
      exact Or.inr (Or.inl hT)
    · obtain rfl : k = 2 := hd
      exact Or.inl hT
    · obtain ⟨θ, -, E, D, f, -, h1⟩ := hT
      have h2 : HS.region C.pt = bdPiece b := by cases s <;> exact h1.1
      rw [hr] at h2
      cases b <;> exact absurd h2 (by decide)
    · obtain rfl : k = 2 := hd
      exact Or.inr (Or.inr ⟨hp, hT⟩)
  · rintro (h | h | ⟨hp, h⟩)
    · refine ⟨HS.mem_piece_iff_region.2 ?_, by rw [GammaLinkCircle.hasType_iff.1 h]; rfl⟩
      obtain ⟨θ, -, E, D, f, -, h1⟩ := h
      exact h1.1
    · refine ⟨HS.mem_piece_iff_region.2 ?_, by rw [GammaLinkCircle.hasType_iff.1 h]; rfl⟩
      obtain ⟨θ, -, E, D, f, -, h1⟩ := h
      exact h1.1
    · exact ⟨hp, by rw [GammaLinkCircle.hasType_iff.1 h]; rfl⟩

/-- The hypotheses and the conclusion at the apex `p̄` of `𝔢(L)`, for a circle `C` of degree `2` at a
point of `dS²`: every developing data (there is one), both `ε`. -/
theorem flowBox_susp {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hdeg : C.linkType.degree = 2) :
    Nonempty C.DevData ∧ ∀ Δ : C.DevData, IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      T2Space (BiSusp L) ∧ ∃ x, Δ.suspStructure.IsApexLink x C ∧
        ∀ ε : ℝ, ε ^ 2 = 1 → ∀ V ∈ 𝓝 x,
          (∃ H : OpenPartialHomeomorph (BiSusp L) (ℝ × ℝ),
            IsFlowBox Δ.suspStructure ε x H ∧ H.source ⊆ V) ∧
          (∃ p ∈ V, FutureEnd Δ.suspStructure ε p x) ∧ ∃ p ∈ V, PastEnd Δ.suspStructure ε p x := by
  refine ⟨C.nonempty_devData, fun Δ => ?_⟩
  haveI := C.nonempty
  have hA := Δ.isSingularHSSurface
  haveI := hA.1.t2Space
  refine ⟨hA, inferInstance, BiSusp.north L, Δ.isApexLink_north, fun ε hε V hV => ?_⟩
  obtain ⟨H, hH, hHV⟩ := exists_isFlowBox Δ.isApexLink_north hp hdeg hε hV
  obtain ⟨⟨y, hy, h1, h2⟩, y', hy', h1', h2'⟩ := hH.exists_axis
  exact ⟨⟨H, hH, hHV⟩, ⟨y, hHV hy, hH.futureEnd hε hy h1 h2⟩, y', hHV hy',
    hH.pastEnd hε hy' h1' h2'⟩

/-- **The instances at `isoBasePt = [(0, 1, 0)]`**, one for each of the three types of
`degree_two_types`: a circle of this type, every developing data of it, the apex `p̄` of its suspension,
both `ε`. The third circle is the regular link `ℓ(p)`: its `p̄` is a regular point declared singular. -/
theorem flowBox_instance :
    ∀ t ∈ ({.spacelike true 2, .spacelike false 2, .trivialHolonomy 2} : Set LinkType),
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        C.pt = SingularHSStructure.isoBasePt ∧ C.HasType t ∧ C.linkType.degree = 2 ∧
        C.pt ∈ HS.piece 2 .deSitter ∧ Nonempty C.DevData ∧
        ∀ Δ : C.DevData, IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ T2Space (BiSusp L) ∧
          ∃ x, Δ.suspStructure.IsApexLink x C ∧ ∀ ε : ℝ, ε ^ 2 = 1 → ∀ V ∈ 𝓝 x,
            (∃ H : OpenPartialHomeomorph (BiSusp L) (ℝ × ℝ),
              IsFlowBox Δ.suspStructure ε x H ∧ H.source ⊆ V) ∧
            (∃ p ∈ V, FutureEnd Δ.suspStructure ε p x) ∧
              ∃ p ∈ V, PastEnd Δ.suspStructure ε p x := by
  have hp := SingularHSStructure.isoBasePt_mem
  have key : ∀ s : Bool, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType (.spacelike s 2) := fun s => by
    obtain ⟨L, _, C, h1, h2⟩ := (exists_hasType_listed.1 _ hp).2 s 1 le_rfl
    exact ⟨L, inferInstance, C, h1, by simpa using h2⟩
  have fin : ∀ (t : LinkType) (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      t.degree = 2 → C.pt = SingularHSStructure.isoBasePt → C.HasType t →
      C.linkType.degree = 2 ∧ C.pt ∈ HS.piece 2 .deSitter := fun t L _ C h1 h2 h3 =>
    ⟨by rw [GammaLinkCircle.hasType_iff.1 h3]; exact h1, h2 ▸ hp⟩
  intro t ht
  have ht2 : t.degree = 2 := by rcases ht with rfl | rfl | rfl <;> rfl
  have hC : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType t := by
    rcases ht with rfl | rfl | rfl
    · exact key true
    · exact key false
    · exact ⟨_, inferInstance, GammaLinkCircle.regular SingularHSStructure.isoBasePt, rfl,
        hasType_regular (by rw [HS.region_eq_of_mem hp]; exact ⟨by decide, by decide⟩)⟩
  obtain ⟨L, _, C, h1, h2⟩ := hC
  obtain ⟨h3, h4⟩ := fin t L inferInstance C ht2 h1 h2
  exact ⟨L, inferInstance, C, h1, h2, h3, h4, flowBox_susp h4 h3⟩

end Instances

end ApexFlowBox

end GX
