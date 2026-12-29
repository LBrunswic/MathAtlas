import GX.BTZ.EGeZeroCausality
import GX.BTZ.EGeZeroExtensions
import Causal.Pushout
import Causal.GXSingularGlue
import Causal.Remarks.SingularBTZExists.Future

/-!
# btz § 2.2: gluing two `𝔼_{≥0}`-manifolds along a third one, one side being a BTZ-extension

Target `T-btz-egezero-extension-hausdorff` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard axioms, no added
hypothesis. The lemma is proved as printed, « globally hyperbolic » being « causal, with compact diamonds » (DEC-358, SCOPE), for all `𝔼_{≥0}`-manifolds, massive particles and BTZ lines, connected or not.

* **`btzlem:extension_hausdorff`** — l.941–953: `btzlem_extension_hausdorff`, « globally hyperbolic » as in DEC-358 (SCOPE); `M₃` as an `EGeZeroMfd`: `exists_glued`; « in the category of topological space »:
  `existsUnique_desc`.

> Let $M_0$ be a $\mass{\geq0}$-manifold. Let $i:M_0\rightarrow M_1$ a BTZ extension and $j:M_0\rightarrow M_2$ an embedding which is an almost
> everywhere $\mass{}$-morphism with $M_2$ a $\mass{\geq0}$-manifold. Define $M_3:=(M_1\coprod M_2)/M_0$ the pushforward of $i$ and $j$ in the
> category of topological space, the following diagram commutes: […] with $\pi_1$ and $\pi_2$ the natural projections. If $M_2$ is globally hyperbolic
> and $\sing_0(M_2)=j(\sing_0(M_0))$, then $M_3$ is a $\mass{\geq0}$-manifold. (l.942–951)

**The proof** is the printed one but for the loop. `M₃` is Hausdorff if and only if the graph of `j ∘ i⁻¹` is closed in `M₁ × M₂`
(`Causal.Gluing.t2Space_iff`). Let `(p, q)` be in its closure. If `p ∈ i(M₀)`, continuity gives `(p, q)` in the graph. If not, `p` has type `0`. Take
`i(bₙ)` decreasing to `p` in `I⁺(p)`; `j(bₙ)` decreases in the compact `J(q, j(b₀))`, so it has a limit `q'`, and the diamonds `J(q', j(bₙ))` enter every
neighbourhood of `q'` (`exists_diamond_subset`). The points near a BTZ point `z` a little after `p` are, off the BTZ line, in `I⁺(p) ∩ I⁻(i(bₙ))`
(`exists_sing_above`), and `j ∘ i⁻¹` sends them in a chart at `q'`. So it is, in charts, an injective morphism from the regular part of a neighbourhood of a
point of the axis of `𝔼₀` into some `𝔼_b`; `btzprop:isom_strong` (`GX.IsomStrong.isom_strong_index`) gives `b = 0` (`index_eq_none`), where the text has a
loop of parabolic holonomy (l.982), which serves as well. At a regular `q'` the chart is taken in `𝔼_{2π}`, for a regular point has charts in `𝔼₀` too.
So `q' ∈ sing₀(M₂) = j(sing₀(M₀))`, and `p = lim i(bₙ) ∈ i(M₀)`, a contradiction (`mem_graph_of_mem_closure`).
The structure of `M₃` (« it is sufficient to prove `M₃` is Hausdorff », l.955) is given by the charts of `M₁` and of `M₂` in the models, whose changes are
isomorphisms (`exists_structure`, `structure_unique`).

## Hypothesis checklist

| paper | here |
|---|---|
| `𝔼_{≥0}`-manifolds `M₀`, `M₁`, `M₂` (l.261, l.273) | ✓ `EGeZeroMfd`: Hausdorff, second countable, each singular point of a type `α ≥ 0`; not asked connected; ⚠ reading: « embeds » (l.271) is « embeds as an open subset » (DEC-350) |
| `i` a BTZ-extension (l.325) | ✓ `GX.EGeZeroExtensions.IsBTZEmbedding`, as printed |
| `j` an embedding, an a.e. `𝕄`-morphism (l.263) | ✓ `IsEmbedding`, `IsAEMorphism`; that its image is open is a theorem (l.1264) |
| `M₂` globally hyperbolic (l.224) | ⚠ reading: `GloballyHyperbolic`, causal with compact diamonds (DEC-358), for its natural causality, which is unique |
| `sing₀(M₂) = j(sing₀(M₀))` | ✓ carried; only `⊆` is used, the other inclusion always holds; it cannot be left out: `doubled_line_nonHausdorff` |
| `M₀`, `M₁` | ✓ nothing is asked of their causality, as printed |
| `M₃`, `π₁`, `π₂` | ✓ `Causal.Gluing i j`, the quotient of the disjoint union by `i(m) ∼ j(m)`, with the quotient topology, and its two maps |
| conclusion: `𝔼_{≥0}`-manifold | ✓ Hausdorff, second countable, a singular `𝕄`-structure with types `≥ 0`; more: the only one for which `π₁`, `π₂` are a.e. morphisms; `π₁`, `π₂` open embeddings |

## SCOPE (disclosed)

* The text does not say which structure `M₃` has; it is the one for which `π₁` and `π₂` are a.e. morphisms. That `M₃` is also the push-out for the
  a.e. morphisms is not proved.
* L.224 defines « globally hyperbolic » by a Cauchy surface. For the hypothesis in that sense one needs that an `𝔼_{≥0}`-manifold with a Cauchy surface has
  compact diamonds: it is proved, with no `sorry`, in the scaffold of lean-causal (`Causal.SingularBTZMaximalPaper.gh_iff`), on files that wait on OQ-202;
  on them the lemma compiles in the words of l.224 (AUDIT-1, `probe_224`).
* `M₃` is not said to be globally hyperbolic, nor causal: the lemma does not say it.
* Global hyperbolicity of `M₂` is used for the limit `q'`; that it is needed is not claimed.
* Instance: `exists_instance`, inside `𝔼_α ⊔ 𝔼₀`: `M₂` has BTZ points and massive points, `M₀` has BTZ points, neither `i` nor `j` is onto. The manifolds are not
  connected; `exists_opens` gives the same in every globally hyperbolic `𝔼_{≥0}`-manifold with a BTZ point and a massive one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroGluing

open EGeZeroBridge IsomFamily SingSubmanifold EGeZeroCausality EGeZeroExtensions
open Causal (Gluing)

attribute [local instance] btzE0Structure
attribute [local instance] causalStr

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u v w y z

/-! ## 1. The relations of `M₀` read in `M₁` and in `M₂` -/

section Rel

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {C : Causal.Causality M} {D : Causal.Causality N} {ι : M → N}

/-- The relations `≤` and `≪` of `M` are those of the open set `ι(M)` of `N`, for an injective a.e. morphism `ι`. -/
theorem rel_range_iff (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : IsAEMorphism 𝐆 𝐗 ι) (hi : Injective ι) {V : Opens N}
    (hV : (V : Set N) = range ι) (a b : M) : (D.le V (ι a) (ι b) ↔ C.le ⊤ a b) ∧ (D.lt V (ι a) (ι b) ↔ C.lt ⊤ a b) := by
  obtain ⟨-, -, c3, -, c5⟩ := isSpacetime_iff.1 hC
  obtain ⟨-, -, d3, -, d5⟩ := isSpacetime_iff.1 hD
  have hc := Causal.SingularGeneral.massCovered_Ici.2 c3
  have hd := Causal.SingularGeneral.massCovered_Ici.2 d3
  exact Causal.SingularCBG.rel_range_iff hc hd ((Causal.SingularGeneral.eq_atlasCausality_iff_isoChartsCover hc).2 c5)
    ((Causal.SingularGeneral.eq_atlasCausality_iff_isoChartsCover hd).2 d5) (isAEMorphism_iff_causal.1 hι) hi hV a b

/-- **A chronological relation between two points of a BTZ-extension `ι : M → N` that are in `ι(M)` holds in `M`**: a chronal curve is, after its first
point, in `reg_{>0}(N)`, so in `ι(M)`. Neither `M` nor `N` is asked globally hyperbolic. -/
theorem lt_of_lt_of_btz (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : IsAEMorphism 𝐆 𝐗 ι) (ho : IsOpenEmbedding ι)
    (hc : (range ι)ᶜ ⊆ singType N 0) {a b : M} (hab : D.lt ⊤ (ι a) (ι b)) : C.lt ⊤ a b := by
  have hS := singularFlatAxioms hD
  set V : Opens N := ⟨range ι, ho.isOpen_range⟩
  refine (rel_range_iff hC hD hι ho.injective (V := V) rfl a b).2.1 ?_
  obtain ⟨γ, hγ, h0, h1⟩ := (hS.causallyArcConnected ⊤ le_rfl _ _).2.1 hab
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V := by
    intro t ht
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, h0]; exact mem_range_self a
    · have h2 := hγ.lt_of_lt le_rfl e ht.2
      exact by_contra fun hn => E0AbsMax.notMem_sing_of_lt hS h2 (hc hn)
  exact (hS.causallyArcConnected V le_top _ _).2.2 ⟨γ, Causal.CurveOn.restrict hγ le_rfl le_rfl le_top hmem, h0, h1⟩

/-- An injective a.e. morphism keeps `≪`. -/
theorem lt_image (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : IsAEMorphism 𝐆 𝐗 ι) (ho : IsOpenEmbedding ι) {a b : M} (hab : C.lt ⊤ a b) :
    D.lt ⊤ (ι a) (ι b) :=
  D.lt_mono le_top ((rel_range_iff hC hD hι ho.injective (V := ⟨range ι, ho.isOpen_range⟩) rfl a b).2.2 hab)

/-- **There are BTZ points after a BTZ point, as near to it as one wants.** -/
theorem exists_sing_above (h : IsSpacetime C) {p : M} (hp : p ∈ singType M 0) {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ z ∈ V, z ∈ singType M 0 ∧ C.le ⊤ p z ∧ z ≠ p := by
  haveI := h.isEManifold.locallyConnectedSpace
  rcases h.isNatural p with ⟨e, he, hpe, -⟩ | ⟨a, e, he, hpe, hCe⟩
  · exact absurd (mem_support.2 ⟨e, he, hpe⟩) hp.1
  have he' := isIsoChart_iff.1 he
  have htype : ∀ x ∈ e.source, BTZType.HasType (alpha a) x := fun x hx =>
    hasType_iff_embedsIn.2 ⟨a, rfl, embedsIn_iff_exists_isAEChart.2 ⟨e, he', hx⟩⟩
  have ha0 : alpha a = 0 := (htype p hpe).unique hp.1 hp.2
  obtain rfl : a = none := by
    rcases a with _ | θ
    · rfl
    · exact absurd ha0 θ.2.ne'
  set g : OpenPartialHomeomorph M Causal.E0 := e.trans (modelIso none).toOpenPartialHomeomorph with hg
  have hgs : g.source = e.source := by simp [hg]
  have hgC : Causal.ChartIso C Causal.E0.causality g := E0.chartIso_trans hCe (chartIso_modelIso none)
  have hreg : ∀ x ∈ e.source, (x ∈ Reg 𝐆 𝐗 M ↔ (g x).2 ≠ 0) := fun x hx => (he'.mem_reg_iff hx).trans (E0.mem_reg_iff_toPaper (e x))
  have hp0 : (g p).2 = 0 := not_not.1 fun hn => hp.1 ((hreg p hpe).2 hn)
  have hpg : p ∈ g.source := hgs ▸ hpe
  -- the axis above `p`
  have hax : g p = ((g p).1, 0) := Prod.ext rfl hp0
  have hlim : Tendsto (fun t : ℝ => (((g p).1 + t, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 (g p)) := by
    have : Continuous fun t : ℝ => (((g p).1 + t, 0) : ℝ × ℂ) := by fun_prop
    have h1 := this.tendsto 0
    simp only [add_zero] at h1
    rwa [← hax] at h1
  have hN : g.target ∩ g.symm ⁻¹' V ∈ 𝓝 (g p) := inter_mem (g.open_target.mem_nhds (g.map_source hpg))
    ((g.continuousAt_symm (g.map_source hpg)).preimage_mem_nhds (by rwa [g.left_inv hpg]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually hN)
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ δ / 2 → (((g p).1 + t, 0) : ℝ × ℂ) ∈ g.target ∩ g.symm ⁻¹' V := fun t h0 h1 =>
    hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; linarith)
  have hz := hseg (δ / 2) (by linarith) le_rfl
  set z := g.symm ((g p).1 + δ / 2, 0) with hzdef
  have hzs : z ∈ g.source := g.map_target hz.1
  have hgz : g z = ((g p).1 + δ / 2, 0) := g.right_inv hz.1
  refine ⟨z, hz.2, ⟨fun hr => (hreg z (hgs ▸ hzs)).1 hr (by rw [hgz]), ha0 ▸ htype z (hgs ▸ hzs)⟩, ?_, fun hzp => ?_⟩
  · set U : Opens M := ⟨g.source, g.open_source⟩
    refine C.le_mono le_top (((hgC U le_rfl p hpg z hzs).1).2 ?_)
    rw [hgz, hax]
    refine E0Spear.le_vertical (by simp only; linarith) fun s hs => ?_
    have h1 := (hseg (s * (δ / 2)) (by have := hs.1; positivity) (by nlinarith [hs.1, hs.2])).1
    show _ ∈ (Causal.chartImage g U : Set Causal.E0)
    rw [Causal.coe_chartImage]
    refine ⟨g.symm ((g p).1 + s * (δ / 2), 0), ⟨g.map_target h1, g.map_target h1⟩, ?_⟩
    rw [g.right_inv h1]
    simp only [add_sub_cancel_left]
  · have h1 := congrArg Prod.fst (hgz.symm.trans (congrArg g hzp))
    simp only at h1
    linarith

/-- **The diamonds `J(q', yₙ)` of a decreasing sequence `yₙ → q'` enter every neighbourhood of `q'`** (l.980), in a globally hyperbolic spacetime. -/
theorem exists_diamond_subset {N : Type v} [TopologicalSpace N] [T2Space N] {D : Causal.Causality N} (hT : D.Tarentin) (hG : D.GloballyHyperbolic) {y : ℕ → N}
    {q' : N} (hanti : ∀ m n, m ≤ n → D.le ⊤ (y n) (y m)) (hlim : Tendsto y atTop (𝓝 q')) {O : Set N} (hO : O ∈ 𝓝 q') :
    ∃ n, D.diamond ⊤ q' (y n) ⊆ O := by
  have hsub : ∀ m n, m ≤ n → D.diamond ⊤ q' (y n) ⊆ D.diamond ⊤ q' (y m) := fun m n hmn x hx =>
    Causal.Causality.mem_diamond.2 ⟨(Causal.Causality.mem_diamond.1 hx).1, D.le_trans (Causal.Causality.mem_diamond.1 hx).2 (hanti m n hmn)⟩
  have hint : ⋂ n, D.diamond ⊤ q' (y n) ⊆ interior O := by
    intro x hx
    have h1 := fun n => Causal.Causality.mem_diamond.1 (mem_iInter.1 hx n)
    have h2 : D.le ⊤ x q' := Causal.Precausality.mem_Jplus_singleton.1
      ((hG.isClosed_Jplus_singleton hT x).mem_of_tendsto hlim (Eventually.of_forall fun n => Causal.Precausality.mem_Jplus_singleton.2 (h1 n).2))
    rw [hG.1 h2 (h1 0).1]
    exact mem_interior_iff_mem_nhds.2 hO
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (V := fun n => D.diamond ⊤ q' (y n))
    (directed_of_isDirected_le fun m n hmn => hsub m n hmn) (fun n => hG.2 _ _) (fun n => (hG.2 _ _).isClosed) (U := interior O)
    fun x hx => isOpen_interior.mem_nhds (hint hx)
  exact ⟨n, hn.trans interior_subset⟩

end Rel

/-! ## 2. The graph of `j ∘ i⁻¹` is closed (l.957–988) -/

section Graph

variable {M₀ : EGeZeroMfd.{u}} {M₁ : EGeZeroMfd.{v}} {M₂ : EGeZeroMfd.{w}} {i : M₀ → M₁} {j : M₀ → M₂}

/-- Around a point `z` that has a neighbourhood that embeds in `Q`, the inverse of the chart: a connected open set `P` of `Q` with an open embedding
`P → M₁`, an a.e. morphism, with its values in a given neighbourhood of `z`, and that has `z` for a value. -/
theorem exists_inverse_chart {M : EGeZeroMfd.{v}} {Q : Type w} [TopologicalSpace Q] [LocallyConnectedSpace Q] [SingularGXStructure 𝐆 𝐗 Q] {z : M}
    (h : BTZType.EmbedsIn 𝐆 𝐗 Q z) {W : Set M} (hW : W ∈ 𝓝 z) : ∃ (P : Opens Q) (m : P → M) (y : P), IsConnected (P : Set Q) ∧ IsOpenEmbedding m ∧
      IsAEMorphism 𝐆 𝐗 m ∧ m y = z ∧ ∀ x, m x ∈ W := by
  obtain ⟨U, hzU, l, hl, hla⟩ := h
  set K : Opens Q := ⟨range l, hl.isOpen_range⟩ with hK
  set κ : U ≃ₜ K := hl.isEmbedding.toHomeomorph with hκdef
  haveI : LocallyConnectedSpace U := U.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  haveI : LocallyConnectedSpace K := K.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hκ : IsAEMorphism 𝐆 𝐗 (κ : U → K) := isAEMorphism_of_val_comp K hla
  set m : K → M := Subtype.val ∘ κ.symm with hm
  have hma : IsAEMorphism 𝐆 𝐗 m := (isAEMorphism_opensSingular_val U).comp hκ.symm_of_homeomorph
  have hmo : IsOpenEmbedding m := U.isOpen.isOpenEmbedding_subtypeVal.comp κ.symm.isOpenEmbedding
  have hmk : m (κ ⟨z, hzU⟩) = z := by rw [hm, comp_apply, κ.symm_apply_apply]
  set O : Set Q := Subtype.val '' (m ⁻¹' interior W) with hO
  have hOo : IsOpen O := K.isOpen.isOpenMap_subtype_val _ (isOpen_interior.preimage hmo.continuous)
  have hzO : (κ ⟨z, hzU⟩ : Q) ∈ O := ⟨κ ⟨z, hzU⟩, by rw [mem_preimage, hmk]; exact mem_interior_iff_mem_nhds.2 hW, rfl⟩
  set P : Opens Q := ⟨connectedComponentIn O (κ ⟨z, hzU⟩), hOo.connectedComponentIn⟩ with hP
  have hPO : (P : Set Q) ⊆ O := connectedComponentIn_subset _ _
  have hPK : P ≤ K := fun p hp => by obtain ⟨q, -, rfl⟩ := hPO hp; exact q.2
  haveI : LocallyConnectedSpace P := P.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  refine ⟨P, fun p => m ⟨p, hPK p.2⟩, ⟨κ ⟨z, hzU⟩, mem_connectedComponentIn hzO⟩, isConnected_connectedComponentIn_iff.2 hzO,
    hmo.comp (isOpenEmbedding_opensInclusion hPK), hma.comp (isAEMorphism_opensInclusion hPK), hmk, fun p => ?_⟩
  obtain ⟨q, hq, hqp⟩ := hPO p.2
  have : (⟨p, hPK p.2⟩ : K) = q := Subtype.ext hqp.symm
  show m _ ∈ W
  rw [this]; exact interior_subset hq

/-- **`j ∘ i⁻¹` read in charts at regular points** (the map `f` of l.981): for a space `T` without singular point and an open embedding `n : T → M₁`, an a.e.
morphism with `j (i⁻¹ (n x)) ∈ V` for each `x`, the map `k ∘ j ∘ i⁻¹ ∘ n` is an injective `𝕄`-morphism. -/
theorem exists_read (hi : EGeZeroExtensions.IsBTZEmbedding i) (hj : IsOpenEmbedding j) (hja : IsAEMorphism 𝐆 𝐗 j) {T : Type z} [TopologicalSpace T]
    [LocallyConnectedSpace T] [SingularGXStructure 𝐆 𝐗 T] (hT : Reg 𝐆 𝐗 T = univ) {n : T → M₁} (hno : IsOpenEmbedding n) (hna : IsAEMorphism 𝐆 𝐗 n)
    {V : Opens M₂} (hV : ∀ x m, i m = n x → i m ∉ singType M₁ 0 → j m ∈ V) {Q : Type y} [TopologicalSpace Q] [SingularGXStructure 𝐆 𝐗 Q] {k : V → Q}
    (hk : IsOpenEmbedding k) (hka : IsAEMorphism 𝐆 𝐗 k) : ∃ φ : T → Q, IsomStrong.IsEMorphism φ ∧ Injective φ := by
  haveI : LocallyConnectedSpace V := V.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hnreg : ∀ p, n p ∈ Reg 𝐆 𝐗 M₁ := fun p =>
    (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding hno hna p).2 (hT ▸ mem_univ p)
  obtain ⟨g, hga, hgn⟩ := exists_factor hi.isOpenEmbedding hi.2 hna (by rintro _ ⟨p, rfl⟩; exact hi.reg_subset_range (hnreg p))
  have hgn' : ∀ p, i (g p) = n p := congrFun hgn
  have hgr : ∀ p, i (g p) ∈ Reg 𝐆 𝐗 M₁ := fun p => by rw [hgn']; exact hnreg p
  have hgV : ∀ p, j (g p) ∈ V := fun p => hV p _ (hgn' p) fun h => h.1 (hgr p)
  let θ : T → V := fun p => ⟨j (g p), hgV p⟩
  have hθ : IsAEMorphism 𝐆 𝐗 θ := isAEMorphism_of_val_comp V (hja.comp hga)
  refine ⟨k ∘ θ, (IsomStrong.isEMorphism_iff hT).2 ⟨hka.comp hθ, fun p => ?_⟩, fun p q h => ?_⟩
  · refine (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding hk hka (θ p)).2 ?_
    rw [reg_opensSingular]
    exact (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding hj hja (g p)).2 (hi.mem_reg_iff.1 (hgr p))
  · have h1 : θ p = θ q := hk.injective h
    have h2 : g p = g q := hj.injective (congrArg Subtype.val h1)
    exact hno.injective ((hgn' p).symm.trans ((congrArg i h2).trans (hgn' q)))

/-- **The chart step** (l.979–983). If `f = j ∘ i⁻¹` sends the points of `i(M₀)` of a neighbourhood `W` of a BTZ point `z` of `M₁` in a neighbourhood `V` of
`q'` that embeds in `𝔼_b`, then `b = 0`: read in the charts `f` is an injective morphism `reg(P) → 𝔼_b`, `P` a neighbourhood of a point of the axis of
`𝔼₀`, and `btzprop:isom_strong` applies. The points of `W ∖ sing₀(M₁)` are in `i(M₀)`. -/
theorem index_eq_none (hi : EGeZeroExtensions.IsBTZEmbedding i) (hj : IsOpenEmbedding j) (hja : IsAEMorphism 𝐆 𝐗 j) {z : M₁} (hz : z ∈ singType M₁ 0)
    {W : Set M₁} (hW : W ∈ 𝓝 z) {V : Opens M₂} (hWV : ∀ m, i m ∈ W → i m ∉ singType M₁ 0 → j m ∈ V) {b : AIdx} {k : V → EAll b}
    (hk : IsOpenEmbedding k) (hka : IsAEMorphism 𝐆 𝐗 k) : b = none := by
  have hz0 : BTZType.EmbedsIn 𝐆 𝐗 (EAll none) z := by
    rcases hz.2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (lt_irrefl _)
  obtain ⟨P, m, y, hPc, hmo, hma, hmy, hmW⟩ := exists_inverse_chart hz0 hW
  have hy : (y : EAll none) ∉ Reg 𝐆 𝐗 (EAll none) := fun h => hz.1 (by
    have h1 : y ∈ Reg 𝐆 𝐗 P := by rw [reg_opensSingular]; exact h
    rw [← hmy]; exact (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding hmo hma y).2 h1)
  have hRP : IsomStrong.regOpens P ≤ P := fun p hp => hp.1
  haveI : LocallyConnectedSpace (IsomStrong.regOpens P) := (IsomStrong.regOpens P).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  obtain ⟨φ, hφ, hφi⟩ := exists_read hi hj hja (IsomStrong.reg_regOpens P) (hmo.comp (isOpenEmbedding_opensInclusion hRP))
    (hma.comp (isAEMorphism_opensInclusion hRP)) (V := V) (fun x n hn hS => hWV n (by rw [hn]; exact hmW _) hS) hk hka
  obtain ⟨h, -⟩ := IsomStrong.isom_strong_index (by simp [twoPi]) P hPc ⟨_, y.2, hy⟩ φ hφ hφi
  exact h.symm

/-- **A pair `(p, q)` in the closure of the graph of `j ∘ i⁻¹` is in the graph** (l.957–988). -/
theorem mem_graph_of_mem_closure (hi : EGeZeroExtensions.IsBTZEmbedding i) (hj : IsEmbedding j) (hja : IsAEMorphism 𝐆 𝐗 j) {C₂ : Causal.Causality M₂} (hC₂ : IsSpacetime C₂)
    (hG : C₂.GloballyHyperbolic) (h0 : singType M₂ 0 ⊆ j '' singType M₀ 0) {p : M₁} {q : M₂} (hpq : (p, q) ∈ closure (Gluing.graph i j)) :
    (p, q) ∈ Gluing.graph i j := by
  have hjo : IsOpenEmbedding j := (isEmbedding_iff_injective M₀.isEManifold M₂.isEManifold hja).2.2 hj.injective
  have hio := hi.isOpenEmbedding
  have hcl : ∀ U ∈ 𝓝 p, ∀ V ∈ 𝓝 q, ∃ m, i m ∈ U ∧ j m ∈ V := by
    intro U hU V hV
    obtain ⟨_, ⟨h1, h2⟩, m, rfl⟩ := mem_closure_iff_nhds.1 hpq _ (prod_mem_nhds hU hV)
    exact ⟨m, h1, h2⟩
  by_cases hp : p ∈ range i
  · -- `p = i m`: then `q = j m`, by continuity
    obtain ⟨m, rfl⟩ := hp
    refine ⟨m, Prod.ext rfl ?_⟩
    show j m = q
    by_contra hne
    obtain ⟨V₁, V₂, hV₁, hV₂, h1, h2, hdis⟩ := t2_separation hne
    obtain ⟨m', ⟨m'', hm'', hmm⟩, hmV⟩ := hcl _ (hio.image_mem_nhds.2 (hjo.continuous.continuousAt.preimage_mem_nhds (hV₁.mem_nhds h1))) _ (hV₂.mem_nhds h2)
    rw [hio.injective hmm] at hm''
    exact Set.disjoint_left.1 hdis hm'' hmV
  exfalso
  have hpS : p ∈ singType M₁ 0 := hi.3 hp
  obtain ⟨C₀, hC₀, -⟩ := M₀.existsUnique_isSpacetime
  obtain ⟨C₁, hC₁, -⟩ := M₁.existsUnique_isSpacetime
  have hS₁ := singularFlatAxioms hC₁
  have hT := (singularFlatAxioms hC₂).tarentin
  -- `j ∘ i⁻¹` keeps `≪`
  have hlt : ∀ a b, C₁.lt ⊤ (i a) (i b) → C₂.lt ⊤ (j a) (j b) := fun a b h =>
    lt_image hC₀ hC₂ hja hjo (lt_of_lt_of_btz hC₀ hC₁ hi.2 hio hi.3 h)
  -- a cluster value of `j ∘ i⁻¹` at `p` is before `j m`, for `p ≪ i m`
  have hbelow : ∀ r : M₂, (∀ U ∈ 𝓝 p, ∀ V ∈ 𝓝 r, ∃ m, i m ∈ U ∧ j m ∈ V) → ∀ m, C₁.lt ⊤ p (i m) → C₂.le ⊤ r (j m) := by
    intro r hr m hpm
    refine Causal.Precausality.mem_Jminus_singleton.1 ((hG.isClosed_Jminus_singleton hT (j m)).closure_subset (mem_closure_iff_nhds.2 fun V hV => ?_))
    obtain ⟨a, ha, haV⟩ := hr _ (C₁.isOpen_Iminus.mem_nhds (Causal.Precausality.mem_Iminus_singleton.2 hpm)) V hV
    exact ⟨j a, haV, Causal.Precausality.mem_Jminus_singleton.2 (C₂.le_of_lt (hlt a m (Causal.Precausality.mem_Iminus_singleton.1 ha)))⟩
  -- a decreasing sequence `i (bₙ) → p`
  haveI := hS₁.metrizable
  obtain ⟨x, hpx, -⟩ := E0AbsMax.exists_lt_notMem_sing hS₁ p
  obtain ⟨u, -, hu, hpu, hulim⟩ := Causal.Causality.exists_seq_lt_tendsto_of_mem_Zplus (hS₁.mem_Zplus p) hpx
  have hur : ∀ n, u n ∈ range i := fun n => by_contra fun h => E0AbsMax.notMem_sing_of_lt hS₁ (hpu n) (hi.3 h)
  choose c hc using hur
  obtain rfl : u = i ∘ c := funext fun n => (hc n).symm
  have hanti : ∀ m n, m ≤ n → C₂.le ⊤ (j (c n)) (j (c m)) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact C₂.le_refl trivial
    | succ n _ ih => exact C₂.le_trans (C₂.le_of_lt (hlt _ _ (hu n))) ih
  -- the limit `q'` of `j (bₙ)`
  obtain ⟨q', hq', hq'le⟩ := Causal.SingularBTZExample.exists_tendsto_atTop_dual hG.1
    (Causal.Causality.CausallyCompact.isClosed_le hT hG.2) (hG.2 q (j (c 0))) (x := fun n => j (c n))
    (Eventually.of_forall fun n => Causal.Causality.mem_diamond.2 ⟨hbelow q hcl _ (hpu n), hanti 0 n n.zero_le⟩) hanti
  have hcl' : ∀ U ∈ 𝓝 p, ∀ V ∈ 𝓝 q', ∃ m, i m ∈ U ∧ j m ∈ V := fun U hU V hV =>
    let ⟨n, h1, h2⟩ := ((hulim.eventually hU).and (hq'.eventually hV)).exists
    ⟨c n, h1, h2⟩
  -- a chart at `q'`; at a regular point take the one in `𝔼_{2π}`
  obtain ⟨b, ⟨V, hq'V, k, hk, hka⟩, hb⟩ : ∃ b : AIdx, BTZType.EmbedsIn 𝐆 𝐗 (EAll b) q' ∧ (b = none → q' ∈ singType M₂ 0) := by
    by_cases hr : q' ∈ Reg 𝐆 𝐗 M₂
    · exact ⟨twoPi, embedsIn_of_mem_reg hr twoPi, fun h => by simp [twoPi] at h⟩
    · obtain ⟨b, hb⟩ := exists_embedsIn M₂.isEManifold q'
      exact ⟨b, hb, by rintro rfl; exact ⟨hr, hasType_of_embedsIn hb⟩⟩
  obtain ⟨n, hn⟩ := exists_diamond_subset hT hG hanti hq' (V.isOpen.mem_nhds hq'V)
  -- a BTZ point `z` after `p`, in the past of `i (bₙ)`
  obtain ⟨z, hzI, hzS, hpz, hzp⟩ := exists_sing_above hC₁ hpS (C₁.isOpen_Iminus.mem_nhds (Causal.Precausality.mem_Iminus_singleton.2 (hpu n)))
  obtain ⟨W, hW, hWI⟩ := E0AbsMax.exists_nhds_diff_sing_subset_Iplus hS₁ hpS hzS hpz hzp.symm
  have hbn := index_eq_none hi hjo hja hzS (inter_mem hW (C₁.isOpen_Iminus.mem_nhds hzI)) (V := V) (fun m hm hmS =>
    hn (Causal.Causality.mem_diamond.2 ⟨hbelow q' hcl' m (Causal.Precausality.mem_Iplus_singleton.1 (hWI ⟨hm.1, hmS⟩)),
      C₂.le_of_lt (hlt _ _ (Causal.Precausality.mem_Iminus_singleton.1 hm.2))⟩)) hk hka
  -- `q'` is a BTZ point, so it is in `j(M₀)`, and `p` in `i(M₀)`
  obtain ⟨m, -, rfl⟩ := h0 (hb hbn)
  exact hp ⟨m, tendsto_nhds_unique ((hio.continuous.tendsto m).comp (hjo.isInducing.tendsto_nhds_iff.2 hq')) hulim⟩

end Graph

/-! ## 3. The `𝔼_{≥0}`-structure of the glued space -/

section Structure

variable {M₀ : EGeZeroMfd.{u}} {M₁ : EGeZeroMfd.{v}} {M₂ : EGeZeroMfd.{w}} {i : M₀ → M₁} {j : M₀ → M₂}

/-- Near each point an `𝔼_{≥0}`-manifold has a chart in a model. -/
theorem exists_modelChart (M : EGeZeroMfd.{u}) (x : M) : ∃ (a : AIdx) (e : OpenPartialHomeomorph M (EAll a)), Causal.IsAEChart 𝐆 𝐗 e ∧ x ∈ e.source :=
  (exists_embedsIn M.isEManifold x).imp fun _ h => embedsIn_iff_exists_isAEChart.1 h

/-- A chart which is an open embedding is an a.e. morphism. -/
theorem isAEMorphism_of_isAEChart {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N]
    [SingularGXStructure 𝐆 𝐗 N] {f : M → N} (hf : Continuous f) {e : OpenPartialHomeomorph M N} (he : Causal.IsAEChart 𝐆 𝐗 e) (hs : e.source = univ)
    (hfe : ∀ x, e x = f x) : IsAEMorphism 𝐆 𝐗 f := by
  refine isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 N).1 hf (isPortly_reg 𝐆 𝐗 M) fun x hx => ?_
  have hxs : x ∈ e.source := hs ▸ mem_univ x
  have h1 : f x ∈ Reg 𝐆 𝐗 N := by rw [← hfe]; exact (he.mem_reg_iff hxs).1 hx
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
  obtain ⟨c', hc', hxc'⟩ := mem_support.1 h1
  obtain ⟨g, hg⟩ := he.regularOn.exists_smul_eq x ⟨hxs, hx⟩ c hc c' hc' hxc (by rwa [hfe])
  exact ⟨c, hc, c', hc', hxc, hxc', g, hg.mono fun y hy => by rw [← hfe]; exact hy⟩

/-- The change from a piece to itself. -/
theorem isAEChart_self {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] [Nonempty M] {Z : Type z} [TopologicalSpace Z] {f : M → Z}
    (hf : IsOpenEmbedding f) : Causal.IsAEChart 𝐆 𝐗 ((hf.toOpenPartialHomeomorph f).trans (hf.toOpenPartialHomeomorph f).symm) :=
  Causal.isAEChart_of_locally fun x _ => ⟨_, Causal.isAEChart_refl, mem_univ x, Eventually.of_forall fun _ => hf.toOpenPartialHomeomorph_left_inv⟩

/-- **The change from `M₁` to `M₂`** is `j ∘ i⁻¹`, an isomorphism of `i(M₀)` onto `j(M₀)`. -/
theorem isAEChart_change [Nonempty M₁] [Nonempty M₂] (hi : IsOpenEmbedding i) (hia : IsAEMorphism 𝐆 𝐗 i) (hj : IsOpenEmbedding j)
    (hja : IsAEMorphism 𝐆 𝐗 j) : Causal.IsAEChart 𝐆 𝐗 (((Gluing.isOpenEmbedding_ι₁ hi hj).toOpenPartialHomeomorph _).trans
      ((Gluing.isOpenEmbedding_ι₂ hi hj).toOpenPartialHomeomorph _).symm) := by
  refine Causal.isAEChart_of_locally fun x hx => ?_
  have hx' : Gluing.ι₁ i j x ∈ range (Gluing.ι₂ i j) := by simpa using hx
  obtain ⟨y, hy⟩ := hx'
  obtain ⟨m, rfl, -⟩ := (Gluing.ι₁_eq_ι₂_iff hi.injective hj.injective).1 hy.symm
  haveI : Nonempty M₀ := ⟨m⟩
  refine ⟨(hi.toOpenPartialHomeomorph i).symm.trans (hj.toOpenPartialHomeomorph j), (isAEChart_of_isOpenEmbedding hia hi rfl).symm.trans
    (isAEChart_of_isOpenEmbedding hja hj rfl), by simp, ?_⟩
  filter_upwards [hi.isOpen_range.mem_nhds (mem_range_self m)] with y hy
  obtain ⟨n, rfl⟩ := hy
  show ((Gluing.isOpenEmbedding_ι₂ hi hj).toOpenPartialHomeomorph _).symm (Gluing.ι₁ i j (i n)) = j ((hi.toOpenPartialHomeomorph i).symm (i n))
  rw [Gluing.ι₁_j₁, (Gluing.isOpenEmbedding_ι₂ hi hj).toOpenPartialHomeomorph_left_inv, hi.toOpenPartialHomeomorph_left_inv]

/-- An open embedding `f : M → Z` whose inverse, read in charts of `M` in models around each point, gives charts of `Z`, is an a.e. morphism. -/
theorem isAEMorphism_piece {M : EGeZeroMfd.{u}} {Z : Type z} [TopologicalSpace Z] [SingularGXStructure 𝐆 𝐗 Z] {f : M → Z} (hf : IsOpenEmbedding f)
    (h : ∀ (_ : Nonempty M) (x : M), ∃ (a : AIdx) (e : OpenPartialHomeomorph M (EAll a)), Causal.IsAEChart 𝐆 𝐗 e ∧ x ∈ e.source ∧
      Causal.IsAEChart 𝐆 𝐗 ((hf.toOpenPartialHomeomorph f).symm.trans e)) : IsAEMorphism 𝐆 𝐗 f := by
  by_cases hne : Nonempty M
  · refine isAEMorphism_of_isAEChart hf.continuous (e := hf.toOpenPartialHomeomorph f) ?_ (by simp) fun _ => rfl
    refine Causal.isAEChart_of_locally fun x _ => ?_
    obtain ⟨a, e, he, hx, hZ⟩ := h hne x
    refine ⟨e.trans ((hf.toOpenPartialHomeomorph f).symm.trans e).symm, he.trans hZ.symm, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hx, by simp [hx]⟩
    · filter_upwards [e.open_source.mem_nhds hx] with y hy
      show f y = f (e.symm (e y))
      rw [e.left_inv hy]
  · haveI := not_nonempty_iff.1 hne
    exact isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 Z).1 hf.continuous (isPortly_reg 𝐆 𝐗 M)
      fun x _ => isEmptyElim x

/-- Two charts `e`, `e'` of the pieces, read in `Z`: their change is an isomorphism if that of the pieces is. -/
theorem isAEChart_changes {A B : Type} {M : Type u} {N : Type v} {Z : Type z} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace Z] [SingularGXStructure 𝐆 𝐗 A] [SingularGXStructure 𝐆 𝐗 B] [SingularGXStructure 𝐆 𝐗 M]
    [SingularGXStructure 𝐆 𝐗 N] {Q : OpenPartialHomeomorph M Z} {Q' : OpenPartialHomeomorph N Z} {e : OpenPartialHomeomorph M A}
    {e' : OpenPartialHomeomorph N B} (hQ : Causal.IsAEChart 𝐆 𝐗 (Q.trans Q'.symm)) (he : Causal.IsAEChart 𝐆 𝐗 e) (he' : Causal.IsAEChart 𝐆 𝐗 e') :
    Causal.IsAEChart 𝐆 𝐗 ((Q.symm.trans e).symm.trans (Q'.symm.trans e')) := by
  have : (Q.symm.trans e).symm.trans (Q'.symm.trans e') = (e.symm.trans (Q.trans Q'.symm)).trans e' := by
    simp only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc]
  rw [this]
  exact (he.symm.trans hQ).trans he'

/-- A chart of `M` at `x` in a model. -/
noncomputable def mChart (M : EGeZeroMfd.{u}) (x : M) : OpenPartialHomeomorph M (EAll (exists_modelChart M x).choose) :=
  (exists_modelChart M x).choose_spec.choose

/-- It is a chart. -/
theorem isAEChart_mChart (M : EGeZeroMfd.{u}) (x : M) : Causal.IsAEChart 𝐆 𝐗 (mChart M x) := (exists_modelChart M x).choose_spec.choose_spec.1

/-- Its source contains `x`. -/
theorem mem_mChart (M : EGeZeroMfd.{u}) (x : M) : x ∈ (mChart M x).source := (exists_modelChart M x).choose_spec.choose_spec.2

/-- The model of the chart of `M₃` at the image of a point of `M₁ ⊔ M₂`. -/
noncomputable def gIdx (M₁ : EGeZeroMfd.{v}) (M₂ : EGeZeroMfd.{w}) : M₁ ⊕ M₂ → AIdx :=
  Sum.elim (fun x => (exists_modelChart M₁ x).choose) fun y => (exists_modelChart M₂ y).choose

/-- The chart of `M₃` at the image of a point of `M₁ ⊔ M₂`: that of `M₁` or of `M₂`. -/
noncomputable def gChart (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) : ∀ t : M₁ ⊕ M₂, OpenPartialHomeomorph (Gluing i j) (EAll (gIdx M₁ M₂ t))
  | Sum.inl x => haveI : Nonempty M₁ := ⟨x⟩; ((Gluing.isOpenEmbedding_ι₁ hi hj).toOpenPartialHomeomorph _).symm.trans (mChart M₁ x)
  | Sum.inr y => haveI : Nonempty M₂ := ⟨y⟩; ((Gluing.isOpenEmbedding_ι₂ hi hj).toOpenPartialHomeomorph _).symm.trans (mChart M₂ y)

/-- These charts cover `M₃`. -/
theorem exists_mem_gChart (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) (t : Gluing i j) : ∃ x, t ∈ (gChart hi hj x).source := by
  rcases Gluing.exists_ι t with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · haveI : Nonempty M₁ := ⟨x⟩
    refine ⟨Sum.inl x, ?_⟩
    show _ ∈ (((Gluing.isOpenEmbedding_ι₁ hi hj).toOpenPartialHomeomorph _).symm.trans (mChart M₁ x)).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    rw [mem_preimage, (Gluing.isOpenEmbedding_ι₁ hi hj).toOpenPartialHomeomorph_left_inv]; exact mem_mChart M₁ x
  · haveI : Nonempty M₂ := ⟨y⟩
    refine ⟨Sum.inr y, ?_⟩
    show _ ∈ (((Gluing.isOpenEmbedding_ι₂ hi hj).toOpenPartialHomeomorph _).symm.trans (mChart M₂ y)).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    rw [mem_preimage, (Gluing.isOpenEmbedding_ι₂ hi hj).toOpenPartialHomeomorph_left_inv]; exact mem_mChart M₂ y

/-- The changes of these charts are a.e. isomorphisms. -/
theorem isAEChart_gChart (hi : IsOpenEmbedding i) (hia : IsAEMorphism 𝐆 𝐗 i) (hj : IsOpenEmbedding j) (hja : IsAEMorphism 𝐆 𝐗 j) (s t : M₁ ⊕ M₂) :
    Causal.IsAEChart 𝐆 𝐗 ((gChart hi hj s).symm.trans (gChart hi hj t)) := by
  rcases s with x | x <;> rcases t with y | y
  · haveI : Nonempty M₁ := ⟨x⟩
    exact isAEChart_changes (isAEChart_self _) (isAEChart_mChart M₁ x) (isAEChart_mChart M₁ y)
  · haveI : Nonempty M₁ := ⟨x⟩
    haveI : Nonempty M₂ := ⟨y⟩
    exact isAEChart_changes (isAEChart_change hi hia hj hja) (isAEChart_mChart M₁ x) (isAEChart_mChart M₂ y)
  · haveI : Nonempty M₂ := ⟨x⟩
    haveI : Nonempty M₁ := ⟨y⟩
    refine isAEChart_changes ?_ (isAEChart_mChart M₂ x) (isAEChart_mChart M₁ y)
    have := (isAEChart_change hi hia hj hja).symm
    rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm] at this
  · haveI : Nonempty M₂ := ⟨x⟩
    exact isAEChart_changes (isAEChart_self _) (isAEChart_mChart M₂ x) (isAEChart_mChart M₂ y)

/-- **At most one structure on `M₃` makes `π₁` and `π₂` a.e. morphisms.** -/
theorem structure_unique (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j) {s s' : SingularGXStructure 𝐆 𝐗 (Gluing i j)}
    (h : letI := s; IsAEMorphism 𝐆 𝐗 (Gluing.ι₁ i j) ∧ IsAEMorphism 𝐆 𝐗 (Gluing.ι₂ i j))
    (h' : letI := s'; IsAEMorphism 𝐆 𝐗 (Gluing.ι₁ i j) ∧ IsAEMorphism 𝐆 𝐗 (Gluing.ι₂ i j)) : s = s' := by
  have key : ∀ r : SingularGXStructure 𝐆 𝐗 (Gluing i j), (letI := r; IsAEMorphism 𝐆 𝐗 (Gluing.ι₁ i j) ∧ IsAEMorphism 𝐆 𝐗 (Gluing.ι₂ i j)) →
      letI := r; ∀ t, Causal.IsAEChart 𝐆 𝐗 (gChart hi hj t) := by
    rintro r ⟨h1, h2⟩ (x | x)
    · haveI : Nonempty M₁ := ⟨x⟩
      exact (isAEChart_of_isOpenEmbedding h1 (Gluing.isOpenEmbedding_ι₁ hi hj) (e := (Gluing.isOpenEmbedding_ι₁ hi hj).toOpenPartialHomeomorph _)
        rfl).symm.trans (isAEChart_mChart M₁ x)
    · haveI : Nonempty M₂ := ⟨x⟩
      exact (isAEChart_of_isOpenEmbedding h2 (Gluing.isOpenEmbedding_ι₂ hi hj) (e := (Gluing.isOpenEmbedding_ι₂ hi hj).toOpenPartialHomeomorph _)
        rfl).symm.trans (isAEChart_mChart M₂ x)
  exact (strEquiv 𝐆 𝐗 (Gluing i j)).injective (Causal.singularGXStructure_ext_of_charts (G := 𝐆) (X := 𝐗) (gChart hi hj) (exists_mem_gChart hi hj)
    (key s h) (key s' h'))

/-- **`M₃ = (M₁ ⊔ M₂)/M₀` has a structure for which `π₁` and `π₂` are a.e. morphisms, and each singular point has a type `α ≥ 0`.** For any two open
embeddings `i`, `j` that are a.e. morphisms: nothing here says that `M₃` is Hausdorff. -/
theorem exists_structure (hi : IsOpenEmbedding i) (hia : IsAEMorphism 𝐆 𝐗 i) (hj : IsOpenEmbedding j) (hja : IsAEMorphism 𝐆 𝐗 j) :
    ∃ _ : SingularGXStructure 𝐆 𝐗 (Gluing i j), BTZType.IsEManifold (Gluing i j) {α | 0 ≤ α} ∧ IsAEMorphism 𝐆 𝐗 (Gluing.ι₁ i j) ∧
      IsAEMorphism 𝐆 𝐗 (Gluing.ι₂ i j) := by
  have hcov := exists_mem_gChart hi hj
  have hch := isAEChart_gChart hi hia hj hja
  obtain ⟨S, hS⟩ := Causal.exists_singularGXStructure_of_charts_family (G := 𝐆) (X := 𝐗) (gChart hi hj) hch
    (Causal.isPortly_of_charts _ hcov hch)
  obtain ⟨s, rfl⟩ := (strEquiv 𝐆 𝐗 (Gluing i j)).surjective S
  refine ⟨s, fun t _ => ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hcov t
    exact ⟨alpha (gIdx M₁ M₂ x), alpha_nonneg _, hasType_iff_embedsIn.2 ⟨_, rfl, embedsIn_iff_exists_isAEChart.2 ⟨_, hS x, hx⟩⟩⟩
  · exact isAEMorphism_piece (Gluing.isOpenEmbedding_ι₁ hi hj) fun _ x => ⟨_, mChart M₁ x, isAEChart_mChart M₁ x, mem_mChart M₁ x, hS (Sum.inl x)⟩
  · exact isAEMorphism_piece (Gluing.isOpenEmbedding_ι₂ hi hj) fun _ x => ⟨_, mChart M₂ x, isAEChart_mChart M₂ x, mem_mChart M₂ x, hS (Sum.inr x)⟩

end Structure

/-! ## 4. `btzlem:extension_hausdorff` -/

section Main

variable {M₀ : EGeZeroMfd.{u}} {M₁ : EGeZeroMfd.{v}} {M₂ : EGeZeroMfd.{w}} {i : M₀ → M₁} {j : M₀ → M₂}

/-- **`M₃` is the push-out of `i` and `j` in the category of topological spaces** (l.944), for any `i` and `j`. -/
theorem existsUnique_desc {W : Type u} {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] {i : W → X} {j : W → Y} {Z : Type z}
    [TopologicalSpace Z] {f₁ : X → Z} {f₂ : Y → Z} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h : f₁ ∘ i = f₂ ∘ j) :
    ∃! f : Gluing i j → Z, Continuous f ∧ f ∘ Gluing.ι₁ i j = f₁ ∧ f ∘ Gluing.ι₂ i j = f₂ :=
  ⟨Gluing.desc f₁ f₂ (congrFun h), ⟨Gluing.continuous_desc h₁ h₂, rfl, rfl⟩, fun _ hf =>
    Gluing.eq_desc (j₁ := i) (j₂ := j) (h := congrFun h) (congrFun hf.2.1) (congrFun hf.2.2)⟩

/-- `btzlem:extension_hausdorff` (`BTZ_1.tex:941–953`), for all `𝔼_{≥0}`-manifolds `M₀`, `M₁`, `M₂`: `i : M₀ → M₁` a BTZ-extension, `j : M₀ → M₂` an
embedding that is an a.e. `𝕄`-morphism, `M₂` globally hyperbolic with `sing₀(M₂) = j(sing₀(M₀))`. Then `M₃ = (M₁ ⊔ M₂)/M₀` is an `𝔼_{≥0}`-manifold:
Hausdorff, second countable, with a singular `𝕄`-structure whose singular points have a type `α ≥ 0`. This structure is the only one for which `π₁` and `π₂`
are a.e. morphisms, with nothing asked of the types (`structure_unique`); `π₁` and `π₂` are embeddings, with open images, and the diagram is commutative. -/
theorem btzlem_extension_hausdorff (hi : EGeZeroExtensions.IsBTZEmbedding i) (hj : IsEmbedding j) (hja : IsAEMorphism 𝐆 𝐗 j)
    {C₂ : Causal.Causality M₂} (hC₂ : IsSpacetime C₂) (hG : C₂.GloballyHyperbolic) (h0 : singType M₂ 0 = j '' singType M₀ 0) :
    T2Space (Gluing i j) ∧ SecondCountableTopology (Gluing i j) ∧
      (∃! s : SingularGXStructure 𝐆 𝐗 (Gluing i j), letI := s; BTZType.IsEManifold (Gluing i j) {α | 0 ≤ α} ∧
        IsAEMorphism 𝐆 𝐗 (Gluing.ι₁ i j) ∧ IsAEMorphism 𝐆 𝐗 (Gluing.ι₂ i j)) ∧
      IsOpenEmbedding (Gluing.ι₁ i j) ∧ IsOpenEmbedding (Gluing.ι₂ i j) ∧ Gluing.ι₁ i j ∘ i = Gluing.ι₂ i j ∘ j := by
  have hio := hi.isOpenEmbedding
  have hjo : IsOpenEmbedding j := (isEmbedding_iff_injective M₀.isEManifold M₂.isEManifold hja).2.2 hj.injective
  refine ⟨(Gluing.t2Space_iff hio hjo).2 ⟨inferInstance, inferInstance, ?_⟩,
    isQuotientMap_quot_mk.secondCountableTopology (Gluing.isOpenMap_mk hio hjo), ?_,
    Gluing.isOpenEmbedding_ι₁ hio hjo, Gluing.isOpenEmbedding_ι₂ hio hjo, funext Gluing.ι₁_j₁⟩
  · exact closure_subset_iff_isClosed.1 fun x hx => mem_graph_of_mem_closure hi hj hja hC₂ hG h0.subset hx
  · obtain ⟨s, hs⟩ := exists_structure hio hi.2 hjo hja
    exact ⟨s, hs, fun s' hs' => structure_unique hio hjo hs'.2 hs.2⟩

/-- **`M₃` as an `𝔼_{≥0}`-manifold**: `e` is the identification of the glued space with it, `π₁ = e ∘ ι₁` is an embedding of `𝔼_{≥0}`-manifolds, and
`π₂ = e ∘ ι₂` is a BTZ-extension, since what is not in `π₂(M₂)` comes from `M₁ ∖ i(M₀)`. So the relations of `M₁` and `M₂` are those of their images
in `M₃` (`rel_range_iff`). -/
theorem exists_glued (hi : EGeZeroExtensions.IsBTZEmbedding i) (hj : IsEmbedding j) (hja : IsAEMorphism 𝐆 𝐗 j)
    {C₂ : Causal.Causality M₂} (hC₂ : IsSpacetime C₂) (hG : C₂.GloballyHyperbolic) (h0 : singType M₂ 0 = j '' singType M₀ 0) :
    ∃ (M₃ : EGeZeroMfd.{max v w}) (e : Gluing i j ≃ₜ M₃), (IsOpenEmbedding (e ∘ Gluing.ι₁ i j) ∧ IsAEMorphism 𝐆 𝐗 (e ∘ Gluing.ι₁ i j)) ∧
      EGeZeroExtensions.IsBTZEmbedding (e ∘ Gluing.ι₂ i j) := by
  obtain ⟨h1, h2, ⟨s, ⟨h3, h4, h5⟩, -⟩, h6, h7, -⟩ := btzlem_extension_hausdorff hi hj hja hC₂ hG h0
  refine ⟨⟨Gluing i j, h3⟩, Homeomorph.refl _, ⟨h6, h4⟩, h7.isEmbedding, h5, fun t ht => ?_⟩
  rcases Gluing.exists_ι t with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · refine (mem_singType_iff_of_isOpenEmbedding h4 h6).2 (hi.3 ?_)
    rintro ⟨m, rfl⟩
    exact ht ⟨j m, (Gluing.ι₁_j₁ m).symm⟩
  · exact absurd (mem_range_self y) ht

end Main

/-! ## 5. The hypothesis on `sing₀(M₂)`, and an instance -/

section Instance

/-- **Without `sing₀(M₂) = j(sing₀(M₀))` the glued space is not Hausdorff in general**: glue `M` to itself along `reg_{>0}(M)`, for `M` with a
BTZ point; that point is doubled. For `M` globally hyperbolic all the other hypotheses hold (`isBTZEmbedding_regPos`). -/
theorem doubled_line_nonHausdorff {M : EGeZeroMfd.{u}} {p : M} (hp : p ∈ singType M 0) :
    ¬ T2Space (Gluing (Subtype.val : M.opens (regPos M) → M) (Subtype.val : M.opens (regPos M) → M)) := by
  have ho : IsOpenEmbedding (Subtype.val : M.opens (regPos M) → M) := (regPos M).isOpen.isOpenEmbedding_subtypeVal
  have hd : Dense (range (Subtype.val : M.opens (regPos M) → M)) :=
    EGeZeroExtensions.IsBTZEmbedding.dense_range (M := M.opens (regPos M)) (N := M) isBTZEmbedding_regPos
  intro h
  have hG := ((Gluing.t2Space_iff ho ho).1 h).2.2
  have hpp : (p, p) ∈ closure (Gluing.graph (Subtype.val : M.opens (regPos M) → M) (Subtype.val : M.opens (regPos M) → M)) := by
    refine mem_closure_iff_nhds.2 fun W hW => ?_
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hW
    obtain ⟨_, hx, ⟨x, rfl⟩⟩ := mem_closure_iff_nhds.1 (hd p) _ (inter_mem hU hV)
    exact ⟨_, hUV ⟨hx.1, hx.2⟩, x, rfl⟩
  rw [hG.closure_eq] at hpp
  obtain ⟨x, hx⟩ := hpp
  have h1 : (x : M) = p := congrArg Prod.fst hx
  exact x.2 (h1 ▸ hp)

/-- **Instances of all the hypotheses at once**: in a globally hyperbolic `M` with a BTZ point `p` and a massive point `x`, take `M₁ = M ∖ {x}`,
`M₂ = M ∖ J⁻(p)`, `M₀ = M₁ ∩ M₂`. Neither inclusion is onto, `M₀` has BTZ points, `M₂` has the massive point `x`. -/
theorem exists_opens {M : EGeZeroMfd.{u}} {C : Causal.Causality M} (h : IsSpacetime C) (hG : C.GloballyHyperbolic) {p x : M} {α : ℝ}
    (hp : p ∈ singType M 0) (hα : α ≠ 0) (hx : x ∈ singType M α) :
    ∃ (W₁ W₂ : Opens M) (i : M.opens (W₁ ⊓ W₂) → M.opens W₁) (j : M.opens (W₁ ⊓ W₂) → M.opens W₂), EGeZeroExtensions.IsBTZEmbedding i ∧ IsEmbedding j ∧
      IsAEMorphism 𝐆 𝐗 j ∧ IsSpacetime (openCausality C W₂) ∧ (openCausality C W₂).GloballyHyperbolic ∧
      singType (M.opens W₂) 0 = j '' singType (M.opens (W₁ ⊓ W₂)) 0 ∧ ¬ Surjective i ∧ ¬ Surjective j ∧
      (singType (M.opens (W₁ ⊓ W₂)) 0).Nonempty ∧ (singType (M.opens W₂) α).Nonempty := by
  have hS := singularFlatAxioms h
  have hx0 : x ∉ singType M 0 := fun hx' => hα (hx.2.unique hx.1 hx'.2)
  have hJ : ∀ y, y ∈ C.Jminus ⊤ {p} → y ∈ singType M 0 := fun y hy =>
    hS.mem_sing_zero_of_le hp (Causal.Precausality.mem_Jminus_singleton.1 hy)
  let W₁ : Opens M := ⟨{x}ᶜ, isOpen_compl_singleton⟩
  let W₂ : Opens M := ⟨(C.Jminus ⊤ {p})ᶜ, (hG.isClosed_Jminus_singleton hS.tarentin p).isOpen_compl⟩
  have hW : ∀ (W : Opens M) {β : ℝ} (y : W), (y : M) ∈ singType M β ↔ y ∈ singType W β := fun W β y =>
    mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal
  have h₁ : W₁ ⊓ W₂ ≤ W₁ := inf_le_left
  have h₂ : W₁ ⊓ W₂ ≤ W₂ := inf_le_right
  have hconv : C.CausallyConvexIn (W₂ : Set M) ⊤ := ⟨fun _ _ => trivial, fun a ha b _ y hy hyp =>
    ha (Causal.Precausality.mem_Jminus_singleton.2 (C.le_trans (Causal.Causality.mem_diamond.1 hy).1 (Causal.Precausality.mem_Jminus_singleton.1 hyp)))⟩
  obtain ⟨z, -, hz, hpz, hzp⟩ := exists_sing_above h hp univ_mem
  have hzW₂ : z ∈ W₂ := fun hz' => hzp (hG.1 (Causal.Precausality.mem_Jminus_singleton.1 hz') hpz)
  have hzW₁ : z ∈ W₁ := fun hz' => hx0 (hz' ▸ hz)
  have hpW₁ : p ∈ W₁ := fun hp' => hx0 (hp' ▸ hp)
  have hxW₂ : x ∈ W₂ := fun hx' => hx0 (hJ x hx')
  refine ⟨W₁, W₂, fun y => ⟨y, h₁ y.2⟩, fun y => ⟨y, h₂ y.2⟩, ⟨(isOpenEmbedding_opensInclusion h₁).isEmbedding, isAEMorphism_opensInclusion h₁, ?_⟩,
    (isOpenEmbedding_opensInclusion h₂).isEmbedding, isAEMorphism_opensInclusion h₂,
    isSpacetime_opens h W₂ (hS.causallyArcConnected.absolutelyMinimalOn_all W₂),
    Causal.Causality.globallyHyperbolic_toSubtype (E0AbsMax.globallyHyperbolicOn_of_causallyConvexIn hG hS.causallyArcConnected hconv), ?_, ?_, ?_,
    ⟨⟨z, hzW₁, hzW₂⟩, (hW (W₁ ⊓ W₂) ⟨z, hzW₁, hzW₂⟩).1 hz⟩, ⟨⟨x, hxW₂⟩, (hW W₂ ⟨x, hxW₂⟩).1 hx⟩⟩
  · intro y hy
    refine (hW W₁ y).1 (hJ _ (by_contra fun hn => hy ⟨⟨y, y.2, hn⟩, rfl⟩))
  · ext y
    constructor
    · intro hy
      have hy' := (hW W₂ y).2 hy
      have hyW : (y : M) ∈ W₁ := fun he => hx0 (he ▸ hy')
      exact ⟨⟨y, hyW, y.2⟩, (hW (W₁ ⊓ W₂) ⟨y, hyW, y.2⟩).1 hy', rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hW W₂ ⟨y, h₂ y.2⟩).1 ((hW (W₁ ⊓ W₂) y).2 hy)
  · intro hs
    obtain ⟨y, hy⟩ := hs ⟨p, hpW₁⟩
    exact y.2.2 (show (y : M) ∈ C.Jminus ⊤ {p} from congrArg Subtype.val hy ▸ Causal.Precausality.mem_Jminus_singleton.2 (C.le_refl trivial))
  · intro hs
    obtain ⟨y, hy⟩ := hs ⟨x, hxW₂⟩
    exact y.2.1 (congrArg Subtype.val hy)

/-- **An instance**, for `α > 0`, `α ≠ 2π`, inside `𝔼_α ⊔ 𝔼₀`: all the hypotheses of `btzlem_extension_hausdorff`, neither `i` nor `j` onto, `M₀` with BTZ
points, `M₂` with massive points of type `α`. -/
theorem exists_instance {α : ℝ} (hα : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (M₀ M₁ M₂ : EGeZeroMfd.{0}) (i : M₀ → M₁) (j : M₀ → M₂) (C₂ : Causal.Causality M₂), EGeZeroExtensions.IsBTZEmbedding i ∧ IsEmbedding j ∧
      IsAEMorphism 𝐆 𝐗 j ∧ IsSpacetime C₂ ∧ C₂.GloballyHyperbolic ∧ singType M₂ 0 = j '' singType M₀ 0 ∧
      ¬ Surjective i ∧ ¬ Surjective j ∧ (singType M₀ 0).Nonempty ∧ (singType M₂ α).Nonempty := by
  obtain ⟨_, N, _, tN, _, sN, _, D, _, -, hD, hφ, -, -, ⟨x, hx⟩, ⟨p, hp⟩, -⟩ := EGeZeroBridge.exists_instance hα h2
  obtain ⟨W₁, W₂, i, j, hi, hj, hja, hC₂, hG, h0, hi', hj', h1, h3⟩ :=
    exists_opens (M := .ofSpacetime hD) hD hφ.globallyHyperbolic_target hp hα.ne' hx
  exact ⟨_, _, _, i, j, _, hi, hj, hja, hC₂, hG, h0, hi', hj', h1, h3⟩

end Instance

end EGeZeroGluing
end GX
