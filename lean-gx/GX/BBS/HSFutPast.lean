import GX.BBS.HSCausal
import GX.BBS.HSPositiveMass

/-!
# BBS `bbsprop:classising`, the causal clauses at the HS level: the local future and past `ℍ^±(𝔢(L))` of each type of singular line, counted

Target `T-bbs-hs-futpast` (`roadmap/roadmap.toml`; BBS layer L2 in lean-gx).
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`. Imports the strict `GX.BBS.HSCausal` (the
types `GX.LinkType`, `GX.LineType`, the classification `GX.GammaLinkCircle.HasType`, the CCC of
a Misner `𝔢(L)`) and `GX.BBS.HSPositiveMass` (the charts of `𝔢(L)` on the covering,
`GX.GammaLinkCircle.DevData.chart_eq`).

* `bbsprop:classising` — `colI_v1.tex:531` — partial (the label is marked in
  `GX.BBS.ClassisingPrinted`; its link half is in `GX.BBS.HSClassification`; here its causal clauses
  are proved at the HS level; « the local future of `x` is `e(ℍ⁺_x)` », l.1040–1042, is in
  `GX.BBS.FutPast` and `GX.BBS.FutPastConverseAll`): the assembly
  `GX.GammaLinkCircle.DevData.bbsprop_classising_futpast`; the counts
  `GX.GammaLinkCircle.DevData.hypPart_count` (`ℍ⁺(𝔢(L))` has `t.futureCount`, `ℍ⁻(𝔢(L))`
  `t.pastCount` components, `GX.LinkType.futureCount`, `GX.LineType.futureCount`); the
  definition `GX.GammaLinkCircle.DevData.hypPart`, read in the charts
  (`…mem_hypPart_iff_chart`) and at the apices (`…north_mem_hypPart_iff`, `…south_mem_hypPart_iff`);
  « space-like with no future » at `p ∈ dS²` is future BTZ-like or Misner
  (`…hypPart_true_eq_empty_iff`, `GX.exists_spacelike_noFuture_misner`).

> **Future BTZ-like singular lines:** These singularities are characterized by the property that
> it is space-like, but has no future. **Past BTZ-like singular lines:** [...] no past. [...]
> **Misner lines:** they are space-like, but have no future and no past. [...] **Light-like or
> space-like lines of degree $k \geq 4$:** [...] They have the ``unphysical'' property of admitting
> a non-connected future. (l.538–544)
>
> It is easy to see that the local future of $x$ in $e(\Sigma_{x})$, which is locally isometric to
> $M$, is the open domain $e(\HH^+_{x}) \subset e(\Sigma_{x})$. [...] the local past and the local
> future are non-empty connected open subsets, bounded by light-like geodesics. The same is true
> for a light-like or space-like singular line of degree exactly 2. On the other hand, points in a
> future BTZ-like singularity, extreme or not, have no future, and only one past component. [...]
> If $L$ has degree $k \geq 4$, then the local future of a singular point in
> $e(\mathfrak{e}(L))$ admits $k/2$ components, hence at least $2$, and the local past as well.
> [...] Points in Misner singularities have no future, and no past. (l.1040–1059)

## Main declarations (all proved, 0 `sorry`)

* **`ℍ^±(𝔢(L))`**: `GX.GammaLinkCircle.DevData.hypPart Δ b`, the image under the covering
  `(s, t) ↦ [E s, t]` (`…cov`) of the `(s, t)` whose developed point `[cos t p + sin t w(s)]`
  lies in `ℍ²₊` (`b = true`) or `ℍ²₋` (`…hypLift`); a regular point lies in it iff its value in
  any HS-chart of `𝔢(L)` does (`…mem_hypPart_iff_chart`); the apex `p̄` iff `p ∈ ℍ²±`, `−p̄` iff
  `−p ∈ ℍ²±` (apices of time-like type included).
* **Which segments `𝔢(v)` meet `ℍ²±`** (the planner's note, checked): `GX.exists_arcPt_mem_iff`,
  at a non-time-like `p`, `𝔢(v)` meets `ℍ²±` iff `v ∈ GX.hypSide p ±`; that is `i^±(ℓ(p))` at
  `p ∈ dS²` (`GX.hypSide_deSitter`) and the corrected arcs `i^± ∖ T` at a light-like `p`
  (DEC-218 (b): `GX.hypSide_bdPlus`, `GX.hypSide_bdMinus`); with the printed `i⁻` it fails on
  the tangent directions (`GX.exists_mem_iMinus_segment_not_hypMinus`). The time-like angles of a
  segment form an interval (`GX.ordConnected_arcComb`, the cone is convex).
* **Counting.** `GX.connectedComponents_equiv_of_partition` (a partition into open connected
  pieces), `GX.isPreconnected_of_fibres`; the arcs of the sides on `ℝP̃¹` (`GX.arcs_of_deSitter`,
  `GX.arcs_of_null`); `…hypPart_equiv_of_arcs`: with lifted holonomy `δ^{2m} g`, `g` fixing the
  ends of the arcs, `ℍ^±(𝔢(L))` has `m` components (the strips over `D⁻¹` of the arcs, permuted
  by `s ↦ s + 1` as `r ↦ r + m`); `…isConnected_hypPart_of_forall`, `…hypPart_eq_empty`,
  `…isConnected_hypPart_of_timelike` (a union of segments through the time-like apex).
* **The counts by type** `GX.GammaLinkCircle.DevData.hypPart_count`, every type of
  `GX.LinkType` (`trivialHolonomy` included), for every developing data; they depend on the line
  only (`GX.LinkType.futureCount_antipode`); the assembly
  `GX.GammaLinkCircle.DevData.bbsprop_classising_futpast`.
* **Instances.** `GX.exists_misner_futpast`: a Misner `𝔢(L)` with `ℍ⁺ = ℍ⁻ = ∅` and a CCC
  (`GX.GammaLinkCircle.DevData.hasCCC_iff_misner`); `GX.exists_spacelike_four_futpast`: a
  space-like circle of degree `4` with exactly `2` future and `2` past components.

## Hypothesis checklist

| BBS | here |
|---|---|
| « the local future of `x` is `e(ℍ⁺_x)` » (l.1040–1042) | ⚠ reading of record (the target): the clauses are proved for `ℍ^±(𝔢(L))`; AdS singular spacetimes and `e(Σ)` are not formalized |
| `ℍ^±_x`, « future (resp. past) time-like elements of `Σ_x` » (l.1039) | ✓ `hypPart`: chart values in `ℍ²±` (`mem_hypPart_iff_chart`), apices by `±p` |
| time-like: « non-empty connected open subsets, bounded by light-like geodesics » (l.1044–1045) | ⚠ non-empty connected proved (`isConnected_hypPart_of_timelike`); « open » at the apex proved in `GX.BBS.TimelikeCausality` (`isOpen_hypPart_all`, every `p`; T-bbs-s6-timelike-causality); « bounded by light-like geodesics » not proved: SCOPE (b) |
| degree `2`: « the same is true » (l.1046) | ⚠ connected, nonempty, open (`isOpen_hypPart`); « bounded by light-like geodesics » not proved: SCOPE (b) |
| future BTZ-like, extreme or not: « no future, only one past component » (l.1048–1049) | ✓ (the past one is open, nonempty, connected); its AdS description (l.1049–1052): SCOPE (b) |
| degree `k ≥ 4`: « `k/2` components », « the local past as well » (l.1053–1055) | ✓ exactly `k/2` (`Fin (k/2)`), so not connected; also for `trivialHolonomy k` (outside the printed list) |
| Misner: « no future, and no past » (l.1059) | ✓; its CCC: `hasCCC_iff_misner` (HSCausal) |
| « characterized by [...] space-like, but has no future » (l.538, l.539) | ⚠ taken alone, as an iff, it does not hold: Misner lines are space-like with no future too (`hypPart_true_eq_empty_iff`, `exists_spacelike_noFuture_misner`); corrected, of record DEC-332 (b): space-like with no future but a past |
| light-like `p`: `i^±` (l.828–833) | ⚠ the corrected arcs `i^± ∖ T` (DEC-218 (b)); the printed `i⁻` would put the tangent directions on the past side (`exists_mem_iMinus_segment_not_hypMinus`) |
| time-like `i^±` (l.838) | ✓ DEC-218 (a); not used: at a time-like `p` the count uses the apex |

## SCOPE (disclosed)

* **(a) The AdS level.** The proposition is about singular lines of AdS spacetimes; their local
  future is `e(ℍ⁺_x)` by l.1040–1042 (« easy to see »), which is not in this file: `GX.BBS.FutPast`
  and `GX.BBS.FutPastConverseAll`. Here the clauses are the components of `ℍ^±(𝔢(L))`, the reading of
  record of the target. The singular lines' types are those of HSClassification
  (`LinkType.toLine`, DEC-229 (a)–(d)).
* **(b) Not formalized here:** that the time-like `ℍ^±(𝔢(L))` is open at the apex (it is open off
  the apices; at a non-time-like `p`, `isOpen_hypPart`), now proved for every `p` in
  `GX.BBS.TimelikeCausality` (`isOpen_hypPart_all`, which supersedes `isOpen_hypPart`); « bounded by light-like geodesics »; the
  BTZ-like past component « isometric to the quotient of the past of a point in `AdS₃` [...]
  annulus × ℝ » (l.1049–1052); the `k/2`-branched covers of l.544 (HSDegree builds them). (Every neighbourhood of a Misner point contains a closed causal curve: `GX.MisnerNear.exists_ccc_near`.)
* **(c) Developing data.** `𝔢(L)` is built from developing data `Δ` (HSSuspension SCOPE (b));
  every count is proved for every `Δ`.
* **(d) Light-like `p` (DEC-218 (b)).** The count reads the sides of `p` as `{B(p, ·) < 0}` and
  `{B(p, ·) > 0}`: at `p ∈ ∂ℍ²₊` these are `i⁺` and `i⁻ ∖ T`, at `p ∈ ∂ℍ²₋` `i⁺ ∖ T` and `i⁻`;
  the counts themselves are statements about `𝔢(L)` and do not depend on the choice.
* **(e) Trivial holonomy** (`LinkType.trivialHolonomy k`, DEC-229 (a)): `k/2` components each,
  like the degree-`k` lines; `k = 2` is the regular link, one each.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
through `GX.BBS.IPm`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Counting connected components -/

section Components

variable {X : Type*} [TopologicalSpace X]

theorem connectedComponents_equiv_of_partition {ι : Type*} {S : Set X} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hc : ∀ i, IsConnected (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hS : ⋃ i, U i = S) : Nonempty (ConnectedComponents S ≃ ι) := by
  have hUS : ∀ i, U i ⊆ S := fun i => hS ▸ subset_iUnion U i
  set V : ι → Set S := fun i => Subtype.val ⁻¹' U i
  have hVo : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have himg : ∀ i, Subtype.val '' V i = U i := fun i => by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (hUS i)]
  have hVc : ∀ i, IsPreconnected (V i) := fun i => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]; exact (hc i).2
  have hcov : ∀ x : S, ∃ i, x ∈ V i := fun x => by
    have hx : (x : X) ∈ ⋃ i, U i := hS ▸ x.2
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, hi⟩
  have hVcl : ∀ i, IsClosed (V i) := fun i => by
    rw [← isOpen_compl_iff]
    convert isOpen_iUnion (fun j : {j // j ≠ i} => hVo j) using 1
    ext x
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := hcov x
      exact ⟨⟨j, fun h => hx (h ▸ hj)⟩, hj⟩
    · rintro ⟨⟨j, hji⟩, hj⟩ hx
      exact Set.disjoint_left.1 (hd hji) hj hx
  choose x hx using fun i => (hc i).nonempty
  let y : ι → S := fun i => ⟨x i, hUS i (hx i)⟩
  have hy : ∀ i, y i ∈ V i := fun i => hx i
  refine ⟨(Equiv.ofBijective (fun i => (ConnectedComponents.mk (y i) : ConnectedComponents S))
    ⟨fun i j hij => ?_, fun c => ?_⟩).symm⟩
  · have hij' : connectedComponent (y i) = connectedComponent (y j) :=
      ConnectedComponents.coe_eq_coe.1 hij
    have hsub := (IsClopen.connectedComponent_subset ⟨hVcl i, hVo i⟩ (hy i))
    have : y j ∈ V i := hsub (hij' ▸ mem_connectedComponent)
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) this (hy j)
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi⟩ := hcov z
    refine ⟨i, ?_⟩
    show ConnectedComponents.mk (y i) = ConnectedComponents.mk z
    rw [ConnectedComponents.coe_eq_coe]
    exact connectedComponent_eq ((hVc i).subset_connectedComponent (hy i) hi)

theorem connectedComponents_equiv_fin_one {S : Set X} (hS : IsConnected S) :
    Nonempty (ConnectedComponents S ≃ Fin 1) := by
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.1 hS
  obtain ⟨z⟩ := (inferInstance : Nonempty S)
  refine ⟨⟨fun _ => 0, fun _ => ConnectedComponents.mk z, fun c => ?_, fun i => Subsingleton.elim _ _⟩⟩
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
  show ConnectedComponents.mk z = ConnectedComponents.mk w
  rw [ConnectedComponents.coe_eq_coe, PreconnectedSpace.connectedComponent_eq_univ,
    PreconnectedSpace.connectedComponent_eq_univ]

theorem connectedComponents_equiv_fin_zero {S : Set X} (hS : S = ∅) :
    Nonempty (ConnectedComponents S ≃ Fin 0) := by
  haveI : IsEmpty S := by rw [hS]; infer_instance
  haveI : IsEmpty (ConnectedComponents S) := ⟨fun c => by
    obtain ⟨w, -⟩ := ConnectedComponents.surjective_coe c
    exact isEmptyElim w⟩
  exact ⟨Equiv.equivOfIsEmpty _ _⟩

theorem isPreconnected_of_fibres {T : Type*} [TopologicalSpace T] {Y : Set (X × T)}
    (hY : IsOpen Y) (hb : IsPreconnected (Prod.fst '' Y))
    (hf : ∀ x, IsPreconnected {t | (x, t) ∈ Y}) : IsPreconnected Y := by
  intro u v hu hv hYuv ⟨q, hqY, hqu⟩ ⟨q', hqY', hqv'⟩
  have hA : IsOpen (Prod.fst '' (Y ∩ u)) := isOpenMap_fst _ (hY.inter hu)
  have hB : IsOpen (Prod.fst '' (Y ∩ v)) := isOpenMap_fst _ (hY.inter hv)
  obtain ⟨x, hxY, hxA, hxB⟩ := hb _ _ hA hB (by
      rintro _ ⟨q₀, hq₀, rfl⟩
      rcases hYuv hq₀ with h | h
      exacts [Or.inl ⟨q₀, ⟨hq₀, h⟩, rfl⟩, Or.inr ⟨q₀, ⟨hq₀, h⟩, rfl⟩])
    ⟨q.1, ⟨q, hqY, rfl⟩, q, ⟨hqY, hqu⟩, rfl⟩ ⟨q'.1, ⟨q', hqY', rfl⟩, q', ⟨hqY', hqv'⟩, rfl⟩
  obtain ⟨⟨x₁, t₁⟩, ⟨h₁Y, h₁u⟩, rfl⟩ := hxA
  obtain ⟨⟨x₂, t₂⟩, ⟨h₂Y, h₂v⟩, h₂⟩ := hxB
  simp only at h₂; subst h₂
  have hcont : Continuous fun t : T => (x₂, t) := Continuous.prodMk_right x₂
  obtain ⟨t, htY, htu, htv⟩ := hf x₂ _ _ (hu.preimage hcont) (hv.preimage hcont)
    (fun t ht => hYuv ht) ⟨t₁, h₁Y, h₁u⟩ ⟨t₂, h₂Y, h₂v⟩
  exact ⟨(x₂, t), htY, htu, htv⟩

end Components

/-! ## 2. The time-like part of a segment `𝔢(v)` -/

/-- The open future (`b = true`) or past (`b = false`) time-like cone of `ℝ^{1,2}`. -/
def HypCone : Bool → 𝕄 → Prop
  | true, v => Causal.Flat.IsFutureTimelike v
  | false, v => Causal.Flat.IsFutureTimelike (-v)

theorem rayNormalize_mem_hypPiece_iff (p : HS 2) {v : 𝕄} (hv : v ≠ 0) (b : Bool) :
    rayNormalize p v ∈ HS.piece 2 (hypPiece b) ↔ HypCone b v := by
  cases b
  · exact rayNormalize_mem_hypMinus_iff p hv
  · exact rayNormalize_mem_hypPlus_iff p hv

theorem hypCone_smul {b : Bool} {c : ℝ} (hc : 0 < c) {v : 𝕄} : HypCone b (c • v) ↔ HypCone b v := by
  cases b
  · show Causal.Flat.IsFutureTimelike (-(c • v)) ↔ Causal.Flat.IsFutureTimelike (-v)
    rw [← smul_neg]; exact HS.isFutureTimelike_smul_iff hc
  · exact HS.isFutureTimelike_smul_iff hc

theorem hypCone_add {b : Bool} {v w : 𝕄} (hv : HypCone b v) (hw : HypCone b w) :
    HypCone b (v + w) := by
  cases b
  · show Causal.Flat.IsFutureTimelike (-(v + w))
    rw [neg_add]; exact Causal.Flat.isFutureTimelike_add hv hw.isFutureCausal
  · exact Causal.Flat.isFutureTimelike_add hv hw.isFutureCausal

theorem not_hypCone_neg {b : Bool} {v : 𝕄} (hv : HypCone b v) : ¬ HypCone b (-v) := by
  cases b
  · intro h; have h1 := hv.1; have h2 := h.1; simp only [neg_neg, Prod.fst_neg] at h1 h2; linarith
  · intro h; have h1 := hv.1; have h2 := h.1; simp only [Prod.fst_neg] at h1 h2; linarith

/-- `cos t P + sin t w`, for any vector `P` (`GX.arcVec` when `P = p`). -/
def arcComb (P w : 𝕄) (t : ℝ) : 𝕄 := Real.cos t • P + Real.sin t • w

theorem arcComb_combination (P w : 𝕄) (t₁ t t₂ : ℝ) :
    Real.sin (t₂ - t₁) • arcComb P w t =
      Real.sin (t₂ - t) • arcComb P w t₁ + Real.sin (t - t₁) • arcComb P w t₂ := by
  have e1 : Real.sin (t₂ - t₁) * Real.cos t =
      Real.sin (t₂ - t) * Real.cos t₁ + Real.sin (t - t₁) * Real.cos t₂ := by
    simp only [Real.sin_sub]; ring
  have e2 : Real.sin (t₂ - t₁) * Real.sin t =
      Real.sin (t₂ - t) * Real.sin t₁ + Real.sin (t - t₁) * Real.sin t₂ := by
    simp only [Real.sin_sub]; ring
  simp only [arcComb, smul_add, smul_smul, e1, e2, add_smul]
  abel

theorem hypCone_arcComb_of_between {P w : 𝕄} {b : Bool} {t₁ t t₂ : ℝ} (h₁ : t₁ < t) (h₂ : t < t₂)
    (h₁₂ : t₂ - t₁ < Real.pi) (hc₁ : HypCone b (arcComb P w t₁))
    (hc₂ : HypCone b (arcComb P w t₂)) : HypCone b (arcComb P w t) := by
  have hs : ∀ x, 0 < x → x < Real.pi → 0 < Real.sin x := fun x h0 hπ => Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [← hypCone_smul (hs _ (by linarith) h₁₂), arcComb_combination P w t₁ t t₂]
  exact hypCone_add ((hypCone_smul (hs _ (by linarith) (by linarith))).2 hc₁)
    ((hypCone_smul (hs _ (by linarith) (by linarith))).2 hc₂)

/-- `c ↦ (cos t, sin t) ∝ (c, 1)`. -/
theorem exists_cos_sin (c : ℝ) : ∃ t ∈ Ioo 0 Real.pi, ∃ r > 0, Real.cos t = r * c ∧ Real.sin t = r := by
  refine ⟨Real.pi / 2 - Real.arctan c, ⟨by linarith [Real.arctan_lt_pi_div_two c],
    by linarith [Real.neg_pi_div_two_lt_arctan c]⟩, 1 / Real.sqrt (1 + c ^ 2),
    by positivity, ?_, ?_⟩
  · rw [Real.cos_pi_div_two_sub, Real.sin_arctan]; ring
  · rw [Real.sin_pi_div_two_sub, Real.cos_arctan]

/-- `B(x, p) = sin t · B(p, w)` on the segment, at a light-like `p`. -/
theorem minkB_arcComb_null {P w : 𝕄} (hQ : Causal.Flat.minkQ P = 0) (t : ℝ) :
    Causal.Flat.minkB (arcComb P w t) P = Real.sin t * Causal.Flat.minkB P w := by
  rw [arcComb, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB, hQ, Causal.Flat.minkB_comm w]
  ring

theorem isFutureTimelike_of_isFutureCausal {v : 𝕄} (hv : Causal.Flat.IsFutureCausal v)
    (hq : Causal.Flat.minkQ v < 0) : Causal.Flat.IsFutureTimelike v :=
  ⟨lt_of_le_of_ne hv.1 fun h0 => (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h0.symm).not_gt hq, hq⟩

/-- At `p ∈ dS²`, `π_p` keeps time-like vectors of either cone. -/
theorem hypCone_perpLin {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {b : Bool} {v : 𝕄}
    (hv : HypCone b v) : HypCone b (perpLin p v) := by
  have hQ : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  have key : ∀ x : 𝕄, Causal.Flat.IsFutureTimelike x →
      Causal.Flat.IsFutureTimelike (perpLin p x) := fun x hx => by
    refine isFutureTimelike_of_isFutureCausal (isFutureCausal_perpLin hp hx.isFutureCausal) ?_
    rw [perpLin_apply, sub_eq_add_neg, ← neg_smul, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul,
      Causal.Flat.minkQ_smul, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right,
      Causal.Flat.minkB_comm x]
    nlinarith [hx.2, sq_nonneg (Causal.Flat.minkB (p : 𝕄) x), mul_pos hQ hQ,
      mul_neg_of_pos_of_neg (mul_pos hQ hQ) hx.2]
  cases b
  · show Causal.Flat.IsFutureTimelike (-(perpLin p v))
    rw [← map_neg]; exact key _ hv
  · exact key _ hv

theorem perpLin_arcComb (p : HS 2) (w : 𝕄) (t : ℝ) :
    perpLin p (arcComb p w t) = Real.sin t • perpLin p w := by
  rw [arcComb, map_add, map_smul, map_smul, perpLin_self, smul_zero, zero_add]

/-- **At `p ∈ dS²`, the segment `𝔢(v)` meets the cone iff its direction's projection does.** -/
theorem exists_hypCone_arcComb_iff_deSitter {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) (w : 𝕄)
    (b : Bool) : (∃ t ∈ Ioo 0 Real.pi, HypCone b (arcComb p w t)) ↔ HypCone b (perpLin p w) := by
  have hQ : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  constructor
  · rintro ⟨t, ht, h⟩
    have := hypCone_perpLin hp h
    rwa [perpLin_arcComb, hypCone_smul (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)] at this
  · intro h
    obtain ⟨t, ht, r, hr, hc, hs⟩ :=
      exists_cos_sin (-Causal.Flat.minkB (p : 𝕄) w / Causal.Flat.minkQ (p : 𝕄))
    refine ⟨t, ht, ?_⟩
    have he : arcComb p w t = (r / Causal.Flat.minkQ (p : 𝕄)) • perpLin p w := by
      rw [arcComb, hc, hs, perpLin_apply, smul_sub, smul_smul, smul_smul,
        div_mul_cancel₀ _ hQ.ne']
      rw [show r * (-Causal.Flat.minkB (p : 𝕄) w / Causal.Flat.minkQ (p : 𝕄)) =
        -(r / Causal.Flat.minkQ (p : 𝕄) * Causal.Flat.minkB (p : 𝕄) w) by ring, neg_smul]
      abel
    rw [he]; exact (hypCone_smul (div_pos hr hQ)).2 h

/-- **At `p ∈ ∂ℍ²₊`**: the segment `𝔢(v)` meets `ℍ²₊` iff `B(p, v) < 0`, `ℍ²₋` iff `B(p, v) > 0`. -/
theorem exists_hypCone_arcComb_iff_bdPlus {p : HS 2} (hp : p ∈ HS.piece 2 .bdPlus) {w : 𝕄}
    (hw : tpMk p w ≠ 0) :
    ((∃ t ∈ Ioo 0 Real.pi, HypCone true (arcComb p w t)) ↔ Causal.Flat.minkB (p : 𝕄) w < 0) ∧
    ((∃ t ∈ Ioo 0 Real.pi, HypCone false (arcComb p w t)) ↔ 0 < Causal.Flat.minkB (p : 𝕄) w) := by
  have hQ : Causal.Flat.minkQ (p : 𝕄) = 0 := hp.1
  have hfc : Causal.Flat.IsFutureCausal (p : 𝕄) := ⟨hp.2.le, hQ.le⟩
  have hp0 : (p : 𝕄) ≠ 0 := raySphere_ne_zero p
  have hw' : tpMk p (-w) ≠ 0 := by
    rw [show tpMk p (-w) = -tpMk p w from Submodule.Quotient.mk_neg _]; exact neg_ne_zero.2 hw
  refine ⟨⟨fun ⟨t, ht, h⟩ => ?_, fun h => ?_⟩, ⟨fun ⟨t, ht, h⟩ => ?_, fun h => ?_⟩⟩
  · have := Causal.Flat.minkB_neg_of_isFutureTimelike h hfc hp0
    rw [minkB_arcComb_null hQ] at this
    by_contra h'; push Not at h'
    nlinarith [Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2]
  · obtain ⟨s, hs, hsp⟩ := (((eventually_isFutureTimelike_iff hQ hp.2 hw).2 h).and
      self_mem_nhdsWithin).exists
    obtain ⟨t, ht, r, hr, hc, hsn⟩ := exists_cos_sin (1 / s)
    refine ⟨t, ht, ?_⟩
    have he : arcComb p w t = (r / s) • ((p : 𝕄) + s • w) := by
      rw [arcComb, hc, hsn, smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hsp)]
      congr 1; field_simp
    rw [he]; exact (hypCone_smul (div_pos hr hsp)).2 hs
  · have := Causal.Flat.minkB_neg_of_isFutureTimelike h hfc hp0
    rw [Causal.Flat.minkB_neg_left, minkB_arcComb_null hQ] at this
    by_contra h'; push Not at h'
    nlinarith [Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2]
  · obtain ⟨s, hs, hsp⟩ := (((eventually_isFutureTimelike_iff hQ hp.2 hw').2
      (by rw [Causal.Flat.minkB_neg_right]; linarith)).and self_mem_nhdsWithin).exists
    obtain ⟨t, ht, r, hr, hc, hsn⟩ := exists_cos_sin (-(1 / s))
    refine ⟨t, ht, ?_⟩
    have he : -arcComb p w t = (r / s) • ((p : 𝕄) + s • -w) := by
      rw [arcComb, hc, hsn, smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hsp), smul_neg,
        neg_add, ← neg_smul]
      congr 1; congr 1; field_simp
    show Causal.Flat.IsFutureTimelike (-arcComb p w t)
    rw [he]; exact (HS.isFutureTimelike_smul_iff (div_pos hr hsp)).2 hs

/-- **At `p ∈ ∂ℍ²₋`**: the segment `𝔢(v)` meets `ℍ²₊` iff `B(p, v) > 0`, `ℍ²₋` iff `B(p, v) < 0`. -/
theorem exists_hypCone_arcComb_iff_bdMinus {p : HS 2} (hp : p ∈ HS.piece 2 .bdMinus) {w : 𝕄}
    (hw : tpMk p w ≠ 0) :
    ((∃ t ∈ Ioo 0 Real.pi, HypCone true (arcComb p w t)) ↔ 0 < Causal.Flat.minkB (p : 𝕄) w) ∧
    ((∃ t ∈ Ioo 0 Real.pi, HypCone false (arcComb p w t)) ↔ Causal.Flat.minkB (p : 𝕄) w < 0) := by
  have hQ : Causal.Flat.minkQ (p : 𝕄) = 0 := hp.1
  have hfc : Causal.Flat.IsFutureCausal (-(p : 𝕄)) :=
    ⟨by simp only [Prod.fst_neg]; linarith [hp.2], by rw [Causal.Flat.minkQ_neg]; exact hQ.le⟩
  have hp0 : -(p : 𝕄) ≠ 0 := neg_ne_zero.2 (raySphere_ne_zero p)
  have hw' : tpMk p (-w) ≠ 0 := by
    rw [show tpMk p (-w) = -tpMk p w from Submodule.Quotient.mk_neg _]; exact neg_ne_zero.2 hw
  refine ⟨⟨fun ⟨t, ht, h⟩ => ?_, fun h => ?_⟩, ⟨fun ⟨t, ht, h⟩ => ?_, fun h => ?_⟩⟩
  · have := Causal.Flat.minkB_neg_of_isFutureTimelike h hfc hp0
    rw [Causal.Flat.minkB_neg_right, minkB_arcComb_null hQ] at this
    by_contra h'; push Not at h'
    nlinarith [Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2]
  · obtain ⟨s, hs, hsp⟩ := (((eventually_isPastTimelike_iff hQ hp.2 hw').2
      (by rw [Causal.Flat.minkB_neg_right]; linarith)).and self_mem_nhdsWithin).exists
    obtain ⟨t, ht, r, hr, hc, hsn⟩ := exists_cos_sin (-(1 / s))
    refine ⟨t, ht, ?_⟩
    have he : arcComb p w t = (r / s) • -((p : 𝕄) + s • -w) := by
      rw [arcComb, hc, hsn, smul_neg, smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hsp),
        smul_neg, neg_add, neg_neg, ← neg_smul]
      congr 2; field_simp
    rw [he]; exact (hypCone_smul (div_pos hr hsp)).2 hs
  · have := Causal.Flat.minkB_neg_of_isFutureTimelike h hfc hp0
    rw [Causal.Flat.minkB_neg_left, Causal.Flat.minkB_neg_right, neg_neg,
      minkB_arcComb_null hQ] at this
    by_contra h'; push Not at h'
    nlinarith [Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2]
  · obtain ⟨s, hs, hsp⟩ := (((eventually_isPastTimelike_iff hQ hp.2 hw).2 h).and
      self_mem_nhdsWithin).exists
    obtain ⟨t, ht, r, hr, hc, hsn⟩ := exists_cos_sin (1 / s)
    refine ⟨t, ht, ?_⟩
    have he : -arcComb p w t = (r / s) • -((p : 𝕄) + s • w) := by
      rw [arcComb, hc, hsn, smul_neg, smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hsp)]
      congr 2; field_simp
    show Causal.Flat.IsFutureTimelike (-arcComb p w t)
    rw [he]; exact (HS.isFutureTimelike_smul_iff (div_pos hr hsp)).2 hs

/-- **The directions whose segment `𝔢(v)` meets `ℍ²₊` (`b = true`) or `ℍ²₋` (`b = false`)**, at a
non-time-like `p`: `i^±(ℓ(p))` at `p ∈ dS²`; at a light-like `p`, the open half-circles
`{B(p, ·) < 0}` and `{B(p, ·) > 0}` (the corrected `i^±`, DEC-218 (b): `GX.hypSide_eq_iPlus`,
`GX.hypSide_eq_iMinus`); empty at a time-like `p`. -/
def hypSide (p : HS 2) : Bool → Set (Link p) :=
  match HS.region p with
  | .deSitter => fun b => if b then dsFutureDirs p else dsPastDirs p
  | .bdPlus => fun b => if b then {σ | nullPairing p σ < 0} else {σ | 0 < nullPairing p σ}
  | .bdMinus => fun b => if b then {σ | 0 < nullPairing p σ} else {σ | nullPairing p σ < 0}
  | .hypPlus => fun _ => ∅
  | .hypMinus => fun _ => ∅

/-- **`𝔢(v)` meets `ℍ²±` iff `v` lies in the side `hypSide p ±`** (`v` the direction of any lift
`w`), at a non-time-like `p`. -/
theorem exists_arcPt_mem_iff {p : HS 2} (hp : 0 ≤ Causal.Flat.minkQ (p : 𝕄)) {w : 𝕄}
    (hw : tpMk p w ≠ 0) (b : Bool) :
    (∃ t ∈ Ioo 0 Real.pi, arcPt p w t ∈ HS.piece 2 (hypPiece b)) ↔ dirOf p w ∈ hypSide p b := by
  have e : ∀ t, arcPt p w t ∈ HS.piece 2 (hypPiece b) ↔ HypCone b (arcComb p w t) := fun t =>
    rayNormalize_mem_hypPiece_iff p (arcVec_ne_zero p hw t) b
  simp only [e]
  have hn : 0 < ‖tpMk p w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
  rcases hp.lt_or_eq with hq | hq
  · have hpd : p ∈ HS.piece 2 .deSitter := hq
    rw [exists_hypCone_arcComb_iff_deSitter hpd]
    simp only [hypSide, HS.region_eq_of_mem hpd]
    cases b
    · show _ ↔ Causal.Flat.IsFutureTimelike (-dsProj p (dirOf p w))
      rw [dsProj_dirOf p hw, ← smul_neg, HS.isFutureTimelike_smul_iff hn]; rfl
    · show _ ↔ Causal.Flat.IsFutureTimelike (dsProj p (dirOf p w))
      rw [dsProj_dirOf p hw, HS.isFutureTimelike_smul_iff hn]; rfl
  · have hq' : Causal.Flat.minkQ (p : 𝕄) = 0 := hq.symm
    have hnp := nullPairing_dirOf p hq' hw
    have hfst := HS.fst_ne_zero_of_minkQ_nonpos p hq'.le
    rcases lt_or_gt_of_ne hfst with h1 | h1
    · have hpm : p ∈ HS.piece 2 .bdMinus := ⟨hq', h1⟩
      obtain ⟨hT, hF⟩ := exists_hypCone_arcComb_iff_bdMinus hpm hw
      simp only [hypSide, HS.region_eq_of_mem hpm]
      cases b
      · rw [hF]; simp only [Bool.false_eq_true, ite_false, mem_setOf_eq, hnp]
        exact ⟨fun h => mul_neg_of_pos_of_neg hn h, fun h => by
          by_contra h'; push Not at h'; nlinarith⟩
      · rw [hT]; simp only [ite_true, mem_setOf_eq, hnp]
        exact (mul_pos_iff_of_pos_left hn).symm
    · have hpp : p ∈ HS.piece 2 .bdPlus := ⟨hq', h1⟩
      obtain ⟨hT, hF⟩ := exists_hypCone_arcComb_iff_bdPlus hpp hw
      simp only [hypSide, HS.region_eq_of_mem hpp]
      cases b
      · rw [hF]; simp only [Bool.false_eq_true, ite_false, mem_setOf_eq, hnp]
        exact (mul_pos_iff_of_pos_left hn).symm
      · rw [hT]; simp only [ite_true, mem_setOf_eq, hnp]
        exact ⟨fun h => mul_neg_of_pos_of_neg hn h, fun h => by
          by_contra h'; push Not at h'; nlinarith⟩

/-- At `p ∈ dS²` the sides are `i^±(ℓ(p))`. -/
theorem hypSide_deSitter {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    hypSide p true = iPlus p ∧ hypSide p false = iMinus p := by
  simp only [hypSide, HS.region_eq_of_mem hp, iPlus_of_deSitter hp, iMinus_of_deSitter hp]
  exact ⟨rfl, rfl⟩

/-- **At `p ∈ ∂ℍ²₊` the sides are `i⁺` and `i⁻` minus the tangent directions** (the corrected arcs
of DEC-218 (b)). -/
theorem hypSide_bdPlus {p : HS 2} (hp : p ∈ HS.piece 2 .bdPlus) :
    hypSide p true = iPlus p ∧ hypSide p false = iMinus p \ tangentDirs p := by
  simp only [hypSide, HS.region_eq_of_mem hp, iPlus_of_bdPlus hp, iMinus_of_bdPlus hp,
    lightDomain_hypPlus_eq hp, lightDomain_deSitter_eq hp.1]
  refine ⟨rfl, ?_⟩
  ext σ
  simp only [Bool.false_eq_true, ite_false, mem_setOf_eq, Set.mem_sdiff, tangentDirs]
  exact ⟨fun h => ⟨h.le, h.ne'⟩, fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)⟩

/-- **At `p ∈ ∂ℍ²₋` the sides are `i⁺` minus the tangent directions and `i⁻`.** -/
theorem hypSide_bdMinus {p : HS 2} (hp : p ∈ HS.piece 2 .bdMinus) :
    hypSide p true = iPlus p \ tangentDirs p ∧ hypSide p false = iMinus p := by
  simp only [hypSide, HS.region_eq_of_mem hp, iPlus_of_bdMinus hp, iMinus_of_bdMinus hp,
    lightDomain_hypMinus_eq hp, lightDomain_deSitter_eq hp.1]
  refine ⟨?_, rfl⟩
  ext σ
  simp only [ite_true, mem_setOf_eq, Set.mem_sdiff, tangentDirs]
  exact ⟨fun h => ⟨h.le, h.ne'⟩, fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)⟩

/-! ## 3. `ℍ^±(𝔢(L))` -/

section Part

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- The covering `ℝ × [0, π] → 𝔢(L)`, `(s, t) ↦ [E s, t]`. -/
def cov (Δ : C.DevData) (q : ℝ × Icc (0 : ℝ) Real.pi) : BiSusp L := BiSusp.mk (Δ.E q.1) q.2

/-- The lift of `ℍ^±(𝔢(L))` to the covering: the `(s, t)` whose developed point
`[cos t p + sin t w(s)]` lies in `ℍ²₊` (`b = true`) or `ℍ²₋` (`b = false`). -/
def hypLift (Δ : C.DevData) (b : Bool) : Set (ℝ × Icc (0 : ℝ) Real.pi) :=
  {q | arcPt C.pt (Δ.vlift q.1) q.2 ∈ HS.piece 2 (hypPiece b)}

/-- **`ℍ^±(𝔢(L))`**, the future (`b = true`) and past (`b = false`) time-like part of `𝔢(L)`:
the points whose developed image lies in `ℍ²₊` (resp. `ℍ²₋`), the apices included when `±p` is
time-like (`GX.GammaLinkCircle.DevData.mem_hypPart_iff_chart`,
`…north_mem_hypPart_iff`, `…south_mem_hypPart_iff`). -/
def hypPart (Δ : C.DevData) (b : Bool) : Set (BiSusp L) := Δ.cov '' Δ.hypLift b

/-- **The definition is the paper's** at a regular point: `x ∈ ℍ^±(𝔢(L))` iff its value in any
HS-chart of `𝔢(L)` lies in `ℍ²±`. -/
theorem mem_hypPart_iff_chart (Δ : C.DevData) {χ : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (hχ : χ ∈ Δ.suspAtlas) {x : BiSusp L} (hx : x ∈ χ.source) (b : Bool) :
    x ∈ Δ.hypPart b ↔ χ x ∈ HS.piece 2 (hypPiece b) := by
  have hxr : x ∉ BiSusp.poles L := by
    have : x ∈ support Δ.suspAtlas := mem_support.2 ⟨χ, hχ, hx⟩
    rw [Δ.support_suspAtlas] at this; exact this
  have key : ∀ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), BiSusp.mk (Δ.E s) t = x →
      (arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 (hypPiece b) ↔
        χ x ∈ HS.piece 2 (hypPiece b)) := fun s t hst => by
    have h0 := BiSusp.notMem_poles_iff.1 hxr
    rw [← hst, BiSusp.ht_mk] at h0
    obtain ⟨g, hg⟩ := Δ.chart_eq hχ h0.1 h0.2 (hst ▸ hx)
    rw [← hst, hg.self_of_nhds t, HS.smul_mem_piece_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (key q.1 q.2 rfl).1 hq
  · intro h
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    exact ⟨(s, t), (key s t rfl).2 h, rfl⟩

/-- The apex `p̄` lies in `ℍ^±(𝔢(L))` iff `p ∈ ℍ²±`. -/
theorem north_mem_hypPart_iff (Δ : C.DevData) (b : Bool) :
    haveI := C.nonempty
    BiSusp.north L ∈ Δ.hypPart b ↔ C.pt ∈ HS.piece 2 (hypPiece b) := by
  haveI := C.nonempty
  constructor
  · rintro ⟨q, hq, hqn⟩
    have h0 : (q.2 : ℝ) = 0 := by
      have := congrArg BiSusp.ht hqn
      rwa [cov, BiSusp.ht_mk, BiSusp.north, BiSusp.ht_mk] at this
    have hq' : arcPt C.pt (Δ.vlift q.1) q.2 ∈ HS.piece 2 (hypPiece b) := hq
    rwa [h0, arcPt_zero] at hq'
  · intro h
    refine ⟨(0, ⟨0, le_rfl, Real.pi_pos.le⟩), ?_, ?_⟩
    · show arcPt C.pt (Δ.vlift 0) 0 ∈ HS.piece 2 (hypPiece b)
      rwa [arcPt_zero]
    · exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- The apex `−p̄` lies in `ℍ^±(𝔢(L))` iff `−p ∈ ℍ²±`. -/
theorem south_mem_hypPart_iff (Δ : C.DevData) (b : Bool) :
    haveI := C.nonempty
    BiSusp.south L ∈ Δ.hypPart b ↔ -C.pt ∈ HS.piece 2 (hypPiece b) := by
  haveI := C.nonempty
  constructor
  · rintro ⟨q, hq, hqn⟩
    have h0 : (q.2 : ℝ) = Real.pi := by
      have := congrArg BiSusp.ht hqn
      rwa [cov, BiSusp.ht_mk, BiSusp.south, BiSusp.ht_mk] at this
    have hq' : arcPt C.pt (Δ.vlift q.1) q.2 ∈ HS.piece 2 (hypPiece b) := hq
    rwa [h0, arcPt_pi] at hq'
  · intro h
    refine ⟨(0, ⟨Real.pi, Real.pi_pos.le, le_rfl⟩), ?_, ?_⟩
    · show arcPt C.pt (Δ.vlift 0) Real.pi ∈ HS.piece 2 (hypPiece b)
      rwa [arcPt_pi]
    · exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inr ⟨rfl, rfl⟩))

end GammaLinkCircle.DevData

end Part

/-! ## 4. The topology of `ℍ^±(𝔢(L))` on the covering -/

/-- The time-like part of a segment, as a set of angles, is an interval. -/
theorem ordConnected_arcComb (P w : 𝕄) (b : Bool) :
    OrdConnected {t : ℝ | t ∈ Icc 0 Real.pi ∧ HypCone b (arcComb P w t)} := by
  refine ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, ?_⟩⟩
  rcases eq_or_lt_of_le hz.1 with h | h
  · exact h ▸ hx.2
  rcases eq_or_lt_of_le hz.2 with h' | h'
  · exact h' ▸ hy.2
  by_cases hxy : y - x < Real.pi
  · exact hypCone_arcComb_of_between h h' hxy hx.2 hy.2
  · exfalso
    have hx0 : x = 0 := by linarith [hx.1.1, hy.1.2]
    have hyπ : y = Real.pi := by linarith [hx.1.1, hy.1.2]
    have h1 := hx.2
    have h2 := hy.2
    rw [hx0, arcComb, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at h1
    rw [hyπ, arcComb, Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul, add_zero] at h2
    exact not_hypCone_neg h1 h2

theorem isOpen_hypCone (b : Bool) : IsOpen {v : 𝕄 | HypCone b v} := by
  have h : IsOpen {v : 𝕄 | Causal.Flat.IsFutureTimelike v} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt Causal.Flat.continuous_minkQ continuous_const)
  cases b
  · exact h.preimage continuous_neg
  · exact h

section Part2

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

theorem continuous_cov : Continuous Δ.cov :=
  BiSusp.continuous_mk'.comp (Δ.periodic.isCoveringMap.continuous.prodMap continuous_id)

theorem isOpen_cov_image {A : Set (ℝ × Icc (0 : ℝ) Real.pi)} (hA : IsOpen A)
    (hA' : ∀ q ∈ A, 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < Real.pi) : IsOpen (Δ.cov '' A) := by
  have hE : IsOpenMap Δ.E := Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap
  have himg : Δ.cov '' A = BiSusp.mk' '' (Prod.map Δ.E id '' A) := by
    rw [image_image]; rfl
  rw [himg]
  refine BiSusp.isOpen_image_mk' ((hE.prodMap IsOpenMap.id) A hA) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨trivial, hA' q hq⟩

theorem mem_hypLift_iff (b : Bool) (q : ℝ × Icc (0 : ℝ) Real.pi) :
    q ∈ Δ.hypLift b ↔ HypCone b (arcComb C.pt (Δ.vlift q.1) q.2) :=
  rayNormalize_mem_hypPiece_iff C.pt (arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne q.1) q.2) b

theorem isOpen_hypLift (b : Bool) : IsOpen (Δ.hypLift b) := by
  have hc : Continuous fun q : ℝ × Icc (0 : ℝ) Real.pi =>
      arcComb (C.pt : 𝕄) (Δ.vlift q.1) (q.2 : ℝ) := by
    have h2 : Continuous fun q : ℝ × Icc (0 : ℝ) Real.pi => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact ((Real.continuous_cos.comp h2).smul continuous_const).add
      ((Real.continuous_sin.comp h2).smul (Δ.continuous_vlift.comp continuous_fst))
  have : Δ.hypLift b = (fun q : ℝ × Icc (0 : ℝ) Real.pi =>
      arcComb (C.pt : 𝕄) (Δ.vlift q.1) (q.2 : ℝ)) ⁻¹' {v | HypCone b v} := by
    ext q; exact Δ.mem_hypLift_iff b q
  rw [this]; exact (isOpen_hypCone b).preimage hc

theorem isPreconnected_hypLift_fibre (b : Bool) (s : ℝ) :
    IsPreconnected {t : Icc (0 : ℝ) Real.pi | (s, t) ∈ Δ.hypLift b} := by
  set G := {t : ℝ | t ∈ Icc 0 Real.pi ∧ HypCone b (arcComb (C.pt : 𝕄) (Δ.vlift s) t)}
  have hG : {t : Icc (0 : ℝ) Real.pi | (s, t) ∈ Δ.hypLift b} = Subtype.val ⁻¹' G := by
    ext t
    simp only [mem_setOf_eq, mem_preimage, G, Δ.mem_hypLift_iff]
    exact ⟨fun h => ⟨t.2, h⟩, fun h => h.2⟩
  rw [hG, ← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 fun t ht => ht.1]
  exact (ordConnected_arcComb _ _ b).isPreconnected

/-- At a non-time-like `p`, `ℍ^±(𝔢(L))` avoids the apices. -/
theorem hypLift_regular (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) {b : Bool}
    {q : ℝ × Icc (0 : ℝ) Real.pi} (hq : q ∈ Δ.hypLift b) :
    0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < Real.pi := by
  have hnot : ∀ σ : HS 2, 0 ≤ Causal.Flat.minkQ (σ : 𝕄) → σ ∉ HS.piece 2 (hypPiece b) :=
    fun σ hσ h => by
      cases b
      · exact (h.2.trans_le (by rw [Causal.Flat.minkQ_neg]; exact hσ)).false
      · exact (h.2.trans_le hσ).false
  have hq' : arcPt C.pt (Δ.vlift q.1) q.2 ∈ HS.piece 2 (hypPiece b) := hq
  obtain ⟨h0, hπ⟩ := q.2.2
  refine ⟨lt_of_le_of_ne h0 fun h => ?_, lt_of_le_of_ne hπ fun h => ?_⟩
  · rw [← h, arcPt_zero] at hq'; exact hnot _ hp hq'
  · rw [h, arcPt_pi] at hq'
    exact hnot _ (by rw [coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hp) hq'

/-- At a non-time-like `p`, a point of the lift lies over the side `hypSide p ±`. -/
theorem mem_hypSide_of_mem_hypLift (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) {b : Bool}
    {q : ℝ × Icc (0 : ℝ) Real.pi} (hq : q ∈ Δ.hypLift b) : Δ.d q.1 ∈ hypSide C.pt b := by
  rw [← Δ.dirOf_vlift, ← exists_arcPt_mem_iff hp (Δ.tpMk_vlift_ne q.1)]
  exact ⟨q.2, Δ.hypLift_regular hp hq, hq⟩

theorem exists_mem_hypLift (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) {b : Bool} {s : ℝ}
    (hs : Δ.d s ∈ hypSide C.pt b) : ∃ t : Icc (0 : ℝ) Real.pi, (s, t) ∈ Δ.hypLift b := by
  rw [← Δ.dirOf_vlift, ← exists_arcPt_mem_iff hp (Δ.tpMk_vlift_ne s)] at hs
  obtain ⟨t, ht, h⟩ := hs
  exact ⟨⟨t, Ioo_subset_Icc_self ht⟩, h⟩

/-- **Over an interval of the side, the lift is preconnected.** -/
theorem isPreconnected_hypLift_inter (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) (b : Bool)
    {K : Set ℝ} (hK : IsOpen K) (hKc : K.OrdConnected) (hside : ∀ s ∈ K, Δ.d s ∈ hypSide C.pt b) :
    IsPreconnected (Δ.hypLift b ∩ {q | q.1 ∈ K}) := by
  refine isPreconnected_of_fibres ((Δ.isOpen_hypLift b).inter (hK.preimage continuous_fst))
    ?_ fun s => ?_
  · have : Prod.fst '' (Δ.hypLift b ∩ {q | q.1 ∈ K}) = K := by
      refine Subset.antisymm (by rintro _ ⟨q, hq, rfl⟩; exact hq.2) fun s hs => ?_
      obtain ⟨t, ht⟩ := Δ.exists_mem_hypLift hp (hside s hs)
      exact ⟨(s, t), ⟨ht, hs⟩, rfl⟩
    rw [this]; exact hKc.isPreconnected
  · by_cases hs : s ∈ K
    · have : {t | (s, t) ∈ Δ.hypLift b ∩ {q | q.1 ∈ K}} =
          {t : Icc (0 : ℝ) Real.pi | (s, t) ∈ Δ.hypLift b} := by
        ext t; simp only [mem_inter_iff, mem_setOf_eq, hs, and_true]
      rw [this]; exact Δ.isPreconnected_hypLift_fibre b s
    · have : {t | (s, t) ∈ Δ.hypLift b ∩ {q | q.1 ∈ K}} = ∅ := by
        ext t; simp only [mem_inter_iff, mem_setOf_eq, hs, and_false, mem_empty_iff_false]
      rw [this]; exact isPreconnected_empty

/-- The deck translations: `(s, t) ↦ (s + n, t)` keeps the lift and the point of `𝔢(L)`. -/
theorem mem_hypLift_add_int {b : Bool} (s : ℝ) (t : Icc (0 : ℝ) Real.pi) (n : ℤ) :
    (s + n, t) ∈ Δ.hypLift b ↔ (s, t) ∈ Δ.hypLift b := by
  show arcPt C.pt (Δ.vlift (s + n)) t ∈ HS.piece 2 (hypPiece b) ↔
    arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 (hypPiece b)
  rw [Δ.vlift_add_int, ← smul_arcPt C.pt _ (Δ.tpMk_vlift_ne s), HS.smul_mem_piece_iff]

theorem cov_add_int (s : ℝ) (t : Icc (0 : ℝ) Real.pi) (n : ℤ) : Δ.cov (s + n, t) = Δ.cov (s, t) := by
  simp only [cov, Δ.periodic.add_int]

/-- **`ℍ^±(𝔢(L))` is empty** when no direction of `L` lies on the side, at a non-time-like `p`. -/
theorem hypPart_eq_empty (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) {b : Bool}
    (h : ∀ s, Δ.d s ∉ hypSide C.pt b) : Δ.hypPart b = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨q, hq, rfl⟩
  exact h q.1 (Δ.mem_hypSide_of_mem_hypLift hp hq)

/-- **`ℍ^±(𝔢(L))` is connected and nonempty** when every direction of `L` lies on the side, at a
non-time-like `p`. -/
theorem isConnected_hypPart_of_forall (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) {b : Bool}
    (h : ∀ s, Δ.d s ∈ hypSide C.pt b) : IsConnected (Δ.hypPart b) := by
  obtain ⟨t, ht⟩ := Δ.exists_mem_hypLift hp (h 0)
  have hpc := Δ.isPreconnected_hypLift_inter hp b isOpen_univ ordConnected_univ fun s _ => h s
  have he : Δ.hypLift b ∩ {q | q.1 ∈ (univ : Set ℝ)} = Δ.hypLift b := by
    ext q; simp only [mem_inter_iff, mem_setOf_eq, mem_univ, and_true]
  rw [he] at hpc
  exact ⟨⟨_, (0, t), ht, rfl⟩, hpc.image _ Δ.continuous_cov.continuousOn⟩

/-- **At a time-like `p`, `ℍ^±(𝔢(L))` is connected and nonempty**: a union of segments
through the apex `p̄` or `−p̄` which lies in `ℍ²±`. -/
theorem isConnected_hypPart_of_timelike (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (b : Bool) :
    IsConnected (Δ.hypPart b) := by
  -- the apex in `ℍ²±`
  obtain ⟨τ, hτ, hτm⟩ : ∃ τ : Icc (0 : ℝ) Real.pi, ((τ : ℝ) = 0 ∨ (τ : ℝ) = Real.pi) ∧
      ∀ w : 𝕄, arcPt C.pt w τ ∈ HS.piece 2 (hypPiece b) := by
    have hneg : ((-C.pt : HS 2) : 𝕄) = -(C.pt : 𝕄) := coe_neg_sphere C.pt
    rcases Causal.Flat.isFutureTimelike_or_neg hp with h | h
    · cases b
      · refine ⟨⟨Real.pi, Real.pi_pos.le, le_rfl⟩, Or.inr rfl, fun w => ?_⟩
        rw [arcPt_pi]; show Causal.Flat.IsFutureTimelike (-((-C.pt : HS 2) : 𝕄))
        rwa [hneg, neg_neg]
      · exact ⟨⟨0, le_rfl, Real.pi_pos.le⟩, Or.inl rfl, fun w => by rw [arcPt_zero]; exact h⟩
    · cases b
      · exact ⟨⟨0, le_rfl, Real.pi_pos.le⟩, Or.inl rfl, fun w => by rw [arcPt_zero]; exact h⟩
      · refine ⟨⟨Real.pi, Real.pi_pos.le, le_rfl⟩, Or.inr rfl, fun w => ?_⟩
        rw [arcPt_pi]; show Causal.Flat.IsFutureTimelike ((-C.pt : HS 2) : 𝕄)
        rwa [hneg]
  have hU : Δ.hypPart b = ⋃ s : ℝ, (fun t => Δ.cov (s, t)) ''
      {t : Icc (0 : ℝ) Real.pi | (s, t) ∈ Δ.hypLift b} := by
    ext x
    simp only [hypPart, mem_image, mem_iUnion, mem_setOf_eq]
    exact ⟨fun ⟨q, hq, hx⟩ => ⟨q.1, q.2, hq, hx⟩, fun ⟨s, t, ht, hx⟩ => ⟨(s, t), ht, hx⟩⟩
  have hcom : ∀ s, Δ.cov (s, τ) = Δ.cov (0, τ) := fun s => by
    simp only [cov]
    rcases hτ with h | h
    · exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h, h⟩))
    · exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inr ⟨h, h⟩))
  rw [hU]
  refine ⟨⟨Δ.cov (0, τ), mem_iUnion.2 ⟨0, τ, hτm _, rfl⟩⟩, isPreconnected_iUnion
    ⟨Δ.cov (0, τ), mem_iInter.2 fun s => ⟨τ, hτm _, hcom s⟩⟩ fun s => ?_⟩
  exact (Δ.isPreconnected_hypLift_fibre b s).image _
    (Δ.continuous_cov.comp (Continuous.prodMk_right s)).continuousOn

end GammaLinkCircle.DevData

end Part2

/-! ## 5. Counting the components in degree `k = 2m` -/

/-- The arcs `]a + 2i, c + 2i[` are disjoint when `c ≤ a + 2`. -/
theorem eq_of_mem_Ioo_two {a c x : ℝ} (hca : c ≤ a + 2) {i j : ℤ}
    (hi : x ∈ Ioo (a + 2 * i) (c + 2 * i)) (hj : x ∈ Ioo (a + 2 * j) (c + 2 * j)) : i = j := by
  have h1 : (i : ℝ) < j + 1 := by linarith [hi.1, hj.2]
  have h2 : (j : ℝ) < i + 1 := by linarith [hj.1, hi.2]
  have : i < j + 1 := by exact_mod_cast h1
  have : j < i + 1 := by exact_mod_cast h2
  omega

section Part3

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **`ℍ^±(𝔢(L))` has `m` components** when the side of `p` reads, on `ℝP̃¹`, as the arcs
`]a + 2i, c + 2i[` (`c ≤ a + 2`) and the lifted holonomy along `Δ` is `δ^{2m} g`, `m ≥ 1`, with
`g` fixing `a` and `c`: the components are the images of the strips over `D⁻¹]a + 2r, c + 2r[`,
`0 ≤ r < m`, the deck translation `s ↦ s + 1` sending the strip `r` onto the strip `r + m`. -/
theorem hypPart_equiv_of_arcs (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) (b : Bool)
    {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {D : ℝ → ℝ} {f : GTilde} (hD : C.IsLiftedDev θ Δ.E D f)
    (hDd : ∀ s, linkCover C.pt θ (D s) = Δ.d s) {m : ℕ} (hm : 1 ≤ m) {g : GTilde}
    (hfg : f = GTilde.delta ^ (2 * m : ℤ) * g) {a c : ℝ} (hac : a < c) (hca : c ≤ a + 2)
    (hga : g a = a) (hgc : g c = c)
    (hside : ∀ x, linkCover C.pt θ x ∈ hypSide C.pt b ↔ ∃ i : ℤ, x ∈ Ioo (a + 2 * i) (c + 2 * i)) :
    Nonempty (ConnectedComponents (Δ.hypPart b) ≃ Fin m) := by
  set I : ℤ → Set ℝ := fun i => Ioo (a + 2 * i) (c + 2 * i) with hI
  have hDc : Continuous D := hD.2.1
  have hDm : StrictMono D := hD.2.2.1
  have hDf : ∀ s, D (s + 1) = f (D s) := hD.2.2.2.2
  have hfapp : ∀ x, f x = g x + 2 * m := fun x => by
    rw [hfg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; ring
  -- `g` keeps every arc
  have hgI : ∀ j x, g x ∈ I j ↔ x ∈ I j := fun j x => by
    have ha' : g (a + 2 * j) = a + 2 * j := by
      have := GTilde.map_add_int g a (2 * j); push_cast at this; rw [this, hga]
    have hc' : g (c + 2 * j) = c + 2 * j := by
      have := GTilde.map_add_int g c (2 * j); push_cast at this; rw [this, hgc]
    simp only [hI, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [← ha'] at h1; exact (GTilde.strictMono g).lt_iff_lt.1 h1
      · rw [← hc'] at h2; exact (GTilde.strictMono g).lt_iff_lt.1 h2
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [← ha']; exact (GTilde.strictMono g) h1
      · rw [← hc']; exact (GTilde.strictMono g) h2
  have hstep : ∀ s j, D (s + 1) ∈ I (j + m) ↔ D s ∈ I j := fun s j => by
    rw [hDf, hfapp, ← hgI j]
    simp only [hI, mem_Ioo]; push_cast
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hshift : ∀ (n : ℤ) s j, D (s + n) ∈ I (j + m * n) ↔ D s ∈ I j := by
    intro n
    induction n using Int.induction_on with
    | zero => intro s j; simp
    | succ k ih =>
      intro s j
      rw [show s + ((k + 1 : ℤ) : ℝ) = (s + (k : ℤ)) + 1 by push_cast; ring,
        show j + (m : ℤ) * (k + 1) = (j + m * k) + m by ring, hstep, ih]
    | pred k ih =>
      intro s j
      rw [← hstep, show s + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring,
        show j + (m : ℤ) * (-(k : ℤ) - 1) + m = j + m * (-(k : ℤ)) by ring, ih]
  -- the strips and their images
  set Y : ℤ → Set (ℝ × Icc (0 : ℝ) Real.pi) := fun i => Δ.hypLift b ∩ {q | q.1 ∈ D ⁻¹' I i}
    with hY
  have hYshift : ∀ (i n : ℤ), Δ.cov '' Y i = Δ.cov '' Y (i + m * n) := fun i n => by
    ext x
    constructor
    · rintro ⟨q, ⟨hq, hqI⟩, rfl⟩
      refine ⟨(q.1 + n, q.2), ⟨(Δ.mem_hypLift_add_int q.1 q.2 n).2 hq, ?_⟩, Δ.cov_add_int _ _ _⟩
      exact (hshift n q.1 i).2 hqI
    · rintro ⟨q, ⟨hq, hqI⟩, rfl⟩
      refine ⟨(q.1 + (-n : ℤ), q.2), ⟨(Δ.mem_hypLift_add_int q.1 q.2 _).2 hq, ?_⟩,
        Δ.cov_add_int _ _ _⟩
      show D (q.1 + ((-n : ℤ) : ℝ)) ∈ I i
      have := (hshift (-n) q.1 (i + m * n)).2 hqI
      rwa [show i + (m : ℤ) * n + m * (-n) = i by ring] at this
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  set U : Fin m → Set (BiSusp L) := fun r => Δ.cov '' Y r with hU
  -- `D` is onto
  have hDs : Function.Surjective D := by
    have hlt : ∀ s, D s + 1 ≤ D (s + 1) := fun s => by
      rw [hDf, hfapp]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hg1 := GTilde.sub_one_lt_apply_of_fixed ⟨a, hga⟩ (D s)
      linarith
    have hup : ∀ n : ℕ, D 0 + n ≤ D n := fun n => by
      induction n with
      | zero => simp
      | succ k ih => push_cast; linarith [hlt k]
    have hdown : ∀ n : ℕ, D (-n) ≤ D 0 - n := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
        have := hlt (-(k + 1 : ℝ))
        rw [show -((k : ℝ) + 1) + 1 = -(k : ℝ) by ring] at this
        push_cast; linarith
    refine hDc.surjective (tendsto_atTop_atTop_of_monotone hDm.monotone fun y => ?_)
      (tendsto_atBot_atBot_of_monotone hDm.monotone fun y => ?_)
    · obtain ⟨n, hn⟩ := exists_nat_gt (y - D 0)
      exact ⟨n, by linarith [hup n]⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (D 0 - y)
      exact ⟨-n, by linarith [hdown n]⟩
  refine connectedComponents_equiv_of_partition U (fun r => ?_) (fun r => ?_) (fun r r' hrr' => ?_) ?_
  · -- open
    refine Δ.isOpen_cov_image ((Δ.isOpen_hypLift b).inter
      ((isOpen_Ioo.preimage hDc).preimage continuous_fst)) fun q hq => Δ.hypLift_regular hp hq.1
  · -- connected
    obtain ⟨s, hs⟩ := hDs ((a + c) / 2 + 2 * (r : ℤ))
    have hsI : D s ∈ I r := by rw [hs]; simp only [hI, mem_Ioo]; constructor <;> linarith
    have hside' : ∀ s' ∈ D ⁻¹' I r, Δ.d s' ∈ hypSide C.pt b := fun s' hs' => by
      rw [← hDd]; exact (hside _).2 ⟨r, hs'⟩
    obtain ⟨t, ht⟩ := Δ.exists_mem_hypLift hp (hside' s hsI)
    refine ⟨⟨_, (s, t), ⟨ht, hsI⟩, rfl⟩, (Δ.isPreconnected_hypLift_inter hp b
      (isOpen_Ioo.preimage hDc) ⟨fun x hx y hy z hz => ⟨(hx.1.trans_le (hDm.monotone hz.1)),
        (hDm.monotone hz.2).trans_lt hy.2⟩⟩ hside').image _ Δ.continuous_cov.continuousOn⟩
  · -- disjoint
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, ⟨hq, hqI⟩, rfl⟩ ⟨q', ⟨hq', hqI'⟩, hqq⟩
    obtain ⟨h0, hπ⟩ := Δ.hypLift_regular hp hq
    have heq : Δ.E q'.1 = Δ.E q.1 ∧ q'.2 = q.2 := by
      rcases BiSusp.mk_eq_mk.1 hqq with h | h | h
      · exact h
      · exact absurd h.2 h0.ne'
      · exact absurd h.2 hπ.ne
    obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ heq.1.symm
    have h1 : D q'.1 ∈ I ((r : ℤ) + m * n) := by
      rw [hn]; exact (hshift n q.1 r).2 hqI
    have h2 := eq_of_mem_Ioo_two hca h1 hqI'
    apply hrr'
    have hr := r.2
    have hr' := r'.2
    have hn0 : n = 0 := by
      have hlt : (m : ℤ) * n < m := by omega
      have hgt : -(m : ℤ) < m * n := by omega
      have : n < 1 := by
        by_contra h; push Not at h; nlinarith
      have : -1 < n := by
        by_contra h; push Not at h; nlinarith
      omega
    rw [hn0, mul_zero, add_zero] at h2
    exact Fin.ext (by exact_mod_cast h2)
  · -- the union
    refine Subset.antisymm (iUnion_subset fun r => image_mono inter_subset_left) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hs := Δ.mem_hypSide_of_mem_hypLift hp hq
    rw [← hDd, hside] at hs
    obtain ⟨j, hj⟩ := hs
    have hjr : j % (m : ℤ) + m * (j / m) = j := Int.emod_add_mul_ediv j m
    have hr0 : 0 ≤ j % (m : ℤ) := Int.emod_nonneg j hm0.ne'
    have hrm : j % (m : ℤ) < m := Int.emod_lt_of_pos j hm0
    refine mem_iUnion.2 ⟨⟨(j % (m : ℤ)).toNat, by omega⟩, ?_⟩
    show Δ.cov q ∈ Δ.cov '' Y ((j % (m : ℤ)).toNat : ℕ)
    rw [show (((j % (m : ℤ)).toNat : ℕ) : ℤ) = j % m by omega, hYshift (j % m) (j / m), hjr]
    exact ⟨q, ⟨hq, hj⟩, rfl⟩

end GammaLinkCircle.DevData

end Part3

/-! ## 6. The arcs of the sides on `ℝP̃¹` -/

/-- The two sides are disjoint. -/
theorem hypSide_disjoint (p : HS 2) : Disjoint (hypSide p true) (hypSide p false) := by
  refine Set.disjoint_left.2 fun σ h1 h2 => ?_
  unfold hypSide at h1 h2
  rcases hr : HS.region p with _ | _ | _ | _ | _ <;> rw [hr] at h1 h2 <;>
    simp only [ite_true, Bool.false_eq_true, ite_false, mem_setOf_eq, mem_empty_iff_false] at h1 h2
  · have a := h1.1; have b := h2.1; simp only [Prod.fst_neg] at b; linarith
  · linarith
  · linarith

/-- **The side arcs at `p ∈ dS²`** (from `GX.arc_structure_of_deSitter`, with an auxiliary
element of `Γ_p`): `i⁺` lifts to `⋃ ]a + 2i, c + 2i[`, `i⁻` to `⋃ ]a + 2i + 1, c + 2i + 1[`. -/
theorem arcs_of_deSitter {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) (θ : TpHS p ≃ₗ[ℝ] ℂ) :
    ∃ a c : ℝ, a < c ∧ c < a + 1 ∧
      (∀ t, linkCover p θ t ∈ dsFutureDirs p ↔ ∃ i : ℤ, t ∈ Ioo (a + 2 * i) (c + 2 * i)) ∧
      (∀ t, linkCover p θ t ∈ dsPastDirs p ↔ ∃ i : ℤ, t ∈ Ioo (a + 2 * i + 1) (c + 2 * i + 1)) := by
  obtain ⟨A, g, hA1, hg, hfix, hh⟩ := exists_gammaP_lift_fixed hp θ
  obtain ⟨σ, hσ⟩ := (isConnected_dsFutureDirs hp).nonempty
  obtain ⟨t, rfl⟩ := linkCover_surjective p θ σ
  have ht : g t ≠ t := fun ht =>
    (minkQ_neg_of_timelike (Or.inl hσ)).ne ((fixed_iff_null hp hA1 hg hfix t).1 ht)
  obtain ⟨a, b, hat, htb, hba, ha, hb, hfe⟩ := hh.exists_consecutive hfix ht
  obtain ⟨hFc, hPc, -⟩ := arc_structure_of_deSitter hp hA1 hg hfix (hat.trans htb) hba ha hb hfe
    ⟨t, ⟨hat, htb⟩, hσ⟩
  exact ⟨a, b, hat.trans htb, hba, hFc, hPc⟩

/-- **The side arcs at a light-like `p`**: `{B(p, ·) < 0}` lifts to `⋃ ]a + 2i, a + 1 + 2i[` and
`{B(p, ·) > 0}` to `⋃ ]a + 1 + 2i, a + 2 + 2i[`, `linkCover a` a tangent direction. -/
theorem arcs_of_null {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) (θ : TpHS p ≃ₗ[ℝ] ℂ) :
    ∃ a : ℝ, nullPairing p (linkCover p θ a) = 0 ∧
      (∀ t, nullPairing p (linkCover p θ t) < 0 ↔ ∃ i : ℤ, t ∈ Ioo (a + 2 * i) (a + 1 + 2 * i)) ∧
      (∀ t, 0 < nullPairing p (linkCover p θ t) ↔
        ∃ i : ℤ, t ∈ Ioo (a + 1 + 2 * i) (a + 1 + 1 + 2 * i)) := by
  set φ : ℝ → ℝ := fun t => nullPairing p (linkCover p θ t) with hφ
  have hφc : Continuous φ :=
    (continuous_nullPairing p).comp (isCoveringMap_linkCover p θ).continuous
  have hφ1 : ∀ t, φ (t + 1) = -φ t := fun t => by
    simp only [hφ, linkCover_add_one, coe_neg_sphere, map_neg]
  have hφ2 : ∀ t (n : ℤ), φ (t + 2 * n) = φ t := fun t n => by
    simp only [hφ, linkCover_add_two_mul]
  -- the zeros: `a₀ + ℤ`
  obtain ⟨a₀, ha₀⟩ := linkCover_surjective p θ (dirOf p (jVec p))
  have hzero : ∀ t, φ t = 0 ↔ ∃ n : ℤ, t = a₀ + n := fun t => by
    have hT : φ t = 0 ↔ linkCover p θ t ∈ tangentDirs p := Iff.rfl
    rw [hT, tangentDirs_eq hp, mem_insert_iff, mem_singleton_iff, ← ha₀,
      ← linkCover_add_one, linkCover_eq_linkCover_iff, linkCover_eq_linkCover_iff]
    constructor
    · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
      · exact ⟨-(2 * n), by push_cast; linarith⟩
      · exact ⟨-(2 * n) + 1, by push_cast; linarith⟩
    · rintro ⟨n, rfl⟩
      rcases Int.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨-j, by push_cast; ring⟩
      · exact Or.inr ⟨-j, by push_cast; ring⟩
  -- the sign on `]a₀, a₀ + 1[` is constant
  have hno : ∀ t ∈ Ioo a₀ (a₀ + 1), φ t ≠ 0 := fun t ht h0 => by
    obtain ⟨n, rfl⟩ := (hzero t).1 h0
    have h1 : (0 : ℝ) < n := by linarith [ht.1]
    have h2 : (n : ℝ) < 1 := by linarith [ht.2]
    have : (0 : ℤ) < n := by exact_mod_cast h1
    have : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  -- choose `a` with `φ < 0` just after it
  obtain ⟨a, ha0, hza, hneg⟩ : ∃ a, φ a = 0 ∧ (∀ t, φ t = 0 ↔ ∃ n : ℤ, t = a + n) ∧
      φ (a + 1 / 2) < 0 := by
    rcases lt_or_gt_of_ne (hno (a₀ + 1 / 2) ⟨by linarith, by linarith⟩) with h | h
    · exact ⟨a₀, (hzero a₀).2 ⟨0, by simp⟩, hzero, h⟩
    · refine ⟨a₀ + 1, (hzero _).2 ⟨1, by simp⟩, fun t => ?_, ?_⟩
      · rw [hzero]
        exact ⟨fun ⟨n, hn⟩ => ⟨n - 1, by push_cast; linarith⟩,
          fun ⟨n, hn⟩ => ⟨n + 1, by push_cast; linarith⟩⟩
      · rw [show a₀ + 1 + 1 / 2 = (a₀ + 1 / 2) + 1 by ring, hφ1]; linarith
  have hno' : ∀ t ∈ Ioo a (a + 1), φ t ≠ 0 := fun t ht h0 => by
    obtain ⟨n, rfl⟩ := (hza t).1 h0
    have h1 : (0 : ℝ) < n := by linarith [ht.1]
    have h2 : (n : ℝ) < 1 := by linarith [ht.2]
    have : (0 : ℤ) < n := by exact_mod_cast h1
    have : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hN : ∀ t ∈ Ioo a (a + 1), φ t < 0 := fun t ht => by
    by_contra h
    push Not at h
    have hsub : ∀ z ∈ uIcc t (a + 1 / 2), z ∈ Ioo a (a + 1) := fun z hz => by
      rcases mem_uIcc.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [ht.1], by linarith⟩
      · exact ⟨by linarith, by linarith [ht.2]⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hφc.continuousOn
      (mem_uIcc.2 (Or.inr ⟨hneg.le, h⟩))
    exact hno' z (hsub z hz) hz0
  have hP : ∀ t ∈ Ioo (a + 1) (a + 1 + 1), 0 < φ t := fun t ht => by
    have := hN (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e := hφ1 (t - 1)
    rw [sub_add_cancel] at e
    linarith
  have hred : ∀ t : ℝ, ∃ k : ℤ, t - 2 * (k : ℝ) ∈ Ico a (a + 2) := fun t =>
    ⟨⌊(t - a) / 2⌋, by have := Int.floor_le ((t - a) / 2); linarith,
      by have := Int.lt_floor_add_one ((t - a) / 2); linarith⟩
  have hφa1 : φ (a + 1) = 0 := by rw [hφ1, ha0, neg_zero]
  refine ⟨a, ha0, fun t => ?_, fun t => ?_⟩
  · show φ t < 0 ↔ _
    refine ⟨fun h => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨k, hk⟩ := hred t
      have e : φ t = φ (t - 2 * k) := by rw [← hφ2 (t - 2 * k) k, sub_add_cancel]
      rw [e] at h
      refine ⟨k, ?_, ?_⟩
      · rcases eq_or_lt_of_le hk.1 with h' | h'
        · rw [← h', ha0] at h; exact absurd h (lt_irrefl 0)
        · linarith
      · by_contra h'
        push Not at h'
        rcases eq_or_lt_of_le h' with h'' | h''
        · rw [show t - 2 * k = a + 1 by linarith, hφa1] at h; exact absurd h (lt_irrefl 0)
        · exact absurd (hP _ ⟨by linarith, by linarith [hk.2]⟩) (not_lt.2 h.le)
    · have e : φ t = φ (t - 2 * i) := by rw [← hφ2 (t - 2 * i) i, sub_add_cancel]
      rw [e]; exact hN (t - 2 * i) ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · show 0 < φ t ↔ _
    refine ⟨fun h => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨k, hk⟩ := hred t
      have e : φ t = φ (t - 2 * k) := by rw [← hφ2 (t - 2 * k) k, sub_add_cancel]
      rw [e] at h
      refine ⟨k, ?_, ?_⟩
      · by_contra h'
        push Not at h'
        rcases eq_or_lt_of_le h' with h'' | h''
        · rw [show t - 2 * k = a + 1 by linarith, hφa1] at h; exact absurd h (lt_irrefl 0)
        · rcases eq_or_lt_of_le hk.1 with h3 | h3
          · rw [← h3, ha0] at h; exact absurd h (lt_irrefl 0)
          · exact absurd (hN _ ⟨h3, by linarith⟩) (not_lt.2 h.le)
      · linarith [hk.2]
    · have e : φ t = φ (t - 2 * i) := by rw [← hφ2 (t - 2 * i) i, sub_add_cancel]
      rw [e]; exact hP (t - 2 * i) ⟨by linarith [hi.1], by linarith [hi.2]⟩

/-- **A lift with a fixed point fixes the lifts of the fixed directions**: if `g ∈ G̃` has a fixed
point and lifts `A ∈ Γ_p` through `linkCover`, and `A` fixes `linkCover e`, then `g e = e`. -/
theorem GTilde.apply_eq_of_smul_linkCover {p : HS 2} {θ : TpHS p ≃ₗ[ℝ] ℂ} {A : GammaP p}
    {g : GTilde} (hfix : ∃ x, g x = x) (hg : ∀ t, linkCover p θ (g t) = A • linkCover p θ t)
    {e : ℝ} (he : A • linkCover p θ e = linkCover p θ e) : g e = e := by
  obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p θ).1 ((hg e).trans he).symm
  have h1 := GTilde.sub_one_lt_apply_of_fixed hfix e
  have h2 := GTilde.apply_lt_delta_of_fixed hfix e
  rw [GTilde.delta_apply] at h2
  have : (n : ℝ) = 0 := by
    have h3 : (2 * n : ℝ) < 1 := by linarith
    have h4 : (-1 : ℝ) < 2 * n := by linarith
    have : (2 * n : ℤ) < 1 := by exact_mod_cast h3
    have : (-1 : ℤ) < 2 * n := by exact_mod_cast h4
    have : n = 0 := by omega
    rw [this]; simp
  rw [hn, this, mul_zero, add_zero]

/-! ## 7. Reversing developing data -/

section Rev

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The reversed developing data** `s ↦ Δ(−s)`, holonomy `ρ⁻¹`. -/
def rev (Δ : C.DevData) : C.DevData where
  E := Δ.E ∘ Neg.neg
  periodic := ⟨Δ.periodic.isCoveringMap.comp_homeomorph (Homeomorph.neg ℝ),
    Δ.periodic.surjective.comp neg_surjective, fun s => by
      simp only [Function.comp_apply]
      rw [← Δ.periodic.add_one (-(s + 1)), show -(s + 1) + 1 = -s by ring],
    fun s t hst => by
      obtain ⟨m, hm⟩ := Δ.periodic.fiber _ _ hst
      exact ⟨-m, by push_cast; linarith⟩⟩
  d := Δ.d ∘ Neg.neg
  dev := Δ.dev.comp_reparam continuous_neg
  hol := Δ.hol⁻¹
  d_add_one s := by
    simp only [Function.comp_apply]
    rw [eq_inv_smul_iff, ← Δ.d_add_one, show -(s + 1) + 1 = -s by ring]
  vlift := Δ.vlift ∘ Neg.neg
  continuous_vlift := Δ.continuous_vlift.comp continuous_neg
  tpMk_vlift_ne s := Δ.tpMk_vlift_ne _
  dirOf_vlift s := Δ.dirOf_vlift _
  vlift_add_one s := by
    simp only [Function.comp_apply]
    rw [show -s = -(s + 1) + 1 by ring, Δ.vlift_add_one, gammaP_coe_inv_apply]

theorem hypPart_rev (Δ : C.DevData) (b : Bool) : Δ.rev.hypPart b = Δ.hypPart b := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(-q.1, q.2), hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(-q.1, q.2), ?_, ?_⟩
    · show arcPt C.pt (Δ.vlift (- -q.1)) q.2 ∈ HS.piece 2 (hypPiece b)
      rw [neg_neg]; exact hq
    · show BiSusp.mk (Δ.E (- -q.1)) q.2 = _
      rw [neg_neg]; rfl

/-- **A lifted developing pair along given developing data**, reversed if needed: some `Δ'` with
the same `ℍ^±(𝔢(L))` carries an oriented lifted pair `D` along `Δ'.E` lifting `Δ'.d`. -/
theorem exists_pair (Δ : C.DevData) (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) :
    ∃ Δ' : C.DevData, (∀ b, Δ'.hypPart b = Δ.hypPart b) ∧ ∃ (D : ℝ → ℝ) (f : GTilde),
      C.IsLiftedDev θ Δ'.E D f ∧ ∀ s, linkCover C.pt θ (D s) = Δ'.d s := by
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  rcases Δ.isLiftedDev_or hDc hD hf with h | h
  · exact ⟨Δ, fun _ => rfl, D, f, h, hD⟩
  · exact ⟨Δ.rev, Δ.hypPart_rev, D ∘ Neg.neg, f⁻¹, h, fun s => hD (-s)⟩

end GammaLinkCircle.DevData

end Rev

/-! ## 8. The counts by type -/

/-- **The number of components of the local future `ℍ⁺(𝔢(L))`** of a singular line of each type
(l.1043–1059): one for time-like lines and for the past BTZ-like lines, extreme or not, none for
the future BTZ-like lines, extreme or not, and for Misner lines, `k/2` in degree `k`. -/
def LineType.futureCount : LineType → ℕ
  | .timelike => 1
  | .lightlike k => (k / 2).toNat
  | .spacelike k => (k / 2).toNat
  | .btzFuture => 0
  | .btzPast => 1
  | .extremeBTZ b => if b then 0 else 1
  | .misner => 0
  | .trivialHolonomy k => (k / 2).toNat

/-- **The number of components of the local past `ℍ⁻(𝔢(L))`**, symmetric. -/
def LineType.pastCount : LineType → ℕ
  | .timelike => 1
  | .lightlike k => (k / 2).toNat
  | .spacelike k => (k / 2).toNat
  | .btzFuture => 1
  | .btzPast => 0
  | .extremeBTZ b => if b then 1 else 0
  | .misner => 0
  | .trivialHolonomy k => (k / 2).toNat

/-- The count of a link type is that of its line (so it does not depend on the apex). -/
def LinkType.futureCount (t : LinkType) : ℕ := t.toLine.futureCount

def LinkType.pastCount (t : LinkType) : ℕ := t.toLine.pastCount

theorem LinkType.futureCount_antipode (t : LinkType) :
    t.antipode.futureCount = t.futureCount ∧ t.antipode.pastCount = t.pastCount := by
  simp only [LinkType.futureCount, LinkType.pastCount, LinkType.toLine_antipode, and_self]

section Count

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

theorem hypSide_bdPlus' {p : HS 2} (hp : p ∈ HS.piece 2 .bdPlus) :
    hypSide p true = {σ : Link p | nullPairing p σ < 0} ∧
      hypSide p false = {σ : Link p | 0 < nullPairing p σ} := by
  simp only [hypSide, HS.region_eq_of_mem hp, ite_true, Bool.false_eq_true, ite_false]
  exact ⟨trivial, trivial⟩

theorem hypSide_bdMinus' {p : HS 2} (hp : p ∈ HS.piece 2 .bdMinus) :
    hypSide p true = {σ : Link p | 0 < nullPairing p σ} ∧
      hypSide p false = {σ : Link p | nullPairing p σ < 0} := by
  simp only [hypSide, HS.region_eq_of_mem hp, ite_true, Bool.false_eq_true, ite_false]
  exact ⟨trivial, trivial⟩

/-- The factor `g` of a lifted holonomy `δ^{2m} g` lifts the holonomy of `L`. -/
theorem GammaLinkCircle.IsLiftedDev.exists_lift_factor {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {E : ℝ → L}
    {D : ℝ → ℝ} {f : GTilde} (h : C.IsLiftedDev θ E D f) {m : ℕ} {g : GTilde}
    (hfg : f = GTilde.delta ^ (2 * m : ℤ) * g) :
    ∃ ρ : GammaP C.pt, ∀ t, linkCover C.pt θ (g t) = ρ • linkCover C.pt θ t := by
  obtain ⟨ρ, hρ⟩ := h.exists_linkCover_apply
  refine ⟨ρ, fun t => ?_⟩
  rw [← hρ, hfg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]
  have := linkCover_add_two_mul C.pt θ (g t) m
  push_cast at this ⊢
  exact this.symm

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- The count at `p ∈ dS²` from the arcs of `i^±`. -/
theorem count_deSitter (hp : C.pt ∈ HS.piece 2 .deSitter) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {D : ℝ → ℝ}
    {f : GTilde} (hD : C.IsLiftedDev θ Δ.E D f) (hDd : ∀ s, linkCover C.pt θ (D s) = Δ.d s)
    {m : ℕ} (hm : 1 ≤ m) {g : GTilde} (hfg : f = GTilde.delta ^ (2 * m : ℤ) * g) {a c : ℝ}
    (hac : a < c) (hca : c < a + 1) (hga : g a = a) (hgc : g c = c)
    (hF : ∀ t, linkCover C.pt θ t ∈ dsFutureDirs C.pt ↔ ∃ i : ℤ, t ∈ Ioo (a + 2 * i) (c + 2 * i))
    (hP : ∀ t, linkCover C.pt θ t ∈ dsPastDirs C.pt ↔
      ∃ i : ℤ, t ∈ Ioo (a + 2 * i + 1) (c + 2 * i + 1)) (b : Bool) :
    Nonempty (ConnectedComponents (Δ.hypPart b) ≃ Fin m) := by
  have hQ : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄) := le_of_lt hp
  obtain ⟨hT, hF'⟩ := hypSide_deSitter hp
  cases b
  · have h1 : ∀ x : ℝ, g (x + 1) = g x + 1 := fun x => by
      have := GTilde.map_add_int g x 1; push_cast at this; exact this
    refine Δ.hypPart_equiv_of_arcs hQ false hD hDd hm hfg (a := a + 1) (c := c + 1)
      (by linarith) (by linarith) (by rw [h1, hga]) (by rw [h1, hgc]) fun x => ?_
    rw [hF', iMinus_of_deSitter hp, hP]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, by linarith [hi.1], by linarith [hi.2]⟩,
      fun ⟨i, hi⟩ => ⟨i, by linarith [hi.1], by linarith [hi.2]⟩⟩
  · refine Δ.hypPart_equiv_of_arcs hQ true hD hDd hm hfg hac (by linarith) hga hgc fun x => ?_
    rw [hT, iPlus_of_deSitter hp, hF]

/-- The count at a light-like `p` from the arcs of `{B(p, ·) ≶ 0}`. -/
theorem count_null (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {D : ℝ → ℝ}
    {f : GTilde} (hD : C.IsLiftedDev θ Δ.E D f) (hDd : ∀ s, linkCover C.pt θ (D s) = Δ.d s)
    {m : ℕ} (hm : 1 ≤ m) {g : GTilde} (hfg : f = GTilde.delta ^ (2 * m : ℤ) * g)
    (hfix : ∃ x, g x = x) (b : Bool) :
    Nonempty (ConnectedComponents (Δ.hypPart b) ≃ Fin m) := by
  have hQ : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄) := hp.symm.le
  obtain ⟨ρ, hρ⟩ := hD.exists_lift_factor hfg
  obtain ⟨a, ha0, hN, hP⟩ := arcs_of_null hp θ
  have hga : g a = a := GTilde.apply_eq_of_smul_linkCover hfix hρ (smul_eq_of_null hp ha0 ρ)
  have h1 : ∀ x : ℝ, g (x + 1) = g x + 1 := fun x => by
    have := GTilde.map_add_int g x 1; push_cast at this; exact this
  have hga1 : g (a + 1) = a + 1 := by rw [h1, hga]
  have hga2 : g (a + 1 + 1) = a + 1 + 1 := by rw [h1, hga1]
  have hNa := fun b => Δ.hypPart_equiv_of_arcs hQ b hD hDd hm hfg (a := a) (c := a + 1)
    (by linarith) (by linarith) hga hga1
  have hPa := fun b => Δ.hypPart_equiv_of_arcs hQ b hD hDd hm hfg (a := a + 1) (c := a + 1 + 1)
    (by linarith) (by linarith) hga1 hga2
  have hfst := HS.fst_ne_zero_of_minkQ_nonpos C.pt hp.le
  rcases lt_or_gt_of_ne hfst with h | h
  · have hpm : C.pt ∈ HS.piece 2 .bdMinus := ⟨hp, h⟩
    obtain ⟨hT, hF⟩ := hypSide_bdMinus' hpm
    cases b
    · exact hNa _ fun x => by rw [hF]; exact hN x
    · exact hPa _ fun x => by rw [hT]; exact hP x
  · have hpp : C.pt ∈ HS.piece 2 .bdPlus := ⟨hp, h⟩
    obtain ⟨hT, hF⟩ := hypSide_bdPlus' hpp
    cases b
    · exact hPa _ fun x => by rw [hF]; exact hP x
    · exact hNa _ fun x => by rw [hT]; exact hN x

end GammaLinkCircle.DevData

end Count

/-! ## 9. `bbsprop:classising`, the causal clauses: the components of `ℍ^±(𝔢(L))` by type -/

section Main

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The local future and past of a singular line, counted** (l.1040–1059): for every developing
data `Δ` of a `(Γ_p, ℓ(p))`-circle `L` of type `t`, `ℍ⁺(𝔢(L))` has exactly `t.futureCount` and
`ℍ⁻(𝔢(L))` exactly `t.pastCount` connected components: one each for time-like types and for
space-like or light-like types of degree `2`; `0` and `1` for future BTZ-like types, extreme or
not; `1` and `0` for past ones; `0` and `0` for Misner; `k/2` and `k/2` in degree `k`, trivial
holonomy `δᵏ` included. -/
theorem hypPart_count (Δ : C.DevData) {t : LinkType} (ht : C.HasType t) :
    Nonempty (ConnectedComponents (Δ.hypPart true) ≃ Fin t.futureCount) ∧
      Nonempty (ConnectedComponents (Δ.hypPart false) ≃ Fin t.pastCount) := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨Δ', hΔ', D, f, hD, hDd⟩ := Δ.exists_pair θ
  rw [← hΔ' true, ← hΔ' false]
  have hpt := ht.pairType hθ hD
  clear hΔ'
  have himg : ∀ s, Δ'.d s ∈ linkCover C.pt θ '' range D := fun s => ⟨D s, ⟨s, rfl⟩, hDd s⟩
  have one : ∀ {b : Bool} (hQ : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)),
      (∀ s, Δ'.d s ∈ hypSide C.pt b) →
        Nonempty (ConnectedComponents (Δ'.hypPart b) ≃ Fin 1) ∧
          Nonempty (ConnectedComponents (Δ'.hypPart (!b)) ≃ Fin 0) := fun {b} hQ h => by
    refine ⟨connectedComponents_equiv_fin_one (Δ'.isConnected_hypPart_of_forall hQ h),
      connectedComponents_equiv_fin_zero (Δ'.hypPart_eq_empty hQ fun s hs => ?_)⟩
    cases b
    · exact Set.disjoint_left.1 (hypSide_disjoint C.pt) hs (h s)
    · exact Set.disjoint_left.1 (hypSide_disjoint C.pt) (h s) hs
  rcases t with ⟨b', a⟩ | _ | _ | _ | b' | b' | ⟨s', k⟩ | ⟨b', s', k⟩ | k
  · -- time-like
    have hq : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
      have hr := HS.mem_piece_iff_region.2 hpt.1
      cases b'
      · have := hr.2; rwa [Causal.Flat.minkQ_neg] at this
      · exact hr.2
    exact ⟨connectedComponents_equiv_fin_one (Δ'.isConnected_hypPart_of_timelike hq true),
      connectedComponents_equiv_fin_one (Δ'.isConnected_hypPart_of_timelike hq false)⟩
  · -- BTZ-like, past
    obtain ⟨hr, -, -, hi⟩ := hpt
    have hp := HS.mem_piece_iff_region.2 hr
    exact one hp.le fun s => by rw [(hypSide_deSitter hp).1, ← hi]; exact himg s
  · -- BTZ-like, future
    obtain ⟨hr, -, -, hi⟩ := hpt
    have hp := HS.mem_piece_iff_region.2 hr
    obtain ⟨h1, h2⟩ := one (b := false) hp.le fun s => by
      rw [(hypSide_deSitter hp).2, ← hi]; exact himg s
    exact ⟨h2, h1⟩
  · -- Misner
    obtain ⟨hr, -, -, hi⟩ := hpt
    have hp := HS.mem_piece_iff_region.2 hr
    have hQ : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄) := le_of_lt hp
    have hS : ∀ s, 0 < Causal.Flat.minkQ (dsProj C.pt (Δ'.d s)) := fun s => hi (himg s)
    obtain ⟨hT, hF⟩ := hypSide_deSitter hp
    refine ⟨connectedComponents_equiv_fin_zero (Δ'.hypPart_eq_empty hQ fun s hs => ?_),
      connectedComponents_equiv_fin_zero (Δ'.hypPart_eq_empty hQ fun s hs => ?_)⟩
    · rw [hT, iPlus_of_deSitter hp] at hs
      exact (hS s).not_gt (minkQ_neg_of_timelike (Or.inl hs))
    · rw [hF, iMinus_of_deSitter hp] at hs
      exact (hS s).not_gt (minkQ_neg_of_timelike (Or.inr hs))
  · -- cuspidal
    cases b'
    · obtain ⟨hr, -, -, hi⟩ := hpt
      have hp : C.pt ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 hr
      obtain ⟨h1, h2⟩ := one (b := false) hp.1.symm.le fun s => by
        rw [(hypSide_bdMinus hp).2, ← hi]; exact himg s
      exact ⟨h2, h1⟩
    · obtain ⟨hr, -, -, hi⟩ := hpt
      have hp : C.pt ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 hr
      exact one hp.1.symm.le fun s => by rw [(hypSide_bdPlus hp).1, ← hi]; exact himg s
  · -- extreme BTZ-like
    cases b'
    · obtain ⟨hr, -, -, hi⟩ := hpt
      have hp : C.pt ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 hr
      exact one hp.1.symm.le fun s => by rw [(hypSide_bdMinus hp).1, ← hi]; exact himg s
    · obtain ⟨hr, -, -, hi⟩ := hpt
      have hp : C.pt ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 hr
      obtain ⟨h1, h2⟩ := one (b := false) hp.1.symm.le fun s => by
        rw [(hypSide_bdPlus hp).2, ← hi]; exact himg s
      exact ⟨h2, h1⟩
  · -- space-like of degree `k`
    obtain ⟨hr, hk, g, hg, hh, hfg⟩ : HS.region C.pt = .deSitter ∧ 1 ≤ k ∧ ∃ g : GTilde,
        (∃ x, g x = x) ∧ GTilde.IsHyperbolic g ∧ f = GTilde.delta ^ k * g := by
      cases s' <;> (obtain ⟨hr, hk, g, hg, hh, hfg, -⟩ := hpt; exact ⟨hr, hk, g, hg, hh, hfg⟩)
    have hp := HS.mem_piece_iff_region.2 hr
    obtain ⟨r, hrk⟩ := hD.even_of_nonneg (le_of_lt hp) hg hfg
    obtain ⟨x₀, x₁, h01, h10, hx₀, hx₁, -, hIp, hIm⟩ := hD.iPlus_components hp hk hg hh hfg
    have hm : 1 ≤ r.toNat := by omega
    have hfg' : f = GTilde.delta ^ (2 * (r.toNat : ℕ) : ℤ) * g := by
      rw [hfg, hrk]; congr 2; omega
    have hc : (k / 2).toNat = r.toNat := by omega
    have key := Δ'.count_deSitter hp hD hDd hm hfg' h01 h10 hx₀ hx₁
      (fun t => by rw [← iPlus_of_deSitter hp, ← mem_preimage, hIp, mem_iUnion])
      (fun t => by rw [← iMinus_of_deSitter hp, ← mem_preimage, hIm, mem_iUnion])
    show Nonempty (_ ≃ Fin ((k / 2).toNat)) ∧ Nonempty (_ ≃ Fin ((k / 2).toNat))
    rw [hc]; exact ⟨key true, key false⟩
  · -- light-like of degree `k`
    obtain ⟨hr, hk, g, hg, hfg⟩ : HS.region C.pt = bdPiece b' ∧ 1 ≤ k ∧ ∃ g : GTilde,
        (∃ x, g x = x) ∧ f = GTilde.delta ^ k * g := by
      cases s' <;> (obtain ⟨hr, hk, g, hg, -, hfg, -⟩ := hpt; exact ⟨hr, hk, g, hg, hfg⟩)
    have hQ : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := by
      have := HS.mem_piece_iff_region.2 hr
      cases b' <;> exact this.1
    obtain ⟨r, hrk⟩ := hD.even_of_nonneg hQ.symm.le hg hfg
    have hm : 1 ≤ r.toNat := by omega
    have hfg' : f = GTilde.delta ^ (2 * (r.toNat : ℕ) : ℤ) * g := by
      rw [hfg, hrk]; congr 2; omega
    have hc : (k / 2).toNat = r.toNat := by omega
    show Nonempty (_ ≃ Fin ((k / 2).toNat)) ∧ Nonempty (_ ≃ Fin ((k / 2).toNat))
    rw [hc]
    exact ⟨Δ'.count_null hQ hD hDd hm hfg' hg true, Δ'.count_null hQ hD hDd hm hfg' hg false⟩
  · -- trivial holonomy `δᵏ`
    obtain ⟨hr1, hr2, hf⟩ := hpt
    have hfg : f = GTilde.delta ^ k * 1 := by rw [hf, mul_one]
    have hQ : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄) := by
      by_contra h
      push Not at h
      rcases Causal.Flat.isFutureTimelike_or_neg h with h' | h'
      · exact hr1 (HS.region_eq_of_mem (k := .hypPlus) h')
      · exact hr2 (HS.region_eq_of_mem (k := .hypMinus) h')
    obtain ⟨r, hrk⟩ := hD.even_of_nonneg hQ ⟨0, GTilde.one_apply 0⟩ hfg
    have hk : 0 < k := by
      have := hD.lt_apply 0
      rw [hf, GTilde.delta_zpow_apply] at this
      exact_mod_cast (show (0 : ℝ) < k by linarith)
    have hm : 1 ≤ r.toNat := by omega
    have hfg' : f = GTilde.delta ^ (2 * (r.toNat : ℕ) : ℤ) * 1 := by
      rw [hfg, hrk]; congr 2; omega
    have hc : (k / 2).toNat = r.toNat := by omega
    show Nonempty (_ ≃ Fin ((k / 2).toNat)) ∧ Nonempty (_ ≃ Fin ((k / 2).toNat))
    rw [hc]
    rcases hQ.lt_or_eq with hq | hq
    · have hp : C.pt ∈ HS.piece 2 .deSitter := hq
      obtain ⟨a, c, hac, hca, hF, hP⟩ := arcs_of_deSitter hp θ
      have key := Δ'.count_deSitter hp hD hDd hm hfg' hac hca (GTilde.one_apply a)
        (GTilde.one_apply c) hF hP
      exact ⟨key true, key false⟩
    · exact ⟨Δ'.count_null hq.symm hD hDd hm hfg' ⟨0, GTilde.one_apply 0⟩ true,
        Δ'.count_null hq.symm hD hDd hm hfg' ⟨0, GTilde.one_apply 0⟩ false⟩

end GammaLinkCircle.DevData

end Main

/-! ## 10. Reading the counts: connected, empty, not connected -/

section Read

variable {X : Type*} [TopologicalSpace X]

theorem isConnected_of_equiv_fin_one {S : Set X} (h : Nonempty (ConnectedComponents S ≃ Fin 1)) :
    IsConnected S := by
  obtain ⟨e⟩ := h
  obtain ⟨x, hx⟩ : S.Nonempty := by
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (e.symm 0)
    exact ⟨y, y.2⟩
  have hall : ∀ y : S, y ∈ connectedComponent (⟨x, hx⟩ : S) := fun y => by
    have : (ConnectedComponents.mk (⟨x, hx⟩ : S)) = ConnectedComponents.mk y :=
      e.injective (Subsingleton.elim _ _)
    rw [ConnectedComponents.coe_eq_coe] at this
    rw [this]; exact mem_connectedComponent
  haveI : PreconnectedSpace S := ⟨by
    rw [show (univ : Set S) = connectedComponent ⟨x, hx⟩ from
      (eq_univ_of_forall hall).symm]
    exact isPreconnected_connectedComponent⟩
  exact ⟨⟨x, hx⟩, isPreconnected_iff_preconnectedSpace.2 inferInstance⟩

theorem eq_empty_of_equiv_fin_zero {S : Set X} (h : Nonempty (ConnectedComponents S ≃ Fin 0)) :
    S = ∅ := by
  obtain ⟨e⟩ := h
  exact eq_empty_iff_forall_notMem.2 fun x hx => (e (ConnectedComponents.mk ⟨x, hx⟩)).elim0

theorem not_isPreconnected_of_equiv_fin {S : Set X} {n : ℕ} (hn : 2 ≤ n)
    (h : Nonempty (ConnectedComponents S ≃ Fin n)) : ¬ IsPreconnected S := by
  obtain ⟨e⟩ := h
  intro hS
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  obtain ⟨y₀, hy₀⟩ := ConnectedComponents.surjective_coe (e.symm ⟨0, by omega⟩)
  obtain ⟨y₁, hy₁⟩ := ConnectedComponents.surjective_coe (e.symm ⟨1, by omega⟩)
  have : (ConnectedComponents.mk y₀ : ConnectedComponents S) = ConnectedComponents.mk y₁ := by
    rw [ConnectedComponents.coe_eq_coe, PreconnectedSpace.connectedComponent_eq_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  rw [hy₀, hy₁] at this
  have h01 := congrArg Fin.val (e.symm.injective this)
  simp at h01

end Read

section Assembly

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **`bbsprop:classising`, the causal clauses, at the HS level** (l.537–545 and l.1040–1059):
for a `(Γ_p, ℓ(p))`-circle `L` of type `t` and developing data `Δ`, the future and past time-like
parts `ℍ^±(𝔢(L))` are, by the type of the line:
* time-like: both nonempty and connected;
* space-like or light-like of degree `2`: both nonempty and connected;
* future BTZ-like, extreme or not: no future, one past component (`ℍ⁻` nonempty, connected);
* past BTZ-like, extreme or not: no past, one future component;
* Misner: no future and no past;
* space-like, light-like or trivial holonomy of degree `k ≥ 4`: `k/2` components each, so a
  non-connected future and a non-connected past. -/
theorem bbsprop_classising_futpast (Δ : C.DevData) {t : LinkType} (ht : C.HasType t) :
    (t.toLine = .timelike → IsConnected (Δ.hypPart true) ∧ IsConnected (Δ.hypPart false)) ∧
    (t.toLine = .spacelike 2 ∨ t.toLine = .lightlike 2 →
      IsConnected (Δ.hypPart true) ∧ IsConnected (Δ.hypPart false)) ∧
    (t.toLine = .btzFuture ∨ t.toLine = .extremeBTZ true →
      Δ.hypPart true = ∅ ∧ IsConnected (Δ.hypPart false)) ∧
    (t.toLine = .btzPast ∨ t.toLine = .extremeBTZ false →
      Δ.hypPart false = ∅ ∧ IsConnected (Δ.hypPart true)) ∧
    (t.toLine = .misner → Δ.hypPart true = ∅ ∧ Δ.hypPart false = ∅) ∧
    (∀ k : ℤ, 4 ≤ k →
      (t.toLine = .spacelike k ∨ t.toLine = .lightlike k ∨ t.toLine = .trivialHolonomy k) →
      Nonempty (ConnectedComponents (Δ.hypPart true) ≃ Fin (k / 2).toNat) ∧
      Nonempty (ConnectedComponents (Δ.hypPart false) ≃ Fin (k / 2).toNat) ∧
      ¬ IsPreconnected (Δ.hypPart true) ∧ ¬ IsPreconnected (Δ.hypPart false)) := by
  obtain ⟨hF, hP⟩ := Δ.hypPart_count ht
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
  · rw [h] at hF hP
    exact ⟨eq_empty_of_equiv_fin_zero hF, eq_empty_of_equiv_fin_zero hP⟩
  · have h2 : 2 ≤ (k / 2).toNat := by omega
    rcases h with h | h | h <;> rw [h] at hF hP <;>
      exact ⟨hF, hP, not_isPreconnected_of_equiv_fin h2 hF, not_isPreconnected_of_equiv_fin h2 hP⟩

end GammaLinkCircle.DevData

end Assembly

/-! ## 11. Instances -/

/-- **Instance: a Misner `𝔢(L)`** (at any `p ∈ dS²`) has empty `ℍ⁺` and `ℍ⁻`, and a closed causal
curve (`GX.GammaLinkCircle.DevData.hasCCC_iff_misner`). -/
theorem exists_misner_futpast :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ Δ.hypPart true = ∅ ∧ Δ.hypPart false = ∅ ∧ Δ.suspStructure.HasCCC := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .deSitter
  obtain ⟨L, _, C, -, hC⟩ := (exists_hasType_listed.1 p hp).1
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨-, -, -, -, hM, -⟩ := Δ.bbsprop_classising_futpast hC
  obtain ⟨h1, h2⟩ := hM rfl
  exact ⟨L, inferInstance, C, Δ, hC, h1, h2,
    Δ.hasCCC_iff_misner.2 (C.hasType_linkType.unique hC)⟩

/-- **Instance: a space-like circle of degree `4`** (at any `p ∈ dS²`, positive) has exactly two
future and two past components, so a non-connected future. -/
theorem exists_spacelike_four_futpast :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.spacelike true 4) ∧
      Nonempty (ConnectedComponents (Δ.hypPart true) ≃ Fin 2) ∧
      Nonempty (ConnectedComponents (Δ.hypPart false) ≃ Fin 2) ∧
      ¬ IsPreconnected (Δ.hypPart true) ∧ ¬ IsPreconnected (Δ.hypPart false) := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .deSitter
  obtain ⟨L, _, C, -, hC⟩ := (exists_hasType_listed.1 p hp).2 true 2 (by norm_num)
  have hC' : C.HasType (.spacelike true 4) := by simpa using hC
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨-, -, -, -, -, hk⟩ := Δ.bbsprop_classising_futpast hC'
  exact ⟨L, inferInstance, C, Δ, hC', hk 4 le_rfl (Or.inl rfl)⟩

/-! ## 12. Complements: openness, the printed `i⁻`, and « space-like with no future » -/

section Complements

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **At a non-time-like `p`, `ℍ^±(𝔢(L))` is open** (it avoids the apices). -/
theorem GammaLinkCircle.DevData.isOpen_hypPart (Δ : C.DevData)
    (hp : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) (b : Bool) : IsOpen (Δ.hypPart b) :=
  Δ.isOpen_cov_image (Δ.isOpen_hypLift b) fun _ hq => Δ.hypLift_regular hp hq

/-- **With the printed `i⁻` at `p ∈ ∂ℍ²₊`, « `𝔢(v)` meets `ℍ²₋` iff `v ∈ i⁻` » fails**: a
tangent direction lies in the printed `i⁻(ℓ(p)) = {B(p, ·) ≥ 0}` (l.828–833), and its segment
does not meet `ℍ²₋`. The corrected `i⁻ ∖ T` of DEC-218 (b) is exact (`GX.hypSide_bdPlus`). -/
theorem exists_mem_iMinus_segment_not_hypMinus {p : HS 2} (hp : p ∈ HS.piece 2 .bdPlus) :
    ∃ w : 𝕄, tpMk p w ≠ 0 ∧ dirOf p w ∈ iMinus p ∧
      ¬ ∃ t ∈ Ioo 0 Real.pi, arcPt p w t ∈ HS.piece 2 .hypMinus := by
  have hQ : Causal.Flat.minkQ (p : 𝕄) = 0 := hp.1
  have hw := tpMk_jVec_ne_zero p (norm_snd_of_null hQ)
  have hT : dirOf p (jVec p) ∈ tangentDirs p := by
    rw [tangentDirs_eq hQ]; exact Or.inl rfl
  refine ⟨jVec p, hw, ?_, fun h => ?_⟩
  · rw [iMinus_of_bdPlus hp, lightDomain_deSitter_eq hQ]
    exact le_of_eq (show nullPairing p (dirOf p (jVec p)) = 0 from hT).symm
  · have h' := (exists_arcPt_mem_iff hQ.symm.le hw false).1 h
    rw [(hypSide_bdPlus' hp).2] at h'
    exact (show (0 : ℝ) < nullPairing p (dirOf p (jVec p)) from h').ne'
      (show nullPairing p (dirOf p (jVec p)) = 0 from hT)

/-- A trivial holonomy `δᵏ` has degree `k ≥ 2`, even. -/
theorem GammaLinkCircle.HasType.trivialHolonomy_two_le {k : ℤ}
    (ht : C.HasType (.trivialHolonomy k)) : Even k ∧ 2 ≤ k := by
  obtain ⟨θ, -, E, D, f, h, hr1, hr2, hf⟩ := ht
  have hQ : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄) := by
    by_contra hq
    push Not at hq
    rcases Causal.Flat.isFutureTimelike_or_neg hq with h' | h'
    · exact hr1 (HS.region_eq_of_mem (k := .hypPlus) h')
    · exact hr2 (HS.region_eq_of_mem (k := .hypMinus) h')
  have he := h.even_of_nonneg hQ ⟨0, GTilde.one_apply 0⟩ (by rw [hf, mul_one])
  have hk : 0 < k := by
    have := h.lt_apply 0
    rw [hf, GTilde.delta_zpow_apply] at this
    exact_mod_cast (show (0 : ℝ) < k by linarith)
  obtain ⟨r, rfl⟩ := he
  exact ⟨⟨r, rfl⟩, by omega⟩

/-- **At `p ∈ dS²`, « no future » characterizes the future BTZ-like and the Misner lines**: among
the singular lines at a space-like point, `ℍ⁺(𝔢(L)) = ∅` iff `L` is future BTZ-like or Misner.
So « space-like, but has no future » (l.538), read as a characterization (an iff), is refuted:
Misner lines (l.541, « no future and no past ») are space-like with no future too; corrected:
« space-like, with no future but a past ». -/
theorem GammaLinkCircle.DevData.hypPart_true_eq_empty_iff (Δ : C.DevData) {t : LinkType}
    (ht : C.HasType t) (hp : C.pt ∈ HS.piece 2 .deSitter) :
    Δ.hypPart true = ∅ ↔ t = .btzFuture ∨ t = .misner := by
  obtain ⟨hF, -⟩ := Δ.hypPart_count ht
  have hr := HS.region_eq_of_mem hp
  have key : Δ.hypPart true = ∅ ↔ t.futureCount = 0 := by
    obtain ⟨e⟩ := hF
    constructor
    · intro h
      by_contra hn
      obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (e.symm ⟨0, Nat.pos_of_ne_zero hn⟩)
      exact Set.eq_empty_iff_forall_notMem.1 h y.1 y.2
    · intro h
      exact eq_empty_of_equiv_fin_zero ⟨e.trans (finCongr h)⟩
  rw [key]
  have hreg : ∀ k : HSPiece, HS.region C.pt = k → k = .deSitter := fun k hk => hk ▸ hr
  obtain ⟨θ, -, E, D, f, h, hpt⟩ := id ht
  rcases t with ⟨b', a⟩ | _ | _ | _ | b' | b' | ⟨s', k⟩ | ⟨b', s', k⟩ | k
  · cases b' <;> exact absurd (hreg _ hpt.1) (by decide)
  · simp [LinkType.futureCount, LinkType.toLine, LineType.futureCount]
  · simp [LinkType.futureCount, LinkType.toLine, LineType.futureCount]
  · simp [LinkType.futureCount, LinkType.toLine, LineType.futureCount]
  · cases b' <;> exact absurd (hreg _ hpt.1) (by decide)
  · cases b' <;> exact absurd (hreg _ hpt.1) (by decide)
  · obtain ⟨-, h2⟩ := GammaLinkCircle.HasType.degree_even (c := true) (Or.inl ht)
    simp only [LinkType.futureCount, LinkType.toLine, LineType.futureCount, reduceCtorEq,
      or_self, iff_false]
    omega
  · cases b' <;> cases s' <;> exact absurd (hreg _ hpt.1) (by decide)
  · obtain ⟨-, h2⟩ := ht.trivialHolonomy_two_le
    simp only [LinkType.futureCount, LinkType.toLine, LineType.futureCount, reduceCtorEq,
      or_self, iff_false]
    omega

/-- **Instance: a space-like line with no future which is not future BTZ-like** (a Misner line,
at any `p ∈ dS²`): the characterization « space-like, no future » of l.538 also admits Misner (refuted as an iff). -/
theorem exists_spacelike_noFuture_misner :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.pt ∈ HS.piece 2 .deSitter ∧ Δ.hypPart true = ∅ ∧ C.linkType ≠ .btzFuture := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .deSitter
  obtain ⟨L, _, C, hCp, hC⟩ := (exists_hasType_listed.1 p hp).1
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp' : C.pt ∈ HS.piece 2 .deSitter := hCp ▸ hp
  refine ⟨L, inferInstance, C, Δ, hp', (Δ.hypPart_true_eq_empty_iff hC hp').2 (Or.inr rfl), ?_⟩
  rw [C.hasType_linkType.unique hC]
  decide

end Complements

end GX
