import Causal.OneRelation
import Causal.StablyCausal
import Causal.CompactJ
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The space of the causal segments: limits of causal curves, and compactness

Lecture notes `lectures/ett`, Chapter 4, target T-abs-curve-space, items 1, 3 and 4. Layer 1: no metric and no model. **No label is marked**:
there is no paper label. Everything is on `≤` alone: « causally arc-connected » is `C.forget.CausallyArcConnected`, which
`CausallyArcConnected.forget` gives from `C.CausallyArcConnected`.

A *causal segment* from `p` to `q` is the image of a causal curve `c : [0,1] → M` with `c 0 = p`, `c 1 = q` (`IsCausalSegment`). The set `𝒮(p,q)`
of the causal segments (`causalSegments`) is a subset of mathlib's `NonemptyCompacts M`, with the Vietoris topology. This topology is defined
without a distance; for every distance of `M` it is the one of the Hausdorff distance (`tendsto_nonemptyCompacts_iff`).

## What is proved

1. `exists_subseq_tendsto_causalSegment`: causal segments `Γ_n` from `p_n` to `q_n`, contained in one compact set, with `p_n → p`, `q_n → q`, have a
   subsequence which converges to a causal segment from `p` to `q`, and every limit of a subsequence is one. The second half does not use the
   compact set: `mem_causalSegments_of_tendsto`, for any filter; `isClosed_causalSegments`: the set of the `(p, q, Γ)` is closed.
   `isCausalSegment_iff`: a compact set is a causal segment from `p` to `q` if and only if it is connected, totally ordered by `≤`, with least
   element `p` and greatest element `q`. `GloballyHyperbolic.exists_subseq_tendsto_causalSegment`: for a globally hyperbolic and tarentin spacetime
   no compact set is asked.
3. `globallyHyperbolic_of_isCompact_causalSegments` (a), `GloballyHyperbolic.isCompact_causalSegments` (b),
   `globallyHyperbolic_iff_isCompact_causalSegments`. `diamond_eq_biUnion_causalSegments`: `J(p,q)` is the union of the sets of `𝒮(p,q)`.
4. `locallyCompactSpace_of_causallyCompact`: a tarentin spacetime with compact intervals is locally compact. The library has it for a globally
   hyperbolic one (`locallyCompactSpace_of_globallyHyperbolic`), with the same proof; the absence of time loop is not used.

Item 2, the uniform convergence, is in `CurveSpaceUniform`; `CurveSpaceExample` applies the results to Minkowski space.

## Hypothesis checklist

| the notes | here |
|---|---|
| spacetime: Hausdorff, countable basis | ✓ carried in 1 and 3 (b); ⚠ weakened: not used in 3 (a); only Hausdorff in 4 |
| locally compact | ✓ carried in 1; a consequence of 4 in 3 (b) |
| causally arc-connected | ✓ carried in 1 and 3, for `≤` only; not used in 4 |
| without time loop | ✓ carried in 1 and 3; ⚠ weakened: not used in 4 |
| `≤` closed in `M × M` | ✓ carried in 1; a consequence of the other hypotheses in 3 (b) |
| all the `Γ_n` in one compact set | ✓ carried in 1 for the existence; ⚠ weakened: not used for the limits |
| tarentin | ✓ carried in 3 (b) and 4; ⚠ weakened: not used in 3 (a) |

## SCOPE (disclosed)

* A causal segment is a set: two curves with the same image give the same point of `𝒮(p,q)`. A curve need not be injective, but in the absence of
  time loop it returns to no point that it has left.
* The relation is the one of `M`; the segments of an open subset are not studied.
* It is not studied whether 3 (b) needs « tarentin ».

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

universe u

namespace Causal

/-! ## Topology: the sets on which a clock is injective -/

section Topology

variable {M : Type u} [TopologicalSpace M]

/-- A family `z` of points of a compact set `K`, whose cluster points are in `G`, converges to `w ∈ G` as soon as `T ∘ z` converges to `T w`,
if `T` is continuous, and injective on `G`. -/
private theorem tendsto_of_injOn {ι : Type*} {l : Filter ι} {z : ι → M} {T : M → ℝ} (hT : Continuous T) {K G : Set M} (hK : IsCompact K)
    (hz : ∀ᶠ i in l, z i ∈ K) (hG : ∀ y, MapClusterPt y l z → y ∈ G) (hi : InjOn T G) {w : M} (hw : w ∈ G)
    (h : Tendsto (T ∘ z) l (𝓝 (T w))) : Tendsto z l (𝓝 w) := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt hz fun y _ hy => hi (hG y hy) hw ?_
  have h1 : MapClusterPt (T y) l (T ∘ z) := hy.continuousAt_comp hT.continuousAt
  by_contra hne
  exact (h1.clusterPt.mono h).ne (disjoint_iff.1 (disjoint_nhds_nhds.2 hne))

/-- **Points of sets which converge.** Let `Γ i → G` for the Vietoris topology, `z i ∈ Γ i`, and let `T` be continuous, and injective on `G`. If
`T (z i) → T w` with `w ∈ G`, then `z i → w`. -/
theorem tendsto_of_mem_of_tendsto [T2Space M] [LocallyCompactSpace M] {ι : Type*} {l : Filter ι} {Γ : ι → NonemptyCompacts M}
    {G : NonemptyCompacts M} (hΓ : Tendsto Γ l (𝓝 G)) {z : ι → M} (hz : ∀ᶠ i in l, z i ∈ (Γ i : Set M)) {T : M → ℝ} (hT : Continuous T)
    (hi : InjOn T (G : Set M)) {w : M} (hw : w ∈ (G : Set M)) (h : Tendsto (T ∘ z) l (𝓝 (T w))) : Tendsto z l (𝓝 w) := by
  have hev : ∀ U : Set M, IsOpen U → (G : Set M) ⊆ U → ∀ᶠ i in l, z i ∈ U := fun U hU hGU => by
    filter_upwards [hΓ.eventually ((NonemptyCompacts.isOpen_subsets_of_isOpen hU).mem_nhds hGU), hz] with i h1 h2 using h1 h2
  obtain ⟨K, hK, hGK⟩ := exists_compact_superset G.isCompact
  refine tendsto_of_injOn hT hK ((hev _ isOpen_interior hGK).mono fun i hi => interior_subset hi) (fun y hy => ?_) hi hw h
  by_contra hyG
  obtain ⟨U, V, hU, hV, hyU, hGV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact isCompact_singleton G.isCompact
    (disjoint_singleton_left.2 hyG)
  obtain ⟨i, h1, h2⟩ := ((hy.frequently (hU.mem_nhds (hyU rfl))).and_eventually (hev V hV hGV)).exists
  exact disjoint_left.1 hUV h1 h2

/-- **The clock as a parameter.** If `T` is injective on the compact set `Γ`, with `T(Γ) = [T p, T q]`, then `Γ` is the image of a map `c`,
continuous on `[0,1]`, with `T (c s) = T p + s (T q - T p)`. -/
theorem exists_param [T2Space M] {T : M → ℝ} (hT : Continuous T) {Γ : Set M} (hΓ : IsCompact Γ) (hi : InjOn T Γ) {p q : M} (hp : p ∈ Γ)
    (hq : q ∈ Γ) (hpq : T p ≤ T q) (him : T '' Γ = Icc (T p) (T q)) : ∃ c : ℝ → M, ContinuousOn c (Icc 0 1) ∧ c 0 = p ∧ c 1 = q ∧
      c '' Icc 0 1 = Γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, T (c s) = T p + s * (T q - T p) := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∃ z ∈ Γ, T z = T p + s * (T q - T p) := fun s hs => by
    have : T p + s * (T q - T p) ∈ T '' Γ := by
      rw [him]
      exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    exact this
  haveI : Nonempty M := ⟨p⟩
  choose! c hc hTc using h1
  refine ⟨c, fun t ht => ?_, ?_, ?_, ?_, hTc⟩
  · refine tendsto_of_injOn hT hΓ (eventually_mem_nhdsWithin.mono hc) (fun y hy => ?_) hi (hc t ht) ?_
    · exact hΓ.isClosed.mem_of_mapClusterPt hy (eventually_mem_nhdsWithin.mono hc)
    · have h2 : Tendsto (fun s : ℝ => T p + s * (T q - T p)) (𝓝[Icc 0 1] t) (𝓝 (T (c t))) := by
        rw [hTc t ht]
        exact (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
      exact h2.congr' (eventually_mem_nhdsWithin.mono fun s hs => (hTc s hs).symm)
  · exact hi (hc 0 (by simp)) hp (by rw [hTc 0 (by simp)]; ring)
  · exact hi (hc 1 (by simp)) hq (by rw [hTc 1 (by simp)]; ring)
  · refine Subset.antisymm (image_subset_iff.2 hc) fun z hz => ?_
    have h2 : T z ∈ Icc (T p) (T q) := him ▸ mem_image_of_mem T hz
    rcases hpq.eq_or_lt with h | h
    · refine ⟨0, by simp, hi (hc 0 (by simp)) hz ?_⟩
      rw [hTc 0 (by simp)]
      linarith [h2.1, h2.2]
    · have h3 : 0 < T q - T p := sub_pos.2 h
      have h4 : (T z - T p) / (T q - T p) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 h2.1) h3.le, (div_le_one h3).2 (by linarith [h2.2])⟩
      refine ⟨_, h4, hi (hc _ h4) hz ?_⟩
      rw [hTc _ h4, div_mul_cancel₀ _ h3.ne']
      ring

/-- **A limit of connected compact sets is connected.** -/
theorem isClosed_setOf_isPreconnected [T2Space M] : IsClosed {K : NonemptyCompacts M | IsPreconnected (K : Set M)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro K hK
  rw [mem_compl_iff, mem_setOf_eq, isPreconnected_iff_subset_of_fully_disjoint_closed K.isCompact.isClosed] at hK
  push Not at hK
  obtain ⟨u, v, hu, hv, hKuv, huv, hKu, hKv⟩ := hK
  obtain ⟨U, V, hU, hV, hUu, hVv, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (K.isCompact.inter_right hu) (K.isCompact.inter_right hv)
    (huv.mono inter_subset_right inter_subset_right)
  obtain ⟨x, hxK, hxu⟩ := not_subset.1 hKu
  obtain ⟨y, hyK, hyv⟩ := not_subset.1 hKv
  have hKUV : (K : Set M) ⊆ U ∪ V := fun z hz => (hKuv hz).imp (fun h => hUu ⟨hz, h⟩) fun h => hVv ⟨hz, h⟩
  filter_upwards [(NonemptyCompacts.isOpen_subsets_of_isOpen (hU.union hV)).mem_nhds hKUV,
    (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU).mem_nhds ⟨y, hyK, hUu ⟨hyK, (hKuv hyK).resolve_right hyv⟩⟩,
    (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV).mem_nhds ⟨x, hxK, hVv ⟨hxK, (hKuv hxK).resolve_left hxu⟩⟩] with L h1 h2 h3 hL
  obtain ⟨z, -, hz⟩ := hL U V hU hV h1 h2 h3
  exact disjoint_left.1 hUV hz.1 hz.2

/-- On a metrizable space the space of the non-empty compact sets is metrizable. -/
theorem metrizableSpace_nonemptyCompacts [MetrizableSpace M] : MetrizableSpace (NonemptyCompacts M) := by
  letI := metrizableSpaceMetric M
  exact inferInstance

end Topology

/-- **The topology of the space of the compact sets does not depend on a distance**: for every distance of `X`, a family converges for the
Vietoris topology if and only if the Hausdorff distance to the limit tends to `0`. -/
theorem tendsto_nonemptyCompacts_iff {X ι : Type*} [MetricSpace X] {l : Filter ι} {Γ : ι → NonemptyCompacts X} {G : NonemptyCompacts X} :
    Tendsto Γ l (𝓝 G) ↔ Tendsto (fun i => Metric.hausdorffDist (Γ i : Set X) G) l (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {p q x y z : M} {Γ : Set M}

/-! ## The causal segments -/

variable (C) in
/-- **A causal segment from `p` to `q`**: the image of a causal curve `c : [0,1] → M` with `c 0 = p` and `c 1 = q`. -/
def IsCausalSegment (p q : M) (Γ : Set M) : Prop := ∃ c : ℝ → M, C.CausalCurveOn ⊤ c 0 1 ∧ c 0 = p ∧ c 1 = q ∧ c '' Icc 0 1 = Γ

variable (C) in
/-- **The space `𝒮(p,q)` of the causal segments from `p` to `q`**, as a subset of the space of the non-empty compact sets of `M`, with the
Vietoris topology. -/
def causalSegments (p q : M) : Set (NonemptyCompacts M) := {Γ | C.IsCausalSegment p q Γ}

theorem mem_causalSegments {Γ : NonemptyCompacts M} : Γ ∈ C.causalSegments p q ↔ C.IsCausalSegment p q Γ := Iff.rfl

theorem IsCausalSegment.isCompact (h : C.IsCausalSegment p q Γ) : IsCompact Γ := by
  obtain ⟨c, hc, -, -, rfl⟩ := h
  exact isCompact_Icc.image_of_continuousOn (hc.continuousOn C.isRelFamily_le)

/-- A causal segment from `p` to `q` is connected, totally ordered by `≤`, with least element `p` and greatest element `q`. -/
theorem IsCausalSegment.order (h : C.IsCausalSegment p q Γ) : IsConnected Γ ∧ (∀ x ∈ Γ, ∀ y ∈ Γ, C.le ⊤ x y ∨ C.le ⊤ y x) ∧ p ∈ Γ ∧ q ∈ Γ ∧
    ∀ x ∈ Γ, C.le ⊤ p x ∧ C.le ⊤ x q := by
  obtain ⟨c, hc, rfl, rfl, rfl⟩ := h
  refine ⟨(isConnected_Icc zero_le_one).image c (hc.continuousOn C.isRelFamily_le), ?_, ⟨0, by simp⟩, ⟨1, by simp⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact (le_total s t).imp (fun h => hc.le_of_le hs.1 h ht.2) fun h => hc.le_of_le ht.1 h hs.2
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨hc.le_of_le le_rfl hs.1 hs.2, hc.le_of_le hs.1 hs.2 le_rfl⟩

theorem IsCausalSegment.subset_diamond (h : C.IsCausalSegment p q Γ) : Γ ⊆ C.diamond ⊤ p q := fun x hx => mem_diamond.2 (h.order.2.2.2.2 x hx)

/-- A strict clock is injective on a totally ordered set. -/
theorem injOn_of_strict {T : M → ℝ} (hs : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (ho : ∀ x ∈ Γ, ∀ y ∈ Γ, C.le ⊤ x y ∨ C.le ⊤ y x) :
    InjOn T Γ := fun x hx y hy hxy => by
  by_contra hne
  rcases ho x hx y hy with h | h
  · exact (hs x y h hne).ne hxy
  · exact (hs y x h (Ne.symm hne)).ne' hxy

theorem le_of_strict {T : M → ℝ} (hs : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (h : C.le ⊤ x y) : T x ≤ T y := by
  by_cases e : x = y
  · rw [e]
  · exact (hs x y h e).le

/-- On a totally ordered set, a strict clock gives the order. -/
theorem le_of_clock_le {T : M → ℝ} (hs : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (ho : ∀ x ∈ Γ, ∀ y ∈ Γ, C.le ⊤ x y ∨ C.le ⊤ y x)
    (hx : x ∈ Γ) (hy : y ∈ Γ) (h : T x ≤ T y) : C.le ⊤ x y := by
  rcases ho x hx y hy with h' | h'
  · exact h'
  · rw [injOn_of_strict hs ho hx hy (le_antisymm h (le_of_strict hs h'))]
    exact C.le_refl trivial

/-- The values of a strict clock on a connected, totally ordered set with least element `p` and greatest element `q`. -/
theorem image_clock_eq_Icc {T : M → ℝ} (hT : Continuous T) (hs : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (hco : IsConnected Γ) (hp : p ∈ Γ)
    (hq : q ∈ Γ) (hb : ∀ x ∈ Γ, C.le ⊤ p x ∧ C.le ⊤ x q) : T '' Γ = Icc (T p) (T q) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨le_of_strict hs (hb x hx).1, le_of_strict hs (hb x hx).2⟩
  · exact (hco.isPreconnected.image T hT.continuousOn).Icc_subset (mem_image_of_mem T hp) (mem_image_of_mem T hq)

/-- In a causally arc-connected spacetime, a relation between two points of a causally convex set contained in the open set `N` is a relation of `N`. -/
theorem le_opens_of_causallyConvexIn (hC : C.forget.CausallyArcConnected) {V : Set M} {N : Opens M} (hV : C.CausallyConvexIn V ⊤)
    (hVN : V ⊆ N) (hx : x ∈ V) (hy : y ∈ V) (h : C.le ⊤ x y) : C.le N x y := by
  obtain ⟨d, hd, rfl, rfl⟩ := (forget_causallyArcConnected_iff.1 hC ⊤ x y).1 h
  have h1 : C.CausalCurveOn N d 0 1 := CurveOn.restrict hd le_rfl le_rfl le_top fun t ht =>
    hVN (hV.2 _ hx _ hy (mem_diamond.2 ⟨hd.le_of_le le_rfl ht.1 ht.2, hd.le_of_le ht.1 ht.2 le_rfl⟩))
  exact h1.le_of_le le_rfl zero_le_one le_rfl

/-- **A totally ordered continuous map is a causal curve**, in a causally arc-connected and strongly causal spacetime. -/
theorem causalCurveOn_of_continuousOn (hC : C.forget.CausallyArcConnected) (hS : C.StronglyCausal) {c : ℝ → M} {a b : ℝ}
    (hc : ContinuousOn c (Icc a b)) (hm : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → C.le ⊤ (c s) (c t)) : C.CausalCurveOn ⊤ c a b := by
  refine ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩
  obtain ⟨V, hV, hVN, hVc⟩ := hS (c t) N (N.isOpen.mem_nhds htN)
  obtain ⟨O, hO, hOV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hc t ht hV)
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
  exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => le_opens_of_causallyConvexIn hC hVc hVN (hOV ⟨hlu ⟨h1, h2.trans h3⟩, hs⟩)
    (hOV ⟨hlu ⟨h1.trans h2, h3⟩, hs'⟩) (hm s hs s' hs' h2.le)⟩

/-! ## 4. Compact intervals make a tarentin spacetime locally compact -/

/-- **4. A tarentin spacetime with compact intervals is locally compact.** -/
theorem locallyCompactSpace_of_causallyCompact [T2Space M] (hT : C.Tarentin) (hK : C.CausallyCompact) : LocallyCompactSpace M := by
  haveI : WeaklyLocallyCompactSpace M := ⟨fun x => by
    obtain ⟨p, -, q, -, hx⟩ := hT x univ univ_mem
    exact ⟨C.diamond ⊤ p q, hK p q, mem_of_superset (isOpen_openDiamond.mem_nhds hx) openDiamond_subset_diamond⟩⟩
  infer_instance

/-! ## 1. Limits of causal segments -/

/-- **The causal segments, described by the order.** A compact set is a causal segment from `p` to `q` if and only if it is connected, totally
ordered by `≤`, with least element `p` and greatest element `q`. -/
theorem isCausalSegment_iff [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] (hC : C.forget.CausallyArcConnected)
    (hc : C.IsCausal) (hcl : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hΓ : IsCompact Γ) :
    C.IsCausalSegment p q Γ ↔ IsConnected Γ ∧ (∀ x ∈ Γ, ∀ y ∈ Γ, C.le ⊤ x y ∨ C.le ⊤ y x) ∧ p ∈ Γ ∧ q ∈ Γ ∧
      ∀ x ∈ Γ, C.le ⊤ p x ∧ C.le ⊤ x q := by
  refine ⟨IsCausalSegment.order, fun ⟨hco, ho, hp, hq, hb⟩ => ?_⟩
  obtain ⟨T, hT, hs⟩ := (stablyCausal_of_isClosed_le hcl hc).hasTimeFunction
  have hS : C.StronglyCausal := stronglyCausal_of_isClosed_le (C := C.forget) hC hc hcl
  have hpq : T p ≤ T q := le_of_strict hs (hb q hq).1
  obtain ⟨c, hcc, h0, h1, him, hTc⟩ := exists_param hT hΓ (injOn_of_strict hs ho) hp hq hpq (image_clock_eq_Icc hT hs hco hp hq hb)
  have hcΓ : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Γ := fun s hs => him ▸ mem_image_of_mem c hs
  refine ⟨c, causalCurveOn_of_continuousOn hC hS hcc fun s hs' t ht hst => ?_, h0, h1, him⟩
  refine le_of_clock_le hs ho (hcΓ s hs') (hcΓ t ht) ?_
  rw [hTc s hs', hTc t ht]
  nlinarith

/-- **1, closedness.** The set of the `(p, q, Γ)` with `Γ` a causal segment from `p` to `q` is closed. -/
theorem isClosed_causalSegments [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] (hC : C.forget.CausallyArcConnected)
    (hc : C.IsCausal) (hcl : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) :
    IsClosed {w : (M × M) × NonemptyCompacts M | w.2 ∈ C.causalSegments w.1.1 w.1.2} := by
  have hprod : ∀ {f g : (M × M) × NonemptyCompacts M → NonemptyCompacts M}, Continuous f → Continuous g →
      Continuous fun w => f w ×ˢ g w := fun hf hg => NonemptyCompacts.continuous_prod.comp (hf.prodMk hg)
  have c1 : Continuous fun w : (M × M) × NonemptyCompacts M => ({w.1.1} : NonemptyCompacts M) :=
    NonemptyCompacts.continuous_singleton.comp (continuous_fst.comp continuous_fst)
  have c2 : Continuous fun w : (M × M) × NonemptyCompacts M => ({w.1.2} : NonemptyCompacts M) :=
    NonemptyCompacts.continuous_singleton.comp (continuous_snd.comp continuous_fst)
  have hcl' : IsClosed {z : M × M | C.le ⊤ z.2 z.1} := hcl.preimage continuous_swap
  have h1 := isClosed_setOf_isPreconnected.preimage (continuous_snd (X := M × M) (Y := NonemptyCompacts M))
  have h2 := (NonemptyCompacts.isClosed_subsets_of_isClosed (hcl.union hcl')).preimage (hprod continuous_snd continuous_snd)
  have h3 := (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed isClosed_diagonal).preimage (hprod c1 continuous_snd)
  have h4 := (NonemptyCompacts.isClosed_inter_nonempty_of_isClosed isClosed_diagonal).preimage (hprod c2 continuous_snd)
  have h5 := (NonemptyCompacts.isClosed_subsets_of_isClosed hcl).preimage (hprod c1 continuous_snd)
  have h6 := (NonemptyCompacts.isClosed_subsets_of_isClosed hcl).preimage (hprod continuous_snd c2)
  convert h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6)))) using 1
  ext ⟨⟨a, b⟩, G⟩
  rw [mem_setOf_eq, mem_causalSegments, isCausalSegment_iff hC hc hcl G.isCompact]
  simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, NonemptyCompacts.coe_prod, NonemptyCompacts.coe_singleton]
  constructor
  · rintro ⟨g1, g2, g3, g4, g5⟩
    refine ⟨g1.isPreconnected, ?_, ⟨(a, a), ⟨rfl, g3⟩, rfl⟩, ⟨(b, b), ⟨rfl, g4⟩, rfl⟩, ?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩; exact g2 x hx y hy
    · rintro ⟨x, y⟩ ⟨rfl, hy⟩; exact (g5 y hy).1
    · rintro ⟨x, y⟩ ⟨hx, rfl⟩; exact (g5 x hx).2
  · rintro ⟨g1, g2, ⟨⟨x, x'⟩, ⟨hx, g3⟩, hxx⟩, ⟨⟨y, y'⟩, ⟨hy, g4⟩, hyy⟩, g5, g6⟩
    obtain rfl : x = a := hx
    obtain rfl : y = b := hy
    obtain rfl : x = x' := hxx
    obtain rfl : y = y' := hyy
    exact ⟨⟨G.nonempty, g1⟩, fun x hx y hy => g2 (mk_mem_prod hx hy), g3, g4, fun z hz =>
      ⟨g5 (mk_mem_prod rfl hz), g6 (mk_mem_prod hz rfl)⟩⟩

/-- **1, the limits.** If `p_i → p`, `q_i → q` and `Γ_i → G`, with `Γ_i` a causal segment from `p_i` to `q_i`, then `G` is a causal segment from `p`
to `q`. No compact set containing the `Γ_i` is asked. -/
theorem mem_causalSegments_of_tendsto [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] (hC : C.forget.CausallyArcConnected)
    (hc : C.IsCausal) (hcl : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) {ι : Type*} {l : Filter ι} [l.NeBot] {a b : ι → M}
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 q)) {Γ : ι → NonemptyCompacts M} (hΓ : ∀ᶠ i in l, Γ i ∈ C.causalSegments (a i) (b i))
    {G : NonemptyCompacts M} (hG : Tendsto Γ l (𝓝 G)) : G ∈ C.causalSegments p q :=
  (isClosed_causalSegments hC hc hcl).mem_of_tendsto ((ha.prodMk_nhds hb).prodMk_nhds hG) hΓ

/-- **1. Limits of curves.** Let `M` be locally compact, Hausdorff, with a countable basis, causally arc-connected, without time loop, with `≤`
closed. Let `Γ_n` be a causal segment from `p_n` to `q_n`, all contained in one compact set, with `p_n → p` and `q_n → q`. Then a subsequence of
`(Γ_n)` converges to a causal segment from `p` to `q`, and every limit of a subsequence is one. -/
theorem exists_subseq_tendsto_causalSegment [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (hC : C.forget.CausallyArcConnected) (hc : C.IsCausal) (hcl : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) {K : Set M} (hK : IsCompact K)
    {a b : ℕ → M} (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q)) {Γ : ℕ → NonemptyCompacts M}
    (hΓ : ∀ n, Γ n ∈ C.causalSegments (a n) (b n)) (hΓK : ∀ n, (Γ n : Set M) ⊆ K) :
    (∃ G ∈ C.causalSegments p q, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Γ ∘ φ) atTop (𝓝 G)) ∧
      ∀ G, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (Γ ∘ φ) atTop (𝓝 G) → G ∈ C.causalSegments p q := by
  have key : ∀ G, ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (Γ ∘ φ) atTop (𝓝 G) → G ∈ C.causalSegments p q := fun G φ hφ hG =>
    mem_causalSegments_of_tendsto hC hc hcl (ha.comp hφ.tendsto_atTop) (hb.comp hφ.tendsto_atTop) (Eventually.of_forall fun n => hΓ (φ n)) hG
  refine ⟨?_, key⟩
  haveI : MetrizableSpace (NonemptyCompacts M) := metrizableSpace_nonemptyCompacts
  obtain ⟨G, -, φ, hφ, hG⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hK).tendsto_subseq hΓK
  exact ⟨G, key G φ hφ hG, φ, hφ, hG⟩

/-- **1, for a globally hyperbolic and tarentin spacetime**: no compact set is asked, since the causal segments from `p_n` to `q_n` are all
contained in one. -/
theorem GloballyHyperbolic.exists_subseq_tendsto_causalSegment [T2Space M] [SecondCountableTopology M] (hG : C.GloballyHyperbolic)
    (hT : C.Tarentin) (hC : C.forget.CausallyArcConnected) {a b : ℕ → M} (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q))
    {Γ : ℕ → NonemptyCompacts M} (hΓ : ∀ n, Γ n ∈ C.causalSegments (a n) (b n)) :
    ∃ G ∈ C.causalSegments p q, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Γ ∘ φ) atTop (𝓝 G) := by
  haveI := locallyCompactSpace_of_causallyCompact hT hG.2
  refine (Causality.exists_subseq_tendsto_causalSegment hC hG.1 (hG.isClosed_le hT)
    (CausallyCompact.compactJ hT hG.2 _ _ ha.isCompact_insert_range hb.isCompact_insert_range) ha hb hΓ fun n x hx => ?_).1
  have hx' := mem_diamond.1 (IsCausalSegment.subset_diamond (hΓ n) hx)
  exact ⟨⟨a n, mem_insert_of_mem _ ⟨n, rfl⟩, hx'.1⟩, ⟨b n, mem_insert_of_mem _ ⟨n, rfl⟩, hx'.2⟩⟩

/-! ## 3. Compactness of the space of the causal segments -/

/-- The interval `J(p,q)` is the union of the causal segments from `p` to `q`. -/
theorem diamond_eq_biUnion_causalSegments (hC : C.forget.CausallyArcConnected) :
    C.diamond ⊤ p q = ⋃ Γ ∈ C.causalSegments p q, (Γ : Set M) := by
  refine Subset.antisymm (fun z hz => ?_) (iUnion₂_subset fun Γ hΓ => IsCausalSegment.subset_diamond hΓ)
  rw [mem_diamond] at hz
  have hC' := forget_causallyArcConnected_iff.1 hC
  obtain ⟨c₁, hc₁, rfl, rfl⟩ := (hC' ⊤ p z).1 hz.1
  obtain ⟨c₂, hc₂, h0, rfl⟩ := (hC' ⊤ _ q).1 hz.2
  have h2 : CurveOn C.le ⊤ (fun t => c₂ (1 * t + (-1))) 1 2 := CurveOn.comp_affine one_pos (by norm_num; exact hc₂)
  have h3 := CurveOn.concat C.isRelFamily_le hc₁ h2 zero_le_one one_le_two (by simp [h0])
  have h4 := CurveOn.comp_affine (k := 2) (m := 0) (a' := 0) (b' := 1) two_pos (by norm_num; exact h3)
  have hseg : C.IsCausalSegment (c₁ 0) (c₂ 1) _ := ⟨_, h4, by simp, by norm_num, rfl⟩
  refine mem_iUnion₂.2 ⟨⟨⟨_, hseg.isCompact⟩, hseg.order.1.nonempty⟩, hseg, 1 / 2, by norm_num, by norm_num⟩

/-- **3 (a), the intervals.** If `𝒮(p,q)` is compact, `J(p,q)` is compact. -/
theorem isCompact_diamond_of_isCompact_causalSegments (hC : C.forget.CausallyArcConnected) (h : IsCompact (C.causalSegments p q)) :
    IsCompact (C.diamond ⊤ p q) := by
  rw [diamond_eq_biUnion_causalSegments hC]
  exact NonemptyCompacts.isCompact_biUnion_coe_of_isCompact h

/-- **3 (a).** If every `𝒮(p,q)` is compact, and if there is no time loop, `M` is globally hyperbolic. -/
theorem globallyHyperbolic_of_isCompact_causalSegments (hC : C.forget.CausallyArcConnected) (hc : C.IsCausal)
    (h : ∀ p q, IsCompact (C.causalSegments p q)) : C.GloballyHyperbolic :=
  ⟨hc, fun p q => isCompact_diamond_of_isCompact_causalSegments hC (h p q)⟩

/-- **3 (b).** If `M` is tarentin and globally hyperbolic, every `𝒮(p,q)` is compact. -/
theorem GloballyHyperbolic.isCompact_causalSegments [T2Space M] [SecondCountableTopology M] (hG : C.GloballyHyperbolic) (hT : C.Tarentin)
    (hC : C.forget.CausallyArcConnected) (p q : M) : IsCompact (C.causalSegments p q) := by
  haveI := locallyCompactSpace_of_causallyCompact hT hG.2
  refine (NonemptyCompacts.isCompact_subsets_of_isCompact (hG.2 p q)).of_isClosed_subset ?_ fun Γ hΓ => IsCausalSegment.subset_diamond hΓ
  exact (isClosed_causalSegments hC hG.1 (hG.isClosed_le hT)).preimage (by fun_prop : Continuous fun Γ : NonemptyCompacts M => ((p, q), Γ))

/-- **3. Globally hyperbolic means that the spaces of curves are compact.** Let `M` be Hausdorff, with a countable basis, tarentin, causally
arc-connected, without time loop. Then `M` is globally hyperbolic if and only if `𝒮(p,q)` is compact for all `p` and `q`. -/
theorem globallyHyperbolic_iff_isCompact_causalSegments [T2Space M] [SecondCountableTopology M] (hT : C.Tarentin)
    (hC : C.forget.CausallyArcConnected) (hc : C.IsCausal) : C.GloballyHyperbolic ↔ ∀ p q, IsCompact (C.causalSegments p q) :=
  ⟨fun hG => hG.isCompact_causalSegments hT hC, globallyHyperbolic_of_isCompact_causalSegments hC hc⟩

end Causality

end Causal
