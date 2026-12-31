import Causal.LevinTimeFunction
import Causal.Complete.Closed
import Causal.CauchyClosedOrder
import Causal.StrongCausalityCriteria

/-!
# Stable causality without cones: the closed hull of the order

ETT layer; no label of `ETT.tex` is marked. For the lecture notes (`lectures/ett/04-global.tex`, `thm:stable`).

« The cones can be opened a little » has no meaning without cones. The relation of Sorkin and Woolgar has one on every
topological space: the smallest closed preorder which contains `≤`. The spacetime is **stably causal** here if this preorder is
antisymmetric. For smooth metrics the two agree (Minguzzi, arXiv 0809.1214); not proved here.

* `Causality.hull`, `isClosed_hull`, `hull_minimal`: the closed hull.
* `Causality.StablyCausal`, `StablyCausal.isCausal`, `stablyCausal_of_isClosed_le` (`≤` closed and no time loop),
  `GloballyHyperbolic.stablyCausal` (tarentin).
* **`StablyCausal.hasTimeFunction`**: on a locally compact Hausdorff space with a countable basis there is a continuous
  function which is strictly increasing along `≤`. It is Levin's theorem for the hull: no measure, no curve.

* **`HasTimeFunction.stronglyCausal`**: on a locally compact Hausdorff space, a causally arc-connected causality with a strict
  clock, where limits in small open sets are related, is strongly causal. A curve which leaves a small compact set and comes back
  passes at its boundary, and there the clock has advanced.
* **`HasTimeFunction.stablyCausal`**: under the same hypotheses, with `≤_O` closed in `O × O` for one open `O` around each point, a strict
  clock makes `M` stably causal. So there the two are equivalent (`stablyCausal_iff_hasTimeFunction`).

## SCOPE (disclosed)

* The converse of `StablyCausal.hasTimeFunction` is false in general: Galileo's spacetime has the clock `t`, and its hull relates all the
  events of one time (`Causal.galileoCurve_hull_iff`, `Causal.Model.StablyCausal`). `HasTimeFunction.stablyCausal` proves it when the
  relation is locally closed.
* Local compactness cannot be dropped in `StablyCausal.hasTimeFunction`: `Causal.clockless_separates`. The time reversal is
  `Causal.Causality.dual_stablyCausal` (`Causal.StablyCausalDual`).
* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Causality

open Set TopologicalSpace Topology

variable {M : Type*} [TopologicalSpace M] {C : Causality M}

variable (C) in
/-- **The closed hull of `≤`**: the smallest closed, reflexive and transitive relation which contains `≤`. -/
def hull (x y : M) : Prop :=
  ∀ r : M → M → Prop, IsClosed {z : M × M | r z.1 z.2} → (∀ x, r x x) → (∀ x y z, r x y → r y z → r x z) →
    (∀ x y, C.le ⊤ x y → r x y) → r x y

theorem hull_of_le {x y : M} (h : C.le ⊤ x y) : C.hull x y := fun _ _ _ _ hr => hr x y h

theorem hull_refl (x : M) : C.hull x x := fun _ _ hr _ _ => hr x

theorem hull_trans (x y z : M) (h : C.hull x y) (h' : C.hull y z) : C.hull x z := fun r hc hr ht hle =>
  ht x y z (h r hc hr ht hle) (h' r hc hr ht hle)

theorem isClosed_hull : IsClosed {z : M × M | C.hull z.1 z.2} := by
  have : {z : M × M | C.hull z.1 z.2} = ⋂ (r : M → M → Prop) (_ : IsClosed {z : M × M | r z.1 z.2})
      (_ : ∀ x, r x x) (_ : ∀ x y z, r x y → r y z → r x z) (_ : ∀ x y, C.le ⊤ x y → r x y), {z : M × M | r z.1 z.2} := by
    ext z; simp only [mem_iInter, mem_setOf_eq]; rfl
  rw [this]
  exact isClosed_iInter fun r => isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => h

/-- The hull is contained in every closed preorder which contains `≤`. -/
theorem hull_minimal {r : M → M → Prop} (hc : IsClosed {z : M × M | r z.1 z.2}) (hr : ∀ x, r x x)
    (ht : ∀ x y z, r x y → r y z → r x z) (hle : ∀ x y, C.le ⊤ x y → r x y) {x y : M} (h : C.hull x y) : r x y :=
  h r hc hr ht hle

variable (C) in
/-- **Stably causal**: the closed hull of `≤` is antisymmetric. -/
def StablyCausal : Prop := ∀ x y, C.hull x y → C.hull y x → x = y

theorem StablyCausal.isCausal (h : C.StablyCausal) : C.IsCausal := fun x y hxy hyx =>
  h x y (hull_of_le hxy) (hull_of_le hyx)

/-- If `≤` is closed it is its own hull. -/
theorem hull_iff_of_isClosed_le (hcl : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) {x y : M} : C.hull x y ↔ C.le ⊤ x y :=
  ⟨hull_minimal hcl (fun _ => C.le_refl trivial) (fun _ _ _ => C.le_trans) fun _ _ => id, hull_of_le⟩

theorem stablyCausal_of_isClosed_le (hcl : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hc : C.IsCausal) : C.StablyCausal :=
  fun _ _ h h' => hc ((hull_iff_of_isClosed_le hcl).1 h) ((hull_iff_of_isClosed_le hcl).1 h')

theorem GloballyHyperbolic.stablyCausal [T2Space M] (hG : C.GloballyHyperbolic) (hT : C.Tarentin) : C.StablyCausal :=
  stablyCausal_of_isClosed_le (hG.isClosed_le hT) hG.1

/-- **A stably causal spacetime has a strict clock**, with no measure: Levin's theorem for the hull. -/
theorem StablyCausal.hasTimeFunction [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : C.StablyCausal) : C.HasTimeFunction := by
  haveI : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨T, hT, -, hs⟩ := Levin.exists_utility (r := C.hull) hull_refl hull_trans isClosed_hull
  exact ⟨T, hT, fun x y hxy hne => hs (hull_of_le hxy) fun hyx => hne (h x y (hull_of_le hxy) hyx)⟩

/-- **A strict clock makes `M` strongly causal**, if the relation is locally closed. -/
theorem HasTimeFunction.stronglyCausal [T2Space M] [LocallyCompactSpace M] (h : C.HasTimeFunction)
    (hC : C.CausallyArcConnected) (hL : C.LocalLimitsLe) : C.StronglyCausal := by
  obtain ⟨T, hT, hs⟩ := h
  rw [stronglyCausal_iff_diamond_subset]
  intro p U hU
  obtain ⟨O, hpO, hO⟩ := hL p
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (Filter.inter_mem hU (O.isOpen.mem_nhds hpO))
  have hKO : K ⊆ (O : Set M) := hKU.trans inter_subset_right
  have hF : IsCompact (frontier K) := hKc.of_isClosed_subset isClosed_frontier hKc.isClosed.frontier_subset
  have h1 : ∀ᶠ q : M × M in 𝓝 (p, p), ∀ w ∈ frontier K, ¬ (C.le O q.1 w ∧ T w ≤ T q.2) := by
    refine hF.eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have hwK : w ∈ K := hKc.isClosed.frontier_subset hw
    have hne : p ≠ w := fun e ↦ (e ▸ hw).2 (mem_interior_iff_mem_nhds.2 hK)
    by_cases hpw : (p, w) ∈ closure {z : M × M | C.le O z.1 z.2}
    · have h2 : T p < T w := hs p w (hO ⟨hpw, hpO, hKO hwK⟩) hne
      have h3 : ∀ᶠ q : (M × M) × M in 𝓝 ((p, p), w), T q.1.2 < T q.2 :=
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h2
      exact h3.mono fun q hq hn ↦ absurd hn.2 (not_le.2 hq)
    · have h3 : ∀ᶠ q : (M × M) × M in 𝓝 ((p, p), w), (q.1.1, q.2) ∉ closure {z : M × M | C.le O z.1 z.2} :=
        (isClosed_closure.preimage (by fun_prop : Continuous fun q : (M × M) × M ↦ (q.1.1, q.2))).isOpen_compl.mem_nhds hpw
      exact h3.mono fun q hq hn ↦ hq (subset_closure hn.1)
  rw [nhds_prod_eq] at h1
  obtain ⟨V, hV, hVV⟩ := Filter.mem_prod_self_iff.1 h1
  refine ⟨V ∩ interior K, Filter.inter_mem hV (interior_mem_nhds.2 hK),
    inter_subset_right.trans (interior_subset.trans (hKU.trans inter_subset_left)), fun a ha b hb z hz ↦ ?_⟩
  rw [mem_diamond] at hz
  by_contra hzU
  have hzK : z ∉ K := fun h ↦ hzU (hKU h).1
  rcases le_opens_or_exists_frontier (C := C.dual) (dual_causallyArcConnectedOn.2 hC) hKc.isClosed hKO ha.2 hz.1 with
    h2 | ⟨w, hw, hzw, haw⟩
  · exact hzK h2.1
  · refine hVV (mk_mem_prod ha.1 hb.1) w hw ⟨haw, ?_⟩
    have hwb : C.le ⊤ w b := C.le_trans hzw hz.2
    by_cases e : w = b
    · rw [e]
    · exact (hs w b hwb e).le

/-! ### The converse -/

/-- What the hull does near a point of `interior K`, `K ⊆ O`: either it stays in `K` and is `≤_O`, or it passes at the boundary of `K`,
where it arrives by `≤_O`. -/
private def ExitRel (C : Causality M) (O : Opens M) (K : Set M) (x y : M) : Prop :=
  C.hull x y ∧ (x ∈ interior K → (y ∈ K ∧ C.le O x y) ∨ ∃ w ∈ frontier K, C.le O x w ∧ C.hull w y)

private theorem hull_exitRel [T2Space M] (hC : C.CausallyArcConnected) {O : Opens M}
    (hO : closure {z : M × M | C.le O z.1 z.2} ∩ ((O : Set M) ×ˢ (O : Set M)) ⊆ {z : M × M | C.le O z.1 z.2})
    {K : Set M} (hK : IsCompact K) (hKO : K ⊆ (O : Set M)) {x y : M} (h : C.hull x y) : ExitRel C O K x y := by
  have hKc : IsClosed K := hK.isClosed
  have hF : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hKc.frontier_subset
  have hFO : frontier K ⊆ (O : Set M) := hKc.frontier_subset.trans hKO
  refine hull_minimal (r := ExitRel C O K) ?_ ?_ ?_ ?_ h
  · -- closed
    rw [← closure_subset_iff_isClosed]
    rintro ⟨a, b⟩ hab
    rw [mem_closure_iff_ultrafilter] at hab
    obtain ⟨F, hFE, hFab⟩ := hab
    have hFa : Filter.Tendsto (fun z : M × M ↦ z.1) F (𝓝 a) := (continuous_fst.tendsto (a, b)).mono_left hFab
    have hFb : Filter.Tendsto (fun z : M × M ↦ z.2) F (𝓝 b) := (continuous_snd.tendsto (a, b)).mono_left hFab
    refine ⟨isClosed_hull.mem_of_tendsto hFab (Filter.mem_of_superset hFE fun z hz ↦ hz.1), fun ha ↦ ?_⟩
    have haO : a ∈ O := hKO (interior_subset ha)
    have hint : ∀ᶠ z in (F : Filter (M × M)), z.1 ∈ interior K := hFa.eventually (isOpen_interior.mem_nhds ha)
    have hor : ∀ᶠ z in (F : Filter (M × M)), (z.2 ∈ K ∧ C.le O z.1 z.2) ∨ ∃ w ∈ frontier K, C.le O z.1 w ∧ C.hull w z.2 := by
      filter_upwards [hint, hFE] with z hz hE using hE.2 hz
    rcases Ultrafilter.eventually_or.1 hor with h1 | h1
    · have hbK : b ∈ K := hKc.mem_of_tendsto hFb (h1.mono fun z hz ↦ hz.1)
      refine Or.inl ⟨hbK, hO ⟨mem_closure_iff_ultrafilter.2 ⟨F, h1.mono fun z hz ↦ hz.2, hFab⟩, haO, hKO hbK⟩⟩
    · obtain ⟨g, hg⟩ : ∃ g : M × M → M, ∀ᶠ z in (F : Filter (M × M)), g z ∈ frontier K ∧ C.le O z.1 (g z) ∧ C.hull (g z) z.2 := by
        classical
        refine ⟨fun z ↦ if h : ∃ w ∈ frontier K, C.le O z.1 w ∧ C.hull w z.2 then h.choose else z.1, h1.mono fun z hz ↦ ?_⟩
        have he : (if h : ∃ w ∈ frontier K, C.le O z.1 w ∧ C.hull w z.2 then h.choose else z.1) = hz.choose := dif_pos hz
        beta_reduce; rw [he]; exact hz.choose_spec
      obtain ⟨w, hw, hgw⟩ := isCompact_iff_ultrafilter_le_nhds.1 hF (F.map g)
        (by rw [Filter.le_principal_iff]; exact hg.mono fun z hz ↦ hz.1)
      have hgw' : Filter.Tendsto g F (𝓝 w) := hgw
      refine Or.inr ⟨w, hw, hO (a := (a, w)) ⟨?_, haO, hFO hw⟩, isClosed_hull.mem_of_tendsto (hgw'.prodMk_nhds hFb) (hg.mono fun z hz ↦ hz.2.2)⟩
      exact isClosed_closure.mem_of_tendsto (hFa.prodMk_nhds hgw') (hg.mono fun z hz ↦ subset_closure hz.2.1)
  · exact fun a ↦ ⟨hull_refl a, fun ha ↦ Or.inl ⟨interior_subset ha, C.le_refl (hKO (interior_subset ha))⟩⟩
  · rintro a b c ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨hull_trans _ _ _ h1 h3, fun ha ↦ ?_⟩
    rcases h2 ha with ⟨hb, hab⟩ | ⟨w, hw, haw, hwb⟩
    · by_cases hbi : b ∈ interior K
      · rcases h4 hbi with ⟨hc, hbc⟩ | ⟨w, hw, hbw, hwc⟩
        · exact Or.inl ⟨hc, C.le_trans hab hbc⟩
        · exact Or.inr ⟨w, hw, C.le_trans hab hbw, hwc⟩
      · exact Or.inr ⟨b, ⟨subset_closure hb, hbi⟩, hab, h3⟩
    · exact Or.inr ⟨w, hw, haw, hull_trans _ _ _ hwb h3⟩
  · refine fun a b hab ↦ ⟨hull_of_le hab, fun ha ↦ ?_⟩
    rcases le_opens_or_exists_frontier (C := C.dual) (dual_causallyArcConnectedOn.2 hC) hKc hKO ha hab with h1 | ⟨w, hw, hbw, haw⟩
    · exact Or.inl h1
    · exact Or.inr ⟨w, hw, haw, hull_of_le hbw⟩

/-- **A strict clock makes `M` stably causal**, if the relation is locally closed: near a point, what follows for the hull and leaves a
small compact set passes at its boundary, where the clock has advanced. -/
theorem HasTimeFunction.stablyCausal [T2Space M] [LocallyCompactSpace M] (h : C.HasTimeFunction) (hC : C.CausallyArcConnected)
    (hL : ∀ p : M, ∃ O : Opens M, p ∈ O ∧
      closure {z : M × M | C.le O z.1 z.2} ∩ ((O : Set M) ×ˢ (O : Set M)) ⊆ {z : M × M | C.le O z.1 z.2}) : C.StablyCausal := by
  obtain ⟨T, hT, hs⟩ := h
  have hTm : ∀ a b, C.hull a b → T a ≤ T b := fun a b hab ↦
    hull_minimal (r := fun a b ↦ T a ≤ T b) (_root_.isClosed_le (by fun_prop) (by fun_prop)) (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_trans)
      (fun a b hle ↦ by
        by_cases e : a = b
        · rw [e]
        · exact (hs a b hle e).le) hab
  intro x y hxy hyx
  by_contra hne
  obtain ⟨O, hxO, hO⟩ := hL x
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (Filter.inter_mem (O.isOpen.mem_nhds hxO) (isOpen_compl_singleton.mem_nhds hne))
  have hKO : K ⊆ (O : Set M) := hKs.trans inter_subset_left
  have hxK : x ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  rcases (hull_exitRel hC hO hKc hKO hxy).2 hxK with ⟨hy, -⟩ | ⟨w, hw, hxw, hwy⟩
  · exact (hKs hy).2 rfl
  · have hwx : x ≠ w := fun e ↦ (e ▸ hw).2 hxK
    exact absurd (hTm w x (hull_trans _ _ _ hwy hyx)) (not_le.2 (hs x w (C.le_mono le_top hxw) hwx))

/-- **Stably causal is « a strict clock »**, on a locally compact spacetime which is causally arc-connected and locally closed. -/
theorem stablyCausal_iff_hasTimeFunction [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    (hL : ∀ p : M, ∃ O : Opens M, p ∈ O ∧
      closure {z : M × M | C.le O z.1 z.2} ∩ ((O : Set M) ×ˢ (O : Set M)) ⊆ {z : M × M | C.le O z.1 z.2}) :
    C.StablyCausal ↔ C.HasTimeFunction :=
  ⟨fun h ↦ h.hasTimeFunction, fun h ↦ h.stablyCausal hC hL⟩

end Causal.Causality
