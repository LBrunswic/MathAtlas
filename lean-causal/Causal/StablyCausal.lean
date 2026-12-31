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

## SCOPE (disclosed)

* The converse (a strict clock makes `M` stably causal) is not proved here.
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

end Causal.Causality
