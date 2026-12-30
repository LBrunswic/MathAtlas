import Causal.GerochComplete.Curves
import Causal.StrongCausalityCriteria
import Causal.Reachable
import Causal.Minimal
import Causal.PushUp

/-!
# When the limit of a causal curve is on the curve

Target `T-abs-geroch-complete` (DEC-376), part (A), « find which is needed »; layer 1. **No label is marked.** The local
hypothesis of the theorem of Geroch for complete spacetimes (`GerochComplete`) is `LimitsAttach`. Each of the following gives
it, `C` being causally arc-connected and `≤` closed:

> hypotheses […] ≤_V closed on small open sets (or strongly causal: find which is needed) (the dispatch)

## What is proved

* `limitsAttach_of_isClosed_small`: arbitrarily small open `V` with `≤_V` closed (here `≤` need not be closed, nor arcs).
* `StronglyCausal.limitsAttach`: strongly causal.
* `limitsAttach_of_locallyCompact`: locally compact and no time loop: nothing local is to be asked.
* **`Complete.limitsAttach`**: complete, with push-up, on a regular space, each point having a chronological future, or being such
  that each other point after it has a past which is a neighbourhood of it; the same for the pasts. This is the case of every
  spacetime with a metric, and of the points of a BTZ line. The lemma is `PastComplete.exists_diamond_subset`: small diamonds
  `J(x, q)`, `x ≪ q`, above each point. It is due to the second reader of the notes of `T-abs-complete` (READING-1.json, item 4).

## Hypothesis checklist

| the target | here |
|---|---|
| `≤_V` closed on small open sets | ✓ one of the four suppliers |
| strongly causal | ✓ one of the four suppliers |
| tarentin, local compactness | ⚠ weakened: not used, but for `limitsAttach_of_locallyCompact` |

## SCOPE (disclosed)

* « Each point is a limit of its chronological future » is not asked: by gluing, it is enough that this future is not empty.
* `LimitsAttach` is necessary, whatever gives it: `IsCauchyTimeFunction.limitsAttach`. That it does not follow from the other
  hypotheses is by hand (`campaign/T-abs-geroch-complete`, REPORT, hand_proofs, 1): a complete spacetime, tarentin, with `≤` closed
  and admissible measures, in which `≪` is empty and limits do not attach.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

universe u

namespace Causal.Causality

open NestedClosed

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-! ### From `≤` closed and a local or global condition -/

/-- Limits attach, if `≤` is closed and `C` is strongly causal. -/
theorem StronglyCausal.limitsAttach (hSC : C.StronglyCausal) (hC : C.CausallyArcConnected)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) : C.LimitsAttach :=
  limitsAttach_of_localLimits fun _ => localLimitsAt_of_stronglyCausal hC hSC ⟨⊤, trivial, fun _ hz =>
    hle.closure_subset (closure_mono (fun _ h => h) hz.1)⟩

/-- Limits attach, if there are arbitrarily small open sets `V` on which `≤_V` is closed. -/
theorem limitsAttach_of_isClosed_small (h : ∀ (p : M) (N : Opens M), p ∈ N → ∃ V ≤ N, p ∈ V ∧
    closure {z : M × M | C.le V z.1 z.2} ∩ ((V : Set M) ×ˢ (V : Set M)) ⊆ {z : M × M | C.le V z.1 z.2}) :
    C.LimitsAttach := limitsAttach_of_localLimits fun p N _ hpN => by
  obtain ⟨V, hVN, hpV, hV⟩ := h p N hpN
  exact ⟨V, hpV, fun z hz => C.le_mono hVN (hV hz)⟩

/-- **Limits attach on a locally compact spacetime with `≤` closed**: nothing else is to be asked. -/
theorem limitsAttach_of_locallyCompact [T2Space M] [LocallyCompactSpace M] (hC : C.CausallyArcConnected)
    (hcaus : C.IsCausal) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) : C.LimitsAttach :=
  (stronglyCausal_of_isClosed_le hC hcaus hle).limitsAttach hC hle

/-! ### From completeness and push-up -/

/-- With the pasts of points closed, the limit of a curve at its beginning is before the curve. -/
theorem le_of_tendsto_nhdsGT (hcl : ∀ x, IsClosed (C.Jminus ⊤ {x})) {c : ℝ → M} {a b : ℝ} {p : M}
    (hc : C.CausalCurveIn ⊤ (Ioc a b) c) (hlim : Tendsto c (𝓝[>] a) (𝓝 p)) {t : ℝ} (ht : t ∈ Ioc a b) :
    C.le ⊤ p (c t) := by
  have h : ∀ᶠ s in 𝓝[>] a, c s ∈ C.Jminus ⊤ {c t} := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    simpa using hc.le_of_le ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le
  simpa using (hcl (c t)).mem_of_tendsto hlim h

/-- **Small diamonds above a point.** Let `C` be complete towards the past, with push-up, on a regular space. If `x` has a
chronological future, every neighbourhood of `x` contains a diamond `J(x, q)` with `x ≪ q`. Neither closedness, nor local
compactness, nor tarentin. -/
theorem PastComplete.exists_diamond_subset [T2Space M] [RegularSpace M] [FirstCountableTopology M]
    (hP : C.PastComplete) (hpu : C.PushUp) {x : M} (hx : (C.Iplus ⊤ {x}).Nonempty) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ q, C.lt ⊤ x q ∧ C.diamond ⊤ x q ⊆ V := by
  have hpu' : ∀ {x y z : M}, C.le ⊤ x y → C.lt ⊤ y z → C.lt ⊤ x z :=
    fun h1 h2 => (pushUp_iff.1 hpu ⊤).2 h1 h2
  have hZ : ∀ {z : M}, (C.Iplus ⊤ {z}).Nonempty → z ∈ C.Zplus := fun h => (AbsolutelyMinimal.mem_Zplus_iff C.absolutelyMinimal).2 h
  obtain ⟨q₀, hq₀⟩ := hx
  obtain ⟨u, -, hudec, hxu, hu⟩ := exists_seq_lt_tendsto_of_mem_Zplus (hZ ⟨q₀, hq₀⟩) (by simpa using hq₀)
  by_contra hne
  push Not at hne
  obtain ⟨F, hF, hFc, hFV⟩ := exists_mem_nhds_isClosed_subset hV
  -- a point out of `F`, between `x` and `u k`, chronologically
  have hw : ∀ k, ∃ w, C.lt ⊤ x w ∧ C.lt ⊤ w (u k) ∧ w ∉ F := fun k => by
    obtain ⟨z, hz, hzV⟩ := not_subset.1 (hne (u (k + 1)) (hxu _))
    have hzu : C.lt ⊤ z (u k) := hpu' (mem_diamond.1 hz).2 (hudec k)
    obtain ⟨w, hw1, hw2⟩ := mem_Zplus.1 (hZ (z := z) ⟨u k, by simpa using hzu⟩) _
      (inter_mem ((C.isOpen_lt_left ⊤ (u k)).mem_nhds hzu) (hFc.isOpen_compl.mem_nhds fun h => hzV (hFV h)))
    exact ⟨w, hpu' (mem_diamond.1 hz).1 (by simpa using hw1), hw2.1, hw2.2⟩
  choose w hw1 hw2 hw3 using hw
  have hj : ∀ k, ∃ j, k < j ∧ C.lt ⊤ (u j) (w k) := fun k => by
    obtain ⟨j, h1, h2⟩ := ((hu.eventually ((C.isOpen_lt_left ⊤ (w k)).mem_nhds (hw1 k))).and
      (eventually_gt_atTop k)).exists
    exact ⟨j, h2, h1⟩
  choose j hj1 hj2 using hj
  let n : ℕ → ℕ := fun i => Nat.rec 0 (fun _ k => j k) i
  have hn : ∀ i, n (i + 1) = j (n i) := fun _ => rfl
  have hnm : StrictMono n := strictMono_nat_of_lt_succ fun i => by rw [hn]; exact hj1 _
  let y : ℕ → M := fun m => if Even m then u (n (m / 2)) else w (n (m / 2))
  have hy0 : ∀ i, y (2 * i) = u (n i) := fun i => by simp [y]
  have hy1 : ∀ i, y (2 * i + 1) = w (n i) := fun i => by
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [y, h2]
  have hyd : ∀ m, C.le ⊤ (y (m + 1)) (y m) := fun m => by
    obtain ⟨i, rfl | rfl⟩ := m.even_or_odd'
    · rw [hy1, hy0]; exact C.le_of_lt (hw2 _)
    · rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hy0, hy1, hn]; exact C.le_of_lt (hj2 _)
  have hyx : ∀ m, C.le ⊤ x (y m) := fun m => by
    obtain ⟨i, rfl | rfl⟩ := m.even_or_odd'
    · rw [hy0]; exact C.le_of_lt (hxu _)
    · rw [hy1]; exact C.le_of_lt (hw1 _)
  obtain ⟨l, hl⟩ := hP y x hyd hyx
  have e0 : Tendsto (fun i => y (2 * i)) atTop (𝓝 x) := (hu.comp hnm.tendsto_atTop).congr fun i => (hy0 i).symm
  have hlx : l = x := tendsto_nhds_unique (hl.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id)) e0
  obtain ⟨i, hi⟩ := ((hl.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 1)) tendsto_id)).eventually
    (hlx ▸ hF)).exists
  exact hw3 (n i) (by rw [← hy1]; exact hi)

/-- Limits attach at a point which has a chronological future, for `C` complete towards the past with push-up. -/
theorem PastComplete.attachesPast [T2Space M] [RegularSpace M] [FirstCountableTopology M] (hP : C.PastComplete)
    (hC : C.CausallyArcConnected) (hpu : C.PushUp) (hcl : ∀ x, IsClosed (C.Jminus ⊤ {x})) {x : M}
    (hx : (C.Iplus ⊤ {x}).Nonempty) : C.AttachesPast x := by
  intro c a b hab hc hlim N hxN
  obtain ⟨q, hq, hqN⟩ := hP.exists_diamond_subset hpu hx (N.isOpen.mem_nhds hxN)
  filter_upwards [hlim ((C.isOpen_lt_left ⊤ q).mem_nhds hq), Ioo_mem_nhdsGT hab] with t ht htb
  have hxt := le_of_tendsto_nhdsGT hcl hc hlim ⟨htb.1, htb.2.le⟩
  exact le_of_causallyConvexIn hC causallyConvexIn_diamond hqN
    (mem_diamond.2 ⟨C.le_refl trivial, C.le_of_lt hq⟩) (mem_diamond.2 ⟨hxt, C.le_of_lt ht⟩) hxt

/-- Limits attach at a point `x` of which each point after it has a past which is a neighbourhood of `x`: this is the
case, for the dual, of the points of a BTZ line, which have no chronological past. Without push-up. -/
theorem PastComplete.attachesPast_of_Jminus_mem_nhds [T2Space M] (hP : C.PastComplete) (hC : C.CausallyArcConnected)
    (hcl : ∀ x, IsClosed (C.Jminus ⊤ {x})) {x : M} (hx : ∀ z, C.le ⊤ x z → z ≠ x → C.Jminus ⊤ {z} ∈ 𝓝 x) :
    C.AttachesPast x := by
  intro c a b hab hc hlim N hxN
  by_contra hne
  have hle : ∀ t ∈ Ioc a b, C.le ⊤ x (c t) := fun t ht => le_of_tendsto_nhdsGT hcl hc hlim ht
  -- the bad parameters accumulate at `a`; from `x` to `c t` one goes out of `N`
  let B : Set ℝ := {t ∈ Ioc a b | ¬ C.le N x (c t)}
  have hB : ∀ δ > a, ∃ t ∈ B, t < δ := fun δ hδ => by
    by_contra h
    push Not at h
    refine hne ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hab)] with t ht
    by_contra h'
    exact absurd (h t ⟨⟨ht.1, (ht.2.trans_le (min_le_right _ _)).le⟩, h'⟩) (not_le.2 (ht.2.trans_le (min_le_left _ _)))
  have hz : ∀ t : B, ∃ z, C.le ⊤ x z ∧ C.le ⊤ z (c t) ∧ z ∉ N := fun t => by
    by_contra h
    push Not at h
    refine t.2.2 (le_of_causallyConvexIn hC causallyConvexIn_diamond (V := C.diamond ⊤ x (c t))
      (fun z hz => h z (mem_diamond.1 hz).1 (mem_diamond.1 hz).2) (mem_diamond.2 ⟨C.le_refl trivial, hle _ t.2.1⟩)
      (mem_diamond.2 ⟨hle _ t.2.1, C.le_refl trivial⟩) (hle _ t.2.1))
  choose z hz1 hz2 hz3 using hz
  have hnext : ∀ (n : ℕ) (t : B), ∃ t' : B, C.le ⊤ (c t') (z t) ∧ t'.1 < a + 1 / (n + 1 : ℝ) := fun n t => by
    have h1 : ∀ᶠ s in 𝓝[>] a, c s ∈ C.Jminus ⊤ {z t} := hlim (hx _ (hz1 t) fun h => hz3 t (by rw [h]; exact hxN))
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    obtain ⟨s, hs, hsδ⟩ := hB (min δ (a + 1 / (n + 1 : ℝ))) (lt_min hδ (lt_add_of_pos_right a (by positivity)))
    exact ⟨⟨s, hs⟩, by simpa using hsub ⟨hs.1.1, hsδ.trans_le (min_le_left _ _)⟩, hsδ.trans_le (min_le_right _ _)⟩
  choose f hf1 hf2 using hnext
  obtain ⟨t₀, ht₀, -⟩ := hB b hab
  let s : ℕ → B := fun n => Nat.rec ⟨t₀, ht₀⟩ (fun n t => f n t) n
  have hs : ∀ n, s (n + 1) = f n (s n) := fun _ => rfl
  let y : ℕ → M := fun m => if Even m then c (s (m / 2)).1 else z (s (m / 2))
  have hy0 : ∀ i, y (2 * i) = c (s i).1 := fun i => by simp [y]
  have hy1 : ∀ i, y (2 * i + 1) = z (s i) := fun i => by
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [y, h2]
  have hyd : ∀ m, C.le ⊤ (y (m + 1)) (y m) := fun m => by
    obtain ⟨i, rfl | rfl⟩ := m.even_or_odd'
    · rw [hy1, hy0]; exact hz2 _
    · rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hy0, hy1, hs]; exact hf1 _ _
  have hyx : ∀ m, C.le ⊤ x (y m) := fun m => by
    obtain ⟨i, rfl | rfl⟩ := m.even_or_odd'
    · rw [hy0]; exact hle _ (s i).2.1
    · rw [hy1]; exact hz1 _
  obtain ⟨l, hl⟩ := hP y x hyd hyx
  have hsa : Tendsto (fun n => ((s (n + 1)).1 : ℝ)) atTop (𝓝[>] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (s (n + 1)).2.1.1⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add a) (fun n => (s (n + 1)).2.1.1.le) fun n => ?_
    rw [hs]; simpa using (hf2 n (s n)).le
  have e0 : Tendsto (fun i => y (2 * (i + 1))) atTop (𝓝 x) := (hlim.comp hsa).congr fun i => (hy0 (i + 1)).symm
  have hlx : l = x := tendsto_nhds_unique
    (hl.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * (n + 1))) tendsto_id)) e0
  obtain ⟨i, hi⟩ := ((hl.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 1)) tendsto_id)).eventually
    (N.isOpen.mem_nhds (hlx ▸ hxN))).exists
  exact hz3 (s i) (by rw [← hy1]; exact hi)

/-- **Limits attach in a complete spacetime with push-up and the usual limits**, on a regular space: neither « `≤_V`
closed for small `V` », nor strong causality, is to be asked. Each point has a chronological future, or is as the points
of a BTZ line for the other direction of time; the same for the pasts. -/
theorem Complete.limitsAttach [T2Space M] [RegularSpace M] [FirstCountableTopology M] (h : C.Complete)
    (hC : C.CausallyArcConnected) (hpu : C.PushUp) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2})
    (hfut : ∀ x, (C.Iplus ⊤ {x}).Nonempty ∨ ∀ z, C.le ⊤ x z → z ≠ x → C.Jminus ⊤ {z} ∈ 𝓝 x)
    (hpast : ∀ x, (C.Iminus ⊤ {x}).Nonempty ∨ ∀ z, C.le ⊤ z x → z ≠ x → C.Jplus ⊤ {z} ∈ 𝓝 x) : C.LimitsAttach := by
  have hm : ∀ x, IsClosed (C.Jminus ⊤ {x}) := fun x => by
    have e : C.Jminus ⊤ {x} = (fun y => (y, x)) ⁻¹' {z : M × M | C.le ⊤ z.1 z.2} := by ext y; simp
    rw [e]; exact hle.preimage (Continuous.prodMk_left x)
  have hp : ∀ x, IsClosed (C.Jplus ⊤ {x}) := fun x => by
    have e : C.Jplus ⊤ {x} = (fun y => (x, y)) ⁻¹' {z : M × M | C.le ⊤ z.1 z.2} := by ext y; simp
    rw [e]; exact hle.preimage (Continuous.prodMk_right x)
  have hC' := dual_causallyArcConnectedOn.2 hC
  refine fun x => ⟨(hfut x).elim (h.1.attachesPast hC hpu hm) (h.1.attachesPast_of_Jminus_mem_nhds hC hm), ?_⟩
  exact (hpast x).elim (fun hx => (dual_pastComplete.2 h.2).attachesPast hC' (dual_pushUp.2 hpu) hp hx)
    fun hx => (dual_pastComplete.2 h.2).attachesPast_of_Jminus_mem_nhds hC' hp hx

end Causal.Causality
