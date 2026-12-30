import Causal.IdealPoints
import Causal.Complete.Compact

/-!
# Completeness and ideal points

Target `T-abs-complete` (DEC-376), part (E); layer 1: no model. **No label is marked.** The indecomposable
futures are those of `Causal.IdealPoints`, after Geroch, Kronheimer and Penrose, with futures in place of
pasts.

> Complete ⇔ no indecomposable future set `F ⊆ J⁺(x)` other than the `I⁺(y)`
> (`campaign/T-abs-complete/NOTES.md`, § 8 (c))

## What is proved

* `Causality.IsIndecomposableFuture.exists_eq_Iplus_of_pastComplete`: `T1`, separable, push-up, `J⁻(w)`
  closed: if `C` is complete towards the past, an indecomposable future with a point before it is the future of
  a point. This is `IsIndecomposableFuture.exists_eq_Iplus` with completeness in place of compact diamonds.
* **`Causality.pastComplete_iff_forall_exists_eq_Iplus`**: the equivalence, for `M` locally compact, second
  countable, Hausdorff, causal, causally arc-connected, with push-up, `J^±(x)` closed, and each point a limit of
  its chronological future.
* `Causality.isIndecomposableFuture_of_antitone`, `Iplus_range_eq_of_tendsto`: `I⁺` of a decreasing sequence.

## Hypothesis checklist

| the target | here |
|---|---|
| `Complete` | ⚠ one side: futures see the decreasing sequences only, so `PastComplete`. The increasing ones correspond to the pasts, by `C.dual`. By `complete_tfae_order` the two sides agree under the hypotheses of the equivalence |
| compact diamonds in `exists_eq_Iplus` | ⚠ weakened to `PastComplete`; ⚠ strengthened: `M` separable, to have a sequence |

## SCOPE (disclosed)

* The conclusion `x ≤ y` of `exists_eq_Iplus` is not kept: it asks `J⁺(x)` closed.
* Local compactness is used in one direction only, for an infimum to be a limit. That it is needed is not
  shown: the comb (`Causal.Model.Comb`) has no chronology, hence no indecomposable future.
  By hand, strongly causal can take its place, and that of `J⁺(x)` closed
  (`campaign/T-abs-complete/READING-1.json`, 8 (c)).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

universe u

namespace Causal.Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {F : Set M}

/-- `I⁺` of a decreasing sequence is `I⁺` of its limit, if the limit is a lower bound. -/
theorem Iplus_range_eq_of_tendsto (hP : C.PushUp) {w : ℕ → M} {y : M} (hy : Tendsto w atTop (𝓝 y))
    (hle : ∀ n, C.le ⊤ y (w n)) : C.Iplus ⊤ (range w) = C.Iplus ⊤ {y} := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro z ⟨_, ⟨n, rfl⟩, hz⟩
    exact Precausality.mem_Iplus_singleton.2 ((pushUp_iff.1 hP ⊤).2 (hle n) hz)
  · obtain ⟨n, hn⟩ := (hy.eventually ((C.isOpen_lt_left ⊤ z).mem_nhds
      (Precausality.mem_Iplus_singleton.1 hz))).exists
    exact ⟨w n, mem_range_self n, hn⟩

/-- **Completeness in place of compact diamonds in `IsIndecomposableFuture.exists_eq_Iplus`**: if `C` is
complete towards the past, an indecomposable future which has a point before it is the future of a
point. -/
theorem IsIndecomposableFuture.exists_eq_Iplus_of_pastComplete [T1Space M] [SeparableSpace M]
    (h : C.IsIndecomposableFuture F) (hC : C.PastComplete) (hP : C.PushUp)
    (hcl : ∀ w, IsClosed (C.Jminus ⊤ {w})) {x : M} (hx : F ⊆ C.Jplus ⊤ {x}) :
    ∃ y, F = C.Iplus ⊤ {y} := by
  obtain ⟨w, hwF, hw, hF⟩ := h.exists_seq
  have hw' : ∀ n, C.le ⊤ (w (n + 1)) (w n) := fun n => C.le_of_lt (hw n)
  obtain ⟨y, hy⟩ := hC w x hw' fun n => Precausality.mem_Jplus_singleton.1 (hx (hwF n))
  refine ⟨y, hF.trans (Iplus_range_eq_of_tendsto hP hy fun n => ?_)⟩
  exact Precausality.mem_Jminus_singleton.1 ((hcl (w n)).mem_of_tendsto hy
    ((eventually_ge_atTop n).mono fun m hm => Precausality.mem_Jminus_singleton.2
      (le_of_antitone hw' hm)))

/-- With push-up, and each point a limit of its chronological future, `I⁺` of a decreasing sequence is
an indecomposable future. -/
theorem isIndecomposableFuture_of_antitone [T1Space M] (hP : C.PushUp) (hZ : ∀ x, x ∈ C.Zplus)
    {w : ℕ → M} (hw : ∀ n, C.le ⊤ (w (n + 1)) (w n)) :
    C.IsIndecomposableFuture (C.Iplus ⊤ (range w)) := by
  refine isIndecomposableFuture_of_directed (isFutureSet_Iplus _) ?_ ?_
  · obtain ⟨z, hz, -⟩ := hZ (w 0) univ univ_mem
    exact ⟨z, w 0, mem_range_self 0, Precausality.mem_Iplus_singleton.1 hz⟩
  · rintro a ⟨_, ⟨i, rfl⟩, hi⟩ b ⟨_, ⟨j, rfl⟩, hj⟩
    have h1 := (pushUp_iff.1 hP ⊤).2 (le_of_antitone hw (le_max_left i j)) hi
    have h2 := (pushUp_iff.1 hP ⊤).2 (le_of_antitone hw (le_max_right i j)) hj
    obtain ⟨z, hz, hza, hzb⟩ := hZ (w (max i j)) _
      (((C.isOpen_lt_left ⊤ a).inter (C.isOpen_lt_left ⊤ b)).mem_nhds ⟨h1, h2⟩)
    exact ⟨z, ⟨_, mem_range_self (max i j), Precausality.mem_Iplus_singleton.1 hz⟩, hza, hzb⟩

/-- **(E) Complete towards the past is « no ideal point has a point before it »**: on a locally compact,
second countable Hausdorff space, for a causal, causally arc-connected `C` with push-up, closed `J^±` of
points, and each point a limit of its chronological future. -/
theorem pastComplete_iff_forall_exists_eq_Iplus [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] (hc : C.IsCausal) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hZ : ∀ x, x ∈ C.Zplus) (hJm : ∀ z, IsClosed (C.Jminus ⊤ {z}))
    (hJp : ∀ z, IsClosed (C.Jplus ⊤ {z})) :
    C.PastComplete ↔ ∀ F, C.IsIndecomposableFuture F → ∀ x, F ⊆ C.Jplus ⊤ {x} →
      ∃ y, F = C.Iplus ⊤ {y} := by
  refine ⟨fun h F hF x hx => hF.exists_eq_Iplus_of_pastComplete h hP hJm hx, fun h w q hw hq => ?_⟩
  obtain ⟨y, hy⟩ := h _ (isIndecomposableFuture_of_antitone hP hZ hw) q (by
    rintro z ⟨_, ⟨n, rfl⟩, hz⟩
    exact Precausality.mem_Jplus_singleton.2 (C.le_trans (hq n) (C.le_of_lt hz)))
  have hcl : ∀ z, z ∈ closure (C.Iplus ⊤ {z}) := fun z => mem_closure_iff_nhds.2 fun N hN => by
    rw [inter_comm]; exact hZ z N hN
  refine ⟨y, tendsto_of_lowerBound hC hJm hJp hw (fun n => ?_) fun z hyz hz => hc ?_ hyz⟩
  · refine Precausality.mem_Jplus_singleton.1 (closure_minimal ?_ (hJp y) (hcl (w n)))
    refine (Precausality.Iplus_mono (singleton_subset_iff.2 (mem_range_self n))).trans ?_
    rw [hy]; exact Iplus_subset_Jplus
  · refine Precausality.mem_Jplus_singleton.1 (closure_minimal ?_ (hJp z) (hcl y))
    rw [← hy]
    rintro v ⟨_, ⟨n, rfl⟩, hv⟩
    exact Precausality.mem_Jplus_singleton.2 (C.le_trans (hz n) (C.le_of_lt hv))

end Causal.Causality
