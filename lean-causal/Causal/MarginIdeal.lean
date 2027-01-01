import Causal.Complete.Ideal
import Causal.OneRelation
import Causal.Margin

/-!
# Completeness and ideal points, with one relation

Layer 1: no model, no paper label. The remark after `prop:indecomposable` of the lecture notes `lectures/ett`, for the relation `≺` of `Causal.Margin`.

* `Causality.pastComplete_iff_forall_exists_eq_Iplus_of_forget`: `Causality.pastComplete_iff_forall_exists_eq_Iplus`, where only `≤` is asked to be
  given by curves. Its proof uses nothing else.
* **`Causality.pastComplete_iff_forall_exists_eq_chronology`**: for a causally open spacetime, each point of which is a limit of the interiors of its
  past and of its future, with `≪ = ≺` (`Causality.chronology`): complete towards the past iff every indecomposable future set which has a
  point before it is the interior of the future of a point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

universe u

namespace Causal.Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

theorem pastComplete_iff_forall_exists_eq_Iplus_of_forget [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (hc : C.IsCausal) (hC : C.forget.CausallyArcConnected) (hP : C.PushUp) (hZ : ∀ x, x ∈ C.Zplus)
    (hJm : ∀ z, IsClosed (C.Jminus ⊤ {z})) (hJp : ∀ z, IsClosed (C.Jplus ⊤ {z})) :
    C.PastComplete ↔ ∀ F, C.IsIndecomposableFuture F → ∀ x, F ⊆ C.Jplus ⊤ {x} → ∃ y, F = C.Iplus ⊤ {y} := by
  refine ⟨fun h F hF x hx => hF.exists_eq_Iplus_of_pastComplete h hP hJm hx, fun h w q hw hq => ?_⟩
  obtain ⟨y, hy⟩ := h _ (isIndecomposableFuture_of_antitone hP hZ hw) q (by
    rintro z ⟨_, ⟨n, rfl⟩, hz⟩
    exact Precausality.mem_Jplus_singleton.2 (C.le_trans (hq n) (C.le_of_lt hz)))
  have hcl : ∀ z, z ∈ closure (C.Iplus ⊤ {z}) := fun z => mem_closure_iff_nhds.2 fun N hN => by
    rw [inter_comm]; exact hZ z N hN
  refine ⟨y, tendsto_of_lowerBound (C := C.forget) hC hJm hJp hw (fun n => ?_) fun z hyz hz => hc ?_ hyz⟩
  · refine Precausality.mem_Jplus_singleton.1 (closure_minimal (?_ : C.Iplus ⊤ {w n} ⊆ C.Jplus ⊤ {y}) (hJp y) (hcl (w n)))
    refine (Precausality.Iplus_mono (singleton_subset_iff.2 (mem_range_self n))).trans ?_
    rw [hy]; exact Iplus_subset_Jplus
  · refine Precausality.mem_Jplus_singleton.1 (closure_minimal (?_ : C.Iplus ⊤ {y} ⊆ C.Jplus ⊤ {z}) (hJp z) (hcl y))
    rw [← hy]
    rintro v ⟨_, ⟨n, rfl⟩, hv⟩
    exact Precausality.mem_Jplus_singleton.2 (C.le_trans (hz n) (C.le_of_lt hv))

/-- **Complete towards the past is « no ideal point has a point before it »**, for `≤` alone. -/
theorem pastComplete_iff_forall_exists_eq_chronology [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) (hc : C.IsCausal) (hC : C.forget.CausallyArcConnected)
    (hJm : ∀ z, IsClosed (C.Jminus ⊤ {z})) (hJp : ∀ z, IsClosed (C.Jplus ⊤ {z})) :
    C.PastComplete ↔ ∀ F, (C.chronology hO hI).IsIndecomposableFuture F → ∀ x, F ⊆ C.Jplus ⊤ {x} →
      ∃ y, F = interior (C.Jplus ⊤ {y}) := by
  have hN := chronology_chronalNeighbours hO hI
  have hZ : ∀ x, x ∈ (C.chronology hO hI).Zplus := fun x N hN' => by
    obtain ⟨O, hON, hO', hx⟩ := mem_nhds_iff.1 hN'
    obtain ⟨p, hp, h⟩ := hN.2 ⟨O, hO'⟩ x hx
    exact ⟨p, Precausality.mem_Iplus_singleton.2 ((C.chronology hO hI).lt_mono le_top h), hON hp⟩
  have h := pastComplete_iff_forall_exists_eq_Iplus_of_forget (C := C.chronology hO hI) hc hC (chronology_pushUp hO hI) hZ hJm hJp
  refine h.trans (forall_congr' fun F => imp_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y => ?_)
  have : (C.chronology hO hI).Iplus ⊤ {y} = interior (C.Jplus ⊤ {y}) := by
    ext z; exact Precausality.mem_Iplus_singleton
  rw [this]

end Causal.Causality
