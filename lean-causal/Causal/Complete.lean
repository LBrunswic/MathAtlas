import Causal.Properties
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Complete spacetimes

DEC-376 (the author, 2026-12-30): in the lecture notes (`lectures/ett`), completeness takes the place of
compact diamonds in the theorem of Geroch. A causality is **complete** if every monotone sequence for `≤_M`
which is bounded converges. Targets `T-abs-complete`, `T-abs-geroch-complete`. No label is marked: the
paper's `def:causally_complete` is `Causality.CausallyCompleteOrder` (DEC-21), a different form; they are
compared in `Causal.Complete.Order`. This is not geodesic completeness. Layer 1: no model.

## What is defined, and proved

* `Causality.PastComplete`, `FutureComplete`, `Complete`; each side is the other one for `C.dual`.
* `PastComplete.isCausal`, `FutureComplete.isCausal`: on a Hausdorff space one side excludes time loops.

Compact diamonds: `Causal.Complete.Compact` (with `≤` closed), `Causal.Complete.Closed` (local hypotheses).
Ideal points: `Causal.Complete.Ideal`. Examples: `Causal.Model.Complete`, `Causal.Model.Comb`; flat
spacetimes with particles: `Causal.Remarks.Complete`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

universe u

namespace Causal.Causality

variable {M : Type u} [TopologicalSpace M] (C : Causality M)

/-- **Complete towards the past**: a decreasing sequence with a lower bound converges. -/
def PastComplete : Prop := ∀ (x : ℕ → M) (q : M), (∀ n, C.le ⊤ (x (n + 1)) (x n)) → (∀ n, C.le ⊤ q (x n)) →
  ∃ p, Tendsto x atTop (𝓝 p)

/-- **Complete towards the future**: an increasing sequence with an upper bound converges. -/
def FutureComplete : Prop := ∀ (x : ℕ → M) (q : M), (∀ n, C.le ⊤ (x n) (x (n + 1))) → (∀ n, C.le ⊤ (x n) q) →
  ∃ p, Tendsto x atTop (𝓝 p)

/-- **Complete** (DEC-376): every bounded monotone sequence converges. -/
def Complete : Prop := C.PastComplete ∧ C.FutureComplete

variable {C}

/-- The past form is the future form for the opposite relations. -/
theorem dual_pastComplete : C.dual.PastComplete ↔ C.FutureComplete := Iff.rfl

theorem dual_futureComplete : C.dual.FutureComplete ↔ C.PastComplete := Iff.rfl

/-- Completeness does not depend on the direction of time. -/
theorem dual_complete : C.dual.Complete ↔ C.Complete := and_comm

/-- **Completeness excludes time loops**; one side of time is enough. -/
theorem PastComplete.isCausal [T2Space M] (h : C.PastComplete) : C.IsCausal := by
  intro x y hxy hyx
  obtain ⟨p, hp⟩ := h (fun n => if Even n then x else y) x
    (fun n => by by_cases hn : Even n <;> simp [hn, Nat.even_add_one, hxy, hyx])
    (fun n => by by_cases hn : Even n <;> simp [hn, hxy, C.le_refl (x := x) (U := ⊤) trivial])
  have h2 := hp.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id)
  have h3 := hp.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 1)) tendsto_id)
  have e2 : (fun n => if Even n then x else y) ∘ (fun n : ℕ => 2 * n) = fun _ => x := funext fun n => if_pos (show Even (2 * n) from ⟨n, by omega⟩)
  have e3 : (fun n => if Even n then x else y) ∘ (fun n : ℕ => 2 * n + 1) = fun _ => y := funext fun n =>
    if_neg (show ¬ Even (2 * n + 1) from fun ⟨m, hm⟩ => by omega)
  exact (tendsto_nhds_unique tendsto_const_nhds (e2 ▸ h2)).trans (tendsto_nhds_unique tendsto_const_nhds (e3 ▸ h3)).symm

/-- The same for the other side of time. -/
theorem FutureComplete.isCausal [T2Space M] (h : C.FutureComplete) : C.IsCausal :=
  dual_isCausal.1 (PastComplete.isCausal (C := C.dual) h)

end Causal.Causality
