import Causal.IdealPoints.Traces
import Causal.SingularClosure

/-!
# The completion of the complement of a closed set

Target `T-abs-ideal-points`, question (4), the part without a model (layer 1).

## What is proved (no `sorry` in this file)

* `lt_away_of_lt`: if every relation is a limit of relations off the closed set `S` (the first half of the
  closure criterion of `Causal.SingularClosure`, asked on the whole space) and push-up holds, two points
  off `S` which are chronologically related are so off `S`.
* **`idealFutureEquiv_away`**: then, if `M ∖ S` is dense, `M` and `M ∖ S` have the same completion.

The `E_{≥0}`-manifolds satisfy the hypotheses along their singular locus
(`Causal.Remarks.IdealPoints.Regular`); the plane does not along a closed timelike segment
(`Causal.Model.IdealPoints`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

variable {M : Type u} [TopologicalSpace M] {S : Set M} {hS : IsClosed S} {C : Causality M}

namespace Causality

/-- If every relation is a limit of relations off `S`, and push-up holds, `≪` between two points off
`S` is `≪` off `S`. -/
theorem lt_away_of_lt [T1Space M] (h : ∀ a b, C.le ⊤ a b → C.IsRegularLimit hS ⊤ a b)
    (hP : C.PushUp) {a b : M} (ha : a ∉ S) (hb : b ∉ S) (hab : C.lt ⊤ a b) :
    C.lt (away hS ⊤) a b := by
  obtain ⟨c, hac, hcb⟩ := exists_lt_between hab
  obtain ⟨r, har, hrc⟩ := (C.absolutelyMinimalOn ⊤).exists_lt_inf le_rfl (away hS ⊤)
    (mem_away.2 ⟨trivial, ha⟩) hac
  obtain ⟨r', hrb, hcr⟩ := (C.absolutelyMinimalOn ⊤).exists_lt_inf_last le_rfl (away hS ⊤)
    (mem_away.2 ⟨trivial, hb⟩) hcb
  have h1 : C.le ⊤ r c := hrc.elim (fun h => h ▸ C.le_refl trivial) C.le_of_lt
  have h2 : C.le ⊤ c r' := hcr.elim (fun h => h ▸ C.le_refl trivial) C.le_of_lt
  obtain ⟨-, -, h3⟩ := h r r' (C.le_trans h1 h2)
  have hinf : ⊤ ⊓ away hS ⊤ ≤ away hS ⊤ := inf_le_right
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := mem_closure_iff.1 h3 _
    ((C.isOpen_lt_right (away hS ⊤) a).prod (C.isOpen_lt_left (away hS ⊤) b))
    ⟨C.lt_mono hinf har, C.lt_mono hinf hrb⟩
  exact C.lt_trans ((pushUp_iff.1 hP _).1 hx hxy) hy

end Causality

open Causality in
/-- **`M` and `M ∖ S` have the same completion**, when every relation is a limit of relations off `S`
and push-up holds. -/
def idealFutureEquiv_away [T1Space M] (hd : Dense Sᶜ)
    (h : ∀ a b, C.le ⊤ a b → C.IsRegularLimit hS ⊤ a b) (hP : C.PushUp) :
    IdealFuture C ≃ IdealFuture (GluedCausality.onOpen C (away hS ⊤)) :=
  idealFutureEquiv_onOpen C (away hS ⊤) (hd.mono fun _ hx => ⟨trivial, hx⟩) fun _ ha _ hb =>
    lt_away_of_lt h hP ha.2 hb.2

end Causal
