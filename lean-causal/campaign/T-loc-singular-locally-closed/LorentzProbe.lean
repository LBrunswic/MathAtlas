import Lorentz.NoUGHDFlat.Bounded

/-! Probe, run in lean-lorentz: `Lorentz.IsLocallyClosedLE` is the property written out in
`CausalScaffold.SingularLocallyClosed`, one open set at each point, with the conjunction curried. -/

open TopologicalSpace in
example {N : Type*} [TopologicalSpace N] (C : Causal.Causality N) :
    Lorentz.IsLocallyClosedLE C ↔ ∀ p : N, ∃ U : Opens N, p ∈ U ∧
      closure {z : N × N | C.le U z.1 z.2} ∩ ((U : Set N) ×ˢ (U : Set N)) ⊆
        {z : N × N | C.le U z.1 z.2} :=
  forall_congr' fun _ => exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h z hz => h z.1 hz.2.1 z.2 hz.2.2 hz.1, fun h _ ha _ hb hab => h ⟨hab, ha, hb⟩⟩
