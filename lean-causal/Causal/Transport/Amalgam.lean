import Causal.PushoutCausal
import Causal.Transport

/-!
# The causality of an amalgam is unique

Target `T-abs-transport-of-causality` (layer 1). No label is marked. Assertion (4), « Amalgams », of the
corollary « Transport » of the lecture notes (`lectures/ett/01-causalities.tex`): `X` and `Y` have
causalities, `f = j₂ ∘ j₁⁻¹` is an isomorphism from an open set of `X` onto an open set of `Y`
(`Gluing.CompatibleAlong`), and `Gluing j₁ j₂` is the space obtained by identifying `x` with `f x`.

* **`Gluing.existsUnique_isGluingCausality`**: one and only one causality on it induces those of `X` and `Y`.
  Existence, and the necessity of the hypothesis on `f`, are `Gluing.exists_isGluingCausality_iff`
  (`Causal.PushoutCausal`). No separation axiom.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Gluing

open Set TopologicalSpace Topology

universe u v w

variable {W : Type w} {X : Type u} {Y : Type v} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  {j₁ : W → X} {j₂ : W → Y} {hj₁ : IsOpenEmbedding j₁} {hj₂ : IsOpenEmbedding j₂} {C₁ : Causality X} {C₂ : Causality Y}

/-- Two causalities on the gluing which induce `C₁` and `C₂` are equal. -/
theorem IsGluingCausality.unique {C C' : Causality (Gluing j₁ j₂)} (h : IsGluingCausality hj₁ hj₂ C C₁ C₂)
    (h' : IsGluingCausality hj₁ hj₂ C' C₁ C₂) : C = C' := by
  refine Causality.eq_of_agreeOn_nhds fun z => ?_
  rcases mem_cover hj₁ hj₂ z with ⟨i, hi⟩
  cases i with
  | true =>
    refine ⟨O₁ hj₁ hj₂, hi, fun V hV a b => ?_⟩
    have key : ∀ {c}, c ∈ V → ∃ x, ι₁ j₁ j₂ x = c := fun hc => hV hc
    constructor <;> constructor <;> intro hab
    · obtain ⟨x, rfl⟩ := key (C.le_mem_left hab); obtain ⟨y, rfl⟩ := key (C.le_mem_right hab)
      exact (h'.1 V hV x y).1.2 ((h.1 V hV x y).1.1 hab)
    · obtain ⟨x, rfl⟩ := key (C'.le_mem_left hab); obtain ⟨y, rfl⟩ := key (C'.le_mem_right hab)
      exact (h.1 V hV x y).1.2 ((h'.1 V hV x y).1.1 hab)
    · obtain ⟨x, rfl⟩ := key (C.lt_mem_left hab); obtain ⟨y, rfl⟩ := key (C.lt_mem_right hab)
      exact (h'.1 V hV x y).2.2 ((h.1 V hV x y).2.1 hab)
    · obtain ⟨x, rfl⟩ := key (C'.lt_mem_left hab); obtain ⟨y, rfl⟩ := key (C'.lt_mem_right hab)
      exact (h.1 V hV x y).2.2 ((h'.1 V hV x y).2.1 hab)
  | false =>
    refine ⟨O₂ hj₁ hj₂, hi, fun V hV a b => ?_⟩
    have key : ∀ {c}, c ∈ V → ∃ x, ι₂ j₁ j₂ x = c := fun hc => hV hc
    constructor <;> constructor <;> intro hab
    · obtain ⟨x, rfl⟩ := key (C.le_mem_left hab); obtain ⟨y, rfl⟩ := key (C.le_mem_right hab)
      exact (h'.2 V hV x y).1.2 ((h.2 V hV x y).1.1 hab)
    · obtain ⟨x, rfl⟩ := key (C'.le_mem_left hab); obtain ⟨y, rfl⟩ := key (C'.le_mem_right hab)
      exact (h.2 V hV x y).1.2 ((h'.2 V hV x y).1.1 hab)
    · obtain ⟨x, rfl⟩ := key (C.lt_mem_left hab); obtain ⟨y, rfl⟩ := key (C.lt_mem_right hab)
      exact (h'.2 V hV x y).2.2 ((h.2 V hV x y).2.1 hab)
    · obtain ⟨x, rfl⟩ := key (C'.lt_mem_left hab); obtain ⟨y, rfl⟩ := key (C'.lt_mem_right hab)
      exact (h.2 V hV x y).2.2 ((h'.2 V hV x y).2.1 hab)

/-- **The causality of an amalgam**: if `C₁` and `C₂` agree along `W`, the gluing has one and only one
causality which induces `C₁` and `C₂`. -/
theorem existsUnique_isGluingCausality (hC : CompatibleAlong j₁ j₂ C₁ C₂) :
    ∃! C : Causality (Gluing j₁ j₂), IsGluingCausality hj₁ hj₂ C C₁ C₂ :=
  ⟨_, isGluingCausality_causality hC, fun _ h => h.unique (isGluingCausality_causality hC)⟩

end Causal.Gluing
