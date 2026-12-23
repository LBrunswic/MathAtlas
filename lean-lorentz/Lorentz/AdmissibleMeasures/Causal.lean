import Causal.Measure
import Causal.Properties

/-!
# The conditions of an admissible measure, from open sets and frontiers

Programme target T-loc-smooth-admissible-measures (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/orig/ETT.tex`, `prop:mesure_dieckmann_Lorentz`, `:1054–1061`, and
`defi:mesure_dieckmann`, `:1032–1041`. **No label is marked.**

* **`admissiblePast_of_frontier`**: conditions 3 and 4 for a finite regular measure, positive on the non-empty open sets and null on the frontiers of the sets `I⁻(A)`, in a spacetime with `K⁻ = I⁻`, push-up and distinct pasts.

## The proof

Condition 3. Let `p < q`. If the open set `I⁻(q) \ closure I⁻(p)` is empty, then `I⁻(q) ⊆ I⁻(p)`: for `x ≪ q` there is `y` with `x ≪ y ≪ q`, and `y`, a limit of `I⁻(p)`, has a point of `I⁻(p) ∩ I⁺(x)` near it. So `I⁻(p) = I⁻(q)`
and `p = q`. The open set is in `J⁻(q) \ J⁻(p)`, since `J⁻(p) ⊆ closure I⁻(p)`. That `J⁻(p)` is closed is not used. Condition 4: `J⁻(A) ⊆ closure I⁻(A)`, so `J⁻(A) \ K⁻(A)` is in the frontier of `I⁻(A)`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| strongly causal | ⚠ weakened: distinct points have distinct pasts (from strong causality: `Causal.Causality.Iminus_injOn_Zminus`, ETT's `prop:FZenon_injectif`) |
| Lorentzian | ⚠ weakened: `x ≪ y ≤ z ⇒ x ≪ z`, every point a limit of its past, `K⁻(p) = I⁻(p)` |

## SCOPE (disclosed)

* The past only; the future is the time reversal, taken in `AdmissibleMeasures.Theorem`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory

namespace Lorentz

universe u

variable {M : Type u} [TopologicalSpace M] {C : Causal.Causality M}

/-- **The two conditions of the definition of an admissible measure, from a measure that charges the open sets and not the frontiers of the open past sets.** The spacetime has the push-up property, every point is a
limit of its past, `K⁻ = I⁻`, and the past sets distinguish the points. No strong causality, no closed relation. -/
theorem admissiblePast_of_frontier [MeasurableSpace M] {μ : Measure M} (hreg : μ.Regular) (hfin : μ univ < ⊤) (hpos : ∀ O : Set M, IsOpen O → O.Nonempty → 0 < μ O)
    (hP : ∀ {x y z}, C.lt ⊤ x y → C.le ⊤ y z → C.lt ⊤ x z) (hN : ∀ x, ∀ O ∈ 𝓝 x, ∃ y ∈ O, C.lt ⊤ y x)
    (hK : ∀ p, C.Kminus ⊤ {p} = C.Iminus ⊤ {p}) (hD : ∀ p q, (∀ x, C.lt ⊤ x p ↔ C.lt ⊤ x q) → p = q) (hnull : ∀ A : Set M, μ (frontier (C.Iminus ⊤ A)) = 0) : C.AdmissiblePast μ := by
  have hcl : ∀ {x a}, C.le ⊤ x a → x ∈ closure (C.Iminus ⊤ {a}) := fun {x a} hxa ↦ mem_closure_iff_nhds.2 fun O hO ↦ by
    obtain ⟨y, hy, hyx⟩ := hN x O hO
    exact ⟨y, hy, a, rfl, hP hyx hxa⟩
  refine ⟨hreg, hfin, fun p q hpq hne ↦ ?_, fun A ↦ ?_⟩
  · have hO : IsOpen (C.Iminus ⊤ {q} \ closure (C.Iminus ⊤ {p})) := Causal.Causality.isOpen_Iminus.sdiff isClosed_closure
    refine (hpos _ hO ?_).trans_le (measure_mono fun x hx ↦ ⟨?_, fun hxp ↦ hx.2 ?_⟩)
    · -- otherwise the pasts of `p` and `q` are the same
      by_contra he
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at he
      refine hne (hD p q fun x ↦ ⟨fun h ↦ hP h hpq, fun h ↦ ?_⟩)
      obtain ⟨y, hxy, hyq⟩ := hN q _ ((C.isOpen_lt_right ⊤ x).mem_nhds h)
      obtain ⟨z, hxz, a, rfl, hza⟩ := mem_closure_iff_nhds.1 (he ⟨q, rfl, hyq⟩) _ ((C.isOpen_lt_right ⊤ x).mem_nhds hxy)
      exact C.lt_trans hxz hza
    · obtain ⟨a, rfl, h⟩ := hx.1; exact ⟨a, rfl, C.le_of_lt h⟩
    · obtain ⟨a, rfl, h⟩ := hxp; exact hcl h
  · refine measure_mono_null ?_ (hnull A)
    rintro x ⟨⟨a, ha, hxa⟩, hxK⟩
    refine ⟨closure_mono (Causal.Precausality.Iminus_mono (singleton_subset_iff.2 ha)) (hcl hxa), fun hi ↦ hxK ?_⟩
    obtain ⟨b, hb, hxb⟩ := interior_subset hi
    rw [Causal.Causality.Kminus_eq_biUnion]
    exact mem_iUnion₂.2 ⟨b, hb, by rw [hK]; exact ⟨b, rfl, hxb⟩⟩

end Lorentz
