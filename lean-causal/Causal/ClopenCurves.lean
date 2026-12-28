import Causal.CauchyExtension
import Causal.CurvesExtend

/-!
# Causal curves and clopen sets

Programme target `T-loc-singular-btz-components`; this file is causal topology only. No label is marked.

`V` is open and closed in `M`, a component for instance. A causal curve that meets `V` is in it (`mem_of_curve`); the inextensible curves of `V` are the
inextensible curves of `M` that are in `V` (`inextensible_iff_of_clopen`); what is causally after a point of `V` is in `V`, and related in `V` (`mem_of_le`).

## SCOPE (disclosed)

* A component of `M` is open only if `M` is locally connected; it is not asked here, `V` being open and closed by hypothesis.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology TopologicalSpace

namespace ClopenCurves

universe u

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {V : Opens M}

/-- A curve of `M` that meets a clopen set is in it. -/
theorem mem_of_curve (hV : IsClosed (V : Set M)) {I : Set ℝ} {c : ℝ → M} (hc : C.CausalCurveIn ⊤ I c) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h0 : c t₀ ∈ V) : ∀ t ∈ I, c t ∈ V := fun t ht ↦ by
  have key : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → (c a ∈ V ↔ c b ∈ V) := fun a ha b hb hab ↦ by
    have h1 : IsPreconnected (c '' Icc a b) := isPreconnected_Icc.image _ (CurveOn.continuousOn C.isRelFamily_le (hc.curve a ha b hb))
    have h2 := fun h ↦ h1.subset_isClopen (⟨hV, V.isOpen⟩ : IsClopen (V : Set M)) h
    exact ⟨fun h ↦ h2 ⟨_, ⟨a, ⟨le_rfl, hab⟩, rfl⟩, h⟩ ⟨b, ⟨hab, le_rfl⟩, rfl⟩, fun h ↦ h2 ⟨_, ⟨b, ⟨hab, le_rfl⟩, rfl⟩, h⟩ ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩
  rcases le_total t₀ t with h | h
  · exact (key _ ht₀ _ ht h).1 h0
  · exact (key _ ht _ ht₀ h).2 h0

theorem curveIn_of_mem {I : Set ℝ} {c : ℝ → M} (hc : C.CausalCurveIn ⊤ I c) (h : ∀ t ∈ I, c t ∈ V) : C.CausalCurveIn V I c :=
  ⟨hc.nonempty, hc.ordConnected, fun a ha b hb ↦ CurveOn.restrict (hc.curve a ha b hb) le_rfl le_rfl le_top
    fun t ht ↦ h t (hc.ordConnected.out ha hb ht)⟩

/-- In a clopen set the inextensible curves are those of `M`. -/
theorem inextensible_iff_of_clopen (hV : IsClosed (V : Set M)) {I : Set ℝ} {c : ℝ → M} (h : ∀ t ∈ I, c t ∈ V) :
    C.Inextensible V I c ↔ C.Inextensible ⊤ I c := by
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc.mono_opens le_top, fun ⟨I', c', hc', ⟨ψ, h1, h2, h3, h4⟩, hg⟩ ↦ hn ⟨I', c', ?_, ⟨ψ, h1, h2, h3, h4⟩, hg⟩⟩
    obtain ⟨t, ht⟩ := hc.nonempty
    exact curveIn_of_mem hc' (mem_of_curve hV hc' (h2 ht) (by rw [h4 t ht]; exact h t ht))
  · rintro ⟨hc, hn⟩
    exact ⟨curveIn_of_mem hc h, fun ⟨I', c', hc', hr, hg⟩ ↦ hn ⟨I', c', hc'.mono_opens le_top, hr, hg⟩⟩

theorem mem_of_le (hac : C.CausallyArcConnected) (hV : IsClosed (V : Set M)) {x y : M} (h : C.le ⊤ x y) (hx : x ∈ V) : y ∈ V ∧ C.le V x y := by
  obtain ⟨c, hc, rfl, rfl⟩ := (hac ⊤ le_rfl x y).1.1 h
  have hm := mem_of_curve hV (hc.causalCurveIn_Icc zero_le_one) ⟨le_rfl, zero_le_one⟩ hx
  exact ⟨hm 1 ⟨zero_le_one, le_rfl⟩, (hac V le_top _ _).1.2 ⟨c, CurveOn.restrict hc le_rfl le_rfl le_top hm, rfl, rfl⟩⟩

end ClopenCurves

end Causal
