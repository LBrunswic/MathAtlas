import Causal.GluingCurves
import Causal.Model.MarginTools
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Parallel lines: causally open, and not tarentin

An example for Part I of `lectures/ett`, for the theory with one relation (`Causal.Margin`). No paper label is certified.

Let `X` be a topological space. On `ℝ × X`, `(t, x) ≤_U (t', x')` if `x = x'`, `t ≤ t'`, and if the segment between them is in `U`. The relation `≪` is
empty. This is the spacetime of events of the equation `x' = 0`; here `X` is any space.

## What is proved

* `parallelLines X`: this is a causality. `parallelLines_le_top_iff`.
* **`parallelLines_causallyOpen`**: it is causally open. `parallelLines_causallyArcConnected`.
* **`parallelLines_tarentin_iff`, `parallelLines_interiorNeighbours_iff`**: it is tarentin, or in the classical case, if and only if `X` is
  discrete. So if `X` has a point which is not isolated, it is neither (`parallelLines_not_tarentin`).

## Hypothesis checklist

| the example | here |
|---|---|
| `X` a topological space | ✓ no hypothesis |
| `≪` empty | ✓ |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The relation: along one line, in `U`. -/
def LineLe (U : Set (ℝ × X)) (p q : ℝ × X) : Prop := p.2 = q.2 ∧ p.1 ≤ q.1 ∧ ∀ s ∈ Icc p.1 q.1, (s, p.2) ∈ U

variable (X) in
/-- The precausality of the parallel lines. -/
def parallelPrecausality : Precausality (ℝ × X) where
  le U := LineLe U
  lt _ _ _ := False
  le_mem_left h := h.2.2 _ ⟨le_rfl, h.2.1⟩
  le_mem_right {U p q} h := by
    have := h.2.2 _ ⟨h.2.1, le_rfl⟩
    rwa [h.1] at this
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl {U p} hp := ⟨rfl, le_rfl, fun s hs => by
    obtain rfl : s = p.1 := le_antisymm hs.2 hs.1
    exact hp⟩
  le_trans {U p q r} h h' := ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun s hs => by
    rcases le_total s q.1 with hsq | hsq
    · exact h.2.2 s ⟨hs.1, hsq⟩
    · rw [h.1]; exact h'.2.2 s ⟨hsq, hs.2⟩⟩
  lt_trans h _ := h
  le_mono hVU _ _ h := ⟨h.1, h.2.1, fun s hs => hVU (h.2.2 s hs)⟩
  lt_mono _ _ _ h := h

theorem parallel_exists_curveOn {W : Opens (ℝ × X)} {p q : ℝ × X} (h : LineLe W p q) :
    ∃ c : ℝ → ℝ × X, CurveOn (parallelPrecausality X).le W c 0 1 ∧ c 0 = p ∧ c 1 = q := by
  rcases h.2.1.eq_or_lt with e | hlt
  · obtain rfl : p = q := Prod.ext e h.1
    exact CurveOn.exists_const (fun _ h => (parallelPrecausality X).le_refl h) ((parallelPrecausality X).le_mem_left h)
  · have hc : CurveOn (parallelPrecausality X).le W (fun s => (s, p.2)) p.1 q.1 := by
      refine ⟨h.2.2, fun t _ N _ htN => ?_⟩
      have hcont : Continuous fun s : ℝ => ((s, p.2) : ℝ × X) := by fun_prop
      obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt (N.isOpen.mem_nhds htN))
      refine ⟨t - δ, t + δ, by linarith, by linarith, fun s _ s' _ k1 k2 k3 => ⟨rfl, k2.le, fun x hx => hδN ?_⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    obtain ⟨c, hc, e0, e1⟩ := hc.exists_unit hlt
    exact ⟨c, hc, e0, e1.trans (Prod.ext rfl h.1)⟩

variable (X) in
/-- **The parallel lines `ℝ × {x}`**, a causality with an empty `≪`. -/
def parallelLines : Causality (ℝ × X) where
  toPrecausality := parallelPrecausality X
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues := (parallelPrecausality X).glues_of_curves (fun _ _ _ h => parallel_exists_curveOn h) fun _ _ _ h => h.elim

variable {U : Opens (ℝ × X)} {p q x : ℝ × X}

theorem parallelLines_le_iff : (parallelLines X).le U p q ↔ p.2 = q.2 ∧ p.1 ≤ q.1 ∧ ∀ s ∈ Icc p.1 q.1, (s, p.2) ∈ U := Iff.rfl

theorem parallelLines_le_top_iff : (parallelLines X).le ⊤ p q ↔ p.2 = q.2 ∧ p.1 ≤ q.1 :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ _ => trivial⟩⟩

theorem parallelLines_causallyArcConnected : (parallelLines X).CausallyArcConnected := by
  intro U _ p q
  refine ⟨⟨fun h => parallel_exists_curveOn h, ?_⟩, ⟨fun h => h.elim, ?_⟩⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.le_of_le le_rfl zero_le_one le_rfl
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.lt_of_lt le_rfl zero_lt_one le_rfl

/-- The segment between `p` and `q` can be moved along the lines and from one line to the next. -/
private theorem eventually_move {a b : ℝ} {x₀ : X} {t : ℝ} (h : ∀ s ∈ Icc a b, (s, x₀) ∈ U) :
    ∀ᶠ z in 𝓝 ((t, x₀) : ℝ × X), ∀ s ∈ Icc a b, (s + (z.1 - t), z.2) ∈ U := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have hc : Continuous fun w : (ℝ × X) × ℝ => ((w.2 + (w.1.1 - t), w.1.2) : ℝ × X) := by fun_prop
  exact hc.continuousAt.eventually (U.isOpen.mem_nhds (by simpa using h s hs))

/-- **The parallel lines are causally open.** -/
theorem parallelLines_causallyOpen : (parallelLines X).CausallyOpen := by
  refine ⟨fun U V _ => isOpen_iff_mem_nhds.2 ?_, fun U V _ => isOpen_iff_mem_nhds.2 ?_⟩
  · rintro ⟨t, y⟩ ⟨⟨r, x⟩, hx, hxy⟩
    obtain ⟨rfl, h2, h3⟩ : x = y ∧ r ≤ t ∧ ∀ s ∈ Icc r t, (s, x) ∈ U := hxy
    have hV : ∀ s ∈ Icc r r, (s, x) ∈ V := fun s hs => by rw [le_antisymm hs.2 hs.1]; exact hx
    filter_upwards [eventually_move (t := t) h3, eventually_move (t := t) hV] with z h4 h5
    refine ⟨(r + (z.1 - t), z.2), h5 r ⟨le_rfl, le_rfl⟩, rfl, by dsimp only; linarith, fun s hs => ?_⟩
    have := h4 (s - (z.1 - t)) ⟨by have := hs.1; dsimp only at this; linarith, by linarith [hs.2]⟩
    simpa using this
  · rintro ⟨t, y⟩ ⟨⟨r, x⟩, hx, hyx⟩
    obtain ⟨rfl, h2, h3⟩ : y = x ∧ t ≤ r ∧ ∀ s ∈ Icc t r, (s, y) ∈ U := hyx
    have hV : ∀ s ∈ Icc r r, (s, y) ∈ V := fun s hs => by rw [le_antisymm hs.2 hs.1]; exact hx
    filter_upwards [eventually_move (t := t) h3, eventually_move (t := t) hV] with z h4 h5
    refine ⟨(r + (z.1 - t), z.2), h5 r ⟨le_rfl, le_rfl⟩, rfl, by dsimp only; linarith, fun s hs => ?_⟩
    have := h4 (s - (z.1 - t)) ⟨by linarith [hs.1], by have := hs.2; dsimp only at this; linarith⟩
    simpa using this

/-- If the interior of a part of one line is not empty, a point of `X` is isolated; here, the given one. -/
private theorem isOpen_singleton_of_interior {A : Set (ℝ × X)} {a : X} (hA : ∀ z ∈ A, z.2 = a) (hi : (interior A).Nonempty) :
    IsOpen ({a} : Set X) := by
  obtain ⟨z, hz⟩ := hi
  have hc : Continuous fun y : X => ((z.1, y) : ℝ × X) := by fun_prop
  have : ({a} : Set X) = (fun y : X => ((z.1, y) : ℝ × X)) ⁻¹' interior A := by
    ext y
    refine ⟨fun hy => ?_, fun hy => hA _ (interior_subset hy)⟩
    obtain rfl : y = a := hy
    have e := hA _ (interior_subset hz)
    change (z.1, y) ∈ interior A
    rw [← e]; exact hz
  rw [this]
  exact isOpen_interior.preimage hc

/-- **The classical case is « `X` is discrete ».** -/
theorem parallelLines_interiorNeighbours_iff : (parallelLines X).InteriorNeighbours ↔ DiscreteTopology X := by
  constructor
  · intro h
    refine discreteTopology_iff_isOpen_singleton.2 fun a => ?_
    exact isOpen_singleton_of_interior (A := (parallelLines X).Jplus ⊤ {(0, a)})
      (fun z hz => (parallelLines_le_iff.1 (Precausality.mem_Jplus_singleton.1 hz)).1.symm) (h ⊤ (0, a) trivial).2
  · intro hX U x hx
    have hc : Continuous fun s : ℝ => ((s, x.2) : ℝ × X) := by fun_prop
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt (x := x.1) (U.isOpen.mem_nhds hx))
    have hO : ∀ a b : ℝ, IsOpen (Ioo a b ×ˢ ({x.2} : Set X)) := fun a b => isOpen_Ioo.prod (isOpen_discrete _)
    have hmem : ∀ s, |s - x.1| < δ → ((s, x.2) : ℝ × X) ∈ U := fun s hs => hb (by rwa [Metric.mem_ball, Real.dist_eq])
    refine ⟨⟨(x.1 - δ / 2, x.2), interior_maximal (t := Ioo (x.1 - δ) x.1 ×ˢ {x.2}) ?_ (hO _ _) ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, rfl⟩⟩,
      ⟨(x.1 + δ / 2, x.2), interior_maximal (t := Ioo x.1 (x.1 + δ) ×ˢ {x.2}) ?_ (hO _ _) ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, rfl⟩⟩⟩
    · rintro z ⟨⟨h1, h2⟩, h3⟩
      have h3 : z.2 = x.2 := h3
      exact Precausality.mem_Jminus_singleton.2 ⟨h3, h2.le, fun s hs => by
        rw [h3]; exact hmem s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩
    · rintro z ⟨⟨h1, h2⟩, h3⟩
      have h3 : z.2 = x.2 := h3
      exact Precausality.mem_Jplus_singleton.2 ⟨h3.symm, h1.le, fun s hs => hmem s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩

/-- **Tarentin is « `X` is discrete ».** -/
theorem parallelLines_tarentin_iff : (parallelLines X).Tarentin ↔ DiscreteTopology X := by
  refine ⟨fun h => discreteTopology_iff_isOpen_singleton.2 fun a => ?_,
    fun h => parallelLines_causallyOpen.tarentin (parallelLines_interiorNeighbours_iff.2 h)⟩
  obtain ⟨p, -, q, -, hx⟩ := h (0, a) univ univ_mem
  refine isOpen_singleton_of_interior (A := (parallelLines X).diamond ⊤ p q) (fun z hz => ?_) ⟨_, hx⟩
  have h1 := (Causality.mem_diamond.1 hz).1.1
  have h2 := (Causality.mem_diamond.1 (interior_subset hx)).1.1
  exact h1.symm.trans h2

/-- **If a point of `X` is not isolated, the parallel lines are causally open, and neither tarentin nor in the classical case.** -/
theorem parallelLines_not_tarentin (h : ∃ a : X, ¬ IsOpen ({a} : Set X)) : (parallelLines X).CausallyOpen ∧
    ¬ (parallelLines X).Tarentin ∧ ¬ (parallelLines X).InteriorNeighbours := by
  have hX : ¬ DiscreteTopology X := fun hX => by obtain ⟨a, ha⟩ := h; exact ha (isOpen_discrete _)
  exact ⟨parallelLines_causallyOpen, fun h => hX (parallelLines_tarentin_iff.1 h), fun h => hX (parallelLines_interiorNeighbours_iff.1 h)⟩

end Causal
