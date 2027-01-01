import Causal.Model.ConeFieldConstant
import Causal.Model.MarginTools
import Causal.Model.Ray

/-!
# Constant cones: tarentin if and only if the cone has an interior; causally open always

Layer 1, and examples. No paper label is certified. For the theory with one relation (`Causal.Margin`), this module gives one
statement for all the causalities with a constant cone: Minkowski space, a wide cone, the half-line along which a transport equation or
the equation of heat is dominated (`ex:lines`, `ex:no-slowest`, `ex:heat-horizontal` of `lectures/ett`).

`IsConstantCone C e Γ`: in the coordinates `e : M ≃ₜ V`, each point has arbitrarily small open neighbourhoods `O` on which `a ≤_O b`
is `e b - e a ∈ Γ`. By gluing, this determines `≤` on every open set.

## What is proved

* **`IsConstantCone.causallyOpen`**: such a causality is causally open. Nothing is asked of `Γ`. The proof moves a chain by a small
  vector.
* **`IsConstantCone.tarentin_iff`, `IsConstantCone.interiorNeighbours_iff`**: if `Γ` is a convex cone which contains `0`, tarentin, and
  the classical case, are each equivalent to « `Γ` has a non-empty interior ».
* `IsConstantCone.margin_iff`: on the same small open sets, `a ≺_O b` is `e b - e a ∈ Int Γ`.
* `exists_isConstantCone`: for each convex cone `Γ ∋ 0` of `V` there is such a causality, with an empty `≪` (`coneCausality`).
* For the constant pairs of cone fields, `constPair_isConstantCone`: `constPair_causallyOpen`, `constPair_tarentin_iff`,
  `constPair_margin_iff_of_convex`.
* For the half-line of a vector `e ≠ 0`: `rayCausality_causallyOpen`, and `rayCausality_tarentin_iff`: tarentin if and only if each
  vector is a multiple of `e`.
* `slopePair_classical`, `wideMinkowski_margin_iff`: the cones `‖dx‖ ≤ b dt`, with any slope `a ≤ b` for `≪`, are in the classical case,
  and `≺` has the slope `b`. So for the wide cone `≺` is not `≪`.

## Hypothesis checklist

| the notes | here |
|---|---|
| a closed convex cone `Γ` of a space of finite dimension | ⚠ weakened: `Γ` need not be closed, and the dimension is any |
| `0` in the cone | ✓ asked in the equivalences; for a cone field, `Γ = C ∪ {0}` |
| the relation on every open set | ✓ through gluing |

## SCOPE (disclosed)

* The cones which are not constant are in `Causal.Model.MarginCones` and `Causal.Model.MarginBubble`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace Relation

noncomputable section

namespace Causal

universe u v

/-! ## 1. A causality given by a constant cone -/

section General

variable {M : Type v} [TopologicalSpace M] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **`≤` is given by the constant cone `Γ`, in the coordinates `e`**: each point has arbitrarily small open neighbourhoods `O` on which
`a ≤_O b` is `e b - e a ∈ Γ`. -/
def IsConstantCone (C : Causality M) (e : M ≃ₜ V) (Γ : Set V) : Prop :=
  ∀ W : Opens M, ∀ x ∈ W, ∃ O : Opens M, O ≤ W ∧ x ∈ O ∧ ∀ a b, C.le O a b ↔ a ∈ O ∧ b ∈ O ∧ e b - e a ∈ Γ

namespace IsConstantCone

variable {C : Causality M} {e : M ≃ₜ V} {Γ : Set V} {U O : Opens M} {a b x : M}

omit [NormedSpace ℝ V] in
/-- A relation is a chain of relations of small open sets. -/
theorem chain (h : IsConstantCone C e Γ) (hab : C.le U a b) :
    TransGen (fun a b => ∃ O : Opens M, O ≤ U ∧ (∀ a b, C.le O a b ↔ a ∈ O ∧ b ∈ O ∧ e b - e a ∈ Γ) ∧ C.le O a b) a b := by
  have := (C.glues U {O | O ≤ U ∧ ∀ a b, C.le O a b ↔ a ∈ O ∧ b ∈ O ∧ e b - e a ∈ Γ}
    (fun x hx => by obtain ⟨O, h1, h2, h3⟩ := h U x hx; exact ⟨O, ⟨h1, h3⟩, h2⟩) U le_rfl a b).1 hab
  refine TransGen.mono (fun a b => ?_) this
  rintro ⟨O, ⟨h1, h2⟩, h3⟩
  exact ⟨O, h1, h2, C.le_mono inf_le_right h3⟩

/-- On every open set, the increment of a relation is in the cone. -/
theorem sub_mem (h : IsConstantCone C e Γ) (hΓ : IsCone Γ) (hab : C.le U a b) : e b - e a ∈ Γ := by
  have := h.chain hab
  clear hab
  induction this with
  | single h => obtain ⟨O, -, h2, h3⟩ := h; exact ((h2 _ _).1 h3).2.2
  | tail _ h ih =>
    obtain ⟨O, -, h2, h3⟩ := h
    simpa using hΓ.add ((h2 _ _).1 h3).2.2 ih

omit [NormedSpace ℝ V] in
/-- **A relation can be moved by a small vector.** -/
theorem eventually_le (h : IsConstantCone C e Γ) (hab : C.le U a b) :
    ∀ᶠ v in 𝓝 (0 : V), C.le U (e.symm (e a + v)) (e.symm (e b + v)) := by
  have := h.chain hab
  clear hab
  have hm : ∀ {O : Opens M} {a : M}, a ∈ O → ∀ᶠ v in 𝓝 (0 : V), e.symm (e a + v) ∈ O := fun {O a} ha => by
    have hc : Continuous fun v : V => e.symm (e a + v) := e.symm.continuous.comp (continuous_const.add continuous_id)
    exact hc.continuousAt.eventually (O.isOpen.mem_nhds (by simpa using ha))
  induction this with
  | single h =>
    obtain ⟨O, h1, h2, h3⟩ := h
    obtain ⟨k1, k2, k3⟩ := (h2 _ _).1 h3
    filter_upwards [hm k1, hm k2] with v l1 l2
    exact C.le_mono h1 ((h2 _ _).2 ⟨l1, l2, by simpa using k3⟩)
  | tail _ h ih =>
    obtain ⟨O, h1, h2, h3⟩ := h
    obtain ⟨k1, k2, k3⟩ := (h2 _ _).1 h3
    filter_upwards [ih, hm k1, hm k2] with v l0 l1 l2
    exact C.le_trans l0 (C.le_mono h1 ((h2 _ _).2 ⟨l1, l2, by simpa using k3⟩))

omit [NormedSpace ℝ V] in
/-- **A causality given by a constant cone is causally open.** -/
theorem causallyOpen (h : IsConstantCone C e Γ) : C.CausallyOpen := by
  have hc : ∀ y : M, Tendsto (fun z => e z - e y) (𝓝 y) (𝓝 0) := fun y => by
    have : Continuous fun z => e z - e y := e.continuous.sub continuous_const
    simpa using this.tendsto y
  have hm : ∀ (O : Opens M) (a : M), a ∈ O → ∀ᶠ v in 𝓝 (0 : V), e.symm (e a + v) ∈ O := fun O a ha => by
    have hc : Continuous fun v : V => e.symm (e a + v) := e.symm.continuous.comp (continuous_const.add continuous_id)
    exact hc.continuousAt.eventually (O.isOpen.mem_nhds (by simpa using ha))
  refine ⟨fun U O _ => isOpen_iff_mem_nhds.2 ?_, fun U O _ => isOpen_iff_mem_nhds.2 ?_⟩
  · rintro y ⟨x, hx, hxy⟩
    filter_upwards [(hc y).eventually ((h.eventually_le hxy).and (hm O x hx))] with z hz
    exact ⟨_, hz.2, by simpa using hz.1⟩
  · rintro y ⟨x, hx, hyx⟩
    filter_upwards [(hc y).eventually ((h.eventually_le hyx).and (hm O x hx))] with z hz
    exact ⟨_, hz.2, by simpa using hz.1⟩

omit [NormedSpace ℝ V] in
/-- On the small open sets, **`a ≺_O b` is `e b - e a ∈ Int Γ`**. -/
theorem margin_iff (hO : ∀ a b, C.le O a b ↔ a ∈ O ∧ b ∈ O ∧ e b - e a ∈ Γ) :
    C.Margin O a b ↔ a ∈ O ∧ b ∈ O ∧ e b - e a ∈ interior Γ := by
  by_cases ha : a ∈ O
  · have : C.Jplus O {a} = (O : Set M) ∩ (e.trans (Homeomorph.subRight (e a))) ⁻¹' Γ := by
      ext z; simp [hO, ha]
    rw [Causality.Margin, this, interior_inter, O.isOpen.interior_eq, ← Homeomorph.preimage_interior]
    simp [ha]
  · exact ⟨fun h => absurd (C.le_mem_left h.le) ha, fun h => absurd h.1 ha⟩

omit [NormedSpace ℝ V] in
/-- The same for the past. -/
theorem mem_interior_Jminus_iff (hO : ∀ a b, C.le O a b ↔ a ∈ O ∧ b ∈ O ∧ e b - e a ∈ Γ) :
    a ∈ interior (C.Jminus O {b}) ↔ a ∈ O ∧ b ∈ O ∧ e b - e a ∈ interior Γ := by
  by_cases hb : b ∈ O
  · have : C.Jminus O {b} = (O : Set M) ∩ (e.trans (Homeomorph.subLeft (e b))) ⁻¹' Γ := by
      ext z; simp [hO, hb]
    rw [this, interior_inter, O.isOpen.interior_eq, ← Homeomorph.preimage_interior]
    simp [hb]
  · refine ⟨fun h => absurd ?_ hb, fun h => absurd h.2.1 hb⟩
    exact C.le_mem_right (Precausality.mem_Jminus_singleton.1 (interior_subset h))

private theorem smul_mem_interior (hΓ : IsCone Γ) {w : V} (hw : w ∈ interior Γ) {r : ℝ} (hr : 0 < r) : r • w ∈ interior Γ := by
  refine interior_maximal ?_ (isOpen_interior.smul₀ hr.ne') (smul_mem_smul_set hw)
  rintro _ ⟨v, hv, rfl⟩
  exact hΓ.smul hr (interior_subset hv)

/-- If the cone has an interior, each open set around `x` has points `p`, `q` with `p ≺ x`, and `x ≺ q`. -/
theorem exists_margin (h : IsConstantCone C e Γ) (hΓ : IsCone Γ) (hi : (interior Γ).Nonempty) (hx : x ∈ U) :
    ∃ O : Opens M, O ≤ U ∧ x ∈ O ∧ (∀ a b, C.le O a b ↔ a ∈ O ∧ b ∈ O ∧ e b - e a ∈ Γ) ∧
      ∃ p ∈ O, ∃ q ∈ O, e x - e p ∈ interior Γ ∧ e q - e x ∈ interior Γ := by
  obtain ⟨O, h1, h2, h3⟩ := h U x hx
  obtain ⟨w, hw⟩ := hi
  have key : ∀ k : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), e.symm (e x + (k * r) • w) ∈ O := fun k => by
    have hc : Continuous fun r : ℝ => e.symm (e x + (k * r) • w) := e.symm.continuous.comp (by fun_prop)
    exact (hc.continuousAt.eventually (O.isOpen.mem_nhds (by simpa using h2))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := (((key (-1)).and (key 1)).and self_mem_nhdsWithin).exists
  refine ⟨O, h1, h2, h3, _, hr1, _, hr2, ?_, ?_⟩
  · simpa using smul_mem_interior hΓ hw hr
  · simpa using smul_mem_interior hΓ hw hr

/-- **The classical case is « the cone has an interior ».** -/
theorem interiorNeighbours_iff [Nonempty M] (h : IsConstantCone C e Γ) (hΓ : IsCone Γ) :
    C.InteriorNeighbours ↔ (interior Γ).Nonempty := by
  constructor
  · intro hI
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨O, -, h2, h3⟩ := h ⊤ x trivial
    obtain ⟨y, hy⟩ := (hI O x h2).2
    exact ⟨_, ((margin_iff h3).1 hy).2.2⟩
  · intro hi U x hx
    obtain ⟨O, h1, h2, h3, p, hp, q, hq, k1, k2⟩ := h.exists_margin hΓ hi hx
    exact ⟨⟨p, interior_mono (Precausality.Jminus_mono_opens h1) ((mem_interior_Jminus_iff h3).2 ⟨hp, h2, k1⟩)⟩,
      ⟨q, Causality.Margin.mono h1 ((margin_iff h3).2 ⟨h2, hq, k2⟩)⟩⟩

/-- **Tarentin is « the cone has an interior ».** -/
theorem tarentin_iff [Nonempty M] (h : IsConstantCone C e Γ) (hΓ : IsCone Γ) : C.Tarentin ↔ (interior Γ).Nonempty := by
  refine ⟨fun hT => ?_, fun hi => h.causallyOpen.tarentin ((h.interiorNeighbours_iff hΓ).2 hi)⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨p, -, q, -, hx⟩ := hT x univ univ_mem
  refine ⟨e x - e p, interior_mono (s := (e.trans (Homeomorph.subRight (e p))).symm ⁻¹' C.diamond ⊤ p q) ?_ ?_⟩
  · intro v hv
    have := h.sub_mem hΓ (Causality.mem_diamond.1 hv).1
    simpa using this
  · rw [← Homeomorph.preimage_interior]
    simpa [Causality.openDiamond] using hx

end IsConstantCone

end General

/-! ## 2. Each convex cone has a causality -/

section Exists

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] (Γ : Set V)

/-- One step: a vector of the cone, in a convex open set contained in `U`. -/
def ConeStep (U : Opens V) (a b : V) : Prop := ∃ O : Opens V, O ≤ U ∧ Convex ℝ (O : Set V) ∧ a ∈ O ∧ b ∈ O ∧ b - a ∈ Γ

variable {Γ}

/-- The precausality of the cone `Γ`: the chains of steps. `≪` is empty. -/
def conePrecausality (h0 : (0 : V) ∈ Γ) : Precausality V where
  le U := TransGen (ConeStep Γ U)
  lt _ _ _ := False
  le_mem_left h := by
    obtain ⟨_, ⟨O, h1, -, h2, -⟩, -⟩ := TransGen.head'_iff.1 h
    exact h1 h2
  le_mem_right h := by
    obtain ⟨_, -, ⟨O, h1, -, -, h2, -⟩⟩ := TransGen.tail'_iff.1 h
    exact h1 h2
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl {U x} hx := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 U.isOpen x hx
    exact .single ⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, hb, convex_ball x ε, Metric.mem_ball_self hε, Metric.mem_ball_self hε,
      by simpa using h0⟩
  le_trans h h' := h.trans h'
  lt_trans h _ := h
  le_mono h _ _ h' := TransGen.mono (fun _ _ ⟨O, h1, h2⟩ => ⟨O, h1.trans h, h2⟩) h'
  lt_mono _ _ _ h := h

/-- On a convex open set, the relation is the cone. -/
theorem conePrecausality_le_iff (h0 : (0 : V) ∈ Γ) (hΓ : IsCone Γ) {U : Opens V} (hU : Convex ℝ (U : Set V)) {a b : V} :
    (conePrecausality h0).le U a b ↔ a ∈ U ∧ b ∈ U ∧ b - a ∈ Γ := by
  refine ⟨fun h => ⟨(conePrecausality h0).le_mem_left h, (conePrecausality h0).le_mem_right h, ?_⟩,
    fun ⟨h1, h2, h3⟩ => .single ⟨U, le_rfl, hU, h1, h2, h3⟩⟩
  have h' : TransGen (ConeStep Γ U) a b := h
  clear h
  induction h' with
  | single h => obtain ⟨_, -, -, -, -, h⟩ := h; exact h
  | tail _ h ih => obtain ⟨_, -, -, -, -, h⟩ := h; simpa using hΓ.add h ih

/-- **The causality of the convex cone `Γ`**, with an empty `≪`. -/
def coneCausality (h0 : (0 : V) ∈ Γ) (hΓ : IsCone Γ) : Causality V where
  toPrecausality := conePrecausality h0
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues := by
    refine (conePrecausality h0).glues_of_curves (fun U p q h => ?_) fun _ _ _ h => h.elim
    refine CurveOn.exists_of_transGen (conePrecausality h0).isRelFamily_le (step := ConeStep Γ U) ?_ h
    rintro a b ⟨O, h1, h2, h3, h4, h5⟩
    refine ⟨fun t => a + t • (b - a), ⟨fun t ht => h1 (h2.add_smul_sub_mem h3 h4 ht), fun t ht N _ htN => ?_⟩, by simp, by simp⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 N.isOpen _ htN
    have hc : Continuous fun t : ℝ => a + t • (b - a) := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt (x := t) (Metric.ball_mem_nhds _ hε))
    rw [Real.ball_eq_Ioo] at hball
    refine ⟨t - δ, t + δ, by linarith, by linarith, fun s _ s' _ k1 k2 k3 => .single
      ⟨⟨Metric.ball (a + t • (b - a)) ε, Metric.isOpen_ball⟩, hb, convex_ball _ ε, hball ⟨k1, k2.trans k3⟩, hball ⟨k1.trans k2, k3⟩, ?_⟩⟩
    have : a + s' • (b - a) - (a + s • (b - a)) = (s' - s) • (b - a) := by rw [sub_smul]; abel
    rw [this]
    exact hΓ.smul (sub_pos.2 k2) h5

theorem coneCausality_isConstantCone (h0 : (0 : V) ∈ Γ) (hΓ : IsCone Γ) :
    IsConstantCone (coneCausality h0 hΓ) (Homeomorph.refl V) Γ := by
  intro W x hx
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 W.isOpen x hx
  exact ⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, hb, Metric.mem_ball_self hε,
    fun a b => conePrecausality_le_iff h0 hΓ (convex_ball x ε)⟩

/-- **Each convex cone which contains `0` has a causality**; it is causally open, and tarentin if and only if the cone has an interior. -/
theorem exists_isConstantCone (h0 : (0 : V) ∈ Γ) (hΓ : IsCone Γ) : ∃ C : Causality V, IsConstantCone C (Homeomorph.refl V) Γ ∧
    C.CausallyOpen ∧ (C.Tarentin ↔ (interior Γ).Nonempty) ∧ (C.InteriorNeighbours ↔ (interior Γ).Nonempty) :=
  have h := coneCausality_isConstantCone h0 hΓ
  ⟨_, h, h.causallyOpen, h.tarentin_iff hΓ, h.interiorNeighbours_iff hΓ⟩

end Exists

/-! ## 3. The constant cone fields -/

section ConstPair

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω K : Set V} {hΩ : IsCone Ω} {ho : IsOpen Ω} {hK : IsCone K}
  {hr : K = univ ∨ IsRegularCone K} {hcl : IsClosed (K ∪ {0})} {hΩK : Ω ⊆ K}

theorem constPair_isConstantCone :
    IsConstantCone (constPair Ω K hΩ ho hK hr hcl hΩK).causality (Homeomorph.refl V) (K ∪ {0}) := by
  intro W x hx
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 W.isOpen x hx
  exact ⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, hb, Metric.mem_ball_self hε, fun a b => constPair_le_iff_of_convex (convex_ball x ε)⟩

/-- **A constant closed cone field is causally open.** -/
theorem constPair_causallyOpen : (constPair Ω K hΩ ho hK hr hcl hΩK).causality.CausallyOpen := constPair_isConstantCone.causallyOpen

/-- **A constant closed cone field is tarentin if and only if its cone has an interior.** -/
theorem constPair_tarentin_iff :
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality.Tarentin ↔ (interior (K ∪ {0})).Nonempty :=
  constPair_isConstantCone.tarentin_iff hK.union_zero

theorem constPair_interiorNeighbours_iff :
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality.InteriorNeighbours ↔ (interior (K ∪ {0})).Nonempty :=
  constPair_isConstantCone.interiorNeighbours_iff hK.union_zero

/-- On a convex open set, `≺` is the interior of the cone. -/
theorem constPair_margin_iff_of_convex {U : Opens V} (hU : Convex ℝ (U : Set V)) {x y : V} :
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality.Margin U x y ↔ x ∈ U ∧ y ∈ U ∧ y - x ∈ interior (K ∪ {0}) :=
  IsConstantCone.margin_iff (e := Homeomorph.refl V) fun _ _ => constPair_le_iff_of_convex hU

/-! ### The half-line -/

/-- The causality of a half-line is causally open. -/
theorem rayCausality_causallyOpen (e : V) (he : e ≠ 0) : (rayCausality e he).CausallyOpen := constPair_causallyOpen

/-- **The causality of the half-line of `e` is tarentin if and only if each vector is a multiple of `e`**: if `V` is a line. -/
theorem rayCausality_tarentin_iff {e : V} (he : e ≠ 0) : (rayCausality e he).Tarentin ↔ ∀ v : V, ∃ k : ℝ, v = k • e := by
  refine constPair_tarentin_iff.trans ⟨?_, fun h => ?_⟩
  · rintro ⟨w, hw⟩ v
    have hc : Continuous fun s : ℝ => w + s • v := by fun_prop
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), w + s • v ∈ interior (rayCone e ∪ {0}) :=
      (hc.continuousAt.eventually (isOpen_interior.mem_nhds (by simpa using hw))).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := (h1.and self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    obtain ⟨k, -, hk⟩ := mem_rayCone_union_zero.1 (interior_subset hw)
    obtain ⟨k', -, hk'⟩ := mem_rayCone_union_zero.1 (interior_subset hs)
    refine ⟨s⁻¹ * (k' - k), ?_⟩
    have : s • v = (k' - k) • e := by rw [sub_smul, ← hk, ← hk']; abel
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  · obtain ⟨p, hp⟩ := SeparatingDual.exists_eq_one (R := ℝ) he
    refine ⟨e, interior_maximal (t := p ⁻¹' Ioi 0) (fun v hv => ?_) (isOpen_Ioi.preimage p.continuous) (by simp [hp])⟩
    obtain ⟨k, rfl⟩ := h v
    have hk : 0 < k := by simpa [hp] using hv
    exact Or.inl ⟨k, hk, rfl⟩

/-- In dimension at least two, the causality of a half-line is not tarentin. -/
theorem rayCausality_not_tarentin {e : V} (he : e ≠ 0) (h : ∃ v : V, ∀ k : ℝ, v ≠ k • e) : ¬ (rayCausality e he).Tarentin := by
  rw [rayCausality_tarentin_iff]
  push Not
  exact h

/-- The same for the classical condition. -/
theorem rayCausality_not_interiorNeighbours {e : V} (he : e ≠ 0) (h : ∃ v : V, ∀ k : ℝ, v ≠ k • e) :
    ¬ (rayCausality e he).InteriorNeighbours := fun hI =>
  rayCausality_not_tarentin he h ((rayCausality_causallyOpen e he).tarentin hI)

/-- **The half-line of a direction of `ℝ × F`, `F ≠ 0`**: causally open, neither tarentin nor classical. With `e = (1, v)` this is the
transport with the speed `v`; with `e = (0, w)`, a half-line along which `t` is constant, which dominates the equation of heat. -/
theorem rayCausality_prod {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] {e : ℝ × F} (he : e ≠ 0) :
    (rayCausality e he).CausallyOpen ∧ ¬ (rayCausality e he).Tarentin ∧ ¬ (rayCausality e he).InteriorNeighbours := by
  have h : ∃ v : ℝ × F, ∀ k : ℝ, v ≠ k • e := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ := exists_ne (0 : F)
    obtain ⟨k, hk⟩ := hcon (1, 0)
    obtain ⟨k', hk'⟩ := hcon (0, w)
    have e1 : 1 = k * e.1 := congrArg Prod.fst hk
    have e2 : 0 = k • e.2 := congrArg Prod.snd hk
    have e3 : 0 = k' * e.1 := congrArg Prod.fst hk'
    have e4 : w = k' • e.2 := congrArg Prod.snd hk'
    have hk0 : k ≠ 0 := by rintro rfl; simp at e1
    rw [(smul_eq_zero.1 e2.symm).resolve_left hk0, smul_zero] at e4
    exact hw e4
  exact ⟨rayCausality_causallyOpen e he, rayCausality_not_tarentin he h, rayCausality_not_interiorNeighbours he h⟩

end ConstPair

/-! ## 4. The cones `‖dx‖ ≤ b dt` -/

section Slope

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {ha : 0 < a} {hab : a ≤ b}

theorem interior_slopeClosed (hb : 0 < b) : interior (slopeClosed F b ∪ {0}) = slopeOpen F b := by
  rw [slopeClosed_union_zero]
  refine Subset.antisymm (fun v hv => ?_) (interior_maximal (fun v (hv : ‖v.2‖ < b * v.1) => hv.le) (isOpen_slopeOpen b))
  have hc : Continuous fun s : ℝ => v - s • ((1 : ℝ), (0 : F)) := by fun_prop
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), v - s • ((1 : ℝ), (0 : F)) ∈ {v : ℝ × F | ‖v.2‖ ≤ b * v.1} :=
    (hc.continuousAt.eventually (mem_interior_iff_mem_nhds.1 (show v - (0 : ℝ) • ((1 : ℝ), (0 : F)) ∈ _ by simpa using hv))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs0
  have h2 : ‖v.2‖ ≤ b * (v.1 - s) := by simpa using hs
  change ‖v.2‖ < b * v.1
  nlinarith

/-- On a convex open set, `≺` of the pair `‖dx‖ < a dt`, `‖dx‖ ≤ b dt` is `‖dx‖ < b dt`: `a` plays no part. -/
theorem slopePair_margin_iff_of_convex {U : Opens (ℝ × F)} (hU : Convex ℝ (U : Set (ℝ × F))) {x y : ℝ × F} :
    (slopePair F a b ha hab).causality.Margin U x y ↔ x ∈ U ∧ y ∈ U ∧ ‖y.2 - x.2‖ < b * (y.1 - x.1) := by
  rw [slopePair, constPair_margin_iff_of_convex hU, interior_slopeClosed (ha.trans_le hab)]; rfl

/-- **The cones `‖dx‖ ≤ b dt`**: tarentin, causally open, classical case. -/
theorem slopePair_classical : (slopePair F a b ha hab).causality.Tarentin ∧ (slopePair F a b ha hab).causality.CausallyOpen ∧
    (slopePair F a b ha hab).causality.InteriorNeighbours := by
  have hb := ha.trans_le hab
  have hi : (interior (slopeClosed F b ∪ {0})).Nonempty := by
    rw [interior_slopeClosed hb]; exact ⟨(1, 0), show ‖(0 : F)‖ < b * 1 by simpa using hb⟩
  exact ⟨constPair_tarentin_iff.2 hi, constPair_causallyOpen, constPair_interiorNeighbours_iff.2 hi⟩

/-- **The wide cone** (`ex:wide`): in the classical case for `≤`, and `≺` is the speed `< 2`, while `≪` is the speed `< 1`. So `≪` is not
determined by `≤` without push-up. -/
theorem wideMinkowski_classical (n : ℕ) : (wideMinkowski n).Tarentin ∧ (wideMinkowski n).CausallyOpen ∧
    (wideMinkowski n).InteriorNeighbours := by
  rw [← slopePair_one_two_causality]; exact slopePair_classical

theorem wideMinkowski_margin_iff {n : ℕ} {x y : Minkowski n} : (wideMinkowski n).Margin ⊤ x y ↔ ‖y.2 - x.2‖ < 2 * (y.1 - x.1) := by
  rw [← slopePair_one_two_causality, slopePair_margin_iff_of_convex (U := ⊤) convex_univ]; simp

end Slope

end Causal
