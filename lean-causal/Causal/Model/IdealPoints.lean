import Causal.IdealPoints
import Causal.GluingCausality
import Causal.Lines
import Causal.Static

/-!
# A spacetime whose completion by futures alone has no causality

Target `T-abs-ideal-points`, question (2). The plane `ℝ × ℝ`, with its Minkowski causality, less the
closed timelike segment `K = [-1, 0] × {0}`; `W` is the complement.

The point `(0, 0)` is missing. It is given by **one** indecomposable future of `W`, the trace `top` of
`I⁺(0, 0)`, and it has **two** pasts: the points on the left of `K`, and those on the right. The common
past of `top` is their union, and it is not directed. By `IdealFuture.exists_common_of_causality` the
set of the indecomposable futures has no causality with the chronological relation of the completion,
whatever the `T1` topology.

## What is proved (no `sorry` in this file)

* `isIndecomposableFuture_top`; `left_mem_commonPast`, `right_mem_commonPast`; `not_common`.
* **`not_exists_causality`**.
* Instances for `Causal.IdealPoints`: `Iplus_injective_plane`, `exists_eq_Iplus_plane` (every hypothesis
  holds on the plane), `isIndecomposableFuture_halfPlane` (an ideal point: the half-plane `t > x`), and
  `lightlikeLine_not_isIndecomposableFuture` (the light-like line, globally hyperbolic and tarentin, has
  no indecomposable future).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.IdealPoints.Barrier

open Set TopologicalSpace Topology

/-- The segment which is taken away. -/
def K : Set (ℝ × ℝ) := Icc (-1) 0 ×ˢ {0}

/-- The plane less the segment. -/
def W : Opens (ℝ × ℝ) := ⟨Kᶜ, (isClosed_Icc.prod isClosed_singleton).isOpen_compl⟩

/-- Its causality: the curves which avoid `K`. -/
def barrier : Causality W := GluedCausality.onOpen (staticCausality ℝ) W

theorem lt_iff {p q : W} : barrier.lt ⊤ p q ↔ staticLt (Kᶜ : Set (ℝ × ℝ)) p q := by
  have h : ((imageOpens (⊤ : Opens W) : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) = Kᶜ := by
    show Subtype.val '' (univ : Set W) = _
    rw [image_univ, Subtype.range_coe]; rfl
  rw [← h]; rfl

/-- A segment which avoids `K`. -/
theorem lt_of_segment {p q : ℝ × ℝ} (hpq : |q.2 - p.2| < q.1 - p.1)
    (hK : ∀ s ∈ Icc p.1 q.1, p.2 + (s - p.1) * ((q.2 - p.2) / (q.1 - p.1)) = 0 → s < -1 ∨ 0 < s) :
    staticLt (Kᶜ : Set (ℝ × ℝ)) p q := by
  have h0 : 0 < q.1 - p.1 := (abs_nonneg _).trans_lt hpq
  refine ⟨by linarith, |(q.2 - p.2) / (q.1 - p.1)|, ?_,
    fun s => p.2 + (s - p.1) * ((q.2 - p.2) / (q.1 - p.1)), by simp, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos h0, div_lt_one h0]; exact hpq
  · field_simp; ring
  · intro s _ s' _
    rw [Real.dist_eq, show p.2 + (s - p.1) * ((q.2 - p.2) / (q.1 - p.1)) -
      (p.2 + (s' - p.1) * ((q.2 - p.2) / (q.1 - p.1))) =
      ((q.2 - p.2) / (q.1 - p.1)) * (s - s') by ring, abs_mul]
  · rintro s hs ⟨⟨h1, h2⟩, h3⟩
    rcases hK s hs h3 with h | h
    · exact absurd h1 (not_le.2 h)
    · exact absurd h2 (not_le.2 h)

theorem mem_W {p : ℝ × ℝ} (h : p.2 ≠ 0 ∨ 0 < p.1) : p ∈ W := by
  rintro ⟨⟨-, h1⟩, h2⟩
  exact h.elim (fun h => h h2) fun h => absurd h1 (not_le.2 h)

/-- The future of the missing point `(0, 0)`. -/
def top : Set W := {y | |(y : ℝ × ℝ).2| < (y : ℝ × ℝ).1}

/-- The points `(δ, 0)`, `δ > 0`. -/
def axis (δ : ℝ) (h : 0 < δ) : W := ⟨(δ, 0), mem_W (Or.inr h)⟩

theorem axis_lt {δ : ℝ} (h : 0 < δ) {y : W} (hy : δ + |(y : ℝ × ℝ).2| < (y : ℝ × ℝ).1) :
    barrier.lt ⊤ (axis δ h) y :=
  lt_iff.2 (lt_of_segment (by simp only [axis, sub_zero]; linarith) fun s hs _ =>
    Or.inr (h.trans_le hs.1))

theorem isIndecomposableFuture_top : barrier.IsIndecomposableFuture top := by
  have key : ∀ y ∈ top, ∃ δ, ∃ h : 0 < δ, ∀ δ' (h' : 0 < δ'), δ' ≤ δ → barrier.lt ⊤ (axis δ' h') y :=
    fun y hy => by
      have hy' : |(y : ℝ × ℝ).2| < (y : ℝ × ℝ).1 := hy
      exact ⟨((y : ℝ × ℝ).1 - |(y : ℝ × ℝ).2|) / 2, by linarith, fun δ' h' hle =>
        axis_lt h' (by linarith)⟩
  have hax : ∀ δ (h : 0 < δ), axis δ h ∈ top := fun δ h => by
    show |(0 : ℝ)| < δ
    rwa [abs_zero]
  refine Causality.isIndecomposableFuture_of_directed (Causality.isFutureSet_iff.2 ⟨fun x hx y hxy => ?_,
    fun y hy => ?_⟩) ⟨_, hax 1 one_pos⟩ fun a ha b hb => ?_
  · have h1 := (lt_iff.1 hxy).dist_lt
    rw [Real.dist_eq] at h1
    have hx' : |(x : ℝ × ℝ).2| < (x : ℝ × ℝ).1 := hx
    show |(y : ℝ × ℝ).2| < (y : ℝ × ℝ).1
    have h2 := abs_sub_abs_le_abs_sub (y : ℝ × ℝ).2 (x : ℝ × ℝ).2
    rw [abs_sub_comm] at h2
    linarith
  · obtain ⟨δ, h, hδ⟩ := key y hy
    exact ⟨_, hax δ h, hδ δ h le_rfl⟩
  · obtain ⟨δ, h, hδ⟩ := key a ha
    obtain ⟨δ', h', hδ'⟩ := key b hb
    exact ⟨_, hax (min δ δ') (lt_min h h'), hδ _ _ (min_le_left _ _), hδ' _ _ (min_le_right _ _)⟩

/-- The missing point, in the completion. -/
def topPoint : IdealFuture barrier := ⟨top, isIndecomposableFuture_top⟩

/-- The point `(t, x)`, `x ≠ 0`. -/
def side (t x : ℝ) (h : x ≠ 0) : W := ⟨(t, x), mem_W (Or.inl h)⟩

theorem side_mem_commonPast {x : ℝ} (hx : x ≠ 0) (hx' : |x| < 1 / 4) :
    side (-1 / 2) x hx ∈ topPoint.commonPast := by
  refine ⟨side (-1 / 4) x hx, lt_iff.2 (lt_of_segment (by simp only [side]; norm_num) fun s _ h => ?_),
    fun y hy => ?_⟩
  · exact absurd (by simpa [side] using h) hx
  · have hy' : |(y : ℝ × ℝ).2| < (y : ℝ × ℝ).1 := hy
    have hδ : 0 < ((y : ℝ × ℝ).1 - |(y : ℝ × ℝ).2|) / 2 := by linarith
    refine Precausality.mem_Iplus_singleton.2
      (barrier.lt_trans (y := axis _ hδ) (lt_iff.2 (lt_of_segment ?_ ?_)) (axis_lt hδ (by linarith)))
    · simp only [side, axis, zero_sub, abs_neg]; linarith
    · intro s hs h
      simp only [side, axis] at h hs
      right
      -- the segment meets `x = 0` at its end only
      set δ := ((y : ℝ × ℝ).1 - |(y : ℝ × ℝ).2|) / 2
      have hd : δ - -1 / 4 ≠ 0 := by intro h'; linarith
      have h1 : x * (δ - s) = 0 := by
        have h2 : (0 - x) / (δ - -1 / 4) * (δ - -1 / 4) = 0 - x := div_mul_cancel₀ _ hd
        linear_combination (δ - -1 / 4) * h - (s - -1 / 4) * h2
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hx
      · linarith

/-- No point of the common past of `top` is after a point on the left and a point on the right. -/
theorem not_common {c : W} (hc : c ∈ topPoint.commonPast)
    (hl : barrier.lt ⊤ (side (-1 / 2) (-1 / 8) (by norm_num)) c)
    (hr : barrier.lt ⊤ (side (-1 / 2) (1 / 8) (by norm_num)) c) : False := by
  obtain ⟨c', hcc', hc'⟩ := hc
  -- `c'` is before `(0, 0)`
  have h0 : (c' : ℝ × ℝ).1 ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have h1 : axis _ hpos ∈ top := by show |(0 : ℝ)| < _; rwa [abs_zero]
    have h2 := (lt_iff.1 (Precausality.mem_Iplus_singleton.1 (hc' h1))).1
    exact lt_irrefl _ h2
  have hc0 : (c : ℝ × ℝ).1 < 0 := (lt_iff.1 hcc').1.trans_le h0
  -- a curve before the time `0` does not cross `x = 0`
  have cross : ∀ {x : ℝ} (hx : x ≠ 0), barrier.lt ⊤ (side (-1 / 2) x hx) c →
      ∃ γ : ℝ → ℝ, γ (-1 / 2) = x ∧ γ (c : ℝ × ℝ).1 = (c : ℝ × ℝ).2 ∧ -1 / 2 ≤ (c : ℝ × ℝ).1 ∧
        ContinuousOn γ (Icc (-1 / 2) (c : ℝ × ℝ).1) ∧ ∀ s ∈ Icc (-1 / 2) (c : ℝ × ℝ).1, γ s ≠ 0 := by
    intro x hx h
    obtain ⟨h1, L, -, γ, h2, h3, h4⟩ := lt_iff.1 h
    refine ⟨γ, h2, h3, le_of_lt h1, h4.lip.continuousOn, fun s hs hs0 => ?_⟩
    exact h4.mem s hs ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hs0⟩
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := cross (by norm_num) hl
  obtain ⟨γ', h1', h2', -, h4', h5'⟩ := cross (by norm_num) hr
  have hneg : (c : ℝ × ℝ).2 < 0 := by
    by_contra hge
    rw [not_lt, ← h2] at hge
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc h3 h4 ⟨by rw [h1]; norm_num, hge⟩
    exact h5 s hs hs0
  have hpos : 0 < (c : ℝ × ℝ).2 := by
    by_contra hle
    rw [not_lt, ← h2'] at hle
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' h3 h4' ⟨hle, by rw [h1']; norm_num⟩
    exact h5' s hs hs0
  exact lt_asymm hneg hpos

/-- **The completion by futures alone has no causality**: on the set of the indecomposable futures of
the plane less a closed timelike segment, no `T1` topology has a causality whose chronological
relation is that of the completion. -/
theorem not_exists_causality : ¬ ∃ (_ : TopologicalSpace (IdealFuture barrier))
    (_ : T1Space (IdealFuture barrier)) (D : Causality (IdealFuture barrier)),
      ∀ F G, D.lt ⊤ F G ↔ IdealFuture.IdealLt F G := by
  rintro ⟨_, _, D, hD⟩
  obtain ⟨c, hc, hl, hr⟩ := IdealFuture.exists_common_of_causality D hD (F := topPoint)
    (side_mem_commonPast (x := -1 / 8) (by norm_num) (by norm_num [abs_of_neg]))
    (side_mem_commonPast (x := 1 / 8) (by norm_num) (by norm_num [abs_of_pos]))
  exact not_common hc hl hr

end Causal.IdealPoints.Barrier

/-! ### Instances -/

namespace Causal.IdealPoints

open Set

/-- Every hypothesis of `Causality.Iplus_injective` holds on the plane. -/
theorem Iplus_injective_plane : Function.Injective fun x : ℝ × ℝ => (staticCausality ℝ).Iplus ⊤ {x} :=
  Causality.Iplus_injective staticCausality.isCausal staticCausality.pushUp
    staticCausality.isClosed_Jplus_top fun x =>
      Causality.Iplus_nonempty_of_mem_Zplus (staticCausality.mem_Zplus x)

/-- Every hypothesis of `Causality.IsIndecomposableFuture.exists_eq_Iplus` holds on the plane. -/
theorem exists_eq_Iplus_plane {F : Set (ℝ × ℝ)} (hF : (staticCausality ℝ).IsIndecomposableFuture F)
    {x : ℝ × ℝ} (hx : F ⊆ (staticCausality ℝ).Jplus ⊤ {x}) :
    ∃ y, (staticCausality ℝ).le ⊤ x y ∧ F = (staticCausality ℝ).Iplus ⊤ {y} :=
  hF.exists_eq_Iplus staticCausality.pushUp staticCausality.globallyHyperbolic.2
    staticCausality.isClosed_Jminus_top hx

/-- An ideal point of the plane: the half-plane `t > x`, a point of the past null infinity. -/
theorem isIndecomposableFuture_halfPlane : (staticCausality ℝ).IsIndecomposableFuture {p : ℝ × ℝ | p.2 < p.1} := by
  have h : ∀ p q : ℝ × ℝ, (staticCausality ℝ).lt ⊤ p q ↔ |p.2 - q.2| < q.1 - p.1 := fun p q => by
    rw [staticCausality.lt_top_iff, Real.dist_eq]
  have key : ∀ p : ℝ × ℝ, p.2 < p.1 → ∀ s : ℝ, 0 < s →
      (staticCausality ℝ).lt ⊤ (p.1 - (p.1 - p.2) / 2 - s, p.2 - s) p := fun p hp s hs => by
    rw [h, abs_lt]; constructor <;> simp only <;> linarith
  refine Causality.isIndecomposableFuture_of_directed (Causality.isFutureSet_iff.2
    ⟨fun p hp q hpq => ?_, fun p hp => ⟨_, ?_, key p hp 1 one_pos⟩⟩) ⟨(1, 0), by simp⟩
    fun p hp q hq => ?_
  · have hp' : p.2 < p.1 := hp
    rw [h, abs_lt] at hpq
    show q.2 < q.1
    linarith [hpq.1]
  · have hp' : p.2 < p.1 := hp
    show p.2 - 1 < p.1 - (p.1 - p.2) / 2 - 1
    linarith
  · -- the points `(-n + ε, -n)`
    have hp' : p.2 < p.1 := hp
    have hq' : q.2 < q.1 := hq
    set ε := min ((p.1 - p.2) / 2) ((q.1 - q.2) / 2) with hε
    have h0 : 0 < ε := lt_min (by linarith) (by linarith)
    have h1 : ε ≤ (p.1 - p.2) / 2 := min_le_left _ _
    have h2 : ε ≤ (q.1 - q.2) / 2 := min_le_right _ _
    set n := |p.2| + |q.2| + 1
    have h3 := abs_nonneg p.2
    have h4 := abs_nonneg q.2
    have h5 := neg_abs_le p.2
    have h6 := neg_abs_le q.2
    refine ⟨(-n + ε, -n), by show -n < -n + ε; linarith, ?_, ?_⟩ <;> rw [h, abs_lt] <;>
      constructor <;> simp only <;> linarith

/-- It is not the future of a point. -/
theorem halfPlane_ne_Iplus (x : ℝ × ℝ) : {p : ℝ × ℝ | p.2 < p.1} ≠ (staticCausality ℝ).Iplus ⊤ {x} := by
  intro h
  have h1 : (x.1 - 1, x.1 - 2) ∈ {p : ℝ × ℝ | p.2 < p.1} := by show x.1 - 2 < x.1 - 1; linarith
  rw [h, Precausality.mem_Iplus_singleton, staticCausality.lt_top_iff] at h1
  have := h1.trans_le' dist_nonneg
  simp only at this
  linarith

/-- **The light-like line has no indecomposable future**, though it is globally hyperbolic and tarentin
(`lightlikeLine_globallyHyperbolic`, `lightlikeLine_tarentin`). -/
theorem lightlikeLine_not_isIndecomposableFuture (F : Set ℝ) :
    ¬ lightlikeLine.IsIndecomposableFuture F := fun h => by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨y, -, hy⟩ := h.isFutureSet.exists_lt hx
  exact lightlikeLine_lt.1 hy

end Causal.IdealPoints
