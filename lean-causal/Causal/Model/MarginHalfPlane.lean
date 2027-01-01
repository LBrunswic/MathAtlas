import Causal.GluingCurves
import Causal.Model.MarginTools
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# A half-plane where a signal goes away from the edge

An example for Part I of `lectures/ett`, with no geometric structure, for the theory with one relation (`Causal.Margin`). No paper label
is certified.

The space is `M = ℝ × [0, +∞[`, with the points `(t, r)`. For an open set `U`, `(t, r) ≤_U (t', r')` if `t ≤ t'` and if there is a map
`ξ : [t, t'] → [0, +∞[`, non-decreasing and `1`-Lipschitz, with `ξ(t) = r`, `ξ(t') = r'`, and its graph in `U`. The relation `≪` is empty. The line
`{r = 0}` behaves as the line of a BTZ particle: before a point of it, there are only points of it.

## What is proved

* `edgePlane`: this is a causality. `edgePlane_le_top_iff`: on the whole space, `p ≤ q` is `0 ≤ r' - r ≤ t' - t`.
* **`edgePlane_causallyOpen`, `edgePlane_tarentin`**, `edgePlane_causallyArcConnected`, `edgePlane_isClosed_le`, `edgePlane_globallyHyperbolic`.
* `edgePlane_Jminus_edge`: the past of `(t, 0)` is `{(s, 0) : s ≤ t}`. Its interior is empty, in every open set
  (`edgePlane_interior_Jminus_edge`).
* **`edgePlane_interiorNeighboursAt_iff`**: the classical condition holds at `(t, r)` if and only if `r > 0`.
* `edgePlane_margin_edge_iff`: `(t, 0) ≺ q` if and only if `r' < t' - t`. So two points of the edge are related by `≺` as soon as one is later
  (`edgePlane_margin_of_edge`), and `≺` is not symmetric under time reversal (`edgePlane_margin_not_dual`).

## Hypothesis checklist

| the example | here |
|---|---|
| `M = ℝ × [0, +∞[` | `ℝ × ℝ≥0` |
| a path with `0 ≤ dr ≤ dt` | a non-decreasing `1`-Lipschitz function of the time |
| `≪` empty | ✓ |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace
open scoped NNReal

/-! ## 1. The causality -/

/-- `ξ` is non-decreasing and `1`-Lipschitz on `[a, b]`. -/
def SlowUp (ξ : ℝ → ℝ≥0) (a b : ℝ) : Prop := ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → ξ s ≤ ξ s' ∧ (ξ s' : ℝ) - ξ s ≤ s' - s

/-- The relation `≤_U`. -/
def EdgeLe (U : Set (ℝ × ℝ≥0)) (p q : ℝ × ℝ≥0) : Prop :=
  p.1 ≤ q.1 ∧ ∃ ξ : ℝ → ℝ≥0, ξ p.1 = p.2 ∧ ξ q.1 = q.2 ∧ SlowUp ξ p.1 q.1 ∧ ∀ s ∈ Icc p.1 q.1, (s, ξ s) ∈ U

section

variable {U V : Set (ℝ × ℝ≥0)} {p q r : ℝ × ℝ≥0}

theorem SlowUp.mono {ξ : ℝ → ℝ≥0} {a b a' b' : ℝ} (h : SlowUp ξ a b) (ha : a ≤ a') (hb : b' ≤ b) : SlowUp ξ a' b' :=
  fun s hs s' hs' => h s ⟨ha.trans hs.1, hs.2.trans hb⟩ s' ⟨ha.trans hs'.1, hs'.2.trans hb⟩

theorem SlowUp.continuousOn {ξ : ℝ → ℝ≥0} {a b : ℝ} (h : SlowUp ξ a b) : ContinuousOn ξ (Icc a b) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs s' hs' => ?_).continuousOn
  rw [NNReal.coe_one, one_mul, NNReal.dist_eq, Real.dist_eq]
  rcases le_total s s' with hle | hle
  · have := h s hs s' hs' hle
    have h1 : (ξ s : ℝ) ≤ ξ s' := this.1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith [this.2]
  · have := h s' hs' s hs hle
    have h1 : (ξ s' : ℝ) ≤ ξ s := this.1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith [this.2]

theorem EdgeLe.refl (h : p ∈ U) : EdgeLe U p p := by
  refine ⟨le_rfl, fun _ => p.2, rfl, rfl, fun s _ s' _ hs => ⟨le_rfl, by simpa using hs⟩, fun s hs => ?_⟩
  obtain rfl : s = p.1 := le_antisymm hs.2 hs.1
  exact h

theorem EdgeLe.mem_left (h : EdgeLe U p q) : p ∈ U := by
  obtain ⟨hle, ξ, h1, -, -, h4⟩ := h
  simpa [h1] using h4 _ ⟨le_rfl, hle⟩

theorem EdgeLe.mem_right (h : EdgeLe U p q) : q ∈ U := by
  obtain ⟨hle, ξ, -, h1, -, h4⟩ := h
  simpa [h1] using h4 _ ⟨hle, le_rfl⟩

theorem EdgeLe.mono (hUV : U ⊆ V) (h : EdgeLe U p q) : EdgeLe V p q := by
  obtain ⟨hle, ξ, h1, h2, h3, h4⟩ := h
  exact ⟨hle, ξ, h1, h2, h3, fun s hs => hUV (h4 s hs)⟩

theorem EdgeLe.trans (h : EdgeLe U p q) (h' : EdgeLe U q r) : EdgeLe U p r := by
  obtain ⟨hle, ξ, h1, h2, h3, h4⟩ := h
  obtain ⟨hle', ζ, k1, k2, k3, k4⟩ := h'
  obtain ⟨χ, e1, e2⟩ : ∃ χ : ℝ → ℝ≥0, (∀ s ≤ q.1, χ s = ξ s) ∧ ∀ s, q.1 ≤ s → χ s = ζ s := by
    refine ⟨fun s => if s ≤ q.1 then ξ s else ζ s, fun s hs => if_pos hs, fun s hs => ?_⟩
    rcases hs.eq_or_lt with rfl | hlt
    · simp only [le_refl, if_true]; rw [h2, k1]
    · exact if_neg (not_le.2 hlt)
  refine ⟨hle.trans hle', χ, by rw [e1 _ hle, h1], by rw [e2 _ hle', k2],
    fun s hs s' hs' hss => ?_, fun s hs => ?_⟩
  · rcases le_total s' q.1 with h5 | h5
    · rw [e1 _ h5, e1 _ (hss.trans h5)]
      exact h3 s ⟨hs.1, hss.trans h5⟩ s' ⟨hs'.1, h5⟩ hss
    · rcases le_total s q.1 with h6 | h6
      · rw [e1 _ h6, e2 _ h5]
        have l1 := h3 s ⟨hs.1, h6⟩ q.1 ⟨hle, le_rfl⟩ h6
        have l2 := k3 q.1 ⟨le_rfl, hle'⟩ s' ⟨h5, hs'.2⟩ h5
        rw [h2] at l1
        rw [k1] at l2
        exact ⟨l1.1.trans l2.1, by linarith [l1.2, l2.2]⟩
      · rw [e2 _ h5, e2 _ h6]
        exact k3 s ⟨h6, hs.2⟩ s' ⟨h5, hs'.2⟩ hss
  · rcases le_total s q.1 with h5 | h5
    · simp only [e1 _ h5]; exact h4 s ⟨hs.1, h5⟩
    · simp only [e2 _ h5]; exact k4 s ⟨h5, hs.2⟩

/-- A relation says `0 ≤ r' - r ≤ t' - t`. -/
theorem EdgeLe.bounds (h : EdgeLe U p q) : p.2 ≤ q.2 ∧ (q.2 : ℝ) - p.2 ≤ q.1 - p.1 := by
  obtain ⟨hle, ξ, h1, h2, h3, -⟩ := h
  have := h3 p.1 ⟨le_rfl, hle⟩ q.1 ⟨hle, le_rfl⟩ hle
  rwa [h1, h2] at this

/-- Conversely, if `0 ≤ r' - r ≤ t' - t` and if the rectangle between `p` and `q` is in `U`, then `p ≤_U q`. -/
theorem EdgeLe.of_bounds (h1 : p.2 ≤ q.2) (h2 : (q.2 : ℝ) - p.2 ≤ q.1 - p.1) (hU : Icc p.1 q.1 ×ˢ Icc p.2 q.2 ⊆ U) : EdgeLe U p q := by
  have h1' : (p.2 : ℝ) ≤ q.2 := h1
  have hpq : p.1 ≤ q.1 := by linarith
  refine ⟨hpq, fun s => min (p.2 + (s - p.1).toNNReal) q.2, by simpa using h1, min_eq_right ?_, fun s hs s' hs' hss => ⟨?_, ?_⟩,
    fun s hs => hU ⟨hs, le_min (by simp) h1, min_le_right _ _⟩⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]; linarith
  · exact min_le_min_right _ (by gcongr)
  · rw [NNReal.coe_min, NNReal.coe_min, NNReal.coe_add, NNReal.coe_add, Real.coe_toNNReal _ (by linarith [hs'.1]),
      Real.coe_toNNReal _ (by linarith [hs.1])]
    rcases min_cases ((p.2 : ℝ) + (s - p.1)) q.2 with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; linarith [min_le_left ((p.2 : ℝ) + (s' - p.1)) q.2]
    · rw [e]; linarith [min_le_right ((p.2 : ℝ) + (s' - p.1)) q.2]

end

/-- The precausality. -/
def edgePrecausality : Precausality (ℝ × ℝ≥0) where
  le U := EdgeLe U
  lt _ _ _ := False
  le_mem_left h := h.mem_left
  le_mem_right h := h.mem_right
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl h := EdgeLe.refl h
  le_trans h h' := h.trans h'
  lt_trans h _ := h
  le_mono h _ _ h' := h'.mono h
  lt_mono _ _ _ h := h

/-- A graph is a causal curve, and a relation is given by a graph. -/
theorem edge_exists_curveOn {W : Opens (ℝ × ℝ≥0)} {p q : ℝ × ℝ≥0} (h : EdgeLe W p q) :
    ∃ c : ℝ → ℝ × ℝ≥0, CurveOn edgePrecausality.le W c 0 1 ∧ c 0 = p ∧ c 1 = q := by
  have h' := h
  obtain ⟨hle, ξ, h1, h2, h3, h4⟩ := h
  rcases hle.eq_or_lt with e | hlt
  · have hb := h'.bounds
    have : p = q := Prod.ext e (le_antisymm hb.1 (by
      have : (q.2 : ℝ) ≤ p.2 := by linarith [hb.2]
      exact this))
    subst this
    exact CurveOn.exists_const (fun _ h => edgePrecausality.le_refl h) h'.mem_left
  · have hc : CurveOn edgePrecausality.le W (fun s => (s, ξ s)) p.1 q.1 := by
      refine ⟨h4, fun t ht N _ htN => ?_⟩
      have hcont : ContinuousWithinAt (fun s => (s, ξ s)) (Icc p.1 q.1) t := continuousWithinAt_id.prodMk (h3.continuousOn t ht)
      obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhdsWithin_iff.1 (hcont (N.isOpen.mem_nhds htN))
      refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' k1 k2 k3 => ⟨k2.le, ξ, rfl, rfl, h3.mono hs.1 hs'.2, fun x hx =>
        hδN ⟨?_, hs.1.trans hx.1, hx.2.trans hs'.2⟩⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    obtain ⟨c, hc, e0, e1⟩ := hc.exists_unit hlt
    exact ⟨c, hc, e0.trans (Prod.ext rfl h1), e1.trans (Prod.ext rfl h2)⟩

/-- **The half-plane where a signal goes away from the edge**, a causality with an empty `≪`. -/
def edgePlane : Causality (ℝ × ℝ≥0) where
  toPrecausality := edgePrecausality
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues := edgePrecausality.glues_of_curves (fun _ _ _ h => edge_exists_curveOn h) fun _ _ _ h => h.elim

variable {U : Opens (ℝ × ℝ≥0)} {p q x : ℝ × ℝ≥0}

theorem edgePlane_le_iff : edgePlane.le U p q ↔ EdgeLe U p q := Iff.rfl

/-- **On the whole space, `p ≤ q` is `0 ≤ r' - r ≤ t' - t`.** -/
theorem edgePlane_le_top_iff : edgePlane.le ⊤ p q ↔ p.2 ≤ q.2 ∧ (q.2 : ℝ) - p.2 ≤ q.1 - p.1 :=
  ⟨fun h => EdgeLe.bounds h, fun h => EdgeLe.of_bounds h.1 h.2 fun _ _ => trivial⟩

theorem edgePlane_causallyArcConnected : edgePlane.CausallyArcConnected := by
  intro U _ p q
  refine ⟨⟨fun h => edge_exists_curveOn h, ?_⟩, ⟨fun h => h.elim, ?_⟩⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.le_of_le le_rfl zero_le_one le_rfl
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.lt_of_lt le_rfl zero_lt_one le_rfl

/-- `≤` is closed. -/
theorem edgePlane_isClosed_le : IsClosed {z : (ℝ × ℝ≥0) × (ℝ × ℝ≥0) | edgePlane.le ⊤ z.1 z.2} := by
  simp only [edgePlane_le_top_iff, setOf_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

theorem edgePlane_isCausal : edgePlane.IsCausal := by
  intro p q h h'
  rw [edgePlane_le_top_iff] at h h'
  have e : p.2 = q.2 := le_antisymm h.1 h'.1
  rw [e] at h h'
  exact Prod.ext (le_antisymm (by linarith [h.2]) (by linarith [h'.2])) e

theorem edgePlane_globallyHyperbolic : edgePlane.GloballyHyperbolic := by
  refine ⟨edgePlane_isCausal, fun p q => ?_⟩
  refine ((isCompact_Icc (a := p.1) (b := q.1)).prod (isCompact_Icc (a := p.2) (b := q.2))).of_isClosed_subset ?_ fun z hz => ?_
  · have : edgePlane.diamond ⊤ p q = {z | edgePlane.le ⊤ p z} ∩ {z | edgePlane.le ⊤ z q} := by
      ext z; exact Causality.mem_diamond
    rw [this]
    exact (edgePlane_isClosed_le.preimage (f := fun z => (p, z)) (by fun_prop)).inter
      (edgePlane_isClosed_le.preimage (f := fun z => (z, q)) (by fun_prop))
  · obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hz
    rw [edgePlane_le_top_iff] at h1 h2
    have k1 : (p.2 : ℝ) ≤ z.2 := h1.1
    have k2 : (z.2 : ℝ) ≤ q.2 := h2.1
    exact ⟨⟨by linarith [h1.2], by linarith [h2.2]⟩, h1.1, h2.1⟩

/-! ## 2. Causally open -/

/-- The motion by `v = (s, ρ)`, stopped by the edge: `(t, r) ↦ (t + s, max(r + ρ, 0))`. -/
noncomputable def edgeMove (v : ℝ × ℝ) (p : ℝ × ℝ≥0) : ℝ × ℝ≥0 := (p.1 + v.1, (p.2 + v.2).toNNReal)

theorem continuous_edgeMove : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ≥0) => edgeMove z.1 z.2 := by
  unfold edgeMove
  refine Continuous.prodMk (by fun_prop) ?_
  exact continuous_real_toNNReal.comp (by fun_prop)

@[simp] theorem edgeMove_zero (p : ℝ × ℝ≥0) : edgeMove 0 p = p := by simp [edgeMove]

/-- **A relation can be moved by a small vector, along the edge if necessary.** -/
theorem EdgeLe.eventually_move (h : EdgeLe U p q) : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), EdgeLe U (edgeMove v p) (edgeMove v q) := by
  obtain ⟨hle, ξ, h1, h2, h3, h4⟩ := h
  have hK : IsCompact (Icc p.1 q.1) := isCompact_Icc
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ k ∈ (fun s => (s, ξ s)) '' Icc p.1 q.1, edgeMove v k ∈ U := by
    refine (hK.image_of_continuousOn (continuousOn_id.prodMk h3.continuousOn)).eventually_forall_of_forall_eventually ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (continuous_edgeMove.continuousAt (x := ((0 : ℝ × ℝ), (s, ξ s)))).eventually
      (U.isOpen.mem_nhds (show edgeMove 0 (s, ξ s) ∈ U by rw [edgeMove_zero]; exact h4 s hs))
  filter_upwards [hev] with v hv
  refine ⟨by simpa [edgeMove] using hle, fun s => (ξ (s - v.1) + v.2).toNNReal, by simp [edgeMove, h1], by simp [edgeMove, h2],
    fun s hs s' hs' hss => ?_, fun s hs => ?_⟩
  · have hm : ∀ s ∈ Icc (edgeMove v p).1 (edgeMove v q).1, s - v.1 ∈ Icc p.1 q.1 := fun s hs =>
      ⟨by have := hs.1; simp only [edgeMove] at this; linarith, by have := hs.2; simp only [edgeMove] at this; linarith⟩
    have := h3 _ (hm s hs) _ (hm s' hs') (by linarith)
    have k1 : (ξ (s - v.1) : ℝ) ≤ ξ (s' - v.1) := this.1
    refine ⟨Real.toNNReal_le_toNNReal (by linarith), ?_⟩
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    have h5 := this.2
    rcases max_cases ((ξ (s' - v.1) : ℝ) + v.2) 0 with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; linarith [le_max_left ((ξ (s - v.1) : ℝ) + v.2) 0]
    · rw [e]; linarith [le_max_right ((ξ (s - v.1) : ℝ) + v.2) 0]
  · have hs' : s - v.1 ∈ Icc p.1 q.1 :=
      ⟨by have := hs.1; simp only [edgeMove] at this; linarith, by have := hs.2; simp only [edgeMove] at this; linarith⟩
    simpa [edgeMove] using hv _ ⟨_, hs', rfl⟩

/-- **The half-plane is causally open.** -/
theorem edgePlane_causallyOpen : edgePlane.CausallyOpen := by
  have hc : ∀ y : ℝ × ℝ≥0, Tendsto (fun z : ℝ × ℝ≥0 => ((z.1 - y.1, (z.2 : ℝ) - y.2) : ℝ × ℝ)) (𝓝 y) (𝓝 0) := fun y => by
    have : Continuous fun z : ℝ × ℝ≥0 => ((z.1 - y.1, (z.2 : ℝ) - y.2) : ℝ × ℝ) := by fun_prop
    have := this.tendsto y
    rwa [sub_self, sub_self] at this
  have he : ∀ y z : ℝ × ℝ≥0, edgeMove (z.1 - y.1, (z.2 : ℝ) - y.2) y = z := fun y z => by simp [edgeMove]
  have hm : ∀ (V : Opens (ℝ × ℝ≥0)) (a : ℝ × ℝ≥0), a ∈ V → ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), edgeMove v a ∈ V := fun V a ha => by
    have hc : Continuous fun v : ℝ × ℝ => edgeMove v a := continuous_edgeMove.comp (continuous_id.prodMk continuous_const)
    exact hc.continuousAt.eventually (V.isOpen.mem_nhds (by simpa using ha))
  refine ⟨fun U V _ => isOpen_iff_mem_nhds.2 ?_, fun U V _ => isOpen_iff_mem_nhds.2 ?_⟩
  · rintro y ⟨x, hx, hxy⟩
    filter_upwards [(hc y).eventually ((EdgeLe.eventually_move hxy).and (hm V x hx))] with z hz
    exact ⟨_, hz.2, by simpa [he, edgePlane_le_iff] using hz.1⟩
  · rintro y ⟨x, hx, hyx⟩
    filter_upwards [(hc y).eventually ((EdgeLe.eventually_move hyx).and (hm V x hx))] with z hz
    exact ⟨_, hz.2, by simpa [he, edgePlane_le_iff] using hz.1⟩

/-! ## 3. Around an event -/

/-- In each open set around `x = (t, r)`, there is `ε > 0` such that the box of half side `ε` is in it. -/
private theorem exists_box (hx : x ∈ U) : ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ × ℝ≥0, |z.1 - x.1| ≤ ε → |(z.2 : ℝ) - x.2| ≤ ε → z ∈ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 U.isOpen x hx
  refine ⟨ε / 2, half_pos hε, fun z h1 h2 => hb ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, NNReal.dist_eq]
  exact max_lt (by linarith) (by linarith)

/-- The interval between `p = (t - ε, max(r - ε/2, 0))` and `q = (t + ε, r + ε/2)` is a neighbourhood of `(t, r)`, in each open set which
contains the box. -/
private theorem nhds_of_box {ε : ℝ} (hε : 0 < ε) (hb : ∀ z : ℝ × ℝ≥0, |z.1 - x.1| ≤ ε → |(z.2 : ℝ) - x.2| ≤ ε → z ∈ U) :
    (∀ᶠ z in 𝓝 x, EdgeLe U (x.1 - ε, ((x.2 : ℝ) - ε / 2).toNNReal) z) ∧
      ∀ᶠ z in 𝓝 x, EdgeLe U z (x.1 + ε, x.2 + (ε / 2).toNNReal) := by
  have h1 : ∀ᶠ z : ℝ × ℝ≥0 in 𝓝 x, |z.1 - x.1| < ε / 4 ∧ |(z.2 : ℝ) - x.2| < ε / 4 := by
    have c1 : Continuous fun z : ℝ × ℝ≥0 => |z.1 - x.1| := by fun_prop
    have c2 : Continuous fun z : ℝ × ℝ≥0 => |(z.2 : ℝ) - x.2| := by fun_prop
    exact (c1.continuousAt.eventually (gt_mem_nhds (by simpa using by linarith))).and
      (c2.continuousAt.eventually (gt_mem_nhds (by simpa using by linarith)))
  have e : ((ε / 2).toNNReal : ℝ) = ε / 2 := Real.coe_toNNReal _ (by linarith)
  have hm : ((((x.2 : ℝ) - ε / 2).toNNReal : ℝ≥0) : ℝ) = max ((x.2 : ℝ) - ε / 2) 0 := Real.coe_toNNReal' _
  have hm1 : (x.2 : ℝ) - ε / 2 ≤ max ((x.2 : ℝ) - ε / 2) 0 := le_max_left _ _
  constructor
  · filter_upwards [h1] with z ⟨k1, k2⟩
    rw [abs_lt] at k1 k2
    refine EdgeLe.of_bounds (by rw [← NNReal.coe_le_coe, hm]; exact max_le (by linarith) z.2.2) (by rw [hm]; dsimp only; linarith) ?_
    rintro w ⟨⟨l1, l2⟩, l3, l4⟩
    have l3' : (((x.2 : ℝ) - ε / 2).toNNReal : ℝ) ≤ w.2 := l3
    have l4' : (w.2 : ℝ) ≤ z.2 := l4
    rw [hm] at l3'
    dsimp only at l1
    exact hb w (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  · filter_upwards [h1] with z ⟨k1, k2⟩
    rw [abs_lt] at k1 k2
    refine EdgeLe.of_bounds (by rw [← NNReal.coe_le_coe, NNReal.coe_add, e]; linarith) (by rw [NNReal.coe_add, e]; dsimp only; linarith) ?_
    rintro w ⟨⟨l1, l2⟩, l3, l4⟩
    have l3' : (z.2 : ℝ) ≤ w.2 := l3
    have l4' : (w.2 : ℝ) ≤ ((x.2 + (ε / 2).toNNReal : ℝ≥0) : ℝ) := l4
    rw [NNReal.coe_add, e] at l4'
    dsimp only at l2
    exact hb w (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- **The half-plane is tarentin**, also at the edge. -/
theorem edgePlane_tarentin : edgePlane.Tarentin := by
  intro x N hN
  obtain ⟨O, hO, hOo, hx⟩ := mem_nhds_iff.1 hN
  obtain ⟨ε, hε, hb⟩ := exists_box (U := ⟨O, hOo⟩) hx
  obtain ⟨h1, h2⟩ := nhds_of_box (U := ⟨O, hOo⟩) hε hb
  refine ⟨_, hO (EdgeLe.mem_left h1.self_of_nhds), _, hO (EdgeLe.mem_right h2.self_of_nhds), mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [h1, h2] with z k1 k2
  exact Causality.mem_diamond.2 ⟨k1.mono fun _ _ => trivial, k2.mono fun _ _ => trivial⟩

/-- **The past of a point of the edge**: the earlier points of the edge. -/
theorem edgePlane_Jminus_edge (t : ℝ) : edgePlane.Jminus ⊤ {(t, 0)} = {z | z.1 ≤ t ∧ z.2 = 0} := by
  ext z
  rw [Precausality.mem_Jminus_singleton, edgePlane_le_top_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have e : z.2 = 0 := le_antisymm h1 zero_le
    rw [e] at h2
    exact ⟨by simpa using h2, e⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2.le, by simpa [h2] using h1⟩

/-- **The past of a point of the edge has an empty interior**, in every open set. -/
theorem edgePlane_interior_Jminus_edge (t : ℝ) (U : Opens (ℝ × ℝ≥0)) : interior (edgePlane.Jminus U {(t, 0)}) = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have hsub : edgePlane.Jminus U {(t, 0)} ⊆ {z | z.2 = 0} := fun w hw => by
    have : w ∈ edgePlane.Jminus ⊤ {(t, 0)} := Precausality.Jminus_mono_opens le_top hw
    rw [edgePlane_Jminus_edge] at this
    exact this.2
  have h1 := interior_mono hsub hz
  have hc : Continuous fun s : ℝ≥0 => ((z.1, z.2 + s) : ℝ × ℝ≥0) := by fun_prop
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ((z.1, z.2 + s) : ℝ × ℝ≥0) ∈ {z : ℝ × ℝ≥0 | z.2 = 0} :=
    (hc.continuousAt.eventually (mem_interior_iff_mem_nhds.1 (show ((z.1, z.2 + 0) : ℝ × ℝ≥0) ∈ _ by rw [add_zero]; exact h1))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := (h2.and self_mem_nhdsWithin).exists
  have hs : z.2 + s = 0 := hs
  exact (ne_of_gt (show (0 : ℝ≥0) < s from hs0)) (add_eq_zero.1 hs).2

/-- **The classical condition holds at `(t, r)` if and only if `r > 0`.** -/
theorem edgePlane_interiorNeighboursAt_iff : edgePlane.InteriorNeighboursAt x ↔ 0 < x.2 := by
  constructor
  · intro h
    by_contra h0
    have e : x = (x.1, 0) := Prod.ext rfl (le_antisymm (not_lt.1 h0) zero_le)
    have := (h ⊤ trivial).1
    rw [e, edgePlane_interior_Jminus_edge] at this
    exact not_nonempty_empty this
  · intro h U hx
    obtain ⟨ε, hε, hb⟩ := exists_box hx
    have hr : (0 : ℝ) < x.2 := h
    -- a small point before, with `r` smaller
    set δ := min ε x.2 with hδ
    have hδ0 : 0 < δ := lt_min hε hr
    have key : ∀ k : ℝ, k = 1 ∨ k = -1 →
        ∀ᶠ z in 𝓝 ((x.1 + k * (δ / 2), (x.2 + k * (δ / 4)).toNNReal) : ℝ × ℝ≥0), |z.1 - (x.1 + k * (δ / 2))| < δ / 8 ∧
          |(z.2 : ℝ) - (x.2 + k * (δ / 4))| < δ / 8 := fun k hk => by
      have hpos : 0 ≤ (x.2 : ℝ) + k * (δ / 4) := by
        have : δ ≤ x.2 := min_le_right _ _
        rcases hk with rfl | rfl <;> linarith
      have c1 : Continuous fun z : ℝ × ℝ≥0 => |z.1 - (x.1 + k * (δ / 2))| := by fun_prop
      have c2 : Continuous fun z : ℝ × ℝ≥0 => |(z.2 : ℝ) - (x.2 + k * (δ / 4))| := by fun_prop
      exact (c1.continuousAt.eventually (gt_mem_nhds (by simpa using by linarith))).and
        (c2.continuousAt.eventually (gt_mem_nhds (by simp only [Real.coe_toNNReal _ hpos]; simpa using by linarith)))
    have hδε : δ ≤ ε := min_le_left _ _
    refine ⟨⟨(x.1 + -1 * (δ / 2), ((x.2 : ℝ) + -1 * (δ / 4)).toNNReal), mem_interior_iff_mem_nhds.2 ?_⟩,
      (x.1 + 1 * (δ / 2), ((x.2 : ℝ) + 1 * (δ / 4)).toNNReal), mem_interior_iff_mem_nhds.2 ?_⟩
    · filter_upwards [key (-1) (Or.inr rfl)] with z ⟨k1, k2⟩
      rw [abs_lt] at k1 k2
      refine Precausality.mem_Jminus_singleton.2 (EdgeLe.of_bounds (by rw [← NNReal.coe_le_coe]; linarith) (by linarith) ?_)
      rintro w ⟨⟨l1, l2⟩, l3, l4⟩
      have l3' : (z.2 : ℝ) ≤ w.2 := l3
      have l4' : (w.2 : ℝ) ≤ x.2 := l4
      exact hb w (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    · filter_upwards [key 1 (Or.inl rfl)] with z ⟨k1, k2⟩
      rw [abs_lt] at k1 k2
      refine Precausality.mem_Jplus_singleton.2 (EdgeLe.of_bounds (by rw [← NNReal.coe_le_coe]; linarith) (by linarith) ?_)
      rintro w ⟨⟨l1, l2⟩, l3, l4⟩
      have l3' : (x.2 : ℝ) ≤ w.2 := l3
      have l4' : (w.2 : ℝ) ≤ z.2 := l4
      exact hb w (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The half-plane is not in the classical case. -/
theorem edgePlane_not_interiorNeighbours : ¬ edgePlane.InteriorNeighbours := fun h =>
  lt_irrefl (0 : ℝ≥0) (edgePlane_interiorNeighboursAt_iff.1 (Causality.interiorNeighbours_iff.1 h (0, 0)))

/-- **After a point of the edge, with a margin**: `r' < t' - t`. -/
theorem edgePlane_margin_edge_iff {t : ℝ} : edgePlane.Margin ⊤ (t, 0) q ↔ (q.2 : ℝ) < q.1 - t := by
  have hJ : edgePlane.Jplus ⊤ {(t, 0)} = {z | (z.2 : ℝ) ≤ z.1 - t} := by
    ext z
    rw [Precausality.mem_Jplus_singleton, edgePlane_le_top_iff]
    simp
  rw [Causality.Margin, hJ]
  constructor
  · intro h
    have hc : Continuous fun s : ℝ => ((q.1 - s, q.2) : ℝ × ℝ≥0) := by fun_prop
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((q.1 - s, q.2) : ℝ × ℝ≥0) ∈ {z : ℝ × ℝ≥0 | (z.2 : ℝ) ≤ z.1 - t} :=
      (hc.continuousAt.eventually (mem_interior_iff_mem_nhds.1 (show ((q.1 - 0, q.2) : ℝ × ℝ≥0) ∈ _ by rw [sub_zero]; exact h))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := (h2.and self_mem_nhdsWithin).exists
    have hs : (q.2 : ℝ) ≤ q.1 - s - t := hs
    have hs0 : 0 < s := hs0
    linarith
  · intro h
    exact interior_maximal (t := {z : ℝ × ℝ≥0 | (z.2 : ℝ) < z.1 - t}) (fun z (hz : (z.2 : ℝ) < z.1 - t) => hz.le)
      (isOpen_lt (by fun_prop) (by fun_prop)) h

/-- **The interior of the future of a point of the edge contains the later points of the edge.** -/
theorem edgePlane_margin_of_edge {t t' : ℝ} : edgePlane.Margin ⊤ (t, 0) (t', 0) ↔ t < t' := by
  rw [edgePlane_margin_edge_iff]; simp

/-- **`≺` is not symmetric under time reversal**: `(0, 0) ≺ (1, 0)`, and not `(1, 0) ≺ (0, 0)` for the opposite causality. -/
theorem edgePlane_margin_not_dual : edgePlane.Margin ⊤ (0, 0) (1, 0) ∧ ¬ edgePlane.dual.Margin ⊤ (1, 0) (0, 0) := by
  refine ⟨edgePlane_margin_of_edge.2 one_pos, fun h => ?_⟩
  have h : ((0 : ℝ), (0 : ℝ≥0)) ∈ interior (edgePlane.Jminus ⊤ {((1 : ℝ), (0 : ℝ≥0))}) := h
  rw [edgePlane_interior_Jminus_edge] at h
  exact h

end Causal
