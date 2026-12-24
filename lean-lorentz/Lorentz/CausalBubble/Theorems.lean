import Lorentz.CausalBubble.Relations
import Causal.BubbleK
import Causal.LinesReachable
import Causal.Remarks.BTZPoints

/-!
# The causal bubbles of the metric of Example 1.11, and `K^±`

Programme target `T-loc-c0-causal-bubble`. The statements are listed in `Lorentz.CausalBubble`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Relation
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz.CausalBubble

variable {a : ℝ} {U : Opens (ℝ × ℝ)} {p q : ℝ × ℝ}

/-! ### The bubble -/

/-- The **bubble** of `p`: the points above the axis and strictly below the level of `p`. -/
def bubble (a : ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ wave a q < wave a p}

/-- `slide` is strictly increasing on `u ≥ 0`. -/
theorem slide_lt_slide (ha1 : a < 1) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) : slide a u < slide a v := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [slide_zero]; exact slide_pos ha1 huv
  · rw [slide_of_pos hu, slide_of_pos (hu.trans huv)]
    exact div_lt_div_of_pos_right (Real.rpow_lt_rpow hu.le huv (by linarith)) (by linarith)

theorem slide_lt_iff (ha : 0 < a) (ha1 : a < 1) {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    slide a u < x ↔ u < ((1 - a) * x) ^ (1 / (1 - a)) := by
  have h0 : 0 ≤ climb a x := by
    rcases hx.eq_or_lt with rfl | hx
    · rw [climb_zero]
    · exact (climb_pos ha1 hx).le
  rw [← climb_of_nonneg ha ha1 hx]
  constructor
  · intro h
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with h1 | h1
    · rw [← h1, slide_climb ha ha1] at h; exact lt_irrefl _ h
    · have := slide_lt_slide ha1 h0 h1
      rw [slide_climb ha ha1] at this; exact lt_asymm h this
  · intro h
    have := slide_lt_slide ha1 hu h
    rwa [slide_climb ha ha1] at this

/-- **At the origin it is the bubble of the source**: the region between the axis and the first
bifurcating curve, `{x > 0, 0 < u < ((1 - a) x)^{1/(1-a)}}`. -/
theorem bubble_zero (ha : 0 < a) (ha1 : a < 1) :
    bubble a 0 = {q | 0 < q.2 ∧ 0 < q.1 ∧ q.1 < ((1 - a) * q.2) ^ (1 / (1 - a))} := by
  ext q
  simp only [bubble, wave, mem_setOf_eq, Prod.fst_zero, Prod.snd_zero, slide_zero, sub_zero, sub_neg]
  constructor
  · rintro ⟨h, h1⟩
    have hx := (slide_pos ha1 h).trans h1
    exact ⟨hx, h, (slide_lt_iff ha ha1 h.le hx.le).1 h1⟩
  · rintro ⟨hx, h, h1⟩
    exact ⟨h, (slide_lt_iff ha ha1 h.le hx.le).2 h1⟩

theorem isOpen_bubble (ha1 : a < 1) (p : ℝ × ℝ) : IsOpen (bubble a p) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (continuous_wave ha1) continuous_const)

theorem bubble_nonempty (a : ℝ) (p : ℝ × ℝ) : (bubble a p).Nonempty :=
  ⟨(1, slide a 1 - wave a p + 1), one_pos, by simp only [wave]; linarith⟩

/-- **Every point of the bubble is reached by a causal curve**, from `p` on or below the axis: along the
null curve of `p` to the axis, along the axis, then along a bifurcating curve. -/
theorem le_of_mem_bubble (ha : 0 < a) (ha1 : a < 1) (hp : p.1 ≤ 0) (hq : q ∈ bubble a p) :
    (holderTime ha).causality.le ⊤ p q := by
  have h1 : p.2 ≤ -wave a p := by
    have : slide a p.1 ≤ 0 := by
      rcases hp.eq_or_lt with h | h
      · rw [h, slide_zero]
      · exact (slide_neg_of_neg ha1 h).le
    simp only [wave]; linarith
  have h2 : -wave a q ≤ q.2 := by
    have := slide_pos ha1 hq.1
    simp only [wave]; linarith
  have h3 := le_climb (U := ⊤) ha ha1 (-wave a p) h1 fun _ _ ↦ trivial
  have h4 := le_axis (U := ⊤) ha (neg_le_neg hq.2.le) fun _ _ ↦ trivial
  have h5 := le_climb (U := ⊤) ha ha1 (-wave a q) h2 fun _ _ ↦ trivial
  rw [climb_wave ha1, sub_self, climb_zero] at h3 h5
  exact (holderTime ha).causality.le_trans h3 ((holderTime ha).causality.le_trans h4 h5)

/-- **The causal bubble of Example 1.11**, at every point on or below the axis: `bubble a p` is a
non-empty open subset of `J⁺(p)` disjoint from `I⁺(p)`. -/
theorem isCausalBubble (ha : 0 < a) (ha1 : a < 1) (hp : p.1 ≤ 0) :
    (holderTime ha).causality.IsCausalBubble ⊤ {p} (bubble a p) := by
  refine ⟨isOpen_bubble ha1 p, bubble_nonempty a p, fun q hq ↦ ?_, disjoint_left.2 fun q hq hI ↦ ?_⟩
  · simpa using le_of_mem_bubble ha ha1 hp hq
  · have h : (holderTime ha).causality.lt ⊤ p q := by simpa using hI
    exact lt_asymm (wave_lt_of_lt ha ha1 h) hq.2

/-- The bubble misses the closure of `I⁺(p)` too. -/
theorem disjoint_bubble_closure (ha : 0 < a) (ha1 : a < 1) (hp : p.1 ≤ 0) :
    Disjoint (bubble a p) (closure ((holderTime ha).causality.Iplus ⊤ {p})) :=
  (isCausalBubble ha ha1 hp).2.2.2.closure_right (isOpen_bubble ha1 p)

theorem exists_below {B : Set (ℝ × ℝ)} (hB : IsOpen B) (hq : q ∈ B) {m : ℝ} (hm : m < q.1) :
    ∃ s, m < s ∧ s < q.1 ∧ (s, q.2) ∈ B := by
  have hc : ContinuousAt (fun s : ℝ ↦ (s, q.2)) q.1 := by fun_prop
  have h1 : ∀ᶠ s in 𝓝[<] q.1, (s, q.2) ∈ B :=
    nhdsWithin_le_nhds (hc.preimage_mem_nhds (hB.mem_nhds hq))
  obtain ⟨s, hs, hs'⟩ := (h1.and (Ioo_mem_nhdsLT hm)).exists
  exact ⟨s, hs'.1, hs'.2, hs⟩

/-- **`J⁺(p)` has a causal bubble if and only if `p` is on or below the axis.** -/
theorem exists_isCausalBubble_iff (ha : 0 < a) (ha1 : a < 1) :
    (∃ B, (holderTime ha).causality.IsCausalBubble ⊤ {p} B) ↔ p.1 ≤ 0 := by
  refine ⟨fun ⟨B, hB, ⟨q, hq⟩, hBJ, hBI⟩ ↦ not_lt.1 fun hp ↦ ?_, fun hp ↦ ⟨_, isCausalBubble ha ha1 hp⟩⟩
  have hJ : ∀ {z}, z ∈ B → (holderTime ha).causality.le ⊤ p z := fun hz ↦ by simpa using hBJ hz
  have hq0 : 0 < q.1 := (sign_of_le ha (hJ hq)).2 hp
  -- a point of `B` just below `q`
  obtain ⟨s, hs0, hsq, hsB⟩ := exists_below hB hq hq0
  have h1 := le_upper_of_le ha hp (hJ hsB)
  have h2 : (holderTime ha).causality.lt upper (s, q.2) (q.1, q.2) :=
    lt_vertical ha hsq fun t ht ↦ (hs0.trans_le ht.1 : 0 < t)
  exact disjoint_left.1 hBI hq
    (by simpa using (holderTime ha).causality.lt_mono le_top ((pushUpOn_upper ha upper le_rfl).2 h1 h2))

/-- **Below exponent 1 the spacetime is not causally plain**; and from exponent 1 on, where the metric is
locally Lipschitz, it is (`Lorentz.TimeOrientation.causality_causallyPlain`). -/
theorem causallyPlain_iff (ha : 0 < a) : (holderTime ha).causality.CausallyPlain ↔ 1 ≤ a := by
  refine ⟨fun h ↦ not_lt.1 fun ha1 ↦ ?_, fun h ↦
    (holderTime ha).causality_causallyPlain (holderMetric_isLocallyLipschitz h)⟩
  exact (isCausalBubble ha ha1 (p := 0) le_rfl).not_causallyPlain h

/-- The same threshold for push-up. -/
theorem pushUp_iff (ha : 0 < a) : (holderTime ha).causality.PushUp ↔ 1 ≤ a :=
  ⟨fun h ↦ (causallyPlain_iff ha).1
      (h.causallyPlain_of_chronalNeighbours (holderTime ha).causality_chronalNeighbours),
    fun h ↦ (holderTime ha).causality_pushUp (holderMetric_isLocallyLipschitz h)⟩

/-- **Push-up fails at the origin**: `0 ≤ q ≪ r` and not `0 ≪ r`, for two points `q`, `r` of the bubble. -/
theorem pushUp_fails (ha : 0 < a) (ha1 : a < 1) : ∃ q r : ℝ × ℝ, (holderTime ha).causality.le ⊤ 0 q ∧
    (holderTime ha).causality.lt ⊤ q r ∧ ¬ (holderTime ha).causality.lt ⊤ 0 r := by
  obtain ⟨hB, ⟨r, hr⟩, hBJ, hBI⟩ := isCausalBubble ha ha1 (p := 0) le_rfl
  obtain ⟨s, -, hsr, hsB⟩ := exists_below hB hr (sub_one_lt r.1)
  refine ⟨(s, r.2), r, by simpa using hBJ hsB, lt_vertical ha hsr fun _ _ ↦ trivial, fun h ↦ ?_⟩
  exact disjoint_left.1 hBI hr (by simpa using h)

/-! ### The cones of the origin on the right -/

/-- From a point on or above the axis, every point to the right and strictly above the level of `p`
is in `I⁺(p)`. -/
theorem lt_of_wave_lt (ha : 0 < a) (ha1 : a < 1) (hp : 0 ≤ p.1) (hx : p.2 ≤ q.2)
    (h : wave a p < wave a q) : (holderTime ha).causality.lt ⊤ p q := by
  have h1 := le_climb (U := ⊤) ha ha1 (-wave a q) hx fun _ _ ↦ trivial
  rw [climb_wave ha1] at h1
  refine lt_of_vertical_of_le ha hp ?_ h1
  have h2 : slide a p.1 < p.2 - -wave a q := by
    have : wave a p = slide a p.1 - p.2 := rfl
    linarith
  have h3 : 0 ≤ p.2 - -wave a q := by
    refine le_trans ?_ h2.le
    rcases hp.eq_or_lt with h | h
    · rw [← h, slide_zero]
    · exact (slide_pos ha1 h).le
  rw [climb_of_nonneg ha ha1 h3]
  exact (slide_lt_iff ha ha1 hp h3).1 h2

/-- **(1.22), `f₊ = u₀`**: for `x ≥ 0`, `I⁺(0)` is the open region above the first bifurcating curve. -/
theorem mem_Iplus_zero_iff (ha : 0 < a) (ha1 : a < 1) (hx : 0 ≤ q.2) :
    q ∈ (holderTime ha).causality.Iplus ⊤ {0} ↔ ((1 - a) * q.2) ^ (1 / (1 - a)) < q.1 := by
  have hs : ((1 - a) * q.2) ^ (1 / (1 - a)) = climb a q.2 := (climb_of_nonneg ha ha1 hx).symm
  have h0 : 0 ≤ climb a q.2 := by
    rw [← hs]; exact Real.rpow_nonneg (mul_nonneg (by linarith) hx) _
  rw [hs, show q ∈ (holderTime ha).causality.Iplus ⊤ {0} ↔ (holderTime ha).causality.lt ⊤ 0 q by simp]
  have hw : wave a 0 = 0 := by simp [wave]
  constructor
  · intro h
    have h1 := wave_lt_of_lt ha ha1 h
    have h2 : 0 ≤ q.1 := (sign_of_le ha ((holderTime ha).causality.le_of_lt h)).1 le_rfl
    by_contra hc
    have h3 : slide a q.1 ≤ slide a (climb a q.2) := by
      rcases (not_lt.1 hc).eq_or_lt with h | h
      · rw [h]
      · exact (slide_lt_slide ha1 h2 h).le
    rw [slide_climb ha ha1] at h3
    rw [hw, wave] at h1
    linarith
  · intro h
    refine lt_of_wave_lt ha ha1 le_rfl hx ?_
    have := slide_lt_slide ha1 h0 h
    rw [slide_climb ha ha1] at this
    rw [hw, wave]; linarith

/-- **(1.22), `f₋ = 0`**: for `x ≥ 0`, `J⁺(0)` is the closed quadrant. -/
theorem mem_Jplus_zero_iff (ha : 0 < a) (ha1 : a < 1) (hx : 0 ≤ q.2) :
    q ∈ (holderTime ha).causality.Jplus ⊤ {0} ↔ 0 ≤ q.1 := by
  rw [show q ∈ (holderTime ha).causality.Jplus ⊤ {0} ↔ (holderTime ha).causality.le ⊤ 0 q by simp]
  refine ⟨fun h ↦ (sign_of_le ha h).1 le_rfl, fun h ↦ ?_⟩
  have hw : wave a 0 = 0 := by simp [wave]
  rcases h.eq_or_lt with h | h
  · rw [show q = (0, q.2) from Prod.ext h.symm rfl]
    exact le_axis (U := ⊤) ha hx fun _ _ ↦ trivial
  rcases lt_trichotomy (wave a q) 0 with h1 | h1 | h1
  · exact le_of_mem_bubble ha ha1 le_rfl ⟨h, by rwa [hw]⟩
  · have := le_climb (U := ⊤) ha ha1 (-wave a q) hx fun _ _ ↦ trivial
    rw [climb_wave ha1, h1, neg_zero, sub_zero, climb_zero] at this
    exact this
  · exact (holderTime ha).causality.le_of_lt (lt_of_wave_lt ha ha1 le_rfl hx (by rwa [hw]))

/-! ### `K⁺` -/

/-- `≪` is open in `M × M`, for every continuous metric. -/
theorem _root_.Lorentz.TimeOrientation.isOpen_setOf_prod_lt {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}
    (τ : TimeOrientation g) : IsOpen {z : M × M | τ.causality.lt ⊤ z.1 z.2} := by
  refine isOpen_iff_mem_nhds.2 fun ⟨p, y⟩ hpy ↦ ?_
  have hpy : τ.causality.lt ⊤ p y := hpy
  -- a point `z` with `p ≪ z ≪ y`
  have hp : p ∈ τ.causality.Zplus := by rw [τ.causality_Zplus]; trivial
  obtain ⟨z, hz, hzy⟩ := hp (τ.causality.Iminus ⊤ {y})
    (Causal.Causality.isOpen_Iminus.mem_nhds (by simpa using hpy))
  refine mem_of_superset (prod_mem_nhds
    ((Causal.Causality.isOpen_Iminus (C := τ.causality) (U := ⊤) (A := {z})).mem_nhds (by simpa using hz))
    ((Causal.Causality.isOpen_Iplus (C := τ.causality) (U := ⊤) (A := {z})).mem_nhds (by simpa using hzy)))
    fun w hw ↦ ?_
  exact τ.causality.lt_trans (by simpa using hw.1) (by simpa using hw.2)

/-- `I⁺(p) ⊆ K⁺(p)` for every continuous metric: lean-causal's `Causality.Iplus_subset_Kplus`. -/
theorem _root_.Lorentz.TimeOrientation.Iplus_subset_Kplus {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}
    (τ : TimeOrientation g) (p : M) : τ.causality.Iplus ⊤ {p} ⊆ τ.causality.Kplus ⊤ {p} :=
  Causal.Causality.Iplus_subset_Kplus τ.isOpen_setOf_prod_lt

/-- **On or above the axis `K⁺(p) = I⁺(p)`**: `K⁺(p)` is in the causal future of points above `p`, which
are off the axis, where the metric has push-up. -/
theorem Kplus_eq_Iplus (ha : 0 < a) (hp : 0 ≤ p.1) :
    (holderTime ha).causality.Kplus ⊤ {p} = (holderTime ha).causality.Iplus ⊤ {p} := by
  refine Subset.antisymm (fun y hy ↦ ?_) ((holderTime ha).Iplus_subset_Kplus p)
  have hu : Tendsto (fun n : ℕ ↦ ((p.1 + 1 / ((n : ℝ) + 1), p.2) : ℝ × ℝ)) atTop (𝓝 p) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add p.1
    rw [add_zero] at h
    exact h.prodMk_nhds tendsto_const_nhds
  obtain ⟨N, hN⟩ := Causal.Causality.mem_Kplus_singleton.1 hy _ hu
  have h1 := (Causal.interiorWithin_subset hN).2
  simp only [mem_iInter] at h1
  have h2 : (holderTime ha).causality.le ⊤ (p.1 + 1 / ((N : ℝ) + 1), p.2) y := by simpa using h1 N le_rfl
  have h3 := lt_of_vertical_of_le (u := p.1) ha hp (lt_add_of_pos_right _ (by positivity)) h2
  simpa using h3

/-- **No causal bubble of `J⁺(p)`, for `p` on the axis, meets `K⁺(p)`**, whatever the bubble. For `p`
strictly above the axis `J⁺(p)` has no causal bubble (`exists_isCausalBubble_iff`). -/
theorem disjoint_Kplus_of_isCausalBubble (ha : 0 < a) (hp : 0 ≤ p.1) {B : Set (ℝ × ℝ)}
    (hB : (holderTime ha).causality.IsCausalBubble ⊤ {p} B) :
    Disjoint B ((holderTime ha).causality.Kplus ⊤ {p}) := by
  rw [Kplus_eq_Iplus ha hp]; exact hB.2.2.2

/-- **Strictly below the axis the bubble is contained in `K⁺(p)`**: it moves continuously with `p`. -/
theorem bubble_subset_Kplus (ha : 0 < a) (ha1 : a < 1) (hp : p.1 < 0) :
    bubble a p ⊆ (holderTime ha).causality.Kplus ⊤ {p} := by
  intro y hy
  obtain ⟨c, hc, hcp⟩ := exists_between hy.2
  refine Causal.Causality.mem_Kplus_singleton.2 fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hu.eventually (((continuous_wave ha1).tendsto p).eventually
    (lt_mem_nhds hcp))).and (hu.eventually ((continuous_fst.tendsto p).eventually (gt_mem_nhds hp))))
  have hO : IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ wave a q < c} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (continuous_wave ha1) continuous_const)
  refine ⟨N, Causal.mem_interiorWithin_of_mem_nhds (by simpa using le_of_mem_bubble ha ha1 hp.le hy)
    (mem_of_superset (hO.mem_nhds ⟨hy.1, hc⟩) fun w hw ↦ ⟨?_, ?_⟩)⟩
  · simpa using le_of_mem_bubble ha ha1 hp.le (q := w) ⟨hw.1, hw.2.trans hcp⟩
  · simp only [mem_iInter]
    intro n hn
    simpa using le_of_mem_bubble ha ha1 (hN n hn).2.le (q := w) ⟨hw.1, hw.2.trans (hN n hn).1⟩

/-- **`K⁺(p) = I⁺(p)` if and only if `p` is on or above the axis.** -/
theorem Kplus_eq_Iplus_iff (ha : 0 < a) (ha1 : a < 1) :
    (holderTime ha).causality.Kplus ⊤ {p} = (holderTime ha).causality.Iplus ⊤ {p} ↔ 0 ≤ p.1 := by
  refine ⟨fun h ↦ not_lt.1 fun hp ↦ ?_, Kplus_eq_Iplus ha⟩
  obtain ⟨-, ⟨q, hq⟩, -, hBI⟩ := isCausalBubble ha ha1 hp.le
  exact disjoint_left.1 hBI hq (h ▸ bubble_subset_Kplus ha ha1 hp hq)

/-- `K⁺(0)` for `x ≥ 0`. -/
theorem mem_Kplus_zero_iff (ha : 0 < a) (ha1 : a < 1) (hx : 0 ≤ q.2) :
    q ∈ (holderTime ha).causality.Kplus ⊤ {0} ↔ ((1 - a) * q.2) ^ (1 / (1 - a)) < q.1 := by
  rw [Kplus_eq_Iplus ha le_rfl, mem_Iplus_zero_iff ha ha1 hx]

/-! ### The past, by the isometry `(u, x) ↦ (-u, -x)` -/

theorem mem_Kplus_of_isCausalIso {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {C : Causal.Causality M} {D : Causal.Causality N} {e : M ≃ₜ N} (h : Causal.IsCausalIso C D e)
    {x y : M} (hy : e y ∈ D.Kplus ⊤ {e x}) : y ∈ C.Kplus ⊤ {x} := by
  refine Causal.Causality.mem_Kplus_singleton.2 fun u hu ↦ ?_
  obtain ⟨n, hn1, hn2⟩ := Causal.Causality.mem_Kplus_singleton.1 hy (fun n ↦ e (u n))
    ((e.continuous.tendsto x).comp hu)
  have hJ : ∀ {w z}, e z ∈ D.Jplus ⊤ {e w} ↔ z ∈ C.Jplus ⊤ {w} := fun {w z} ↦ by
    simpa using (h.le_top_iff (x := w) (y := z)).symm
  have hm : MapsTo e (C.Jplus ⊤ {x}) (D.Jplus ⊤ {e x}) := fun z hz ↦ hJ.2 hz
  refine ⟨n, hJ.1 hn1, mem_of_superset
    ((e.continuous.continuousWithinAt.tendsto_nhdsWithin hm) hn2) fun z hz ↦ ?_⟩
  have h1 : e z ∈ D.Jplus ⊤ {e x} := hz.1
  have h2 := hz.2
  refine ⟨hJ.1 h1, ?_⟩
  simp only [mem_iInter] at h2 ⊢
  exact fun m hm ↦ hJ.1 (h2 m hm)

theorem mem_Kminus_iff_neg (ha : 0 < a) :
    q ∈ (holderTime ha).causality.Kminus ⊤ {p} ↔ -q ∈ (holderTime ha).causality.Kplus ⊤ {-p} := by
  constructor
  · intro h
    refine mem_Kplus_of_isCausalIso (isCausalIso_neg ha) ?_
    change - -q ∈ (holderTime ha).causality.Kminus ⊤ {- -p}
    rwa [neg_neg, neg_neg]
  · intro h
    exact mem_Kplus_of_isCausalIso (isCausalIso_neg ha).dual (x := p) (y := q) h

theorem mem_Iminus_iff_neg (ha : 0 < a) :
    q ∈ (holderTime ha).causality.Iminus ⊤ {p} ↔ -q ∈ (holderTime ha).causality.Iplus ⊤ {-p} := by
  simpa using (isCausalIso_neg ha).lt_top_iff (x := q) (y := p)

theorem mem_Jminus_iff_neg (ha : 0 < a) :
    q ∈ (holderTime ha).causality.Jminus ⊤ {p} ↔ -q ∈ (holderTime ha).causality.Jplus ⊤ {-p} := by
  simpa using (isCausalIso_neg ha).le_top_iff (x := q) (y := p)

/-- **`K⁻(p) = I⁻(p)` if and only if `p` is on or below the axis.** -/
theorem Kminus_eq_Iminus_iff (ha : 0 < a) (ha1 : a < 1) :
    (holderTime ha).causality.Kminus ⊤ {p} = (holderTime ha).causality.Iminus ⊤ {p} ↔ p.1 ≤ 0 := by
  rw [← neg_nonneg, ← Prod.fst_neg, ← Kplus_eq_Iplus_iff ha ha1]
  constructor <;> intro h <;> ext z
  · have := Set.ext_iff.1 h (-z)
    rwa [mem_Kminus_iff_neg, mem_Iminus_iff_neg, neg_neg] at this
  · rw [mem_Kminus_iff_neg, mem_Iminus_iff_neg, h]

/-- The causal bubble of `J⁻(p)`, for `p` on or above the axis. -/
theorem isCausalBubble_past (ha : 0 < a) (ha1 : a < 1) (hp : 0 ≤ p.1) :
    (holderTime ha).causality.dual.IsCausalBubble ⊤ {p} (Neg.neg ⁻¹' bubble a (-p)) := by
  obtain ⟨h1, ⟨q, hq⟩, h3, h4⟩ := isCausalBubble ha ha1 (p := -p) (by simpa using hp)
  exact ⟨h1.preimage continuous_neg, ⟨-q, by simpa using hq⟩,
    fun z hz ↦ (mem_Jminus_iff_neg ha).2 (h3 hz),
    disjoint_left.2 fun z hz hI ↦ disjoint_left.1 h4 hz ((mem_Iminus_iff_neg ha).1 hI)⟩

/-! ### The sentences of ETT -/

/-- **`rem:K_neq_I`, l.872: causal plainness cannot be dropped**, in the spacetimes that the remark cites.
The spacetime satisfies the other hypotheses of `prop:tarentin_fort_K` (it is Hausdorff and second
countable), at every point; it is causal; and `K⁺(p) ≠ I⁺(p)` at every `p` strictly below the axis, with a
causal bubble of `J⁺(p)` contained in `K⁺(p)`; `K⁻(p) ≠ I⁻(p)` at every `p` strictly above it. The
proposition is printed for `K⁻` and `p ∈ Z⁻`, which is the last clause; the remark speaks of `K⁺`. -/
theorem causallyPlain_cannot_be_dropped (ha : 0 < a) (ha1 : a < 1) :
    (holderTime ha).causality.AbsolutelyMinimal ∧ (holderTime ha).causality.Tarentin ∧
      (holderTime ha).causality.IsCausal ∧ (holderTime ha).causality.Zplus = univ ∧
      (holderTime ha).causality.Zminus = univ ∧
      (∀ p : ℝ × ℝ, p.1 < 0 → (holderTime ha).causality.IsCausalBubble ⊤ {p} (bubble a p) ∧
        bubble a p ⊆ (holderTime ha).causality.Kplus ⊤ {p} ∧
        (holderTime ha).causality.Kplus ⊤ {p} ≠ (holderTime ha).causality.Iplus ⊤ {p}) ∧
      ∀ p : ℝ × ℝ, 0 < p.1 →
        (holderTime ha).causality.Kminus ⊤ {p} ≠ (holderTime ha).causality.Iminus ⊤ {p} :=
  ⟨(holderTime ha).causality_absolutelyMinimal, (holderTime ha).causality_tarentin,
    holderTime_isCausal ha ha1, (holderTime ha).causality_Zplus, (holderTime ha).causality_Zminus,
    fun _ hp ↦ ⟨isCausalBubble ha ha1 hp.le, bubble_subset_Kplus ha ha1 hp,
      fun h ↦ absurd ((Kplus_eq_Iplus_iff ha ha1).1 h) (not_le.2 hp)⟩,
    fun _ hp h ↦ absurd ((Kminus_eq_Iminus_iff ha ha1).1 h) (not_le.2 hp)⟩

/-- **`rem:K_neq_I`, l.872–875, « if `B` is a causal bubble of `J⁺(p)`, then `B` meets `K⁺(p)`, so
`K⁺(p) ≠ I⁺(p)` »: not for the bubble of the source, at the origin.** There `J⁺(0)` has a causal bubble,
none of its causal bubbles meets `K⁺(0)`, and `K⁺(0) = I⁺(0)`. -/
theorem bubble_at_origin (ha : 0 < a) (ha1 : a < 1) :
    (holderTime ha).causality.IsCausalBubble ⊤ {0}
        {q | 0 < q.2 ∧ 0 < q.1 ∧ q.1 < ((1 - a) * q.2) ^ (1 / (1 - a))} ∧
      (∀ B, (holderTime ha).causality.IsCausalBubble ⊤ {0} B →
        Disjoint B ((holderTime ha).causality.Kplus ⊤ {0})) ∧
      (holderTime ha).causality.Kplus ⊤ {0} = (holderTime ha).causality.Iplus ⊤ {0} :=
  ⟨bubble_zero ha ha1 ▸ isCausalBubble ha ha1 le_rfl,
    fun _ hB ↦ disjoint_Kplus_of_isCausalBubble ha le_rfl hB, Kplus_eq_Iplus ha le_rfl⟩

/-- So the printed implication, `Causal.BubbleKplusNeAsPrinted`, is refuted by the metric of exponent
`1/2` as well as by `Causal.not_bubbleKplusNeAsPrinted`. -/
theorem not_bubbleKplusNeAsPrinted : ¬ Causal.BubbleKplusNeAsPrinted := by
  intro h
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨⟨h1, h2, h3, h4⟩, -, h5⟩ := bubble_at_origin ha (by norm_num)
  exact h (ℝ × ℝ) (holderTime ha).causality (holderTime ha).causality_absolutelyMinimal
    (holderTime ha).causality_tarentin 0 (by rw [(holderTime ha).causality_Zplus]; trivial) _ h2 h1 h3
    h4.inter_eq h5

end Lorentz.CausalBubble
