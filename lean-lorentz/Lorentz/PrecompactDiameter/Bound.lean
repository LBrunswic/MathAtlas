import Lorentz.PrecompactDiameter.Flow
import Lorentz.RegularFlowCharts

/-!
# The flow lines leave a precompact globally hyperbolic open set in a bounded time

Programme target T-loc-c0-spacelike-diameter (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, Theorem 5.7, `:1241–1245`, and its proof, `:1249–1421`. Line numbers refer to this file.
**No label is marked.** Step 2 of the proof, `:1290–1414`, in causal terms: `S` is a Cauchy hypersurface of the open set `N`.

* `TimeOrientation.IsTimelikeCauchyOn.exists_mem_of_exit`: a timelike curve of `M` from outside `N` to a point of `N` in the future of `S` meets `S`.
* **`IsMaximalFlow.eventually_not_lt`**: one argument that serves in place of cases 2 and 3 of Step 2.1 and of the upper bound that Step 2.3 gives.
* **`IsMaximalFlow.exists_time`**: near a point `p₀` of the closure of `S`, the flow lines leave the future of `S` before a common time, a time of the flow line of `p₀` in `M`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `g` continuous | ✓ carried |
| the closure of `N` compact | ✓ carried |
| `S` met exactly once by the inextendible timelike curves of `N` | ✓ `IsTimelikeCauchyOn ∞ N S`; achronal in `N`: `hach`, deduced from it in `PrecompactDiameter.Slice` |
| `T` leaves the closure of `S`; no line returns in `N` | hypotheses `hout`, `hrec` of `exists_time`, proved in `PrecompactDiameter.Theorem` |

## SCOPE (disclosed)

* The boundary functions `h_f`, `h_p` are not defined, and their continuity (`:1349–1396`) is not proved: a local bound is enough for the theorem.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {N : Opens M} {S : Set M}

/-- **A timelike curve of `M` that starts outside the open set `N` and ends in the future of `S` in `N` meets `S`**, if `S` is a Cauchy hypersurface of `N`. The last part of the curve in `N` has no past end
point in `N`. (`:1328`, `:1368`, `:1395`.) -/
theorem TimeOrientation.IsTimelikeCauchyOn.exists_mem_of_exit [SigmaCompactSpace M] (hS : τ.IsTimelikeCauchyOn ∞ N S) (hach : ∀ x ∈ S, ∀ y ∈ S, ¬ τ.causality.lt N x y)
    {c : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hc : τ.IsPiecewiseTimelike ∞ (Icc a b) c) (ha : c a ∉ N) (hb : c b ∈ N) {σ : M} (hσ : σ ∈ S) (hσb : τ.causality.lt N σ (c b)) :
    ∃ t ∈ Ioc a b, c t ∈ S := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hcc := hc.continuousOn hn
  -- the last time `t₀` outside `N`
  set Z : Set ℝ := Icc a b ∩ c ⁻¹' (N : Set M)ᶜ with hZ
  have hZc : IsClosed Z := hcc.preimage_isClosed_of_isClosed isClosed_Icc N.isOpen.isClosed_compl
  have hZne : Z.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hZb : BddAbove Z := ⟨b, fun s hs ↦ hs.1.2⟩
  set t₀ := sSup Z with ht₀
  have ht₀Z : t₀ ∈ Z := hZc.csSup_mem hZne hZb
  have ht₀b : t₀ < b := lt_of_le_of_ne ht₀Z.1.2 fun h ↦ ht₀Z.2 (by rw [h]; exact hb)
  have hin : ∀ s ∈ Ioc t₀ b, c s ∈ N := fun s hs ↦ by
    by_contra h
    exact absurd (le_csSup hZb ⟨⟨ht₀Z.1.1.trans hs.1.le, hs.2⟩, h⟩) (not_le.2 hs.1)
  have hP := hc.mono (I' := Ioc t₀ b) (fun s hs ↦ ⟨ht₀Z.1.1.trans hs.1.le, hs.2⟩) ordConnected_Ioc
  -- an inextendible timelike curve of `N` through `c(b)`
  obtain ⟨I₁, c₁, h₁, h01, hx₁⟩ := TimeOrientation.exists_isInextendibleTimelike_through_of_continuous τ (c b)
  have h₂ := h₁.component hn (U := N) le_top h01 (by rw [hx₁]; exact hb)
  set J := ordConnectedComponent (I₁ ∩ c₁ ⁻¹' (N : Set M)) 0 with hJ
  have h0J : (0 : ℝ) ∈ J := self_mem_ordConnectedComponent.2 ⟨h01, by change c₁ 0 ∈ N; rw [hx₁]; exact hb⟩
  have hG : IsGreatest (Ioc t₀ b) b := ⟨⟨ht₀b, le_rfl⟩, fun s hs ↦ hs.2⟩
  have hL : IsLeast (J ∩ Ici 0) (0 : ℝ) := ⟨⟨h0J, self_mem_Ici⟩, fun s hs ↦ hs.2⟩
  obtain ⟨f, hf, hf1, hf2, hfL⟩ := hP.exists_glue hn (h₂.toIsPiecewiseTimelike.mono inter_subset_left (h₂.ordConnected.inter ordConnected_Ici)) hG hL hx₁.symm
  set Q : Set ℝ := (fun s ↦ s + (0 - b)) ⁻¹' (J ∩ Ici 0) with hQ
  have hmaps : MapsTo f (Ioc t₀ b ∪ Q) N := by
    rintro s (hs | hs)
    · rw [hf1 hs]; exact hin s hs
    · rw [hf2 hs]; exact h₂.mapsTo hs.1
  have hinx : τ.IsInextendibleTimelike ∞ N (Ioc t₀ b ∪ Q) f := by
    refine ⟨hf, ⟨b, .inl hG.1⟩, hmaps, fun q hq hqe ↦ ?_, fun q hq hqe ↦ ?_⟩
    · have h1 := hqe.of_tail (J := Q) subset_union_right hfL.1 (fun s hs hs' ↦ by
        rcases hs with hs | hs
        · rw [le_antisymm (hG.2 hs) hs']; exact hfL.1
        · exact hs) hf2.symm
      refine h₂.not_isFutureEnd q hq (IsFutureEnd.of_subset (J := J ∩ Ici 0) (c' := c₁) ?_ inter_subset_left (fun j hj s hs hjs ↦ ⟨hs, le_trans (show (0 : ℝ) ≤ j from hj.2) hjs⟩) fun _ _ ↦ rfl)
      intro O hO
      obtain ⟨t, ht, h2⟩ := h1 O hO
      refine ⟨_, ht, fun s hs hts ↦ ?_⟩
      have h3 := h2 (s - (0 - b)) (by
        change s - (0 - b) + (0 - b) ∈ J ∩ Ici 0
        rwa [sub_add_cancel]) (by simp only at hts; linarith)
      simpa only [sub_add_cancel] using h3
    · -- the past end point would be `c(t₀)`
      have h1 : Tendsto c (𝓝[>] t₀) (𝓝 q) := by
        intro O hO
        rw [mem_map]
        obtain ⟨t, ht, h2⟩ := hqe O hO
        have h3 : t₀ < min t b := by
          refine lt_min ?_ ht₀b
          rcases ht with ht | ht
          · exact ht.1
          · exact ht₀b.trans_le (hfL.2 ht)
        filter_upwards [Ioo_mem_nhdsGT h3] with s hs
        have h4 : s ∈ Ioc t₀ b := ⟨hs.1, (hs.2.trans_le (min_le_right _ _)).le⟩
        have h5 := h2 s (.inl h4) (hs.2.trans_le (min_le_left _ _)).le
        rwa [hf1 h4] at h5
      have h2 : Tendsto c (𝓝[>] t₀) (𝓝 (c t₀)) := by
        have := (hcc t₀ ht₀Z.1).mono (fun s hs ↦ ⟨ht₀Z.1.1.trans hs.1.le, hs.2⟩ : Ioc t₀ b ⊆ Icc a b)
        rwa [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT ht₀b] at this
      exact ht₀Z.2 (tendsto_nhds_unique h1 h2 ▸ hq)
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS _ _ hinx
  rcases hs with hs | hs
  · exact ⟨s, ⟨ht₀Z.1.1.trans_lt hs.1, hs.2⟩, by rwa [hf1 hs] at hsS⟩
  · exfalso
    rw [hf2 hs] at hsS
    change c₁ (s + (0 - b)) ∈ S at hsS
    rcases (show (0 : ℝ) ≤ s + (0 - b) from hs.2).eq_or_lt with h0 | h0
    · rw [← h0, hx₁] at hsS; exact hach σ hσ _ hsS hσb
    · have h1 := h₂.toIsPiecewiseTimelike.lt_of_lt hn h₂.mapsTo h0J hs.1 h0
      rw [hx₁] at h1
      exact hach σ hσ _ hsS (τ.causality.lt_trans hσb h1)

variable {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {I : M → Set ℝ} {Φ : ℝ → M → M} (h : IsMaximalFlow T I Φ)
  (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M))) (hF : ∀ x, τ.IsFutureTimelike (T x))

namespace IsMaximalFlow

include h hT hF

omit [T2Space M] in
theorem isPiecewiseTimelike (p : M) : τ.IsPiecewiseTimelike ∞ (I p) (fun s ↦ Φ s p) :=
  TimeOrientation.isPiecewiseTimelike_of_isMIntegralCurveOn hT hF (h.line p).isOpen (h.line p).ordConnected (h.line p).integral

omit [T2Space M] in
/-- A piece of a flow line inside `W`. -/
theorem lt {W : Opens M} {p : M} {s t : ℝ} (hs : s ∈ I p) (ht : t ∈ I p) (hst : s < t) (hW : ∀ r ∈ Icc s t, Φ r p ∈ W) : τ.causality.lt W (Φ s p) (Φ t p) :=
  ((h.isPiecewiseTimelike hT hF p).mono ((h.line p).ordConnected.out hs ht) ordConnected_Icc).lt_of_lt (by simp) hW (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst

variable [SigmaCompactSpace M] (hS : τ.IsTimelikeCauchyOn ∞ N S) (hach : ∀ x ∈ S, ∀ y ∈ S, ¬ τ.causality.lt N x y)
include hS hach

/-- **One argument for Steps 2.1 and 2.3** (after `:1322–1328`, `:1359–1368`, `:1384–1395`): let `a ∉ N` be such that the flow line of `a` is outside the closure of `S` at the times of `]0, δ]`. Then for `q` near `a` the point
`Φ_δ(q)` is not in the future of `S` in `N`: otherwise a timelike curve from `a` to it, near the flow line, would not meet `S`. -/
theorem eventually_not_lt {a : M} (ha : a ∉ N) {δ : ℝ} (hδ : 0 < δ) (hδI : δ ∈ I a) (hout : ∀ r ∈ Ioc 0 δ, Φ r a ∉ closure S) :
    ∀ᶠ q in 𝓝 a, δ ∈ I q ∧ ∀ σ ∈ S, ¬ τ.causality.lt N σ (Φ δ q) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h0 : ∀ x, T x ≠ 0 := fun x ↦ (hF x).1.isCausalVector.1
  let O : Opens M := ⟨(closure S)ᶜ, isClosed_closure.isOpen_compl⟩
  have hhalf : δ / 2 ∈ I a := (h.line a).ordConnected.out (h.zero_mem a) hδI ⟨by linarith, by linarith⟩
  have h1 : τ.causality.lt O (Φ (δ / 2) a) (Φ δ a) := h.lt hT hF hhalf hδI (by linarith) fun r hr ↦ hout r ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨h2, h3⟩ := h.continuousAt hT h0 hδI
  filter_upwards [h2, h3.eventually ((τ.isOpen_lt_right O _).mem_nhds h1)] with q hq hq' 
  refine ⟨hq, fun σ hσ hσq ↦ ?_⟩
  obtain ⟨c, hc, hcO, hc0, hc1⟩ := (TimeOrientation.causality_lt_iff_exists_curveOn_Icc (n := ∞) hn zero_lt_one).1 hq'
  have hA := (h.isPiecewiseTimelike hT hF a).mono (I' := Icc 0 (δ / 2)) ((h.line a).ordConnected.out (h.zero_mem a) hhalf) ordConnected_Icc
  obtain ⟨f, hf, hf1, hf2, -⟩ := hA.exists_glue hn hc (isGreatest_Icc (by linarith)) (isLeast_Icc zero_le_one) hc0.symm
  have hI : Icc 0 (δ / 2) ∪ (fun s ↦ s + (0 - δ / 2)) ⁻¹' Icc 0 1 = Icc 0 (δ / 2 + 1) := by
    ext s
    simp only [mem_union, mem_preimage, mem_Icc]
    constructor
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
    · intro h
      rcases le_total s (δ / 2) with h' | h'
      · exact .inl ⟨h.1, h'⟩
      · exact .inr ⟨by linarith, by linarith [h.2]⟩
  rw [hI] at hf
  have e0 : f 0 = a := (hf1 ⟨le_rfl, by linarith⟩).trans (h.zero a)
  have e1 : f (δ / 2 + 1) = Φ δ q := by
    rw [hf2 (show δ / 2 + 1 + (0 - δ / 2) ∈ Icc (0 : ℝ) 1 by constructor <;> linarith)]
    change c (δ / 2 + 1 + (0 - δ / 2)) = _
    rw [show δ / 2 + 1 + (0 - δ / 2) = 1 by ring, hc1]
  obtain ⟨t, ht, htS⟩ := hS.exists_mem_of_exit hach (by linarith) hf (by rwa [e0]) (by rw [e1]; exact τ.causality.lt_mem_right hσq) hσ (by rwa [e1])
  rcases le_or_gt t (δ / 2) with h' | h'
  · rw [hf1 ⟨ht.1.le, h'⟩] at htS
    exact hout t ⟨ht.1, by linarith⟩ (subset_closure htS)
  · have h4 : t + (0 - δ / 2) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    rw [hf2 h4] at htS
    exact hcO h4 (subset_closure htS)

/-- **What the proof keeps of Steps 2.1 to 2.3** (`:1305–1396`), without the continuity of `h_f`: the flow lines that start on `S` near a point `p₀` of the closure of `S` leave the future of `S` in `N` before a common time `s₁`, up to which the flow line of `p₀` is defined
in `M`. The closure of `N` is compact; `hout`: the flow leaves the closure of `S` at once, from the points outside `N`; `hrec`: a flow line that stays in `N` does not come back near a point of `N` at late times. -/
theorem exists_time (hN : IsCompact (closure (N : Set M))) (hout : ∀ a ∉ N, ∃ δ > 0, δ ∈ I a ∧ ∀ r ∈ Ioc 0 δ, Φ r a ∉ closure S) {p₀ : M} (hp₀ : p₀ ∈ closure S)
    (hrec : (∀ s ∈ I p₀, 0 ≤ s → Φ s p₀ ∈ N) → ∀ p ∈ N, ∃ O ∈ 𝓝 p, ∃ t ∈ I p₀, 0 ≤ t ∧ ∀ s ∈ I p₀, t ≤ s → Φ s p₀ ∉ O) :
    ∃ s₁ > 0, s₁ ∈ I p₀ ∧ ∀ᶠ q in 𝓝 p₀, s₁ ∈ I q ∧ ∀ σ ∈ S, ¬ τ.causality.lt N σ (Φ s₁ q) := by
  classical
  have h0 : ∀ x, T x ≠ 0 := fun x ↦ (hF x).1.isCausalVector.1
  -- the flow line of `p₀` leaves `N`
  obtain ⟨s₀, hs₀I, hs₀, hs₀N⟩ : ∃ s ∈ I p₀, 0 ≤ s ∧ Φ s p₀ ∉ N := by
    by_contra hcon
    push Not at hcon
    have hfut : ∀ s ∈ I p₀, 0 < s → ∃ σ ∈ S, τ.causality.lt N σ (Φ s p₀) := fun s hs hs0 ↦ by
      have h1 := h.lt hT hF (h.zero_mem p₀) hs hs0 fun r hr ↦ hcon r ((h.line p₀).ordConnected.out (h.zero_mem p₀) hs hr) hr.1
      rw [h.zero] at h1
      obtain ⟨σ, h2, h3⟩ := mem_closure_iff.1 hp₀ _ (τ.isOpen_lt_left N (Φ s p₀)) h1
      exact ⟨σ, h3, h2⟩
    have hall : ∀ p ∈ closure (N : Set M), ∃ O ∈ 𝓝 p, ∃ t ∈ I p₀, 0 ≤ t ∧ ∀ s ∈ I p₀, t ≤ s → Φ s p₀ ∉ O := fun p _ ↦ by
      by_cases hpN : p ∈ N
      · exact hrec hcon p hpN
      · obtain ⟨δ, hδ, hδI, h1⟩ := hout p hpN
        refine ⟨_, h.eventually_not_lt hT hF hS hach hpN hδ hδI h1, 0, h.zero_mem p₀, le_rfl, fun s hs hs0 hsO ↦ ?_⟩
        obtain ⟨h2, h3⟩ := hsO
        have h4 := h.mem_of_mem hs h2
        obtain ⟨σ, h5, h6⟩ := hfut _ h4 (by linarith)
        exact h3 σ h5 (by rwa [(h.add hs h4).2])
    choose! O hO t ht ht0 hOt using hall
    obtain ⟨F, hF1, hF2⟩ := hN.elim_nhds_subcover O hO
    have hmax : ∃ s ∈ I p₀, 0 ≤ s ∧ ∀ p ∈ F, t p ≤ s := by
      clear hF2
      induction F using Finset.induction_on with
      | empty => exact ⟨0, h.zero_mem p₀, le_rfl, by simp⟩
      | insert p F _ ih =>
        obtain ⟨s, h1, h2, h3⟩ := ih fun x hx ↦ hF1 x (Finset.mem_insert_of_mem hx)
        have h4 := ht p (hF1 p (Finset.mem_insert_self _ _))
        refine ⟨max s (t p), by rcases max_choice s (t p) with h | h <;> rw [h] <;> assumption, h2.trans (le_max_left _ _), fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact le_max_right _ _
        · exact (h3 x hx).trans (le_max_left _ _)
    obtain ⟨s, h1, h2, h3⟩ := hmax
    obtain ⟨p, hp, hpO⟩ := mem_iUnion₂.1 (hF2 (subset_closure (hcon s h1 h2)))
    exact hOt p (hF1 p hp) s h1 (h3 p hp) hpO
  obtain ⟨δ, hδ, hδI, h1⟩ := hout _ hs₀N
  obtain ⟨h2, h3⟩ := h.continuousAt hT h0 hs₀I
  refine ⟨s₀ + δ, by linarith, h.mem_of_mem hs₀I hδI, ?_⟩
  filter_upwards [h2, h3.eventually (h.eventually_not_lt hT hF hS hach hs₀N hδ hδI h1)] with q hq hq'
  have h4 := h.mem_of_mem hq hq'.1
  refine ⟨h4, fun σ hσ ↦ ?_⟩
  rw [← (h.add hq h4).2]
  exact hq'.2 σ hσ

end IsMaximalFlow

end Lorentz
