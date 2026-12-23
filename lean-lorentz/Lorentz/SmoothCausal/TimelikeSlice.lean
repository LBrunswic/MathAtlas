import Lorentz.SmoothCausal.Corresponding

/-!
# Enlarging a development across a point with (3.10), for the Cauchy surfaces of the timelike curves

Target T-loc-smooth-causal-ladder (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). **No label is marked.**
Source: Sbierski, arXiv:1309.7591, end of the proof of Thm 3.6 (`Maximal_GHD2.tex:699`):

> Also note that $U \cup N$ is globally hyperbolic with Cauchy hypersurface $\iota(\overline{M})$

lean-causal has the enlargement for ETT's Cauchy surfaces (`Causal.Causality.exists_cauchy_slice_future`), which is the
field A4 of `Causal.CBG.GermGeometry` at the pinned lean-causal (`causality_slice_future`, `Facts`). Here it is for `IsTimelikeCauchyOn`:

* `IsTimelikeCauchyOn.of_causallyConvexIn`: a Cauchy surface of `M` is one of every causally convex open `V ⊇ S`.
* `IsTimelikeCauchyOn.slice_future`, `slice_past`: the enlargement `U' = U ∪ (I⁻(q) ∩ I⁺(S))`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `M` globally hyperbolic, connected, Hausdorff, finite dimension | ✓ carried; connected in the slices only |
| `S` a Cauchy surface of `M` and of `U`, `S ⊆ U` | ✓ for the timelike curves, piecewise C^m |
| `U` globally hyperbolic | ⚠ weakened: not used |
| smooth | ⚠ weakened: C^n metric on a C^{n+1} manifold, `m + 1 ≤ n` |

## SCOPE (disclosed)

* `U'` is not the paper's `U ∪ N`, `N` a neighbourhood of the slice given by local uniqueness: it is one enlargement
  inside `U ∪ O`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [T2Space M]
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n) {S : Set M} {U V : Opens M} {p : M}
include hm hmn hk hg

/-- The existence half of `IsTimelikeCauchyOn.of_causallyConvexIn`, for a curve with a point in `I⁺(S)`. -/
private theorem exists_mem_of_mem_Iplus (hG : τ.causality.GloballyHyperbolic)
    (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hV : τ.causality.CausallyConvexIn (V : Set M) ⊤) (hSV : S ⊆ V)
    {I : Set ℝ} {c : ℝ → M} (hc : τ.IsInextendibleTimelike m V I c) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h₀ : c t₀ ∈ τ.causality.Iplus ⊤ S) : ∃ x, x ∈ c '' I ∩ S := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  by_contra hno
  have hno : ∀ t ∈ I, c t ∉ S := fun t ht h ↦ hno ⟨c t, mem_image_of_mem c ht, h⟩
  have hcc := hc.continuousOn hm0
  have hdisj : ∀ x ∈ τ.causality.Iplus ⊤ S, x ∉ τ.causality.Iminus ⊤ S := fun x hx ↦
    hS.not_mem_Iminus hm hmn hk hg hG.1 (Causal.Causality.Iplus_subset_Jplus hx)
  -- the whole curve is in `I⁺(S)`
  have hall : ∀ t ∈ I, c t ∈ τ.causality.Iplus ⊤ S := by
    have h1 := (hc.ordConnected.isPreconnected.image c hcc).subset_left_of_subset_union
      (Causal.Causality.isOpen_Iplus (C := τ.causality) (U := ⊤) (A := S))
      (Causal.Causality.isOpen_Iminus (C := τ.causality) (U := ⊤) (A := S))
      (Set.disjoint_left.2 hdisj) ?_ ⟨_, mem_image_of_mem c ht₀, h₀⟩
    · exact fun t ht ↦ h1 (mem_image_of_mem c ht)
    · rintro _ ⟨t, ht, rfl⟩
      exact (hS.mem_or hm hmn hk hg (c t)).resolve_left (hno t ht)
  -- its past half, continued to the future by a geodesic, is inextendible in `M`
  obtain ⟨I₄, c₄, h₄, h04, hz⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τ (c t₀)
  have hL₄ : IsLeast (I₄ ∩ Ici 0) (0 : ℝ) := ⟨⟨h04, self_mem_Ici⟩, fun s hs ↦ hs.2⟩
  have hG₁ : IsGreatest (I ∩ Iic t₀) t₀ := ⟨⟨ht₀, self_mem_Iic⟩, fun s hs ↦ hs.2⟩
  obtain ⟨f, hf, hf1, hf2, hfL⟩ := (hc.toIsPiecewiseTimelike.mono inter_subset_left
    (hc.ordConnected.inter ordConnected_Iic)).exists_glue hm0 (h₄.toIsPiecewiseTimelike.mono
      inter_subset_left (h₄.ordConnected.inter ordConnected_Ici)) hG₁ hL₄ hz.symm
  set Q : Set ℝ := (fun s ↦ s + (0 - t₀)) ⁻¹' (I₄ ∩ Ici 0) with hQ
  have hfi : τ.IsInextendibleTimelike m ⊤ (I ∩ Iic t₀ ∪ Q) f := by
    refine ⟨hf, ⟨t₀, .inl hG₁.1⟩, fun _ _ ↦ trivial, fun q _ hq ↦ ?_, fun q _ hq ↦ ?_⟩
    · have h1 := hq.of_tail (J := Q) subset_union_right hfL.1 (fun s hs hs' ↦ by
        rcases hs with hs | hs
        · rw [le_antisymm hs.2 hs']; exact hfL.1
        · exact hs) hf2.symm
      refine h₄.not_isFutureEnd q trivial (IsFutureEnd.of_subset (J := I₄ ∩ Ici 0) (c' := c₄) ?_
        inter_subset_left (fun j hj s hs hjs ↦ ⟨hs, le_trans (show (0 : ℝ) ≤ j from hj.2) hjs⟩)
        fun _ _ ↦ rfl)
      intro O hO
      obtain ⟨t, ht, h2⟩ := h1 O hO
      refine ⟨_, ht, fun s hs hts ↦ ?_⟩
      have h3 := h2 (s - (0 - t₀)) (by
        change s - (0 - t₀) + (0 - t₀) ∈ I₄ ∩ Ici 0
        rwa [sub_add_cancel]) (by simp only at hts; linarith)
      simpa only [sub_add_cancel] using h3
    · -- a past end is one of `c`, and it is in `V`
      have h1 : IsPastEnd I c q := (hq.of_tail (J := I ∩ Iic t₀) (c' := c) subset_union_left hG₁.1
        (fun s hs hs' ↦ by
          rcases hs with hs | hs
          · exact hs
          · rw [le_antisymm hs' (hfL.2 hs)]; exact hG₁.1) hf1.symm).of_subset inter_subset_left
        (fun j hj s hs hsj ↦ ⟨hs, le_trans hsj hj.2⟩) fun _ _ ↦ rfl
      refine hc.not_isPastEnd q ?_ h1
      have h2 : q ∈ τ.causality.Jplus ⊤ S := by
        rw [← (hS.isClosed_Jplus hm hmn hk hg hG.1).closure_eq, mem_closure_iff_nhds]
        intro O hO
        obtain ⟨t, ht, h3⟩ := h1 O hO
        exact ⟨c t, h3 t ht le_rfl, Causal.Causality.Iplus_subset_Jplus (hall t ht)⟩
      have h3 : q ∈ τ.causality.Jminus ⊤ {c t₀} := by
        rw [← (hG.isClosed_Jminus_singleton τ.causality_tarentin (c t₀)).closure_eq, mem_closure_iff_nhds]
        intro O hO
        obtain ⟨t, ht, h3⟩ := h1 O hO
        have h4 : min t t₀ ∈ I := by rcases min_choice t t₀ with h | h <;> rw [h] <;> assumption
        exact ⟨c (min t t₀), h3 _ h4 (min_le_left _ _), Causal.Precausality.mem_Jminus_singleton.2
          (τ.causality.le_mono le_top ((hc.causalCurveIn hm0 hc.mapsTo hc.nonempty).le_of_le h4 ht₀
            (min_le_right _ _)))⟩
      obtain ⟨σ, hσ, hσq⟩ := h2
      exact hV.2 σ (hSV hσ) _ (hc.mapsTo ht₀) (Causal.Causality.mem_diamond.2
        ⟨hσq, Causal.Precausality.mem_Jminus_singleton.1 h3⟩)
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS _ f hfi
  rcases le_or_gt s t₀ with h1 | h1
  · have h2 : s ∈ I ∩ Iic t₀ := by
      rcases hs with hs | hs
      · exact hs
      · rw [le_antisymm h1 (hfL.2 hs)]; exact hG₁.1
    exact hno s h2.1 (by rw [← hf1 h2]; exact hsS)
  · have h2 := hfi.lt_of_lt hm0 hfi.mapsTo (.inl hG₁.1) hs h1
    rw [hf1 hG₁.1] at h2
    exact hdisj _ h₀ ⟨f s, hsS, h2⟩

/-- **A Cauchy surface `S` of `M` for the timelike curves is one of every causally convex open `V ⊇ S`**, `M` being
globally hyperbolic. lean-causal has it for ETT's notion (`IsCauchySurfaceOn.of_causallyConvexIn`). -/
theorem IsTimelikeCauchyOn.of_causallyConvexIn (hS : τ.IsTimelikeCauchyOn m ⊤ S)
    (hG : τ.causality.GloballyHyperbolic) (hV : τ.causality.CausallyConvexIn (V : Set M) ⊤)
    (hSV : S ⊆ V) : τ.IsTimelikeCauchyOn m V S := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  intro I c hc
  have huniq : ∀ s ∈ I, ∀ t ∈ I, s < t → c s ∈ S → c t ∉ S := fun s hs t ht hst h1 h2 ↦
    hS.not_mem_Iminus hm hmn hk hg hG.1 ⟨c s, h1, τ.causality.le_refl trivial⟩
      ⟨c t, h2, hc.lt_of_lt hm0 (W := ⊤) (fun _ _ ↦ trivial) hs ht hst⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ c '' I ∩ S := by
    obtain ⟨t₀, ht₀⟩ := hc.nonempty
    rcases hS.mem_or hm hmn hk hg (c t₀) with h | h | h
    · exact ⟨c t₀, mem_image_of_mem c ht₀, h⟩
    · exact exists_mem_of_mem_Iplus hm hmn hk hg hG hS hV hSV hc ht₀ h
    · obtain ⟨x, ⟨s, hs, rfl⟩, hxS⟩ := exists_mem_of_mem_Iplus (τ := τ.reverse) hm hmn hk hg (V := V) (S := S)
        (by rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hG) (hS.reverse hm0)
        (by rw [reverse_causality]; exact Causal.Causality.dual_causallyConvexIn.2 hV) hSV
        (hc.reverse hm0) (t₀ := -t₀) (by simpa using ht₀)
        (by rw [reverse_causality]; simpa using h)
      exact ⟨_, mem_image_of_mem c hs, hxS⟩
  refine ⟨x, hx, ?_⟩
  obtain ⟨⟨s, hs, rfl⟩, hsS⟩ := hx
  rintro _ ⟨⟨t, ht, rfl⟩, htS⟩
  rcases lt_trichotomy s t with h | h | h
  · exact absurd htS (huniq s hs t ht h hsS)
  · rw [h]
  · exact absurd hsS (huniq t ht s hs h htS)

/-- **The enlargement across a point with (3.10), for the Cauchy surfaces of the timelike curves**: the field A4
`slice_future` of `Causal.CBG.GermGeometry` in the reading of Sbierski's proofs (`Maximal_GHD2.tex:699`, « `U ∪ N` is
globally hyperbolic with Cauchy hypersurface `ι(M̄)` », for an open `U'` in place of `U ∪ N`). `U'` is
`U ∪ (I⁻(q) ∩ I⁺(S))`, `q` from Lemma 3.11. -/
theorem IsTimelikeCauchyOn.slice_future [PreconnectedSpace M] (hG : τ.causality.GloballyHyperbolic)
    (hSU : S ⊆ U) (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hS' : τ.IsTimelikeCauchyOn m U S)
    (hp : p ∈ frontier (U : Set M))
    (h310 : τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S = {p})
    {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ U' : Opens M, p ∈ U' ∧ U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      τ.causality.CausallyConvexIn (U' : Set M) ⊤ ∧ τ.causality.GloballyHyperbolicOn U' ∧
      τ.IsTimelikeCauchyOn m U' S := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hP := (Metric.IsCkMetric.causality_pushUp τ (by norm_num)
    (hg.of_le (two_le_of_succ_le hm hmn))).2.1
  have hU := hS.causallyConvexIn hm hmn hk hg hS' hG.1
  have hI := hS.Jplus_diff_subset_Iplus hm hmn hk hg hG.1
  obtain ⟨q, hpq, hq⟩ := sbierski_lemma_3_11 hm hmn hk hg hG hSU hS hS' hp h310 hO
  have hpq := Causal.Precausality.mem_Iplus_singleton.1 hpq
  have hpU : p ∉ U := fun h ↦ by rw [U.isOpen.frontier_eq] at hp; exact hp.2 h
  have hpS : p ∈ τ.causality.Jplus ⊤ S := (h310.symm.subset rfl).2
  have hmem : ∀ x, x ∈ τ.causality.sliceSup U S q ↔
      x ∈ U ∨ τ.causality.lt ⊤ x q ∧ x ∈ τ.causality.Iplus ⊤ S := fun _ ↦ Causal.Causality.mem_sliceSup
  have hpU' : p ∈ τ.causality.sliceSup U S q := (hmem p).2 (.inr ⟨hpq, hI ⟨hpS, fun h ↦ hpU (hSU h)⟩⟩)
  have hcv : τ.causality.CausallyConvexIn (τ.causality.sliceSup U S q : Set M) ⊤ := by
    refine ⟨fun _ _ ↦ trivial, fun a ha b hb z hz ↦ ?_⟩
    obtain ⟨haz, hzb⟩ := Causal.Causality.mem_diamond.1 hz
    rw [SetLike.mem_coe, hmem] at ha hb ⊢
    -- a point of `J⁺(S)`
    have key : z ∈ τ.causality.Iplus ⊤ S → z ∈ U ∨ τ.causality.lt ⊤ z q ∧ z ∈ τ.causality.Iplus ⊤ S := by
      intro h
      rcases hb with hb | ⟨hbq, -⟩
      · obtain ⟨σ, hσ, hσz⟩ := Causal.Causality.Iplus_subset_Jplus h
        exact .inl (hU.2 σ (hSU hσ) b hb (Causal.Causality.mem_diamond.2 ⟨hσz, hzb⟩))
      · exact .inr ⟨hP.lt_of_le_of_lt hzb hbq, h⟩
    rcases hS.mem_or hm hmn hk hg z with h | h | ⟨σ, hσ, hzσ⟩
    · exact .inl (hSU h)
    · exact key h
    · rcases ha with ha | ⟨-, ha⟩
      · exact .inl (hU.2 a ha σ (hSU hσ) (Causal.Causality.mem_diamond.2 ⟨haz, τ.causality.le_of_lt hzσ⟩))
      · exact absurd ⟨σ, hσ, hP.lt_of_le_of_lt haz hzσ⟩
          (hS.not_mem_Iminus hm hmn hk hg hG.1 (Causal.Causality.Iplus_subset_Jplus ha))
  refine ⟨_, hpU', lt_of_le_of_ne (fun x hx ↦ (hmem x).2 (.inl hx)) fun e ↦ hpU (e ▸ hpU'), fun x hx ↦ ?_,
    hcv, Causal.Causality.GloballyHyperbolicOn.of_causallyConvexIn τ.causality_causallyArcConnected hG hcv,
    hS.of_causallyConvexIn hm hmn hk hg hG hcv fun x hx ↦ (hmem x).2 (.inl (hSU hx))⟩
  by_cases hxU : x ∈ U
  · exact .inl hxU
  · obtain ⟨h1, h2⟩ := ((hmem x).1 hx).resolve_left hxU
    exact .inr (hq ⟨⟨Causal.Precausality.mem_Jminus_singleton.2 (τ.causality.le_of_lt h1), hxU⟩,
      Causal.Causality.Iplus_subset_Jplus h2⟩)

/-- **The past form.** -/
theorem IsTimelikeCauchyOn.slice_past [PreconnectedSpace M] (hG : τ.causality.GloballyHyperbolic)
    (hSU : S ⊆ U) (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hS' : τ.IsTimelikeCauchyOn m U S)
    (hp : p ∈ frontier (U : Set M))
    (h310 : τ.causality.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jminus ⊤ S = {p})
    {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ U' : Opens M, p ∈ U' ∧ U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      τ.causality.CausallyConvexIn (U' : Set M) ⊤ ∧ τ.causality.GloballyHyperbolicOn U' ∧
      τ.IsTimelikeCauchyOn m U' S := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨U', h1, h2, h3, h4, h5, h6⟩ := (hS.reverse hm0).slice_future hm hmn hk hg
    (by rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hG) hSU (hS'.reverse hm0)
    hp (by rw [reverse_causality]; exact h310) hO
  rw [reverse_causality] at h4 h5
  exact ⟨U', h1, h2, h3, Causal.Causality.dual_causallyConvexIn.1 h4,
    Causal.Causality.dual_globallyHyperbolicOn.1 h5, by simpa using h6.reverse hm0⟩

end TimeOrientation

end Lorentz
