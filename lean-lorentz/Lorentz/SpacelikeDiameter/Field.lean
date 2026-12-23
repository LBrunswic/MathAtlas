import Lorentz.FlowChart
import Lorentz.AchronalOverlap
import Lorentz.C0Extension.Cauchy
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The maximal integral curves of a vector field on a manifold, and timelike curves of a continuous metric without end points

Target T-loc-spacelike-diameter-finite (`programme/roadmap.toml`; layer 3, model C0). No label is marked. Tools for Theorem 5.3 of Sbierski, arXiv
1507.00601, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

* `IsMaximalFlowLine T I c`: `c` over `I` is the maximal integral curve of `T` from `c(0)`. It exists for a smooth field on a Hausdorff manifold
  (`exists_isMaximalFlowLine`), and has no end point if `T` has no zero (`IsMaximalFlowLine.not_isEnd`).
* `TimeOrientation.exists_contMDiff_isFutureTimelike`: a time orientation of a continuous metric is given by a smooth field.
* `TimeOrientation.exists_isInextendibleTimelike_through_of_continuous`: an inextendible timelike curve through every point, for a **continuous**
  metric. No geodesic is used.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the manifold smooth, of finite dimension | ✓ carried |
| Hausdorff | ✓ carried, for the uniqueness of the integral curves; not in `not_isEnd` |
| second countable | ⚠ weakened: σ-compact, for the partition of unity only |
| connected | ⚠ weakened: not used |

## SCOPE (disclosed)

* No flow map is defined on the manifold: only its orbits, one at a time.
* The field is smooth; a field of class C¹ is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ## 1. The maximal integral curve of a vector field on a manifold -/

section Maximal

variable {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {I J : Set ℝ} {c γ : ℝ → M}

/-- `c`, over the open interval `I ∋ 0`, is the **maximal integral curve** of `T` from `c(0)`: every integral curve over an
open interval that starts at `c(0)` is a restriction of it. -/
structure IsMaximalFlowLine (T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (I : Set ℝ) (c : ℝ → M) : Prop where
  isOpen : IsOpen I
  ordConnected : I.OrdConnected
  zero_mem : (0 : ℝ) ∈ I
  integral : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) c T I
  maximal : ∀ (a b : ℝ) (γ : ℝ → M), a < 0 → 0 < b → IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ T (Ioo a b) → γ 0 = c 0 →
    Ioo a b ⊆ I ∧ EqOn γ c (Ioo a b)

/-- Two integral curves that agree near a time have the same property there. -/
theorem IsMIntegralCurveAt.congr_eventuallyEq {t : ℝ} (h : IsMIntegralCurveAt (I := 𝓘(ℝ, E)) c T t) (he : γ =ᶠ[𝓝 t] c) :
    IsMIntegralCurveAt (I := 𝓘(ℝ, E)) γ T t := by
  filter_upwards [h, he.eventuallyEq_nhds] with s hs hs'
  have h1 := hs.congr_of_eventuallyEq hs'
  have key : ∀ x y : M, x = y → HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (T y : E)) →
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (T x : E)) := by rintro x _ rfl h; exact h
  exact key _ _ hs'.eq_of_nhds h1

namespace IsMaximalFlowLine

/-- The maximality over any open interval that contains `0`. -/
theorem maximal' (h : IsMaximalFlowLine T I c) (hJ : IsOpen J) (hJo : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ T J) (h1 : γ 0 = c 0) : J ⊆ I ∧ EqOn γ c J := by
  have key : ∀ s ∈ J, ∃ a b, a < 0 ∧ 0 < b ∧ s ∈ Ioo a b ∧ Ioo a b ⊆ J := by
    intro s hs
    obtain ⟨ε, hε, h2⟩ := _root_.Metric.isOpen_iff.1 hJ _ h0
    obtain ⟨δ, hδ, h3⟩ := _root_.Metric.isOpen_iff.1 hJ _ hs
    have e1 : -(ε / 2) ∈ J := h2 (by rw [_root_.Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos] <;> linarith)
    have e2 : ε / 2 ∈ J := h2 (by rw [_root_.Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)
    have e3 : s - δ / 2 ∈ J := h3 (by
      rw [_root_.Metric.mem_ball, Real.dist_eq, show s - δ / 2 - s = -(δ / 2) by ring, abs_neg, abs_of_pos] <;> linarith)
    have e4 : s + δ / 2 ∈ J := h3 (by rw [_root_.Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)
    refine ⟨min (-(ε / 2)) (s - δ / 2), max (ε / 2) (s + δ / 2), (min_le_left _ _).trans_lt (by linarith),
      (show (0 : ℝ) < ε / 2 by linarith).trans_le (le_max_left _ _), ⟨(min_le_right _ _).trans_lt (by linarith),
        (show s < s + δ / 2 by linarith).trans_le (le_max_right _ _)⟩, Ioo_subset_Icc_self.trans (hJo.out ?_ ?_)⟩
    · rcases min_choice (-(ε / 2)) (s - δ / 2) with h | h <;> rw [h] <;> assumption
    · rcases max_choice (ε / 2) (s + δ / 2) with h | h <;> rw [h] <;> assumption
  constructor
  · intro s hs
    obtain ⟨a, b, ha, hb, h2, h3⟩ := key s hs
    exact (h.maximal a b γ ha hb (hγ.mono h3) h1).1 h2
  · intro s hs
    obtain ⟨a, b, ha, hb, h2, h3⟩ := key s hs
    exact (h.maximal a b γ ha hb (hγ.mono h3) h1).2 h2

/-- Run backwards, a maximal integral curve of `T` is one of `-T`. -/
theorem neg (h : IsMaximalFlowLine T I c) : IsMaximalFlowLine ((-1 : ℝ) • T) (-I) (fun s ↦ c (-s)) where
  isOpen := h.isOpen.preimage continuous_neg
  ordConnected := ⟨fun x hx y hy z hz ↦ h.ordConnected.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  zero_mem := by simpa using h.zero_mem
  integral := by
    have h1 := h.integral.comp_mul (-1)
    have e1 : {t : ℝ | t * -1 ∈ I} = -I := by ext t; simp
    have e2 : (c ∘ fun t : ℝ ↦ t * -1) = fun s ↦ c (-s) := by ext t; simp
    rwa [e1, e2] at h1
  maximal a b γ ha hb hγ h0 := by
    have h1 := hγ.comp_mul (-1)
    have e1 : {t : ℝ | t * -1 ∈ Ioo a b} = Ioo (-b) (-a) := by
      ext t; simp only [mem_setOf_eq, mem_Ioo]; constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
    have e2 : ((-1 : ℝ) • (-1 : ℝ) • T) = T := by rw [smul_smul]; norm_num
    rw [e1, e2] at h1
    obtain ⟨h2, h3⟩ := h.maximal (-b) (-a) _ (by linarith) (by linarith) h1 (by simpa using h0)
    refine ⟨fun s hs ↦ h2 ⟨by linarith [hs.2], by linarith [hs.1]⟩, fun s hs ↦ ?_⟩
    have := h3 (x := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa using this

/-- **A maximal integral curve of a field without zeros has no future end point.** `hbox` gives a flow chart at each point. -/
theorem not_isFutureEnd (h : IsMaximalFlowLine T I c) {d : ℕ}
    (hbox : ∀ p : M, ∃ (Δ ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)), IsFlowChart T ∞ Δ ε p φ) (y : M) :
    ¬ IsFutureEnd I c y := by
  intro hy
  obtain ⟨Δ, ε, φ, hφ⟩ := hbox y
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hΔ := hφ.pos_time
  obtain ⟨t, ht, h1⟩ := hy (φ.source ∩ φ ⁻¹' {x | |x 0| < Δ / 2}) (φ.isOpen_inter_preimage
    (isOpen_lt (by fun_prop) continuous_const) |>.mem_nhds ⟨hφ.mem_source, by
      change |φ y 0| < Δ / 2; rw [hφ.centred]; simpa using by linarith⟩)
  have hJo : (I ∩ Ici t).OrdConnected := h.ordConnected.inter ordConnected_Ici
  obtain ⟨k, y', hy', h2⟩ := hφ.exists_eq_flowPoint hn hJo (h.integral.mono inter_subset_left)
    (fun s hs ↦ (h1 s hs.1 hs.2).1) ⟨t, ht, self_mem_Ici⟩
  have h3 : ∀ s ∈ I, t ≤ s → |s + k| < Δ / 2 := fun s hs hts ↦ by
    obtain ⟨h4, h5⟩ := h2 s ⟨hs, hts⟩
    have h6 : |φ (c s) 0| < Δ / 2 := (h1 s hs hts).2
    rwa [h5, φ.right_inv (hφ.mem_target.2 (flowPoint_mem h4 hy')), flowPoint_zero] at h6
  -- a later time `t₁ ≥ 0`
  obtain ⟨t₁, ht₁, h4⟩ : ∃ t₁ ∈ I, max t 0 < t₁ := by
    have h5 : max t 0 ∈ I := by rcases max_choice t 0 with h | h' <;> simp only [*]; exact h.zero_mem
    obtain ⟨ε, hε, h6⟩ := _root_.Metric.isOpen_iff.1 h.isOpen _ h5
    exact ⟨max t 0 + ε / 2, h6 (by rw [_root_.Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith), by linarith⟩
  have ht1 : t < t₁ := (le_max_left _ _).trans_lt h4
  have h01 : 0 < t₁ := (le_max_right _ _).trans_lt h4
  have h5 := abs_lt.1 (h3 t₁ ht₁ ht1.le)
  -- the integral curve continued in the chart
  set δ : ℝ → M := fun s ↦ φ.symm (flowPoint (s + k) y') with hδ
  have hδi : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) δ T (Ioo (-Δ - k) (Δ - k)) := by
    have h6 := (hφ.isMIntegralCurveOn hn hy').comp_add k
    have e1 : {s : ℝ | s + k ∈ Ioo (-Δ) Δ} = Ioo (-Δ - k) (Δ - k) := by
      ext s; simp only [mem_setOf_eq, mem_Ioo]; constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
    rwa [e1] at h6
  obtain ⟨a, ha, haI⟩ : ∃ a < 0, Ioc a 0 ⊆ I := by
    obtain ⟨ε, hε, h6⟩ := _root_.Metric.isOpen_iff.1 h.isOpen _ h.zero_mem
    refine ⟨-ε, by linarith, fun s hs ↦ h6 ?_⟩
    rw [_root_.Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs.1, by linarith [hs.2]⟩
  have haI' : ∀ s, a < s → s ≤ t₁ → s ∈ I := fun s hs hs' ↦ by
    rcases le_total s 0 with h | h'
    exacts [haI ⟨hs, h⟩, h.ordConnected.out h.zero_mem ht₁ ⟨h', hs'⟩]
  set γ : ℝ → M := fun s ↦ if s < t₁ then c s else δ s with hγ
  have hγi : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ T (Ioo a (Δ - k)) := by
    refine IsMIntegralCurveAt.isMIntegralCurveOn fun s hs ↦ ?_
    rcases lt_or_ge s t₁ with h6 | h6
    · refine IsMIntegralCurveAt.congr_eventuallyEq
        (h.integral.isMIntegralCurveAt (h.isOpen.mem_nhds (haI' s hs.1 h6.le))) ?_
      filter_upwards [Iio_mem_nhds h6] with r hr
      exact if_pos hr
    · refine IsMIntegralCurveAt.congr_eventuallyEq
        (hδi.isMIntegralCurveAt (Ioo_mem_nhds (by linarith [h5.1]) hs.2)) ?_
      filter_upwards [Ioi_mem_nhds (ht1.trans_le h6), Ioi_mem_nhds hs.1] with r hr hr'
      by_cases h7 : r < t₁
      · rw [hγ]; simp only [h7, if_true]
        exact (h2 r ⟨haI' r hr' h7.le, mem_Ici.2 (mem_Ioi.1 hr).le⟩).2
      · exact if_neg h7
  have h6 := (h.maximal a (Δ - k) γ ha (by linarith [h5.2]) hγi (if_pos h01)).1
    (show Δ - k - Δ / 4 ∈ Ioo a (Δ - k) from ⟨by linarith [h5.2], by linarith⟩)
  have h7 := (abs_lt.1 (h3 _ h6 (by linarith [h5.2]))).2
  linarith

end IsMaximalFlowLine

/-- A smooth field without zeros on a smooth manifold has a smooth flow chart at each point (`exists_isFlowChart`, `n = ∞`). -/
theorem exists_isFlowChart_of_smooth [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] {d : ℕ} (hd : finrank ℝ E = d + 1)
    (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M))) (h0 : ∀ x, T x ≠ 0)
    (p : M) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ (Δ ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)), IsFlowChart T ∞ Δ ε p φ ∧ φ.source ⊆ N := by
  haveI : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  haveI : IsManifold 𝓘(ℝ, E) (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by simpa using ‹IsManifold 𝓘(ℝ, E) ∞ M›
  exact exists_isFlowChart hd (n := ⊤) (by simp) isOpen_univ hT.contMDiffOn (mem_univ p) (h0 p) hN

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Maximal integral curves exist**, for a smooth field on a Hausdorff manifold. -/
theorem exists_isMaximalFlowLine (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (p : M) : ∃ I c, IsMaximalFlowLine T I c ∧ c 0 = p := by
  classical
  haveI : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hT1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)) := hT.of_le (by simp)
  let P : ℝ → ℝ → ℝ → (ℝ → M) → Prop := fun s a b γ ↦ a < 0 ∧ 0 < b ∧ s ∈ Ioo a b ∧ γ 0 = p ∧
    IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ T (Ioo a b)
  let I : Set ℝ := {s | ∃ a b γ, P s a b γ}
  let c : ℝ → M := fun s ↦ if h : ∃ a b γ, P s a b γ then h.choose_spec.choose_spec.choose s else p
  have key : ∀ a b γ, a < 0 → 0 < b → γ 0 = p → IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ T (Ioo a b) →
      Ioo a b ⊆ I ∧ EqOn γ c (Ioo a b) := by
    intro a b γ ha hb h0 hγ
    have h1 : ∀ s ∈ Ioo a b, ∃ a b γ, P s a b γ := fun s hs ↦ ⟨a, b, γ, ha, hb, hs, h0, hγ⟩
    refine ⟨h1, fun s hs ↦ ?_⟩
    have h2 := h1 s hs
    obtain ⟨ha', hb', hs', h0', hγ'⟩ := h2.choose_spec.choose_spec.choose_spec
    set a' := h2.choose
    set b' := h2.choose_spec.choose
    set γ' := h2.choose_spec.choose_spec.choose with hγ'def
    have h3 : c s = γ' s := dif_pos h2
    rw [h3]
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (a := max a a') (b := min b b') (t₀ := 0)
      ⟨max_lt ha ha', lt_min hb hb'⟩ hT1 (hγ.mono (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)))
      (hγ'.mono (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _))) (h0.trans h0'.symm)
      ⟨max_lt hs.1 hs'.1, lt_min hs.2 hs'.2⟩
  -- a first integral curve
  obtain ⟨a₀, b₀, γ₀, ha₀, hb₀, h0₀, hγ₀⟩ : ∃ a b γ, a < 0 ∧ 0 < b ∧ γ 0 = p ∧ IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ T (Ioo a b) := by
    obtain ⟨γ, h1, h2⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (I := 𝓘(ℝ, E)) (t₀ := 0) hT1.contMDiffAt (x₀ := p)
    obtain ⟨ε, hε, h3⟩ := isMIntegralCurveAt_iff'.1 h2
    rw [Real.ball_eq_Ioo] at h3
    exact ⟨0 - ε, 0 + ε, γ, by linarith, by linarith, h1, h3⟩
  have h0I : (0 : ℝ) ∈ I := (key _ _ _ ha₀ hb₀ h0₀ hγ₀).1 ⟨ha₀, hb₀⟩
  have hc0 : c 0 = p := ((key _ _ _ ha₀ hb₀ h0₀ hγ₀).2 ⟨ha₀, hb₀⟩).symm.trans h0₀
  refine ⟨I, c, ⟨?_, ?_, h0I, ?_, fun a b γ ha hb hγ h0 ↦ key a b γ ha hb (h0.trans hc0) hγ⟩, hc0⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro s ⟨a, b, γ, ha, hb, hs, h0, hγ⟩
    exact mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (key a b γ ha hb h0 hγ).1
  · refine ordConnected_of_uIcc_subset_left (x := 0) ?_
    rintro s ⟨a, b, γ, ha, hb, hs, h0, hγ⟩
    exact (ordConnected_Ioo.uIcc_subset ⟨ha, hb⟩ hs).trans (key a b γ ha hb h0 hγ).1
  · refine IsMIntegralCurveAt.isMIntegralCurveOn ?_
    rintro s ⟨a, b, γ, ha, hb, hs, h0, hγ⟩
    refine IsMIntegralCurveAt.congr_eventuallyEq (hγ.isMIntegralCurveAt (Ioo_mem_nhds hs.1 hs.2)) ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact ((key a b γ ha hb h0 hγ).2 hr).symm

omit [T2Space M] in
/-- **The maximal integral curves of a smooth field without zeros have no end point.** -/
theorem IsMaximalFlowLine.not_isEnd (h : IsMaximalFlowLine T I c)
    (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M))) (h0 : ∀ x, T x ≠ 0) (y : M) :
    ¬ IsFutureEnd I c y ∧ ¬ IsPastEnd I c y := by
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := by
    haveI : Nontrivial E := ⟨⟨(T y : E), 0, h0 y⟩⟩
    exact ⟨finrank ℝ E - 1, by have := finrank_pos (R := ℝ) (M := E); omega⟩
  haveI : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  constructor
  · exact h.not_isFutureEnd (d := d) (fun p ↦ by
      obtain ⟨Δ, ε, φ, h, -⟩ := exists_isFlowChart_of_smooth hd hT h0 p univ_mem; exact ⟨Δ, ε, φ, h⟩) y
  · have hT' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, ((-1 : ℝ) • T) x⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
      ContMDiff.const_smul_section (V := TangentSpace 𝓘(ℝ, E)) (a := (-1 : ℝ)) hT
    rw [← isFutureEnd_neg]
    exact h.neg.not_isFutureEnd (d := d) (fun p ↦ by
      obtain ⟨Δ, ε, φ, h, -⟩ := exists_isFlowChart_of_smooth hd hT' (fun x h ↦ h0 x (by simpa using h)) p univ_mem
      exact ⟨Δ, ε, φ, h⟩) y

end Maximal

/-! ## 2. Timelike curves of a continuous metric without end points -/

namespace TimeOrientation

variable [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {τ : TimeOrientation g}

/-- **A time orientation of a continuous metric is given by a smooth field**, on a Hausdorff, second countable manifold of
finite dimension. (For an open subset of a vector space: `exists_contDiffOn_isFutureTimelike`.) -/
theorem exists_contMDiff_isFutureTimelike [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (τ : TimeOrientation g) : ∃ T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧ ∀ x, τ.IsFutureTimelike (T x) := by
  haveI : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using ‹IsManifold 𝓘(ℝ, E) ∞ M›
  haveI : ContMDiffVectorBundle ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type u) 𝓘(ℝ, E) := TangentBundle.contMDiffVectorBundle
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, E) (F_fiber := E)
    (TangentSpace 𝓘(ℝ, E) : M → Type u) (fun x ↦ {v | τ.IsFutureTimelike v}) (fun x ↦ τ.convex_isFutureTimelike x) fun x₀ ↦ by
      obtain ⟨U, hU, h1⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) 𝓘(ℝ, E) E (τ.field x₀)
      have h2 := (h1.continuousOn x₀ (mem_of_mem_nhds hU)).continuousAt hU
      have h3 : ∀ᶠ y in 𝓝 x₀, τ.IsFutureTimelike (FiberBundle.extend E (τ.field x₀) y) := by
        refine h2.eventually (τ.isOpen_isFutureTimelike.mem_nhds ?_)
        change τ.IsFutureTimelike (FiberBundle.extend E (τ.field x₀) x₀)
        rw [FiberBundle.extend_apply_self]
        exact τ.isFutureTimelike_field x₀
      exact ⟨_, inter_mem hU h3, _, h1.mono inter_subset_left, fun y hy ↦ hy.2⟩
  exact ⟨s, s.contMDiff, hs⟩

/-- The integral curves of a smooth future timelike field are timelike curves, piecewise smooth (in fact smooth). -/
theorem isPiecewiseTimelike_of_isMIntegralCurveOn [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hF : ∀ x, τ.IsFutureTimelike (T x)) {I : Set ℝ} (hI : IsOpen I) (hIo : I.OrdConnected) {c : ℝ → M}
    (hc : IsMIntegralCurveOn (I := 𝓘(ℝ, E)) c T I) : τ.IsPiecewiseTimelike ∞ I c := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h0 : ∀ x, T x ≠ 0 := fun x ↦ (hF x).1.isCausalVector.1
  have hsm : ∀ t ∈ I, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c t := by
    intro t ht
    obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := by
      haveI : Nontrivial E := ⟨⟨(T (c t) : E), 0, h0 _⟩⟩
      exact ⟨finrank ℝ E - 1, by have := finrank_pos (R := ℝ) (M := E); omega⟩
    obtain ⟨Δ, ε, φ, hφ, -⟩ := exists_isFlowChart_of_smooth hd hT h0 (c t) univ_mem
    have h1 : I ∩ c ⁻¹' φ.source ∈ 𝓝 t := inter_mem (hI.mem_nhds ht)
      ((hc.continuousOn.continuousAt (hI.mem_nhds ht)).preimage_mem_nhds (φ.open_source.mem_nhds hφ.mem_source))
    obtain ⟨δ, hδ, h2⟩ := _root_.Metric.mem_nhds_iff.1 h1
    rw [Real.ball_eq_Ioo] at h2
    obtain ⟨k, y, hy, h3⟩ := hφ.exists_eq_flowPoint hn ordConnected_Ioo (hc.mono fun s hs ↦ (h2 hs).1) (fun s hs ↦ (h2 hs).2)
      ⟨t, by linarith, by linarith⟩
    have htm : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
    have h4 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s ↦ φ.symm (flowPoint (s + k) y)) t := by
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, CoordSpace d)) t (hφ.contMDiffOn_symm.contMDiffAt
        (φ.open_target.mem_nhds (hφ.mem_target.2 (flowPoint_mem (h3 t htm).1 hy)))) ?_
      refine contMDiffAt_iff_contDiffAt.2 ?_
      have h5 : (fun s : ℝ ↦ flowPoint (s + k) y) = fun s ↦ flowPoint 0 y + (s + k) • stdVec 0 := by
        ext1 s; rw [← flowPoint_add, zero_add]
      rw [h5]; fun_prop
    exact h4.congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds htm.1 htm.2] with s hs using (h3 s hs).2)
  have hseg : ∀ a ∈ I, ∀ b ∈ I, a < b → τ.IsTimelikeSegment ∞ c a b := fun a ha b hb hab ↦ by
    have hsub := hIo.out ha hb
    refine ⟨fun t ht ↦ (hsm t (hsub ht)).contMDiffWithinAt, fun t ht ↦ ?_⟩
    have h1 := Metric.velocityOn_of_hasMFDerivWithinAt (E := E) (w := (T (c t) : E)) (uniqueDiffOn_Icc hab t ht)
      (((hc t (hsub ht)).mono hsub).congr_mfderiv (by ext; simp))
    exact (iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := c t) q) h1)).2 (hF (c t))
  exact ⟨hIo, fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r hr t ht hrt⟩,
    fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t ht r hr hrt⟩⟩

theorem _root_.Lorentz.IsMaximalFlowLine.isInextendibleTimelike [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hF : ∀ x, τ.IsFutureTimelike (T x)) {I : Set ℝ} {c : ℝ → M} (h : IsMaximalFlowLine T I c) :
    τ.IsInextendibleTimelike ∞ ⊤ I c :=
  have h0 : ∀ x, T x ≠ 0 := fun x ↦ (hF x).1.isCausalVector.1
  { toIsPiecewiseTimelike := isPiecewiseTimelike_of_isMIntegralCurveOn hT hF h.isOpen h.ordConnected h.integral
    nonempty := ⟨0, h.zero_mem⟩
    mapsTo := fun _ _ ↦ trivial
    not_isFutureEnd := fun y _ ↦ (h.not_isEnd hT h0 y).1
    not_isPastEnd := fun y _ ↦ (h.not_isEnd hT h0 y).2 }

/-- **An inextendible timelike curve through every point, for a continuous metric.** (For a C² metric:
`exists_isInextendibleTimelike_through`, by geodesics.) -/
theorem exists_isInextendibleTimelike_through_of_continuous [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SigmaCompactSpace M] (τ : TimeOrientation g) (x : M) : ∃ I c, τ.IsInextendibleTimelike ∞ ⊤ I c ∧ 0 ∈ I ∧ c 0 = x := by
  obtain ⟨T, hT, hF⟩ := τ.exists_contMDiff_isFutureTimelike
  obtain ⟨I, c, h, h0⟩ := exists_isMaximalFlowLine hT x
  exact ⟨I, c, h.isInextendibleTimelike hT hF, h.zero_mem, h0⟩

end TimeOrientation

end Lorentz
