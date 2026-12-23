import Lorentz.ExtendIsometry.TimelikeCurves
import Lorentz.ConvexCausality

/-!
# Maximal timelike geodesics, and an inextendible timelike curve through related points

Target T-loc-vacuum-rigid-germ (`programme/roadmap.toml`; layer 3). No label is marked.

* `Metric.geodesicTimes g x v`: the `t` with `t v` in the domain of `exp`. `Metric.isGeodesicOn_geodesicTimes`: it is
  an open interval, on which `t ↦ exp (t v)` is a geodesic: **the maximal geodesic**.
* `Metric.not_isFutureEnd_geodesicTimes`, `not_isPastEnd_geodesicTimes`: **for `v ≠ 0` it has no end point**
  (O'Neill, Ch. 5, Lemma 8; number from memory). In a convex neighbourhood of an end point `y` the velocity
  from `γ(s₀)` towards `γ(s)` is `(s - s₀) γ'(s₀)`, which tends to the velocity towards `y`: so `sup` is finite, and
  the geodesic goes on beyond it.
* `TimeOrientation.isTimelikeSegment_of_isGeodesicOn`: a geodesic is C^m, for a C^n metric, `m + 1 ≤ n`.
* `TimeOrientation.exists_isPiecewiseTimelike_of_lt`: `x ≪_W y` by a curve of `W` made of timelike geodesics, so
  piecewise C^m; for a smooth metric `≪` is the same with piecewise smooth curves.
* `TimeOrientation.exists_isInextendibleTimelike_through`, `exists_isInextendibleTimelike_of_lt_of_lt`: **an
  inextendible timelike curve, piecewise C^m, through any point, and through any `x ≪ y ≪ z`.**

## Hypothesis checklist

| hypothesis | here |
|---|---|
| smooth | ⚠ weakened: C^n metric on a C^{n+1} manifold, `m + 1 ≤ n`, `m ≠ 0` |
| Hausdorff, finite dimension | ✓ carried (finite dimension not used before the end points) |
| second countable, connected | ⚠ weakened: not used |

## SCOPE (disclosed)

* Not here: null geodesics (`Lorentz.NullGeodesic`), and `≤` with piecewise smooth curves
  (`Lorentz.SmoothCausal.SmoothCurves`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff Interval

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable {g : Metric E M} {x : M} {v : TangentSpace 𝓘(ℝ, E) x}

/-- The times up to which the geodesic of initial velocity `v` exists. -/
def geodesicTimes (g : Metric E M) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : Set ℝ :=
  {t | (⟨x, t • v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain}

/-- The maximal geodesic of `-v` is the one of `v` run backwards. -/
theorem geodesicTimes_neg : g.geodesicTimes x (-v) = -g.geodesicTimes x v := by
  ext t
  change (⟨x, t • (-v)⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ↔
    (⟨x, (-t) • v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain
  rw [smul_neg, neg_smul]

section

variable [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] (hg : g.IsCkMetric 2)
include hg

theorem zero_mem_geodesicTimes : (0 : ℝ) ∈ g.geodesicTimes x v := by
  change (⟨x, (0 : ℝ) • v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain
  rw [zero_smul]; exact (exp_zero hg x).1

theorem isOpen_geodesicTimes : IsOpen (g.geodesicTimes x v) :=
  (isOpen_expDomain hg).preimage ((continuous_smul_tangentBundle (E := E) (M := M)).comp
    ((continuous_const (y := (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M))).prodMk (continuous_id (X := ℝ))))

/-- **A vector of the domain of `exp` is the velocity of a geodesic on an open interval** containing `0` and
the time. -/
theorem exists_isGeodesicOn_open {T : ℝ} (hT : T ∈ g.geodesicTimes x v) (hT0 : T ≠ 0) :
    ∃ (J : Set ℝ) (c : ℝ → M), IsOpen J ∧ J.OrdConnected ∧ 0 ∈ J ∧ T ∈ J ∧ g.IsGeodesicOn c J ∧
      (⟨c 0, velocityOn c J 0⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨x, v⟩ := by
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M := IsManifold.chart_mem_maximalAtlas x
  have he1 : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas x
  obtain ⟨e, -, W, Ψ, hΨ, hW⟩ := exists_isFlowRead_of_mem (m := 1) one_ne_zero (n := 2) (k := 3)
    (by norm_num) (by norm_num) hg (p := ⟨x, T • v⟩) hT he (mem_chart_source E x)
  obtain ⟨J, c, hJ, hJo, h0, h1, hc, hv, -⟩ := hΨ.geodesic _ hW
  rw [vecOf_coordVec he1 (mem_chart_source E x)] at hv
  have h2 := hc.comp_affine T⁻¹ 0
  have hopen : IsOpen ((fun s ↦ T⁻¹ * s + 0) ⁻¹' J) := hJ.preimage (by fun_prop)
  have h00 : (0 : ℝ) ∈ (fun s ↦ T⁻¹ * s + 0) ⁻¹' J := by simpa using h0
  refine ⟨_, _, hopen, ?_, h00, by simpa [hT0] using h1, h2, ?_⟩
  · refine ⟨fun a ha b hb z hz ↦ ?_⟩
    have h3 : [[T⁻¹ * a + 0, T⁻¹ * b + 0]] ⊆ J := hJo.uIcc_subset ha hb
    refine h3 ?_
    rcases le_total 0 T⁻¹ with h4 | h4
    · exact mem_uIcc.2 (.inl ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩)
    · exact mem_uIcc.2 (.inr ⟨by nlinarith [hz.2], by nlinarith [hz.1]⟩)
  · have h3 := velocityOn_comp_affine hc hJ.uniqueDiffOn T⁻¹ 0 (s := 0) h00
      (hopen.uniqueDiffOn 0 h00)
    refine (tangentBundle_mk_eq (E := E) rfl h3).trans ?_
    have h4 := hv
    have key : ∀ r : ℝ, r = 0 → (⟨c r, T⁻¹ • velocityOn c J r⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨x, v⟩ := by
      rintro r rfl
      obtain ⟨h5, h6⟩ := TotalSpace.mk.inj h4
      refine tangentBundle_mk_eq (E := E) h5 ?_
      have h7 : (velocityOn c J 0 : E) = T • (v : E) := eq_of_heq h6
      change T⁻¹ • (velocityOn c J 0 : E) = (v : E)
      rw [h7]
      exact inv_smul_smul₀ hT0 (v : E)
    exact key _ (by simp)

/-- **The maximal geodesic**: `t ↦ exp (t v)` is a geodesic on the open interval `geodesicTimes`, of initial
velocity `v`. -/
theorem isGeodesicOn_geodesicTimes : (g.geodesicTimes x v).OrdConnected ∧
    g.IsGeodesicOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) (g.geodesicTimes x v) ∧
    (⟨g.exp ⟨x, (0 : ℝ) • v⟩, velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) (g.geodesicTimes x v) 0⟩ :
      TangentBundle 𝓘(ℝ, E) M) = ⟨x, v⟩ := by
  -- on the interval of any geodesic with this initial velocity
  have key : ∀ (J : Set ℝ) (c : ℝ → M), IsOpen J → J.OrdConnected → 0 ∈ J → g.IsGeodesicOn c J →
      (⟨c 0, velocityOn c J 0⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨x, v⟩ →
      J ⊆ g.geodesicTimes x v ∧ EqOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) c J := by
    intro J c hJ hJo h0 hc hv
    obtain ⟨h5, h6⟩ := TotalSpace.mk.inj hv
    have h7 : ∀ t : ℝ, (⟨c 0, t • velocityOn c J 0⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨x, t • v⟩ :=
      fun t ↦ tangentBundle_mk_eq (E := E) h5 (congrArg (fun a : E ↦ t • a) (eq_of_heq h6))
    have h8 : ∀ t ∈ J, _ := fun t ht ↦ hc.exp_smul hg hJo hJ.uniqueDiffOn h0 ht
    simp only [h7] at h8
    exact ⟨fun t ht ↦ (h8 t ht).1, fun t ht ↦ (h8 t ht).2⟩
  have hD := isOpen_geodesicTimes hg (x := x) (v := v)
  have hloc : ∀ T ∈ g.geodesicTimes x v, ∃ J, IsOpen J ∧ 0 ∈ J ∧ T ∈ J ∧ J ⊆ g.geodesicTimes x v ∧
      J.OrdConnected ∧ g.IsGeodesicOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) J ∧
      (⟨g.exp ⟨x, (0 : ℝ) • v⟩, velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) J 0⟩ :
        TangentBundle 𝓘(ℝ, E) M) = ⟨x, v⟩ := by
    -- a time different from `0`, whose interval contains `T`
    have h1 : ∀ T ∈ g.geodesicTimes x v, T ≠ 0 → ∃ J, IsOpen J ∧ 0 ∈ J ∧ T ∈ J ∧
        J ⊆ g.geodesicTimes x v ∧ J.OrdConnected ∧
        g.IsGeodesicOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) J ∧
        (⟨g.exp ⟨x, (0 : ℝ) • v⟩, velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) J 0⟩ :
          TangentBundle 𝓘(ℝ, E) M) = ⟨x, v⟩ := by
      intro T hT hT0
      obtain ⟨J, c, hJ, hJo, h0, h1, hc, hv⟩ := exists_isGeodesicOn_open hg hT hT0
      obtain ⟨h2, h3⟩ := key J c hJ hJo h0 hc hv
      exact ⟨J, hJ, h0, h1, h2, hJo, hc.congr h3, (tangent_congr h3 h0).trans hv⟩
    intro T hT
    rcases eq_or_ne T 0 with rfl | hT0
    · obtain ⟨ε, hε, hball⟩ := _root_.Metric.isOpen_iff.1 hD 0 hT
      have h2 : ε / 2 ∈ g.geodesicTimes x v := hball (by
        rw [_root_.Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
      obtain ⟨J, hJ, h0, -, h3⟩ := h1 _ h2 (by positivity)
      exact ⟨J, hJ, h0, h0, h3⟩
    · exact h1 T hT hT0
  refine ⟨⟨fun a ha b hb z hz ↦ ?_⟩, fun T hT ↦ ?_, ?_⟩
  · rcases le_total 0 z with h | h
    · obtain ⟨J, -, h0, h1, h2, h3, -⟩ := hloc b hb
      exact h2 (h3.out h0 h1 ⟨h, hz.2⟩)
    · obtain ⟨J, -, h0, h1, h2, h3, -⟩ := hloc a ha
      exact h2 (h3.out h1 h0 ⟨hz.1, h⟩)
  · obtain ⟨J, hJ, -, h1, -, -, h3, -⟩ := hloc T hT
    exact h3.of_isOpen_subset hJ h1
  · obtain ⟨J, hJ, h0, -, h2, -, -, h4⟩ := hloc 0 (zero_mem_geodesicTimes hg)
    rw [← h4]
    exact tangentBundle_mk_eq (E := E) rfl (velocityOn_of_isOpen_subset hJ h2 h0).symm

/-- **The maximal geodesic of a vector `v ≠ 0` has no future end point** (O'Neill, Lemma 5.8), in finite
dimension. -/
theorem not_isFutureEnd_geodesicTimes [FiniteDimensional ℝ E] (hv : v ≠ 0) (y : M) :
    ¬ IsFutureEnd (g.geodesicTimes x v) (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) y := by
  intro hy
  obtain ⟨hDo, hc, hc0⟩ := isGeodesicOn_geodesicTimes hg (x := x) (v := v)
  have hD := isOpen_geodesicTimes hg (x := x) (v := v)
  have h0D := zero_mem_geodesicTimes hg (x := x) (v := v)
  set D := g.geodesicTimes x v with hDdef
  set c : ℝ → M := fun t ↦ g.exp ⟨x, t • v⟩ with hcdef
  -- a convex neighbourhood of `y`
  obtain ⟨V, -, hyV, -, w, hw⟩ := exists_isConvexNormal (m := 1) one_ne_zero (n := 2) (k := 3)
    (by norm_num) (by norm_num) hg (x₀ := y) univ_mem
  obtain ⟨s₀, hs₀, hs₀V⟩ := hy V (hw.isOpen.mem_nhds hyV)
  have hcs : c s₀ ∈ V := hs₀V s₀ hs₀ le_rfl
  set u : E := velocityOn c D s₀ with hu
  have hu0 : u ≠ 0 := by
    intro h
    have h1 := (hc.velocityOn_eq_zero_iff (hg.of_le (by norm_num)) hDo hs₀ h0D).1 h
    obtain ⟨-, h2⟩ := TotalSpace.mk.inj hc0
    exact hv ((eq_of_heq h2).symm.trans h1)
  -- the velocity towards the later points
  have hw1 : ∀ s ∈ D, s₀ < s → (w (c s₀) (c s) : E) = (s - s₀) • u := by
    intro s hs hss
    have hk : 0 < s - s₀ := by linarith
    have h1 := hc.comp_affine (s - s₀) s₀
    have hsub : Icc (0 : ℝ) 1 ⊆ (fun r ↦ (s - s₀) * r + s₀) ⁻¹' D := fun r hr ↦
      hDo.out hs₀ hs ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    have hopen : IsOpen ((fun r ↦ (s - s₀) * r + s₀) ⁻¹' D) := hD.preimage (by fun_prop)
    have h2 := hw.velocity_eq _ (h1.mono hsub) fun r hr ↦
      hs₀V _ (hsub hr) (by nlinarith [hr.1])
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h3 := h1.velocityOn_mono hopen.uniqueDiffOn hsub h00 (uniqueDiffOn_Icc_zero_one 0 h00)
    have h4 := velocityOn_comp_affine hc hD.uniqueDiffOn (s - s₀) s₀ (s := 0) (hsub h00)
      (hopen.uniqueDiffOn 0 (hsub h00))
    have h5 : (w (c ((s - s₀) * 0 + s₀)) (c ((s - s₀) * 1 + s₀)) : E) =
        (s - s₀) • (velocityOn c D ((s - s₀) * 0 + s₀) : E) :=
      (congrArg (fun a : E ↦ a) h2).symm.trans ((congrArg (fun a : E ↦ a) h3).trans h4)
    have e1 : (s - s₀) * 0 + s₀ = s₀ := by ring
    have e2 : (s - s₀) * 1 + s₀ = s := by ring
    rwa [e1, e2] at h5
  -- continuity at `y`
  have hcont : ContinuousAt (fun z ↦ (w (c s₀) z : E)) y :=
    ((hw.contMDiffOn_right hcs).continuousOn y hyV).continuousAt (hw.isOpen.mem_nhds hyV)
  obtain ⟨wy, hwy0⟩ : ∃ wy : E, wy = w (c s₀) y := ⟨_, rfl⟩
  have hlim : ∀ O ∈ 𝓝 wy, ∃ t ∈ D, s₀ ≤ t ∧ ∀ s ∈ D, t < s → (s - s₀) • u ∈ O := by
    intro O hO
    rw [hwy0] at hO
    obtain ⟨t, ht, h1⟩ := hy _ (hcont hO)
    refine ⟨max t s₀, by rcases max_choice t s₀ with h | h <;> rw [h] <;> assumption,
      le_max_right _ _, fun s hs hts ↦ ?_⟩
    rw [← hw1 s hs ((le_max_right _ _).trans_lt hts)]
    exact h1 s hs ((le_max_left _ _).trans hts.le)
  -- there is always a later time
  have hlater : ∀ t ∈ D, ∃ s ∈ D, t < s := fun t ht ↦ by
    obtain ⟨ε, hε, hball⟩ := _root_.Metric.isOpen_iff.1 hD t ht
    refine ⟨t + ε / 2, hball ?_, by linarith⟩
    rw [_root_.Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  have hu1 : 0 < ‖u‖ := norm_pos_iff.2 hu0
  by_cases hbdd : BddAbove D
  · -- the time `b = sup D` is reached
    set b := sSup D with hb
    have hub : ∀ t ∈ D, t ≤ b := fun t ht ↦ le_csSup hbdd ht
    have hbD : b ∉ D := fun h ↦ by
      obtain ⟨s, hs, hbs⟩ := hlater b h
      exact absurd (hub s hs) (not_le.2 hbs)
    have hs₀b : s₀ < b := lt_of_le_of_ne (hub s₀ hs₀) fun h ↦ hbD (h ▸ hs₀)
    have hwy : wy = (b - s₀) • u := by
      by_contra hne
      obtain ⟨A, B, hA, hB, hyA, hbB, hAB⟩ := t2_separation hne
      obtain ⟨t, ht, hts, h1⟩ := hlim A (hA.mem_nhds hyA)
      have h2 : ∀ᶠ s in 𝓝 b, (s - s₀) • u ∈ B :=
        (by fun_prop : Continuous fun s : ℝ ↦ (s - s₀) • u).continuousAt (hB.mem_nhds hbB)
      obtain ⟨ε, hε, hball⟩ := _root_.Metric.eventually_nhds_iff_ball.1 h2
      obtain ⟨t', ht', htt'⟩ := hlater t ht
      obtain ⟨s, hs, hbs⟩ := exists_lt_of_lt_csSup ⟨s₀, hs₀⟩ (show b - ε < sSup D by linarith)
      have h3 : max s t' ∈ D := by rcases max_choice s t' with h | h <;> rw [h] <;> assumption
      refine Set.disjoint_left.1 hAB (h1 _ h3 (htt'.trans_le (le_max_right _ _))) (hball _ ?_)
      rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_left s t'], by linarith [hub _ h3]⟩
    have hT : (b - s₀) ∈ g.geodesicTimes (c s₀) u := by
      change (⟨c s₀, (b - s₀) • u⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain
      rw [← hwy, hwy0]; exact (hw.exp_eq _ hcs y hyV).1
    obtain ⟨J, γ, hJ, hJo, h0J, hbJ, hγ, hγ0⟩ := exists_isGeodesicOn_open hg hT (by linarith)
    have h1 := hγ.comp_affine 1 (-s₀)
    have hopen : IsOpen ((fun s ↦ 1 * s + -s₀) ⁻¹' J) := hJ.preimage (by fun_prop)
    have hs₀J : s₀ ∈ (fun s ↦ 1 * s + -s₀) ⁻¹' J := by simpa using h0J
    have h2 := velocityOn_comp_affine hγ hJ.uniqueDiffOn 1 (-s₀) (s := s₀) hs₀J
      (hopen.uniqueDiffOn s₀ hs₀J)
    have h3 : (⟨γ (1 * s₀ + -s₀), velocityOn (fun s ↦ γ (1 * s + -s₀)) ((fun s ↦ 1 * s + -s₀) ⁻¹' J) s₀⟩ :
        TangentBundle 𝓘(ℝ, E) M) = ⟨c s₀, velocityOn c D s₀⟩ := by
      refine (tangentBundle_mk_eq (E := E) rfl h2).trans ?_
      have key : ∀ r : ℝ, r = 0 → (⟨γ r, (1 : ℝ) • velocityOn γ J r⟩ : TangentBundle 𝓘(ℝ, E) M) =
          ⟨c s₀, velocityOn c D s₀⟩ := by
        rintro r rfl; rw [one_smul]; exact hγ0
      exact key _ (by ring)
    obtain ⟨c', hU, hc', h4, -⟩ := hc.exists_union hg hD hopen hDo
      ⟨fun a ha b hb z hz ↦ hJo.out ha hb ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩ h1 hs₀ hs₀J h3.symm
    have h5 := h4 0 h0D
    have hbU : b ∈ D ∪ (fun s ↦ 1 * s + -s₀) ⁻¹' J := .inr (by
      change 1 * b + -s₀ ∈ J
      rwa [one_mul, ← sub_eq_add_neg])
    have h6 := (hc'.exp_smul hg hU (hD.union hopen).uniqueDiffOn (.inl h0D) hbU).1
    obtain ⟨h7, h8⟩ := TotalSpace.mk.inj (h5.trans hc0)
    have h9 : (⟨c' 0, b • velocityOn c' (D ∪ (fun s ↦ 1 * s + -s₀) ⁻¹' J) 0⟩ :
        TangentBundle 𝓘(ℝ, E) M) = ⟨x, b • v⟩ :=
      tangentBundle_mk_eq (E := E) h7 (congrArg (fun a : E ↦ b • a) (eq_of_heq h8))
    rw [h9] at h6
    exact hbD h6
  · -- `(s - s₀) u` is unbounded
    obtain ⟨t, ht, hts, h1⟩ := hlim _ (_root_.Metric.ball_mem_nhds _ one_pos)
    rw [not_bddAbove_iff] at hbdd
    obtain ⟨s, hs, hst⟩ := hbdd (max t (s₀ + (‖wy‖ + 1) / ‖u‖))
    have h2 := h1 s hs ((le_max_left _ _).trans_lt hst)
    have h3 := (le_max_right _ _).trans_lt hst
    rw [mem_ball_iff_norm] at h2
    have h4 : (‖wy‖ + 1) / ‖u‖ < s - s₀ := by linarith
    rw [div_lt_iff₀ hu1] at h4
    have h5 : ‖(s - s₀) • u‖ = (s - s₀) * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(le_max_left _ _).trans_lt hst])]
    have h6 := norm_sub_norm_le ((s - s₀) • u) wy
    rw [h5] at h6
    linarith

/-- **The maximal geodesic of a vector `v ≠ 0` has no past end point.** -/
theorem not_isPastEnd_geodesicTimes [FiniteDimensional ℝ E] (hv : v ≠ 0) (y : M) :
    ¬ IsPastEnd (g.geodesicTimes x v) (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) y := by
  rw [← isFutureEnd_neg, ← geodesicTimes_neg]
  have h1 := not_isFutureEnd_geodesicTimes hg (x := x) (v := -v) (neg_ne_zero.2 hv) y
  simpa only [smul_neg, neg_smul] using h1

end

end Metric

/-! ### Timelike curves made of geodesics -/

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [T2Space M]
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n)
include hm hmn hk hg

/-- **A geodesic is C^m**, for a C^n metric, `m + 1 ≤ n`: a timelike future-directed geodesic over `[a, b]` is
a timelike segment of class C^m. -/
theorem isTimelikeSegment_of_isGeodesicOn {c : ℝ → M} {a b : ℝ} (hab : a < b)
    (hc : g.IsGeodesicOn c (Icc a b))
    (hv : τ.IsFutureTimelike (Metric.velocityOn (E := E) c (Icc a b) a)) :
    τ.IsTimelikeSegment m c a b := by
  have hn2 := two_le_of_succ_le hm hmn
  have hk3 := three_le_of_succ_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le hk3
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  haveI : IsManifold 𝓘(ℝ, E) (m + 1) M := .of_le (hmn.trans (le_self_add.trans hk))
  have hg2 := hg.of_le hn2
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  refine ⟨?_, fun t ht ↦ hc.isFutureTimelike (hg2.of_le (by norm_num)) ordConnected_Icc ha ht hv⟩
  -- `c t = exp ((t - a) v)`
  set v : TangentSpace 𝓘(ℝ, E) (c a) := Metric.velocityOn c (Icc a b) a with hvdef
  have h1 := hc.comp_affine 1 a
  have hpre : (fun s ↦ 1 * s + a) ⁻¹' Icc a b = Icc 0 (b - a) := by
    ext s; simp only [mem_preimage, mem_Icc, one_mul]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  have h0 : (0 : ℝ) ∈ (fun s ↦ 1 * s + a) ⁻¹' Icc a b := by simpa using hab.le
  have hud : UniqueDiffOn ℝ ((fun s ↦ 1 * s + a) ⁻¹' Icc a b) := by
    rw [hpre]; exact uniqueDiffOn_Icc (by linarith)
  have hoc : ((fun s ↦ 1 * s + a) ⁻¹' Icc a b).OrdConnected := by rw [hpre]; exact ordConnected_Icc
  have h2 := Metric.velocityOn_comp_affine hc (uniqueDiffOn_Icc hab) 1 a (s := 0) h0 (hud 0 h0)
  have h3 : ∀ r : ℝ, (⟨c (1 * 0 + a), r • Metric.velocityOn (fun s ↦ c (1 * s + a))
      ((fun s ↦ 1 * s + a) ⁻¹' Icc a b) 0⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨c a, r • v⟩ := by
    intro r
    refine (tangentBundle_mk_eq (E := E) rfl (congrArg (fun x : E ↦ r • x) h2)).trans ?_
    have key : ∀ q : ℝ, q = a → (⟨c q, r • ((1 : ℝ) • Metric.velocityOn c (Icc a b) q)⟩ :
        TangentBundle 𝓘(ℝ, E) M) = ⟨c a, r • v⟩ := by rintro q rfl; rw [one_smul]
    exact key _ (by ring)
  have h4 : ∀ t ∈ Icc a b, (⟨c a, (t - a) • v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain ∧
      g.exp ⟨c a, (t - a) • v⟩ = c t := by
    intro t ht
    have h5 := h1.exp_smul hg2 hoc hud h0 (t := t - a) (by simpa using ht)
    rw [h3] at h5
    simpa using h5
  have h6 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent m
      (fun t : ℝ ↦ (⟨c a, (t - a) • v⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
    intro t
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_const, ?_⟩
    set T := trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := M)) (c a)
    have hb : c a ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' (c a)
    have h7 : (fun t : ℝ ↦ (T ⟨c a, (t - a) • v⟩).2) = fun t ↦ (t - a) • (T ⟨c a, v⟩).2 :=
      funext fun t ↦ (T.linear ℝ hb).map_smul (t - a) v
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun t : ℝ ↦ (t - a) • (T ⟨c a, v⟩).2) ?_
      (Eventually.of_forall fun t ↦ congrFun h7 t)
    exact contMDiffAt_iff_contDiffAt.2 (by fun_prop)
  exact ((Metric.contMDiffOn_exp hm hmn hk hg).comp h6.contMDiffOn fun t ht ↦ (h4 t ht).1).congr
    fun t ht ↦ (h4 t ht).2.symm

/-- **The maximal geodesic of a timelike future-directed vector is an inextendible timelike curve.** -/
theorem isInextendibleTimelike_geodesic {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (hv : τ.IsFutureTimelike v) :
    τ.IsInextendibleTimelike m ⊤ (g.geodesicTimes x v) (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) := by
  have hn2 := two_le_of_succ_le hm hmn
  have hk3 := three_le_of_succ_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le hk3
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hg2 := hg.of_le hn2
  obtain ⟨hDo, hc, hc0⟩ := Metric.isGeodesicOn_geodesicTimes hg2 (x := x) (v := v)
  have hD := Metric.isOpen_geodesicTimes hg2 (x := x) (v := v)
  have h0D := Metric.zero_mem_geodesicTimes hg2 (x := x) (v := v)
  have hv0 : v ≠ 0 := hv.1.isCausalVector.1
  have hfut : ∀ t ∈ g.geodesicTimes x v, τ.IsFutureTimelike
      (Metric.velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) (g.geodesicTimes x v) t) := by
    have h1 : τ.IsFutureTimelike
        (Metric.velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) (g.geodesicTimes x v) 0) := by
      have key : ∀ p q : TangentBundle 𝓘(ℝ, E) M, p = q → τ.IsFutureTimelike q.2 →
          τ.IsFutureTimelike p.2 := by rintro p _ rfl h; exact h
      exact key _ _ hc0 hv
    exact fun t ht ↦ hc.isFutureTimelike (hg2.of_le (by norm_num)) hDo h0D ht h1
  have hseg : ∀ a ∈ g.geodesicTimes x v, ∀ b ∈ g.geodesicTimes x v, a < b →
      τ.IsTimelikeSegment m (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) a b := by
    intro a ha b hb hab
    have hsub := hDo.out ha hb
    refine isTimelikeSegment_of_isGeodesicOn hm hmn hk hg hab (hc.mono hsub) ?_
    have ha' : a ∈ Icc a b := left_mem_Icc.2 hab.le
    have h2 := hc.velocityOn_mono hD.uniqueDiffOn hsub ha' (uniqueDiffOn_Icc hab a ha')
    exact (iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := g.exp ⟨x, a • v⟩) q) h2)).2 (hfut a ha)
  exact
    { ordConnected := hDo
      left := fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r hr t ht hrt⟩
      right := fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t ht r hr hrt⟩
      nonempty := ⟨0, h0D⟩
      mapsTo := fun _ _ ↦ trivial
      not_isFutureEnd := fun y _ ↦ Metric.not_isFutureEnd_geodesicTimes hg2 hv0 y
      not_isPastEnd := fun y _ ↦ Metric.not_isPastEnd_geodesicTimes hg2 hv0 y }

/-- **An inextendible timelike curve through every point.** -/
theorem exists_isInextendibleTimelike_through (τ : TimeOrientation g) (x : M) :
    ∃ I c, τ.IsInextendibleTimelike m ⊤ I c ∧ 0 ∈ I ∧ c 0 = x := by
  have h := isInextendibleTimelike_geodesic hm hmn hk hg (τ.isFutureTimelike_field x)
  have hn2 := two_le_of_succ_le hm hmn
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  have hg2 := hg.of_le hn2
  refine ⟨_, _, h, Metric.zero_mem_geodesicTimes hg2, ?_⟩
  rw [zero_smul]; exact (Metric.exp_zero hg2 x).2

/-- **Points in the relation `≪_W` are joined by a timelike curve of `W`, piecewise of class C^m**, made of
geodesics. -/
theorem exists_isPiecewiseTimelike_of_lt {W : Opens M} {x y : M} (hxy : τ.causality.lt W x y) :
    ∃ (a b : ℝ) (c : ℝ → M), a < b ∧ τ.IsPiecewiseTimelike m (Icc a b) c ∧ MapsTo c (Icc a b) W ∧
      c a = x ∧ c b = y := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hn2 := two_le_of_succ_le hm hmn
  have hk3 := three_le_of_succ_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le hk3
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hg2 := hg.of_le hn2
  let r : Opens M → M → M → Prop := fun W x y ↦ ∃ (a b : ℝ) (c : ℝ → M), a < b ∧
    τ.IsPiecewiseTimelike m (Icc a b) c ∧ MapsTo c (Icc a b) W ∧ c a = x ∧ c b = y
  have hr : Causal.IsRelFamily r := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro N x y ⟨a, b, c, hab, -, hN, rfl, -⟩; exact hN (left_mem_Icc.2 hab.le)
    · rintro N x y ⟨a, b, c, hab, -, hN, -, rfl⟩; exact hN (right_mem_Icc.2 hab.le)
    · rintro N x y z ⟨a, b, c, hab, h1, hN, rfl, rfl⟩ ⟨a', b', c', hab', h1', hN', h2, rfl⟩
      obtain ⟨f, h3, hf1, hf2, -⟩ := h1.exists_glue hm0 h1' (isGreatest_Icc hab.le)
        (isLeast_Icc hab'.le) h2.symm
      have hpre : (fun s ↦ s + (a' - b)) ⁻¹' Icc a' b' = Icc b (b + b' - a') := by
        ext s; simp only [mem_preimage, mem_Icc]
        constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
      rw [hpre] at h3 hf2
      rw [Icc_union_Icc_eq_Icc hab.le (by linarith)] at h3
      refine ⟨a, b + b' - a', f, by linarith, h3, fun t ht ↦ ?_, hf1 (left_mem_Icc.2 hab.le), ?_⟩
      · rcases le_total t b with h5 | h5
        · rw [hf1 ⟨ht.1, h5⟩]; exact hN ⟨ht.1, h5⟩
        · rw [hf2 ⟨h5, ht.2⟩]; exact hN' ⟨by linarith, by linarith [ht.2]⟩
      · rw [hf2 (right_mem_Icc.2 (by linarith))]
        exact congrArg c' (by ring)
    · rintro N N' hNN x y ⟨a, b, c, hab, h1, hN, h2⟩
      exact ⟨a, b, c, hab, h1, fun t ht ↦ hNN (hN ht), h2⟩
  obtain ⟨c, hc, rfl, rfl⟩ := (τ.causality_causallyArcConnected W le_top x y).2.1 hxy
  refine Causal.CurveOn.rel_of_lt (a := 0) (b := 1) hr ⟨hc.mem, fun t ht N hNW htN ↦ ?_⟩ le_rfl zero_lt_one
    le_rfl
  obtain ⟨V, hVN, htV, -, w, hw⟩ := Metric.exists_isConvexNormal hm hmn hk hg (x₀ := c t)
    (N.isOpen.mem_nhds htN)
  let V₀ : Opens M := ⟨V, hw.isOpen⟩
  have hw₀ : g.IsConvexNormal m (V₀ : Set M) w := hw
  obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht V₀ ((show V₀ ≤ N from hVN).trans hNW) htV
  refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
  have h4 := hrel s hs s' hs' h1 h2 h3
  have hsV : c s ∈ V₀ := τ.causality.lt_mem_left h4
  have hsV' : c s' ∈ V₀ := τ.causality.lt_mem_right h4
  obtain ⟨h5, h6, h7⟩ := hw₀.isGeodesicOn hg2 hsV hsV'
  have h8 : τ.IsTimelikeSegment m (fun t : ℝ ↦ g.exp ⟨c s, t • w (c s) (c s')⟩) 0 1 :=
    isTimelikeSegment_of_isGeodesicOn hm hmn hk hg zero_lt_one h5
      ((hw₀.isArc_of_lt hm0 hg2 h4).velocity 0 (by simp))
  have hsub : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
      τ.IsTimelikeSegment m (fun t : ℝ ↦ g.exp ⟨c s, t • w (c s) (c s')⟩) a b := by
    intro a ha b hb hab
    refine isTimelikeSegment_of_isGeodesicOn hm hmn hk hg hab
      (h5.mono (Icc_subset_Icc ha.1 hb.2)) ?_
    have ha' : a ∈ Icc a b := left_mem_Icc.2 hab.le
    have h9 := h5.velocityOn_mono uniqueDiffOn_Icc_zero_one (Icc_subset_Icc ha.1 hb.2) ha'
      (uniqueDiffOn_Icc hab a ha')
    exact (iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike
      (x := g.exp ⟨c s, a • w (c s) (c s')⟩) q) h9)).2 (h8.2 a ha)
  exact ⟨0, 1, _, zero_lt_one, ⟨ordConnected_Icc, fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hsub r hr t ht hrt⟩,
    fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hsub t ht r hr hrt⟩⟩,
    fun t ht ↦ hVN (hw₀.exp_smul_mem _ hsV _ hsV' t ht), h6, h7⟩

/-- **An inextendible timelike curve through three points** `x ≪ y ≪ z`. -/
theorem exists_isInextendibleTimelike_of_lt_of_lt {x y z : M} (hxy : τ.causality.lt ⊤ x y)
    (hyz : τ.causality.lt ⊤ y z) : ∃ I c, τ.IsInextendibleTimelike m ⊤ I c ∧ ∃ t₁ ∈ I, ∃ t₂ ∈ I,
      ∃ t₃ ∈ I, t₁ < t₂ ∧ t₂ < t₃ ∧ c t₁ = x ∧ c t₂ = y ∧ c t₃ = z := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨I₁, c₁, h₁, h01, hx⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τ x
  obtain ⟨I₄, c₄, h₄, h04, hz⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τ z
  obtain ⟨a₂, b₂, c₂, hab₂, h₂, -, hx₂, hy₂⟩ := exists_isPiecewiseTimelike_of_lt hm hmn hk hg hxy
  obtain ⟨a₃, b₃, c₃, hab₃, h₃, -, hy₃, hz₃⟩ := exists_isPiecewiseTimelike_of_lt hm hmn hk hg hyz
  have hG₁ : IsGreatest (I₁ ∩ Iic 0) (0 : ℝ) := ⟨⟨h01, self_mem_Iic⟩, fun s hs ↦ hs.2⟩
  have hL₄ : IsLeast (I₄ ∩ Ici 0) (0 : ℝ) := ⟨⟨h04, self_mem_Ici⟩, fun s hs ↦ hs.2⟩
  -- the past half of the first, then the two arcs, then the future half of the last
  obtain ⟨d, hd, hd1, hd2, hdL⟩ := (h₁.toIsPiecewiseTimelike.mono inter_subset_left
    (h₁.ordConnected.inter ordConnected_Iic)).exists_glue hm0 h₂ hG₁ (isLeast_Icc hab₂.le)
    (hx.trans hx₂.symm)
  set A₂ := (fun s ↦ s + (a₂ - 0)) ⁻¹' Icc a₂ b₂ with hA₂
  have hA₂' : ∀ s, s ∈ A₂ ↔ 0 ≤ s ∧ s ≤ b₂ - a₂ := fun s ↦ by
    simp only [hA₂, mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  have hG₂ : IsGreatest (I₁ ∩ Iic 0 ∪ A₂) (b₂ - a₂) := ⟨.inr ((hA₂' _).2 ⟨by linarith, le_rfl⟩), by
    rintro s (hs | hs)
    · have : s ≤ 0 := hs.2
      linarith
    · exact ((hA₂' s).1 hs).2⟩
  have hdy : d (b₂ - a₂) = y := by
    rw [hd2 ((hA₂' _).2 ⟨by linarith, le_rfl⟩)]
    exact (congrArg c₂ (by ring)).trans hy₂
  obtain ⟨e, he, he1, he2, heL⟩ := hd.exists_glue hm0 h₃ hG₂ (isLeast_Icc hab₃.le)
    (hdy.trans hy₃.symm)
  set A₃ := (fun s ↦ s + (a₃ - (b₂ - a₂))) ⁻¹' Icc a₃ b₃ with hA₃
  have hA₃' : ∀ s, s ∈ A₃ ↔ b₂ - a₂ ≤ s ∧ s ≤ b₂ - a₂ + (b₃ - a₃) := fun s ↦ by
    simp only [hA₃, mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  have hG₃ : IsGreatest (I₁ ∩ Iic 0 ∪ A₂ ∪ A₃) (b₂ - a₂ + (b₃ - a₃)) :=
    ⟨.inr ((hA₃' _).2 ⟨by linarith, le_rfl⟩), by
      rintro s (hs | hs)
      · have := hG₂.2 hs
        linarith
      · exact ((hA₃' s).1 hs).2⟩
  have hez : e (b₂ - a₂ + (b₃ - a₃)) = z := by
    rw [he2 ((hA₃' _).2 ⟨by linarith, le_rfl⟩)]
    exact (congrArg c₃ (by ring)).trans hz₃
  obtain ⟨f, hf, hf1, hf2, hfL⟩ := he.exists_glue hm0 (h₄.toIsPiecewiseTimelike.mono inter_subset_left
    (h₄.ordConnected.inter ordConnected_Ici)) hG₃ hL₄ (hez.trans hz.symm)
  set A₄ := (fun s ↦ s + (0 - (b₂ - a₂ + (b₃ - a₃)))) ⁻¹' (I₄ ∩ Ici 0) with hA₄
  have h0 : (0 : ℝ) ∈ I₁ ∩ Iic 0 := hG₁.1
  have hfd : ∀ s ∈ I₁ ∩ Iic 0, f s = c₁ s := fun s hs ↦
    (hf1 (.inl (.inl hs))).trans ((he1 (.inl hs)).trans (hd1 hs))
  refine ⟨_, f, ⟨hf, ⟨0, .inl (.inl (.inl h0))⟩, fun _ _ ↦ trivial, fun q _ hq ↦ ?_, fun q _ hq ↦ ?_⟩,
    0, .inl (.inl (.inl h0)), b₂ - a₂, .inl (.inl hG₂.1), b₂ - a₂ + (b₃ - a₃), .inl hG₃.1,
    by linarith, by linarith, ?_, ?_, ?_⟩
  · -- no future end point
    have h1 := hq.of_tail (J := A₄) subset_union_right hfL.1 (fun s hs hs' ↦ by
      rcases hs with hs | hs
      · rw [le_antisymm (hG₃.2 hs) hs']; exact hfL.1
      · exact hs) hf2.symm
    refine h₄.not_isFutureEnd q trivial (IsFutureEnd.of_subset (J := I₄ ∩ Ici 0) (c' := c₄) ?_
      inter_subset_left (fun j hj s hs hjs ↦ ⟨hs, le_trans (show (0 : ℝ) ≤ j from hj.2) hjs⟩)
      fun _ _ ↦ rfl)
    intro O hO
    obtain ⟨t, ht, h2⟩ := h1 O hO
    refine ⟨_, ht, fun s hs hts ↦ ?_⟩
    have h3 := h2 (s - (0 - (b₂ - a₂ + (b₃ - a₃)))) (by
      change s - (0 - (b₂ - a₂ + (b₃ - a₃))) + (0 - (b₂ - a₂ + (b₃ - a₃))) ∈ I₄ ∩ Ici 0
      rwa [sub_add_cancel]) (by simp only at hts; linarith)
    simpa only [sub_add_cancel] using h3
  · -- no past end point
    have h1 := hq.of_tail (J := I₁ ∩ Iic 0) (fun s hs ↦ .inl (.inl (.inl hs))) h0 (fun s hs hs' ↦ by
      rcases hs with (((hs | hs) | hs) | hs)
      · exact hs
      · rw [le_antisymm hs' ((hA₂' s).1 hs).1]; exact h0
      · have := ((hA₃' s).1 hs).1
        linarith
      · have := hfL.2 hs
        linarith) fun s hs ↦ (hfd s hs).symm
    exact h₁.not_isPastEnd q trivial (h1.of_subset inter_subset_left
      (fun j hj s hs hjs ↦ ⟨hs, le_trans hjs (show j ≤ (0 : ℝ) from hj.2)⟩) fun _ _ ↦ rfl)
  · exact (hfd 0 h0).trans hx
  · exact (hf1 (.inl hG₂.1)).trans ((he1 hG₂.1).trans hdy)
  · exact (hf1 hG₃.1).trans hez

end TimeOrientation

end Lorentz
