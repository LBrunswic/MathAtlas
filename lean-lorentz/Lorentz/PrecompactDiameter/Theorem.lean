import Lorentz.PrecompactDiameter.Chart

/-!
# Theorem 5.7: a precompact globally hyperbolic open set with a ball as Cauchy hypersurface has finite spacelike diameter

Programme target T-loc-c0-spacelike-diameter (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`; line numbers refer to it. Certified:

* **`schwthm:time_oriented_lorentzian_manifold`** — Theorem 5.7, `:1241–1245`, proof `:1249–1421`: `Lorentz.sbierski_theorem_5_7`.

The statement:

> Let $(M,g)$ be a time oriented Lorentzian manifold with a $C^0$-regular metric and $N \subseteq M$ an open and globally hyperbolic subset. Moreover assume that $N$ is precompact in $M$ and that
> $\psi : \R^d \supseteq B_2(0) \hookrightarrow M$ is a smooth embedding of $B_2(0)$ such that $\psi|_{B_1(0)} : B_1(0) \hookrightarrow N \subseteq M$ is a Cauchy hypersurface in $(N,g)$. Then one has
> $\diam_s(N) < \infty$.

* **`sbierski_theorem_5_7`**: the theorem, with the global regular flow chart of Step 3 and the connectedness of `N`, which the definition of `diam_s(N)` asks.
* `sbierski_theorem_5_7_of_isCauchySurface`: the hypothesis on `Σ` with ETT's notion.
* `IsPrecompactSlice.exists_leaves`, `no_return`, `exists_bounds`: Step 2.1. **`IsPrecompactSlice.isCompact_closure_innerDomain`**: Step 2, the closure of `D_{ψ,1}` is compact and in the domain of `χ₂`.
* `IsPrecompactSlice.exists_component_bounds`: `|g_{μν}| ≤ C` and `g₀₀ ≤ c < 0` (`:1290`, `:1420`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `(M, g)` time-oriented, `g` continuous | ✓ carried |
| `M` Hausdorff, second countable, of dimension at least two (`:228`) | ✓ carried; connected: ⚠ weakened, not used |
| `N` open, precompact | ✓ carried |
| `N` globally hyperbolic | ✓ it has the Cauchy hypersurface `Σ` |
| `ψ` a smooth embedding of `B_2(0)` in `M`; only `B_1(0)` goes into `N`; `Σ = ψ(B_1(0))` a Cauchy hypersurface of `(N, g)` | ✓ carried, Definition 2.12 |

## SCOPE (disclosed)

* `diam_s` is over the Cauchy hypersurfaces of Definition 2.12, as in Definition 5.1. For ETT's Cauchy surfaces, which are among them when smooth and embedded, the bound holds too.
* The functions `h_f` and `h_p` are only bounded, near each point of the closed ball, by times of the flow line in `M`; their continuity is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] {d : ℕ}
  {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {I : M → Set ℝ} {Φ : ℝ → M → M} {N : Opens M} {ψ : EuclideanSpace ℝ (Fin d) → M}
  [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  (h : IsPrecompactSlice τ N ψ) (hΦ : IsMaximalFlow T I Φ) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)))
  (hF : ∀ x, τ.IsFutureTimelike (T x)) (hd : finrank ℝ E = d + 1)

namespace IsPrecompactSlice

include h hΦ hT hF hd

/-- **The flow leaves the closure of `Σ` at once** (`:1331–1336`): the points `ψ(y)`, `|y| ≤ 1`, are `χ₂(0, y)`, and `χ₂` is injective near `(0, y)`. -/
theorem exists_leaves (a : M) (ha : a ∉ N) : ∃ δ > 0, δ ∈ I a ∧ ∀ r ∈ Ioc 0 δ, Φ r a ∉ closure (ψ '' _root_.Metric.ball 0 1) := by
  have h0 : ∀ x, T x ≠ 0 := fun x ↦ (hF x).1.isCausalVector.1
  -- it is enough to have it for small times
  suffices hs : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → Φ r a ∉ closure (ψ '' _root_.Metric.ball 0 1) by
    obtain ⟨η, hη, h1⟩ := _root_.Metric.eventually_nhds_iff.1 (hs.and ((hΦ.line a).isOpen.mem_nhds (hΦ.zero_mem a)))
    refine ⟨η / 2, by linarith, (h1 (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)).2, fun r hr ↦ (h1 ?_).1 hr.1⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; linarith [hr.2]
  have hc : ContinuousAt (fun r ↦ Φ r a) 0 :=
    ((hΦ.contMDiffAt hT h0 (q := fun _ : ℝ ↦ a) (t := fun r : ℝ ↦ r) (x₀ := (0 : ℝ)) contMDiffAt_const contMDiffAt_id (hΦ.zero_mem a)).2).continuousAt
  have hc : Tendsto (fun r ↦ Φ r a) (𝓝 0) (𝓝 a) := by have := hc.tendsto; rwa [hΦ.zero] at this
  by_cases hcl : a ∈ closure (ψ '' _root_.Metric.ball 0 1)
  · rw [h.embedding.closure_image] at hcl ⊢
    obtain ⟨y₀, hy₀, rfl⟩ := hcl
    have hsub : _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆ _root_.Metric.ball 0 2 := _root_.Metric.closedBall_subset_ball (by norm_num)
    have e1 : spacePart d (flowPoint 0 y₀) = y₀ := spacePart_flowPoint 0 y₀
    obtain ⟨-, h1, h2⟩ := h.flowParam_props hΦ hT hF (x := flowPoint 0 y₀) (by rwa [e1]) (by rw [e1]; exact hΦ.zero_mem _)
    obtain ⟨s, -, -, -, h3⟩ := exists_local_inverse hd h1 h2
    have hline : Tendsto (fun r : ℝ ↦ (flowPoint r y₀ : CoordSpace d)) (𝓝 0) (𝓝 (flowPoint 0 y₀)) :=
      ((continuous_flowPoint₂ (d := d)).comp (continuous_id.prodMk continuous_const)).tendsto (0 : ℝ)
    have hslice : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ (flowPoint 0 y : CoordSpace d)) (𝓝 y₀) (𝓝 (flowPoint 0 y₀)) :=
      ((continuous_flowPoint₂ (d := d)).comp (continuous_const.prodMk continuous_id)).tendsto y₀
    obtain ⟨V, hV, h4⟩ := h.embedding.exists_nhds (hsub hy₀) (hslice.eventually h3)
    filter_upwards [hline.eventually h3, hc.eventually hV] with r hr hrV hr0
    rintro ⟨y, hy, hyr⟩
    have h5 : s (flowParam Φ ψ (flowPoint 0 y)) = flowPoint 0 y := h4 y (hsub hy) (by rw [hyr]; exact hrV)
    rw [flowParam_flowPoint] at hr h5
    rw [hΦ.zero, hyr, hr] at h5
    have h6 := congrArg (fun x : CoordSpace d ↦ x 0) h5
    simp only [flowPoint_zero] at h6
    exact hr0.ne' h6
  · filter_upwards [hc.eventually (isClosed_closure.isOpen_compl.mem_nhds hcl)] with r hr _ using hr

/-- **No flow line that stays in `N` comes back near a point of `N` at late times**; case 1 of Step 2.1 (`:1313–1319`). In the chart `χ₁⁻¹` the line is `{y} × [s, …[`. -/
theorem no_return {p₀ : M} (hin : ∀ s ∈ I p₀, 0 ≤ s → Φ s p₀ ∈ N) (p : M) (hp : p ∈ N) :
    ∃ O ∈ 𝓝 p, ∃ t ∈ I p₀, 0 ≤ t ∧ ∀ s ∈ I p₀, t ≤ s → Φ s p₀ ∉ O := by
  obtain ⟨χ, hχs, hχt, hχ, hχ1, -⟩ := h.exists_chart hΦ hT hF hd
  have hp₀ : p₀ ∈ N := by have := hin 0 (hΦ.zero_mem _) le_rfl; rwa [hΦ.zero] at this
  have hinv : ∀ x ∈ innerDomain I Φ N ψ, χ (flowParam Φ ψ x) = x := fun x hx ↦ by rw [← hχ]; exact χ.right_inv (by rwa [hχt])
  obtain ⟨x, hx, hxp⟩ := h.exists_flowParam_eq hΦ hT hF hp₀
  obtain ⟨z, hz, hzp⟩ := h.exists_flowParam_eq hΦ hT hF hp
  set y := spacePart d x with hy
  have hxI := (hx.2 _ right_mem_uIcc).1
  have hxp : Φ (x 0) (ψ y) = p₀ := hxp
  -- the line of `p₀` in the chart
  have hline : ∀ t ∈ I p₀, 0 ≤ t → χ (Φ t p₀) = flowPoint (x 0 + t) y := fun t ht ht0 ↦ by
    have h1 : x 0 + t ∈ I (ψ y) := hΦ.mem_of_mem hxI (by rw [hxp]; exact ht)
    have h2 : ∀ r ∈ Icc 0 t, x 0 + r ∈ I (ψ y) ∧ Φ (x 0 + r) (ψ y) = Φ r p₀ := fun r hr ↦ by
      have h3 : x 0 + r ∈ I (ψ y) := (hΦ.line (ψ y)).ordConnected.out hxI h1 ⟨by linarith [hr.1], by linarith [hr.2]⟩
      exact ⟨h3, by rw [← (hΦ.add hxI h3).2, hxp]⟩
    have h3 : flowPoint (x 0 + t) y ∈ innerDomain I Φ N ψ := by
      refine mem_innerDomain.2 ⟨hx.1, fun r hr ↦ ?_⟩
      rcases uIcc_subset_uIcc_union_uIcc (b := x 0) hr with hr | hr
      · exact hx.2 r hr
      · rw [uIcc_of_le (by linarith)] at hr
        obtain ⟨h4, h5⟩ := h2 (r - x 0) ⟨by linarith [hr.1], by linarith [hr.2]⟩
        rw [add_sub_cancel] at h4 h5
        refine ⟨h4, ?_⟩
        rw [h5]
        exact hin _ ((hΦ.line p₀).ordConnected.out (hΦ.zero_mem p₀) ht ⟨by linarith [hr.1], by linarith [hr.2]⟩) (by linarith [hr.1])
    have h4 := hinv _ h3
    rwa [flowParam_flowPoint, (h2 t ⟨ht0, le_rfl⟩).2] at h4
  have hχp : χ p = z := by rw [← hzp]; exact hinv z hz
  have hχc : ContinuousAt χ p := χ.continuousAt (by rw [hχs]; exact hp)
  by_cases hyz : spacePart d z = y
  · -- a time after that of `p`
    have hzI : z 0 ∈ innerTimes I Φ N ψ y := hyz ▸ hz.2
    have hzo : ∀ᶠ r in 𝓝 (z 0), (flowPoint r y : CoordSpace d) ∈ innerDomain I Φ N ψ := by
      have h1 : Continuous fun r : ℝ ↦ (flowPoint r y : CoordSpace d) := (continuous_flowPoint₂ (d := d)).comp (continuous_id.prodMk continuous_const)
      exact h1.continuousAt.eventually ((h.isOpen_innerDomain hΦ hT hF).mem_nhds (mem_innerDomain.2 ⟨hx.1, hzI⟩))
    obtain ⟨η, hη, h1⟩ := _root_.Metric.eventually_nhds_iff.1 hzo
    have h2 := (mem_innerDomain.1 (h1 (y := z 0 + η / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith))).2
    have h3 : z 0 + η / 2 - x 0 ∈ I p₀ := by
      have h4 := (hΦ.add hxI (t := z 0 + η / 2 - x 0) (by rw [add_sub_cancel]; exact (h2 _ right_mem_uIcc).1)).1
      rwa [hxp] at h4
    refine ⟨χ ⁻¹' {x | x 0 < z 0 + η / 2}, hχc.preimage_mem_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by rw [hχp]; change z 0 < z 0 + η / 2; linarith)),
      max (z 0 + η / 2 - x 0) 0, ?_, le_max_right _ _, fun s hs hts hsO ↦ ?_⟩
    · rcases max_choice (z 0 + η / 2 - x 0) 0 with h' | h' <;> rw [h']
      exacts [h3, hΦ.zero_mem _]
    · have h4 := hline s hs ((le_max_right _ _).trans hts)
      have h5 : χ (Φ s p₀) 0 < z 0 + η / 2 := hsO
      rw [h4, flowPoint_zero] at h5
      linarith [(le_max_left (z 0 + η / 2 - x 0) 0).trans hts]
  · -- another line
    refine ⟨χ ⁻¹' {x | spacePart d x ≠ y}, hχc.preimage_mem_nhds ((isOpen_ne_fun (spacePart d).continuous continuous_const).mem_nhds (by rw [hχp]; exact hyz)),
      0, hΦ.zero_mem _, le_rfl, fun s hs hs0 hsO ↦ hsO ?_⟩
    rw [hline s hs hs0, spacePart_flowPoint]

variable [SigmaCompactSpace M]

/-- **An upper bound of `h_f`** (`:1305–1396`) near a point `y₀` of the closed ball, by a time of the flow line of `ψ(y₀)` in `M`. The continuity of `h_f` is not needed. -/
theorem exists_upper {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ s₁ ∈ I (ψ y₀), ∀ᶠ y in 𝓝 y₀, y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 → ∀ s ∈ innerTimes I Φ N ψ y, s ≤ s₁ := by
  obtain ⟨s₁, hs₁, hs₁I, h1⟩ := hΦ.exists_time hT hF h.cauchy h.achronal h.isCompact (h.exists_leaves hΦ hT hF hd) (p₀ := ψ y₀)
    (by rw [h.embedding.closure_image]; exact mem_image_of_mem ψ hy₀) fun hin ↦ h.no_return hΦ hT hF hd hin
  refine ⟨s₁, hs₁I, ?_⟩
  have hc := (h.embedding.contMDiffAt (_root_.Metric.closedBall_subset_ball (show (1 : ℝ) < 2 by norm_num) hy₀)).continuousAt
  filter_upwards [hc.eventually h1] with y hy hyb s hs
  by_contra hlt
  push Not at hlt
  have hin : ∀ r ∈ Icc 0 s₁, r ∈ I (ψ y) ∧ Φ r (ψ y) ∈ N := fun r hr ↦ hs r (by rw [uIcc_of_le (by linarith)]; exact ⟨hr.1, by linarith [hr.2]⟩)
  have h2 := hΦ.lt hT hF (hΦ.zero_mem _) (hin s₁ ⟨hs₁.le, le_rfl⟩).1 hs₁ fun r hr ↦ (hin r hr).2
  rw [hΦ.zero] at h2
  exact hy.2 _ (mem_image_of_mem ψ hyb) h2

/-- **Both bounds**, `h_f` and `h_p`. -/
theorem exists_bounds {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ s₀ ∈ I (ψ y₀), ∃ s₁ ∈ I (ψ y₀), ∀ᶠ y in 𝓝 y₀, y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 → innerTimes I Φ N ψ y ⊆ Icc s₀ s₁ := by
  obtain ⟨s₁, hs₁, h1⟩ := h.exists_upper hΦ hT hF hd hy₀
  -- the same for `-T`
  have hT' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, ((-1 : ℝ) • T) x⟩ : TangentBundle 𝓘(ℝ, E) M)) := hT.const_smul_section
  have hF' : ∀ x, τ.reverse.IsFutureTimelike (((-1 : ℝ) • T) x) := fun x ↦ by
    have := τ.reverse_isFutureTimelike_neg (hF x)
    rwa [Pi.smul_apply, neg_one_smul]
  obtain ⟨s₀, hs₀, h2⟩ := h.reverse.exists_upper hΦ.neg hT' hF' hd hy₀
  refine ⟨-s₀, hs₀, s₁, hs₁, ?_⟩
  filter_upwards [h1, h2] with y hy1 hy2 hyb s hs
  refine ⟨?_, hy1 hyb s hs⟩
  have h3 := hy2 hyb (-s) fun r hr ↦ hs (-r) (by
    rw [mem_uIcc] at hr ⊢
    rcases hr with hr | hr
    · exact .inr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    · exact .inl ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  linarith

/-- **Step 2** (`:1290`, `:1399–1414`): the closure of `D_{ψ,1}` is compact and is in the domain `D_{ψ,2}` of `χ₂`, over the closed ball. -/
theorem isCompact_closure_innerDomain : IsCompact (closure (innerDomain I Φ N ψ)) ∧
    ∀ x ∈ closure (innerDomain I Φ N ψ), spacePart d x ∈ _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ x 0 ∈ I (ψ (spacePart d x)) := by
  have hsp : ∀ x ∈ closure (innerDomain I Φ N ψ), spacePart d x ∈ _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := fun x hx ↦
    closure_minimal (show innerDomain I Φ N ψ ⊆ spacePart d ⁻¹' _root_.Metric.closedBall 0 1 from fun z hz ↦ _root_.Metric.ball_subset_closedBall hz.1)
      (_root_.Metric.isClosed_closedBall.preimage (spacePart d).continuous) hx
  choose! s₀ hs₀ s₁ hs₁ hb using fun y₀ (hy₀ : y₀ ∈ _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ↦ h.exists_bounds hΦ hT hF hd hy₀
  constructor
  · obtain ⟨F, hF1, hF2⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).elim_nhds_subcover _ hb
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y ∈ F, |s₀ y| ≤ C ∧ |s₁ y| ≤ C := by
      refine ⟨∑ y ∈ F, (|s₀ y| + |s₁ y|), fun y hy ↦ ?_⟩
      have h1 := Finset.single_le_sum (f := fun y ↦ |s₀ y| + |s₁ y|) (fun _ _ ↦ by positivity) hy
      change |s₀ y| + |s₁ y| ≤ _ at h1
      constructor <;> linarith [abs_nonneg (s₀ y), abs_nonneg (s₁ y)]
    refine ((isCompact_Icc (a := -C) (b := C)).prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).image (timeSpaceEquiv d).continuous |>.closure_of_subset fun x hx ↦ ?_
    obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.1 (hF2 (_root_.Metric.ball_subset_closedBall hx.1))
    have h1 := hyx hx.1 hx.2
    refine ⟨(x 0, spacePart d x), ⟨⟨by linarith [h1.1, (abs_le.1 (hC y hy).1).1], h1.2.trans ((le_abs_self _).trans (hC y hy).2)⟩, _root_.Metric.ball_subset_closedBall hx.1⟩, ?_⟩
    rw [timeSpaceEquiv_apply, flowPoint_spacePart]
  · intro x hx
    refine ⟨hsp x hx, ?_⟩
    have hxb := hsp x hx
    have h1 : ∀ᶠ z in 𝓝 x, spacePart d z ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 → innerTimes I Φ N ψ (spacePart d z) ⊆ Icc (s₀ (spacePart d x)) (s₁ (spacePart d x)) :=
      (spacePart d).continuous.continuousAt.eventually (hb _ hxb)
    have h2 : x 0 ∈ Icc (s₀ (spacePart d x)) (s₁ (spacePart d x)) := by
      refine isClosed_Icc.closure_subset_iff.2 subset_rfl (mem_closure_iff_frequently.2 ?_)
      have h3 := (mem_closure_iff_frequently.1 hx).and_eventually h1
      have h4 : Tendsto (fun z : CoordSpace d ↦ z 0) (𝓝 x) (𝓝 (x 0)) := (by fun_prop : Continuous fun z : CoordSpace d ↦ z 0).tendsto x
      exact h4.frequently (h3.mono fun z hz ↦ hz.2 hz.1.1 hz.1.2)
    exact (hΦ.line _).ordConnected.out (hs₀ _ hxb) (hs₁ _ hxb) h2

omit hd [T2Space M] [SigmaCompactSpace M] in
/-- The vertical lines of `χ₁⁻¹` are the flow lines: `(χ₂)_* ∂/∂s = T` (`:1277`). -/
theorem mfderiv_flowParam_stdVec {x : CoordSpace d} (hx : x ∈ innerDomain I Φ N ψ) :
    (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x (stdVec 0) : E) = T (flowParam Φ ψ x) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  set y := spacePart d x with hy
  have hxI := (hx.2 _ right_mem_uIcc).1
  have hFd := ((h.flowParam_props hΦ hT hF (_root_.Metric.ball_subset_closedBall hx.1) hxI).2.1.mdifferentiableAt hn).hasMFDerivAt
  let A : CoordSpace d →L[ℝ] E := mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x
  have hl := hΦ.line (ψ y)
  let t : E := T (Φ (x 0) (ψ y))
  have b1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s ↦ Φ s (ψ y)) (x 0) ((1 : ℝ →L[ℝ] ℝ).smulRight t) := (hl.integral (x 0) hxI).hasMFDerivAt (hl.isOpen.mem_nhds hxI)
  have b2 : HasDerivAt (fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) (stdVec 0) (x 0) := by
    have b3 : (fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) = fun s ↦ flowPoint 0 y + s • stdVec 0 := by
      ext1 s; rw [← flowPoint_add, zero_add]
    rw [b3]
    simpa using ((hasDerivAt_id (x 0)).smul_const (stdVec 0 : CoordSpace d)).const_add (flowPoint 0 y)
  have b4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s ↦ Φ s (ψ y)) (x 0) (A ∘L ContinuousLinearMap.toSpanSingleton ℝ (stdVec 0 : CoordSpace d)) := by
    have b5 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (flowParam Φ ψ ∘ fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) (x 0) (A ∘L ContinuousLinearMap.toSpanSingleton ℝ (stdVec 0 : CoordSpace d)) := by
      refine HasMFDerivAt.comp (x 0) ?_ b2.hasFDerivAt.hasMFDerivAt
      rw [show flowPoint (x 0) y = x from flowPoint_spacePart x]; exact hFd
    have b6 : (flowParam Φ ψ ∘ fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) = fun s ↦ Φ s (ψ y) := funext fun s ↦ flowParam_flowPoint s y
    rwa [b6] at b5
  have b7 : A ((1 : ℝ) • (stdVec 0 : CoordSpace d)) = (1 : ℝ) • t := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) (hasMFDerivAt_unique b4 b1)
  rw [one_smul, one_smul] at b7
  exact b7

/-- **The components of the metric in the chart `χ₁⁻¹` are bounded, and `g₀₀ ≤ c < 0`** (`:1290`, `:1420`). -/
theorem exists_component_bounds : ∃ C c : ℝ, c < 0 ∧ ∀ x ∈ innerDomain I Φ N ψ,
    (∀ μ ν : Fin (d + 1), |g.val (flowParam Φ ψ x) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x (stdVec μ)) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x (stdVec ν))| ≤ C) ∧
      g.val (flowParam Φ ψ x) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x (stdVec 0)) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x (stdVec 0)) ≤ c := by
  classical
  have h0 : ∀ x, T x ≠ 0 := fun x ↦ (hF x).1.isCausalVector.1
  obtain ⟨hK, hKI⟩ := h.isCompact_closure_innerDomain hΦ hT hF hd
  -- an open set around the closure of `D_{ψ,1}`
  set O : Set (CoordSpace d) := {x | spacePart d x ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∧ x 0 ∈ I (ψ (spacePart d x))} with hO
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun x hx ↦
    ((spacePart d).continuous.continuousAt.eventually (_root_.Metric.isOpen_ball.mem_nhds hx.1)).and (hΦ.contMDiffAt_flowParam hT h0 (h.embedding.contMDiffAt hx.1) hx.2).1
  have hKO : closure (innerDomain I Φ N ψ) ⊆ O := fun x hx ↦ ⟨_root_.Metric.closedBall_subset_ball (by norm_num) (hKI x hx).1, (hKI x hx).2⟩
  have hsm : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) 1 (flowParam Φ ψ) O := fun x hx ↦
    ((hΦ.contMDiffAt_flowParam hT h0 (h.embedding.contMDiffAt hx.1) hx.2).2.of_le (by simp)).contMDiffWithinAt
  let Q : CoordSpace d → CoordSpace d → CoordSpace d → ℝ := fun x v w ↦
    g.val (flowParam Φ ψ x) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x v) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x w)
  have hQ : ∀ v, ∃ C, ∀ x ∈ innerDomain I Φ N ψ, |Q x v v| ≤ C := fun v ↦ by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((g.continuousOn_val_mfderiv hOo hsm v).mono hKO)
    exact ⟨C, fun x hx ↦ hC x (subset_closure hx)⟩
  choose C hC using hQ
  have hpol : ∀ x v w, Q x v w = (Q x (v + w) (v + w) - Q x v v - Q x w w) / 2 := fun x v w ↦ by
    let A : CoordSpace d →L[ℝ] E := mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x
    let G : E →L[ℝ] E →L[ℝ] ℝ := g.val (flowParam Φ ψ x)
    have hs : G (A w) (A v) = G (A v) (A w) := g.symm _ _ _
    change G (A v) (A w) = (G (A (v + w)) (A (v + w)) - G (A v) (A v) - G (A w) (A w)) / 2
    rw [map_add, map_add, map_add, add_apply, add_apply, hs]
    ring
  -- `g(T, T)` on the closure of `N`
  have hTc : Continuous fun p ↦ g.val p (T p) (T p) := g.continuous_val_self.comp hT.continuous
  obtain ⟨p, hp, hpm⟩ := h.isCompact.exists_isMaxOn ⟨ψ 0, subset_closure (h.mem_of_ball (_root_.Metric.mem_ball_self one_pos))⟩ hTc.continuousOn
  refine ⟨∑ μ : Fin (d + 1), ∑ ν : Fin (d + 1), (|C (stdVec μ + stdVec ν)| + |C (stdVec μ)| + |C (stdVec ν)|), g.val p (T p) (T p), (hF p).1, fun x hx ↦ ⟨fun μ ν ↦ ?_, ?_⟩⟩
  · have h1 : |Q x (stdVec μ) (stdVec ν)| ≤ |C (stdVec μ + stdVec ν)| + |C (stdVec μ)| + |C (stdVec ν)| := by
      rw [hpol]
      have a1 := (hC (stdVec μ + stdVec ν) x hx).trans (le_abs_self _)
      have a2 := (hC (stdVec μ) x hx).trans (le_abs_self _)
      have a3 := (hC (stdVec ν) x hx).trans (le_abs_self _)
      rw [abs_le] at a1 a2 a3 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    refine h1.trans ?_
    exact (Finset.single_le_sum (f := fun ν ↦ |C (stdVec μ + stdVec ν)| + |C (stdVec μ)| + |C (stdVec ν)|) (fun _ _ ↦ by positivity) (Finset.mem_univ ν)).trans
      (Finset.single_le_sum (f := fun μ ↦ ∑ ν : Fin (d + 1), (|C (stdVec μ + stdVec ν)| + |C (stdVec μ)| + |C (stdVec ν)|)) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ μ))
  · have h1 := h.mfderiv_flowParam_stdVec hΦ hT hF hx
    have key : ∀ a b : E, a = b → (g.val (flowParam Φ ψ x) : E →L[ℝ] E →L[ℝ] ℝ) a a = (g.val (flowParam Φ ψ x) : E →L[ℝ] E →L[ℝ] ℝ) b b := by rintro a _ rfl; rfl
    refine (key _ _ h1).trans_le ?_
    exact hpm (subset_closure (hx.2 _ right_mem_uIcc).2)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] hT hF hd [SigmaCompactSpace M] in
/-- `D_{ψ,1}` is connected: along the time every point goes to `{0} × B_1(0)`. -/
theorem isConnected_innerDomain : IsConnected (innerDomain I Φ N ψ) := by
  have h00 : (0 : EuclideanSpace ℝ (Fin d)) ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := _root_.Metric.mem_ball_self one_pos
  have hs : ∀ y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, flowPoint 0 y ∈ innerDomain I Φ N ψ := fun y hy ↦ mem_innerDomain.2 ⟨hy, h.zero_mem_innerTimes hΦ hy⟩
  refine ⟨⟨_, hs 0 h00⟩, isPreconnected_of_forall (flowPoint 0 0) fun x hx ↦ ?_⟩
  have c1 : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ (flowPoint 0 y : CoordSpace d) := (continuous_flowPoint₂ (d := d)).comp (continuous_const.prodMk continuous_id)
  have c2 : Continuous fun r : ℝ ↦ (flowPoint r (spacePart d x) : CoordSpace d) := (continuous_flowPoint₂ (d := d)).comp (continuous_id.prodMk continuous_const)
  have p1 := (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1).isPreconnected.image _ c1.continuousOn
  have p2 := (isPreconnected_uIcc (a := (0 : ℝ)) (b := x 0)).image _ c2.continuousOn
  have m0 : (flowPoint 0 (0 : EuclideanSpace ℝ (Fin d)) : CoordSpace d) ∈ (fun y : EuclideanSpace ℝ (Fin d) ↦ (flowPoint 0 y : CoordSpace d)) '' _root_.Metric.ball 0 1 := ⟨0, h00, rfl⟩
  have m1 : (flowPoint 0 (spacePart d x) : CoordSpace d) ∈ (fun y : EuclideanSpace ℝ (Fin d) ↦ (flowPoint 0 y : CoordSpace d)) '' _root_.Metric.ball 0 1 := ⟨_, hx.1, rfl⟩
  have m2 : (flowPoint 0 (spacePart d x) : CoordSpace d) ∈ (fun r : ℝ ↦ (flowPoint r (spacePart d x) : CoordSpace d)) '' uIcc 0 (x 0) := ⟨0, left_mem_uIcc, rfl⟩
  have m3 : x ∈ (fun r : ℝ ↦ (flowPoint r (spacePart d x) : CoordSpace d)) '' uIcc 0 (x 0) := ⟨x 0, right_mem_uIcc, flowPoint_spacePart x⟩
  refine ⟨_, union_subset ?_ ?_, .inl m0, .inr m3, p1.union _ m1 m2 p2⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hs y hy
  · rintro _ ⟨r, hr, rfl⟩
    exact mem_innerDomain.2 ⟨hx.1, (ordConnected_innerTimes _).out (h.zero_mem_innerTimes hΦ hx.1) hx.2 |> fun h' ↦ by
      rcases le_total 0 (x 0) with h'' | h''
      · rw [uIcc_of_le h''] at hr; exact h' hr
      · rw [uIcc_of_ge h''] at hr; exact (ordConnected_innerTimes _).out hx.2 (h.zero_mem_innerTimes hΦ hx.1) hr⟩

end IsPrecompactSlice

/-- **Sbierski 1507.00601, Theorem 5.7** (`:1241–1245`). `(M, g)` is a time-oriented Lorentzian manifold with a continuous metric, Hausdorff, second countable, of dimension `d + 1 ≥ 2`; `N` is an open subset with compact
closure; `ψ` is a smooth embedding of the ball `B_2(0)` of `ℝ^d`, and `κ = ψ|_{B_1(0)}`, with values in `N`, is a Cauchy hypersurface of `(N, g)` in the sense of Definition 2.12, so that `N` is globally hyperbolic. Then `N` is
connected and `diam_s(N) < ∞`. -/
theorem sbierski_theorem_5_7 [SecondCountableTopology M] (τ : TimeOrientation g) (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d) (N : Opens M) (hN : IsCompact (closure (N : Set M)))
    {ψ : EuclideanSpace ℝ (Fin d) → M} (hψ : IsSmoothBallEmbedding E ψ) {κ : openUnitBall (EuclideanSpace ℝ (Fin d)) → N} (hκ : ∀ y, (κ y).1 = ψ y)
    (hC : (τ.restrict N).IsCauchyHypersurface (EuclideanSpace ℝ (Fin d)) κ) :
    ConnectedSpace N ∧ (∃ χ : OpenPartialHomeomorph N (CoordSpace d), χ.source = univ ∧ (g.restrict N).IsRegularFlowChart χ) ∧ (τ.restrict N).spacelikeDiam < ⊤ := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  haveI : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
  have h := IsPrecompactSlice.of_isCauchyHypersurface (by omega) hN hψ hκ hC
  obtain ⟨T, hT, hF⟩ := τ.exists_contMDiff_isFutureTimelike
  obtain ⟨I, Φ, hΦ⟩ := exists_isMaximalFlow hT
  haveI : Nonempty N := ⟨κ ⟨0, _root_.Metric.mem_ball_self one_pos⟩⟩
  obtain ⟨χ, hχs, hχt, hχ, hχ1, hχ2⟩ := h.exists_chart hΦ hT hF hd
  obtain ⟨χN, hχN⟩ := exists_isPullChart (g := g) (gN := g.restrict N) hd hd contMDiff_subtype_val (g.restrict_isIsometricMap N) Subtype.val_injective hχ1 hχ2 isOpen_univ
  have hsrc : χN.source = univ := eq_univ_of_forall fun p ↦ (hχN.mem_source p).2 ⟨by rw [hχs]; exact p.2, trivial⟩
  have htgt : χN.target = innerDomain I Φ N ψ := by
    ext x
    rw [hχN.mem_target, ← hχt]
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_, trivial⟩⟩
    rw [Subtype.range_coe, ← hχs]; exact χ.map_target hx
  -- the lines
  have hline : ∀ y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, EqOn (fun s ↦ Φ s (ψ y)) (fun s ↦ (χN.symm (flowPoint s y)).1) (innerTimes I Φ N ψ y) := fun y hy s hs ↦ by
    have h1 : (χN.symm (flowPoint s y)).1 = _ := hχN.symm_apply (flowPoint s y) (by rw [htgt]; exact mem_innerDomain.2 ⟨hy, hs⟩)
    change _ = (χN.symm (flowPoint s y)).1
    rw [h1, hχ, flowParam_flowPoint]
  have hflow : (g.restrict N).IsFlowLineChart χN (_root_.Metric.ball 0 1) (innerTimes I Φ N ψ) := by
    refine ⟨hχN.contMDiffOn, hχN.contMDiffOn_symm, ?_, ?_, fun y hy ↦ ?_, fun y _ ↦ ordConnected_innerTimes y, fun y hy ↦ ⟨0, h.zero_mem_innerTimes hΦ hy⟩, fun y hy p ↦ ?_⟩
    · obtain ⟨C, c, hc, hb⟩ := h.exists_component_bounds hΦ hT hF hd
      have key : ∀ f : CoordSpace d → M, f = flowParam Φ ψ → ∀ (x : CoordSpace d) (v w : CoordSpace d),
          (g.val (f x) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) f x v) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) f x w) : ℝ) =
            g.val (flowParam Φ ψ x) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x v) (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x w) := by rintro _ rfl _ _ _; rfl
      have hcomp : ∀ x ∈ χN.target, ∀ μ ν, (g.restrict N).components χN x μ ν = _ := fun x hx μ ν ↦ (hχN.components x hx μ ν).trans (key χ.symm (funext hχ) x (stdVec μ) (stdVec ν))
      refine ⟨C, c, hc, fun x hx ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hb x (by rwa [← htgt])
      exact ⟨fun μ ν ↦ by rw [hcomp x hx]; exact h1 μ ν, by rw [hcomp x hx]; exact h2⟩
    · rw [htgt]
      ext x
      constructor
      · intro hx; exact mem_iUnion₂.2 ⟨_, hx.1, x 0, hx.2, flowPoint_spacePart x⟩
      · intro hx
        obtain ⟨y, hy, s, hs, rfl⟩ := mem_iUnion₂.1 hx
        exact mem_innerDomain.2 ⟨hy, hs⟩
    · have h1 : Continuous fun r : ℝ ↦ (flowPoint r y : CoordSpace d) := (continuous_flowPoint₂ (d := d)).comp (continuous_id.prodMk continuous_const)
      convert (h.isOpen_innerDomain hΦ hT hF).preimage h1 using 1
      ext s; exact ⟨fun hs ↦ mem_innerDomain.2 ⟨hy, hs⟩, fun hs ↦ (mem_innerDomain.1 hs).2⟩
    · have h1 := h.isInextendibleTimelike hΦ hT hF hy
      exact ⟨fun hp ↦ h1.not_isFutureEnd p.1 p.2 ((hp.map continuous_subtype_val.continuousAt).congr (hline y hy)),
        fun hp ↦ h1.not_isPastEnd p.1 p.2 ((hp.map continuous_subtype_val.continuousAt).congr (hline y hy))⟩
  have hreg := hflow.isRegularFlowChart_of_convex (convex_ball _ _) (lt_top_iff_ne_top.2 _root_.Metric.isBounded_ball.ediam_ne_top)
  haveI hconn : ConnectedSpace N := by
    have h1 : IsConnected (χN.symm '' χN.target) := by
      rw [htgt]
      exact (h.isConnected_innerDomain hΦ).image _ (by rw [← htgt]; exact χN.continuousOn_symm)
    rw [χN.symm_image_target_eq_source, hsrc] at h1
    exact connectedSpace_iff_univ.2 h1
  refine ⟨hconn, ⟨χN, hsrc, hreg⟩, ?_⟩
  obtain ⟨C, hC', hb⟩ := exists_hypersurfaceDiam_le.{u, v, u, v} hd hd1 (K := Unit) (ψ := fun _ ↦ χN) (fun _ ↦ hreg) (by rw [iUnion_const, hsrc])
  exact (TimeOrientation.spacelikeDiam_le fun F _ _ Sig _ _ ι hι ↦ hb (τ.restrict N) F Sig ι hι).trans_lt hC'

/-- **The same with ETT's notion of Cauchy surface in the hypothesis**: if `Σ = ψ(B_1(0))` is a Cauchy surface of `(N, g)` for ETT, it is a Cauchy hypersurface in the sense of Definition 2.12. That `κ` is a smooth embedded
hypersurface follows from `ψ`. So the theorem does not depend on OQ-114. -/
theorem sbierski_theorem_5_7_of_isCauchySurface [SecondCountableTopology M] (τ : TimeOrientation g) (hd : finrank ℝ E = d + 1) (hd1 : 1 ≤ d) (N : Opens M) (hN : IsCompact (closure (N : Set M)))
    {ψ : EuclideanSpace ℝ (Fin d) → M} (hψ : IsSmoothBallEmbedding E ψ) {κ : openUnitBall (EuclideanSpace ℝ (Fin d)) → N} (hκ : ∀ y, (κ y).1 = ψ y)
    (hC : (τ.restrict N).causality.IsCauchySurface (range κ)) : ConnectedSpace N ∧ (τ.restrict N).spacelikeDiam < ⊤ := by
  have h := sbierski_theorem_5_7 τ hd hd1 N hN hψ hκ (TimeOrientation.isCauchyHypersurface_of_isCauchySurface (by omega) (hψ.isEmbeddedHypersurface hd hκ) hC)
  exact ⟨h.1, h.2.2⟩

end Lorentz
