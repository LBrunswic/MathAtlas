import Lorentz.NullGeodesic.Curve

/-!
# Causal curves in an achronal set, and two metrics that agree up to the boundary

Target T-lor-null-geodesics (`programme/roadmap.toml`; layer 3), part 3: the use of O'Neill's Proposition 10.46
by ERS 1802.03020, Theorem 4.64, Step 2 (`ghd_02_19.tex:880`). No label is marked.

> « […] implies that ∂V₀ ∩ J⁺(S, U₁) is achronal. Hence, the past directed causal curve γ : [0,1] → U₁ with
> γ(0) = q and γ(1) = r is a null geodesic. […] by the smoothness of u₂, γ is also a past directed null geodesic
> in the globally hyperbolic U₂ »

`A` is **any** set; in the use it is `∂V₀ ∩ J⁺(S, U₁)`, which is not open. It is achronal in the open set `U`: no
`x ≪_U y` with `x, y ∈ A`. For `U = ⊤` this is `Causal.Causality.IsAchronal`.

* `TimeOrientation.exists_isNullGeodesicOn_of_achronal`: a causal curve of `U` over an interval `I`, with values in
  `A`, runs, between any two times between which it is not constant, along a **null geodesic contained in `A`**, C²,
  with a null velocity at every time.
* `TimeOrientation.causalCurveIn_of_achronal`: **such a curve is causal for any other metric** `(g₂, τ₂)` whose
  future cones contain the null future-directed vectors of `g` at the points of the curve. `g₂` is only continuous,
  and nothing is asked off the curve.
* `Metric.IsGeodesicOn.of_mem_closure`, `TimeOrientation.IsNullGeodesicOn.of_mem_closure`: if `g = g₂` on an open
  set `O`, a geodesic of `g` contained in the closure of `O` is one of `g₂`: the Christoffel maps agree on
  the closure, by continuity of the first derivatives.
* `TimeOrientation.causalCurveIn_of_mem_closure`: **the form of the use**, for `A` in the closure of an `O` where
  `g = g₂`: the curve is causal for `g₂`, which is only continuous. The orientations are compared along the curve;
  `TimeOrientation.val_field_neg_of_mem_closure`: it is enough to compare them on `O`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g` of class C², `M` of class C³, Hausdorff, `E` finite-dimensional | ✓ carried |
| `g₂` | ⚠ weakened: C⁰ for the curves, C¹ for the geodesics |
| `A` closed, a topological hypersurface | ⚠ weakened: not used |
| the curve is past-directed in the paper | read backwards: `c` is future-directed here |

## SCOPE (disclosed)

* That `∂V₀ ∩ J⁺(S)` is achronal, and that the curve from `r` to `q` stays in it, are the consumer's
  (`Lorentz.QuasilinearFrontier`).
* Both metrics are on one manifold `M`: in the use, `M = U₁ ∩ U₂` and `Metric.restrict`. So the theorems apply to the
  part of the curve that is in `U₂`, over an interval `I` that may be half-open. That the curve does not leave `U₂`
  before `S` needs more, and is the consumer's: a curve without past end point in `U₂` meets the Cauchy surface `S`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ### Two metrics that agree on an open set -/

namespace Metric

variable {g g₂ : Metric E M} {O : Set M}

/-- Near a point of `O` the coefficients of the two metrics agree in every chart; at a point of the closure of
`O` they agree, with their first derivatives. -/
theorem coordIn_eq_of_mem_closure [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1) (hg₂ : g₂.IsCkMetric 1)
    (hO : IsOpen O) (h : ∀ x ∈ O, g.val x = g₂.val x) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {x : M} (hx : x ∈ closure O) (hxe : x ∈ e.source) :
    g.coordIn e (e x) = g₂.coordIn e (e x) ∧
      fderiv ℝ (g.coordIn e) (e x) = fderiv ℝ (g₂.coordIn e) (e x) := by
  set T : Set E := e.target ∩ e.symm ⁻¹' O with hT
  have hTo : IsOpen T := e.isOpen_inter_preimage_symm hO
  have hxT : e x ∈ closure T := by
    have h1 : x ∈ closure (e.source ∩ O) := e.open_source.inter_closure ⟨hxe, hx⟩
    refine closure_mono ?_ (mem_closure_image (e.continuousAt hxe) h1)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨e.map_source hz.1, by rw [mem_preimage, e.left_inv hz.1]; exact hz.2⟩
  have heq : ∀ y ∈ T, g.coordIn e y = g₂.coordIn e y := fun y hy ↦
    congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B.bilinearComp (dsymm e y) (dsymm e y)) (h _ hy.2)
  have hev : ∀ y ∈ T, g.coordIn e =ᶠ[𝓝 y] g₂.coordIn e := fun y hy ↦
    eventually_of_mem (hTo.mem_nhds hy) heq
  haveI : NeBot (𝓝[T] (e x)) := mem_closure_iff_nhdsWithin_neBot.1 hxT
  have hy : e x ∈ e.target := e.map_source hxe
  have c1 := hg.contDiffAt_coordIn (k := 2) (by norm_num) he hy
  have c2 := hg₂.contDiffAt_coordIn (k := 2) (by norm_num) he hy
  constructor
  · refine tendsto_nhds_unique (((c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_)
      (c2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := T)))
    filter_upwards [self_mem_nhdsWithin] with y hy using heq y hy
  · have d1 := (c1.fderiv_right (m := 0) (by norm_num)).continuousAt
    have d2 := (c2.fderiv_right (m := 0) (by norm_num)).continuousAt
    refine tendsto_nhds_unique ((d1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      (d2.tendsto.mono_left (nhdsWithin_le_nhds (s := T)))
    filter_upwards [self_mem_nhdsWithin] with y hy using (hev y hy).fderiv_eq

/-- The two metrics agree on the closure of `O`, by continuity only; `O` is any set. -/
theorem val_eq_of_mem_closure (h : ∀ x ∈ O, g.val x = g₂.val x) {x : M} (hx : x ∈ closure O) :
    g.val x = g₂.val x := by
  have h1 : ∀ a : TangentSpace 𝓘(ℝ, E) x, g.val x a a = g₂.val x a a := fun a ↦ by
    have h2 : (⟨x, a⟩ : TangentBundle 𝓘(ℝ, E) M) ∈
        closure ((fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1) ⁻¹' O) :=
      (FiberBundle.isOpenMap_proj E (TangentSpace 𝓘(ℝ, E) : M → Type u)).preimage_closure_subset_closure_preimage hx
    have h3 := isClosed_eq g.continuous_val_self g₂.continuous_val_self
    exact closure_minimal (fun p hp ↦ congrArg (fun B ↦ B p.2 p.2) (h p.1 hp)) h3 h2
  ext a b
  have h2 := h1 (a + b)
  simp only [map_add, add_apply, h1 a, h1 b, g.symm x b a, g₂.symm x b a] at h2
  linarith

/-- **A geodesic contained in the closure of an open set where `g = g₂` is a geodesic of `g₂`.** The curve may lie
in the boundary of `O`. -/
theorem IsGeodesicOn.of_mem_closure [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1) (hg₂ : g₂.IsCkMetric 1)
    (hO : IsOpen O) (h : ∀ x ∈ O, g.val x = g₂.val x) {γ : ℝ → M} {J : Set ℝ} (hγ : g.IsGeodesicOn γ J)
    (hJ : ∀ t ∈ J, γ t ∈ closure O) : g₂.IsGeodesicOn γ J := fun t ht ↦ by
  obtain ⟨U, hU, h1, v, hv⟩ := hγ t ht
  refine ⟨U, hU, h1, v, isIntegralCurveOn_sprayIn_iff.2 fun s hs ↦ ?_⟩
  obtain ⟨h2, h3⟩ := isIntegralCurveOn_sprayIn_iff.1 hv s hs
  refine ⟨h2, ?_⟩
  obtain ⟨h4, h5⟩ := coordIn_eq_of_mem_closure hg hg₂ hO h
    (IsManifold.chart_mem_maximalAtlas (γ t)) (hJ s hs.1) (h1 hs)
  have h6 : g₂.christoffelIn (chartAt E (γ t)) (chartAt E (γ t) (γ s)) =
      g.christoffelIn (chartAt E (γ t)) (chartAt E (γ t) (γ s)) := by
    rw [christoffelIn, christoffelIn, christoffel, christoffel, h4, h5]
  rw [h6]
  exact h3

end Metric

namespace TimeOrientation

variable {g g₂ : Metric E M} {τ : TimeOrientation g} {τ₂ : TimeOrientation g₂} {O : Set M}

/-- Null future-directed vectors at a point where the two metrics are equal and the two orienting fields are in
the same cone. -/
theorem IsFutureNull.of_val_eq {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (hv : τ.IsFutureNull v)
    (h : g.val x = g₂.val x) (hτ : g.val x (τ.field x) (τ₂.field x) < 0) : τ₂.IsFutureNull v := by
  have h1 : g.IsTimelike (τ₂.field x) := by
    change g.val x _ _ < 0
    rw [h]; exact τ₂.timelike x
  have h2 := g.val_neg_of_val_neg (τ.timelike x) h1 hτ hv.1.1 hv.1.2
  refine ⟨⟨⟨hv.1.1.1, ?_⟩, ?_⟩, ?_⟩
  · rw [← h]; exact hv.1.1.2
  · rw [← h]; exact h2
  · rw [← h]; exact hv.2

/-- The time orientations agree at the points of the closure of `O` as soon as they agree on `O`. -/
theorem val_field_neg_of_mem_closure (h : ∀ x ∈ O, g.val x = g₂.val x)
    (hτ : ∀ x ∈ O, g.val x (τ.field x) (τ₂.field x) < 0) {x : M} (hx : x ∈ closure O) :
    g.val x (τ.field x) (τ₂.field x) < 0 := by
  have h1 : g.IsTimelike (τ₂.field x) := by
    change g.val x _ _ < 0
    rw [Metric.val_eq_of_mem_closure h hx]; exact τ₂.timelike x
  exact lt_of_le_of_ne (closure_minimal (fun y hy ↦ (hτ y hy).le)
    (isClosed_le (τ.continuous_val_field.comp τ₂.continuous_field) continuous_const) hx)
    (τ.val_field_ne_zero h1.isCausalVector)

/-- **A null geodesic of `g` contained in the closure of an open set where `g = g₂` is a null geodesic of
`g₂`**, the time orientations agreeing along it. -/
theorem IsNullGeodesicOn.of_mem_closure [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsCkMetric 1)
    (hg₂ : g₂.IsCkMetric 1) (hO : IsOpen O) (h : ∀ x ∈ O, g.val x = g₂.val x) {γ : ℝ → M} {J : Set ℝ}
    (hγ : τ.IsNullGeodesicOn γ J) (hJ : ∀ t ∈ J, γ t ∈ closure O)
    (hτ : ∀ t ∈ J, g.val (γ t) (τ.field (γ t)) (τ₂.field (γ t)) < 0) : τ₂.IsNullGeodesicOn γ J :=
  ⟨hγ.1.of_mem_closure hg hg₂ hO h hJ, fun t ht ↦
    (hγ.2 t ht).of_val_eq (Metric.val_eq_of_mem_closure h (hJ t ht)) (hτ t ht)⟩

/-! ### Curves in an achronal set -/

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] {U W : Opens M} {A : Set M} {I : Set ℝ}
  {c : ℝ → M}

/-- **A causal curve in an achronal set is a null geodesic up to its parameter, and the geodesic is in the
set.** `A` is any set with no two points in the relation `≪_U`; `c` is a causal curve of `U` over the interval
`I` with values in `A`; `a ≤ b` are two times of `I` between which `c` is not constant. Then
`c = γ ∘ φ` on `[a, b]`, with `φ` continuous and monotone onto `[0, 1]` and `γ` a C² geodesic over `[0, 1]`,
contained in `A`, whose velocity is null and future-directed at every time. -/
theorem exists_isNullGeodesicOn_of_achronal (hg : g.IsCkMetric 2) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ τ.causality.lt U x y)
    (hc : τ.causality.CausalCurveIn U I c) (hcA : MapsTo c I A) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    (hne : ∃ t ∈ Icc a b, c t ≠ c a) :
    ∃ (γ : ℝ → M) (φ : ℝ → ℝ), τ.IsNullGeodesicOn γ (Icc 0 1) ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 γ (Icc 0 1) ∧
      MapsTo γ (Icc 0 1) A ∧ γ '' Icc 0 1 = c '' Icc a b ∧ ContinuousOn φ (Icc a b) ∧ MonotoneOn φ (Icc a b) ∧
      φ a = 0 ∧ φ b = 1 ∧ ∀ t ∈ Icc a b, c t = γ (φ t) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  rcases eqOn_or_isNullPregeodesicOn_of_not_lt hg hab (hc.curve a ha b hb) (hA _ (hcA ha) _ (hcA hb)) with h | h
  · obtain ⟨t, ht, h1⟩ := hne
    exact absurd (h t ht) h1
  obtain ⟨γ, φ, hγ, hφ, hm, h0, h1, e⟩ := h
  have him : γ '' Icc 0 1 = c '' Icc a b := by
    rw [← image_Icc_of_monotoneOn hab hφ hm h0 h1, image_image]
    exact image_congr fun t ht ↦ (e t ht).symm
  refine ⟨γ, φ, hγ, hγ.1.contMDiffOn (hg.of_le (by norm_num)) uniqueDiffOn_Icc_zero_one, ?_, him, hφ, hm, h0, h1, e⟩
  rw [mapsTo_iff_image_subset, him]
  rintro _ ⟨t, ht, rfl⟩
  exact hcA (hc.ordConnected.out ha hb ht)

/-- **A causal curve in an achronal set is causal for every other metric with the same null directions along
it.** `g₂` is any continuous metric on `M`, and `W` any open set that contains the curve. The cones are compared at
the points of the curve only, for the null vectors only. -/
theorem causalCurveIn_of_achronal (hg : g.IsCkMetric 2) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ τ.causality.lt U x y)
    (hc : τ.causality.CausalCurveIn U I c) (hcA : MapsTo c I A) (hW : MapsTo c I W)
    (hcone : ∀ t ∈ I, ∀ v : TangentSpace 𝓘(ℝ, E) (c t), τ.IsFutureNull v → τ₂.IsFutureCausal v) :
    τ₂.causality.CausalCurveIn W I c := by
  refine ⟨hc.nonempty, hc.ordConnected, fun a ha b hb ↦ ⟨fun t ht ↦ hW (hc.ordConnected.out ha hb ht),
    fun t ht N _ htN ↦ ?_⟩⟩
  have hsub : Icc a b ⊆ I := hc.ordConnected.out ha hb
  have hcc : ContinuousOn c (Icc a b) := (hc.curve a ha b hb).continuousOn τ.causality.isRelFamily_le
  obtain ⟨ε, hε, h1⟩ := _root_.Metric.mem_nhdsWithin_iff.1 (hcc t ht (N.isOpen.mem_nhds htN))
  refine ⟨t - ε, t + ε, by linarith, by linarith, fun s hs s' hs' h2 h3 h4 ↦ ?_⟩
  have hN : ∀ q ∈ Icc s s', c q ∈ N := fun q hq ↦ h1 ⟨by
    rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩, hs.1.trans hq.1, hq.2.trans hs'.2⟩
  by_cases hne : ∃ q ∈ Icc s s', c q ≠ c s
  · obtain ⟨γ, φ, hγ, hγ2, -, him, -, -, h5, h6, e⟩ :=
      exists_isNullGeodesicOn_of_achronal hg hA hc hcA (hsub hs) (hsub hs') h3.le hne
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ∃ q ∈ Icc s s', c q = γ r := fun r hr ↦ by
      have h7 : γ r ∈ c '' Icc s s' := him ▸ mem_image_of_mem γ hr
      exact h7
    have harc : IsArc (fun v ↦ τ₂.IsFutureCausal v) N γ (c s) (c s') := by
      refine ⟨hγ2.of_le (by norm_num), fun r hr ↦ ?_, fun r hr ↦ ?_, ?_, ?_⟩
      · obtain ⟨q, hq, h7⟩ := hmem r hr
        exact h7 ▸ hN q hq
      · obtain ⟨q, hq, h7⟩ := hmem r hr
        have key : ∀ y : M, c q = y → ∀ v : TangentSpace 𝓘(ℝ, E) y, τ.IsFutureNull v → τ₂.IsFutureCausal v := by
          rintro _ rfl
          exact hcone q (hc.ordConnected.out (hsub hs) (hsub hs') hq)
        exact key _ h7 _ (hγ.2 r hr)
      · rw [e s (left_mem_Icc.2 h3.le), h5]
      · rw [e s' (right_mem_Icc.2 h3.le), h6]
    exact .inr (Relation.TransGen.single ⟨γ, harc⟩)
  · push Not at hne
    rw [hne s' (right_mem_Icc.2 h3.le)]
    exact τ₂.causality.le_refl (hN s (left_mem_Icc.2 h3.le))

/-- **The form of ERS, Theorem 4.64, Step 2**: `g = g₂` on the open set `O`, and `A` is an achronal set of `U`
contained in the closure of `O`, for example a part of its boundary. A causal curve of `U` for `g` with values in `A`
is a causal curve for `g₂`, in every open `W` that contains it, if the two time orientations agree along it; it is
enough that they agree on `O` (`val_field_neg_of_mem_closure`). `g₂` is only continuous. -/
theorem causalCurveIn_of_mem_closure (hg : g.IsCkMetric 2)
    (h : ∀ x ∈ O, g.val x = g₂.val x) (hAO : A ⊆ closure O) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ τ.causality.lt U x y)
    (hc : τ.causality.CausalCurveIn U I c) (hcA : MapsTo c I A) (hW : MapsTo c I W)
    (hτ : ∀ t ∈ I, g.val (c t) (τ.field (c t)) (τ₂.field (c t)) < 0) : τ₂.causality.CausalCurveIn W I c := by
  exact causalCurveIn_of_achronal hg hA hc hcA hW fun t ht v hv ↦
    (hv.of_val_eq (Metric.val_eq_of_mem_closure h (hAO (hcA ht))) (hτ t ht)).1

end TimeOrientation

end Lorentz
