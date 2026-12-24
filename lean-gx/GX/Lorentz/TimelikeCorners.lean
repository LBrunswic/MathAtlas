import GX.Lorentz.MetricDomination
import GX.Lorentz.SmoothGraph

/-!
# BBS § 6.3: a closed time-like curve with corners gives a `C^∞` periodic time-like curve

Target `T-bbs-s6-timelike-corners` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N71 § 2), towards
`bbsthm:stabletime`; no row is marked. `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`.
**0 `sorry`**, standard axioms.

> […] such that $(X, g')$ is chronological, i.e. admits no periodic time-like curve. (l.2390–2391)

In the reading of record DEC-336 (d) a periodic time-like curve is of class `C¹`. Here it is proved that
closed curves with corners (piecewise `C¹`, the two velocities at each corner in one time cone), `C¹`
periodic curves and `C^∞` periodic curves give the same notion of chronological metric, on every `C^∞` manifold without boundary. DEC-336 (d) and SCOPE (a) of
`GX/Lorentz/MetricDomination.lean` had this argued by hand.

## Main declarations

* § 1 `exists_rounding`: the corner in a normed space. The rounded curve is
  `A(t − ψ) + B(ψ) − e₀`, `ψ` the `C^∞` positive part of `t` (`GX.SmoothGraph.smoothPos`): its velocity is
  `(1 − ψ′) A′ + ψ′ B′`, near the segment between the two velocities at the corner.
* § 2 `vel`, `pairing` (velocity, and `g_x(v, w)`, for vectors of the model space); `pairing_segment`,
  `pairing_trans` (the time cones); `exists_form` (the metric in a chart); `vel_affine`, `vel_chart`.
* §§ 3–4 `GoodAt`, `IsTimelikeOn`; `exists_corner`, the rounding of one corner in `X`.
* § 5 `IsCorneredLoop`, a closed time-like curve with corners, without a time orientation;
  `IsCorneredLoop.exists_periodic`, all its corners rounded in the class `C^r`, `1 ≤ r ≤ ∞`.
* § 6 `exists_chord`, `exists_corneredLoop_of_periodic`: a `C¹` periodic time-like curve is replaced by
  segments in charts; `IsCorneredLoop.exists_smooth`: piecewise `C¹` to `C^∞`.
* § 7 `exists_isPeriodicTimelikeCurve`: **the target**. `isChronological_iff_chain`,
  `isChronological_iff_corneredLoop`, `isChronological_iff_smooth`: the notions agree.
  `no_closed_causal_chain` (stably causal metrics); `isChronological_iff_relational`,
  `isStablyCausal_relational` (against `GX.IsChronological`, `GX.IsStablyCausal`).
* § 8 `cylinder_polygon`, `cylinder_polygon_periodic`: an instance with two true corners.

## Hypothesis checklist

| the target | here |
|---|---|
| « Hausdorff » | ⚠ weakened: not used. The changes are local in the parameter, and each is made in one chart |
| « `C^∞` manifold X » | ✓ `IsManifold I ∞ X` |
| « without boundary » | ✓ `BoundarylessManifold I X`: every point is interior; the model `I` itself may have a boundary. Used at the corners and the chords |
| « of finite dimension » | ⚠ weakened: not used; `E` is any real normed space |
| « time-oriented LorentzMetric (g, V) » | ✓ `g : LorentzMetric I X`, `g.IsTimeOrientation V` |
| « finite non-empty chain of future time-like arcs goes from x to x » | ✓ `TransGen (fun a b ↦ ∃ c, g.IsTimelikeArc V U c a b) x x` |
| arcs in a set `U` | ✓ `U` open, and the periodic curve stays in `U`. A chain in any set is one in `univ`, which is open: this is the form of `isChronological_iff_chain` |
| « a `C¹` periodic curve with time-like velocity » | ✓ `g.IsPeriodicTimelikeCurve c`, and more: `c` is `C^∞`, stays in `U`, is future directed |

## SCOPE (disclosed)

* **(a) Boundary.** Nothing is said, true or false, of a manifold with boundary.
* **(b) The point `x`.** The periodic curve is not claimed to pass through `x`, nor through the ends of
  the arcs: the corners are cut.
* **(c) Corners.** Without a time orientation the condition at a corner is `g(u, w) < 0`, `u` and `w`
  being the two velocities. It cannot be dropped: two opposite velocities give a curve that goes to and fro.
  This last remark is argued, not formalized.
* **(d) Relational notions.** `isChronological_iff_relational` and `isStablyCausal_relational` take the
  Causality of `(g, V)`, and that of `(g′, V)`, as data (`LorentzMetric.IsCausalityOf`); that they exist is
  proved in `GX/Lorentz/TemporalMetric.lean` (`LorentzMetric.isCausalityOf_causality`). The converse of the second is not claimed.
* **(e)** The infinitely differentiable class is `C^∞`, not analytic: `r ≤ ∞`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set TopologicalSpace Relation Filter
open scoped Manifold ContDiff Topology
open GX.MetricDomination

set_option maxSynthPendingDepth 3

noncomputable section

namespace GX.TimelikeCorners

universe u v w

/-! ### § 1. Rounding a corner in a normed space -/

section Rounding

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Rounding a corner in a normed space.** `A` on `[−η, 0]` and `B` on `[0, η]` are of class `C^r`,
`1 ≤ r ≤ ∞`, and meet at `e₀`; `W` is an open set of pairs (point, velocity) that contains `(e₀, z)`
for every `z` of the segment between the two velocities at the corner. Then there is, on an interval
`(−η′, η′)`, a curve `e` of class `C^r`, whose points and velocities stay in `W`, equal to `A` before `−ε` and to `B` after `ε`:
`e = A(t − ψ) + B(ψ) − e₀`, where `ψ = smoothPos ε t` is the `C^∞` positive part. -/
theorem exists_rounding {r : ℕ∞ω} (hr1 : 1 ≤ r) (hr : r ≤ ∞) {η : ℝ} (hη : 0 < η) {A B : ℝ → F}
    {e₀ : F} (hA : ContDiffOn ℝ r A (Icc (-η) 0)) (hB : ContDiffOn ℝ r B (Icc 0 η))
    (hA0 : A 0 = e₀) (hB0 : B 0 = e₀) {W : Set (F × F)} (hW : IsOpen W)
    (h : ∀ θ ∈ Icc (0 : ℝ) 1, (e₀, (1 - θ) • derivWithin A (Icc (-η) 0) 0 +
      θ • derivWithin B (Icc 0 η) 0) ∈ W) :
    ∃ η' ∈ Ioc 0 η, ∃ ε ∈ Ioo 0 η', ∃ e : ℝ → F, ∀ t ∈ Ioo (-η') η',
      ContDiffAt ℝ r e t ∧ (e t, deriv e t) ∈ W ∧ (t ≤ -ε → e t = A t) ∧ (ε ≤ t → e t = B t) := by
  have hη' : -η < 0 := by linarith
  set A' := derivWithin A (Icc (-η) 0) with hA'
  set B' := derivWithin B (Icc 0 η) with hB'
  have cA' : ContinuousOn A' (Icc (-η) 0) :=
    hA.continuousOn_derivWithin (uniqueDiffOn_Icc hη') hr1
  have cB' : ContinuousOn B' (Icc 0 η) := hB.continuousOn_derivWithin (uniqueDiffOn_Icc hη) hr1
  -- everything read through the projections on the two intervals
  set p : ℝ → ℝ := fun s ↦ max (-η) (min s 0) with hp
  set q : ℝ → ℝ := fun s ↦ max 0 (min s η) with hq
  have pc : Continuous p := by fun_prop
  have qc : Continuous q := by fun_prop
  have pm : ∀ s, p s ∈ Icc (-η) 0 := fun s ↦ ⟨le_max_left _ _, max_le hη'.le (min_le_right _ _)⟩
  have qm : ∀ s, q s ∈ Icc 0 η := fun s ↦ ⟨le_max_left _ _, max_le hη.le (min_le_right _ _)⟩
  have pe : ∀ s ∈ Icc (-η) 0, p s = s := fun s hs ↦ by simp [hp, hs.1, hs.2]
  have qe : ∀ s ∈ Icc 0 η, q s = s := fun s hs ↦ by simp [hq, hs.1, hs.2]
  set Φ : (ℝ × ℝ) × ℝ → F × F := fun x ↦ (A (p x.1.1) + B (q x.1.2) - e₀,
    (1 - x.2) • A' (p x.1.1) + x.2 • B' (q x.1.2)) with hΦ
  have c1 : Continuous fun s ↦ A (p s) := hA.continuousOn.comp_continuous pc pm
  have c2 : Continuous fun s ↦ B (q s) := hB.continuousOn.comp_continuous qc qm
  have c3 : Continuous fun s ↦ A' (p s) := cA'.comp_continuous pc pm
  have c4 : Continuous fun s ↦ B' (q s) := cB'.comp_continuous qc qm
  have cΦ : Continuous Φ := by
    refine Continuous.prodMk ?_ ?_
    · exact ((c1.comp (continuous_fst.comp continuous_fst)).add
        (c2.comp (continuous_snd.comp continuous_fst))).sub continuous_const
    · exact ((continuous_const.sub continuous_snd).smul
        (c3.comp (continuous_fst.comp continuous_fst))).add
          (continuous_snd.smul (c4.comp (continuous_snd.comp continuous_fst)))
  have p0 : p 0 = 0 := pe 0 ⟨hη'.le, le_rfl⟩
  have q0 : q 0 = 0 := qe 0 ⟨le_rfl, hη.le⟩
  have h1 : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0), ∀ θ ∈ Icc (0 : ℝ) 1, Φ (x, θ) ∈ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦ ?_
    refine cΦ.continuousAt.eventually_mem (hW.mem_nhds ?_)
    have := h θ hθ
    simpa [hΦ, p0, q0, hA0, hB0] using this
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set η' := min η (δ / 2) with hη'd
  have hη'0 : 0 < η' := lt_min hη (by linarith)
  have hη'1 : η' ≤ η := min_le_left _ _
  have hη'2 : η' < δ := (min_le_right _ _).trans_lt (by linarith)
  set ε := η' / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hεη : ε < η' := by linarith
  set ψ := GX.SmoothGraph.smoothPos ε with hψ
  have ψ0 : ∀ t, 0 ≤ ψ t := fun t ↦ (le_max_right _ _).trans (GX.SmoothGraph.smoothPos_mem hε0 t).1
  have ψ1 : ∀ t, t ≤ ψ t := fun t ↦ (le_max_left _ _).trans (GX.SmoothGraph.smoothPos_mem hε0 t).1
  have ψ2 : ∀ t ∈ Ioo (-η') η', ψ t ≤ η' := fun t ht ↦ by
    have := GX.SmoothGraph.monotone_smoothPos (η := ε) ht.2.le
    rwa [GX.SmoothGraph.smoothPos_of_ge hε0 hεη.le] at this
  have ψ3 : ∀ t ∈ Ioo (-η') η', -η' ≤ t - ψ t := fun t ht ↦ by
    have := GX.SmoothGraph.monotone_sub_smoothPos (η := ε) ht.1.le
    simpa [GX.SmoothGraph.smoothPos_of_le hε0 (x := -η') (by linarith)] using this
  have mA : MapsTo (fun t ↦ t - ψ t) (Ioo (-η') η') (Icc (-η) 0) := fun t ht ↦
    ⟨by linarith [ψ3 t ht], by linarith [ψ1 t]⟩
  have mB : MapsTo ψ (Ioo (-η') η') (Icc 0 η) := fun t ht ↦ ⟨ψ0 t, (ψ2 t ht).trans hη'1⟩
  have sψ : ContDiff ℝ r ψ := (GX.SmoothGraph.contDiff_smoothPos ε).of_le hr
  refine ⟨η', ⟨hη'0, hη'1⟩, ε, ⟨hε0, hεη⟩, fun t ↦ A (t - ψ t) + B (ψ t) - e₀, fun t ht ↦ ?_⟩
  have hn : Ioo (-η') η' ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  refine ⟨?_, ?_, fun h3 ↦ ?_, fun h3 ↦ ?_⟩
  · refine ContDiffWithinAt.contDiffAt (s := Ioo (-η') η') ?_ hn
    exact (((hA _ (mA ht)).comp t (contDiff_id.sub sψ).contDiffWithinAt mA).add
      ((hB _ (mB ht)).comp t sψ.contDiffWithinAt mB)).sub contDiffWithinAt_const
  · set θ := GX.SmoothGraph.smoothWeight ε t with hθ
    have d0 : HasDerivAt ψ θ t := GX.SmoothGraph.hasDerivAt_smoothPos ε t
    have dA : HasDerivWithinAt A (A' (t - ψ t)) (Icc (-η) 0) (t - ψ t) :=
      ((hA _ (mA ht)).differentiableWithinAt (by exact (zero_lt_one.trans_le hr1).ne')).hasDerivWithinAt
    have dB : HasDerivWithinAt B (B' (ψ t)) (Icc 0 η) (ψ t) :=
      ((hB _ (mB ht)).differentiableWithinAt (by exact (zero_lt_one.trans_le hr1).ne')).hasDerivWithinAt
    have d1 := (dA.scomp t ((hasDerivAt_id t).sub d0).hasDerivWithinAt mA).add
      (dB.scomp t d0.hasDerivWithinAt mB)
    have d2 : HasDerivAt (fun t ↦ A (t - ψ t) + B (ψ t) - e₀)
        ((1 - θ) • A' (t - ψ t) + θ • B' (ψ t)) t := (d1.hasDerivAt hn).sub_const e₀
    rw [d2.deriv]
    have h3 := h2 (y := (t - ψ t, ψ t)) (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_lt, abs_lt]
      have := ψ3 t ht; have := ψ2 t ht; have := ψ0 t; have := ψ1 t
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith) θ (GX.SmoothGraph.smoothWeight_mem ε t)
    simpa only [hΦ, pe _ (mA ht), qe _ (mB ht)] using h3
  · have : ψ t = 0 := GX.SmoothGraph.smoothPos_of_le hε0 h3
    simp [this, hB0]
  · have : ψ t = t := GX.SmoothGraph.smoothPos_of_ge hε0 h3
    simp [this, hA0]

end Rounding

/-! ### § 2. A Lorentzian metric and a curve, read in a chart -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type w} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

variable (I) in
/-- The velocity at `t` of the curve `c`, within the set `s` of parameters, as a vector of the model
space `E` (every tangent space `T_xX` is `E`). -/
def vel (c : ℝ → X) (s : Set ℝ) (t : ℝ) : E := mfderivWithin 𝓘(ℝ, ℝ) I c s t (1 : ℝ)

variable (I) in
/-- The derivative at `x` of the chart at `p`, as a map of the model space. -/
def dch (p x : X) : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I p) x

/-- `g_x(v, w)`, the vectors `v`, `w` being in the model space `E = T_xX`. -/
def pairing (g : LorentzMetric I X) (x : X) (v w : E) : ℝ := g.val x v w

omit [IsManifold I ∞ X] in
theorem vel_univ (c : ℝ → X) (t : ℝ) : vel I c univ t = mfderiv 𝓘(ℝ, ℝ) I c t (1 : ℝ) := by
  rw [vel, mfderivWithin_univ]

theorem pairing_comm (g : LorentzMetric I X) (x : X) (v w : E) :
    pairing g x v w = pairing g x w v := g.symm x v w

theorem pairing_smul (g : LorentzMetric I X) (x : X) (a b : ℝ) (v w : E) :
    pairing g x (a • v) (b • w) = a * b * pairing g x v w := by
  have h1 : g.val x (a • v : E) (b • w : E) = a * (b * g.val x v w) := by
    rw [show (g.val x (a • v : E)) = a • g.val x v from map_smul _ _ _]
    exact congrArg (a * ·) (map_smul (g.val x v) b w)
  rw [pairing, h1, pairing, mul_assoc]

/-- The quadratic form on a combination. -/
theorem pairing_combo (g : LorentzMetric I X) (x : X) (a b : ℝ) (v w : E) :
    pairing g x (a • v + b • w) (a • v + b • w) =
      a ^ 2 * pairing g x v v + 2 * (a * b) * pairing g x v w + b ^ 2 * pairing g x w w := by
  have h1 : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ), B v w = B w v → B (a • v + b • w) (a • v + b • w) =
      a ^ 2 * B v v + 2 * (a * b) * B v w + b ^ 2 * B w w := by
    intro B hB
    simp [← hB]; ring
  exact h1 (g.val x) (g.symm x v w)

/-- Between two time-like vectors of one cone, `g(u, w) < 0`, all the vectors are time-like. -/
theorem pairing_segment (g : LorentzMetric I X) {x : X} {v w : E} (hv : pairing g x v v < 0)
    (hw : pairing g x w w < 0) (hvw : pairing g x v w < 0) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    pairing g x ((1 - θ) • v + θ • w) ((1 - θ) • v + θ • w) < 0 := by
  rw [pairing_combo]
  have h1 := sub_nonneg.2 hθ.2
  rcases hθ.1.eq_or_lt with h0 | h0
  · subst h0; simpa using hv
  · have := mul_neg_of_pos_of_neg (pow_pos h0 2) hw
    nlinarith [mul_nonneg (sq_nonneg (1 - θ)) (neg_nonneg.2 hv.le),
      mul_nonneg (mul_nonneg h1 h0.le) (neg_nonneg.2 hvw.le)]

/-- « In one time cone » is transitive: `u`, `v`, `w` time-like, `g(u, v) < 0` and `g(v, w) < 0`
imply `g(u, w) < 0`. -/
theorem pairing_trans (g : LorentzMetric I X) {x : X} {u v w : E} (hu : pairing g x u u < 0)
    (hv : pairing g x v v < 0) (hw : pairing g x w w < 0) (huv : pairing g x u v < 0)
    (hvw : pairing g x v w < 0) : pairing g x u w < 0 := by
  by_contra hn
  push Not at hn
  set z : E := pairing g x v w • u + (-pairing g x u v) • w with hz
  have h1 : pairing g x v z = 0 := by
    have h2 : ∀ a b : ℝ, pairing g x v (a • u + b • w) = a * pairing g x v u + b * pairing g x v w := by
      intro a b
      have : ∀ L : E →L[ℝ] ℝ, L (a • u + b • w) = a * L u + b * L w := fun L ↦ by simp
      exact this (g.val x v)
    rw [hz, h2, pairing_comm g x v u]; ring
  have h3 : pairing g x z z < 0 := by
    rw [hz, pairing_combo]
    have a1 := mul_neg_of_pos_of_neg (pow_pos (neg_pos.2 hvw) 2) hu
    have a2 := mul_neg_of_pos_of_neg (pow_pos (neg_pos.2 huv) 2) hw
    have a3 := mul_nonneg (mul_nonneg (neg_nonneg.2 hvw.le) (neg_nonneg.2 huv.le)) hn
    nlinarith
  have h4 : z ≠ 0 := LorentzMetric.IsTimelike.ne_zero (g := g) (x := x) h3
  exact absurd (LorentzMetric.IsTimelike.pos_of_orthogonal (g := g) (x := x) hv h1 h4) (not_lt.2 h3.le)

/-- The trivialisation of `TX` at `p` is the derivative of the chart at `p`. -/
theorem trivialization_snd {p x : X} (hx : x ∈ (chartAt H p).source) (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) p ⟨x, v⟩).2 = dch I p x v := by
  have h1 : (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x v = dch I p x v :=
    congrArg (fun L : TangentSpace I x →L[ℝ] E ↦ L v)
      (TangentBundle.continuousLinearMapAt_trivializationAt hx)
  rw [← h1, Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    if_pos (by simpa using hx)]

/-- **The metric in the chart at `p`**: a continuous field of bilinear forms `B` on the model space,
with `g_x(v, w) = B_x(dφ v, dφ w)`, `φ` the chart at `p`. -/
theorem exists_form (g : LorentzMetric I X) (p : X) : ∃ B : X → E →L[ℝ] E →L[ℝ] ℝ,
    ContinuousOn B (chartAt H p).source ∧ ∀ x ∈ (chartAt H p).source, ∀ v w : E,
      pairing g x v w = B x (dch I p x v) (dch I p x w) := by
  set T := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p with hT
  refine ⟨fun x ↦ (T ⟨x, g.val x⟩).2, ?_, fun x hx v w ↦ ?_⟩
  · refine continuous_snd.comp_continuousOn (T.continuousOn.comp g.smooth.continuous.continuousOn ?_)
    intro x hx
    rw [T.mem_source]
    simpa [hT] using hx
  · have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by simpa using hx
    have h1 := inCoordinates_apply_eq₂ (𝕜 := ℝ) (F₁ := E) (E₁ := fun x : X ↦ TangentSpace I x) (F₂ := E)
      (E₂ := fun x : X ↦ TangentSpace I x) (F₃ := ℝ) (E₃ := fun _ : X ↦ ℝ) (x₀ := p) (x := x)
      (ϕ := g.val x) (v := mfderiv I 𝓘(ℝ, E) (extChartAt I p) x v)
      (w := mfderiv I 𝓘(ℝ, E) (extChartAt I p) x w) hx' hx' (by simp)
    refine Eq.trans ?_ h1.symm
    have h2 : ∀ v : TangentSpace I x, (trivializationAt E (TangentSpace I) p).symm x
        (mfderiv I 𝓘(ℝ, E) (extChartAt I p) x v) = v := by
      intro v
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx]
      exact (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt hx' v
    rw [h2, h2]
    simp [pairing]

omit [IsManifold I ∞ X] in
/-- The affine change of parameter `t ↦ a + b t`. -/
theorem vel_affine {c : ℝ → X} {s s' : Set ℝ} {a b t : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c s (a + b * t)) (hs : MapsTo (fun t ↦ a + b * t) s' s)
    (hu : UniqueDiffWithinAt ℝ s' t) :
    vel I (fun t ↦ c (a + b * t)) s' t = b • vel I c s (a + b * t) := by
  have h1 : HasDerivWithinAt (fun t ↦ a + b * t) b s' t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a |>.hasDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t ↦ a + b * t) s' t
    (ContinuousLinearMap.toSpanSingleton ℝ b) := h1.hasFDerivWithinAt.hasMFDerivWithinAt
  have h3 := (hc.hasMFDerivWithinAt.comp t h2 hs).mfderivWithin hu.uniqueMDiffWithinAt
  have h4 : vel I (fun t ↦ c (a + b * t)) s' t =
      mfderivWithin 𝓘(ℝ, ℝ) I c s (a + b * t) ((1 : ℝ) • b) := congrArg (fun L ↦ L (1 : ℝ)) h3
  rw [h4, one_smul]
  have h5 : ∀ L : ℝ →L[ℝ] E, L b = b • L 1 := fun L ↦ by rw [← map_smul]; simp
  exact h5 _

/-- The velocity of a curve, in the chart at `p`. -/
theorem vel_chart {c : ℝ → X} {s : Set ℝ} {t : ℝ} {p : X}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I c s t)
    (hp : c t ∈ (chartAt H p).source) :
    HasDerivWithinAt (extChartAt I p ∘ c) (dch I p (c t) (vel I c s t)) s t := by
  have h1 := ((mdifferentiableAt_extChartAt (I := I) hp).hasMFDerivAt).comp_hasMFDerivWithinAt t
    hc.hasMFDerivWithinAt
  have h2 : HasFDerivWithinAt (extChartAt I p ∘ c) ((dch I p (c t)).comp
    (show ℝ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℝ) I c s t)) s t := h1.hasFDerivWithinAt
  exact h2.hasDerivWithinAt

/-- A curve written in the chart at `p`, at a point of the interior of the chart. -/
theorem symm_curve {r : ℕ∞ω} (hr1 : 1 ≤ r) (hr : r ≤ ∞) {p : X} {e : ℝ → E} {t : ℝ}
    (he : ContDiffAt ℝ r e t) (ht : e t ∈ interior (extChartAt I p).target) :
    ContMDiffAt 𝓘(ℝ, ℝ) I r (fun t ↦ (extChartAt I p).symm (e t)) t ∧
      (extChartAt I p).symm (e t) ∈ (chartAt H p).source ∧
      dch I p ((extChartAt I p).symm (e t))
        (vel I (fun t ↦ (extChartAt I p).symm (e t)) univ t) = deriv e t := by
  haveI : IsManifold I r X := .of_le hr
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) I r (fun t ↦ (extChartAt I p).symm (e t)) t :=
    ((contMDiffOn_extChartAt_symm (n := r) p).contMDiffAt (mem_interior_iff_mem_nhds.1 ht)).comp t
      he.contMDiffAt
  have h2 : (extChartAt I p).symm (e t) ∈ (chartAt H p).source := by
    rw [← extChartAt_source I p]
    exact (extChartAt I p).map_target (interior_subset ht)
  refine ⟨h1, h2, ?_⟩
  have h3 := vel_chart (p := p)
    (h1.mdifferentiableAt (zero_lt_one.trans_le hr1).ne').mdifferentiableWithinAt
    (s := univ) h2
  refine (h3.hasDerivAt univ_mem).unique ?_
  refine HasDerivAt.congr_of_eventuallyEq
    (he.differentiableAt (zero_lt_one.trans_le hr1).ne').hasDerivAt ?_
  filter_upwards [he.continuousAt.eventually_mem (isOpen_interior.mem_nhds ht)] with x hx
  exact (extChartAt I p).right_inv (interior_subset hx)

omit [IsManifold I ∞ X] in
/-- In the chart at `p`: the points in `U`, with a vector `v` time-like for `B` and a vector `w` with
`B(v, w) < 0`, form an open set. -/
theorem isOpen_chartSet (p : X) {B : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ContinuousOn B (chartAt H p).source) {U : Set X} (hU : IsOpen U) :
    IsOpen {y : E × E × E | y.1 ∈ interior (extChartAt I p).target ∧ (extChartAt I p).symm y.1 ∈ U ∧
      B ((extChartAt I p).symm y.1) y.2.1 y.2.1 < 0 ∧
      B ((extChartAt I p).symm y.1) y.2.1 y.2.2 < 0} := by
  set S := interior (extChartAt I p).target with hS
  have c0 : ContinuousOn (extChartAt I p).symm S :=
    (continuousOn_extChartAt_symm p).mono interior_subset
  have c1 : ContinuousOn (fun y ↦ B ((extChartAt I p).symm y)) S := hB.comp c0 fun y hy ↦ by
    rw [← extChartAt_source I p]
    exact (extChartAt I p).map_target (interior_subset hy)
  have hS' : IsOpen (Prod.fst ⁻¹' S : Set (E × E × E)) := isOpen_interior.preimage continuous_fst
  have c2 : ContinuousOn (fun y : E × E × E ↦ B ((extChartAt I p).symm y.1)) (Prod.fst ⁻¹' S) :=
    c1.comp continuousOn_fst fun y hy ↦ hy
  have c3 : ContinuousOn (fun y : E × E × E ↦ (extChartAt I p).symm y.1) (Prod.fst ⁻¹' S) :=
    c0.comp continuousOn_fst fun y hy ↦ hy
  have h1 := c3.isOpen_inter_preimage hS' hU
  have h2 := ((c2.clm_apply (continuous_snd.fst.continuousOn)).clm_apply
    continuous_snd.fst.continuousOn).isOpen_inter_preimage hS' isOpen_Iio (t := Iio 0)
  have h3 := ((c2.clm_apply (continuous_snd.fst.continuousOn)).clm_apply
    continuous_snd.snd.continuousOn).isOpen_inter_preimage hS' isOpen_Iio (t := Iio 0)
  convert (h1.inter h2).inter h3 using 1
  ext y
  simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iio]
  tauto

/-! ### § 3. Time-like curves: at a parameter, on a set of parameters -/

/-- `c` is of class `C^r` near `t`, `c(t) ∈ U` and `c′(t)` is time-like. -/
def GoodAt (g : LorentzMetric I X) (U : Set X) (r : ℕ∞ω) (c : ℝ → X) (t : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℝ) I r c t ∧ c t ∈ U ∧ pairing g (c t) (vel I c univ t) (vel I c univ t) < 0

/-- `c` is, on the set `s` of parameters, a time-like curve of class `C^r` in `U`. The derivatives
are taken within `s`: at the ends of an interval they are one-sided. -/
def IsTimelikeOn (g : LorentzMetric I X) (U : Set X) (r : ℕ∞ω) (c : ℝ → X) (s : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) I r c s ∧ ∀ t ∈ s, c t ∈ U ∧ pairing g (c t) (vel I c s t) (vel I c s t) < 0

section Curves

variable {g : LorentzMetric I X} {U : Set X} {r : ℕ∞ω} {c c' : ℝ → X} {s : Set ℝ} {t : ℝ}

omit [IsManifold I ∞ X] in
theorem vel_congr (h : c =ᶠ[𝓝 t] c') : vel I c univ t = vel I c' univ t := by
  rw [vel, vel, mfderivWithin_univ, mfderivWithin_univ]
  exact congrArg (fun L : ℝ →L[ℝ] E ↦ L (1 : ℝ)) h.mfderiv_eq

omit [IsManifold I ∞ X] in
theorem vel_of_mem_nhds (h : s ∈ 𝓝 t) : vel I c s t = vel I c univ t := by
  rw [vel, vel, mfderivWithin_of_mem_nhds h, mfderivWithin_univ]

omit [IsManifold I ∞ X] in
theorem vel_of_mdifferentiableAt (h : MDifferentiableAt 𝓘(ℝ, ℝ) I c t) (hs : UniqueDiffWithinAt ℝ s t) :
    vel I c s t = vel I c univ t := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I c t (mfderiv 𝓘(ℝ, ℝ) I c t) := MDifferentiableAt.hasMFDerivAt h
  rw [vel, vel, h1.hasMFDerivWithinAt.mfderivWithin hs.uniqueMDiffWithinAt, mfderivWithin_univ]

theorem GoodAt.congr (hc : GoodAt g U r c t) (h : c' =ᶠ[𝓝 t] c) : GoodAt g U r c' t := by
  refine ⟨hc.1.congr_of_eventuallyEq h, ?_⟩
  rw [vel_congr h, h.eq_of_nhds]
  exact hc.2

theorem IsTimelikeOn.goodAt (hc : IsTimelikeOn g U r c s) (h : s ∈ 𝓝 t) : GoodAt g U r c t := by
  have := hc.2 t (mem_of_mem_nhds h)
  rw [vel_of_mem_nhds h] at this
  exact ⟨hc.1.contMDiffAt h, this⟩

theorem isTimelikeOn_of_goodAt (hr : r ≠ 0) (hs : UniqueDiffOn ℝ s) (h : ∀ t ∈ s, GoodAt g U r c t) :
    IsTimelikeOn g U r c s := by
  refine ⟨fun t ht ↦ (h t ht).1.contMDiffWithinAt, fun t ht ↦ ?_⟩
  rw [vel_of_mdifferentiableAt ((h t ht).1.mdifferentiableAt hr) (hs t ht)]
  exact (h t ht).2

theorem isTimelikeOn_univ (hr : r ≠ 0) : IsTimelikeOn g U r c univ ↔ ∀ t, GoodAt g U r c t := by
  exact ⟨fun h t ↦ h.goodAt univ_mem, fun h ↦ isTimelikeOn_of_goodAt hr uniqueDiffOn_univ fun t _ ↦ h t⟩

theorem IsTimelikeOn.affine (hr : r ≠ 0) (hc : IsTimelikeOn g U r c s) {s' : Set ℝ} {a b : ℝ}
    (hb : b ≠ 0) (hs : MapsTo (fun t ↦ a + b * t) s' s) (hu : UniqueDiffOn ℝ s') :
    IsTimelikeOn g U r (fun t ↦ c (a + b * t)) s' := by
  refine ⟨hc.1.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) hs, fun t ht ↦ ?_⟩
  rw [vel_affine ((hc.1 _ (hs ht)).mdifferentiableWithinAt hr) hs (hu t ht), pairing_smul]
  exact ⟨(hc.2 _ (hs ht)).1, mul_neg_of_pos_of_neg (mul_self_pos.2 hb) (hc.2 _ (hs ht)).2⟩

end Curves

/-! ### § 4. Rounding a corner of a time-like curve -/

section Corner

variable {g : LorentzMetric I X} {U : Set X}

/-- **Rounding a corner.** `a` on `[−1, 0]` and `b` on `[0, 1]` are time-like curves of class `C^r` in
the open set `U`, `1 ≤ r ≤ ∞`, with `a(0) = b(0)`, and the two velocities at the corner are in one
time cone, `g(a′(0), b′(0)) < 0`. Then there is a time-like curve of class `C^r` in `U`, on
`(−1, 1)`, equal to `a` before `−1/4` and to `b` after `1/4`. -/
theorem exists_corner [BoundarylessManifold I X] {r : ℕ∞ω} (hr1 : 1 ≤ r) (hr : r ≤ ∞)
    (hU : IsOpen U) {a b : ℝ → X} (ha : IsTimelikeOn g U r a (Icc (-1) 0))
    (hb : IsTimelikeOn g U r b (Icc 0 1)) (h0 : a 0 = b 0)
    (hc : pairing g (a 0) (vel I a (Icc (-1) 0) 0) (vel I b (Icc 0 1) 0) < 0) :
    ∃ D : ℝ → X, (∀ t ∈ Ioo (-1 : ℝ) 1, GoodAt g U r D t) ∧
      (∀ t ∈ Ioc (-1 : ℝ) (-(1 / 4)), D t = a t) ∧ ∀ t ∈ Ico (1 / 4 : ℝ) 1, D t = b t := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  haveI : IsManifold I r X := .of_le hr
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by simp
  have m0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  set p := a 0 with hp
  have hpS : p ∈ (chartAt H p).source := mem_chart_source H p
  obtain ⟨B, hB, hgB⟩ := exists_form g p
  have hb0 : b 0 ∈ (chartAt H p).source := by rw [← h0]; exact hpS
  have hSn : (chartAt H p).source ∈ 𝓝 p := (chartAt H p).open_source.mem_nhds hpS
  have hSn' : (chartAt H p).source ∈ 𝓝 (b 0) := by rw [← h0]; exact hSn
  obtain ⟨η₁, h1, h1'⟩ := Metric.mem_nhdsWithin_iff.1
    ((ha.1.continuousOn 0 m0).preimage_mem_nhdsWithin hSn)
  obtain ⟨η₂, h2, h2'⟩ := Metric.mem_nhdsWithin_iff.1
    ((hb.1.continuousOn 0 m0').preimage_mem_nhdsWithin hSn')
  set η := min (1 / 4) (min (η₁ / 2) (η₂ / 2)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have e1 : η ≤ 1 / 4 := min_le_left _ _
  have e2 : η < η₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have e3 : η < η₂ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have sa : Icc (-η) 0 ⊆ Icc (-1) 0 := Icc_subset_Icc (by linarith) le_rfl
  have sb : Icc 0 η ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith)
  have ma : ∀ t ∈ Icc (-η) 0, a t ∈ (chartAt H p).source := fun t ht ↦ h1' ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩, sa ht⟩
  have mb : ∀ t ∈ Icc 0 η, b t ∈ (chartAt H p).source := fun t ht ↦ h2' ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩, sb ht⟩
  have hφ : ContMDiffOn I 𝓘(ℝ, E) r (extChartAt I p) (chartAt H p).source := contMDiffOn_extChartAt
  have cA : ContDiffOn ℝ r (extChartAt I p ∘ a) (Icc (-η) 0) :=
    contMDiffOn_iff_contDiffOn.1 (hφ.comp (ha.1.mono sa) ma)
  have cB : ContDiffOn ℝ r (extChartAt I p ∘ b) (Icc 0 η) :=
    contMDiffOn_iff_contDiffOn.1 (hφ.comp (hb.1.mono sb) mb)
  have n0 : (0 : ℝ) ∈ Icc (-η) 0 := ⟨by linarith, le_rfl⟩
  have n0' : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, hη0.le⟩
  have dA := ((vel_chart ((ha.1 0 m0).mdifferentiableWithinAt hr0)
    hpS).mono sa).derivWithin (uniqueDiffOn_Icc (by linarith) 0 n0)
  have dB := ((vel_chart ((hb.1 0 m0').mdifferentiableWithinAt hr0)
    hb0).mono sb).derivWithin
      (uniqueDiffOn_Icc (by linarith) 0 n0')
  have hW := (isOpen_chartSet (I := I) p hB hU).preimage
    (f := fun y : E × E ↦ (y.1, y.2, y.2)) (by fun_prop)
  have hint : extChartAt I p p ∈ interior (extChartAt I p).target :=
    ModelWithCorners.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint
  have hbc := (hb.2 0 m0').2
  rw [← h0] at hbc
  obtain ⟨η', hη', ε, hε, e, he⟩ := exists_rounding hr1 hr hη0 cA cB (e₀ := extChartAt I p p) rfl
    (congrArg (extChartAt I p) h0.symm) hW (fun θ hθ ↦ by
      have h3 := pairing_segment g (ha.2 0 m0).2 hbc hc hθ
      rw [hgB _ hpS] at h3
      have h4 : dch I p p ((1 - θ) • vel I a (Icc (-1) 0) 0 + θ • vel I b (Icc 0 1) 0) =
          (1 - θ) • derivWithin (extChartAt I p ∘ a) (Icc (-η) 0) 0 +
            θ • derivWithin (extChartAt I p ∘ b) (Icc 0 η) 0 := by
        rw [dA, dB, ← h0, map_add, map_smul, map_smul]
      rw [h4] at h3
      have h5 : (extChartAt I p).symm (extChartAt I p p) = p := extChartAt_to_inv p
      refine ⟨hint, ?_, ?_, ?_⟩ <;> simp only [h5]
      exacts [(ha.2 0 m0).1, h3, h3])
  set D : ℝ → X := fun t ↦ if |t| < η' then (extChartAt I p).symm (e t) else if t < 0 then a t else b t
    with hD
  have Da : ∀ t ∈ Ioc (-1 : ℝ) (-ε), D t = a t := by
    intro t ht
    have ht0 : t < 0 := by linarith [ht.2, hε.1]
    by_cases h3 : |t| < η'
    · have h4 := abs_lt.1 h3
      have h5 := (he t h4).2.2.1 ht.2
      simp only [hD, h3, if_true, h5]
      exact (extChartAt I p).left_inv (by
        rw [extChartAt_source]; exact ma t ⟨by linarith [hη'.2], ht0.le⟩)
    · simp [hD, h3, ht0]
  have Db : ∀ t ∈ Ico ε 1, D t = b t := by
    intro t ht
    have ht0 : ¬ t < 0 := by linarith [ht.1, hε.1]
    by_cases h3 : |t| < η'
    · have h4 := abs_lt.1 h3
      have h5 := (he t h4).2.2.2 ht.1
      simp only [hD, h3, if_true, h5]
      exact (extChartAt I p).left_inv (by
        rw [extChartAt_source]; exact mb t ⟨not_lt.1 ht0, by linarith [hη'.2]⟩)
    · simp [hD, h3, ht0]
  have hε4 : ε ≤ 1 / 4 := by linarith [hε.2, hη'.2]
  refine ⟨D, fun t ht ↦ ?_, fun t ht ↦ Da t ⟨ht.1, by linarith [ht.2]⟩,
    fun t ht ↦ Db t ⟨by linarith [ht.1], ht.2⟩⟩
  by_cases h3 : |t| < η'
  · obtain ⟨k1, k2, -⟩ := he t (abs_lt.1 h3)
    obtain ⟨j1, j2, j3, -⟩ := k2
    obtain ⟨l1, l2, l3⟩ := symm_curve hr1 hr k1 j1
    refine GoodAt.congr (c := fun t ↦ (extChartAt I p).symm (e t)) ⟨l1, j2, ?_⟩ ?_
    · rw [hgB _ l2, l3]; exact j3
    · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h3] with x hx
      exact if_pos hx
  · rcases lt_or_ge t 0 with h4 | h4
    · have h5 : t < -ε := by
        rw [abs_of_neg h4] at h3; linarith [hε.2]
      refine (ha.goodAt (Icc_mem_nhds ht.1 h4)).congr ?_
      filter_upwards [Ioo_mem_nhds ht.1 h5] with x hx using Da x ⟨hx.1, hx.2.le⟩
    · have h5 : ε < t := by
        rw [abs_of_nonneg h4] at h3; linarith [hε.2]
      refine (hb.goodAt (Icc_mem_nhds (hε.1.trans h5) ht.2)).congr ?_
      filter_upwards [Ioo_mem_nhds h5 ht.2] with x hx using Db x ⟨hx.1.le, hx.2⟩

end Corner

/-! ### § 5. Closed curves with corners -/

/-- A **closed time-like curve with corners** in `U`: `n > 0` time-like curves `c_0, …, c_{n−1}` of
class `C^r` on `[0, 1]`, indexed by `ℤ` modulo `n`; the end of `c_k` is the beginning of `c_{k+1}`,
and there the two velocities are in one time cone, `g(c_k′(1), c_{k+1}′(0)) < 0`. No time orientation
is used. -/
structure IsCorneredLoop (g : LorentzMetric I X) (U : Set X) (r : ℕ∞ω) (n : ℕ) (c : ℤ → ℝ → X) :
    Prop where
  pos : 0 < n
  periodic : ∀ k, c (k + n) = c k
  arc : ∀ k, IsTimelikeOn g U r (c k) (Icc 0 1)
  glue : ∀ k, c k 1 = c (k + 1) 0
  corner : ∀ k, pairing g (c k 1) (vel I (c k) (Icc 0 1) 1) (vel I (c (k + 1)) (Icc 0 1) 0) < 0

section Loops

variable {g : LorentzMetric I X} {U : Set X}

/-- **Rounding all the corners of a closed curve**, in the class `C^r`, `1 ≤ r ≤ ∞`. -/
theorem IsCorneredLoop.exists_periodic [BoundarylessManifold I X] {r : ℕ∞ω} (hr1 : 1 ≤ r)
    (hr : r ≤ ∞) (hU : IsOpen U) {n : ℕ} {c : ℤ → ℝ → X} (hc : IsCorneredLoop g U r n c) :
    ∃ γ : ℝ → X, Function.Periodic γ n ∧ ∀ s, GoodAt g U r γ s := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have key : ∀ a b : ℝ → X, ∃ D : ℝ → X, (IsTimelikeOn g U r a (Icc 0 1) ∧
      IsTimelikeOn g U r b (Icc 0 1) ∧ a 1 = b 0 ∧
      pairing g (a 1) (vel I a (Icc 0 1) 1) (vel I b (Icc 0 1) 0) < 0) →
      (∀ t ∈ Ioo (-1 : ℝ) 1, GoodAt g U r D t) ∧
      (∀ t ∈ Ioc (-1 : ℝ) (-(1 / 4)), D t = a (1 + t)) ∧ ∀ t ∈ Ico (1 / 4 : ℝ) 1, D t = b t := by
    intro a b
    by_cases h : IsTimelikeOn g U r a (Icc 0 1) ∧ IsTimelikeOn g U r b (Icc 0 1) ∧ a 1 = b 0 ∧
      pairing g (a 1) (vel I a (Icc 0 1) 1) (vel I b (Icc 0 1) 0) < 0
    · obtain ⟨ha, hb, h1, h2⟩ := h
      have hm : MapsTo (fun t : ℝ ↦ 1 + 1 * t) (Icc (-1) 0) (Icc 0 1) := fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := by simp
      have hu : UniqueDiffOn ℝ (Icc (-1 : ℝ) 0) := uniqueDiffOn_Icc (by norm_num)
      have ha' := ha.affine hr0 one_ne_zero hm hu
      obtain ⟨D, k1, k2, k3⟩ := exists_corner hr1 hr hU ha' hb (by simpa using h1) (by
        rw [vel_affine ((ha.1 _ (hm m0)).mdifferentiableWithinAt hr0) hm (hu 0 m0), one_smul]
        simpa using h2)
      exact ⟨D, fun _ ↦ ⟨k1, fun t ht ↦ by simpa using k2 t ht, k3⟩⟩
    · exact ⟨a, fun h' ↦ absurd h' h⟩
  choose D hD using key
  set d : ℤ → ℝ → X := fun k ↦ D (c (k - 1)) (c k) with hd
  have hdk := fun k ↦ hD (c (k - 1)) (c k) ⟨hc.arc _, hc.arc _,
    by have := hc.glue (k - 1); rwa [sub_add_cancel] at this,
    by have := hc.corner (k - 1); rwa [sub_add_cancel] at this⟩
  have dper : ∀ k, d (k + n) = d k := fun k ↦ by
    have h1 := hc.periodic (k - 1)
    rw [show k - 1 + (n : ℤ) = k + n - 1 by ring] at h1
    simp only [hd, h1, hc.periodic k]
  refine ⟨fun s ↦ d (round s) (s - round s), fun s ↦ ?_, fun s ↦ ?_⟩
  · have h1 : round (s + (n : ℝ)) = round s + n := round_add_natCast s n
    simp only [h1, dper]
    push_cast
    congr 1; ring
  · set k := round s with hk
    have hs := abs_le.1 (abs_sub_round s)
    rw [← hk] at hs
    have h0 : GoodAt g U r (d k) (-(k : ℝ) + 1 * s) :=
      (hdk k).1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 : GoodAt g U r (fun x ↦ d k (-(k : ℝ) + 1 * x)) s := by
      -- the shift, by the affine lemma on an open interval
      have h2 : IsTimelikeOn g U r (d k) (Ioo (-1) 1) :=
        isTimelikeOn_of_goodAt hr0 isOpen_Ioo.uniqueDiffOn (hdk k).1
      have h3 := h2.affine hr0 (s' := Ioo ((k : ℝ) - 1) (k + 1)) (a := -(k : ℝ)) one_ne_zero
        (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) isOpen_Ioo.uniqueDiffOn
      exact h3.goodAt (Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
    refine h1.congr ?_
    filter_upwards [Ioo_mem_nhds (show (k : ℝ) - 3 / 4 < s by linarith [hs.1])
      (show s < (k : ℝ) + 3 / 4 by linarith [hs.2])] with x hx
    have hx' := abs_le.1 (abs_sub_round x)
    set m := round x with hm
    have i1 : (m : ℝ) - k < 2 := by linarith [hx.2, hx'.1]
    have i2 : (-2 : ℝ) < (m : ℝ) - k := by linarith [hx.1, hx'.2]
    have i3 : m - k < 2 := by exact_mod_cast i1
    have i4 : -2 < m - k := by exact_mod_cast i2
    obtain h | h | h : m = k ∨ m = k + 1 ∨ m = k - 1 := by omega
    · rw [h]; congr 1; ring
    · have h5 : (m : ℝ) = k + 1 := by exact_mod_cast h
      have e1 := (hdk m).2.1 (x - m) ⟨by linarith [hx'.1], by linarith [hx.2]⟩
      have e2 := (hdk k).2.2 (-(k : ℝ) + 1 * x) ⟨by linarith [hx'.1], by linarith [hx.2]⟩
      have e3 : c (m - 1) = c k := by rw [h, add_sub_cancel_right]
      change d m (x - m) = d k (-(k : ℝ) + 1 * x)
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [e3]; congr 1; linarith
    · have h5 : (m : ℝ) = k - 1 := by rw [h]; push_cast; ring
      have e1 := (hdk m).2.2 (x - m) ⟨by linarith [hx.1], by linarith [hx'.2]⟩
      have e2 := (hdk k).2.1 (-(k : ℝ) + 1 * x) ⟨by linarith [hx.1], by linarith [hx'.2]⟩
      change d m (x - m) = d k (-(k : ℝ) + 1 * x)
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [h]; congr 1; push_cast; ring

/-! ### § 6. From `C¹` to `C^∞` -/

/-- **Chords in a chart.** `γ` is `C¹` and time-like; two parameters `s < t` near `s₀` are joined by a
time-like arc of class `C^∞`, a segment in a chart, whose velocities at the ends are in the time cones
of `γ′(s)` and of `γ′(t)`. -/
theorem exists_chord [BoundarylessManifold I X] (hU : IsOpen U) {γ : ℝ → X}
    (hγ : ∀ s, GoodAt g U 1 γ s) (s₀ : ℝ) : ∃ δ > 0, ∀ s ∈ Metric.ball s₀ δ, ∀ t ∈ Metric.ball s₀ δ,
      s < t → ∃ c : ℝ → X, IsTimelikeOn g U ∞ c (Icc 0 1) ∧ c 0 = γ s ∧ c 1 = γ t ∧
        pairing g (γ s) (vel I c (Icc 0 1) 0) (vel I γ univ s) < 0 ∧
        pairing g (γ t) (vel I c (Icc 0 1) 1) (vel I γ univ t) < 0 := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  set p := γ s₀ with hp
  set S := (chartAt H p).source with hS
  have hpS : p ∈ S := mem_chart_source H p
  obtain ⟨B, hB, hgB⟩ := exists_form g p
  have cγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ := fun s ↦ (hγ s).1
  have hO : IsOpen (γ ⁻¹' S) := (chartAt H p).open_source.preimage cγ.continuous
  set f := extChartAt I p ∘ γ with hf
  have hf1 : ContDiffOn ℝ 1 f (γ ⁻¹' S) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp cγ.contMDiffOn fun _ h ↦ h)
  have hfd : ∀ s ∈ γ ⁻¹' S, HasDerivAt f (dch I p (γ s) (vel I γ univ s)) s := fun s hs ↦
    (vel_chart ((hγ s).1.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt hs).hasDerivAt univ_mem
  have hfc : ContinuousOn (deriv f) (γ ⁻¹' S) := hf1.continuousOn_deriv_of_isOpen hO le_rfl
  set u := deriv f s₀ with hu
  have hint : extChartAt I p p ∈ interior (extChartAt I p).target :=
    ModelWithCorners.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint
  have h0 : (extChartAt I p p, u, u) ∈ {y : E × E × E | y.1 ∈ interior (extChartAt I p).target ∧
      (extChartAt I p).symm y.1 ∈ U ∧ B ((extChartAt I p).symm y.1) y.2.1 y.2.1 < 0 ∧
      B ((extChartAt I p).symm y.1) y.2.1 y.2.2 < 0} := by
    have h1 := (hγ s₀).2
    rw [hgB _ hpS, ← (hfd s₀ hpS).deriv] at h1
    have h5 : (extChartAt I p).symm (extChartAt I p p) = p := extChartAt_to_inv p
    refine ⟨hint, ?_, ?_, ?_⟩ <;> simp only [h5]
    exacts [h1.1, h1.2, h1.2]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_chartSet (I := I) p hB hU) _ h0
  have ev : ∀ᶠ s in 𝓝 s₀, s ∈ γ ⁻¹' S ∧ f s ∈ Metric.ball (extChartAt I p p) ρ ∧
      deriv f s ∈ Metric.ball u (ρ / 2) := by
    have hn := hO.mem_nhds hpS
    refine (show ∀ᶠ s in 𝓝 s₀, s ∈ γ ⁻¹' S from hn).and (Eventually.and ?_ ?_)
    · exact ((hf1.continuousOn.continuousAt hn).eventually_mem (Metric.ball_mem_nhds _ hρ))
    · exact ((hfc.continuousAt hn).eventually_mem (Metric.ball_mem_nhds _ (half_pos hρ)))
  obtain ⟨δ, hδ, hJ⟩ := Metric.eventually_nhds_iff_ball.1 ev
  refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
  set z := f t - f s with hz
  -- the slope of the chord is near `u`
  have hslope : ‖f t - f s - (t - s) • u‖ ≤ ρ / 2 * (t - s) := by
    have h1 := (convex_ball s₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x ↦ f x - x • u) (f' := fun x ↦ deriv f x - u) (C := ρ / 2)
      (fun x hx ↦ by
        have h2 := (hfd x (hJ x hx).1).differentiableAt.hasDerivAt.sub
          ((hasDerivAt_id x).smul_const u)
        rw [one_smul] at h2
        exact h2.hasDerivWithinAt)
      (fun x hx ↦ by
        have := (hJ x hx).2.2
        rw [mem_ball_iff_norm] at this
        exact this.le) hs ht
    rw [Real.norm_of_nonneg (by linarith)] at h1
    refine le_of_eq_of_le ?_ h1
    congr 1; module
  set z' := (t - s)⁻¹ • z with hz'
  have hts : 0 < t - s := by linarith
  have hzz : z = (t - s) • z' := by rw [hz', smul_smul, mul_inv_cancel₀ hts.ne', one_smul]
  have hz'u : z' ∈ Metric.ball u ρ := by
    rw [mem_ball_iff_norm]
    have h1 : z' - u = (t - s)⁻¹ • (f t - f s - (t - s) • u) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hts.ne', one_smul]
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hts.le]
    calc (t - s)⁻¹ * ‖f t - f s - (t - s) • u‖ ≤ (t - s)⁻¹ * (ρ / 2 * (t - s)) :=
          mul_le_mul_of_nonneg_left hslope (inv_nonneg.2 hts.le)
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  set e : ℝ → E := fun x ↦ f s + x • z with he
  have he1 : ∀ x ∈ Icc (0 : ℝ) 1, e x ∈ Metric.ball (extChartAt I p p) ρ := fun x hx ↦
    (convex_ball _ ρ).add_smul_sub_mem (hJ s hs).2.1 (hJ t ht).2.1 hx
  have he2 : ∀ x, HasDerivAt e z x := fun x ↦ by
    have h1 := ((hasDerivAt_id x).smul_const z).const_add (f s)
    rw [one_smul] at h1
    exact h1
  have hfb : ∀ x ∈ Metric.ball s₀ δ, deriv f x ∈ Metric.ball u ρ := fun x hx ↦
    Metric.ball_subset_ball (by linarith) (hJ x hx).2.2
  have hprod : ∀ y ∈ Metric.ball (extChartAt I p p) ρ, ∀ v ∈ Metric.ball u ρ, _ := fun y hy v hv ↦
    hball (show (y, z', v) ∈ Metric.ball (extChartAt I p p, u, u) ρ by
      rw [← ball_prod_same, ← ball_prod_same]; exact ⟨hy, hz'u, hv⟩)
  have hL1 : ∀ (L : E →L[ℝ] E →L[ℝ] ℝ) (w : E), L z w = (t - s) * L z' w := fun L w ↦ by
    conv_lhs => rw [hzz]
    simp only [map_smul, smul_apply, smul_eq_mul]
  have hL2 : ∀ (L : E →L[ℝ] E →L[ℝ] ℝ), L z z = (t - s) * ((t - s) * L z' z') := fun L ↦ by
    rw [hL1]
    congr 1
    conv_lhs => rw [hzz]
    simp only [map_smul, smul_eq_mul]
  have hsc := fun x ↦ symm_curve (I := I) (p := p) (r := ∞) (e := e) (t := x) (by simp) le_rfl
    (by fun_prop)
  set c : ℝ → X := fun x ↦ (extChartAt I p).symm (e x) with hc
  have good : ∀ x ∈ Icc (0 : ℝ) 1, GoodAt g U ∞ c x := by
    intro x hx
    obtain ⟨j1, j2, j3, -⟩ := hprod _ (he1 x hx) u (Metric.mem_ball_self hρ)
    obtain ⟨l1, l2, l3⟩ := hsc x j1
    refine ⟨l1, j2, ?_⟩
    rw [hgB _ l2, l3, (he2 x).deriv, hL2]
    exact mul_neg_of_pos_of_neg hts (mul_neg_of_pos_of_neg hts j3)
  have huI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  have hends : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Metric.ball s₀ δ, e x = f y → c x = γ y ∧
      pairing g (γ y) (vel I c (Icc 0 1) x) (vel I γ univ y) < 0 := by
    intro x hx y hy hxy
    have hyS := (hJ y hy).1
    have h1 : c x = γ y := by
      simp only [hc, hxy, hf, Function.comp_apply]
      exact (extChartAt I p).left_inv (by rw [extChartAt_source]; exact hyS)
    refine ⟨h1, ?_⟩
    obtain ⟨j1, -, -, j4⟩ := hprod _ (he1 x hx) (deriv f y) (hfb y hy)
    obtain ⟨-, l2, l3⟩ := hsc x j1
    rw [vel_of_mdifferentiableAt ((good x hx).1.mdifferentiableAt (by simp)) (huI x hx), ← h1,
      hgB _ l2, l3, (he2 x).deriv, hL1, show dch I p ((extChartAt I p).symm (e x))
        (vel I γ univ y) = deriv f y by
          rw [(hfd y hyS).deriv]; exact congrArg (fun q ↦ dch I p q (vel I γ univ y)) h1]
    exact mul_neg_of_pos_of_neg hts j4
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨a1, a2⟩ := hends 0 m0 s hs (by simp [he])
  obtain ⟨b1, b2⟩ := hends 1 m1 t ht (by simp [he, hz])
  exact ⟨c, isTimelikeOn_of_goodAt (by simp) huI good, a1, b1, a2, b2⟩

/-- A `C¹` periodic time-like curve gives a closed time-like curve with corners whose arcs are of
class `C^∞`: chords of the curve. -/
theorem exists_corneredLoop_of_periodic [BoundarylessManifold I X] (hU : IsOpen U) {γ : ℝ → X}
    (hγ : ∀ s, GoodAt g U 1 γ s) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) :
    ∃ (n : ℕ) (c : ℤ → ℝ → X), IsCorneredLoop g U ∞ n c := by
  choose δ hδ hch using exists_chord hU hγ
  obtain ⟨ε, hε, hL⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := T))
    (fun i ↦ Metric.isOpen_ball (x := i) (ε := δ i)) fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self (hδ x)⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (T / ε)
  set n := m + 1 with hn
  have hn0 : (0 : ℝ) < n := by positivity
  set h := T / n with hh
  have hh0 : 0 < h := div_pos hT hn0
  have hhε : h < ε := by
    rw [hh, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hm
    have : (n : ℝ) = m + 1 := by simp [hn]
    rw [this]; nlinarith
  have hnh : (n : ℝ) * h = T := by rw [hh]; field_simp
  haveI : Nonempty (ℝ → X) := ⟨γ⟩
  have hex : ∀ s ∈ Icc (0 : ℝ) T, ∃ c : ℝ → X, IsTimelikeOn g U ∞ c (Icc 0 1) ∧ c 0 = γ s ∧
      c 1 = γ (s + h) ∧ pairing g (γ s) (vel I c (Icc 0 1) 0) (vel I γ univ s) < 0 ∧
      pairing g (γ (s + h)) (vel I c (Icc 0 1) 1) (vel I γ univ (s + h)) < 0 := by
    intro s hs
    obtain ⟨i, hi⟩ := hL s hs
    refine hch i s (hi (Metric.mem_ball_self hε)) (s + h) (hi ?_) (by linarith)
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh0]
    exact hhε
  choose! a ha using hex
  have vper : ∀ s, vel I γ univ (s + T) = vel I γ univ s := by
    intro s
    have h1 := vel_affine (I := I) (c := γ) (s := univ) (s' := univ) (a := T) (b := 1) (t := s)
      ((hγ _).1.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt (mapsTo_univ _ _)
      uniqueDiffWithinAt_univ
    rw [one_smul] at h1
    rw [show s + T = T + 1 * s by ring, ← h1]
    congr 1
    funext t
    rw [show T + 1 * t = t + T by ring, hper]
  set σ : ℤ → ℝ := fun k ↦ ((k % (n : ℤ) : ℤ) : ℝ) * h with hσ
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn0
  have hσm : ∀ k, σ k ∈ Icc (0 : ℝ) T := fun k ↦ by
    have h1 := Int.emod_nonneg k hnz.ne'
    have h2 := (Int.emod_lt_of_pos k hnz).le
    refine ⟨mul_nonneg (by exact_mod_cast h1) hh0.le, ?_⟩
    rw [← hnh]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hh0.le
  have hσs : ∀ k, σ (k + 1) = σ k + h ∨ σ (k + 1) + T = σ k + h := fun k ↦ by
    have h1 := Int.emod_nonneg k hnz.ne'
    have h2 := Int.emod_lt_of_pos k hnz
    have h3 : (k + 1) % (n : ℤ) = (k % n + 1) % n := by rw [Int.emod_add_emod]
    rcases (Int.add_one_le_iff.2 h2).eq_or_lt with h4 | h4
    · right
      rw [h4, Int.emod_self] at h3
      have h5 : ((k % (n : ℤ) : ℤ) : ℝ) + 1 = n := by exact_mod_cast h4
      simp only [hσ, h3, Int.cast_zero, zero_mul, zero_add]
      rw [← hnh, ← h5]; ring
    · left
      rw [Int.emod_eq_of_lt (by omega) h4] at h3
      simp only [hσ, h3]; push_cast; ring
  have hσγ : ∀ k, γ (σ k + h) = γ (σ (k + 1)) ∧
      vel I γ univ (σ k + h) = vel I γ univ (σ (k + 1)) := fun k ↦ by
    rcases hσs k with h1 | h1
    · rw [h1]; exact ⟨rfl, rfl⟩
    · rw [← h1]; exact ⟨hper _, vper _⟩
  refine ⟨n, fun k ↦ a (σ k), ⟨by omega, fun k ↦ ?_, fun k ↦ (ha _ (hσm k)).1, fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · simp [hσ]
  · rw [(ha _ (hσm k)).2.2.1, (ha _ (hσm (k + 1))).2.1, (hσγ k).1]
  · obtain ⟨a1, -, a3, -, a5⟩ := ha _ (hσm k)
    obtain ⟨b1, b2, -, b4, -⟩ := ha _ (hσm (k + 1))
    have c1 := (a1.2 1 (by simp)).2
    have c2 := (b1.2 0 (by simp)).2
    simp only [a3, (hσγ k).1, (hσγ k).2, b2] at c1 c2 a5 b4 ⊢
    rw [pairing_comm] at b4
    exact pairing_trans g c1 (hγ _).2.2 c2 a5 b4

/-- **Closed time-like curves with corners give `C^∞` periodic ones**: from a closed curve in the open
set `U`, piecewise `C¹`, time-like, with the two velocities at each corner in one time cone, one gets a
periodic curve of class `C^∞`, time-like, in `U`. -/
theorem IsCorneredLoop.exists_smooth [BoundarylessManifold I X] (hU : IsOpen U) {n : ℕ}
    {c : ℤ → ℝ → X} (hc : IsCorneredLoop g U 1 n c) :
    ∃ γ : ℝ → X, (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ ∀ s, GoodAt g U ∞ γ s := by
  obtain ⟨γ, h1, h2⟩ := hc.exists_periodic le_rfl (by simp) hU
  obtain ⟨m, d, hd⟩ := exists_corneredLoop_of_periodic hU h2 (by exact_mod_cast hc.pos) h1
  obtain ⟨γ', h3, h4⟩ := hd.exists_periodic (by simp) le_rfl hU
  exact ⟨γ', ⟨m, by exact_mod_cast hd.pos, h3⟩, h4⟩

end Loops

/-! ### § 7. Chains of future time-like arcs, and the chronological metrics -/

section Orientation

variable {g g' : LorentzMetric I X} {V : ∀ x : X, TangentSpace I x} {U : Set X}

/-- A chain, unfolded. -/
theorem exists_seq_of_transGen {α : Type*} {R : α → α → Prop} {x y : α} (h : TransGen R x y) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : ℕ → α, q 0 = x ∧ q n = y ∧ ∀ i < n, R (q i) (q (i + 1)) := by
  induction h with
  | @single b h =>
    refine ⟨1, one_pos, fun i ↦ if i = 0 then x else b, by simp, by simp, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using h
  | @tail b c _ h ih =>
    obtain ⟨n, hn, q, h0, h1, h2⟩ := ih
    refine ⟨n + 1, by omega, fun i ↦ if i ≤ n then q i else c, by simp [h0], by simp, fun i hi ↦ ?_⟩
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with h3 | h3
    · subst h3; simpa [h1] using h
    · have h4 : i + 1 ≤ n := h3
      simpa [h3.le, h4] using h2 i h3

/-- A closed chain of future time-like arcs is a closed time-like curve with corners: two future
time-like vectors at a point are in one time cone. -/
theorem exists_corneredLoop_of_transGen (hV : g.IsTimeOrientation V) {x : X}
    (h : TransGen (fun a b ↦ ∃ c, g.IsTimelikeArc V U c a b) x x) :
    ∃ (n : ℕ) (c : ℤ → ℝ → X), IsCorneredLoop g U 1 n c ∧ c 0 0 = x := by
  obtain ⟨n, hn, q, h0, h1, h2⟩ := exists_seq_of_transGen h
  haveI : Nonempty (ℝ → X) := ⟨fun _ ↦ x⟩
  choose! c hc using h2
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  set j : ℤ → ℕ := fun k ↦ (k % (n : ℤ)).toNat with hj
  have hjc : ∀ k, (j k : ℤ) = k % n := fun k ↦ Int.toNat_of_nonneg (Int.emod_nonneg k hnz.ne')
  have hjn : ∀ k, j k < n := fun k ↦ by
    have := Int.emod_lt_of_pos k hnz
    have := hjc k
    omega
  have hq : ∀ k, q (j k + 1) = q (j (k + 1)) := fun k ↦ by
    have h3 : (k + 1) % (n : ℤ) = (k % n + 1) % n := by rw [Int.emod_add_emod]
    have h4 := hjc k
    have h5 := hjc (k + 1)
    have h6 := hjn k
    rcases (Nat.succ_le_iff.2 h6).eq_or_lt with h7 | h7
    · have h8 : k % (n : ℤ) + 1 = n := by omega
      rw [h8, Int.emod_self] at h3
      have h9 : j (k + 1) = 0 := by omega
      rw [h9, h0, ← h1]; exact congrArg q h7
    · rw [Int.emod_eq_of_lt (a := k % n + 1) (by omega) (by omega)] at h3
      congr 1; omega
  have hglue : ∀ k, c (j k) 1 = c (j (k + 1)) 0 := fun k ↦ by
    rw [(hc _ (hjn k)).1.right, (hc _ (hjn (k + 1))).1.left, hq]
  refine ⟨n, fun k ↦ c (j k), ⟨hn, fun k ↦ ?_, fun k ↦ ⟨(hc _ (hjn k)).1.contMDiffOn, fun t ht ↦
    ⟨(hc _ (hjn k)).1.mapsTo ht, (hc _ (hjn k)).2 t ht⟩⟩, hglue, fun k ↦ ?_⟩, ?_⟩
  · simp [hj]
  · have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have a1 : pairing g (c (j k) 1) (V (c (j k) 1)) (vel I (c (j k)) (Icc 0 1) 1) < 0 :=
      (hc _ (hjn k)).1.future 1 m1
    have a2 : pairing g (c (j k) 1) (vel I (c (j k)) (Icc 0 1) 1) (vel I (c (j k)) (Icc 0 1) 1) < 0 :=
      (hc _ (hjn k)).2 1 m1
    have b1 : pairing g (c (j (k + 1)) 0) (V (c (j (k + 1)) 0))
      (vel I (c (j (k + 1))) (Icc 0 1) 0) < 0 := (hc _ (hjn (k + 1))).1.future 0 m0
    have b2 : pairing g (c (j (k + 1)) 0) (vel I (c (j (k + 1))) (Icc 0 1) 0)
      (vel I (c (j (k + 1))) (Icc 0 1) 0) < 0 := (hc _ (hjn (k + 1))).2 0 m0
    rw [← hglue k] at b1 b2
    rw [pairing_comm] at a1
    exact pairing_trans g a2 (hV.timelike _) b2 a1 b1
  · have : j 0 = 0 := by simp [hj]
    simp only [this]
    rw [(hc 0 hn).1.left, h0]

/-- A `C¹` time-like curve `ℝ → X` in a time-oriented manifold is future directed, or past directed. -/
theorem future_or_past (hV : g.IsTimeOrientation V) {γ : ℝ → X} (hγ : ∀ s, GoodAt g U 1 γ s) :
    (∀ s, pairing g (γ s) (V (γ s)) (vel I γ univ s) < 0) ∨
      ∀ s, 0 < pairing g (γ s) (V (γ s)) (vel I γ univ s) := by
  have cγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ := fun s ↦ (hγ s).1
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  set w : ℝ → E := vel I γ univ with hw
  have hvel : Continuous fun s ↦ (⟨γ s, w s⟩ : TangentBundle I X) := by
    have h1 := (cγ.continuous_tangentMap le_rfl).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := (1 : ℝ)))))
    refine h1.congr fun s ↦ ?_
    rw [hw, vel_univ]; rfl
  have hc : Continuous fun s ↦ pairing g (γ s) (V (γ s)) (vel I γ univ s) := by
    rw [continuous_iff_continuousAt]
    intro s
    -- read in the trivialisations at `γ s`
    obtain ⟨B, hB, hgB⟩ := exists_form g (γ s)
    have hS : (chartAt H (γ s)).source ∈ 𝓝 (γ s) :=
      (chartAt H (γ s)).open_source.mem_nhds (mem_chart_source H _)
    have hread : ∀ W : ∀ s : ℝ, TangentSpace I (γ s),
        (Continuous fun s ↦ (⟨γ s, W s⟩ : TangentBundle I X)) →
        ContinuousAt (fun t ↦ dch I (γ s) (γ t) (W t)) s := by
      intro W hW
      have h1 := (FiberBundle.continuousAt_totalSpace E _).1 (hW.continuousAt (x := s))
      refine h1.2.congr ?_
      filter_upwards [cγ.continuous.continuousAt.eventually_mem hS] with t ht
      exact trivialization_snd ht _
    have h2 := (((hB.continuousAt hS).comp cγ.continuous.continuousAt).clm_apply
      (hread _ (hV.continuous.comp cγ.continuous))).clm_apply (hread _ hvel)
    refine h2.congr ?_
    filter_upwards [cγ.continuous.continuousAt.eventually_mem hS] with t ht
    exact (hgB _ ht _ _).symm
  have hne : ∀ s, pairing g (γ s) (V (γ s)) (vel I γ univ s) ≠ 0 := fun s h0 ↦ by
    have h1 : g.IsTimelike (x := γ s) (w s) := (hγ s).2.2
    exact absurd ((hV.timelike (γ s)).pos_of_orthogonal h0 h1.ne_zero) (not_lt.2 (le_of_lt h1))
  by_contra! hn
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hn
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨b, hb⟩ ⟨a, ha⟩
  exact hne s hs

theorem isPeriodicTimelikeCurve_iff {c : ℝ → X} : g.IsPeriodicTimelikeCurve c ↔
    (∃ T : ℝ, 0 < T ∧ Function.Periodic c T) ∧ ∀ s, GoodAt g univ 1 c s := by
  constructor
  · refine fun h ↦ ⟨h.periodic, fun s ↦ ⟨h.contMDiff s, mem_univ _, ?_⟩⟩
    rw [vel_univ]; exact h.timelike s
  · refine fun ⟨h, h'⟩ ↦ ⟨fun s ↦ (h' s).1, h, fun s ↦ ?_⟩
    have := (h' s).2.2
    rw [vel_univ] at this; exact this

theorem GoodAt.of_smooth {γ : ℝ → X} {s : ℝ} (h : GoodAt g U ∞ γ s) : GoodAt g univ 1 γ s :=
  ⟨h.1.of_le (by simp), mem_univ _, h.2.2⟩

/-- The curve run backwards. -/
theorem GoodAt.reverse {r : ℕ∞ω} (hr : r ≠ 0) {γ : ℝ → X} (h : ∀ s, GoodAt g U r γ s) :
    (∀ s, GoodAt g U r (fun s ↦ γ (0 + -1 * s)) s) ∧
      ∀ s, vel I (fun s ↦ γ (0 + -1 * s)) univ s = (-1 : ℝ) • vel I γ univ (0 + -1 * s) := by
  refine ⟨(isTimelikeOn_univ hr).1 (((isTimelikeOn_univ hr).2 h).affine hr (by norm_num)
    (mapsTo_univ _ _) uniqueDiffOn_univ), fun s ↦ ?_⟩
  exact vel_affine ((h _).1.mdifferentiableAt hr).mdifferentiableWithinAt (mapsTo_univ _ _)
    uniqueDiffWithinAt_univ

/-- A periodic time-like curve, or the same curve run backwards, is future directed. -/
theorem exists_future (hV : g.IsTimeOrientation V) {r : ℕ∞ω} (hr : 1 ≤ r) {γ : ℝ → X} {T : ℝ}
    (hT : Function.Periodic γ T) (hγ : ∀ s, GoodAt g U r γ s) :
    ∃ γ' : ℝ → X, Function.Periodic γ' T ∧ (∀ s, GoodAt g U r γ' s) ∧
      ∀ s, pairing g (γ' s) (V (γ' s)) (vel I γ' univ s) < 0 := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  rcases future_or_past hV (fun s ↦ ⟨(hγ s).1.of_le hr, (hγ s).2⟩) with h | h
  · exact ⟨γ, hT, hγ, h⟩
  · obtain ⟨h1, h2⟩ := GoodAt.reverse hr0 hγ
    refine ⟨_, fun s ↦ ?_, h1, fun s ↦ ?_⟩
    · have := hT.neg (0 + -1 * s)
      rw [← this]; congr 1; ring
    · have h3 := pairing_smul g (γ (0 + -1 * s)) 1 (-1) (V (γ (0 + -1 * s))) (vel I γ univ (0 + -1 * s))
      rw [one_smul] at h3
      rw [h2 s, h3]
      linarith [h (0 + -1 * s)]

/-- **A closed chain of future time-like arcs gives a `C^∞` periodic time-like curve.** `X` is a
manifold without boundary, `(g, V)` a time-oriented Lorentzian metric, `U` an open set. If a finite
non-empty chain of future time-like arcs in `U` goes from `x` to `x`, then there is a periodic curve
in `U`, of class `C^∞`, whose velocity is time-like and future directed. -/
theorem exists_isPeriodicTimelikeCurve [BoundarylessManifold I X] (hV : g.IsTimeOrientation V)
    (hU : IsOpen U) {x : X} (h : TransGen (fun a b ↦ ∃ c, g.IsTimelikeArc V U c a b) x x) :
    ∃ c : ℝ → X, g.IsPeriodicTimelikeCurve c ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧
      ∀ s, c s ∈ U ∧ g.val (c s) (V (c s)) (mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)) < 0 := by
  obtain ⟨n, c, hc, -⟩ := exists_corneredLoop_of_transGen hV h
  obtain ⟨γ, ⟨T, hT, hper⟩, hγ⟩ := hc.exists_smooth hU
  obtain ⟨γ', h1, h2, h3⟩ := exists_future hV (by simp) hper hγ
  refine ⟨γ', isPeriodicTimelikeCurve_iff.2 ⟨⟨T, hT, h1⟩, fun s ↦ (h2 s).of_smooth⟩, fun s ↦ (h2 s).1,
    fun s ↦ ⟨(h2 s).2.1, ?_⟩⟩
  have := h3 s
  rw [vel_univ] at this; exact this

/-- **`C¹` or `C^∞` makes no difference**: `(X, g)` is chronological iff it has no periodic
time-like curve of class `C^∞`. -/
theorem isChronological_iff_smooth [BoundarylessManifold I X] (g : LorentzMetric I X) :
    g.IsChronological ↔ ¬ ∃ c : ℝ → X, g.IsPeriodicTimelikeCurve c ∧ ContMDiff 𝓘(ℝ, ℝ) I ∞ c := by
  refine ⟨fun h ⟨c, hc, _⟩ ↦ h ⟨c, hc⟩, fun h ⟨c, hc⟩ ↦ h ?_⟩
  obtain ⟨⟨T, hT, hper⟩, hg⟩ := isPeriodicTimelikeCurve_iff.1 hc
  obtain ⟨n, d, hd⟩ := exists_corneredLoop_of_periodic isOpen_univ hg hT hper
  obtain ⟨γ, h1, h2⟩ := hd.exists_periodic (by simp) le_rfl isOpen_univ
  exact ⟨γ, isPeriodicTimelikeCurve_iff.2 ⟨⟨n, by exact_mod_cast hd.pos, h1⟩,
    fun s ↦ (h2 s).of_smooth⟩, fun s ↦ (h2 s).1⟩

/-- **Corners make no difference**, without a time orientation: `(X, g)` is chronological iff it has
no closed time-like curve with corners, piecewise `C¹`, the two velocities at each corner being in one
time cone. -/
theorem isChronological_iff_corneredLoop [BoundarylessManifold I X] (g : LorentzMetric I X) :
    g.IsChronological ↔ ¬ ∃ (n : ℕ) (c : ℤ → ℝ → X), IsCorneredLoop g univ 1 n c := by
  refine ⟨fun h ⟨n, c, hc⟩ ↦ ?_, fun h ⟨c, hc⟩ ↦ h ?_⟩
  · obtain ⟨γ, h1, h2⟩ := hc.exists_periodic le_rfl (by simp) isOpen_univ
    exact h ⟨γ, isPeriodicTimelikeCurve_iff.2 ⟨⟨n, by exact_mod_cast hc.pos, h1⟩, h2⟩⟩
  · obtain ⟨⟨T, hT, hper⟩, hg⟩ := isPeriodicTimelikeCurve_iff.1 hc
    obtain ⟨n, d, hd⟩ := exists_corneredLoop_of_periodic isOpen_univ hg hT hper
    exact ⟨n, d, hd.pos, hd.periodic, fun k ↦ ⟨(hd.arc k).1.of_le (by simp), (hd.arc k).2⟩, hd.glue,
      hd.corner⟩

/-- **Chronological, by chains of arcs**: a time-oriented `(X, g, V)` is chronological, in the printed
sense, iff no finite non-empty chain of future time-like arcs goes from a point to itself. -/
theorem isChronological_iff_chain [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) :
    g.IsChronological ↔ ∀ x, ¬ TransGen (fun a b ↦ ∃ c, g.IsTimelikeArc V univ c a b) x x := by
  constructor
  · intro h x hx
    obtain ⟨c, hc, -⟩ := exists_isPeriodicTimelikeCurve hV isOpen_univ hx
    exact h ⟨c, hc⟩
  · rintro h ⟨c, hc⟩
    obtain ⟨⟨T, hT, hper⟩, hg⟩ := isPeriodicTimelikeCurve_iff.1 hc
    obtain ⟨γ, h1, h2, h3⟩ := exists_future hV le_rfl hper hg
    have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
    have h4 := ((isTimelikeOn_univ one_ne_zero).2 h2).affine one_ne_zero (s' := Icc 0 1) (a := 0)
      hT.ne' (mapsTo_univ _ _) hu
    refine h (γ 0) (.single ⟨fun t ↦ γ (0 + T * t), ⟨h4.1, by simp, ?_, mapsTo_univ _ _,
      fun s hs ↦ LorentzMetric.IsTimelike.isCausal (g := g) (h4.2 s hs).2, fun s hs ↦ ?_⟩,
      fun s hs ↦ (h4.2 s hs).2⟩)
    · simpa using h1 0
    · change pairing g _ (V _) (vel I (fun t ↦ γ (0 + T * t)) (Icc 0 1) s) < 0
      have h5 := pairing_smul g (γ (0 + T * s)) 1 T (V (γ (0 + T * s))) (vel I γ univ (0 + T * s))
      rw [one_smul] at h5
      rw [vel_affine ((h2 _).1.mdifferentiableAt one_ne_zero).mdifferentiableWithinAt
        (mapsTo_univ _ _) (hu s hs), h5, one_mul]
      exact mul_neg_of_pos_of_neg hT (h3 _)

/-- In a stably causal time-oriented `(X, g, V)` no finite non-empty chain of future **causal** arcs
goes from a point to itself. -/
theorem no_closed_causal_chain [BoundarylessManifold I X] (hV : g.IsTimeOrientation V)
    (h : g.IsStablyCausal) (x : X) :
    ¬ TransGen (fun a b ↦ ∃ c, g.IsCausalArc V univ c a b) x x := by
  obtain ⟨g', h1, h2⟩ := h
  exact fun h3 ↦ (isChronological_iff_chain (h1.isTimeOrientation hV)).1 h2 x
    (h3.mono fun a b ⟨c, hc⟩ ↦ ⟨c, h1.isTimelikeArc hV hc⟩)

/-- **The printed and the relational « chronological » agree** for the Causality `γ` of a time-oriented
metric `(g, V)`. -/
theorem isChronological_iff_relational [BoundarylessManifold I X] (hV : g.IsTimeOrientation V)
    {γ : Causal.Causality X} (hγ : g.IsCausalityOf V γ) :
    g.IsChronological ↔ GX.IsChronological γ := by
  rw [isChronological_iff_chain hV]
  exact forall_congr' fun x ↦ not_congr ((hγ.lt_iff ⊤ x x).trans Iff.rfl).symm

/-- **Printed stable causality implies the relational one**: `g ≺ g′` with `(X, g′)` chronological, and
`γ`, `γ′` the Causalities of `(g, V)` and `(g′, V)`; then `γ` is stably causal, with witness `γ′`. -/
theorem isStablyCausal_relational [BoundarylessManifold I X] (hV : g.IsTimeOrientation V)
    (h : LorentzMetric.Dominates g g') (h' : g'.IsChronological) {γ γ' : Causal.Causality X}
    (hγ : g.IsCausalityOf V γ) (hγ' : g'.IsCausalityOf V γ') : GX.IsStablyCausal γ :=
  ⟨γ', h.relational hV hγ hγ', (isChronological_iff_relational (h.isTimeOrientation hV) hγ').1 h'⟩

end Orientation

/-! ### § 8. An instance: a closed polygon with two corners in the flat cylinder -/

section Cylinder

/-- The model of the cylinder. -/
local notation "𝓒" => ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, ℝ)

/-- The derivative of the covering `(θ, x) ↦ (e^{iθ}, x)`. -/
def dcover (q : ℝ × ℝ) (v : ℝ × ℝ) : EuclideanSpace ℝ (Fin 1) × ℝ :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓒 cylinderCover q v

theorem hasMFDerivAt_cover (q : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓒 cylinderCover q (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓒 cylinderCover q) :=
  (contMDiff_cylinderCover.mdifferentiable (by simp) q).hasMFDerivAt

/-- `dcover` depends only on the point of the cylinder. -/
theorem dcover_eq {q q' : ℝ × ℝ} (h : cylinderCover q = cylinderCover q') : dcover q = dcover q' := by
  have h1 : Circle.exp q.1 = Circle.exp q'.1 := congrArg (fun p : Circle × ℝ ↦ p.1) h
  have h2 : q.2 = q'.2 := congrArg (fun p : Circle × ℝ ↦ p.2) h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  set w : ℝ × ℝ := (m * (2 * Real.pi), 0) with hw
  have hq : q = q' + w := Prod.ext (by simpa [hw] using hm) (by simp [hw, h2])
  have h3 : (fun q ↦ cylinderCover (q + w)) = cylinderCover := by
    funext p
    refine Prod.ext ?_ (by simp [cylinderCover, hw])
    exact Circle.exp_eq_exp.2 ⟨m, by simp [hw]⟩
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ q + w) q' (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ((hasFDerivAt_id (𝕜 := ℝ) q').add_const w).hasMFDerivAt
  have h5 := (hasMFDerivAt_cover (q' + w)).comp q' h4
  have h6 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓒 (fun q ↦ cylinderCover (q + w)) q' = _ := h5.mfderiv
  funext v
  rw [hq]
  have h7 : dcover (q' + w) v = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓒 (fun q ↦ cylinderCover (q + w)) q' v := by
    rw [h6]; rfl
  rw [h7, h3]; rfl

/-- The field `∂_θ` of the cylinder. -/
def cylinderField (p : Circle × ℝ) : TangentSpace 𝓒 p := dcover (Complex.arg p.1, p.2) (1, 0)

theorem cover_arg (p : Circle × ℝ) : cylinderCover (Complex.arg p.1, p.2) = p :=
  Prod.ext (Circle.exp_arg p.1) rfl

theorem cylinderField_cover (q : ℝ × ℝ) :
    (cylinderField (cylinderCover q) : EuclideanSpace ℝ (Fin 1) × ℝ) = dcover q (1, 0) :=
  congrFun (dcover_eq (cover_arg (cylinderCover q))) (1, 0)

/-- `∂_θ` is a time orientation of the cylinder with circular time. -/
theorem cylinder_isTimeOrientation (a : ℝ) (ha : 0 < a) :
    (cylinder a ha).IsTimeOrientation cylinderField := by
  refine ⟨?_, fun p ↦ ?_⟩
  · have hq : IsOpenQuotientMap cylinderCover :=
      IsOpenQuotientMap.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
        isLocalHomeomorph_circleExp.isOpenMap⟩ IsOpenQuotientMap.id
    rw [hq.isQuotientMap.continuous_iff]
    have h1 := (contMDiff_cylinderCover.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := ((1 : ℝ), (0 : ℝ))))))
    refine h1.congr fun q ↦ ?_
    exact congrArg (fun v ↦ (⟨cylinderCover q, v⟩ : TangentBundle 𝓒 (Circle × ℝ)))
      (cylinderField_cover q).symm
  · have h1 := cylinder_covering a ha (Complex.arg p.1, p.2) (1, 0) (1, 0)
    rw [cover_arg, plane_val] at h1
    refine lt_of_eq_of_lt h1 ?_
    simpa using ha

/-- A segment of the plane of time-like direction `v`, `v₁ > 0`, gives a future time-like arc. -/
theorem cylinder_arc (a : ℝ) (ha : 0 < a) (q v : ℝ × ℝ) (hv : v.2 * v.2 < a * (v.1 * v.1))
    (hv1 : 0 < v.1) : (cylinder a ha).IsTimelikeArc cylinderField univ (fun t ↦ cylinderCover (q + t • v))
      (cylinderCover q) (cylinderCover (q + v)) := by
  have hl : ContDiff ℝ 1 fun t : ℝ ↦ q + t • v := by fun_prop
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ, ℝ) 𝓒 (fun t ↦ cylinderCover (q + t • v))
      (Icc 0 1) t (1 : ℝ) : EuclideanSpace ℝ (Fin 1) × ℝ) = dcover (q + t • v) v := by
    intro t ht
    have h1 : HasFDerivAt (fun t : ℝ ↦ q + t • v) (ContinuousLinearMap.toSpanSingleton ℝ v) t := by
      have := ((hasDerivAt_id t).smul_const v).const_add q
      rw [one_smul] at this
      exact this.hasFDerivAt
    have h2 := ((hasMFDerivAt_cover (q + t • v)).comp t h1.hasMFDerivAt).hasMFDerivWithinAt
      (s := Icc 0 1)
    have h3 := h2.mfderivWithin ((uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt)
    refine (congrArg (fun L ↦ L (1 : ℝ)) h3).trans ?_
    change dcover (q + t • v) ((1 : ℝ) • v) = _
    rw [one_smul]
  have tl : ∀ t ∈ Icc (0 : ℝ) 1, (cylinder a ha).IsTimelike (x := cylinderCover (q + t • v))
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓒 (fun t ↦ cylinderCover (q + t • v)) (Icc 0 1) t (1 : ℝ)) := by
    intro t ht
    have h1 := cylinder_covering a ha (q + t • v) v v
    rw [plane_val] at h1
    rw [LorentzMetric.IsTimelike, hd t ht]
    refine lt_of_eq_of_lt h1 (by linarith)
  refine ⟨⟨(contMDiff_cylinderCover.of_le (by simp)).comp_contMDiffOn hl.contMDiff.contMDiffOn, by simp,
    by simp, mapsTo_univ _ _, fun t ht ↦ (tl t ht).isCausal, fun t ht ↦ ?_⟩, tl⟩
  have h1 := cylinder_covering a ha (q + t • v) (1, 0) v
  rw [plane_val] at h1
  rw [hd t ht, cylinderField_cover]
  refine lt_of_eq_of_lt h1 ?_
  have := mul_pos ha hv1
  simpa using this

/-- **An instance with two true corners.** In the cylinder `dx² − dθ²` with circular time, the polygon
`(0, 0) → (π, 1) → (2π, 0)` of the plane `(θ, x)` is a closed chain of two future time-like arcs, with
velocities `(π, 1)` and `(π, −1)`. -/
theorem cylinder_polygon : TransGen (fun a b ↦ ∃ c,
    (cylinder 1 one_pos).IsTimelikeArc cylinderField univ c a b)
      (cylinderCover (0, 0)) (cylinderCover (0, 0)) := by
  have hpi := Real.pi_gt_three
  have h1 := cylinder_arc 1 one_pos (0, 0) (Real.pi, 1) (by simp only; nlinarith) Real.pi_pos
  have h2 := cylinder_arc 1 one_pos ((0, 0) + (Real.pi, 1)) (Real.pi, -1) (by simp only; nlinarith)
    Real.pi_pos
  have h3 : cylinderCover ((0, 0) + (Real.pi, 1) + (Real.pi, -1)) = cylinderCover (0, 0) := by
    refine Prod.ext ?_ (by simp [cylinderCover])
    exact Circle.exp_eq_exp.2 ⟨1, by simp; ring⟩
  rw [h3] at h2
  exact .tail (.single ⟨_, h1⟩) ⟨_, h2⟩

/-- The theorem applied to the polygon: all its hypotheses hold at once. -/
theorem cylinder_polygon_periodic : ∃ c : ℝ → Circle × ℝ,
    (cylinder 1 one_pos).IsPeriodicTimelikeCurve c ∧ ContMDiff 𝓘(ℝ, ℝ) 𝓒 ∞ c := by
  obtain ⟨c, h1, h2, -⟩ := exists_isPeriodicTimelikeCurve (cylinder_isTimeOrientation 1 one_pos)
    isOpen_univ cylinder_polygon
  exact ⟨c, h1, h2⟩

end Cylinder

end GX.TimelikeCorners
