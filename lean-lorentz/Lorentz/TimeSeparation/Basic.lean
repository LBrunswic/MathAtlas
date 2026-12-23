import Lorentz.ConvexCausality

/-!
# The time separation in a convex set: definition, continuity, gradient

Target T-lor-time-separation. `V` is convex for the geodesics (`Metric.IsConvexNormal g m V w`), `w q r` is
the initial velocity of the geodesic of `V` from `q` to `r`, that is `exp_q⁻¹ r`.

* `TimeOrientation.pastTimeSep τ V w q r`: **`τ_q(r) = √(-g(w q r, w q r))` for `r ≪_V q`, and `0`
  otherwise**. `TimeOrientation.futureTimeSep`, for `q ≪_V r`: that of the opposite orientation.
* `Metric.IsConvexNormal.pastTimeSep_pos_iff`: positive exactly on `I⁻_V(q)`.
* `Metric.IsConvexNormal.continuousOn_pastTimeSep_uncurry`: **continuous on `V × V`** in `(q, r)`;
  `Metric.IsConvexNormal.continuousOn_pastTimeSep`: on `V`, for a fixed `q`.
* `Metric.IsConvexNormal.contMDiffOn_pastTimeSep`: **C^m on `I⁻_V(q)`**, for a fixed `q`.
  `Metric.IsConvexNormal.contMDiffOn_succ_pastTimeSep`: **C^{m+1}** there, for `g` of class C^m and `M` of class C^{m+1}.
* `Metric.IsConvexNormal.radial_eq`: the radial field of the Gauss lemma is `P(r) = -w r q`.
  `Metric.IsConvexNormal.val_symm`: `g_r(w r q, w r q) = g_q(w q r, w q r)`, hence
  `Metric.IsConvexNormal.futureTimeSep_eq_pastTimeSep`: `τ⁺_q(r) = τ⁻_r(q)`.
* `Metric.IsConvexNormal.hasMFDerivAt_pastTimeSep`: **on `I⁻_V(q)`, `dτ_q(u) = g(w r q, u) / τ_q(r)`**, which
  is `-g(P, u) / τ_q(r)`. The gradient `w r q / τ_q(r)` is future-directed, timelike and unit
  (`isFutureTimelike_gradient`, `val_gradient`), so `dτ_q(u) < 0` for `u` causal and future-directed
  (`mfderiv_pastTimeSep_neg`), `dτ_q ≠ 0`, and `u ≠ 0` is spacelike when `dτ_q(u) = 0`
  (`pos_of_mfderiv_pastTimeSep_eq_zero`). The past function grows towards the past.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `g` of class C², `M` of class C³, `M` Hausdorff | ✓ carried |
| `E` finite-dimensional | ⚠ weakened: `g.IsStrong` |
| `V` with `IsConvexNormal g m V w` | ✓ carried, `m ≠ 0` |

## SCOPE (disclosed)

* The value of `m`: `Metric.exists_isConvexNormal` gives a C^m `w` for a C^n metric, `m + 1 ≤ n`. So a C² metric on a
  C³ manifold gives `m = 1`, and `τ_q` and its level sets of class C², by `contMDiffOn_succ_pastTimeSep`.
* `τ_q` is not C¹ on the cone, nor at `q`: nothing is stated there but continuity.
* The formula is the definition. The comparison with the lengths of the curves is in
  `TimeSeparation.Length`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M}

open Classical in
/-- The **past time separation** `τ_q(r)` in `V`: the length `√(-g(w q r, w q r))` of the geodesic from `q` to
`r` if `r ≪_V q`, and `0` otherwise. -/
def pastTimeSep (τ : TimeOrientation g) (V : Opens M) (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x)
    (q r : M) : ℝ :=
  if τ.causality.lt V r q then √(-g.val q (w q r) (w q r)) else 0

/-- The **future time separation** in `V`: the past one for the opposite orientation, so
`√(-g(w q r, w q r))` if `q ≪_V r`, and `0` otherwise (`futureTimeSep_of_lt`). -/
def futureTimeSep (τ : TimeOrientation g) (V : Opens M) (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x)
    (q r : M) : ℝ := τ.reverse.pastTimeSep V w q r

variable {τ : TimeOrientation g} {V : Opens M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {q r : M}

/-- `≪_V` for the opposite orientation. -/
theorem reverse_lt_iff : τ.reverse.causality.lt V r q ↔ τ.causality.lt V q r := by
  rw [reverse_causality]; rfl

/-- `≤_V` for the opposite orientation. -/
theorem reverse_le_iff : τ.reverse.causality.le V r q ↔ τ.causality.le V q r := by
  rw [reverse_causality]; rfl

theorem pastTimeSep_of_lt (h : τ.causality.lt V r q) :
    τ.pastTimeSep V w q r = √(-g.val q (w q r) (w q r)) := if_pos h

theorem pastTimeSep_of_not_lt (h : ¬ τ.causality.lt V r q) : τ.pastTimeSep V w q r = 0 := if_neg h

theorem pastTimeSep_nonneg : 0 ≤ τ.pastTimeSep V w q r := by
  unfold pastTimeSep
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]

theorem lt_of_pastTimeSep_pos (h : 0 < τ.pastTimeSep V w q r) : τ.causality.lt V r q := by
  by_contra hn
  exact h.ne' (pastTimeSep_of_not_lt hn)

theorem futureTimeSep_of_lt (h : τ.causality.lt V q r) :
    τ.futureTimeSep V w q r = √(-g.val q (w q r) (w q r)) := pastTimeSep_of_lt (reverse_lt_iff.2 h)

theorem futureTimeSep_of_not_lt (h : ¬ τ.causality.lt V q r) : τ.futureTimeSep V w q r = 0 :=
  pastTimeSep_of_not_lt (mt reverse_lt_iff.1 h)

theorem futureTimeSep_nonneg : 0 ≤ τ.futureTimeSep V w q r := pastTimeSep_nonneg

theorem lt_of_futureTimeSep_pos (h : 0 < τ.futureTimeSep V w q r) : τ.causality.lt V q r :=
  reverse_lt_iff.1 (lt_of_pastTimeSep_pos h)

end TimeOrientation

namespace Metric

variable {g : Metric E M} {τ : TimeOrientation g} {m : ℕ∞ω} {V : Opens M}
  {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {q r r' : M}

/-- **Reversed Cauchy–Schwarz** for two causal future-directed vectors, the first timelike:
`g(u, v) ≤ -√(-g(u, u)) √(-g(v, v))`. -/
theorem val_le_neg_sqrt_mul_sqrt {x : M} {u v : TangentSpace 𝓘(ℝ, E) x} (hu : τ.IsFutureTimelike u)
    (hv : τ.IsFutureCausal v) : g.val x u v ≤ -(√(-g.val x u u) * √(-g.val x v v)) := by
  have h1 : g.val x u u < 0 := hu.1
  have h2 := val_neg_of_isFutureTimelike hu hv
  have h3 : g.val x v v ≤ 0 := hv.1.2
  set c := g.val x u v with hc
  have h4 : g.val x u u * g.val x v v ≤ c ^ 2 := by
    set z : TangentSpace 𝓘(ℝ, E) x := g.val x u u • v - c • u with hz
    have h5 : g.val x u z = 0 := by simp [hz, ← hc]; ring
    have h6 : 0 ≤ g.val x z z := by
      rcases eq_or_ne z 0 with h0 | h0
      · simp [h0]
      · exact (hu.1.pos_of_orthogonal h5 h0).le
    have h7 : g.val x z z = g.val x u u * (g.val x u u * g.val x v v - c ^ 2) := by
      simp [hz, ← hc, g.symm x v u]; ring
    rw [h7] at h6
    nlinarith
  rw [← Real.sqrt_mul (by linarith), neg_mul_neg]
  have h5 := Real.sqrt_le_sqrt h4
  rw [Real.sqrt_sq_eq_abs, abs_of_neg h2] at h5
  linarith

namespace IsConvexNormal

section Strong

variable [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]

/-! ### The formula and its symmetry -/

/-- **The radial field of the Gauss lemma at `q` is `P(r) = -w r q`**: the geodesic from `q` to `r`, reversed,
is the geodesic from `r` to `q`. -/
theorem radial_eq (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (hq : q ∈ V) (hr : r ∈ V)
    {Φ : OpenPartialHomeomorph E M} (h1 : g.IsExpDiffeo q Φ) (h2 : (V : Set M) ⊆ Φ.target)
    (h3 : Φ.symm r = w q r) : g.radial q Φ r = -w r q := by
  obtain ⟨k1, k2, k3⟩ := h.isGeodesicOn hg hq hr
  have h4 := h1.radial_eq_velocityOn hg (h2 hr)
  rw [h3] at h4
  have h5 := h.velocityOn_one k1 (h.exp_smul_mem q hq r hr)
  have h6 : ∀ a b : M, a = r → b = q →
      (⟨a, -w a b⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨r, -w r q⟩ := by rintro a b rfl rfl; rfl
  have h7 := h4.trans ((congrArg (TotalSpace.mk (g.exp ⟨q, (1 : ℝ) • w q r⟩)) h5).trans (h6 _ _ k3 k2))
  exact eq_of_heq (TotalSpace.mk.inj h7).2

/-- `g_r(w r q, w r q) = g_q(w q r, w q r)`: the two geodesics have the same energy. -/
theorem val_symm (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (hq : q ∈ V)
    (hr : r ∈ V) : g.val r (w r q) (w r q) = g.val q (w q r) (w q r) := by
  obtain ⟨Φ, h1, h2, -, h4⟩ := h.exists_isNormalNbhd hm hq
  have h5 := h1.val_radial hg (h2 hr)
  rw [h.radial_eq hg hq hr h1.toIsExpDiffeo h2 (h4 r hr)] at h5
  simp only [map_neg, neg_apply, neg_neg] at h5
  rw [h5, radialSq, h4 r hr]
  rfl

/-- `w r q` is timelike and future-directed for `r ≪_V q`. -/
theorem isFutureTimelike_of_lt (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) : τ.IsFutureTimelike (w r q) :=
  (h.lt_iff hm hg (τ.causality.lt_mem_left hrq) (τ.causality.lt_mem_right hrq)).1 hrq

/-- `-g(w q r, w q r) > 0` for `r ≪_V q`. -/
theorem neg_val_pos_of_lt (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) : 0 < -g.val q (w q r) (w q r) := by
  rw [← h.val_symm hm hg (τ.causality.lt_mem_right hrq) (τ.causality.lt_mem_left hrq)]
  exact neg_pos.2 (h.isFutureTimelike_of_lt hm hg hrq).1

/-- **`τ_q(r) > 0` if and only if `r ≪_V q`.** -/
theorem pastTimeSep_pos_iff (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    0 < τ.pastTimeSep V w q r ↔ τ.causality.lt V r q := by
  refine ⟨TimeOrientation.lt_of_pastTimeSep_pos, fun hrq ↦ ?_⟩
  rw [TimeOrientation.pastTimeSep_of_lt hrq]
  exact Real.sqrt_pos.2 (h.neg_val_pos_of_lt hm hg hrq)

/-- `τ_q(r)² = -g(w q r, w q r)` for `r ≪_V q`. -/
theorem pastTimeSep_sq (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) : τ.pastTimeSep V w q r ^ 2 = -g.val q (w q r) (w q r) := by
  rw [TimeOrientation.pastTimeSep_of_lt hrq, Real.sq_sqrt (h.neg_val_pos_of_lt hm hg hrq).le]

/-- `τ_q(r)`, by the geodesic from `r` to `q`. -/
theorem pastTimeSep_eq_sqrt_symm (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) : τ.pastTimeSep V w q r = √(-g.val r (w r q) (w r q)) := by
  rw [TimeOrientation.pastTimeSep_of_lt hrq,
    h.val_symm hm hg (τ.causality.lt_mem_right hrq) (τ.causality.lt_mem_left hrq)]

/-- `τ_q(q) = 0`. -/
theorem pastTimeSep_self (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    τ.pastTimeSep V w q q = 0 := by
  refine TimeOrientation.pastTimeSep_of_not_lt fun h1 ↦ ?_
  have h2 := (h.isFutureTimelike_of_lt hm hg h1).1
  rw [h.self (τ.causality.lt_mem_left h1)] at h2
  exact h2.isCausalVector.1 rfl

/-- **The future and the past time separations are one function of two points**: `τ⁺_q(r) = τ⁻_r(q)`. -/
theorem futureTimeSep_eq_pastTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    τ.futureTimeSep V w q r = τ.pastTimeSep V w r q := by
  by_cases h1 : τ.causality.lt V q r
  · rw [TimeOrientation.futureTimeSep_of_lt h1, h.pastTimeSep_eq_sqrt_symm hm hg h1]
  · rw [TimeOrientation.futureTimeSep_of_not_lt h1, TimeOrientation.pastTimeSep_of_not_lt h1]

/-- **In a smaller convex set with the same `w` the time separation is the same.** -/
theorem pastTimeSep_mono (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {V' : Opens M}
    (h' : g.IsConvexNormal m V' w) (hV : V' ≤ V) (hq : q ∈ V') (hr : r ∈ V') :
    τ.pastTimeSep V' w q r = τ.pastTimeSep V w q r := by
  have h1 : τ.causality.lt V' r q ↔ τ.causality.lt V r q :=
    (h'.lt_iff hm hg hr hq).trans (h.lt_iff hm hg (hV hr) (hV hq)).symm
  by_cases h2 : τ.causality.lt V r q
  · rw [TimeOrientation.pastTimeSep_of_lt h2, TimeOrientation.pastTimeSep_of_lt (h1.2 h2)]
  · rw [TimeOrientation.pastTimeSep_of_not_lt h2, TimeOrientation.pastTimeSep_of_not_lt (mt h1.1 h2)]

/-! ### Continuity -/

/-- `τ_q(r)` on `V × V` with a closed condition in place of `r ≪_V q`. -/
theorem pastTimeSep_eq_ite (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (hq : q ∈ V)
    (hr : r ∈ V) : τ.pastTimeSep V w q r =
      if 0 ≤ g.val q (τ.field q) (w q r) then √(-g.val q (w q r) (w q r)) else 0 := by
  by_cases h1 : τ.causality.lt V r q
  · have h2 := ((h.lt_iff_past hm hg hq hr).1 h1).2
    rw [map_neg, neg_lt_zero] at h2
    rw [TimeOrientation.pastTimeSep_of_lt h1, if_pos h2.le]
  · rw [TimeOrientation.pastTimeSep_of_not_lt h1]
    split_ifs with h2
    · refine (Real.sqrt_eq_zero_of_nonpos ?_).symm
      by_contra h3
      have h4 : g.IsTimelike (w q r) := neg_pos.1 (not_le.1 h3)
      refine h1 ((h.lt_iff_past hm hg hq hr).2 ⟨?_, ?_⟩)
      · simpa [IsTimelike] using h4
      · rw [map_neg, neg_lt_zero]
        exact lt_of_le_of_ne h2 (τ.val_field_ne_zero h4.isCausalVector).symm
    · rfl

/-- **The time separation is continuous on `V × V`**, in `(q, r)`. -/
theorem continuousOn_pastTimeSep_uncurry (hm : m ≠ 0) (h : g.IsConvexNormal m V w)
    (hg : g.IsCkMetric 2) :
    ContinuousOn (fun p : M × M ↦ τ.pastTimeSep V w p.1 p.2) ((V : Set M) ×ˢ (V : Set M)) := by
  rw [continuousOn_iff_continuous_restrict]
  have h1 : Continuous fun p : ↥((V : Set M) ×ˢ (V : Set M)) ↦
      (⟨p.1.1, w p.1.1 p.1.2⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    h.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val fun p ↦ p.2
  have h2 := g.continuous_val_self.comp h1
  have h3 := τ.continuous_val_field.comp h1
  have h4 := Continuous.if_le (Real.continuous_sqrt.comp h2.neg)
    (continuous_const (y := (0 : ℝ))) (continuous_const (y := (0 : ℝ))) h3 fun p hp ↦ by
      refine Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 ?_)
      by_contra h5
      exact τ.val_field_ne_zero (IsTimelike.isCausalVector (not_le.1 h5)) hp.symm
  refine h4.congr fun p ↦ ?_
  exact (h.pastTimeSep_eq_ite hm hg p.2.1 p.2.2).symm

/-- **`τ_q` is continuous on `V`.** -/
theorem continuousOn_pastTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hq : q ∈ V) : ContinuousOn (τ.pastTimeSep V w q) V :=
  (h.continuousOn_pastTimeSep_uncurry (τ := τ) hm hg).comp
    (by fun_prop : ContinuousOn (fun r : M ↦ (q, r)) V) fun _ hr ↦ ⟨hq, hr⟩

/-- The future form of `continuousOn_pastTimeSep_uncurry`. -/
theorem continuousOn_futureTimeSep_uncurry (hm : m ≠ 0) (h : g.IsConvexNormal m V w)
    (hg : g.IsCkMetric 2) :
    ContinuousOn (fun p : M × M ↦ τ.futureTimeSep V w p.1 p.2) ((V : Set M) ×ˢ (V : Set M)) :=
  h.continuousOn_pastTimeSep_uncurry (τ := τ.reverse) hm hg

/-- The future form of `continuousOn_pastTimeSep`. -/
theorem continuousOn_futureTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hq : q ∈ V) : ContinuousOn (τ.futureTimeSep V w q) V :=
  h.continuousOn_pastTimeSep (τ := τ.reverse) hm hg hq

/-- The future form of `pastTimeSep_pos_iff`. -/
theorem futureTimeSep_pos_iff (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    0 < τ.futureTimeSep V w q r ↔ τ.causality.lt V q r :=
  (h.pastTimeSep_pos_iff hm hg).trans TimeOrientation.reverse_lt_iff

/-! ### Regularity and gradient -/

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] in
/-- `I⁻_V(q)` is open. -/
theorem _root_.Lorentz.TimeOrientation.isOpen_setOf_lt (τ : TimeOrientation g) (V : Opens M) (q : M) :
    IsOpen {r | τ.causality.lt V r q} := τ.causality.isOpen_lt_left V q

/-- **`τ_q` is C^m on `I⁻_V(q)`.** -/
theorem contMDiffOn_pastTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (q : M) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m (τ.pastTimeSep V w q) {r | τ.causality.lt V r q} := by
  intro r hr
  have hq : q ∈ V := τ.causality.lt_mem_right hr
  have h1 : ContDiff ℝ m fun v : E ↦ -g.form q v v :=
    ((g.form q).contDiff.clm_apply contDiff_id).neg
  have h2 : ContDiffAt ℝ m (fun v : E ↦ √(-g.form q v v)) (w q r) :=
    h1.contDiffAt.sqrt (h.neg_val_pos_of_lt hm hg hr).ne'
  have h3 := h2.comp_contMDiffWithinAt (((h.contMDiffOn_right hq).mono fun s hs ↦
    τ.causality.lt_mem_left hs) r hr)
  exact h3.congr (fun s hs ↦ TimeOrientation.pastTimeSep_of_lt hs) (TimeOrientation.pastTimeSep_of_lt hr)

/-- **The differential of `τ_q` on `I⁻_V(q)`** is `u ↦ g(w r q, u) / τ_q(r)`: the gradient of `τ_q` at `r` is
the unit vector of the geodesic from `r` to `q`. -/
theorem hasMFDerivAt_pastTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (τ.pastTimeSep V w q) r
      ((τ.pastTimeSep V w q r)⁻¹ • g.val r (w r q) : TangentSpace 𝓘(ℝ, E) r →L[ℝ] ℝ) := by
  have hq : q ∈ V := τ.causality.lt_mem_right hrq
  have hr : r ∈ V := τ.causality.lt_mem_left hrq
  obtain ⟨Φ, h1, h2, -, h4⟩ := h.exists_isNormalNbhd hm hq
  have h5 := h1.hasMFDerivAt_radialSq hg (h2 hr)
  rw [h.radial_eq hg hq hr h1.toIsExpDiffeo h2 (h4 r hr)] at h5
  have h6 : g.radialSq q Φ r = g.val q (w q r) (w q r) := by rw [radialSq, h4 r hr]; rfl
  have h7 : g.radialSq q Φ r < 0 := by
    rw [h6]; exact neg_pos.1 (h.neg_val_pos_of_lt hm hg hrq)
  have h8 := ((hasDerivAt_neg (g.radialSq q Φ r)).sqrt (neg_pos.2 h7).ne').hasFDerivAt
  have h9 := HasMFDerivAt.comp r h8.hasMFDerivAt h5
  have h10 : τ.pastTimeSep V w q r = √(-g.radialSq q Φ r) := by
    rw [TimeOrientation.pastTimeSep_of_lt hrq, h6]
  refine (h9.congr_of_eventuallyEq ?_).congr_mfderiv ?_
  · filter_upwards [(τ.isOpen_setOf_lt V q).mem_nhds hrq] with s hs
    have hs' : s ∈ V := τ.causality.lt_mem_left hs
    rw [TimeOrientation.pastTimeSep_of_lt hs]
    simp only [Function.comp_apply, radialSq, h4 s hs']
    rfl
  · ext u
    rw [h10]
    have h12 : g.val r (-w r q) u = -g.val r (w r q) u := by rw [map_neg]; rfl
    change ((2 : ℝ) * g.val r (-w r q) u) * (-1 / (2 * √(-g.radialSq q Φ r))) =
      (√(-g.radialSq q Φ r))⁻¹ * g.val r (w r q) u
    have h11 := (Real.sqrt_pos.2 (neg_pos.2 h7)).ne'
    rw [h12]
    field_simp

/-- **`τ_q` is one class better than `w` on `I⁻_V(q)`**: C^{m+1}, for `w` and `g` of class C^m, `M` being of class
C^{m+1}; its differential `g(w r q, ·) / τ_q(r)` is C^m. A C² metric on a C³ manifold has `m = 1` and gives a C²
function. -/
theorem contMDiffOn_succ_pastTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hgm : g.IsCkMetric m) {k : ℕ∞ω} (hk : m + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (q : M) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (m + 1) (τ.pastTimeSep V w q) {r | τ.causality.lt V r q} := by
  intro r₀ hr₀
  have hq : q ∈ V := τ.causality.lt_mem_right hr₀
  set A : Set M := {r | τ.causality.lt V r q}
  have hA : IsOpen A := τ.isOpen_setOf_lt V q
  set e := chartAt E r₀
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M := IsManifold.chart_mem_maximalAtlas r₀
  have hmk : m ≤ k := le_self_add.trans hk
  have he1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (le_add_self.trans hk) he
  set T : Set E := e.target ∩ e.symm ⁻¹' A
  have hT : IsOpen T := e.isOpen_inter_preimage_symm hA
  have hs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m e.symm T :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).of_le hmk).mono inter_subset_left
  -- the initial velocity `w r q`, read in the chart
  set W : E → E := fun y ↦ dchart e (e.symm y) (w (e.symm y) q)
  have hW : ContDiffOn ℝ m W T := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m
        (fun r : M ↦ (⟨r, w r q⟩ : TangentBundle 𝓘(ℝ, E) M)) V :=
      h.contMDiffOn.comp (contMDiffOn_id.prodMk contMDiffOn_const) fun r hr ↦ ⟨hr, hq⟩
    have h2 := (contMDiffOn_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin hk
      e.open_source.uniqueMDiffOn
    have h3 := (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp_contMDiffOn
      ((h2.comp (h1.mono inter_subset_left) fun r (hr : r ∈ (V : Set M) ∩ e.source) ↦ hr.2).comp hs
        fun y hy ↦ ⟨τ.causality.lt_mem_left hy.2, e.map_target hy.1⟩)
    refine h3.contDiffOn.congr fun y hy ↦ ?_
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) (w (e.symm y) q) =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e e.source (e.symm y) (w (e.symm y) q)
    rw [mfderivWithin_of_isOpen e.open_source (e.map_target hy.1)]
  have hF : ContDiffOn ℝ m (fun y ↦ τ.pastTimeSep V w q (e.symm y)) T :=
    ((h.contMDiffOn_pastTimeSep (τ := τ) hm hg q).comp hs fun _ hy ↦ hy.2).contDiffOn
  have hd : ∀ y ∈ T, HasFDerivAt (fun y ↦ τ.pastTimeSep V w q (e.symm y))
      ((τ.pastTimeSep V w q (e.symm y))⁻¹ • g.coordIn e y (W y)) y := fun y hy ↦ by
    have h1 := HasMFDerivAt.comp y (h.hasMFDerivAt_pastTimeSep hm hg hy.2)
      ((mdifferentiable_of_mem_maximalAtlas he1).mdifferentiableAt_symm hy.1).hasMFDerivAt
    refine (hasMFDerivAt_iff_hasFDerivAt.1 h1).congr_fderiv ?_
    ext u
    have h2 := dsymm_comp_dchart he1 (e.map_target hy.1)
    rw [e.right_inv hy.1] at h2
    have h3 : dsymm e y (W y) = w (e.symm y) q := congrArg (fun L : E →L[ℝ] E ↦ L (w (e.symm y) q)) h2
    change (τ.pastTimeSep V w q (e.symm y))⁻¹ * g.form (e.symm y) (w (e.symm y) q) (dsymm e y u) =
      (τ.pastTimeSep V w q (e.symm y))⁻¹ * g.form (e.symm y) (dsymm e y (W y)) (dsymm e y u)
    rw [h3]
  have hF' : ContDiffOn ℝ (m + 1) (fun y ↦ τ.pastTimeSep V w q (e.symm y)) T := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hT).2
      ⟨fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · rintro rfl
      exact hF.analyticOn
    · have hG : ContDiffOn ℝ m (g.coordIn e) T := fun y hy ↦
        (hgm.contDiffAt_coordIn hk he hy.1).contDiffWithinAt
      refine ContDiffOn.congr ?_ fun y hy ↦ (hd y hy).fderiv
      exact (hF.inv fun y hy ↦ ((h.pastTimeSep_pos_iff hm hg).2 hy.2).ne').smul
        (hG.clm_apply hW)
  have h1 : r₀ ∈ e.source := mem_chart_source E r₀
  have h2 : e r₀ ∈ T := ⟨e.map_source h1, by rw [mem_preimage, e.left_inv h1]; exact hr₀⟩
  have h3 := ((hF'.contDiffAt (hT.mem_nhds h2)).contMDiffAt).comp r₀
    ((contMDiffAt_of_mem_maximalAtlas he h1).of_le hk)
  refine (h3.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_source.mem_nhds h1] with r hr
  exact (congrArg (τ.pastTimeSep V w q) (e.left_inv hr)).symm

/-- `dτ_q(u) = g(w r q, u) / τ_q(r)`. -/
theorem mfderiv_pastTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) (u : TangentSpace 𝓘(ℝ, E) r) :
    mvfderiv 𝓘(ℝ, E) (τ.pastTimeSep V w q) r u =
      (τ.pastTimeSep V w q r)⁻¹ * g.val r (w r q) u := by
  rw [mvfderiv, (h.hasMFDerivAt_pastTimeSep hm hg hrq).mfderiv]
  rfl

/-- `dτ_q(u) = g(G, u)` for `G = w r q / τ_q(r)`, the **gradient** of `τ_q`. -/
theorem mfderiv_pastTimeSep_eq_val (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) (u : TangentSpace 𝓘(ℝ, E) r) :
    mvfderiv 𝓘(ℝ, E) (τ.pastTimeSep V w q) r u =
      g.val r ((τ.pastTimeSep V w q r)⁻¹ • w r q) u := by
  rw [h.mfderiv_pastTimeSep hm hg hrq, map_smul]
  rfl

/-- **The gradient of the past time separation is timelike and future-directed.** -/
theorem isFutureTimelike_gradient (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) : τ.IsFutureTimelike ((τ.pastTimeSep V w q r)⁻¹ • w r q) :=
  (h.isFutureTimelike_of_lt hm hg hrq).smul (inv_pos.2 ((h.pastTimeSep_pos_iff hm hg).2 hrq))

/-- **The gradient is a unit vector**: `g(G, G) = -1`. -/
theorem val_gradient (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) : g.val r ((τ.pastTimeSep V w q r)⁻¹ • w r q)
      ((τ.pastTimeSep V w q r)⁻¹ • w r q) = -1 := by
  have h1 := h.pastTimeSep_sq hm hg hrq
  have h2 := ((h.pastTimeSep_pos_iff hm hg).2 hrq).ne'
  rw [← h.val_symm hm hg (τ.causality.lt_mem_right hrq) (τ.causality.lt_mem_left hrq)] at h1
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp
  linarith

/-- **`dτ_q(u) < 0` for `u` causal and future-directed**: `τ_q` grows towards the past. -/
theorem mfderiv_pastTimeSep_neg (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) {u : TangentSpace 𝓘(ℝ, E) r} (hu : τ.IsFutureCausal u) :
    mvfderiv 𝓘(ℝ, E) (τ.pastTimeSep V w q) r u < 0 := by
  rw [h.mfderiv_pastTimeSep_eq_val hm hg hrq]
  exact val_neg_of_isFutureTimelike (h.isFutureTimelike_gradient hm hg hrq) hu

/-- `dτ_q(u) ≤ -√(-g(u, u))` for `u` causal and future-directed. -/
theorem mfderiv_pastTimeSep_le (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) {u : TangentSpace 𝓘(ℝ, E) r} (hu : τ.IsFutureCausal u) :
    mvfderiv 𝓘(ℝ, E) (τ.pastTimeSep V w q) r u ≤ -√(-g.val r u u) := by
  rw [h.mfderiv_pastTimeSep_eq_val hm hg hrq]
  have h1 := val_le_neg_sqrt_mul_sqrt (h.isFutureTimelike_gradient hm hg hrq) hu
  rwa [h.val_gradient hm hg hrq, neg_neg, Real.sqrt_one, one_mul] at h1

/-- **`τ_q` is a submersion on `I⁻_V(q)`.** -/
theorem mfderiv_pastTimeSep_ne_zero (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (τ.pastTimeSep V w q) r ≠ 0 := fun h0 ↦ by
  have h1 := h.mfderiv_pastTimeSep_neg hm hg hrq (τ.isFutureTimelike_field r).isFutureCausal
  rw [mvfderiv, h0] at h1
  exact lt_irrefl (0 : ℝ) h1

/-- **The level sets of `τ_q` are spacelike**: `g(u, u) > 0` for `u ≠ 0` in the kernel of `dτ_q`. -/
theorem pos_of_mfderiv_pastTimeSep_eq_zero (hm : m ≠ 0) (h : g.IsConvexNormal m V w)
    (hg : g.IsCkMetric 2) (hrq : τ.causality.lt V r q) {u : TangentSpace 𝓘(ℝ, E) r}
    (hu : mvfderiv 𝓘(ℝ, E) (τ.pastTimeSep V w q) r u = 0) (h0 : u ≠ 0) :
    0 < g.val r u u := by
  rw [h.mfderiv_pastTimeSep_eq_val hm hg hrq] at hu
  exact (h.isFutureTimelike_gradient hm hg hrq).1.pos_of_orthogonal hu h0

/-- The future form of `contMDiffOn_pastTimeSep`. -/
theorem contMDiffOn_futureTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (q : M) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m (τ.futureTimeSep V w q) {r | τ.causality.lt V q r} :=
  (h.contMDiffOn_pastTimeSep (τ := τ.reverse) hm hg q).mono fun _ hr ↦ TimeOrientation.reverse_lt_iff.2 hr

/-- The future form of `contMDiffOn_succ_pastTimeSep`. -/
theorem contMDiffOn_succ_futureTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hgm : g.IsCkMetric m) {k : ℕ∞ω} (hk : m + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (q : M) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (m + 1) (τ.futureTimeSep V w q) {r | τ.causality.lt V q r} :=
  (h.contMDiffOn_succ_pastTimeSep (τ := τ.reverse) hm hg hgm hk q).mono fun _ hr ↦
    TimeOrientation.reverse_lt_iff.2 hr

/-- The future form of `hasMFDerivAt_pastTimeSep`: `dτ⁺_q(u) = g(w r q, u) / τ⁺_q(r)`, where `w r q` is now
past-directed. -/
theorem hasMFDerivAt_futureTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hqr : τ.causality.lt V q r) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (τ.futureTimeSep V w q) r
      ((τ.futureTimeSep V w q r)⁻¹ • g.val r (w r q) : TangentSpace 𝓘(ℝ, E) r →L[ℝ] ℝ) :=
  h.hasMFDerivAt_pastTimeSep (τ := τ.reverse) hm hg (TimeOrientation.reverse_lt_iff.2 hqr)

/-- **`dτ⁺_q(u) > 0` for `u` causal and future-directed.** -/
theorem mfderiv_futureTimeSep_pos (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hqr : τ.causality.lt V q r) {u : TangentSpace 𝓘(ℝ, E) r} (hu : τ.IsFutureCausal u) :
    0 < mvfderiv 𝓘(ℝ, E) (τ.futureTimeSep V w q) r u := by
  have h1 := h.mfderiv_pastTimeSep_neg (τ := τ.reverse) hm hg (TimeOrientation.reverse_lt_iff.2 hqr)
    (TimeOrientation.reverse_isFutureCausal_neg τ hu)
  rw [map_neg] at h1
  exact neg_lt_zero.1 h1

/-- The level sets of the future time separation are spacelike. -/
theorem pos_of_mfderiv_futureTimeSep_eq_zero (hm : m ≠ 0) (h : g.IsConvexNormal m V w)
    (hg : g.IsCkMetric 2) (hqr : τ.causality.lt V q r) {u : TangentSpace 𝓘(ℝ, E) r}
    (hu : mvfderiv 𝓘(ℝ, E) (τ.futureTimeSep V w q) r u = 0) (h0 : u ≠ 0) :
    0 < g.val r u u :=
  h.pos_of_mfderiv_pastTimeSep_eq_zero (τ := τ.reverse) hm hg (TimeOrientation.reverse_lt_iff.2 hqr) hu h0

end Strong

end IsConvexNormal

end Metric

end Lorentz
