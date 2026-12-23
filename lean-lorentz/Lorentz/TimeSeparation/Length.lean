import Lorentz.TimeSeparation.Level
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The time separation and the lengths of the causal arcs

Target T-lor-time-separation. `V` is convex for the geodesics; the length of a C¹ arc `γ` over `[0, 1]` is
`∫₀¹ √(-g(γ', γ'))`, written out. It is `Metric.lorentzLength g γ 0 1` of `Lorentz.TimelikeDiameter.Length`
(`Metric.lorentzLength_eq_integral_velocity`), which this module does not import.

* `Metric.IsConvexNormal.length_le_sub`: for a causal arc of `V` from `y` to `z ≤_V q`, the length is at most
  `τ_q(y) - τ_q(z)`. It is the reversed Cauchy–Schwarz inequality, integrated.
* `Metric.IsConvexNormal.isGreatest_length`: **for `r ≪_V q`, `τ_q(r)` is the greatest length of the causal
  arcs of `V` from `r` to `q`**, and the geodesic has it (`length_geodesic`); O'Neill Ch. 5, Prop. 34.
* `Metric.IsConvexNormal.add_le_pastTimeSep`: **the reversed triangle inequality**,
  `τ_q(r') + τ_{r'}(r) ≤ τ_q(r)` for `r ≤_V r' ≤_V q`.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `g` of class C², `M` of class C³, `M` Hausdorff | ✓ carried |
| `E` finite-dimensional | ⚠ weakened: `g.IsStrong` |
| `V` with `IsConvexNormal g m V w` | ✓ carried, `m ≠ 0` |

## SCOPE (disclosed)

* The lengths are those of the causal arcs; ERS take the supremum over the timelike ones. It is the same
  number, since the geodesic, which is timelike (`isArc_of_lt`), has the greatest length.
* One C¹ arc. For a piecewise C¹ curve the bound follows by adding, with `add_le_pastTimeSep`; it is not
  stated. The lengths of curves of `M` that leave `V` are not considered.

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

/-- The velocity of a C¹ arc is continuous, as a curve of the tangent bundle. -/
theorem continuousOn_velocity_of_isArc
    {P : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop} {V : Opens M} {γ : ℝ → M} {y z : M}
    (hγ : TimeOrientation.IsArc (E := E) P V γ y z) :
    ContinuousOn (fun t ↦ (⟨γ t, velocity (E := E) γ t⟩ : TangentBundle 𝓘(ℝ, E) M)) (Icc 0 1) := by
  have h1 := hγ.contMDiffOn.continuousOn_tangentMapWithin le_rfl
    uniqueDiffOn_Icc_zero_one.uniqueMDiffOn
  have h2 : Continuous fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (f := fun t : ℝ ↦ ((t, 1) : ModelProd ℝ ℝ)) (continuous_id.prodMk continuous_const)
  exact h1.comp h2.continuousOn fun t ht ↦ ht

namespace Metric

namespace IsConvexNormal

variable {g : Metric E M} {τ : TimeOrientation g} {m : ℕ∞ω} {V : Opens M}
  {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {q r r' y z : M}
  [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]

/-- `length_le_sub` for `z ≪_V q`. -/
theorem length_le_sub_of_lt (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {γ : ℝ → M}
    (hγ : TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V γ y z) (hzq : τ.causality.lt V z q) :
    ∫ t in (0 : ℝ)..1, √(-g.val (γ t) (velocity (E := E) γ t) (velocity (E := E) γ t)) ≤
      τ.pastTimeSep V w q y - τ.pastTimeSep V w q z := by
  have hc : τ.causality.CausalCurveOn V γ 0 1 := hγ.causalCurveOn
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, τ.causality.lt V (γ t) q := fun t ht ↦
    h.lt_of_le_of_lt hm hg (hc.le_of_le ht.1 ht.2 le_rfl) (by rwa [hγ.target])
  have h2 := fun t ht ↦ h.hasDerivWithinAt_pastTimeSep_comp hm hg hγ ht (h1 t ht)
  have h3 : ContinuousOn (fun t ↦ √(-g.val (γ t) (velocity (E := E) γ t) (velocity (E := E) γ t)))
      (Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn (g.continuous_val_self.comp_continuousOn (continuousOn_velocity_of_isArc hγ)).neg
  have h4 := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (zero_le_one (α := ℝ))
    (fun t ht ↦ (h2 t ht).continuousWithinAt.neg)
    (fun t ht ↦ (((h2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).neg).hasDerivWithinAt)
    h3.integrableOn_Icc fun t ht ↦
      le_neg_of_le_neg (h.mfderiv_pastTimeSep_le hm hg (h1 t (Ioo_subset_Icc_self ht))
        (hγ.velocity t (Ioo_subset_Icc_self ht)))
  refine h4.trans (le_of_eq ?_)
  rw [hγ.source, hγ.target]
  ring

/-- **The length of a causal arc of `V` from `y` to `z ≤_V q` is at most `τ_q(y) - τ_q(z)`.** -/
theorem length_le_sub (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {γ : ℝ → M}
    (hγ : TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V γ y z) (hzq : τ.causality.le V z q) :
    ∫ t in (0 : ℝ)..1, √(-g.val (γ t) (velocity (E := E) γ t) (velocity (E := E) γ t)) ≤
      τ.pastTimeSep V w q y - τ.pastTimeSep V w q z := by
  have hq : q ∈ V := τ.causality.le_mem_right hzq
  have hz : z ∈ V := τ.causality.le_mem_left hzq
  have hy : y ∈ V := hγ.source ▸ hγ.mem 0 (by simp)
  -- the inequality for the points `q' ≫ q`, and its limit
  have h1 : ∀ s ∈ V, ContinuousAt (fun q' ↦ τ.pastTimeSep V w q' s) q := fun s hs ↦
    ((h.continuousOn_pastTimeSep_uncurry (τ := τ) hm hg).continuousAt
      ((V.isOpen.prod V.isOpen).mem_nhds (⟨hq, hs⟩ : (q, s) ∈ (V : Set M) ×ˢ (V : Set M)))).comp
        (f := fun q' ↦ (q', s)) (by fun_prop)
  have h2 : ∃ᶠ q' in 𝓝 q, τ.causality.lt V q q' := by
    rw [frequently_nhds_iff]
    intro U hqU hU
    set O : Opens M := ⟨U ∩ V, hU.inter V.isOpen⟩
    have hO : O ≤ V := fun _ hx ↦ hx.2
    obtain ⟨p, h3, h4⟩ := τ.causality_chronalFutureNeighbours O q ⟨hqU, hq⟩
    exact ⟨p, h3.1, τ.causality.lt_mono hO h4⟩
  exact ge_of_tendsto_of_frequently ((h1 y hy).sub (h1 z hz)) (h2.mono fun q' hq' ↦
    h.length_le_sub_of_lt hm hg hγ (h.lt_of_le_of_lt hm hg hzq hq'))

/-- **The length of a causal arc of `V` from `r` to `q` is at most `τ_q(r)`.** -/
theorem length_le (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {γ : ℝ → M}
    (hγ : TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V γ r q) :
    ∫ t in (0 : ℝ)..1, √(-g.val (γ t) (velocity (E := E) γ t) (velocity (E := E) γ t)) ≤
      τ.pastTimeSep V w q r := by
  have hq : q ∈ V := hγ.target ▸ hγ.mem 1 (by simp)
  have h1 := h.length_le_sub hm hg hγ (τ.causality.le_refl hq)
  rwa [h.pastTimeSep_self hm hg, sub_zero] at h1

/-- **The length of the geodesic from `r` to `q` is `τ_q(r)`**, for `r ≪_V q`. -/
theorem length_geodesic (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) :
    ∫ t in (0 : ℝ)..1, √(-g.val (g.exp ⟨r, t • w r q⟩)
      (velocity (E := E) (fun s : ℝ ↦ g.exp ⟨r, s • w r q⟩) t)
      (velocity (E := E) (fun s : ℝ ↦ g.exp ⟨r, s • w r q⟩) t)) = τ.pastTimeSep V w q r := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hq : q ∈ V := τ.causality.lt_mem_right hrq
  have hr : r ∈ V := τ.causality.lt_mem_left hrq
  obtain ⟨-, h1, h2⟩ := isGeodesicOn_exp_smul hg (h.exp_eq r hr q hq).1
  have key : ∀ p p' : TangentBundle 𝓘(ℝ, E) M, p = p' → g.val p.1 p.2 p.2 = g.val p'.1 p'.2 p'.2 := by
    rintro p _ rfl; rfl
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, √(-g.val (g.exp ⟨r, t • w r q⟩)
      (velocity (E := E) (fun s : ℝ ↦ g.exp ⟨r, s • w r q⟩) t)
      (velocity (E := E) (fun s : ℝ ↦ g.exp ⟨r, s • w r q⟩) t)) = τ.pastTimeSep V w q r := fun t ht ↦ by
    rw [h.pastTimeSep_eq_sqrt_symm hm hg hrq]
    exact congrArg (fun a ↦ √(-a)) ((h1.val_velocityOn_eq (hg.of_le (by norm_num)) ordConnected_Icc ht
      (left_mem_Icc.2 zero_le_one)).trans (key _ _ h2))
  rw [intervalIntegral.integral_congr (g := fun _ ↦ τ.pastTimeSep V w q r)
    fun t ht ↦ h3 t (by rwa [uIcc_of_le zero_le_one] at ht)]
  simp

/-- **`τ_q(r)` is the greatest length of the causal arcs of `V` from `r` to `q`**, for `r ≪_V q`. -/
theorem isGreatest_length (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) :
    IsGreatest {L : ℝ | ∃ γ : ℝ → M, TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V γ r q ∧
      L = ∫ t in (0 : ℝ)..1, √(-g.val (γ t) (velocity (E := E) γ t) (velocity (E := E) γ t))}
      (τ.pastTimeSep V w q r) := by
  constructor
  · have h1 := h.isArc_of_lt hm hg hrq
    exact ⟨_, ⟨h1.contMDiffOn, h1.mem, fun t ht ↦ (h1.velocity t ht).isFutureCausal, h1.source, h1.target⟩,
      (h.length_geodesic hm hg hrq).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact h.length_le hm hg hγ

/-- **The reversed triangle inequality**: `τ_q(r') + τ_{r'}(r) ≤ τ_q(r)` for `r ≤_V r' ≤_V q`. -/
theorem add_le_pastTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (h1 : τ.causality.le V r r') (h2 : τ.causality.le V r' q) :
    τ.pastTimeSep V w q r' + τ.pastTimeSep V w r' r ≤ τ.pastTimeSep V w q r := by
  by_cases h3 : τ.causality.lt V r r'
  · have h4 := h.isArc_of_lt hm hg h3
    have h5 := h.length_le_sub hm hg (γ := fun t : ℝ ↦ g.exp ⟨r, t • w r r'⟩)
      ⟨h4.contMDiffOn, h4.mem, fun t ht ↦ (h4.velocity t ht).isFutureCausal, h4.source, h4.target⟩ h2
    rw [h.length_geodesic hm hg h3] at h5
    linarith
  · rw [TimeOrientation.pastTimeSep_of_not_lt h3, add_zero]
    exact h.pastTimeSep_anti hm hg h1

/-- The reversed triangle inequality for the future time separation: `τ⁺_q(r') + τ⁺_{r'}(r) ≤ τ⁺_q(r)` for
`q ≤_V r' ≤_V r`. -/
theorem add_le_futureTimeSep (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (h1 : τ.causality.le V q r') (h2 : τ.causality.le V r' r) :
    τ.futureTimeSep V w q r' + τ.futureTimeSep V w r' r ≤ τ.futureTimeSep V w q r :=
  h.add_le_pastTimeSep (τ := τ.reverse) hm hg (TimeOrientation.reverse_le_iff.2 h2)
    (TimeOrientation.reverse_le_iff.2 h1)

end IsConvexNormal

end Metric

end Lorentz
