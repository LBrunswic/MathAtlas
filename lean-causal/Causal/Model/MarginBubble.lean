import Causal.Model.MarginCones
import Causal.Model.TransportContinuous

/-!
# The cones of a continuous metric: causally open, with a causal bubble

An example for the theory with one relation (`Causal.Margin`), to be compared with `ex:bubble` of `lectures/ett`. No paper label is certified.

On the plane of the `(x, u)`, the cones are `dx ≥ 0`, `du ≤ 2√|u| dx`, and strictly for the open ones (`risePair`). They are the cones of
the continuous Lorentzian metric `g = dx du - 2√|u| dx²`, with the time orientation `∂_x - ∂_u`. Light may leave the axis `u = 0` at any
time, along `u = (x - x₀)²`. In `ex:bubble` the same light-like curves are on the other edge of the cones: there `du ≥ |u|^α dx`.

## What is proved

* `risePair_le_iff`: on a product of intervals, `p ≤ q` if and only if `0 ≤ x(q) - x(p)` and
  `w(u(q)) - w(u(p)) ≤ x(q) - x(p)`, where `w(u)` is `√u` for `u ≥ 0` and `-√(-u)` for `u ≤ 0`. So in the coordinates `(x, w(u))`, which
  are continuous and not differentiable, the relation is given by a constant cone (`risePair_isConstantCone`).
* **`risePair_facts`**: matching cones, tarentin, **causally open**, in the classical case, without push-up and **not causally plain**.
* `risePair_bubble`: for `x > 0` and `0 < u < x²`, `(x, u)` is after the origin with a margin, `0 ≺ (x, u)`, and not `0 ≪ (x, u)`.
* `mem_timelike_iff_form`, `mem_causal_iff_form`: the cones are those of the bilinear form of `g` (`def:metric`).

So, for the cones of a continuous metric, « causally open » does **not** imply « plain ». The converse is true: plain implies causally open
(`ConePair.causallyPlain_iff_causallyOpen_and_margin`). What is equivalent to plain is « causally open, and `≪ = ≺` ». For `≤` alone, this spacetime
is as good as Minkowski space: `(≤, ≺)` is a causality with the push-up property (`Causality.chronology`). The fault is in `≪`, which is too small.

## Hypothesis checklist

| the notes | here |
|---|---|
| `g` a continuous Lorentzian metric with a time orientation (`def:metric`) | `form`, `orient`: the bilinear form `½(dx du' + du dx') - 2√|u| dx dx'` and the vector `(1, -1)`; its cones are the cones of `risePair` |
| `g` of signature `(-, +)` | ⚠ not stated in Lean: the determinant is `-1/4` |

## SCOPE (disclosed)

* The package has no metrics. That the cones are those of a metric is given by the two lemmas on the bilinear form.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Causal.MarginBubble

open Causal.TransportContinuous (signSq hasDerivAt_signSq)

/-! ## 1. The square root with a sign -/

/-- `√u` for `u ≥ 0`, and `-√(-u)` for `u ≤ 0`. -/
def root (u : ℝ) : ℝ := √u - √(-u)

theorem continuous_root : Continuous root := by unfold root; fun_prop

theorem root_of_nonneg {u : ℝ} (h : 0 ≤ u) : root u = √u := by
  rw [root, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h), sub_zero]

theorem root_of_nonpos {u : ℝ} (h : u ≤ 0) : root u = -√(-u) := by
  rw [root, Real.sqrt_eq_zero_of_nonpos h, zero_sub]

theorem signSq_root (u : ℝ) : signSq (root u) = u := by
  rcases le_total 0 u with h | h
  · rw [root_of_nonneg h, signSq, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt h]
  · rw [root_of_nonpos h, signSq, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, Real.mul_self_sqrt (by linarith), neg_neg]

theorem root_signSq (w : ℝ) : root (signSq w) = w := by
  rcases le_total 0 w with h | h
  · rw [signSq, abs_of_nonneg h, root_of_nonneg (mul_nonneg h h), Real.sqrt_mul_self h]
  · rw [signSq, abs_of_nonpos h, root_of_nonpos (by nlinarith), show -(w * -w) = (-w) * (-w) by ring,
      Real.sqrt_mul_self (by linarith), neg_neg]

theorem continuous_signSq : Continuous signSq := by unfold signSq; fun_prop

theorem strictMono_root : StrictMono root := by
  have h : Monotone root := fun u v h => sub_le_sub (Real.sqrt_le_sqrt h) (Real.sqrt_le_sqrt (neg_le_neg h))
  exact h.strictMono_of_injective (Function.LeftInverse.injective signSq_root)

theorem monotone_signSq : Monotone signSq := fun a b h => by
  by_contra hcon
  have := strictMono_root (not_le.1 hcon)
  rw [root_signSq, root_signSq] at this
  linarith

/-- The coordinates `(x, w(u))`. -/
def coord : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr
  { toFun := root, invFun := signSq, left_inv := signSq_root, right_inv := root_signSq, continuous_toFun := continuous_root,
    continuous_invFun := continuous_signSq }

@[simp] theorem coord_apply (p : ℝ × ℝ) : coord p = (p.1, root p.2) := rfl

/-! ## 2. The cones -/

theorem continuous_speed : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ 2 * √|(p.1 : ℝ × ℝ).2| := by
  have := (continuous_snd.comp (continuous_fst_tangent (V := ℝ × ℝ)))
  exact continuous_const.mul (Real.continuous_sqrt.comp this.abs)

/-- **The cones `dx ≥ 0`, `du ≤ 2√|u| dx`**, with strict inequalities for the open ones. -/
def risePair : ConePair (ℝ × ℝ) (ℝ × ℝ) where
  timelike :=
    { carrier := {p | 0 < (p.2 : ℝ × ℝ).1 ∧ (p.2 : ℝ × ℝ).2 < 2 * √|(p.1 : ℝ × ℝ).2| * (p.2 : ℝ × ℝ).1}
      isCone := fun x ↦
        ⟨fun k v hk hv ↦ by
          obtain ⟨h1, h2⟩ := hv
          have h2' := mul_lt_mul_of_pos_left h2 hk
          refine ⟨mul_pos hk h1, ?_⟩
          change k * (v : ℝ × ℝ).2 < _ * (k * (v : ℝ × ℝ).1); linarith,
        fun v w hv hw ↦ by
          obtain ⟨h1, h2⟩ := hv
          obtain ⟨k1, k2⟩ := hw
          refine ⟨add_pos (α := ℝ) h1 k1, ?_⟩
          change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 < _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith⟩
      isOpen := by
        have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
        exact (isOpen_lt continuous_const c1.fst).inter (isOpen_lt c1.snd (continuous_speed.mul c1.fst)) }
  causal :=
    { carrier := {p | (p.2 : ℝ × ℝ) ≠ 0 ∧ 0 ≤ (p.2 : ℝ × ℝ).1 ∧ (p.2 : ℝ × ℝ).2 ≤ 2 * √|(p.1 : ℝ × ℝ).2| * (p.2 : ℝ × ℝ).1}
      isCone := fun x ↦
        ⟨fun k v hk hv ↦ by
          obtain ⟨h0, h1, h2⟩ := hv
          have h2' := mul_le_mul_of_nonneg_left h2 hk.le
          refine ⟨smul_ne_zero (M := ℝ × ℝ) hk.ne' h0, mul_nonneg hk.le h1, ?_⟩
          change k * (v : ℝ × ℝ).2 ≤ _ * (k * (v : ℝ × ℝ).1); linarith,
        fun v w hv hw ↦ by
          obtain ⟨h0, h1, h2⟩ := hv
          obtain ⟨k0, k1, k2⟩ := hw
          refine ⟨fun h => h0 ?_, add_nonneg (α := ℝ) h1 k1, ?_⟩
          · have e1 : (v : ℝ × ℝ).1 + (w : ℝ × ℝ).1 = 0 := congrArg Prod.fst h
            have e2 : (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 = 0 := congrArg Prod.snd h
            have e3 : (v : ℝ × ℝ).1 = 0 := by linarith
            have e4 : (w : ℝ × ℝ).1 = 0 := by linarith
            rw [e3, mul_zero] at h2
            rw [e4, mul_zero] at k2
            exact Prod.ext e3 (show (v : ℝ × ℝ).2 = 0 by linarith)
          · change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 ≤ _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith⟩
      full_or_regular := fun x ↦ Or.inr ⟨(2 * √|(x : ℝ × ℝ).2| + 1) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ,
        fun v hv ↦ by
          obtain ⟨h0, h1, h2⟩ := hv
          change 0 < (2 * √|(x : ℝ × ℝ).2| + 1) * (v : ℝ × ℝ).1 - (v : ℝ × ℝ).2
          rcases h1.eq_or_lt with h | h
          · rw [← h, mul_zero] at h2 ⊢
            have : (v : ℝ × ℝ).2 ≠ 0 := fun h3 => h0 (Prod.ext h.symm h3)
            have := lt_of_le_of_ne h2 this
            linarith
          · linarith⟩
      isClosed := by
        have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := continuous_snd_tangent
        have hcl : IsClosed {p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) | 0 ≤ (p.2 : ℝ × ℝ).1 ∧
            (p.2 : ℝ × ℝ).2 ≤ 2 * √|(p.1 : ℝ × ℝ).2| * (p.2 : ℝ × ℝ).1} :=
          (isClosed_le continuous_const c1.fst).inter (isClosed_le c1.snd (continuous_speed.mul c1.fst))
        convert hcl using 1
        ext ⟨x, v⟩
        constructor
        · rintro (⟨-, h⟩ | h)
          · exact h
          · obtain rfl : v = 0 := h
            exact ⟨le_rfl, (mul_zero _).ge⟩
        · intro h
          by_cases h0 : v = 0
          · exact Or.inr h0
          · exact Or.inl ⟨h0, h⟩ }
  subset := fun _ h ↦ ⟨fun h0 => (ne_of_gt h.1) (congrArg Prod.fst h0), h.1.le, h.2.le⟩

/-- The vectors of the closed cones, with `0`. -/
theorem mem_withZero_iff {z v : ℝ × ℝ} : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ risePair.causal.withZero ↔
    0 ≤ v.1 ∧ v.2 ≤ 2 * √|z.2| * v.1 := by
  constructor
  · rintro (⟨-, h⟩ | h)
    · exact h
    · obtain rfl : v = 0 := h
      exact ⟨le_rfl, (mul_zero _).ge⟩
  · intro h
    by_cases h0 : v = 0
    · exact Or.inr h0
    · exact Or.inl ⟨h0, h⟩

theorem risePair_isMatched : risePair.IsMatched := fun x ↦ by
  have hs : 0 ≤ 2 * √|(x : ℝ × ℝ).2| := by positivity
  refine ⟨⟨((1 : ℝ), (-1 : ℝ)), one_pos, show (-1 : ℝ) < 2 * √|(x : ℝ × ℝ).2| * 1 by linarith⟩, fun v hv w hw ↦ ?_⟩
  obtain ⟨-, h1, h2⟩ := hv
  obtain ⟨k1, k2⟩ := hw
  refine ⟨add_pos_of_nonneg_of_pos (α := ℝ) h1 k1, ?_⟩
  change (v : ℝ × ℝ).2 + (w : ℝ × ℝ).2 < _ * ((v : ℝ × ℝ).1 + (w : ℝ × ℝ).1); linarith

/-! ### The metric -/

/-- The bilinear form of `g = dx du - 2√|u| dx²` at the point `z = (x, u)`. -/
def form (z v w : ℝ × ℝ) : ℝ := (v.1 * w.2 + v.2 * w.1) / 2 - 2 * √|z.2| * (v.1 * w.1)

/-- The time orientation `∂_x - ∂_u`. -/
def orient : ℝ × ℝ := (1, -1)

/-- The open cones are `g(v, v) < 0`, `g(X, v) < 0`. -/
theorem mem_timelike_iff_form {z v : ℝ × ℝ} : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ risePair.timelike.carrier ↔
    form z v v < 0 ∧ form z orient v < 0 := by
  have hs : 0 ≤ √|z.2| := Real.sqrt_nonneg _
  change 0 < v.1 ∧ v.2 < 2 * √|z.2| * v.1 ↔ _
  simp only [form, orient]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · nlinarith
    · nlinarith [mul_nonneg hs h1.le]
  · rintro ⟨h1, h2⟩
    have h3 : v.1 * (v.2 - 2 * √|z.2| * v.1) < 0 := by nlinarith
    rcases mul_neg_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact ⟨h4, by linarith⟩
    · nlinarith [mul_nonneg hs (neg_nonneg.2 h4.le)]

/-- The closed cones are `v ≠ 0`, `g(v, v) ≤ 0`, `g(X, v) < 0`. -/
theorem mem_causal_iff_form {z v : ℝ × ℝ} : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ risePair.causal.carrier ↔
    v ≠ 0 ∧ form z v v ≤ 0 ∧ form z orient v < 0 := by
  have hs : 0 ≤ √|z.2| := Real.sqrt_nonneg _
  change v ≠ 0 ∧ 0 ≤ v.1 ∧ v.2 ≤ 2 * √|z.2| * v.1 ↔ _
  refine and_congr_right fun h0 => ?_
  simp only [form, orient]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by nlinarith, ?_⟩
    rcases h1.eq_or_lt with h | h
    · rw [← h] at h2 ⊢
      have := lt_of_le_of_ne (by simpa using h2) fun h3 : v.2 = 0 => h0 (Prod.ext h.symm h3)
      simpa using by linarith
    · nlinarith [mul_nonneg hs h.le]
  · rintro ⟨h1, h2⟩
    have h3 : v.1 * (v.2 - 2 * √|z.2| * v.1) ≤ 0 := by nlinarith
    have h4 : 0 ≤ v.1 := by
      by_contra h4
      rw [not_le] at h4
      have h5 : 0 ≤ v.2 - 2 * √|z.2| * v.1 := by
        by_contra h5
        nlinarith [mul_pos_of_neg_of_neg h4 (not_le.1 h5)]
      nlinarith [mul_nonneg hs (neg_nonneg.2 h4.le)]
    refine ⟨h4, ?_⟩
    rcases h4.eq_or_lt with h | h
    · rw [← h] at h2 ⊢
      simp only [mul_zero] at h2 ⊢
      linarith
    · by_contra h5
      nlinarith [mul_pos h (sub_pos.2 (not_le.1 h5))]

/-! ## 3. The relation -/

section Curves

variable {U : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} {a b : ℝ}

/-- Away from the axis, `x - w(u)` does not decrease. -/
private theorem sub_root_le_of_ne (h : IsLipCurve risePair.causal.withZero U γ a b) (hne : ∀ t ∈ Icc a b, (γ t).2 ≠ 0) :
    root (γ b).2 - root (γ a).2 ≤ (γ b).1 - (γ a).1 := by
  have hd : ∀ u : ℝ, u ≠ 0 → HasDerivAt root (1 / (2 * √|u|)) u := fun u hu => by
    rcases hu.lt_or_gt with hu | hu
    · have h1 : HasDerivAt (fun u => -√(-u)) (1 / (2 * √|u|)) u := by
        rw [abs_of_neg hu]
        exact (((Real.hasDerivAt_sqrt (x := -u) (by linarith)).comp u (hasDerivAt_neg u)).neg).congr_deriv (by ring)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hu] with s hs using root_of_nonpos (le_of_lt hs)
    · have h1 : HasDerivAt (fun u => √u) (1 / (2 * √|u|)) u := by rw [abs_of_pos hu]; exact Real.hasDerivAt_sqrt hu.ne'
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with s hs using root_of_nonneg (le_of_lt hs)
  have hcd : ∀ u : ℝ, u ≠ 0 → ContDiffAt ℝ 1 root u := fun u hu => by
    rcases hu.lt_or_gt with hu | hu
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun u => -√(-u)) ((contDiffAt_id.neg.sqrt (neg_ne_zero.2 hu.ne)).neg) ?_
      filter_upwards [Iio_mem_nhds hu] with s hs using root_of_nonpos (le_of_lt hs)
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun u => √u) (contDiffAt_id.sqrt hu.ne') ?_
      filter_upwards [Ioi_mem_nhds hu] with s hs using root_of_nonneg (le_of_lt hs)
  have hm : MonotoneOn (fun t ↦ (γ t).1 - root (γ t).2) (Icc a b) := by
    refine h.monotoneOn_comp (φ := fun z ↦ z.1 - root z.2)
      (fun t ht ↦ contDiffAt_fst.sub ((hcd _ (hne t ht)).comp (γ t) contDiffAt_snd)) fun t ht v hv ↦ ?_
    have hn := hne t (Ioo_subset_Icc_self ht)
    have hF : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - root z.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - (1 / (2 * √|(γ t).2|)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (γ t) :=
      hasFDerivAt_fst.sub ((hd _ hn).comp_hasFDerivAt (γ t) hasFDerivAt_snd)
    rw [hF.fderiv]
    change 0 ≤ v.1 - 1 / (2 * √|(γ t).2|) * v.2
    obtain ⟨-, h2⟩ := mem_withZero_iff.1 hv
    have hr : 0 < √|(γ t).2| := Real.sqrt_pos.2 (abs_pos.2 hn)
    rw [one_div, ← div_eq_inv_mul, sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have := hm ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h.le
  simp only at this
  linarith

/-- `x` does not decrease. -/
theorem fst_le (h : IsLipCurve risePair.causal.withZero U γ a b) : (γ a).1 ≤ (γ b).1 :=
  (h.monotoneOn_comp (φ := Prod.fst) (fun t _ ↦ contDiffAt_fst) fun t _ v hv ↦ by
    rw [fderiv_fst]; exact (mem_withZero_iff.1 hv).1) ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h.le

/-- **`x - w(u)` does not decrease along a causal curve**, also through the axis. -/
theorem sub_root_le (h : IsLipCurve risePair.causal.withZero U γ a b) : root (γ b).2 - root (γ a).2 ≤ (γ b).1 - (γ a).1 := by
  have hab := h.le
  by_cases hz : ∃ t ∈ Icc a b, (γ t).2 = 0
  · have hc : ContinuousOn (fun t => (γ t).2) (Icc a b) := continuous_snd.comp_continuousOn h.continuousOn
    have hD : ContinuousOn (fun t => (γ t).1 - root (γ t).2) (Icc a b) :=
      (continuous_fst.comp_continuousOn h.continuousOn).sub (continuous_root.comp_continuousOn hc)
    have hK : IsCompact (Icc a b ∩ (fun t => (γ t).2) ⁻¹' {0}) :=
      isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have hne : (Icc a b ∩ (fun t => (γ t).2) ⁻¹' {0}).Nonempty := by obtain ⟨t, ht, h0⟩ := hz; exact ⟨t, ht, h0⟩
    obtain ⟨s₁, ⟨hs, hs0⟩, hsl⟩ := hK.exists_isLeast hne
    obtain ⟨t₁, ⟨ht, ht0⟩, htg⟩ := hK.exists_isGreatest hne
    have hs0 : (γ s₁).2 = 0 := hs0
    have ht0 : (γ t₁).2 = 0 := ht0
    have h1 : (γ a).1 - root (γ a).2 ≤ (γ s₁).1 - root (γ s₁).2 := by
      rcases hs.1.eq_or_lt with e | hlt
      · rw [← e]
      · haveI : (𝓝[Ico a s₁] s₁).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
        refine ge_of_tendsto ((hD s₁ hs).mono (fun r hr => ⟨hr.1, hr.2.le.trans hs.2⟩ : Ico a s₁ ⊆ Icc a b)) ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have := sub_root_le_of_ne (h.subarc le_rfl hr.1 (hr.2.le.trans hs.2) fun t ht => h.mem t ⟨ht.1, ht.2.trans (hr.2.le.trans hs.2)⟩)
          fun t ht h0 => absurd (hsl ⟨⟨ht.1, ht.2.trans (hr.2.le.trans hs.2)⟩, h0⟩) (not_le.2 (ht.2.trans_lt hr.2))
        linarith
    have h2 : (γ s₁).1 ≤ (γ t₁).1 := by
      have hst : s₁ ≤ t₁ := hsl ⟨ht, ht0⟩
      exact fst_le (h.subarc hs.1 hst ht.2 fun t k => h.mem t ⟨hs.1.trans k.1, k.2.trans ht.2⟩)
    have h3 : (γ t₁).1 - root (γ t₁).2 ≤ (γ b).1 - root (γ b).2 := by
      rcases ht.2.eq_or_lt with e | hlt
      · rw [e]
      · haveI : (𝓝[Ioc t₁ b] t₁).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
        refine le_of_tendsto ((hD t₁ ht).mono (fun r hr => ⟨ht.1.trans hr.1.le, hr.2⟩ : Ioc t₁ b ⊆ Icc a b)) ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have := sub_root_le_of_ne (h.subarc (ht.1.trans hr.1.le) hr.2 le_rfl fun t k => h.mem t ⟨(ht.1.trans hr.1.le).trans k.1, k.2⟩)
          fun t k h0 => absurd (htg ⟨⟨(ht.1.trans hr.1.le).trans k.1, k.2⟩, h0⟩) (not_le.2 (hr.1.trans_le k.1))
        linarith
    rw [hs0] at h1
    rw [ht0] at h3
    linarith
  · push Not at hz
    exact sub_root_le_of_ne h hz

end Curves

/-- The cone of the relation in the coordinates `(x, w(u))`: `0 ≤ dx`, `dw ≤ dx`. -/
def riseCone : Set (ℝ × ℝ) := {v | 0 ≤ v.1 ∧ v.2 ≤ v.1}

/-- **On a product of intervals, `p ≤ q` is `0 ≤ dx`, `dw ≤ dx`.** -/
theorem risePair_le_iff {O : Opens (ℝ × ℝ)} {I J : Set ℝ} (hO : (O : Set (ℝ × ℝ)) = I ×ˢ J) (hI : I.OrdConnected) (hJ : J.OrdConnected)
    {p q : ℝ × ℝ} : risePair.causality.le O p q ↔ p ∈ O ∧ q ∈ O ∧ coord q - coord p ∈ riseCone := by
  constructor
  · intro h
    refine ⟨risePair.causality.le_mem_left h, risePair.causality.le_mem_right h, ?_⟩
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    exact ⟨sub_nonneg.2 (fst_le hγ), sub_root_le hγ⟩
  · rintro ⟨hp, hq, h1, h2⟩
    have h1 : p.1 ≤ q.1 := sub_nonneg.1 h1
    have h2 : root q.2 - root p.2 ≤ q.1 - p.1 := h2
    have mem : ∀ z : ℝ × ℝ, z ∈ O ↔ z.1 ∈ I ∧ z.2 ∈ J := fun z => by
      rw [← SetLike.mem_coe, hO, mem_prod]
    obtain ⟨p1, p2⟩ := (mem p).1 hp
    obtain ⟨q1, q2⟩ := (mem q).1 hq
    -- a segment along which only one coordinate moves
    have horiz : ∀ x y u : ℝ, x ∈ I → y ∈ I → u ∈ J → x ≤ y → risePair.causality.le O (x, u) (y, u) := fun x y u hx hy hu hxy => by
      have hconv : Convex ℝ ({z | z.1 ∈ I ∧ z.2 = u} : Set (ℝ × ℝ)) := by
        have : ({z | z.1 ∈ I ∧ z.2 = u} : Set (ℝ × ℝ)) = I ×ˢ {u} := by ext z; simp
        rw [this]; exact hI.convex.prod (convex_singleton u)
      refine ⟨_, 0, 1, ((isTimeArc_segment (U := {z | z.1 ∈ I ∧ z.2 = u}) (x := (x, u)) (y := (y, u)) (fun z => ?_) hconv ⟨hx, rfl⟩
        ⟨hy, rfl⟩).isLipCurve).mono Subset.rfl fun z hz => (mem z).2 ⟨hz.1, hz.2 ▸ hu⟩, by simp, by simp⟩
      refine mem_withZero_iff.2 ⟨by simpa using hxy, ?_⟩
      have := mul_nonneg (by positivity : 0 ≤ 2 * √|z.2|) (sub_nonneg.2 hxy)
      simpa using this
    rcases le_total (root q.2) (root p.2) with hle | hle
    · -- down, then along `x`
      have hqp : q.2 ≤ p.2 := strictMono_root.le_iff_le.1 hle
      refine risePair.causality.le_trans (y := (p.1, q.2)) ?_ (horiz _ _ _ p1 q1 q2 h1)
      have hconv : Convex ℝ ({z | z.1 = p.1 ∧ z.2 ∈ J} : Set (ℝ × ℝ)) := by
        have : ({z | z.1 = p.1 ∧ z.2 ∈ J} : Set (ℝ × ℝ)) = {p.1} ×ˢ J := by ext z; simp
        rw [this]; exact (convex_singleton _).prod hJ.convex
      refine ⟨_, 0, 1, ((isTimeArc_segment (U := {z | z.1 = p.1 ∧ z.2 ∈ J}) (x := p) (y := (p.1, q.2)) (fun z => ?_) hconv ⟨rfl, p2⟩
        ⟨rfl, q2⟩).isLipCurve).mono Subset.rfl fun z hz => (mem z).2 ⟨hz.1 ▸ p1, hz.2⟩, by simp, by simp⟩
      exact mem_withZero_iff.2 ⟨by simp, by simpa using hqp⟩
    · -- along `x`, then along a light-like curve
      set d := root q.2 - root p.2 with hd
      have hd0 : 0 ≤ d := sub_nonneg.2 hle
      have hx : q.1 - d ∈ Icc p.1 q.1 := ⟨by linarith, by linarith⟩
      refine risePair.causality.le_trans (horiz _ (q.1 - d) _ p1 (hI.out p1 q1 hx) p2 hx.1) ?_
      rcases hd0.eq_or_lt with h0 | h0
      · have hpq : p.2 = q.2 := strictMono_root.injective (by linarith)
        rw [← h0, sub_zero, hpq]
        exact risePair.causality.le_refl hq
      refine ⟨fun t => (t, signSq (t - (q.1 - root q.2))), q.1 - d, q.1, (isTimeArc_of_hasDerivAt
        (γ' := fun t => (1, 2 * √|signSq (t - (q.1 - root q.2))|)) (by linarith)
        (fun t => (hasDerivAt_id t).prodMk (hasDerivAt_signSq _ t)) ?_ ?_ fun t _ => ?_).isLipCurve, ?_, ?_⟩
      · exact continuous_const.prodMk (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_signSq.comp (by fun_prop : Continuous fun t : ℝ => t - (q.1 - root q.2))).abs))
      · intro t ht
        refine (mem _).2 ⟨hI.out (hI.out p1 q1 hx) q1 ht, hJ.out p2 q2 ⟨?_, ?_⟩⟩
        · rw [← signSq_root p.2]; exact monotone_signSq (by linarith [ht.1])
        · rw [← signSq_root q.2]
          refine monotone_signSq ?_
          rw [signSq_root]; linarith [ht.2]
      · exact mem_withZero_iff.2 ⟨zero_le_one, by simp⟩
      · refine Prod.ext rfl ?_
        change signSq (q.1 - d - (q.1 - root q.2)) = p.2
        rw [show q.1 - d - (q.1 - root q.2) = root p.2 by rw [hd]; ring, signSq_root]
      · refine Prod.ext rfl ?_
        change signSq (q.1 - (q.1 - root q.2)) = q.2
        rw [sub_sub_cancel, signSq_root]

theorem riseCone_isCone : IsCone riseCone where
  smul _ _ hk hv := ⟨mul_nonneg hk.le hv.1, mul_le_mul_of_nonneg_left hv.2 hk.le⟩
  add _ _ hv hw := ⟨add_nonneg hv.1 hw.1, add_le_add hv.2 hw.2⟩

/-- **The relation is given by a constant cone, in coordinates which are only continuous.** -/
theorem risePair_isConstantCone : IsConstantCone risePair.causality coord riseCone := by
  intro W x hx
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 W.isOpen x hx
  refine ⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, hb, Metric.mem_ball_self hε, fun a b =>
    risePair_le_iff (I := Metric.ball x.1 ε) (J := Metric.ball x.2 ε) (ball_prod_same x.1 x.2 ε).symm ?_ ?_⟩
  · rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  · rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo

theorem mem_interior_riseCone {v : ℝ × ℝ} (h1 : 0 < v.1) (h2 : v.2 < v.1) : v ∈ interior riseCone :=
  interior_maximal (t := {v : ℝ × ℝ | 0 < v.1 ∧ v.2 < v.1}) (fun w h => show 0 ≤ w.1 ∧ w.2 ≤ w.1 from ⟨h.1.le, h.2.le⟩)
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_fst)) ⟨h1, h2⟩

/-! ## 4. The bubble -/

/-- **`≪` does not leave `u ≤ 0`**: a time-like arc crosses the axis downwards. -/
theorem snd_nonpos_of_lt {U : Opens (ℝ × ℝ)} {p q : ℝ × ℝ} (h : risePair.causality.lt U p q) (hp : p.2 ≤ 0) : q.2 ≤ 0 := by
  have step : ∀ p q : ℝ × ℝ, TimeStep risePair.timelike.carrier (U : Set (ℝ × ℝ)) p q → p.2 ≤ 0 → q.2 ≤ 0 := by
    rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩ ha
    by_contra hb
    rw [not_le] at hb
    have hc : ContinuousOn (fun t => (γ t).2) (Icc a b) := continuous_snd.comp_continuousOn hγ.continuousOn
    have hK : IsCompact (Icc a b ∩ (fun t => (γ t).2) ⁻¹' Iic 0) :=
      isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨t₀, ⟨ht, ht0⟩, htg⟩ := hK.exists_isGreatest ⟨a, ⟨le_rfl, hγ.lt.le⟩, ha⟩
    have ht0 : (γ t₀).2 ≤ 0 := ht0
    have htb : t₀ < b := lt_of_le_of_ne ht.2 fun e => absurd ht0 (not_le.2 (e ▸ hb))
    -- the derivative at `t₀`
    have hd := (mdifferentiableAt_iff_differentiableAt.1 ((hγ.contMDiffAt t₀ ht).mdifferentiableAt one_ne_zero)).hasDerivAt
    have hv := hγ.vel_mem t₀ ht
    rw [vel_eq_of_hasDerivAt hd] at hv
    obtain ⟨hv1, hv2⟩ : 0 < (deriv γ t₀).1 ∧ (deriv γ t₀).2 < 2 * √|(γ t₀).2| * (deriv γ t₀).1 := hv
    have hd2 : HasDerivAt (fun t => (γ t).2) (deriv γ t₀).2 t₀ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hd
    have hpos : ∀ᶠ t in 𝓝[>] t₀, 0 < (γ t).2 := by
      filter_upwards [Ioc_mem_nhdsGT htb] with t k
      by_contra hcon
      exact absurd (htg ⟨⟨ht.1.trans k.1.le, k.2⟩, not_lt.1 hcon⟩) (not_le.2 k.1)
    have h0 : (γ t₀).2 = 0 := by
      refine le_antisymm ht0 ?_
      exact ge_of_tendsto (hd2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hpos.mono fun _ h => h.le)
    rw [h0, abs_zero, Real.sqrt_zero, mul_zero, zero_mul] at hv2
    have hneg : ∀ᶠ t in 𝓝[>] t₀, slope (fun t => (γ t).2) t₀ t < 0 :=
      ((hasDerivAt_iff_tendsto_slope.1 hd2).mono_left (nhdsWithin_mono _ fun t (ht : t₀ < t) => ht.ne')).eventually
        (gt_mem_nhds hv2)
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hpos.and hneg).and self_mem_nhdsWithin).exists
    have h3 : t₀ < t := h3
    rw [slope_def_field, h0, sub_zero] at h2
    exact absurd (div_pos h1 (sub_pos.2 h3)) (not_lt.2 h2.le)
  have h' : TransGen (TimeStep risePair.timelike.carrier (U : Set (ℝ × ℝ))) p q := h
  clear h
  induction h' with
  | single h => exact step _ _ h hp
  | tail _ h ih => exact step _ _ h ih

/-- **The bubble of the origin**: for `x > 0` and `0 < u < x²`, `0 ≺ (x, u)`, and not `0 ≪ (x, u)`. -/
theorem risePair_bubble {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (hux : u < x ^ 2) :
    risePair.causality.Margin ⊤ 0 (x, u) ∧ ¬ risePair.causality.lt ⊤ 0 (x, u) := by
  refine ⟨(IsConstantCone.margin_iff (e := coord) (fun a b => risePair_le_iff (I := univ) (J := univ) (by simp) ordConnected_univ
    ordConnected_univ)).2 ⟨trivial, trivial, mem_interior_riseCone (by simpa using hx) ?_⟩, fun h => ?_⟩
  · have : √u < x := (Real.sqrt_lt' hx).2 hux
    rw [← root_of_nonneg hu.le] at this
    simpa [root_of_nonneg le_rfl] using this
  · exact absurd (snd_nonpos_of_lt h le_rfl) (not_le.2 hu)

/-- **The cones of a continuous metric, causally open and not plain.** Matching cones; tarentin; causally open; in the classical case; and
neither push-up, nor plain, nor `≪ = ≺`. -/
theorem risePair_facts : risePair.IsMatched ∧ risePair.causality.Tarentin ∧ risePair.causality.CausallyOpen ∧
    risePair.causality.InteriorNeighbours ∧ ¬ risePair.causality.PushUp ∧ ¬ risePair.causality.CausallyPlain ∧
      ¬ ∀ U x y, risePair.causality.lt U x y ↔ risePair.causality.Margin U x y := by
  have hne := risePair_isMatched.nonempty
  have h := ConePair.tarentin_and_interiorNeighbours hne
  have hn : ¬ ∀ U x y, risePair.causality.lt U x y ↔ risePair.causality.Margin U x y := fun h => by
    obtain ⟨h1, h2⟩ := risePair_bubble (x := 1) (u := 1 / 4) one_pos (by norm_num) (by norm_num)
    exact h2 ((h _ _ _).2 h1)
  exact ⟨risePair_isMatched, h.1, risePair_isConstantCone.causallyOpen, h.2,
    fun hP => hn ((ConePair.pushUp_iff_causallyOpen_and_margin hne).1 hP).2,
    fun hP => hn ((ConePair.causallyPlain_iff_causallyOpen_and_margin hne).1 hP).2, hn⟩

end Causal.MarginBubble
