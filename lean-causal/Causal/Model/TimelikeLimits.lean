import Causal.Model.ConeFieldConstant
import Causal.Model.TransportContinuous
import Causal.Cone.TimelikeLimits.Dominating

/-!
# The limits of timelike curves in a causal bubble

Target `T-loc-timelike-limits` (`programme/roadmap.toml`); layer 3. **No label is marked.** The theorems are in `Causal.TimelikeLimits`.
Source: `lectures/ett/03-constructions.tex`, `ex:bubble` with `α = 1/2`, after Chruściel–Grant, Example 1.11, and `programme/pde/atlas.toml`, R6 (the text of 2026-12-31, corrected since after this file).

> C_lim may be strictly slower than J: in [CG, Example 1.11] the axis {u = 0} is null, and each time-like curve crosses it at once. There 1_{u>0} is
> a discontinuous solution of the transport along the right null field, and C_lim fails for it.

`rootBubblePair` is the pair of the cones of `-(du + (1 - √|u|) dx)² + dx²` on `ℝ²`, coordinates `(u, x)`: `|x'| ≤ u' + (1 - √|u|) x'`, and `<`. Its cones match
(`rootBubblePair_isMatched`), and no closed cone is full (`rootBubblePair_regular`).

* **`limCausality_strictly_slower`**: `limCausality` is slower than the causality of the pair, and not faster: the axis `u = 0` is a causal curve
  (`axis_le`), and no chain of limits of timelike curves joins two of its points, in any open set (`not_axis_limLe`). The function
  `wave (u, x) = 2√u - 2√(-u) - x` is non-decreasing along these chains (`wave_mono`), and decreases along the axis.
* `right_dominates`: an instance of the theorem: the right null field `(√|u|, 1)`; several integral curves pass through `(0, 0)`.
  But **each map constant along all its integral curves is constant** (`right_isSolution_iff`): the integral curves may leave the axis. So `1_{u>0}` is *not* a
  solution in the sense of `transportAlong` (`not_isSolution_jump`), and it is no counterexample to the theorem, which does not ask the maps to be continuous.
* The jump is a solution when nothing is asked of the curves which meet the axis: `offAxis`, the maps constant along the integral curves of the right null field
  which avoid the axis. It contains `1_{u>0}` (`offAxis_jump`), and also the indicator of the bubble `{0 < u, 2√u < x}` (`offAxis_bubble`).
  **`offAxis_not_dominated`**: neither `limCausality` nor the causality of the closed cones determines it by the past at the solution `0`. So this class does
  not show that the closed cones are needed.
* **`flatOff_separates`**: an equation which the causality of the closed cones dominates, and which `limCausality` does not: `flatOff`, « `∂ₓ v = 0`, and
  `∂ᵤ v = 0` off the axis », read along the lines. `1_{u>0}` is a solution (`flatOff_jump`).
* `minkowski_dominates`, `minkowski_solution`: an instance of the theorem with a discontinuous solution on the
  whole plane which is not constant: `V = (1, 1)` in the plane, and
  `1_{t > x}`.

* `left_dominates`, `leftWave_solution`: the left null field `(2 - √|u|, -1)` of the same cones, with a solution on `{|u| < 1}` which is not constant.
* **A causal bubble does not separate the two causalities by itself**: `half_bubble`, `half_axis`, for the pair `halfBubblePair`, with `√(max(u, 0))` in place of `√|u|`.
  There is the same bubble `{0 < u, 2√u < x}` in the future of `0`, but its points and those of the axis are after `0` for the limits of timelike curves too.

## SCOPE (disclosed)

* **« Strictly slower » is proved for `rootBubblePair` only, and is not a property of all the causal bubbles.** That the two causalities of `halfBubblePair` are
  equal is by hand, not in Lean: a causal curve is first in `{u ≤ 0}`, where the cones are constant, then in `{u > 0}`, where the metric is locally Lipschitz; one
  moves the first part down by `ε` and pushes it, and one approximates the second part after it has left the axis. In Lean: the bubble, and the axis.
* `not_axis_limLe` is for limits of piecewise `C¹` timelike curves. By hand it holds also with locally Lipschitz curves with velocity in the open cones almost
  everywhere: near the axis `u` increases strictly along such a curve, so it meets the axis once, and `w` increases on both sides.

* `offAxis` is defined by curves. That its solutions are the solutions of `∂ₓ v + √|u| ∂ᵤ v = 0` in the sense of distributions is not stated.
* The slowest dominating causality is not discussed.
* The bubble itself, and the failure of push-up, are in `lean-lorentz` (`Lorentz.CausalBubble`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Metric
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

/-! ### Two operations on equations -/

section Equation

variable {M : Type u} {B : Type v} [TopologicalSpace M]

/-- **An equation on the open set `A` only**: `v` is a solution on `U` if its restriction to `U ∩ A` is one. -/
def Equation.over (E : Equation M B) (A : Opens M) : Equation M B where
  Sol U := {v | (fun x : (U ⊓ A : Opens M) ↦ v ⟨x, x.2.1⟩) ∈ E.Sol (U ⊓ A)}
  restrict {U V} h v hv := E.restrict (U := U ⊓ A) (V := V ⊓ A) (inf_le_inf_right A h) hv
  glue := by
    intro U 𝒪 h𝒪 hcov v hv
    refine Equation.glue_family (ι := 𝒪) (fun O ↦ O.1 ⊓ A) (fun O ↦ inf_le_inf_right A (h𝒪 O O.2)) (fun x hx ↦ ?_) fun O ↦ hv O O.2
    obtain ⟨O, hO, hxO⟩ := hcov x hx.1
    exact ⟨⟨O, hO⟩, hxO, hx.2⟩

/-- **The common solutions of two equations.** -/
def Equation.inf (E E' : Equation M B) : Equation M B where
  Sol U := E.Sol U ∩ E'.Sol U
  restrict h _ hv := ⟨E.restrict h hv.1, E'.restrict h hv.2⟩
  glue 𝒪 h𝒪 hcov v hv := ⟨E.glue 𝒪 h𝒪 hcov v fun O hO ↦ (hv O hO).1, E'.glue 𝒪 h𝒪 hcov v fun O hO ↦ (hv O hO).2⟩

end Equation

namespace TimelikeLimits

/-! ### Curves of a normed space -/

section Normed

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set (TangentBundle 𝓘(ℝ, F) F)} {U : Set F} {γ : ℝ → F} {a b : ℝ}

theorem isMIntegralCurveOn_of_hasDerivAt {V : F → F} {I : Set ℝ} (h : ∀ t ∈ I, HasDerivAt γ (V (γ t)) t) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, F)) γ V I := fun t ht ↦ (h t ht).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt

theorem hasDerivWithinAt_of_isMIntegralCurveOn {V : F → F} {I : Set ℝ} (h : IsMIntegralCurveOn (I := 𝓘(ℝ, F)) γ V I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt γ (V (γ t)) I t := by
  have h1 : HasFDerivWithinAt γ (ContinuousLinearMap.toSpanSingleton ℝ (V (γ t))) I t := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (h t ht)
  simpa using h1.hasDerivWithinAt

/-- A linear form which is non-negative on the velocities increases along a Lipschitz curve. -/
theorem form_le_of_isLipCurve {p : F →L[ℝ] ℝ} (hp : ∀ z ∈ U, ∀ v : F, (⟨z, v⟩ : TangentBundle 𝓘(ℝ, F) F) ∈ S → 0 ≤ p v) (h : IsLipCurve S U γ a b) :
    p (γ a) ≤ p (γ b) := by
  refine monotoneOn_of_ae_deriv_nonneg (f := fun t ↦ p (γ t)) (fun t ht ↦ ?_) (h.vel_mem.mono fun t h' ht ↦ ?_) ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h.le
  · exact (h.lip t ht).comp_vec (contMDiffAt_iff_contDiffAt.2 p.contDiff.contDiffAt)
  · obtain ⟨h1, h2⟩ := h' ht
    have h3 := (mdifferentiableAt_iff_differentiableAt.1 h1).hasDerivAt
    have h4 : HasDerivAt (fun t ↦ p (γ t)) (p (deriv γ t)) t := p.hasFDerivAt.comp_hasDerivAt t h3
    rw [h4.deriv]
    rw [vel_eq_of_hasDerivAt h3] at h2
    exact hp _ (h.mem t (Ioo_subset_Icc_self ht)) _ h2

/-- A segment with velocity in the cones is a causal curve. -/
theorem coneLe_segment {q w : F} {ε : ℝ} (hε : 0 < ε) (hU : ∀ t ∈ Icc 0 ε, q + t • w ∈ U)
    (hS : ∀ t ∈ Icc 0 ε, (⟨q + t • w, w⟩ : TangentBundle 𝓘(ℝ, F) F) ∈ S) : ConeLe S U q (q + ε • w) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ q + t • w) w t := fun t ↦ by simpa using ((hasDerivAt_id t).smul_const w).const_add q
  refine ⟨fun t ↦ q + t • w, 0, ε, IsTimeArc.isLipCurve ⟨hε, hU, fun t _ ↦ contMDiffAt_iff_contDiffAt.2 (by fun_prop), fun t ht ↦ ?_⟩, by simp, rfl⟩
  rw [vel_eq_of_hasDerivAt (hd t)]
  exact hS t ht

/-- A function with a positive derivative at `t` is larger just after `t`. -/
theorem eventually_lt_of_hasDerivAt {f : ℝ → ℝ} {D t : ℝ} (h : HasDerivAt f D t) (hD : 0 < D) : ∀ᶠ s in 𝓝[>] t, D / 2 * (s - t) < f s - f t := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono t fun s (hs : t < s) ↦ hs.ne')
  filter_upwards [h1.eventually (Ioi_mem_nhds (half_lt_self hD)), self_mem_nhdsWithin] with s hs hst
  have hst' : 0 < s - t := sub_pos.2 hst
  have hs : D / 2 < slope f t s := hs
  rw [slope_def_field, lt_div_iff₀ hst'] at hs
  exact hs

end Normed

/-! ### The cones -/

/-- The closed cone at `(u, x)`: `|x'| ≤ u' + (1 - √|u|) x'`, the zero vector removed. -/
def closedAt (u : ℝ) : Set (ℝ × ℝ) := {v | v ≠ 0 ∧ |v.2| ≤ v.1 + (1 - √|u|) * v.2}

/-- The open cone at `(u, x)`: `|x'| < u' + (1 - √|u|) x'`. -/
def openAt (u : ℝ) : Set (ℝ × ℝ) := {v | |v.2| < v.1 + (1 - √|u|) * v.2}

theorem closedAt_pos {u : ℝ} {v : ℝ × ℝ} (hv : v ∈ closedAt u) : 0 < v.1 + (1 - √|u|) * v.2 := by
  refine ((abs_nonneg _).trans hv.2).lt_of_ne fun h ↦ hv.1 ?_
  have h1 : v.2 = 0 := abs_eq_zero.1 (le_antisymm (h ▸ hv.2) (abs_nonneg _))
  rw [h1, mul_zero, add_zero] at h
  exact Prod.ext h.symm h1

theorem openAt_subset (u : ℝ) : openAt u ⊆ closedAt u := fun v hv ↦ by
  refine ⟨fun h ↦ ?_, le_of_lt hv⟩
  have h1 : |v.2| < v.1 + (1 - √|u|) * v.2 := hv
  simp [h] at h1

theorem openAt_isCone (u : ℝ) : IsCone (openAt u) := by
  refine ⟨fun k v hk hv ↦ ?_, fun v w hv hw ↦ ?_⟩
  · have h1 : |v.2| < v.1 + (1 - √|u|) * v.2 := hv
    change |k * v.2| < k * v.1 + (1 - √|u|) * (k * v.2)
    rw [abs_mul, abs_of_pos hk]
    nlinarith
  · have h1 : |v.2| < v.1 + (1 - √|u|) * v.2 := hv
    have h2 : |w.2| < w.1 + (1 - √|u|) * w.2 := hw
    change |v.2 + w.2| < (v.1 + w.1) + (1 - √|u|) * (v.2 + w.2)
    linarith [abs_add_le v.2 w.2]

theorem closedAt_isCone (u : ℝ) : IsCone (closedAt u) := by
  refine ⟨fun k v hk hv ↦ ⟨smul_ne_zero hk.ne' hv.1, ?_⟩, fun v w hv hw ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have h1 := hv.2
    change |k * v.2| ≤ k * v.1 + (1 - √|u|) * (k * v.2)
    rw [abs_mul, abs_of_pos hk]
    nlinarith
  · have h1 := closedAt_pos hv
    have h2 := closedAt_pos hw
    have h3 : v.1 + w.1 = 0 := congrArg Prod.fst h
    have h4 : v.2 + w.2 = 0 := congrArg Prod.snd h
    have h5 : v.1 + (1 - √|u|) * v.2 + (w.1 + (1 - √|u|) * w.2) = (v.1 + w.1) + (1 - √|u|) * (v.2 + w.2) := by ring
    rw [h3, h4, mul_zero, add_zero] at h5
    linarith
  · have h1 := hv.2
    have h2 := hw.2
    change |v.2 + w.2| ≤ (v.1 + w.1) + (1 - √|u|) * (v.2 + w.2)
    linarith [abs_add_le v.2 w.2]

theorem closedAt_regular (u : ℝ) : IsRegularCone (closedAt u) :=
  ⟨ContinuousLinearMap.fst ℝ ℝ ℝ + (1 - √|u|) • ContinuousLinearMap.snd ℝ ℝ ℝ, fun _ hv ↦ closedAt_pos hv⟩

theorem add_mem_openAt {u : ℝ} {v w : ℝ × ℝ} (hv : v ∈ closedAt u) (hw : w ∈ openAt u) : v + w ∈ openAt u := by
  have h1 := hv.2
  have h2 : |w.2| < w.1 + (1 - √|u|) * w.2 := hw
  change |v.2 + w.2| < (v.1 + w.1) + (1 - √|u|) * (v.2 + w.2)
  linarith [abs_add_le v.2 w.2]

private theorem continuous_base_vec : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ ((p.1, p.2) : (ℝ × ℝ) × (ℝ × ℝ)) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).continuous

/-- The cones of `-(du + (1 - √|g(u)|) dx)² + dx²` on `ℝ²`, coordinates `(u, x)`, for a continuous `g`; the future is the side of `∂ᵤ`. -/
def tiltPair (g : ℝ → ℝ) (hg : Continuous g) : ConePair (ℝ × ℝ) (ℝ × ℝ) where
  timelike :=
    { carrier := {p | (p.2 : ℝ × ℝ) ∈ openAt (g p.1.1)}
      isCone := fun z ↦ openAt_isCone (g z.1)
      isOpen := by
        have h : IsOpen {q : (ℝ × ℝ) × (ℝ × ℝ) | |q.2.2| < q.2.1 + (1 - √|g q.1.1|) * q.2.2} := isOpen_lt (by fun_prop) (by fun_prop)
        exact h.preimage continuous_base_vec }
  causal :=
    { carrier := {p | (p.2 : ℝ × ℝ) ∈ closedAt (g p.1.1)}
      isCone := fun z ↦ closedAt_isCone (g z.1)
      full_or_regular := fun z ↦ Or.inr (closedAt_regular (g z.1))
      isClosed := by
        have h : IsClosed {q : (ℝ × ℝ) × (ℝ × ℝ) | |q.2.2| ≤ q.2.1 + (1 - √|g q.1.1|) * q.2.2} := isClosed_le (by fun_prop) (by fun_prop)
        convert h.preimage continuous_base_vec using 1
        ext p
        constructor
        · rintro (hp | hp)
          · exact hp.2
          · have hp' : (p.2 : ℝ × ℝ) = 0 := hp
            rw [mem_preimage, mem_setOf_eq, hp']
            change |(0 : ℝ)| ≤ 0 + (1 - √|g p.1.1|) * 0
            simp
        · intro hp
          by_cases h0 : (p.2 : ℝ × ℝ) = 0
          exacts [Or.inr h0, Or.inl ⟨h0, hp⟩] }
  subset := fun p hp ↦ openAt_subset (g p.1.1) hp

/-- **The cones of `-(du + (1 - √|u|) dx)² + dx²`** on `ℝ²` (`ex:bubble`, `α = 1/2`). It is not `Causal.bubblePair`
(`Causal.Model.ConeFieldLadder`), whose cones are other ones. -/
def rootBubblePair : ConePair (ℝ × ℝ) (ℝ × ℝ) := tiltPair (fun u ↦ u) continuous_id

theorem mem_causal {z v : ℝ × ℝ} : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ rootBubblePair.causal.carrier ↔ v ∈ closedAt z.1 := Iff.rfl

theorem mem_timelike {z v : ℝ × ℝ} : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ rootBubblePair.timelike.carrier ↔ v ∈ openAt z.1 := Iff.rfl

theorem le_of_mem_withZero {z v : ℝ × ℝ} (h : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ rootBubblePair.causal.withZero) :
    |v.2| ≤ v.1 + (1 - √|z.1|) * v.2 := by
  rcases h with h | h
  · exact h.2
  · obtain rfl : v = 0 := h
    simp

/-- No closed cone is full. -/
theorem rootBubblePair_regular (z : ℝ × ℝ) : IsRegularCone (coneAt rootBubblePair.causal.carrier z) := closedAt_regular z.1

theorem up_mem (u : ℝ) : ((1, 0) : ℝ × ℝ) ∈ openAt u := by simp [openAt]

/-- **The cones match**: the open one is not empty, and a causal vector plus a timelike one is timelike. -/
theorem rootBubblePair_isMatched : rootBubblePair.IsMatched := fun z ↦ ⟨⟨(1, 0), up_mem z.1⟩, fun _ hv _ hw ↦ add_mem_openAt hv hw⟩

/-! ### The function which increases along the limits of timelike curves -/

/-- `G(u) = 2√u - 2√(-u)`, the primitive of `1/√|u|`. -/
def prim (u : ℝ) : ℝ := 2 * √u - 2 * √(-u)

theorem continuous_prim : Continuous prim := by unfold prim; fun_prop

theorem prim_of_nonneg {u : ℝ} (h : 0 ≤ u) : prim u = 2 * √u := by simp [prim, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h)]

theorem prim_zero : prim 0 = 0 := by simp [prim]

theorem hasDerivAt_prim {u : ℝ} (hu : u ≠ 0) : HasDerivAt prim (1 / √|u|) u := by
  have h1 := ((Real.hasDerivAt_sqrt hu).const_mul 2).sub (((Real.hasDerivAt_sqrt (neg_ne_zero.2 hu)).comp u (hasDerivAt_neg u)).const_mul 2)
  refine h1.congr_deriv ?_
  rcases hu.lt_or_gt with h | h
  · have h2 : 0 < √(-u) := Real.sqrt_pos.2 (by linarith)
    rw [Real.sqrt_eq_zero_of_nonpos h.le, abs_of_neg h]
    field_simp; simp
  · have h2 : 0 < √u := Real.sqrt_pos.2 h
    rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h.le), abs_of_pos h]
    field_simp; simp

/-- `w(u, x) = G(u) - x`: it is constant along the right null curves off the axis. -/
def wave (z : ℝ × ℝ) : ℝ := prim z.1 - z.2

theorem continuous_wave : Continuous wave := (continuous_prim.comp continuous_fst).sub continuous_snd

/-- **`w` increases just after a point where the velocity is timelike**, on the axis included. -/
theorem wave_step {γ : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ} (h1 : HasDerivAt γ v t) (h2 : v ∈ openAt (γ t).1) :
    ∀ᶠ s in 𝓝[>] t, wave (γ t) ≤ wave (γ s) := by
  set u' := (v).1 with hu'
  set x' := (v).2 with hx'
  have h2' : |x'| < u' + (1 - √|(γ t).1|) * x' := h2
  have hu : HasDerivAt (fun t ↦ (γ t).1) u' t := h1.fst
  have hx : HasDerivAt (fun t ↦ (γ t).2) x' t := h1.snd
  have h3 := le_abs_self x'
  by_cases h0 : (γ t).1 = 0
  · -- at the axis
    rw [h0, abs_zero, Real.sqrt_zero, sub_zero, one_mul] at h2'
    have hu0 : 0 < u' := by linarith
    set L := |x'| + 1 with hL
    have hL0 : 0 < L := by positivity
    have hxL : HasDerivAt (fun t ↦ 2 * L * t - (γ t).2) (2 * L - x') t := by
      simpa using! ((hasDerivAt_id t).const_mul (2 * L)).sub hx
    have h4 := eventually_lt_of_hasDerivAt hxL (by linarith)
    have h5 : ∀ᶠ s in 𝓝[>] t, s < t + 2 * u' / (4 * L ^ 2) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by
      have : 0 < 2 * u' / (4 * L ^ 2) := by positivity
      linarith))
    filter_upwards [eventually_lt_of_hasDerivAt hu hu0, h4, h5, self_mem_nhdsWithin] with s k1 k2 k3 k4
    have k4' : 0 < s - t := sub_pos.2 k4
    rw [h0, sub_zero] at k1
    have k5 : 0 < (γ s).1 := lt_trans (by positivity) k1
    have k6 : (γ s).2 - (γ t).2 ≤ 2 * L * (s - t) := by nlinarith
    have k7 : L * (s - t) ≤ √(γ s).1 := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ k1.le)
      have : (s - t) * (4 * L ^ 2) < 2 * u' := (lt_div_iff₀ (by positivity)).1 (by linarith)
      nlinarith
    rw [wave, wave, h0, prim_zero, prim_of_nonneg k5.le]
    linarith
  · have h4 : 0 < √|(γ t).1| := Real.sqrt_pos.2 (abs_pos.2 h0)
    have hw : HasDerivAt (fun t ↦ wave (γ t)) (1 / √|(γ t).1| * u' - x') t := (HasDerivAt.comp t (hasDerivAt_prim h0) hu).sub hx
    have h5 : 0 < 1 / √|(γ t).1| * u' - x' := by
      have : √|(γ t).1| * x' < u' := by linarith
      rw [one_div, inv_mul_eq_div, sub_pos, lt_div_iff₀ h4]; linarith
    filter_upwards [eventually_lt_of_hasDerivAt hw h5, self_mem_nhdsWithin] with s k1 k2
    have k3 : 0 < s - t := sub_pos.2 k2
    have := mul_pos (half_pos h5) k3
    linarith

/-- `u ≥ 0` goes on just after a point where the velocity is timelike. -/
theorem fst_step {γ : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ} (h1 : HasDerivAt γ v t) (h2 : v ∈ openAt (γ t).1) (h0 : 0 ≤ (γ t).1) :
    ∀ᶠ s in 𝓝[>] t, 0 ≤ (γ s).1 := by
  have hu : HasDerivAt (fun t ↦ (γ t).1) v.1 t := h1.fst
  rcases h0.eq_or_lt with h | h
  · have h2' : |v.2| < v.1 + (1 - √|(γ t).1|) * v.2 := h2
    rw [← h, abs_zero, Real.sqrt_zero, sub_zero, one_mul] at h2'
    have h3 := le_abs_self v.2
    have h4 : 0 < v.1 := by linarith
    filter_upwards [eventually_lt_of_hasDerivAt hu h4, self_mem_nhdsWithin] with s k1 k2
    have := mul_pos (half_pos h4) (sub_pos.2 (show t < s from k2))
    linarith
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))] with s hs using le_of_lt hs

/-- **`w` increases along the timelike arcs**, those which cross the axis included. -/
theorem wave_le_of_isTimeArc {U : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} {a b : ℝ} (h : IsTimeArc rootBubblePair.timelike.carrier U γ a b) :
    wave (γ a) ≤ wave (γ b) := by
  have hder : ∀ t ∈ Icc a b, HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ openAt (γ t).1 := fun t ht ↦ by
    have h1 := (mdifferentiableAt_iff_differentiableAt.1 ((h.contMDiffAt t ht).mdifferentiableAt one_ne_zero)).hasDerivAt
    have h2 := h.vel_mem t ht
    rw [vel_eq_of_hasDerivAt h1] at h2
    exact ⟨h1, h2⟩
  have hc : ContinuousOn (fun t ↦ wave (γ t)) (Icc a b) := continuous_wave.comp_continuousOn fun t ht ↦ (hder t ht).1.continuousAt.continuousWithinAt
  have hev : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, wave (γ t) ≤ wave (γ s) := fun t ht ↦
    wave_step (hder t ⟨ht.1, ht.2.le⟩).1 (hder t ⟨ht.1, ht.2.le⟩).2
  have hsub := IsClosed.Icc_subset_of_forall_exists_gt (a := a) (b := b) (s := {t | wave (γ a) ≤ wave (γ t)}) ?_ (le_refl (wave (γ a))) fun t ht y hy ↦ ?_
  · exact hsub ⟨h.lt.le, le_rfl⟩
  · have h1 := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := wave (γ a)))
    rwa [inter_comm] at h1
  · obtain ⟨s, k1, k2⟩ := ((hev t ht.2).and (Ioc_mem_nhdsGT hy)).exists
    exact ⟨s, le_trans (show wave (γ a) ≤ wave (γ t) from ht.1) k1, k2⟩

theorem wave_le_of_isTimePath {U : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} {a b : ℝ} (h : IsTimePath rootBubblePair.timelike.carrier U γ a b) :
    wave (γ a) ≤ wave (γ b) := by
  induction h with
  | arc h he =>
    rw [he ⟨le_rfl, h.lt.le⟩, he ⟨h.lt.le, le_rfl⟩]
    exact wave_le_of_isTimeArc h
  | trans _ _ h1 h2 => exact h1.trans h2

/-- **`w` does not decrease along the chains of limits of timelike curves.** -/
theorem wave_mono {U : Set (ℝ × ℝ)} {p q : ℝ × ℝ} (h : LimLe rootBubblePair.timelike.carrier U p q) : wave p ≤ wave q := by
  obtain ⟨-, h⟩ := h
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨γ, a, b, h, rfl, rfl⟩ := h
    refine ih.trans ?_
    obtain ⟨c, h1, h2, -⟩ := h.exists_seq
    have hpt : ∀ t ∈ Icc a b, Tendsto (fun n ↦ wave (c n t)) atTop (𝓝 (wave (γ t))) := fun t ht ↦
      (continuous_wave.tendsto _).comp ((h2 t ht).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin ht)))
    exact le_of_tendsto_of_tendsto (hpt a ⟨le_rfl, h.lt.le⟩) (hpt b ⟨h.lt.le, le_rfl⟩) (Eventually.of_forall fun n ↦ wave_le_of_isTimePath (h1 n))

/-! ### Strictly slower -/

theorem right_mem_axis : ((0, 1) : ℝ × ℝ) ∈ closedAt 0 := by simp [closedAt]

/-- **The axis is a causal curve of the closed cones.** -/
theorem axis_le {U : Opens (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b) (hU : ∀ x ∈ Icc a b, ((0, x) : ℝ × ℝ) ∈ U) : rootBubblePair.causality.le U (0, a) (0, b) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact rootBubblePair.causality.le_refl (hU a ⟨le_rfl, le_rfl⟩)
  have h1 : ∀ t : ℝ, ((0, a) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ) = (0, a + t) := fun t ↦ by simp
  have h2 := coneLe_segment (S := rootBubblePair.causal.withZero) (U := (U : Set (ℝ × ℝ))) (q := (0, a)) (w := (0, 1)) (sub_pos.2 hab)
    (fun t ht ↦ by rw [h1]; exact hU _ ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t _ ↦ Or.inl (by
      rw [mem_causal, h1]; exact right_mem_axis)
  rw [h1, add_sub_cancel] at h2
  exact h2

/-- **The axis is not a chain of limits of timelike curves**: no two of its points are related, in any open set. -/
theorem not_axis_limLe {U : Opens (ℝ × ℝ)} {a b : ℝ} (hab : a < b) : ¬ rootBubblePair.limCausality.le U (0, a) (0, b) := fun h ↦ by
  have := wave_mono h
  simp only [wave, prim_zero] at this
  linarith

/-- **In this bubble the causality of the limits of timelike curves is strictly slower than that of the closed cones.** -/
theorem limCausality_strictly_slower :
    Causality.LeNested rootBubblePair.limCausality rootBubblePair.causality ∧ ¬ Causality.LeNested rootBubblePair.causality rootBubblePair.limCausality :=
  ⟨rootBubblePair.limCausality_leNested, fun h ↦ not_axis_limLe (U := ⊤) zero_lt_one (h (axis_le zero_le_one fun _ _ ↦ trivial))⟩

/-- In `{|u| < 1}`, the points before `(0, 0)` for the closed cones have `u ≤ 0` and `u + x ≤ 0`. -/
theorem le_zero_of_le {U : Opens (ℝ × ℝ)} (hU : ∀ z ∈ U, |z.1| < 1) {y : ℝ × ℝ} (h : rootBubblePair.causality.le U y 0) : y.1 ≤ 0 ∧ y.1 + y.2 ≤ 0 := by
  obtain ⟨γ, a, b, hγ, rfl, hb⟩ := h
  have key : ∀ z ∈ U, ∀ v : ℝ × ℝ, (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ rootBubblePair.causal.withZero → 0 ≤ v.1 ∧ 0 ≤ v.1 + v.2 := fun z hz v hv ↦ by
    have h1 := le_of_mem_withZero hv
    have h2 : √|z.1| ≤ 1 := Real.sqrt_le_one.2 (hU z hz).le
    have h3 := Real.sqrt_nonneg |z.1|
    have h4 := le_abs_self v.2
    have h5 := neg_abs_le v.2
    constructor <;> nlinarith
  have h1 := form_le_of_isLipCurve (p := ContinuousLinearMap.fst ℝ ℝ ℝ) (fun z hz v hv ↦ (key z hz v hv).1) hγ
  have h2 := form_le_of_isLipCurve (p := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (fun z hz v hv ↦ (key z hz v hv).2) hγ
  rw [hb] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- In `{|u| < 1}`, the points before `(0, 0)` for the limits of timelike curves are in `{u < 0}`, except `(0, 0)`. -/
theorem fst_neg_of_limLe {U : Opens (ℝ × ℝ)} (hU : ∀ z ∈ U, |z.1| < 1) {y : ℝ × ℝ} (h : rootBubblePair.limCausality.le U y 0) (hy : y ≠ 0) : y.1 < 0 := by
  obtain ⟨h1, h2⟩ := le_zero_of_le hU (rootBubblePair.limCausality_leNested h)
  refine h1.lt_of_ne fun h0 ↦ hy ?_
  have h3 := wave_mono h
  rw [wave, h0, prim_zero] at h3
  simp only [wave, Prod.fst_zero, prim_zero, Prod.snd_zero] at h3
  exact Prod.ext h0 (by simp only [Prod.snd_zero]; linarith)

/-! ### The transport along the right null field -/

/-- The right null field `(√|u|, 1)`. -/
def right (z : ℝ × ℝ) : ℝ × ℝ := (√|z.1|, 1)

theorem continuous_field {V : ℝ × ℝ → ℝ × ℝ} (hV : Continuous V) :
    Continuous fun z ↦ (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp (continuous_id.prodMk hV)

theorem continuous_right : Continuous right := by unfold right; fun_prop

theorem right_mem (z : ℝ × ℝ) : right z ∈ closedAt z.1 := ⟨fun h ↦ one_ne_zero (congrArg Prod.snd h), by simp [right]⟩

/-- **An instance of the theorem**: the limits of timelike curves dominate the transport along the right null field. -/
theorem right_dominates (B : Type v) : rootBubblePair.limCausality.DominatesEquation (transportAlong B (M := ℝ × ℝ) (E := ℝ × ℝ) right) :=
  ConePair.limCausality_dominatesEquation_transportAlong_of_isMatched rootBubblePair_regular rootBubblePair_isMatched (continuous_field continuous_right) right_mem

/-- The axis is an integral curve. -/
theorem hasDerivAt_axis (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ((0, t) : ℝ × ℝ)) (right (0, t)) t := by
  have h : right (0, t) = (0, 1) := by simp [right]
  rw [h]
  exact (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)

/-- The curves `((s - c)|s - c|/4, s)` are integral curves: they cross the axis at `x = c`. -/
theorem hasDerivAt_parabola (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((TransportContinuous.signSq (s - c) / 4, s) : ℝ × ℝ)) (right (TransportContinuous.signSq (t - c) / 4, t)) t := by
  have h1 := (TransportContinuous.hasDerivAt_signSq c t).div_const 4
  have h2 : √|TransportContinuous.signSq (t - c) / 4| = 2 * √|TransportContinuous.signSq (t - c)| / 4 := by
    rw [abs_div, Real.sqrt_div (abs_nonneg _), show |(4 : ℝ)| = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [right, h2]
  exact h1.prodMk (hasDerivAt_id t)

/-- Every number is `t|t|/4`. -/
theorem exists_signSq (u : ℝ) : ∃ t, TransportContinuous.signSq t / 4 = u := by
  rcases le_total 0 u with h | h
  · refine ⟨2 * √u, ?_⟩
    rw [TransportContinuous.signSq, abs_of_nonneg (by positivity)]
    linarith [Real.mul_self_sqrt h]
  · refine ⟨-(2 * √(-u)), ?_⟩
    rw [TransportContinuous.signSq, abs_neg, abs_of_nonneg (by positivity)]
    linarith [Real.mul_self_sqrt (neg_nonneg.2 h)]

/-- **A map constant along all the integral curves of the right null field is constant.** -/
theorem right_isSolution_iff {B : Type v} {v : ℝ × ℝ → B} :
    (transportAlong B (M := ℝ × ℝ) (E := ℝ × ℝ) right).IsSolution v ↔ ∀ z, v z = v 0 := by
  refine ⟨fun hv z ↦ ?_, fun hv γ a b hab h _ ↦ (hv _).trans (hv _).symm⟩
  -- two points of one integral curve
  have key : ∀ γ : ℝ → ℝ × ℝ, (∀ t, HasDerivAt γ (right (γ t)) t) → ∀ s t, v (γ s) = v (γ t) := fun γ hγ s t ↦ by
    have h1 : ∀ s t, s ≤ t → v (γ s) = v (γ t) := fun s t hst ↦
      hv γ s t hst (fun _ _ ↦ trivial) (isMIntegralCurveOn_of_hasDerivAt fun t _ ↦ hγ t)
    rcases le_total s t with h | h
    exacts [h1 s t h, (h1 t s h).symm]
  obtain ⟨u, x⟩ := z
  obtain ⟨t, rfl⟩ := exists_signSq u
  have h1 := key _ (hasDerivAt_parabola (x - t)) x (x - t)
  have h2 := key _ hasDerivAt_axis (x - t) 0
  simp only [sub_sub_cancel, sub_self] at h1
  have h3 : TransportContinuous.signSq 0 / 4 = 0 := by simp [TransportContinuous.signSq]
  rw [h3] at h1
  exact h1.trans h2

open Classical in
/-- The indicator of `{u > 0}`. -/
def jump (z : ℝ × ℝ) : ℝ := if 0 < z.1 then 1 else 0

/-- **`1_{u>0}` is not constant along all the integral curves**: they may leave the axis. -/
theorem not_isSolution_jump : ¬ (transportAlong ℝ (M := ℝ × ℝ) (E := ℝ × ℝ) right).IsSolution jump := fun h ↦ by
  have := right_isSolution_iff.1 h (1, 0)
  simp [jump] at this

/-! ### The left null field, and a solution which is not constant -/

/-- The left null field `(2 - √|u|, -1)`. -/
def left (z : ℝ × ℝ) : ℝ × ℝ := (2 - √|z.1|, -1)

theorem left_mem (z : ℝ × ℝ) : left z ∈ closedAt z.1 := by
  refine ⟨fun h ↦ by simpa [left] using congrArg Prod.snd h, ?_⟩
  change |(-1 : ℝ)| ≤ 2 - √|z.1| + (1 - √|z.1|) * -1
  rw [abs_neg, abs_one]; linarith

/-- **An instance of the theorem on the same cones**, the left null field. -/
theorem left_dominates (B : Type v) : rootBubblePair.limCausality.DominatesEquation (transportAlong B (M := ℝ × ℝ) (E := ℝ × ℝ) left) :=
  ConePair.limCausality_dominatesEquation_transportAlong_of_isMatched rootBubblePair_regular rootBubblePair_isMatched
    (continuous_field (by unfold left; fun_prop)) left_mem

/-- The strip `{|u| < 1}` around the axis. -/
def strip : Opens (ℝ × ℝ) := ⟨{z | |z.1| < 1}, isOpen_lt (by fun_prop) continuous_const⟩

/-- `x` plus a primitive of `1/(2 - √|u|)`; the root is cut at `1`. -/
def leftWave (z : ℝ × ℝ) : ℝ := z.2 + ∫ s in (0 : ℝ)..z.1, 1 / (2 - min √|s| 1)

/-- **On the strip `{|u| < 1}`, `x + ∫₀ᵘ ds/(2 - √|s|)` is a solution for the left null field**, and it is not constant. -/
theorem leftWave_solution : (fun z : strip ↦ leftWave z) ∈ (transportAlong ℝ (M := ℝ × ℝ) (E := ℝ × ℝ) left).Sol strip ∧
    ∃ z ∈ strip, leftWave z ≠ leftWave 0 := by
  refine ⟨fun γ a b hab h hγ ↦ ?_, (0, 1), by simp [strip], by simp [leftWave]⟩
  have hc : Continuous fun s : ℝ ↦ 1 / (2 - min √|s| 1) := by
    refine continuous_const.div (by fun_prop) fun s ↦ ?_
    have := min_le_right √|s| 1
    exact ne_of_gt (by linarith)
  have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t ↦ leftWave (γ t)) 0 (Icc a b) t := fun t ht ↦ by
    have k1 := hasDerivWithinAt_of_isMIntegralCurveOn hγ ht
    have k2 : HasDerivWithinAt (fun t ↦ (γ t).1) (2 - √|(γ t).1|) (Icc a b) t := k1.fst
    have k3 : HasDerivWithinAt (fun t ↦ (γ t).2) (-1) (Icc a b) t := k1.snd
    have k4 : √|(γ t).1| ≤ 1 := Real.sqrt_le_one.2 (le_of_lt (show |(γ t).1| < 1 from h t ht))
    have k5 := k3.add ((hc.integral_hasStrictDerivAt 0 (γ t).1).hasDerivAt.comp_hasDerivWithinAt t k2)
    rw [min_eq_left k4, one_div, inv_mul_cancel₀ (by linarith), neg_add_cancel] at k5
    exact k5
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 (C := 0) (fun _ _ ↦ by simp) (convex_Icc a b) (x := b) (y := a) ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
  rw [zero_mul] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

/-! ### Nothing asked at the axis -/

/-- The complement of the axis. -/
def off : Opens (ℝ × ℝ) := ⟨{z | z.1 ≠ 0}, isOpen_ne.preimage continuous_fst⟩

/-- **The maps constant along the integral curves of the right null field which avoid the axis.** -/
def offAxis : Equation (ℝ × ℝ) ℝ := (transportAlong ℝ (M := ℝ × ℝ) (E := ℝ × ℝ) right).over off

theorem zero_isSolution_offAxis : offAxis.IsSolution fun _ ↦ 0 := fun _ _ _ _ _ _ ↦ rfl

/-- Along a curve which avoids the axis the sign of `u` is constant. -/
theorem sign_const {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn γ (Icc a b)) (h : ∀ t ∈ Icc a b, (γ t).1 ≠ 0) :
    ∀ t ∈ Icc a b, 0 < (γ a).1 ↔ 0 < (γ t).1 := by
  have hc' : ContinuousOn (fun t ↦ (γ t).1) (Icc a b) := continuous_fst.comp_continuousOn hc
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, 0 < (γ s).1 → 0 < (γ t).1 := fun s hs t ht h1 ↦ by
    by_contra h2
    obtain ⟨r, hr, hr0⟩ := isPreconnected_Icc.intermediate_value ht hs hc' ⟨not_lt.1 h2, h1.le⟩
    exact h r hr hr0
  exact fun t ht ↦ ⟨key a ⟨le_rfl, hab⟩ t ht, key t ht a ⟨le_rfl, hab⟩⟩

theorem jump_eq {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn γ (Icc a b)) (h : ∀ t ∈ Icc a b, (γ t).1 ≠ 0) : jump (γ a) = jump (γ b) := by
  have := sign_const hab hc h b ⟨hab, le_rfl⟩
  simp only [jump, this]

/-- **`1_{u>0}` is a solution when nothing is asked of the curves which meet the axis.** -/
theorem offAxis_jump : offAxis.IsSolution jump := fun _ _ _ hab h hγ ↦
  jump_eq hab (fun t ht ↦ (hγ t ht).continuousWithinAt) fun t ht ↦ (h t ht).2

open Classical in
/-- The indicator of the bubble `{0 < u, 2√u < x}`, what the curves reach which leave the axis after `(0, 0)`. -/
def bubble (z : ℝ × ℝ) : ℝ := if 0 < z.1 ∧ wave z < 0 then 1 else 0

/-- `w` is constant along the integral curves which avoid the axis. -/
theorem wave_const {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b) (hγ : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ × ℝ)) γ right (Icc a b))
    (h : ∀ t ∈ Icc a b, (γ t).1 ≠ 0) : wave (γ a) = wave (γ b) := by
  have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t ↦ wave (γ t)) 0 (Icc a b) t := fun t ht ↦ by
    have k1 := hasDerivWithinAt_of_isMIntegralCurveOn hγ ht
    have k2 : HasDerivWithinAt (fun t ↦ (γ t).1) √|(γ t).1| (Icc a b) t := k1.fst
    have k3 : HasDerivWithinAt (fun t ↦ (γ t).2) 1 (Icc a b) t := k1.snd
    have k4 := ((hasDerivAt_prim (h t ht)).comp_hasDerivWithinAt t k2).sub k3
    have k5 : 1 / √|(γ t).1| * √|(γ t).1| - 1 = 0 := by
      rw [one_div, inv_mul_cancel₀ (Real.sqrt_pos.2 (abs_pos.2 (h t ht))).ne', sub_self]
    rw [k5] at k4
    exact k4
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 (C := 0) (fun _ _ ↦ by simp) (convex_Icc a b) (x := b) (y := a) ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
  rw [zero_mul] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

/-- **The indicator of the bubble is a solution too.** -/
theorem offAxis_bubble : offAxis.IsSolution bubble := fun γ a b hab h hγ ↦ by
  have h1 := sign_const hab (fun t ht ↦ (hγ t ht).continuousWithinAt) (fun t ht ↦ (h t ht).2) b ⟨hab, le_rfl⟩
  have h2 := wave_const hab hγ fun t ht ↦ (h t ht).2
  change bubble (γ a) = bubble (γ b)
  simp only [bubble, h1, h2]

/-- A solution which vanishes near each point before `0` in `{|u| < 1}`, and not near `0`, prevents the determination by the past at the solution `0`. -/
theorem not_determinedByPast_zero {C : Causality (ℝ × ℝ)} {𝓔 : Equation (ℝ × ℝ) ℝ} {v : ℝ × ℝ → ℝ} (hv : 𝓔.IsSolution v)
    (h : ∀ U : Opens (ℝ × ℝ), (∀ z ∈ U, |z.1| < 1) → ∀ y, C.le U y 0 → y ≠ 0 → ∀ᶠ z in 𝓝 y, v z = 0) (h0 : ∃ᶠ z in 𝓝 (0 : ℝ × ℝ), v z ≠ 0) :
    ¬ C.DeterminedByPast 𝓔 fun _ ↦ 0 := fun hu ↦ by
  have hN : {z : ℝ × ℝ | |z.1| < 1} ∈ 𝓝 0 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  obtain ⟨U, h0U, hUN, hU⟩ := hu 0 _ hN
  have h1 := hU _ (hv.restrict U) fun y hy hne ↦ (h U hUN y hy hne).mono fun z hz _ ↦ hz
  refine h0 ?_
  filter_upwards [h1, U.isOpen.mem_nhds h0U] with z hz hzU
  exact not_not.2 (hz hzU)

theorem jump_eventually {y : ℝ × ℝ} (hy : y.1 < 0) : ∀ᶠ z in 𝓝 y, jump z = 0 := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hy] with z hz
  exact if_neg (not_lt.2 (le_of_lt hz))

theorem jump_frequently : ∃ᶠ z in 𝓝 (0 : ℝ × ℝ), jump z ≠ 0 := by
  have h1 : Tendsto (fun s : ℝ ↦ ((s, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 0) :=
    ((Continuous.prodMk_left (0 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  simp [jump, hs']

/-- **`1_{u>0}`, for the limits of timelike curves**: it is `0` near each point before `(0, 0)`, and not near `(0, 0)`. -/
theorem not_determined_of_jump {𝓔 : Equation (ℝ × ℝ) ℝ} (h : 𝓔.IsSolution jump) : ¬ rootBubblePair.limCausality.DeterminedByPast 𝓔 fun _ ↦ 0 :=
  not_determinedByPast_zero h (fun _ hU _ hy hne ↦ jump_eventually (fst_neg_of_limLe hU hy hne)) jump_frequently

/-- **For the maps constant along the integral curves which avoid the axis, neither causality is dominating**: for the limits of timelike curves the witness is
`1_{u>0}`; for the closed cones it is the indicator of the bubble. -/
theorem offAxis_not_dominated : ¬ rootBubblePair.limCausality.DeterminedByPast offAxis (fun _ ↦ 0) ∧ ¬ rootBubblePair.causality.DeterminedByPast offAxis fun _ ↦ 0 := by
  refine ⟨not_determined_of_jump offAxis_jump, not_determinedByPast_zero offAxis_bubble (fun U hU y hy hne ↦ ?_) ?_⟩
  · obtain ⟨h1, h2⟩ := le_zero_of_le hU hy
    rcases h1.eq_or_lt with h3 | h3
    · have h4 : y.2 < 0 := by
        rw [h3, zero_add] at h2
        exact h2.lt_of_ne fun h ↦ hne (Prod.ext h3 h)
      have h5 : 0 < wave y := by rw [wave, h3, prim_zero]; linarith
      filter_upwards [(isOpen_lt continuous_const continuous_wave).mem_nhds h5] with z hz
      exact if_neg fun h ↦ absurd h.2 (not_lt.2 (le_of_lt hz))
    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h3] with z hz
      exact if_neg fun h ↦ absurd h.1 (not_lt.2 (le_of_lt hz))
  · -- the points `(s², 3s)`
    have h1 : Tendsto (fun s : ℝ ↦ ((s ^ 2, 3 * s) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun s : ℝ ↦ ((s ^ 2, 3 * s) : ℝ × ℝ) := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [show (((0 : ℝ) ^ 2, 3 * 0) : ℝ × ℝ) = 0 by simp] at this
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have h2 : (0 : ℝ) < s ^ 2 ∧ wave (s ^ 2, 3 * s) < 0 := by
      refine ⟨by positivity, ?_⟩
      rw [wave, prim_of_nonneg (by positivity), Real.sqrt_sq hs'.le]
      linarith
    rw [bubble, if_pos h2]
    exact one_ne_zero

/-! ### An equation for which the closed cones are needed -/

/-- **« `∂ₓ v = 0`, and `∂ᵤ v = 0` off the axis »**, read along the lines: `v` is constant along the horizontal lines, and along the vertical ones which avoid
the axis `u = 0`. -/
def flatOff : Equation (ℝ × ℝ) ℝ :=
  (transportAlong ℝ (M := ℝ × ℝ) (E := ℝ × ℝ) fun _ ↦ ((0, 1) : ℝ × ℝ)).inf
    ((transportAlong ℝ (M := ℝ × ℝ) (E := ℝ × ℝ) fun _ ↦ ((1, 0) : ℝ × ℝ)).over off)

theorem flatOff_jump : flatOff.IsSolution jump := by
  refine ⟨fun γ a b hab h hγ ↦ ?_, fun γ a b hab h hγ ↦ jump_eq hab (fun t ht ↦ (hγ t ht).continuousWithinAt) fun t ht ↦ (h t ht).2⟩
  have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t ↦ (γ t).1) 0 (Icc a b) t := fun t ht ↦ (hasDerivWithinAt_of_isMIntegralCurveOn hγ ht).fst
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 (C := 0) (fun _ _ ↦ by simp) (convex_Icc a b) (x := b) (y := a) ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
  rw [zero_mul] at h2
  have h3 : (γ a).1 = (γ b).1 := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  change jump (γ a) = jump (γ b)
  simp only [jump, h3]

section Segments

variable {U : Opens (ℝ × ℝ)} {v : U → ℝ}

/-- A solution is constant along the horizontal segments. -/
theorem flatOff_horizontal (hv : v ∈ flatOff.Sol U) {u x x' : ℝ} (h : ∀ t ∈ uIcc x x', ((u, t) : ℝ × ℝ) ∈ U) :
    v ⟨(u, x), h x left_mem_uIcc⟩ = v ⟨(u, x'), h x' right_mem_uIcc⟩ := by
  have key : ∀ (x x' : ℝ) (hxx : x ≤ x') (h : ∀ t ∈ Icc x x', ((u, t) : ℝ × ℝ) ∈ U), v ⟨(u, x), h x ⟨le_rfl, hxx⟩⟩ = v ⟨(u, x'), h x' ⟨hxx, le_rfl⟩⟩ :=
    fun x x' hxx h ↦ hv.1 (fun t ↦ (u, t)) x x' hxx h (isMIntegralCurveOn_of_hasDerivAt fun t _ ↦ (hasDerivAt_const t u).prodMk (hasDerivAt_id t))
  rcases le_total x x' with hxx | hxx
  · rw [uIcc_of_le hxx] at h; exact key x x' hxx h
  · rw [uIcc_of_ge hxx] at h; exact (key x' x hxx h).symm

/-- A solution is constant along the vertical segments which avoid the axis. -/
theorem flatOff_vertical (hv : v ∈ flatOff.Sol U) {u u' x : ℝ} (h : ∀ t ∈ uIcc u u', ((t, x) : ℝ × ℝ) ∈ U) (h0 : ∀ t ∈ uIcc u u', t ≠ 0) :
    v ⟨(u, x), h u left_mem_uIcc⟩ = v ⟨(u', x), h u' right_mem_uIcc⟩ := by
  have key : ∀ (u u' : ℝ) (huu : u ≤ u') (h : ∀ t ∈ Icc u u', ((t, x) : ℝ × ℝ) ∈ U) (_ : ∀ t ∈ Icc u u', t ≠ 0),
      v ⟨(u, x), h u ⟨le_rfl, huu⟩⟩ = v ⟨(u', x), h u' ⟨huu, le_rfl⟩⟩ :=
    fun u u' huu h h0 ↦ hv.2 (fun t ↦ (t, x)) u u' huu (fun t ht ↦ ⟨h t ht, h0 t ht⟩)
      (isMIntegralCurveOn_of_hasDerivAt fun t _ ↦ (hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  rcases le_total u u' with huu | huu
  · rw [uIcc_of_le huu] at h h0; exact key u u' huu h h0
  · rw [uIcc_of_ge huu] at h h0; exact (key u' u huu h h0).symm

end Segments

/-- Each point has small open neighbourhoods which contain a point before it and one after it, for the closed cones, such that two solutions equal near one of
them are equal near the point. -/
theorem flatOff_local (p : ℝ × ℝ) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 p) : ∃ U : Opens (ℝ × ℝ), p ∈ U ∧ (U : Set (ℝ × ℝ)) ⊆ N ∧
    ∃ y y', rootBubblePair.causality.le U y p ∧ rootBubblePair.causality.le U p y' ∧ y ≠ p ∧ y' ≠ p ∧
      ∀ v ∈ flatOff.Sol U, ∀ v' ∈ flatOff.Sol U, ∀ q, q = y ∨ q = y' → (∀ᶠ z in 𝓝 q, ∀ hz : z ∈ U, v ⟨z, hz⟩ = v' ⟨z, hz⟩) →
        ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ U, v ⟨z, hz⟩ = v' ⟨z, hz⟩ := by
  obtain ⟨u₀, x₀⟩ := p
  -- the box `ball u₀ r × ball x₀ r`, without a point of the axis if `u₀ ≠ 0`
  have hN' : N ∩ {z : ℝ × ℝ | u₀ ≠ 0 → z.1 ≠ 0} ∈ 𝓝 (u₀, x₀) := by
    refine inter_mem hN ?_
    by_cases h : u₀ = 0
    · simp [h]
    · filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds (show ((u₀, x₀) : ℝ × ℝ).1 ≠ 0 from h)] with z hz _ using hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN'
  set U : Opens (ℝ × ℝ) := ⟨ball (u₀, x₀) r, isOpen_ball⟩ with hU
  have hmem : ∀ u x, ((u, x) : ℝ × ℝ) ∈ U ↔ u ∈ ball u₀ r ∧ x ∈ ball x₀ r := fun u x ↦ by
    change (u, x) ∈ ball (u₀, x₀) r ↔ _
    rw [← ball_prod_same, mem_prod]
  have hbc : ∀ c x x' : ℝ, x ∈ ball c r → x' ∈ ball c r → uIcc x x' ⊆ ball c r := fun c x x' hx hx' ↦ by
    rw [Real.ball_eq_Ioo] at hx hx' ⊢
    exact ordConnected_Ioo.uIcc_subset hx hx'
  have hu₀ : u₀ ∈ ball u₀ r := mem_ball_self hr
  have hx₀ : x₀ ∈ ball x₀ r := mem_ball_self hr
  refine ⟨U, (hmem _ _).2 ⟨hu₀, hx₀⟩, fun z hz ↦ (hball hz).1, ?_⟩
  -- the ends of a causal segment
  have hseg : ∀ w : ℝ × ℝ, w ∈ closedAt u₀ → (w = (1, 0) ∨ u₀ = 0 ∧ w = (0, 1)) →
      rootBubblePair.causality.le U ((u₀, x₀) - (r / 2) • w) (u₀, x₀) ∧ rootBubblePair.causality.le U (u₀, x₀) ((u₀, x₀) + (r / 2) • w) := fun w _ hw ↦ by
    have hin : ∀ s : ℝ, |s| < r → ((u₀, x₀) : ℝ × ℝ) + s • w ∈ U := fun s hs ↦ by
      rcases hw with rfl | ⟨-, rfl⟩
      · simpa [hmem, hr] using hs
      · simpa [hmem, hr] using hs
    have hco : ∀ s : ℝ, (⟨(u₀, x₀) + s • w, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ rootBubblePair.causal.withZero := fun s ↦ by
      refine Or.inl ?_
      rw [mem_causal]
      rcases hw with rfl | ⟨h0, rfl⟩
      · exact openAt_subset _ (up_mem _)
      · simpa [h0] using right_mem_axis
    constructor
    · have h1 := coneLe_segment (S := rootBubblePair.causal.withZero) (U := (U : Set (ℝ × ℝ))) (q := (u₀, x₀) - (r / 2) • w) (w := w) (half_pos hr)
        (fun t ht ↦ by
          have := hin (t - r / 2) (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          rwa [sub_smul, add_sub, add_sub_right_comm] at this)
        fun t ht ↦ by
          have := hco (t - r / 2)
          rwa [sub_smul, add_sub, add_sub_right_comm] at this
      rw [sub_add_cancel] at h1
      exact h1
    · exact coneLe_segment (S := rootBubblePair.causal.withZero) (U := (U : Set (ℝ × ℝ))) (half_pos hr)
        (fun t ht ↦ hin t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) fun t _ ↦ hco t
  have hr2 : r / 2 ≠ 0 := by positivity
  by_cases h0 : u₀ = 0
  · -- on the axis: the horizontal lines
    obtain ⟨h1, h2⟩ := hseg (0, 1) (h0 ▸ right_mem_axis) (Or.inr ⟨h0, rfl⟩)
    refine ⟨_, _, h1, h2, by simp [hr2], by simp [hr2], fun v hv v' hv' q hq hqv ↦ ?_⟩
    obtain ⟨x₁, hx₁, rfl⟩ : ∃ x₁ ∈ ball x₀ r, q = (u₀, x₁) := by
      rcases hq with rfl | rfl
      · exact ⟨x₀ - r / 2, by rw [Real.ball_eq_Ioo]; constructor <;> linarith, by simp⟩
      · exact ⟨x₀ + r / 2, by rw [Real.ball_eq_Ioo]; constructor <;> linarith, by simp⟩
    have hc : Tendsto (fun z : ℝ × ℝ ↦ ((z.1, x₁) : ℝ × ℝ)) (𝓝 (u₀, x₀)) (𝓝 (u₀, x₁)) :=
      (by fun_prop : Continuous fun z : ℝ × ℝ ↦ ((z.1, x₁) : ℝ × ℝ)).tendsto _
    filter_upwards [hc.eventually hqv] with z hz hzU
    obtain ⟨u, x⟩ := z
    have hzU' := (hmem u x).1 hzU
    have hh : ∀ t ∈ uIcc x x₁, ((u, t) : ℝ × ℝ) ∈ U := fun t ht ↦ (hmem _ _).2 ⟨hzU'.1, hbc _ _ _ hzU'.2 hx₁ ht⟩
    rw [flatOff_horizontal hv hh, flatOff_horizontal hv' hh]
    exact hz _
  · -- off the axis: solutions are constant on the box
    obtain ⟨h1, h2⟩ := hseg (1, 0) (openAt_subset _ (up_mem _)) (Or.inl rfl)
    refine ⟨_, _, h1, h2, by simp [hr2], by simp [hr2], fun v hv v' hv' q hq hqv ↦ ?_⟩
    have hqU : q ∈ U := by
      rcases hq with rfl | rfl
      exacts [h1.mem_left, h2.mem_right]
    obtain ⟨u₁, x₁⟩ := q
    have hqU' := (hmem _ _).1 hqU
    refine Eventually.of_forall fun z hzU ↦ ?_
    obtain ⟨u, x⟩ := z
    have hzU' := (hmem u x).1 hzU
    have hh : ∀ t ∈ uIcc x x₁, ((u, t) : ℝ × ℝ) ∈ U := fun t ht ↦ (hmem _ _).2 ⟨hzU'.1, hbc _ _ _ hzU'.2 hqU'.2 ht⟩
    have hh' : ∀ t ∈ uIcc u u₁, ((t, x₁) : ℝ × ℝ) ∈ U := fun t ht ↦ (hmem _ _).2 ⟨hbc _ _ _ hzU'.1 hqU'.1 ht, hqU'.2⟩
    have hh0 : ∀ t ∈ uIcc u u₁, t ≠ 0 := fun t ht ↦ (hball (hh' t ht)).2 h0
    rw [flatOff_horizontal hv hh, flatOff_horizontal hv' hh, flatOff_vertical hv hh' hh0, flatOff_vertical hv' hh' hh0]
    exact hqv.self_of_nhds hqU

/-- **An equation for which the closed cones are needed**: their causality dominates `flatOff`, and that of the limits of timelike curves does not. -/
theorem flatOff_separates : rootBubblePair.causality.DominatesEquation flatOff ∧ ¬ rootBubblePair.limCausality.DominatesEquation flatOff := by
  refine ⟨fun u hu ↦ ⟨fun p N hN ↦ ?_, fun p N hN ↦ ?_⟩, fun h ↦ not_determined_of_jump flatOff_jump (h _ ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩).1⟩
  · obtain ⟨U, hpU, hUN, y, y', h1, h2, h3, h4, h⟩ := flatOff_local p hN
    exact ⟨U, hpU, hUN, fun v hv hbef ↦ h v hv _ (hu.restrict U) y (Or.inl rfl) (hbef y h1 h3)⟩
  · obtain ⟨U, hpU, hUN, y, y', h1, h2, h3, h4, h⟩ := flatOff_local p hN
    exact ⟨U, hpU, hUN, fun v hv hbef ↦ h v hv _ (hu.restrict U) y' (Or.inr rfl) (hbef y' h2 h4)⟩

/-! ### A bubble does not imply « strictly slower » -/

/-- **The one-sided bubble**: the cones of `-(du + (1 - √(max(u, 0))) dx)² + dx²`. They are constant on `{u ≤ 0}`. -/
def halfBubblePair : ConePair (ℝ × ℝ) (ℝ × ℝ) := tiltPair (fun u ↦ max u 0) (by fun_prop)

theorem mem_half_timelike {z v : ℝ × ℝ} : (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ halfBubblePair.timelike.carrier ↔ v ∈ openAt (max z.1 0) := Iff.rfl

/-- **From the origin, the timelike curves of the one-sided pair stay in `{u ≥ 0, w ≥ 0}`.** -/
theorem half_wave_nonneg {p : ℝ × ℝ} (h : halfBubblePair.causality.lt ⊤ 0 p) : 0 ≤ p.1 ∧ 0 ≤ wave p := by
  have key : ∀ {γ : ℝ → ℝ × ℝ} {a b : ℝ}, IsTimeArc halfBubblePair.timelike.carrier univ γ a b → 0 ≤ (γ a).1 ∧ 0 ≤ wave (γ a) →
      0 ≤ (γ b).1 ∧ 0 ≤ wave (γ b) := by
    intro γ a b h h0
    have hd : ∀ t ∈ Icc a b, HasDerivAt γ (deriv γ t) t := fun t ht ↦
      (mdifferentiableAt_iff_differentiableAt.1 ((h.contMDiffAt t ht).mdifferentiableAt one_ne_zero)).hasDerivAt
    have hcl : IsClosed {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ wave z} := (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_wave)
    have hsub := IsClosed.Icc_subset_of_forall_exists_gt (a := a) (b := b) (s := γ ⁻¹' {z | 0 ≤ z.1 ∧ 0 ≤ wave z})
      (by rw [inter_comm]; exact h.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hcl) h0 fun t ht y hy ↦ ?_
    · exact hsub ⟨h.lt.le, le_rfl⟩
    · have ht' : t ∈ Icc a b := ⟨ht.2.1, ht.2.2.le⟩
      have h1 : 0 ≤ (γ t).1 ∧ 0 ≤ wave (γ t) := ht.1
      have h2 := h.vel_mem t ht'
      rw [vel_eq_of_hasDerivAt (hd t ht'), mem_half_timelike, max_eq_left h1.1] at h2
      obtain ⟨s, k1, k2, k3⟩ := ((wave_step (hd t ht') h2).and ((fst_step (hd t ht') h2 h1.1).and (Ioc_mem_nhdsGT hy))).exists
      exact ⟨s, ⟨k2, h1.2.trans k1⟩, k3⟩
  have hstep : ∀ {x y}, TimeStep halfBubblePair.timelike.carrier univ x y → 0 ≤ x.1 ∧ 0 ≤ wave x → 0 ≤ y.1 ∧ 0 ≤ wave y := by
    rintro _ _ ⟨γ, a, b, h, rfl, rfl⟩ h0
    exact key h h0
  have h' : Relation.TransGen (TimeStep halfBubblePair.timelike.carrier univ) 0 p := h
  have h0 : 0 ≤ (0 : ℝ × ℝ).1 ∧ 0 ≤ wave 0 := ⟨le_rfl, by simp [wave, prim_zero]⟩
  induction h' with
  | single k => exact hstep k h0
  | tail k1 k ih => exact hstep k (ih k1)

/-- **A family of timelike curves of class `C¹` gives a limit of timelike curves**: `C (e, ·)` over `[0, 1]`, timelike for `0 < e ≤ 1`, tends to `C (0, ·)`. -/
theorem isTimeLimit_of_family {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set (TangentBundle 𝓘(ℝ, F) F)} {C : ℝ × ℝ → F} (hC : ContDiff ℝ 1 C)
    (h : ∀ e, 0 < e → e ≤ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∃ w, HasDerivAt (fun t ↦ C (e, t)) w t ∧ (⟨C (e, t), w⟩ : TangentBundle 𝓘(ℝ, F) F) ∈ S) :
    IsTimeLimit S univ (fun t ↦ C (0, t)) 0 1 := by
  have he : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have he1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n ↦ by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hl : ∀ t, Tendsto (fun z : ℕ × ℝ ↦ ((1 / ((z.1 : ℝ) + 1), z.2) : ℝ × ℝ)) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (0, t)) := fun t ↦
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
  refine ⟨one_pos, fun _ _ ↦ trivial, (hC.continuous.comp (by fun_prop)).continuousOn, fun n t ↦ C (1 / ((n : ℝ) + 1), t), fun n ↦ ?_, fun t _ ↦
    (hC.continuous.tendsto _).comp (hl t), fun t _ ↦ ?_⟩
  · refine IsTimeArc.isTimePath ⟨one_pos, fun _ _ ↦ trivial, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · exact contMDiffAt_iff_contDiffAt.2 (hC.contDiffAt.comp t (by fun_prop))
    · obtain ⟨w, h1, h2⟩ := h _ (he n) (he1 n) t ht
      rw [vel_eq_of_hasDerivAt h1]; exact h2
  · obtain ⟨K, T, hT, hK⟩ := (hC.contDiffAt (x := (0, t))).exists_lipschitzOnWith
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 ((hl t).eventually hT)
    refine ⟨K, {s | Q s}, hQ, hP.mono fun n hn ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have := hK.dist_le_mul _ (hPQ hn hx) _ (hPQ hn hy)
    simpa [Prod.dist_eq] using this

/-- **For the one-sided pair the axis is a limit of timelike curves**, which stay in `{u < 0}`. -/
theorem half_axis {l : ℝ} (hl : 0 < l) : halfBubblePair.limCausality.le ⊤ 0 (0, l) := by
  have h := isTimeLimit_of_family (S := halfBubblePair.timelike.carrier) (C := fun q ↦ (-q.1 + q.1 * q.2 / 2, l * q.2)) (by fun_prop)
    fun e he _ t ht ↦ ⟨(e / 2, l), ?_, ?_⟩
  · exact .of_step ⟨_, 0, 1, h, by simp, by simp⟩
  · have h1 : HasDerivAt (fun t : ℝ ↦ -e + e * t / 2) (e / 2) t := by
      simpa using (((hasDerivAt_id t).const_mul e).div_const 2).const_add (-e)
    exact h1.prodMk (by simpa using (hasDerivAt_id t).const_mul l)
  · rw [mem_half_timelike, max_eq_right (by nlinarith [ht.2])]
    change |l| < e / 2 + (1 - √|0|) * l
    rw [abs_zero, Real.sqrt_zero, abs_of_pos hl]; linarith

/-- **So is the null curve which leaves the axis at `(0, l)`**, up to `(m², l + 2m)`. -/
theorem half_leave (l : ℝ) {m : ℝ} (hm : 0 < m) : halfBubblePair.limCausality.le ⊤ (0, l) (m ^ 2, l + 2 * m) := by
  have h := isTimeLimit_of_family (S := halfBubblePair.timelike.carrier) (C := fun q ↦ (((1 + q.1) * (m * q.2 + q.1)) ^ 2, l + 2 * m * q.2)) (by fun_prop)
    fun e he _ t ht ↦ ⟨(2 * ((1 + e) * (m * t + e)) * ((1 + e) * m), 2 * m), ?_, ?_⟩
  · exact .of_step ⟨_, 0, 1, h, by simp, by simp⟩
  · have h1 : HasDerivAt (fun t : ℝ ↦ (1 + e) * (m * t + e)) ((1 + e) * m) t := by
      simpa using (((hasDerivAt_id t).const_mul m).add_const e).const_mul (1 + e)
    exact (by simpa using! h1.pow 2 : HasDerivAt (fun t : ℝ ↦ ((1 + e) * (m * t + e)) ^ 2) _ t).prodMk
      (by simpa using ((hasDerivAt_id t).const_mul (2 * m)).const_add l)
  · have h0 : 0 < (1 + e) * (m * t + e) := mul_pos (by linarith) (by nlinarith [ht.1])
    rw [mem_half_timelike, max_eq_left (by positivity)]
    change |2 * m| < 2 * ((1 + e) * (m * t + e)) * ((1 + e) * m) + (1 - √|((1 + e) * (m * t + e)) ^ 2|) * (2 * m)
    rw [abs_of_nonneg (sq_nonneg ((1 + e) * (m * t + e))), Real.sqrt_sq h0.le, abs_of_pos (by positivity)]
    nlinarith [mul_pos (mul_pos h0 hm) he]

/-- The set `{0 < u, 2√u < x}`. -/
def bubbleSet : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ wave z < 0}

/-- **A causal bubble whose points are reached by limits of timelike curves.** For the one-sided pair, `bubbleSet` is open and not empty, it is in the
causal future of `0`, and it does not meet the chronological one: it is a causal bubble. But all its points are after `0` for `limCausality` too, and the
axis is a limit of timelike curves (`half_axis`). So a causal bubble does not separate the two causalities by itself. -/
theorem half_bubble : IsOpen bubbleSet ∧ bubbleSet.Nonempty ∧
    ∀ p ∈ bubbleSet, halfBubblePair.causality.le ⊤ 0 p ∧ ¬ halfBubblePair.causality.lt ⊤ 0 p ∧ halfBubblePair.limCausality.le ⊤ 0 p := by
  refine ⟨(isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_wave continuous_const), ⟨(1, 3), one_pos, ?_⟩, ?_⟩
  · rw [wave, prim_of_nonneg zero_le_one, Real.sqrt_one]; norm_num
  · rintro ⟨u, x⟩ ⟨hu, hw⟩
    have hu' : 0 < u := hu
    have hw' : 2 * √u - x < 0 := by rwa [wave, prim_of_nonneg hu'.le] at hw
    have h1 : halfBubblePair.limCausality.le ⊤ 0 (u, x) := by
      have h2 := halfBubblePair.limCausality.le_trans (half_axis (l := x - 2 * √u) (by linarith)) (half_leave _ (Real.sqrt_pos.2 hu'))
      rwa [Real.sq_sqrt hu'.le, sub_add_cancel] at h2
    exact ⟨halfBubblePair.limCausality_leNested h1, fun h ↦ absurd hw (not_lt.2 (half_wave_nonneg h).2), h1⟩

/-! ### An instance with a discontinuous solution -/

/-- **An instance in Minkowski's plane**, coordinates `(t, x)`: the null field `(1, 1)`. -/
theorem minkowski_dominates (B : Type v) :
    (slopePair ℝ 1 1 one_pos le_rfl).limCausality.DominatesEquation (transportAlong B (M := ℝ × ℝ) (E := ℝ × ℝ) fun _ ↦ ((1, 1) : ℝ × ℝ)) := by
  refine ConePair.limCausality_dominatesEquation_transportAlong_of_add_smul (T := fun _ ↦ ((1, 0) : ℝ × ℝ)) (continuous_field continuous_const)
    (fun _ h ↦ one_ne_zero (congrArg Prod.fst h)) fun _ ε hε ↦ ?_
  change ‖(1 : ℝ) + ε * 0‖ < 1 * (1 + ε * 1)
  rw [mul_zero, add_zero, norm_one]
  linarith

open Classical in
/-- **`1_{t > x}` is a solution there**: it is neither continuous nor constant. -/
theorem minkowski_solution : (transportAlong ℝ (M := ℝ × ℝ) (E := ℝ × ℝ) fun _ ↦ ((1, 1) : ℝ × ℝ)).IsSolution fun z ↦ if z.2 < z.1 then 1 else 0 := by
  intro γ a b hab h hγ
  have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t ↦ (γ t).1 - (γ t).2) (1 - 1) (Icc a b) t := fun t ht ↦ by
    have := hasDerivWithinAt_of_isMIntegralCurveOn hγ ht
    have k1 : HasDerivWithinAt (fun t ↦ (γ t).1) 1 (Icc a b) t := this.fst
    have k2 : HasDerivWithinAt (fun t ↦ (γ t).2) 1 (Icc a b) t := this.snd
    exact k1.sub k2
  have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le h1 (C := 0) (fun _ _ ↦ by simp) (convex_Icc a b) (x := b) (y := a) ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
  rw [zero_mul] at h2
  have h3 : (γ a).1 - (γ a).2 = (γ b).1 - (γ b).2 := sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have h4 : (γ a).2 < (γ a).1 ↔ (γ b).2 < (γ b).1 := by rw [← sub_pos, h3, sub_pos]
  simp only [h4]

end TimelikeLimits

end Causal
