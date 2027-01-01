import Causal.Model.HeatCones.Dominates

/-!
# Heat: cone fields which vary with the point

Target `T-loc-heat-cones` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: there is no label. The instances of
`Causal.HeatCones.dominates_iff_horizontal`.

Let `e` be a unit vector of `F`, and `c`, `a` two continuous functions on `ℝ × F`. The cone at `p` is the set of the `(τ, y) ≠ 0` with
`|τ - c(p) ⟨e, y⟩| ≤ a(p) ⟨e, y⟩` and `|y| ≤ 2 ⟨e, y⟩`: it goes to the side of `e`, and its slopes `τ / ⟨e, y⟩` are between `c - a` and `c + a`.

* `tiltPair e he c a hc ha`: this cone field, with `≪` empty; its fibres are regular (`tiltPair_regular`).
* **`tiltPair_dominates_iff`**: its causality dominates the equation of heat, at any solution `u`, iff `|c(p)| ≤ a(p)` for all `p`.
* **`waveCones_dominates`**: `c = sin t`, `a = 1`. It dominates; no fibre is in a half-line (`waveCones_not_ray`), the fibres at
  `t = 0` contain vectors along which the time increases and vectors along which it decreases, and the field is not constant (`waveCones_not_constant`).
* **`tiltCones_not_dominates`**: `c = t`, `a = 1`. The cones at the points with `|t| ≤ 1` contain a horizontal vector, and the causality dominates
  at no solution.
* `two_solutions`: two solutions on `ℝ × F` which are equal for `t ≤ 0` and different: the theorems are not about one solution.

## Hypothesis checklist

No text. `c` and `a` are continuous, `a` may be negative, and then the fibre is empty.

## SCOPE (disclosed)

* The interior of the cones is not used: `≪` is empty.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.HeatCones

open Set TopologicalSpace Topology Filter Manifold Causality Bundle

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {e : F}

/-- The vectors `(τ, y) ≠ 0` with `|τ - c ⟨e, y⟩| ≤ a ⟨e, y⟩` and `|y| ≤ 2 ⟨e, y⟩`. -/
def tiltCone (e : F) (c a : ℝ) : Set (ℝ × F) := {w | w ≠ 0 ∧ |w.1 - c * inner ℝ e w.2| ≤ a * inner ℝ e w.2 ∧ ‖w.2‖ ≤ 2 * inner ℝ e w.2}

theorem tiltCone_inner_pos {c a : ℝ} {w : ℝ × F} (hw : w ∈ tiltCone e c a) : 0 < inner ℝ e w.2 := by
  obtain ⟨h0, h1, h2⟩ := hw
  refine lt_of_le_of_ne (by linarith [norm_nonneg w.2]) fun h => h0 ?_
  rw [← h, mul_zero, mul_zero, sub_zero] at h1
  rw [← h, mul_zero] at h2
  exact Prod.ext (abs_nonpos_iff.1 h1) (norm_le_zero_iff.1 h2)

theorem tiltCone_zero (c a : ℝ) {w : ℝ × F} (hw : w = 0) :
    |w.1 - c * inner ℝ e w.2| ≤ a * inner ℝ e w.2 ∧ ‖w.2‖ ≤ 2 * inner ℝ e w.2 := by
  subst hw; simp

theorem tiltCone_regular (c a : ℝ) : IsRegularCone (tiltCone e c a) :=
  ⟨(innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ F), fun _ hw => tiltCone_inner_pos hw⟩

theorem tiltCone_isCone (c a : ℝ) : IsCone (tiltCone e c a) where
  smul k w hk hw := by
    obtain ⟨h0, h1, h2⟩ := hw
    refine ⟨smul_ne_zero hk.ne' h0, ?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right]
      rw [show k * w.1 - c * (k * inner ℝ e w.2) = k * (w.1 - c * inner ℝ e w.2) by ring, abs_mul, abs_of_pos hk]
      calc k * |w.1 - c * inner ℝ e w.2| ≤ k * (a * inner ℝ e w.2) := mul_le_mul_of_nonneg_left h1 hk.le
        _ = a * (k * inner ℝ e w.2) := by ring
    · simp only [Prod.smul_snd, real_inner_smul_right]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      calc k * ‖w.2‖ ≤ k * (2 * inner ℝ e w.2) := mul_le_mul_of_nonneg_left h2 hk.le
        _ = 2 * (k * inner ℝ e w.2) := by ring
  add v w hv hw := by
    have h1 := tiltCone_inner_pos hv
    have h2 := tiltCone_inner_pos hw
    refine ⟨fun h => ?_, ?_, ?_⟩
    · have h3 : inner ℝ e (v + w).2 = 0 := by rw [h]; simp
      rw [Prod.snd_add, inner_add_right] at h3
      linarith
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      rw [show v.1 + w.1 - c * (inner ℝ e v.2 + inner ℝ e w.2) = (v.1 - c * inner ℝ e v.2) + (w.1 - c * inner ℝ e w.2) by ring]
      linarith [abs_add_le (v.1 - c * inner ℝ e v.2) (w.1 - c * inner ℝ e w.2), hv.2.1, hw.2.1]
    · simp only [Prod.snd_add, inner_add_right]
      linarith [norm_add_le v.2 w.2, hv.2.2, hw.2.2]

/-- **The cone contains a horizontal vector iff `|c| ≤ a`.** -/
theorem tiltCone_horizontal_iff (he : ‖e‖ = 1) {c a : ℝ} : (∃ w ∈ tiltCone e c a, w.1 = 0) ↔ |c| ≤ a := by
  constructor
  · rintro ⟨w, hw, h0⟩
    have h1 := tiltCone_inner_pos hw
    have h2 := hw.2.1
    rw [h0, zero_sub, abs_neg, abs_mul, abs_of_pos h1] at h2
    exact le_of_mul_le_mul_right h2 h1
  · intro h
    have h1 : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    refine ⟨(0, e), ⟨fun h0 => ?_, ?_, ?_⟩, rfl⟩
    · have h2 : e = 0 := congrArg Prod.snd h0
      rw [h2, norm_zero] at he
      exact zero_ne_one he
    · simpa [he] using h
    · simp only [h1, he]; norm_num

section Field

variable (e) (c a : ℝ × F → ℝ) (hc : Continuous c) (ha : Continuous a)

/-- **The closed cone field of the cones `tiltCone e (c p) (a p)`**, without timelike vectors. -/
noncomputable def tiltPair : ConePair (ℝ × F) (ℝ × F) := .ofClosed
  { carrier := {q | (q.2 : ℝ × F) ∈ tiltCone e (c q.1) (a q.1)}
    isCone := fun p => tiltCone_isCone (c p) (a p)
    full_or_regular := fun p => Or.inr (tiltCone_regular (c p) (a p))
    isClosed := by
      have h1 : Continuous fun q : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F) => (q.2 : ℝ × F) := continuous_snd_tangent
      have h2 : Continuous fun q : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F) => q.1 := FiberBundle.continuous_proj (ℝ × F) (TangentSpace 𝓘(ℝ, ℝ × F))
      have h3 : Continuous fun q : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F) => (inner ℝ e (q.2 : ℝ × F).2 : ℝ) :=
        continuous_const.inner (continuous_snd.comp h1)
      have h4 : {q : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F) | (q.2 : ℝ × F) ∈ tiltCone e (c q.1) (a q.1)} ∪ zeroVec (ℝ × F) (ℝ × F) =
          {q | |(q.2 : ℝ × F).1 - c q.1 * inner ℝ e (q.2 : ℝ × F).2| ≤ a q.1 * inner ℝ e (q.2 : ℝ × F).2 ∧
            ‖(q.2 : ℝ × F).2‖ ≤ 2 * inner ℝ e (q.2 : ℝ × F).2} := by
        ext q
        constructor
        · rintro (h | h)
          · exact h.2
          · exact tiltCone_zero _ _ h
        · intro h
          by_cases h0 : (q.2 : ℝ × F) = 0
          · exact Or.inr h0
          · exact Or.inl ⟨h0, h⟩
      rw [h4]
      exact (isClosed_le ((continuous_fst.comp h1).sub ((hc.comp h2).mul h3)).abs ((ha.comp h2).mul h3)).inter
        (isClosed_le (continuous_snd.comp h1).norm (continuous_const.mul h3)) }

theorem mem_tiltPair {p w : ℝ × F} : w ∈ coneAt (tiltPair e c a hc ha).causal.carrier p ↔ w ∈ tiltCone e (c p) (a p) := Iff.rfl

theorem tiltPair_regular (p : ℝ × F) : IsRegularCone (coneAt (tiltPair e c a hc ha).causal.carrier p) :=
  show IsRegularCone (V := ℝ × F) (tiltCone e (c p) (a p)) from tiltCone_regular _ _

variable [FiniteDimensional ℝ F]

/-- **The cones of axis `c` and of half-width `a` dominate the equation of heat, at any solution, iff `|c| ≤ a` everywhere.** -/
theorem tiltPair_dominates_iff (he : ‖e‖ = 1) {u : ℝ × F → ℝ} (hu : (heatEq F).IsSolution u) :
    (tiltPair e c a hc ha).causality.Dominates (heatEq F) u ↔ ∀ p, |c p| ≤ a p := by
  haveI : Nontrivial F := ⟨⟨e, 0, fun h => by rw [h, norm_zero] at he; exact zero_ne_one he⟩⟩
  exact (dominates_iff_horizontal (tiltPair_regular e c a hc ha) hu).trans (forall_congr' fun p => tiltCone_horizontal_iff (c := c p) (a := a p) he)

end Field

/-! ### Cones which turn with the time -/

variable (e) in
/-- **Cones which turn with the time**: the slopes `τ / ⟨e, y⟩` at `(t, x)` are between `sin t - 1` and `sin t + 1`. -/
noncomputable def waveCones : ConePair (ℝ × F) (ℝ × F) :=
  tiltPair e (fun p => Real.sin p.1) (fun _ => 1) (Real.continuous_sin.comp continuous_fst) continuous_const

/-- The vectors `(k, e)` of the cone at `p`. -/
theorem mem_waveCones (he : ‖e‖ = 1) {p : ℝ × F} {k : ℝ} : ((k, e) : ℝ × F) ∈ coneAt (waveCones e).causal.carrier p ↔ |k - Real.sin p.1| ≤ 1 := by
  have h1 : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  refine (mem_tiltPair (F := F) ..).trans ⟨fun h => by simpa [he] using h.2.1, fun h => ⟨fun h0 => ?_, by simpa [he] using h, ?_⟩⟩
  · have h2 : e = 0 := congrArg Prod.snd h0
    rw [h2, norm_zero] at he
    exact zero_ne_one he
  · simp only [h1, he]; norm_num

/-- **This cone field, which varies with the point, dominates the equation of heat on `ℝ × F`.** -/
theorem waveCones_dominates [FiniteDimensional ℝ F] (he : ‖e‖ = 1) : (waveCones e).causality.DominatesEquation (heatEq F) := fun _ hu =>
  (tiltPair_dominates_iff e _ _ _ _ he hu).2 fun _ => abs_le.2 ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

/-- No fibre is contained in a half-line. -/
theorem waveCones_not_ray (he : ‖e‖ = 1) (p v : ℝ × F) : ¬ ∀ w : ℝ × F, w ∈ coneAt (waveCones e).causal.carrier p → w ∈ rayCone v := fun h => by
  obtain ⟨k, hk, h1⟩ := h _ ((mem_waveCones he (p := p) (k := Real.sin p.1 + 1)).2 (by simp))
  obtain ⟨l, hl, h2⟩ := h _ ((mem_waveCones he (p := p) (k := Real.sin p.1)).2 (by simp))
  have e1 : e = k • v.2 := congrArg Prod.snd h1
  have e2 : e = l • v.2 := congrArg Prod.snd h2
  have hv : v.2 ≠ 0 := fun h0 => by rw [e1, h0, smul_zero, norm_zero] at he; exact zero_ne_one he
  have hkl : k = l := smul_left_injective ℝ hv (e1.symm.trans e2)
  have e3 : Real.sin p.1 + 1 = k * v.1 := congrArg Prod.fst h1
  have e4 : Real.sin p.1 = l * v.1 := congrArg Prod.fst h2
  rw [hkl] at e3
  linarith

/-- The field is not constant: the cone at `(0, x)` is not the cone at `(π/2, x)`. At `(0, x)` it contains vectors of both time directions. -/
theorem waveCones_not_constant (he : ‖e‖ = 1) (x : F) :
    ((1, e) : ℝ × F) ∈ coneAt (waveCones e).causal.carrier (0, x) ∧ ((-1, e) : ℝ × F) ∈ coneAt (waveCones e).causal.carrier (0, x) ∧
      ((-1, e) : ℝ × F) ∉ coneAt (waveCones e).causal.carrier (Real.pi / 2, x) := by
  refine ⟨(mem_waveCones he).2 (by simp), (mem_waveCones he).2 (by simp), fun h => ?_⟩
  have := (mem_waveCones he).1 h
  rw [Real.sin_pi_div_two] at this
  norm_num at this

/-! ### Cones with a horizontal vector at some points only -/

variable (e) in
/-- The slopes `τ / ⟨e, y⟩` at `(t, x)` are between `t - 1` and `t + 1`. -/
noncomputable def tiltCones : ConePair (ℝ × F) (ℝ × F) := tiltPair e (fun p => p.1) (fun _ => 1) continuous_fst continuous_const

/-- **The cones at the points with `|t| ≤ 1` contain a horizontal vector, and the causality dominates the equation of heat at no solution**:
one cone without horizontal vector is enough. -/
theorem tiltCones_not_dominates [FiniteDimensional ℝ F] (he : ‖e‖ = 1) :
    (∀ p : ℝ × F, |p.1| ≤ 1 → ∃ w : ℝ × F, w ∈ coneAt (tiltCones e).causal.carrier p ∧ w.1 = 0) ∧
      ∀ u : ℝ × F → ℝ, (heatEq F).IsSolution u → ¬ (tiltCones e).causality.Dominates (heatEq F) u := by
  refine ⟨fun p hp => (tiltCone_horizontal_iff he).2 hp, fun u hu h => ?_⟩
  have : |((2, 0) : ℝ × F).1| ≤ 1 := (tiltPair_dominates_iff e _ _ _ _ he hu).1 h (2, 0)
  norm_num at this

/-- Two solutions on `ℝ × F`, equal for `t ≤ 0`, and different. -/
theorem two_solutions [FiniteDimensional ℝ F] (he : ‖e‖ = 1) : ∃ u v : ℝ × F → ℝ, (heatEq F).IsSolution u ∧ (heatEq F).IsSolution v ∧
    (∀ p : ℝ × F, p.1 ≤ 0 → u p = v p) ∧ u ≠ v := by
  obtain ⟨h, h1, h2, h3⟩ := exists_planeTychonoff he 0
  exact ⟨h, fun _ => 0, localEquation_isSolution_iff.2 h1, heatEq_isSolution_zero, h2, fun h0 => h3 (by rw [h0]; simp)⟩

end Causal.HeatCones
