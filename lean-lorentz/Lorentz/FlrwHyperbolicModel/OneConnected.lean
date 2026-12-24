import Lorentz.FlrwHyperbolicModel.Space

/-!
# FLRW spacetimes with `K = -1` are future one-connected

Programme target T-loc-flrw-hyperbolic-model (`programme/roadmap.toml`; layer 3, model `flrw`), part 2. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

> (Prop 3.1, `:477–478`) Let d ≥ 2. Any (d + 1)-dimensional FLRW spacetime as defined in the introduction is future one-connected.

* **`flrw_hyp_isFutureOneConnected`**: `K = -1`: `J × ℍ` with `-dt² + a(t)² h`, `J` an open set of times, `a > 0` **continuous**; curves and homotopies piecewise of class C^k, every `k ≠ 0` and `∞`.
* `timelikeHomotopic_of_fst_eq_hyp`: over any base `B`, two timelike curves of `(B × ℍ, g_B + r² h)` with the same ends and the same projection to `B` are timelike homotopic.
* **`norm_hypRoot_derivWithin_hypMix_le`**: the point `hypMix u x y` of the geodesic from `x` to `y`, the projection to the hyperboloid of `(1 - u) ι(x) + u ι(y)`, moves at a speed at most the greater of those of
  `x` and `y`.

## The proof, and the printed one

The paper passes to `-dτ² + g_K` and contracts a curve by the exponential map (`:481–532`). Here `t` is a clock (`TimeOrientation.isFutureOneConnected_of_clock`) and two curves with the same `t` are joined along the geodesics
between their points. **No conformal change is used**, so the regularity of `a` does not enter: `hypMix` is smooth, and the curves of the homotopy are as regular as the given ones. The map to the light cone is of class C³
only for `a` of class C², and would give piecewise C³ curves.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `a : (0, ∞) → (0, ∞)` twice continuously differentiable (`:115–117`) | ⚠ weakened: continuous |
| `a(t) → 0` for `t → 0` | ⚠ weakened: not used |
| with or without particle horizons (`:479–480`) | ✓ no condition on `∫ dt/a` |
| `d ≥ 2` | ⚠ weakened: every `d`, infinite dimension included |
| `(0, ∞)` | ⚠ weakened: any open set of times |
| piecewise smooth curves, and homotopies through such curves (Definition 2.7) | ✓ `k = ∞` |

## SCOPE (disclosed)

* ETT's future one-connectedness is in `FlrwHyperbolicModel.Causal`.
* That `u ↦ hypMix u x y` runs along the geodesic is said, not proved; nothing uses it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The point between two points of hyperbolic space -/

/-- The point `(1 - u) ι(x) + u ι(y)` of the cone over the hyperboloid. -/
def hypChord (u : ℝ) (x y : V) : ℝ × V := ((1 - u) * hypW x + u * hypW y, (1 - u) • x + u • y)

/-- Its Lorentzian norm. -/
def hypChordNorm (u : ℝ) (x y : V) : ℝ := √((hypChord u x y).1 ^ 2 - ‖(hypChord u x y).2‖ ^ 2)

/-- **The projection to the hyperboloid of a point of the chord from `x` to `y`.** -/
def hypMix (u : ℝ) (x y : V) : V := (hypChordNorm u x y)⁻¹ • (hypChord u x y).2

theorem hypChord_radicand (u : ℝ) (x y : V) : (hypChord u x y).1 ^ 2 - ‖(hypChord u x y).2‖ ^ 2 = (1 - u) ^ 2 + u ^ 2 + 2 * u * (1 - u) * hypCosh x y := by
  have h1 := hypW_sq x
  have h2 := hypW_sq y
  simp only [hypChord, hypCosh]
  rw [← real_inner_self_eq_norm_sq, inner_add_add_self]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm x y]
  linear_combination (1 - u) ^ 2 * h1 + u ^ 2 * h2

section Unit

variable {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (x y : V)
include hu

theorem one_le_radicand : 1 ≤ (hypChord u x y).1 ^ 2 - ‖(hypChord u x y).2‖ ^ 2 := by
  rw [hypChord_radicand]
  nlinarith [mul_nonneg (mul_nonneg hu.1 (sub_nonneg.2 hu.2)) (sub_nonneg.2 (one_le_hypCosh x y))]

theorem hypChordNorm_pos : 0 < hypChordNorm u x y := Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_radicand hu x y))

theorem hypChordNorm_sq : hypChordNorm u x y ^ 2 = (hypChord u x y).1 ^ 2 - ‖(hypChord u x y).2‖ ^ 2 :=
  Real.sq_sqrt (zero_le_one.trans (one_le_radicand hu x y))

theorem hypChord_fst_pos : 0 < (hypChord u x y).1 := by
  have h1 := one_le_hypW x
  have h2 := one_le_hypW y
  change 0 < (1 - u) * hypW x + u * hypW y
  nlinarith [hu.1, hu.2, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hu.2), mul_le_mul_of_nonneg_left h2 hu.1]

theorem hypW_hypMix : hypW (hypMix u x y) = (hypChord u x y).1 / hypChordNorm u x y := by
  have hq := hypChordNorm_pos hu x y
  have h1 : 1 + ‖hypMix u x y‖ ^ 2 = ((hypChord u x y).1 / hypChordNorm u x y) ^ 2 := by
    rw [hypMix, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hq.le, div_pow]
    have := hypChordNorm_sq hu x y
    field_simp
    linarith
  rw [hypW, h1, Real.sqrt_sq (div_nonneg (hypChord_fst_pos hu x y).le hq.le)]

/-- The projection of `dι_x b` to the tangent space at the point `hypMix u x y`: its square. -/
theorem hypForm_hypMix (b : V) : hypForm (hypMix u x y) (b + (u * minkowskiForm V (hypTan x b) (hypPoint y) / hypChordNorm u x y ^ 2) • (hypChord u x y).2)
      (b + (u * minkowskiForm V (hypTan x b) (hypPoint y) / hypChordNorm u x y ^ 2) • (hypChord u x y).2) =
    hypForm x b b + (u * minkowskiForm V (hypTan x b) (hypPoint y)) ^ 2 / hypChordNorm u x y ^ 2 := by
  have hq := (hypChordNorm_pos hu x y).ne'
  have hN := (hypChord_fst_pos hu x y).ne'
  have hWx := (hypW_pos x).ne'
  have h1 := hypChordNorm_sq hu x y
  -- `m = -v₀ N₀ + (n, b)`
  have h2 : u * minkowskiForm V (hypTan x b) (hypPoint y) = -((hypW x)⁻¹ * inner ℝ x b * (hypChord u x y).1) + inner ℝ (hypChord u x y).2 b := by
    rw [minkowskiForm_apply]
    simp only [hypTan_apply, hypPoint, hypChord, inner_add_left, inner_smul_left, conj_trivial, real_inner_comm y b]
    field_simp
    ring
  set m := u * minkowskiForm V (hypTan x b) (hypPoint y) with hm
  set q := hypChordNorm u x y with hqdef
  set n := (hypChord u x y).2 with hn
  set N := (hypChord u x y).1 with hNdef
  have h3 : ‖n‖ ^ 2 = N ^ 2 - q ^ 2 := by linarith
  have h4 : inner ℝ n b = m + (hypW x)⁻¹ * inner ℝ x b * N := by linarith
  have h5 : hypForm x b b = ‖b‖ ^ 2 - ((hypW x)⁻¹ * inner ℝ x b) ^ 2 := by
    rw [hypForm_apply, ← hypW_sq, real_inner_self_eq_norm_sq]; field_simp
  rw [h5, hypForm_apply, ← hypW_sq, hypW_hypMix hu]
  have h6 : hypMix u x y = q⁻¹ • n := rfl
  rw [h6]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm n b]
  rw [h3, h4]
  change _ - _ / (N / q) ^ 2 = _
  field_simp
  ring

/-- **The projection of `b` is not longer than `((1 - u) + u C)/q` times `b`.** -/
theorem norm_hypRoot_hypMix_le (b : V) :
    ‖hypRoot (hypMix u x y) (b + (u * minkowskiForm V (hypTan x b) (hypPoint y) / hypChordNorm u x y ^ 2) • (hypChord u x y).2)‖ ≤
      ((1 - u) + u * hypCosh x y) / hypChordNorm u x y * ‖hypRoot x b‖ := by
  have hq := hypChordNorm_pos hu x y
  have hC := one_le_hypCosh x y
  have h0 : 0 ≤ (1 - u) + u * hypCosh x y := add_nonneg (sub_nonneg.2 hu.2) (mul_nonneg hu.1 (by linarith))
  refine le_of_sq_le_sq ?_ (mul_nonneg (div_nonneg h0 hq.le) (norm_nonneg _))
  rw [norm_hypRoot_sq, hypForm_hypMix hu, mul_pow (_ / _), div_pow, norm_hypRoot_sq]
  have h1 : minkowskiForm V (hypTan x b) (hypPoint y) ^ 2 ≤ hypForm x b b * (hypCosh x y ^ 2 - 1) := by
    rw [← hypForm_sub_smul, ← hypForm_sub_smul_self]; exact hypForm_mul_self_le _ _ _
  have h2 : hypChordNorm u x y ^ 2 = (1 - u) ^ 2 + u ^ 2 + 2 * u * (1 - u) * hypCosh x y := (hypChordNorm_sq hu x y).trans (hypChord_radicand u x y)
  have h3 := pow_pos hq 2
  rw [div_mul_eq_mul_div, ← sub_nonneg]
  have h4 : (1 - u + u * hypCosh x y) ^ 2 * hypForm x b b / hypChordNorm u x y ^ 2 -
      (hypForm x b b + (u * minkowskiForm V (hypTan x b) (hypPoint y)) ^ 2 / hypChordNorm u x y ^ 2) =
      u ^ 2 * (hypForm x b b * (hypCosh x y ^ 2 - 1) - minkowskiForm V (hypTan x b) (hypPoint y) ^ 2) / hypChordNorm u x y ^ 2 := by
    field_simp
    rw [h2]; ring
  rw [h4]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 h1)) h3.le

end Unit

theorem hypChord_swap (u : ℝ) (x y : V) : hypChord (1 - u) y x = hypChord u x y := by
  simp only [hypChord, sub_sub_cancel]; exact Prod.ext (add_comm _ _) (add_comm _ _)

theorem hypChordNorm_swap (u : ℝ) (x y : V) : hypChordNorm (1 - u) y x = hypChordNorm u x y := by rw [hypChordNorm, hypChord_swap, hypChordNorm]

theorem hypMix_swap (u : ℝ) (x y : V) : hypMix (1 - u) y x = hypMix u x y := by rw [hypMix, hypChord_swap, hypChordNorm_swap, hypMix]

@[simp] theorem hypMix_zero (x y : V) : hypMix 0 x y = x := by
  have h : hypChordNorm 0 x y = 1 := by rw [hypChordNorm, hypChord_radicand]; simp
  simp [hypMix, h, hypChord]

@[simp] theorem hypMix_one (x y : V) : hypMix 1 x y = y := by
  rw [← hypMix_swap, sub_self, hypMix_zero]

theorem hypMix_self (u : ℝ) (x : V) : hypMix u x x = x := by
  have h : hypChordNorm u x x = 1 := by rw [hypChordNorm, hypChord_radicand, hypCosh_self, Real.sqrt_eq_one]; ring
  rw [hypMix, h, inv_one, one_smul]
  simp only [hypChord]; module

theorem contDiffAt_hypMix {n : ℕ∞ω} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (x y : V) : ContDiffAt ℝ n (fun z : ℝ × V × V ↦ hypMix z.1 z.2.1 z.2.2) (u, x, y) := by
  have h1 : ContDiff ℝ n fun z : ℝ × V × V ↦ (hypChord z.1 z.2.1 z.2.2).1 :=
    ((contDiff_const.sub contDiff_fst).mul (contDiff_hypW.comp (contDiff_fst.comp contDiff_snd))).add (contDiff_fst.mul (contDiff_hypW.comp (contDiff_snd.comp contDiff_snd)))
  have h2 : ContDiff ℝ n fun z : ℝ × V × V ↦ (hypChord z.1 z.2.1 z.2.2).2 :=
    ((contDiff_const.sub contDiff_fst).smul (contDiff_fst.comp contDiff_snd)).add (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))
  have h3 : ContDiffAt ℝ n (fun z : ℝ × V × V ↦ hypChordNorm z.1 z.2.1 z.2.2) (u, x, y) :=
    ((h1.pow 2).sub ((contDiff_norm_sq ℝ).comp h2)).contDiffAt.sqrt (zero_lt_one.trans_le (one_le_radicand hu x y)).ne'
  exact (h3.inv (hypChordNorm_pos hu x y).ne').smul h2.contDiffAt

/-- **Along two curves of speed at most `R`, the point between them has speed at most `R`.** -/
theorem norm_hypRoot_derivWithin_hypMix_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {x y : ℝ → V} {b c : V} {J : Set ℝ} {t : ℝ} (hJ : UniqueDiffWithinAt ℝ J t)
    (hx : HasDerivWithinAt x b J t) (hy : HasDerivWithinAt y c J t) {R : ℝ} (hb : ‖hypRoot (x t) b‖ ≤ R) (hc : ‖hypRoot (y t) c‖ ≤ R) :
    ‖hypRoot (hypMix u (x t) (y t)) (derivWithin (fun s ↦ hypMix u (x s) (y s)) J t)‖ ≤ R := by
  have hq := hypChordNorm_pos hu (x t) (y t)
  have hq' := hq.ne'
  have hR : 0 ≤ R := (norm_nonneg _).trans hb
  -- the derivative
  have d0 : HasDerivWithinAt (fun s ↦ (hypChord u (x s) (y s)).1) ((1 - u) * (hypTan (x t) b).1 + u * (hypTan (y t) c).1) J t :=
    (((hasFDerivAt_hypW (x t)).comp_hasDerivWithinAt t hx).const_mul (1 - u)).add (((hasFDerivAt_hypW (y t)).comp_hasDerivWithinAt t hy).const_mul u)
  have d1 : HasDerivWithinAt (fun s ↦ (hypChord u (x s) (y s)).2) ((1 - u) • b + u • c) J t := (hx.const_smul (1 - u)).add (hy.const_smul u)
  set N := hypChord u (x t) (y t) with hN
  set q := hypChordNorm u (x t) (y t) with hqdef
  set m₁ := u * minkowskiForm V (hypTan (x t) b) (hypPoint (y t)) with hm₁
  set m₂ := (1 - u) * minkowskiForm V (hypTan (y t) c) (hypPoint (x t)) with hm₂
  have horth : ∀ z a : V, minkowskiForm V (hypTan z a) (hypPoint z) = 0 := fun z a ↦ by
    have := (hypW_pos z).ne'
    rw [minkowskiForm_apply]; simp only [hypTan_apply, hypPoint, real_inner_comm z a]; field_simp; ring
  have hsum : (1 - u) * m₁ + u * m₂ = -(((1 - u) * (hypTan (x t) b).1 + u * (hypTan (y t) c).1) * N.1) + inner ℝ N.2 ((1 - u) • b + u • c) := by
    have e1 := horth (x t) b
    have e2 := horth (y t) c
    rw [minkowskiForm_apply] at e1 e2
    rw [hm₁, hm₂, minkowskiForm_apply, minkowskiForm_apply]
    simp only [hypTan_apply, hypPoint, hN, hypChord, inner_add_right, inner_smul_right, real_inner_comm b, real_inner_comm c] at e1 e2 ⊢
    linear_combination (-(1 - u) ^ 2) * e1 - u ^ 2 * e2
  have hsq := hypChordNorm_sq hu (x t) (y t)
  have d2 : HasDerivWithinAt (fun s ↦ hypChordNorm u (x s) (y s)) (-((1 - u) * m₁ + u * m₂) / q) J t := by
    have h1 := ((d0.pow 2).sub d1.norm_sq).sqrt (zero_lt_one.trans_le (one_le_radicand hu (x t) (y t))).ne'
    refine h1.congr_deriv ?_
    rw [hsum]
    change _ / (2 * q) = _
    field_simp
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have d3 : HasDerivWithinAt (fun s ↦ hypMix u (x s) (y s))
      (((1 - u) / q) • (b + (m₁ / q ^ 2) • N.2) + (u / q) • (c + (m₂ / q ^ 2) • N.2)) J t := by
    refine ((d2.inv hq').smul d1).congr_deriv ?_
    have e : (fun s ↦ hypChordNorm u (x s) (y s))⁻¹ t = q⁻¹ := rfl
    rw [e, ← hqdef]
    match_scalars <;> field_simp
  rw [d3.derivWithin hJ, map_add, map_smul, map_smul]
  have b1 := norm_hypRoot_hypMix_le hu (x t) (y t) b
  have b2 := norm_hypRoot_hypMix_le (u := 1 - u) ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩ (y t) (x t) c
  rw [hypMix_swap, hypChordNorm_swap, hypChord_swap, hypCosh_comm (y t), sub_sub_cancel] at b2
  rw [← hqdef] at b1 b2
  have hC := one_le_hypCosh (x t) (y t)
  set C := hypCosh (x t) (y t)
  have a1 : 0 ≤ (1 - u + u * C) / q := div_nonneg (add_nonneg (sub_nonneg.2 hu.2) (mul_nonneg hu.1 (by linarith))) hq.le
  have a2 : 0 ≤ (u + (1 - u) * C) / q := div_nonneg (add_nonneg hu.1 (mul_nonneg (sub_nonneg.2 hu.2) (by linarith))) hq.le
  have k1 := b1.trans (mul_le_mul_of_nonneg_left hb a1)
  have k2 := b2.trans (mul_le_mul_of_nonneg_left hc a2)
  have g1 : 0 ≤ (1 - u) / q := div_nonneg (sub_nonneg.2 hu.2) hq.le
  have g2 : 0 ≤ u / q := div_nonneg hu.1 hq.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg g1, Real.norm_of_nonneg g2]
  refine (add_le_add (mul_le_mul_of_nonneg_left k1 g1) (mul_le_mul_of_nonneg_left k2 g2)).trans (le_of_eq ?_)
  have h2 : q ^ 2 = (1 - u) ^ 2 + u ^ 2 + 2 * u * (1 - u) * C := hsq.trans (hypChord_radicand u _ _)
  field_simp
  rw [h2]; ring

/-! ### Curves with a common projection, over any base -/

section Fibre

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type v} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) 1 B]
  {g : Metric E B} {r : B → ℝ} {hr : Continuous r} {hr0 : ∀ b, 0 < r b} {τ : TimeOrientation g} {m : ℕ∞ω}

/-- The future timelike segments of `g_B + r² h`, `h` the metric of hyperbolic space. -/
theorem isTimelikeSegment_hyp_iff (hm : m ≠ 0) {β : ℝ → B} {x : ℝ → V} {a b : ℝ} (hab : a < b) :
    (warpedTime (hypMetric V) hr hr0 τ).IsTimelikeSegment m (fun t ↦ (β t, x t)) a b ↔ τ.IsTimelikeSegment m β a b ∧ ContDiffOn ℝ m x (Icc a b) ∧ ∀ t ∈ Icc a b,
      r (β t) ^ 2 * ‖hypRoot (x t) (derivWithin x (Icc a b) t)‖ ^ 2 <
        -g.form (β t) (Metric.velocityOn (E := E) β (Icc a b) t) (Metric.velocityOn (E := E) β (Icc a b) t) := by
  rw [isTimelikeSegment_warped_iff hm hab, contMDiffOn_iff_contDiffOn]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [← velocityOn_eq_derivWithin, norm_hypRoot_sq]
  exact Iff.rfl

/-- **Two future-directed timelike curves of `(B × V, g_B + r² h)`, `h` the metric of hyperbolic space, with the same ends and the same projection to `B` are timelike homotopic**, along the geodesics between
their points. -/
theorem timelikeHomotopic_of_fst_eq_hyp (hm : m ≠ 0) {c₀ c₁ : ℝ → B × V} (h0 : (warpedTime (hypMetric V) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) c₀)
    (h1 : (warpedTime (hypMetric V) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) c₁) (ha : c₀ 0 = c₁ 0) (hb : c₀ 1 = c₁ 1)
    (hβ : ∀ s ∈ Icc (0 : ℝ) 1, (c₀ s).1 = (c₁ s).1) : (warpedTime (hypMetric V) hr hr0 τ).TimelikeHomotopic m c₀ c₁ := by
  have hc0 := ((TimeOrientation.isFutureDirectedCurve_iff hm).1 h0).2.continuousOn hm
  have hc1 := ((TimeOrientation.isFutureDirectedCurve_iff hm).1 h1).2.continuousOn hm
  have hend : ∀ (u s : ℝ), c₀ s = c₁ s → ((c₀ s).1, hypMix u (c₀ s).2 (c₁ s).2) = c₀ s := fun u s h ↦ Prod.ext rfl (by dsimp only; rw [← h, hypMix_self])
  refine TimeOrientation.timelikeHomotopic_of_segments hm h0 h1 (G := fun u s ↦ ((c₀ s).1, hypMix u (c₀ s).2 (c₁ s).2)) ?_ (fun u hu {x y} hxy hsub k0 k1 ↦ ?_)
    (fun u _ ↦ hend u 0 ha) (fun u _ ↦ hend u 1 hb) (fun s _ ↦ Prod.ext rfl (hypMix_zero _ _)) fun s hs ↦ Prod.ext (hβ s hs) (hypMix_one _ _)
  · have e0 : ContinuousOn (fun z : ℝ × ℝ ↦ c₀ z.2) (Icc 0 1 ×ˢ Icc 0 1) := hc0.comp continuousOn_snd fun z hz ↦ hz.2
    have e1 : ContinuousOn (fun z : ℝ × ℝ ↦ c₁ z.2) (Icc 0 1 ×ˢ Icc 0 1) := hc1.comp continuousOn_snd fun z hz ↦ hz.2
    refine (continuous_fst.comp_continuousOn e0).prodMk fun z hz ↦ ?_
    exact (contDiffAt_hypMix (n := 0) hz.1 (c₀ z.2).2 (c₁ z.2).2).continuousAt.comp_continuousWithinAt (f := fun z : ℝ × ℝ ↦ (z.1, (c₀ z.2).2, (c₁ z.2).2))
      (continuousWithinAt_fst.prodMk ((continuous_snd.comp_continuousOn e0 z hz).prodMk (continuous_snd.comp_continuousOn e1 z hz)))
  · have k1' : (warpedTime (hypMetric V) hr hr0 τ).IsTimelikeSegment m (fun s ↦ ((c₀ s).1, (c₁ s).2)) x y := k1.congr fun s hs ↦ Prod.ext (hβ s (hsub hs)) rfl
    obtain ⟨a1, a2, a3⟩ := (isTimelikeSegment_hyp_iff (β := fun s ↦ (c₀ s).1) (x := fun s ↦ (c₀ s).2) hm hxy).1 k0
    obtain ⟨-, b2, b3⟩ := (isTimelikeSegment_hyp_iff (β := fun s ↦ (c₀ s).1) (x := fun s ↦ (c₁ s).2) hm hxy).1 k1'
    refine (isTimelikeSegment_hyp_iff (β := fun s ↦ (c₀ s).1) (x := fun s ↦ hypMix u (c₀ s).2 (c₁ s).2) hm hxy).2
      ⟨a1, fun s hs ↦ (contDiffAt_hypMix hu (c₀ s).2 (c₁ s).2).comp_contDiffWithinAt (f := fun s : ℝ ↦ (u, (c₀ s).2, (c₁ s).2)) s
        (contDiffWithinAt_const.prodMk ((a2 s hs).prodMk (b2 s hs))), fun s hs ↦ ?_⟩
    have c1 := a3 s hs
    have c2 := b3 s hs
    have hr' := pow_pos (hr0 (c₀ s).1) 2
    have h3 := norm_hypRoot_derivWithin_hypMix_le hu (uniqueDiffOn_Icc hxy s hs) (a2.differentiableOn hm s hs).hasDerivWithinAt (b2.differentiableOn hm s hs).hasDerivWithinAt
      (le_max_left _ _) (le_max_right _ _)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) hr'.le).trans_lt ?_
    rcases max_choice ‖hypRoot (c₀ s).2 (derivWithin (fun s ↦ (c₀ s).2) (Icc x y) s)‖ ‖hypRoot (c₁ s).2 (derivWithin (fun s ↦ (c₁ s).2) (Icc x y) s)‖ with h | h <;> rw [h]
    exacts [c1, c2]

end Fibre

/-! ### FLRW metrics with `K = -1` -/

section Flrw

variable {J : Opens ℝ} {a : ℝ → ℝ} (ha : ContinuousOn a J) (ha0 : ∀ t ∈ J, 0 < a t) {k : ℕ∞}

/-- **Sbierski 2312.07443, Proposition 3.1, `K = -1`**: `J × ℍ` with `-dt² + a(t)² h` is future one-connected (Definition 2.7), for every positive continuous `a` on the open set `J` of times. -/
theorem flrw_hyp_isFutureOneConnected (hk : k ≠ 0) (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (flrwTime J (hypMetric V) ha ha0).IsFutureOneConnected k := by
  obtain ⟨h1, h2⟩ := flrw_clock (k := k) ha ha0 (hypMetric V)
  exact TimeOrientation.isFutureOneConnected_of_clock hk h1 h2 fun c₀ c₁ h0 h1 ha hb hf ↦
    timelikeHomotopic_of_fst_eq_hyp (by exact_mod_cast hk) h0 h1 ha hb fun s hs ↦ Subtype.ext (hf s hs)

end Flrw

end WarpedProduct

end Lorentz
