import Causal.Port.E0Strong
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Misner cone in polar coordinates: developments, cones, local relations

**No label is certified here**; assembled and scoped in
`Causal.Remarks.MisnerCone`.
Cited, unmarked: `cexemple:misner_tarentin` — `ETT.tex:1368`.

`Misner.MisnerCone β` is `ℝ × ℂ`: a point is `(y, T e^{iθ})`, `y` along the singular line `{T =
0}`. The developing map sends it, with an angle `θ`, to `(T cosh φ, T sinh φ, y)`, `φ = βθ/2π`
(`nullToMink_lift`); the metric read through it is `-dT² + T² dφ² + dy²` off the line, `φ` modulo
`β`. The coordinates `rad` (here `T`), `Polar` and `axis` of `ℝ × ℂ`, the cones `NullCone`,
`NullConeLt` and the segments `seg` are those of `Causal.E0`, which has the same underlying space
and other relations.

* `Le β x y`, `Lt β x y`: some developments of `x` and `y` are causally (chronologically) related
  in Minkowski space (`le_iff_minkowski`, `lt_iff_minkowski`), the winding being free; in polar
  form `T₁ ≤ T₂` and `(Δy)² + 2 T₁ T₂ (cosh Δφ - 1) ≤ (ΔT)²` (`le_iff_closed`).
* `T` does not decrease and `|Δy| ≤ ΔT` along `Le` (`Le.closed`): only `x` itself is `≼ x` when `x`
  is on the line (`Le.eq_of_axis`); `x ≼ y` iff `|y - y_x| ≤ T_y` (`le_axis_iff`).
* Straight segments of Minkowski space between developed points are curves of the cone
  (`curveOn_unlift_seg`).

Target `T-loc-misner-cone`. Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via
`lakefile.toml`.
-/

namespace Causal

open Set Filter Topology Function Complex
open scoped Real

namespace Misner

open E0 (rad rad_nonneg rad_eq_zero rad_pos continuous_rad axis Polar polar_arg NullCone NullConeLt
  nullCone_zero seg seg_zero seg_one seg_sub seg_mem_of_convex polar_add_arg_div nullToMink
  abs_le_abs_add_two_pi_mul abs_arg_sub_arg_le relOn isRelFamily_relOn curveOn_of_continuousOn)

/-- **The underlying space of the Misner cone**: a point is `(y, z)`, with `y` the coordinate along
the singular line and `z = T e^{iθ}`, `T ≥ 0` the proper time from the line. -/
abbrev MisnerCone (_β : ℝ) : Type := ℝ × ℂ

variable (β : ℝ) {x y z : ℝ × ℂ} {θ θ' θ₁ θ₂ θ₃ : ℝ} {P Q R : ℝ × ℝ × ℝ}

/-- The rapidity per unit of angle: `β / 2π`. -/
noncomputable def rate : ℝ := β / (2 * π)

theorem rate_mul_two_pi : rate β * (2 * π) = β := by
  unfold rate; field_simp

theorem rate_ne_zero [hβ : Fact (0 < β)] : rate β ≠ 0 :=
  div_ne_zero hβ.out.ne' (by positivity)

/-- **The development of `x` with angle `θ`**, in the null coordinates `(t + x₁, t − x₁, x₂)`:
`(T e^{φ}, T e^{−φ}, y)` with `φ = βθ/2π`, that is `(t, x₁, x₂) = (T cosh φ, T sinh φ, y)`
(`nullToMink_lift`). -/
noncomputable def lift (x : ℝ × ℂ) (θ : ℝ) : ℝ × ℝ × ℝ :=
  (rad x * Real.exp (rate β * θ), rad x * Real.exp (-(rate β * θ)), x.1)

theorem nullToMink_lift (x : ℝ × ℂ) (θ : ℝ) :
    nullToMink (lift β x θ) = (rad x * Real.cosh (rate β * θ),
      WithLp.toLp 2 ![rad x * Real.sinh (rate β * θ), x.1]) := by
  rw [E0.nullToMink_apply, Real.cosh_eq, Real.sinh_eq]
  refine Prod.ext (by simp only [lift]; ring) ?_
  ext i; fin_cases i
  · simp [lift]; ring
  · simp [lift]

/-- The product of the null coordinates of a difference of developments. -/
theorem lift_sub_key (x y : ℝ × ℂ) (θ₁ θ₂ : ℝ) :
    (lift β y θ₂ - lift β x θ₁).1 * (lift β y θ₂ - lift β x θ₁).2.1 =
      (rad y - rad x) ^ 2 - 2 * (rad x * rad y) * (Real.cosh (rate β * (θ₂ - θ₁)) - 1) := by
  simp only [lift, Prod.fst_sub, Prod.snd_sub]
  rw [Real.cosh_eq, mul_sub (rate β)]
  have e1 : Real.exp (rate β * θ₂ - rate β * θ₁) =
      Real.exp (rate β * θ₂) * Real.exp (-(rate β * θ₁)) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(rate β * θ₂ - rate β * θ₁)) =
      Real.exp (-(rate β * θ₂)) * Real.exp (rate β * θ₁) := by rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (rate β * θ₂) * Real.exp (-(rate β * θ₂)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e4 : Real.exp (rate β * θ₁) * Real.exp (-(rate β * θ₁)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [e1, e2]
  linear_combination (rad y) ^ 2 * e3 + (rad x) ^ 2 * e4

/-- The causal relation of two developed points, in polar coordinates. -/
def ClosedLe (x y : ℝ × ℂ) (δ : ℝ) : Prop :=
  rad x ≤ rad y ∧
    (y.1 - x.1) ^ 2 + 2 * (rad x * rad y) * (Real.cosh (rate β * δ) - 1) ≤ (rad y - rad x) ^ 2

/-- The chronological relation of two developed points, in polar coordinates. -/
def ClosedLt (x y : ℝ × ℂ) (δ : ℝ) : Prop :=
  rad x < rad y ∧
    (y.1 - x.1) ^ 2 + 2 * (rad x * rad y) * (Real.cosh (rate β * δ) - 1) < (rad y - rad x) ^ 2

theorem lift_mul (x : ℝ × ℂ) (θ : ℝ) :
    rad x * Real.exp (rate β * θ) * (rad x * Real.exp (-(rate β * θ))) = rad x ^ 2 := by
  have : Real.exp (rate β * θ) * Real.exp (-(rate β * θ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (rad x) ^ 2 * this

/-- Two pairs of non-negative numbers: from `a₁ ≤ a₂`, `b₁ ≤ b₂`, the products compare. -/
theorem rad_le_of_cone (h1 : 0 ≤ (lift β y θ₂ - lift β x θ₁).1)
    (h2 : 0 ≤ (lift β y θ₂ - lift β x θ₁).2.1) : rad x ≤ rad y := by
  simp only [lift, Prod.fst_sub, Prod.snd_sub] at h1 h2
  have hx := rad_nonneg x
  have hy := rad_nonneg y
  refine (sq_le_sq₀ hx hy).1 ?_
  rw [← lift_mul β x θ₁, ← lift_mul β y θ₂]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

/-- If `T₁ ≤ T₂` and the null coordinates of the difference have a non-negative product, they are
both non-negative. -/
theorem cone_nonneg (hr : rad x ≤ rad y)
    (h : 0 ≤ (lift β y θ₂ - lift β x θ₁).1 * (lift β y θ₂ - lift β x θ₁).2.1) :
    0 ≤ (lift β y θ₂ - lift β x θ₁).1 ∧ 0 ≤ (lift β y θ₂ - lift β x θ₁).2.1 := by
  have hx := rad_nonneg x
  have hy := rad_nonneg y
  have mx := lift_mul β x θ₁
  have my := lift_mul β y θ₂
  have ex := Real.exp_pos (rate β * θ₁)
  have ex' := Real.exp_pos (-(rate β * θ₁))
  have ey := Real.exp_pos (rate β * θ₂)
  have ey' := Real.exp_pos (-(rate β * θ₂))
  rcases hy.eq_or_lt with hy0 | hy0
  · have hx0 : rad x = 0 := le_antisymm (hy0 ▸ hr) hx
    simp [lift, ← hy0, hx0]
  simp only [lift, Prod.fst_sub, Prod.snd_sub] at h ⊢
  set a₁ := rad x * Real.exp (rate β * θ₁)
  set b₁ := rad x * Real.exp (-(rate β * θ₁))
  set a₂ := rad y * Real.exp (rate β * θ₂) with ha₂
  set b₂ := rad y * Real.exp (-(rate β * θ₂)) with hb₂
  have pa₂ : 0 < a₂ := by positivity
  have pb₂ : 0 < b₂ := by positivity
  have hsq : rad x ^ 2 ≤ rad y ^ 2 := pow_le_pow_left₀ hx hr 2
  constructor
  · by_contra hc
    have hc := not_le.1 hc
    have : b₂ - b₁ ≤ 0 := by
      by_contra h'
      nlinarith [mul_neg_of_neg_of_pos hc (not_le.1 h')]
    nlinarith [mul_lt_mul_of_pos_right (sub_neg.1 hc) pb₂]
  · by_contra hc
    have hc := not_le.1 hc
    have : a₂ - a₁ ≤ 0 := by
      by_contra h'
      nlinarith [mul_neg_of_pos_of_neg (not_le.1 h') hc]
    nlinarith [mul_lt_mul_of_pos_right (sub_neg.1 hc) pa₂]

/-- **The causal cone in polar coordinates.** -/
theorem nullCone_lift_iff (x y : ℝ × ℂ) (θ₁ θ₂ : ℝ) :
    NullCone (lift β y θ₂ - lift β x θ₁) ↔ ClosedLe β x y (θ₂ - θ₁) := by
  have key := lift_sub_key β x y θ₁ θ₂
  have hc : (lift β y θ₂ - lift β x θ₁).2.2 = y.1 - x.1 := rfl
  constructor
  · rintro ⟨ha, hb, hq⟩
    rw [hc, key] at hq
    exact ⟨rad_le_of_cone β ha hb, by linarith⟩
  · rintro ⟨hr, hq⟩
    have h0 : 0 ≤ (lift β y θ₂ - lift β x θ₁).1 * (lift β y θ₂ - lift β x θ₁).2.1 := by
      rw [key]; nlinarith [sq_nonneg (y.1 - x.1)]
    obtain ⟨ha, hb⟩ := cone_nonneg β hr h0
    exact ⟨ha, hb, by rw [hc, key]; linarith⟩

/-- **The chronological cone in polar coordinates.** -/
theorem nullConeLt_lift_iff (x y : ℝ × ℂ) (θ₁ θ₂ : ℝ) :
    NullConeLt (lift β y θ₂ - lift β x θ₁) ↔ ClosedLt β x y (θ₂ - θ₁) := by
  have key := lift_sub_key β x y θ₁ θ₂
  have hc : (lift β y θ₂ - lift β x θ₁).2.2 = y.1 - x.1 := rfl
  constructor
  · intro h
    have hle := (nullCone_lift_iff β x y θ₁ θ₂).1 h.nullCone
    have hq := h.2
    rw [hc, key] at hq
    refine ⟨lt_of_le_of_ne hle.1 fun he => ?_, by linarith⟩
    rw [he] at hq
    have h1 : 0 ≤ 2 * (rad y * rad y) * (Real.cosh (rate β * (θ₂ - θ₁)) - 1) :=
      mul_nonneg (by have := rad_nonneg y; positivity) (by linarith [Real.one_le_cosh (rate β *
          (θ₂ - θ₁))])
    nlinarith [sq_nonneg (y.1 - x.1)]
  · rintro ⟨hr, hq⟩
    have h0 : 0 < (lift β y θ₂ - lift β x θ₁).1 * (lift β y θ₂ - lift β x θ₁).2.1 := by
      rw [key]; nlinarith [sq_nonneg (y.1 - x.1)]
    obtain ⟨ha, hb⟩ := cone_nonneg β hr.le h0.le
    exact ⟨lt_of_le_of_ne hb fun he => by rw [← he, mul_zero] at h0; exact h0.false,
      by rw [hc, key]; linarith⟩

/-! ### The inverse of the development -/

/-- **The inverse of the development** on the future `{a > 0, b > 0}` of the line, and on the line
`{a = b = 0}`: `(a, b, c) ↦ (c, √(ab) e^{iθ})`, `θ` the angle of rapidity `½ log (a/b)`. -/
noncomputable def unlift (R : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (R.2.2, (Real.sqrt (R.1 * R.2.1) : ℂ) * cexp (↑(Real.log (R.1 / R.2.1) / (2 * rate β)) * I))

/-- The developed points: the chronological future of the line, and the line. -/
def Adm (R : ℝ × ℝ × ℝ) : Prop := (0 < R.1 ∧ 0 < R.2.1) ∨ (R.1 = 0 ∧ R.2.1 = 0)

variable {β}

theorem adm_lift (x : ℝ × ℂ) (θ : ℝ) : Adm (lift β x θ) := by
  rcases (rad_nonneg x).lt_or_eq with h | h
  · exact Or.inl ⟨by simp only [lift]; positivity, by simp only [lift]; positivity⟩
  · right; simp [lift, ← h]

theorem rad_unlift : rad (unlift β R) = Real.sqrt (R.1 * R.2.1) := by
  simp only [rad, unlift, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_exp_ofReal_mul_I, mul_one]

theorem polar_unlift : Polar (unlift β R) (Real.log (R.1 / R.2.1) / (2 * rate β)) := by
  unfold E0.Polar; rw [rad_unlift]; rfl

section Inverse

variable [Fact (0 < β)]

theorem unlift_lift (hx : Polar x θ) : unlift β (lift β x θ) = x := by
  have hk := rate_ne_zero β
  simp only [unlift, lift]
  rw [lift_mul, Real.sqrt_sq (rad_nonneg x)]
  refine Prod.ext rfl ?_
  rcases (rad_nonneg x).lt_or_eq with hr | hr
  · have : rad x * Real.exp (rate β * θ) / (rad x * Real.exp (-(rate β * θ))) =
        Real.exp (2 * rate β * θ) := by
      rw [mul_div_mul_left _ _ hr.ne', ← Real.exp_sub]; ring_nf
    simp only [this, Real.log_exp]
    rw [show 2 * rate β * θ / (2 * rate β) = θ by field_simp]
    exact hx.symm
  · have hx0 : x.2 = 0 := rad_eq_zero.1 hr.symm
    simp [← hr, hx0]

theorem lift_unlift (hR : Adm R) :
    lift β (unlift β R) (Real.log (R.1 / R.2.1) / (2 * rate β)) = R := by
  have hk := rate_ne_zero β
  simp only [lift, rad_unlift]
  rcases hR with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have e : rate β * (Real.log (R.1 / R.2.1) / (2 * rate β)) = Real.log (R.1 / R.2.1) / 2 := by
      field_simp
    have hs : Real.exp (Real.log (R.1 / R.2.1) / 2) = Real.sqrt (R.1 / R.2.1) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos ha hb)]; ring_nf
    rw [e, Real.exp_neg, hs]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only
      rw [← Real.sqrt_mul (by positivity)]
      rw [show R.1 * R.2.1 * (R.1 / R.2.1) = R.1 ^ 2 by field_simp, Real.sqrt_sq ha.le]
    · simp only
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      rw [show R.1 * R.2.1 * (R.1 / R.2.1)⁻¹ = R.2.1 ^ 2 by field_simp, Real.sqrt_sq hb.le]
  · obtain ⟨a, b, c⟩ := R
    simp only at ha hb
    subst ha hb
    simp [unlift]

end Inverse

theorem adm_seg (hP : Adm P) (hQ : Adm Q) (hPQ : NullCone (Q - P)) {s : ℝ} (hs : 0 ≤ s) :
    Adm (seg P Q s) := by
  obtain ⟨ha, hb, -⟩ := hPQ
  simp only [Prod.snd_sub, Prod.fst_sub] at ha hb
  unfold Adm
  rw [E0.seg_fst, E0.seg_snd_fst]
  rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; constructor <;> nlinarith
  · rw [h1, h2]
    simp only [sub_zero, zero_add]
    rcases hs.eq_or_lt with hs | hs
    · right; simp [← hs]
    rcases hQ with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; exact ⟨by positivity, by positivity⟩
    · right; simp [h3, h4]

theorem continuousAt_unlift (h1 : R.1 ≠ 0) (h2 : R.2.1 ≠ 0) : ContinuousAt (unlift β) R := by
  unfold unlift
  have hl : ContinuousAt (fun R : ℝ × ℝ × ℝ => Real.log (R.1 / R.2.1) / (2 * rate β)) R :=
    ((continuousAt_fst.div continuousAt_snd.fst h2).log (div_ne_zero h1 h2)).div_const _
  have hs : ContinuousAt (fun R : ℝ × ℝ × ℝ => Real.sqrt (R.1 * R.2.1)) R :=
    (Real.continuous_sqrt.comp (continuous_fst.mul continuous_snd.fst)).continuousAt
  refine ContinuousAt.prodMk continuousAt_snd.snd ?_
  refine (Complex.continuous_ofReal.continuousAt.comp hs).mul ?_
  exact Complex.continuous_exp.continuousAt.comp
    ((Complex.continuous_ofReal.continuousAt.comp hl).mul continuousAt_const)

theorem continuousOn_unlift_seg (hP : Adm P) (hPQ : NullCone (Q - P)) :
    ContinuousOn (fun s => unlift β (seg P Q s)) (Icc 0 1) := by
  have hseg : Continuous (seg P Q) := by unfold E0.seg; fun_prop
  rcases hP with hP | ⟨h1, h2⟩
  · intro s hs
    have hpos : 0 < (seg P Q s).1 ∧ 0 < (seg P Q s).2.1 := by
      obtain ⟨ha, hb, -⟩ := hPQ
      simp only [Prod.snd_sub, Prod.fst_sub] at ha hb
      rw [E0.seg_fst, E0.seg_snd_fst]
      constructor <;> nlinarith [hs.1, hP.1, hP.2]
    exact ((continuousAt_unlift hpos.1.ne' hpos.2.ne').comp
      hseg.continuousAt).continuousWithinAt
  · set g : ℝ → ℝ × ℂ := fun s => (P.2.2 + s * (Q.2.2 - P.2.2),
      ((s * Real.sqrt (Q.1 * Q.2.1) : ℝ) : ℂ) *
        cexp (↑(Real.log (Q.1 / Q.2.1) / (2 * rate β)) * I)) with hg
    have hgc : Continuous g := by rw [hg]; fun_prop
    refine hgc.continuousOn.congr fun s hs => ?_
    simp only [hg, unlift, E0.seg_fst, E0.seg_snd_fst, E0.seg_snd_snd, h1, h2, sub_zero, zero_add]
    rw [show s * Q.1 * (s * Q.2.1) = s ^ 2 * (Q.1 * Q.2.1) by ring, Real.sqrt_mul (sq_nonneg s),
      Real.sqrt_sq hs.1]
    rcases hs.1.eq_or_lt with hs0 | hs0
    · simp [← hs0]
    · rw [mul_div_mul_left _ _ hs0.ne']

/-! ### Local lifts off the line -/

variable (β) in
/-- The local lift at `y` off the line: the development with the angle continuing `arg z_y`. -/
noncomputable def locLift (y w : ℝ × ℂ) : ℝ × ℝ × ℝ := lift β w (arg y.2 + arg (w.2 / y.2))

theorem locLift_self (hy : y.2 ≠ 0) : locLift β y y = lift β y (arg y.2) := by
  simp [locLift, div_self hy]

variable (β) in
theorem continuous_lift_uncurry : Continuous fun p : (ℝ × ℂ) × ℝ => lift β p.1 p.2 := by
  unfold lift E0.rad; fun_prop

theorem continuousAt_locLift (hy : y.2 ≠ 0) : ContinuousAt (locLift β y) y := by
  have harg : ContinuousAt (fun w : ℝ × ℂ => arg (w.2 / y.2)) y := by
    have h1 : y.2 / y.2 ∈ Complex.slitPlane := by rw [div_self hy]; exact Complex.one_mem_slitPlane
    have hf : ContinuousAt (fun w : ℝ × ℂ => w.2 / y.2) y := continuousAt_snd.div_const _
    exact ContinuousAt.comp (f := fun w : ℝ × ℂ => w.2 / y.2) (Complex.continuousAt_arg h1) hf
  exact (continuous_lift_uncurry β).continuousAt.comp
    (continuousAt_id.prodMk (continuousAt_const.add harg))

/-! ### The local relations -/

variable (β) in
/-- **`x ≼ y` in the Misner cone**: some developments of `x` and `y` are causally related in
Minkowski space (`le_iff_minkowski`); the winding is free. -/
def Le (x y : ℝ × ℂ) : Prop :=
  ∃ θ₁ θ₂, Polar x θ₁ ∧ Polar y θ₂ ∧ NullCone (lift β y θ₂ - lift β x θ₁)

variable (β) in
/-- **`x ≺ y` in the Misner cone**: some developments are chronologically related. -/
def Lt (x y : ℝ × ℂ) : Prop :=
  ∃ θ₁ θ₂, Polar x θ₁ ∧ Polar y θ₂ ∧ NullConeLt (lift β y θ₂ - lift β x θ₁)

theorem le_iff_minkowski : Le β x y ↔ ∃ θ₁ θ₂, Polar x θ₁ ∧ Polar y θ₂ ∧
    (minkowski 2).le ⊤ (nullToMink (lift β x θ₁)) (nullToMink (lift β y θ₂)) := by
  simp only [Le, ← E0.nullCone_sub_iff_le]

theorem lt_iff_minkowski : Lt β x y ↔ ∃ θ₁ θ₂, Polar x θ₁ ∧ Polar y θ₂ ∧
    (minkowski 2).lt ⊤ (nullToMink (lift β x θ₁)) (nullToMink (lift β y θ₂)) := by
  simp only [Lt, ← E0.nullConeLt_sub_iff_lt]

theorem le_iff_closed : Le β x y ↔
    ∃ θ₁ θ₂, Polar x θ₁ ∧ Polar y θ₂ ∧ ClosedLe β x y (θ₂ - θ₁) := by
  simp only [Le, nullCone_lift_iff]

theorem lt_iff_closed : Lt β x y ↔
    ∃ θ₁ θ₂, Polar x θ₁ ∧ Polar y θ₂ ∧ ClosedLt β x y (θ₂ - θ₁) := by
  simp only [Lt, nullConeLt_lift_iff]

theorem Lt.le (h : Lt β x y) : Le β x y := by
  obtain ⟨θ₁, θ₂, h₁, h₂, h⟩ := h
  exact ⟨θ₁, θ₂, h₁, h₂, h.nullCone⟩

variable (β) in
theorem le_refl' (x : ℝ × ℂ) : Le β x x :=
  ⟨arg x.2, arg x.2, polar_arg x, polar_arg x, by rw [sub_self]; exact nullCone_zero⟩

theorem cross_nonneg (x y : ℝ × ℂ) (u : ℝ) :
    0 ≤ 2 * (rad x * rad y) * (Real.cosh u - 1) :=
  mul_nonneg (by have := rad_nonneg x; have := rad_nonneg y; positivity)
    (by linarith [Real.one_le_cosh u])

/-- Along `≼`: `T` does not decrease, and `|Δy| ≤ ΔT`. -/
theorem Le.closed (h : Le β x y) : rad x ≤ rad y ∧ |y.1 - x.1| ≤ rad y - rad x := by
  obtain ⟨θ₁, θ₂, -, -, hr, hq⟩ := le_iff_closed.1 h
  refine ⟨hr, abs_le_of_sq_le_sq ?_ (by linarith)⟩
  linarith [cross_nonneg x y (rate β * (θ₂ - θ₁))]

/-- Along `≺`: `T` increases, and `|Δy| < ΔT`. -/
theorem Lt.closed (h : Lt β x y) : rad x < rad y ∧ |y.1 - x.1| < rad y - rad x := by
  obtain ⟨θ₁, θ₂, -, -, hr, hq⟩ := lt_iff_closed.1 h
  refine ⟨hr, abs_lt_of_sq_lt_sq ?_ (by linarith)⟩
  linarith [cross_nonneg x y (rate β * (θ₂ - θ₁))]

/-- **Nothing but the point itself is `≼` a point of the line.** -/
theorem Le.eq_of_axis (h : Le β x y) (hy : y ∈ axis) : x = y := by
  obtain ⟨hr, hd⟩ := h.closed
  rw [rad_eq_zero.2 hy] at hr hd
  have hx : rad x = 0 := le_antisymm hr (rad_nonneg x)
  rw [hx, sub_zero, abs_nonpos_iff, sub_eq_zero] at hd
  exact Prod.ext hd.symm ((rad_eq_zero.1 hx).trans hy.symm)

theorem not_lt_axis (hy : y ∈ axis) : ¬ Lt β x y := fun h => by
  have := h.closed.1
  rw [rad_eq_zero.2 hy] at this
  exact absurd this (not_lt.2 (rad_nonneg x))

/-- Re-choosing the angle of the source off the line. -/
theorem Le.realign (h : Le β y z) (hy : Polar y θ) (hr : 0 < rad y) :
    ∃ θ', Polar z θ' ∧ NullCone (lift β z θ' - lift β y θ) := by
  obtain ⟨θ₂, θ₃, h₂, h₃, h⟩ := h
  obtain ⟨k, hk⟩ := h₂.eq_add_int hy hr
  refine ⟨θ₃ + 2 * π * k, h₃.add_int k, ?_⟩
  rw [nullCone_lift_iff] at h ⊢
  rwa [hk, show θ₃ + 2 * π * k - (θ₂ + 2 * π * k) = θ₃ - θ₂ by ring]

theorem Lt.realign (h : Lt β y z) (hy : Polar y θ) (hr : 0 < rad y) :
    ∃ θ', Polar z θ' ∧ NullConeLt (lift β z θ' - lift β y θ) := by
  obtain ⟨θ₂, θ₃, h₂, h₃, h⟩ := h
  obtain ⟨k, hk⟩ := h₂.eq_add_int hy hr
  refine ⟨θ₃ + 2 * π * k, h₃.add_int k, ?_⟩
  rw [nullConeLt_lift_iff] at h ⊢
  rwa [hk, show θ₃ + 2 * π * k - (θ₂ + 2 * π * k) = θ₃ - θ₂ by ring]

theorem lift_sub_add (x y z : ℝ × ℂ) (θ₁ θ₂ θ₃ : ℝ) :
    lift β z θ₃ - lift β x θ₁ = (lift β z θ₃ - lift β y θ₂) + (lift β y θ₂ - lift β x θ₁) := by
        abel

theorem Le.trans (h₁ : Le β x y) (h₂ : Le β y z) : Le β x z := by
  rcases (rad_nonneg y).lt_or_eq with hr | hr
  · obtain ⟨θ₁, θ₂, hx, hy, h⟩ := h₁
    obtain ⟨θ₃, hz, h'⟩ := h₂.realign hy hr
    exact ⟨θ₁, θ₃, hx, hz, lift_sub_add x y z θ₁ θ₂ θ₃ ▸ h'.add h⟩
  · rw [h₁.eq_of_axis (rad_eq_zero.1 hr.symm)]; exact h₂

theorem Lt.trans_le (h₁ : Lt β x y) (h₂ : Le β y z) : Lt β x z := by
  have hr : 0 < rad y := (rad_nonneg x).trans_lt h₁.closed.1
  obtain ⟨θ₁, θ₂, hx, hy, h⟩ := h₁
  obtain ⟨θ₃, hz, h'⟩ := h₂.realign hy hr
  exact ⟨θ₁, θ₃, hx, hz, lift_sub_add x y z θ₁ θ₂ θ₃ ▸ h'.add_nullConeLt h⟩

theorem Le.trans_lt (h₁ : Le β x y) (h₂ : Lt β y z) : Lt β x z := by
  rcases (rad_nonneg y).lt_or_eq with hr | hr
  · obtain ⟨θ₁, θ₂, hx, hy, h⟩ := h₁
    obtain ⟨θ₃, hz, h'⟩ := h₂.realign hy hr
    exact ⟨θ₁, θ₃, hx, hz, lift_sub_add x y z θ₁ θ₂ θ₃ ▸ h'.add_nullCone h⟩
  · rw [h₁.eq_of_axis (rad_eq_zero.1 hr.symm)]; exact h₂

theorem Lt.trans (h₁ : Lt β x y) (h₂ : Lt β y z) : Lt β x z := h₁.trans_le h₂.le

/-- The shortest winding gives the smallest cross term. -/
theorem cross_le_of_polar (hx : Polar x θ₁) (hy : Polar y θ₂) (hθ : |θ₂ - θ₁| ≤ π)
    {θ₁' θ₂' : ℝ} (hx' : Polar x θ₁') (hy' : Polar y θ₂') (hr : rad x ≤ rad y) :
    2 * (rad x * rad y) * (Real.cosh (rate β * (θ₂ - θ₁)) - 1) ≤
      2 * (rad x * rad y) * (Real.cosh (rate β * (θ₂' - θ₁')) - 1) := by
  rcases (rad_nonneg x).lt_or_eq with hx0 | hx0
  · obtain ⟨k₁, hk₁⟩ := hx.eq_add_int hx' hx0
    obtain ⟨k₂, hk₂⟩ := hy.eq_add_int hy' (hx0.trans_le hr)
    have hd : θ₂' - θ₁' = (θ₂ - θ₁) + 2 * π * ((k₂ - k₁ : ℤ) : ℝ) := by
      rw [hk₁, hk₂]; push_cast; ring
    have habs := abs_le_abs_add_two_pi_mul hθ (k₂ - k₁)
    rw [← hd] at habs
    have hc : Real.cosh (rate β * (θ₂ - θ₁)) ≤ Real.cosh (rate β * (θ₂' - θ₁')) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    have : 0 ≤ 2 * (rad x * rad y) := by
      have := rad_nonneg x; have := rad_nonneg y; positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  · rw [← hx0]; simp

/-- With angles at most `π` apart, the relation `Lt` is read on those very angles. -/
theorem Lt.of_polar (h : Lt β x y) (hx : Polar x θ₁) (hy : Polar y θ₂) (hθ : |θ₂ - θ₁| ≤ π) :
    NullConeLt (lift β y θ₂ - lift β x θ₁) := by
  obtain ⟨θ₁', θ₂', hx', hy', h⟩ := h
  rw [nullConeLt_lift_iff] at h ⊢
  exact ⟨h.1, by linarith [h.2, cross_le_of_polar (β := β) hx hy hθ hx' hy' h.1.le]⟩

theorem Le.of_polar (h : Le β x y) (hx : Polar x θ₁) (hy : Polar y θ₂) (hθ : |θ₂ - θ₁| ≤ π) :
    NullCone (lift β y θ₂ - lift β x θ₁) := by
  obtain ⟨θ₁', θ₂', hx', hy', h⟩ := h
  rw [nullCone_lift_iff] at h ⊢
  exact ⟨h.1, by linarith [h.2, cross_le_of_polar (β := β) hx hy hθ hx' hy' h.1]⟩

/-! ### The future of a point of the line -/

theorem le_axis_iff (hx : x ∈ axis) : Le β x y ↔ |y.1 - x.1| ≤ rad y := by
  have hx0 := rad_eq_zero.2 hx
  constructor
  · intro h; have := h.closed.2; rwa [hx0, sub_zero] at this
  · intro h
    refine le_iff_closed.2 ⟨arg x.2, arg y.2, polar_arg x, polar_arg y, ?_, ?_⟩
    · rw [hx0]; exact rad_nonneg y
    · rw [hx0]
      simp only [zero_mul, mul_zero, add_zero, sub_zero]
      exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

theorem lt_axis_iff (hx : x ∈ axis) : Lt β x y ↔ |y.1 - x.1| < rad y := by
  have hx0 := rad_eq_zero.2 hx
  constructor
  · intro h; have := h.closed.2; rwa [hx0, sub_zero] at this
  · intro h
    refine lt_iff_closed.2 ⟨arg x.2, arg y.2, polar_arg x, polar_arg y, ?_, ?_⟩
    · rw [hx0]; exact (abs_nonneg _).trans_lt h
    · rw [hx0]
      simp only [zero_mul, mul_zero, add_zero, sub_zero]
      exact sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2

/-! ### Segments -/

section Segments

variable [Fact (0 < β)]

theorem le_unlift_seg (hP : Adm P) (hQ : Adm Q) (hPQ : NullCone (Q - P)) {s s' : ℝ} (hs : 0 ≤ s)
    (hss' : s ≤ s') : Le β (unlift β (seg P Q s)) (unlift β (seg P Q s')) := by
  refine ⟨_, _, polar_unlift, polar_unlift, ?_⟩
  rw [lift_unlift (adm_seg hP hQ hPQ hs), lift_unlift (adm_seg hP hQ hPQ (hs.trans hss')), seg_sub]
  exact hPQ.smul (sub_nonneg.2 hss')

theorem lt_unlift_seg (hP : Adm P) (hQ : Adm Q) (hPQ : NullConeLt (Q - P)) {s s' : ℝ}
    (hs : 0 ≤ s) (hss' : s < s') : Lt β (unlift β (seg P Q s)) (unlift β (seg P Q s')) := by
  refine ⟨_, _, polar_unlift, polar_unlift, ?_⟩
  rw [lift_unlift (adm_seg hP hQ hPQ.nullCone hs),
    lift_unlift (adm_seg hP hQ hPQ.nullCone (hs.trans hss'.le)), seg_sub]
  exact hPQ.smul (sub_pos.2 hss')

/-- A straight causal segment of Minkowski space between developed points is a future causal curve
of the Misner cone. -/
theorem curveOn_unlift_seg (hP : Adm P) (hQ : Adm Q) (hPQ : NullCone (Q - P))
    {W : TopologicalSpace.Opens (ℝ × ℂ)}
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, unlift β (seg P Q s) ∈ W) :
    CurveOn (relOn (Le β)) W (fun s => unlift β (seg P Q s)) 0 1 :=
  curveOn_of_continuousOn (continuousOn_unlift_seg hP hPQ) hW
    fun _ hs _ _ h => le_unlift_seg hP hQ hPQ hs.1 h.le

theorem curveOn_unlift_seg_lt (hP : Adm P) (hQ : Adm Q) (hPQ : NullConeLt (Q - P))
    {W : TopologicalSpace.Opens (ℝ × ℂ)}
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, unlift β (seg P Q s) ∈ W) :
    CurveOn (relOn (Lt β)) W (fun s => unlift β (seg P Q s)) 0 1 :=
  curveOn_of_continuousOn (continuousOn_unlift_seg hP hPQ.nullCone) hW
    fun _ hs _ _ h => lt_unlift_seg hP hQ hPQ hs.1 h

theorem le_seg_ends (hP : Adm P) (hQ : Adm Q) (hPQ : NullCone (Q - P)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Le β (unlift β P) (unlift β (seg P Q s)) ∧ Le β (unlift β (seg P Q s)) (unlift β Q) := by
  have h0 := le_unlift_seg (β := β) hP hQ hPQ le_rfl hs.1
  have h1 := le_unlift_seg (β := β) hP hQ hPQ hs.1 hs.2
  rw [seg_zero] at h0
  rw [seg_one] at h1
  exact ⟨h0, h1⟩

end Segments

end Misner

end Causal
