import GX.Lorentz.SphericalCone
import GX.Hyperbolic.Plane
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The hyperbolic cone `HypPlaneCone α` of angle `α` is a proper geodesic metric space, its static spacetime is globally hyperbolic, and `HypPlaneCone (2π)` is the hyperbolic plane

Target `T-bbs-s7-hyp-cone` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N44 § 3). No ledger label of `colI_v1.tex` is certified here and
nothing is marked: the hyperbolic cone is the model, at its cone point, of the hyperbolic surface
`S` of `bbslem:spacetime_particle_corresponding_singular` (l.2791–2799), a research step behind
T-bbs-s7-fuchsian-chart and T-bbs-s7-fuchsian-spacetime.

> What is missing first is the metric space `HypPlaneCone α`: polar coordinates `(r, φ)`,
> `r ≥ 0`, `φ ∈ ℝ/αℤ`, `cosh d = cosh r₁ cosh r₂ − sinh r₁ sinh r₂ cos(min(δ, π))`, the
> directions of `r = 0` identified. (N44 § 3, **[r]**)

## Main declarations

* **The hyperbolic law of cosines** `GX.hypLaw r s a = arcosh(cosh r cosh s − sinh r sinh s cos a)`,
  realised in the Poincaré disc: `GX.hypLaw_eq_hypDist` (the points `GX.hypDiscPt` at hyperbolic
  distance `r` from `0`, `GX.cosh_hypDist_hypDiscPt`), whence the triangle inequality
  `GX.hypLaw_add_le` from mathlib's metric on `ℍ`.
* **The space.** `GX.HypPlaneCone α`: polar coordinates `(r, θ)`, `r ≥ 0`, `θ ∈ ℝ/αℤ`
  (`GX.HypPlaneConePoint`), the distance `hypLaw r₁ r₂ (min(δ, π))`, `δ = ‖θ₁ − θ₂‖`
  (`GX.angDist`), the directions of `r = 0` identified (the separation quotient, the apex
  `GX.HypPlaneCone.apex`). **(i) It is a metric space** (`GX.HypPlaneConePoint.instPseudoMetricSpace`,
  `GX.HypPlaneCone.instMetricSpace`): the triangle inequality by unfolding two sectors side by side
  onto `ℍ²` (`GX.hypLaw_add_le`) and the monotonicity in the angle on `[0, π]` (`GX.hypLaw_mono`).
  Across `δ ≥ π` the distance is `r₁ + r₂` (`GX.HypPlaneConePoint.dist_of_pi_le`);
  `d(apex, x) = r` (`GX.HypPlaneCone.rad_mk`); `cosh d` is the law (`GX.HypPlaneCone.cosh_dist_mk`).
* **(ii) `Causal.GeodesicSpace (HypPlaneCone α)`** (`GX.HypPlaneCone.instGeodesicSpace`, `α > 0`):
  through the apex (`GX.HypPlaneCone.exists_geodesic_through_apex`), or along the hyperbolic
  geodesic of the sector the two directions span (`GX.HypPlaneCone.exists_geodesic_arc`: the arc
  `(sinh((1 − s)D) u + sinh(sD) v)/sinh D` of the hyperboloid, `GX.sinh_slerp_identity`, read in
  polar coordinates; it stays in the sector).
* **(iii) Proper**: closed balls about the apex are compact
  (`GX.HypPlaneCone.isCompact_closedBall_apex`), so `ProperSpace (HypPlaneCone α)`
  (`GX.HypPlaneCone.instProperSpace`), and `(Causal.staticCausality (HypPlaneCone α)).GloballyHyperbolic`
  (`GX.HypPlaneCone.globallyHyperbolic`, by lean-causal's `Causal.staticCausality.globallyHyperbolic`).
* **(iv) `HypPlaneCone (2π)` is the hyperbolic plane**: `GX.hypPlaneConeTwoPiIso : HypPlaneCone (2π)
  ≃ᵢ ℍ` (mathlib's upper half-plane with its hyperbolic metric), `(r, θ) ↦` the Cayley image of
  `tanh(r/2) e^{iθ}` in the Poincaré disc (`GX.hypDist` is that metric read on the disc), the apex
  going to `i` (`GX.hypPlaneConeTwoPiIso_apex`); on the disc, `GX.HypPlaneConePoint.hypDist_toDisc`.
* **Instances** (every hypothesis inhabited; the only one is `α > 0`): `α = π` and `α = 3π`
  (`GX.HypPlaneCone.globallyHyperbolic_pi`, `…_three_pi`, and the geodesic instances
  `GX.HypPlaneCone.geodesicSpace_pi`, `…_three_pi`).

## Hypothesis checklist

| N44 § 3 / the target | here |
|---|---|
| `α > 0` | ✓ carried as `[Fact (0 < α)]` for (ii)–(iii); the metric space is defined for every `α` |
| `r ≥ 0` | ✓ (`HypPlaneConePoint.r_nonneg`) |
| `cosh d = cosh r₁ cosh r₂ − sinh r₁ sinh r₂ cos(min(δ, π))` | ✓ definitional (`dist_def`, `cosh_hypLaw`) |
| `d = r₁ + r₂` when `δ ≥ π` | ✓ `dist_of_pi_le` |
| (iii) proper, globally hyperbolic static spacetime | ✓ |
| (iv) `α = 2π` isometric to `ℍ²` | ✓ an `IsometryEquiv` onto mathlib's `ℍ`, apex at `i` |

## SCOPE (disclosed)

* **The definition is the distance formula** (DEC-213: a definitional choice), as for the flat cone
  `GX.Cone` and the spherical cone `GX.SphHemiCone`: the `κ = −1` cone over the circle of length
  `α` (Bridson–Haefliger, Def. I.5.6, cited from memory). That it is the length metric of
  `dr² + sinh²r dθ²` is argued in prose, not formalized (the library has no Riemannian metric);
  off the apex a sector of angle `< π` is a sector of `ℍ²` (`hypLaw_eq_hypDist`), so the metric is
  locally the hyperbolic one. Not proved here: that a non-apex point has a neighbourhood
  isometric to a hyperbolic disc.
* **The factorised `κ`-cone** (one cone over the three laws of cosines, N44 § 3) is not built: this
  file follows the template `GX/Lorentz/SphericalCone.lean`.
* **The Fuchsian chart is not here**: the map `Ψ` into the static model `ℝ × H_α` is
  T-bbs-s7-fuchsian-chart.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through `GX.Lorentz.SphericalCone` (DEC-33).
-/

namespace GX

open Set Real Metric Topology

/-! ## 1. The hyperbolic law of cosines -/

/-- The argument of the hyperbolic law of cosines is at least `1`. -/
theorem one_le_hypLawArg (r s a : ℝ) : 1 ≤ cosh r * cosh s - sinh r * sinh s * cos a := by
  set Q := |sinh r * sinh s|
  have hQ : 0 ≤ Q := abs_nonneg _
  have h1 : sinh r * sinh s * cos a ≤ Q := by
    calc sinh r * sinh s * cos a ≤ |sinh r * sinh s * cos a| := le_abs_self _
      _ = Q * |cos a| := abs_mul _ _
      _ ≤ Q * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one a) hQ
      _ = Q := mul_one Q
  have hQ2 : Q ^ 2 = sinh r ^ 2 * sinh s ^ 2 := by rw [sq_abs]; ring
  have h2 : 2 * Q ≤ sinh r ^ 2 + sinh s ^ 2 := by
    have : Q = |sinh r| * |sinh s| := abs_mul _ _
    rw [this, ← sq_abs (sinh r), ← sq_abs (sinh s)]
    nlinarith [sq_nonneg (|sinh r| - |sinh s|)]
  have hC : 0 < cosh r * cosh s := mul_pos (cosh_pos r) (cosh_pos s)
  have hC2 : (cosh r * cosh s) ^ 2 = (sinh r ^ 2 + 1) * (sinh s ^ 2 + 1) := by
    rw [mul_pow, cosh_sq, cosh_sq]
  have h3 : 1 + Q ≤ cosh r * cosh s := by nlinarith
  linarith

/-- **The hyperbolic law of cosines**: the distance in `ℍ²` between two points at distances `r`,
`s` from a centre, seen from it under the angle `a`. -/
noncomputable def hypLaw (r s a : ℝ) : ℝ := arcosh (cosh r * cosh s - sinh r * sinh s * cos a)

theorem cosh_hypLaw (r s a : ℝ) :
    cosh (hypLaw r s a) = cosh r * cosh s - sinh r * sinh s * cos a :=
  cosh_arcosh (one_le_hypLawArg r s a)

theorem hypLaw_nonneg (r s a : ℝ) : 0 ≤ hypLaw r s a := arcosh_nonneg (one_le_hypLawArg r s a)

/-- A non-negative number whose `cosh` is the argument is the distance. -/
theorem hypLaw_eq_of_cosh {r s a d : ℝ} (hd : 0 ≤ d)
    (h : cosh d = cosh r * cosh s - sinh r * sinh s * cos a) : hypLaw r s a = d := by
  rw [hypLaw, ← h, arcosh_cosh hd]

theorem hypLaw_le_hypLaw_iff {r s a r' s' b : ℝ} :
    hypLaw r s a ≤ hypLaw r' s' b ↔ cosh r * cosh s - sinh r * sinh s * cos a ≤
      cosh r' * cosh s' - sinh r' * sinh s' * cos b :=
  arcosh_le_arcosh (by linarith [one_le_hypLawArg r s a]) (by linarith [one_le_hypLawArg r' s' b])

theorem hypLaw_comm (r s a : ℝ) : hypLaw r s a = hypLaw s r a := by
  unfold hypLaw; ring_nf

theorem hypLaw_neg (r s a : ℝ) : hypLaw r s (-a) = hypLaw r s a := by
  unfold hypLaw; rw [cos_neg]

theorem hypLaw_abs (r s a : ℝ) : hypLaw r s |a| = hypLaw r s a := by
  rcases abs_choice a with h | h <;> rw [h]; exact hypLaw_neg r s a

theorem hypLaw_zero (r s : ℝ) : hypLaw r s 0 = |r - s| :=
  hypLaw_eq_of_cosh (abs_nonneg _) (by rw [cosh_abs, cosh_sub, cos_zero, mul_one])

theorem hypLaw_pi (r s : ℝ) : hypLaw r s π = |r + s| :=
  hypLaw_eq_of_cosh (abs_nonneg _) (by rw [cosh_abs, cosh_add, cos_pi]; ring)

theorem hypLaw_zero_left (s a : ℝ) : hypLaw 0 s a = |s| :=
  hypLaw_eq_of_cosh (abs_nonneg _) (by rw [cosh_abs, cosh_zero, sinh_zero]; ring)

theorem hypLaw_mono {r s a b : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ π) : hypLaw r s a ≤ hypLaw r s b := by
  rw [hypLaw_le_hypLaw_iff]
  have := cos_le_cos_of_nonneg_of_le_pi ha hb hab
  nlinarith [mul_nonneg (sinh_nonneg_iff.2 hr) (sinh_nonneg_iff.2 hs)]

theorem abs_sub_le_hypLaw {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (a : ℝ) : |r - s| ≤ hypLaw r s a := by
  rw [← hypLaw_zero, hypLaw_le_hypLaw_iff, cos_zero]
  nlinarith [mul_nonneg (sinh_nonneg_iff.2 hr) (sinh_nonneg_iff.2 hs), cos_le_one a]

theorem hypLaw_le_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (a : ℝ) : hypLaw r s a ≤ r + s := by
  rw [← abs_of_nonneg (add_nonneg hr hs), ← hypLaw_pi, hypLaw_le_hypLaw_iff, cos_pi]
  nlinarith [mul_nonneg (sinh_nonneg_iff.2 hr) (sinh_nonneg_iff.2 hs), neg_one_le_cos a]

/-- Along circles about the centre, the distance grows with the radius. -/
theorem hypLaw_self_mono {s R : ℝ} (hs : 0 ≤ s) (hsR : s ≤ R) (a : ℝ) :
    hypLaw s s a ≤ hypLaw R R a := by
  rw [hypLaw_le_hypLaw_iff]
  have e : ∀ x : ℝ, cosh x * cosh x - sinh x * sinh x * cos a = 1 + sinh x ^ 2 * (1 - cos a) :=
    fun x => by linear_combination cosh_sq_sub_sinh_sq x
  rw [e, e]
  have h1 : sinh s ≤ sinh R := sinh_le_sinh.2 hsR
  have h0 : 0 ≤ sinh s := sinh_nonneg_iff.2 hs
  have h2 : sinh s ^ 2 ≤ sinh R ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith [cos_le_one a]

theorem continuous_hypLaw_self (R : ℝ) : Continuous fun a => hypLaw R R a :=
  continuousOn_arcosh.comp_continuous (by fun_prop) fun a => one_le_hypLawArg R R a

/-! ### The Poincaré disc realises the law -/

/-- The point of the Poincaré disc at hyperbolic distance `r` from `0` in the direction `u`:
`tanh(r/2) u`. -/
noncomputable def hypDiscPt (r : ℝ) (u : Circle) : PoincareDisc :=
  ⟨(tanh (r / 2) : ℂ) * u, by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_tanh_lt_one _⟩

theorem cosh_hypDist_hypDiscPt (r s : ℝ) (u v : Circle) :
    cosh (hypDist (hypDiscPt r u) (hypDiscPt s v)) =
      cosh r * cosh s - sinh r * sinh s * ((u : ℂ).re * (v : ℂ).re + (u : ℂ).im * (v : ℂ).im) := by
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe u; rw [Complex.normSq_apply] at this; linear_combination this
  have hv : (v : ℂ).re ^ 2 + (v : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe v; rw [Complex.normSq_apply] at this; linear_combination this
  rw [cosh_hypDist, hypRatio]
  obtain ⟨h, rfl⟩ : ∃ h, r = 2 * h := ⟨r / 2, by ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k := ⟨s / 2, by ring⟩
  simp only [hypDiscPt, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero,
    mul_div_cancel_left₀ _ (two_ne_zero' ℝ), tanh_eq_sinh_div_cosh, cosh_two_mul, sinh_two_mul]
  have hh := cosh_pos h
  have hk := cosh_pos k
  have eh := cosh_sq_sub_sinh_sq h
  have ek := cosh_sq_sub_sinh_sq k
  have dh : 1 - sinh h / cosh h * (sinh h / cosh h) = 1 / cosh h ^ 2 := by
    field_simp; linear_combination eh
  have dk : 1 - sinh k / cosh k * (sinh k / cosh k) = 1 / cosh k ^ 2 := by
    field_simp; linear_combination ek
  set t₁ := sinh h / cosh h
  set t₂ := sinh k / cosh k
  set P := (u : ℂ).re * (v : ℂ).re + (u : ℂ).im * (v : ℂ).im
  have D1 : 1 - (t₁ * (u : ℂ).re * (t₁ * (u : ℂ).re) + t₁ * (u : ℂ).im * (t₁ * (u : ℂ).im)) =
      1 / cosh h ^ 2 := by rw [← dh]; linear_combination (-(t₁ * t₁)) * hu
  have D2 : 1 - (t₂ * (v : ℂ).re * (t₂ * (v : ℂ).re) + t₂ * (v : ℂ).im * (t₂ * (v : ℂ).im)) =
      1 / cosh k ^ 2 := by rw [← dk]; linear_combination (-(t₂ * t₂)) * hv
  have hN : (t₁ * (u : ℂ).re - t₂ * (v : ℂ).re) * (t₁ * (u : ℂ).re - t₂ * (v : ℂ).re) +
      (t₁ * (u : ℂ).im - t₂ * (v : ℂ).im) * (t₁ * (u : ℂ).im - t₂ * (v : ℂ).im) =
      t₁ ^ 2 + t₂ ^ 2 - 2 * t₁ * t₂ * P := by
    simp only [P]; linear_combination t₁ ^ 2 * hu + t₂ ^ 2 * hv
  rw [D1, D2, hN]
  simp only [t₁, t₂]
  field_simp
  linear_combination (-(cosh k ^ 2 - sinh k ^ 2)) * eh - ek

/-- **The law of cosines is the distance of `ℍ²`**: two points of the Poincaré disc at distances
`r`, `s` from `0` in the directions `φ`, `ψ`. -/
theorem hypLaw_eq_hypDist (r s φ ψ : ℝ) :
    hypLaw r s (ψ - φ) = hypDist (hypDiscPt r (Circle.exp φ)) (hypDiscPt s (Circle.exp ψ)) := by
  refine hypLaw_eq_of_cosh dist_nonneg ?_
  rw [cosh_hypDist_hypDiscPt, Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, cos_sub]
  ring

/-- **The hyperbolic triangle inequality** for two sectors side by side, read in `ℍ²`. -/
theorem hypLaw_add_le (r₁ r₂ r₃ a b : ℝ) :
    hypLaw r₁ r₃ (a + b) ≤ hypLaw r₁ r₂ a + hypLaw r₂ r₃ b := by
  have e1 := hypLaw_eq_hypDist r₁ r₃ 0 (a + b)
  have e2 := hypLaw_eq_hypDist r₁ r₂ 0 a
  have e3 := hypLaw_eq_hypDist r₂ r₃ a (a + b)
  rw [sub_zero] at e1 e2
  rw [add_sub_cancel_left] at e3
  rw [e1, e2, e3]
  exact dist_triangle _ _ _

/-- Moving radially, then along a circle. -/
theorem hypLaw_le_abs_sub_add (r s a : ℝ) : hypLaw r s a ≤ |r - s| + hypLaw s s a := by
  have h1 := hypLaw_add_le r s s 0 a
  rwa [zero_add, hypLaw_zero] at h1

/-- The hyperbolic geodesic `(sinh((1 − s)D) u + sinh(sD) v) / sinh D` of the hyperboloid has
constant speed `D`: the Lorentz product of two of its points is `cosh((s − s')D)`. -/
theorem sinh_slerp_identity {D : ℝ} (hS : sinh D ≠ 0) (x y : ℝ) :
    sinh (D - x) / sinh D * (sinh (D - y) / sinh D) + sinh x / sinh D * (sinh y / sinh D) +
      (sinh (D - x) / sinh D * (sinh y / sinh D) + sinh (D - y) / sinh D * (sinh x / sinh D)) *
        cosh D = cosh (x - y) := by
  rw [sinh_sub, sinh_sub, cosh_sub]
  field_simp
  linear_combination (-(sinh x * sinh y)) * cosh_sq_sub_sinh_sq D

/-- The Lorentz product of two combinations `a u + b v`, `u, v` the points of the hyperboloid at
distances `r`, `q` from the centre and directions `−c`, `c`. -/
theorem hyp_components (a b a' b' r q c : ℝ) :
    (a * cosh r + b * cosh q) * (a' * cosh r + b' * cosh q) -
      (a * sinh r + b * sinh q) * cos c * ((a' * sinh r + b' * sinh q) * cos c) -
      (b * sinh q - a * sinh r) * sin c * ((b' * sinh q - a' * sinh r) * sin c) =
      a * a' + b * b' + (a * b' + a' * b) * (cosh r * cosh q - sinh r * sinh q * cos (2 * c)) := by
  rw [cos_two_mul']
  linear_combination (a * a') * cosh_sq_sub_sinh_sq r + (b * b') * cosh_sq_sub_sinh_sq q -
    (a * a' * sinh r ^ 2 + b * b' * sinh q ^ 2) * sin_sq_add_cos_sq c

/-! ## 2. Polar coordinates -/

/-- A point of the hyperbolic cone in polar coordinates: a radius `r ≥ 0` and a direction `θ` on
the circle of length `α`. -/
@[ext]
structure HypPlaneConePoint (α : ℝ) where
  /-- The distance to the apex. -/
  r : ℝ
  /-- The direction. -/
  θ : AddCircle α
  r_nonneg : 0 ≤ r

namespace HypPlaneConePoint

variable {α : ℝ}

/-- **The distance of the hyperbolic cone**: the hyperbolic law of cosines with the angle
`min(δ, π)`, `δ` the distance of the directions on the circle of length `α`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (HypPlaneConePoint α) where
  dist p q := hypLaw p.r q.r (angDist p.θ q.θ)
  dist_self p := by
    show hypLaw p.r p.r (angDist p.θ p.θ) = 0
    rw [angDist_self, hypLaw_zero, sub_self, abs_zero]
  dist_comm p q := by
    show hypLaw p.r q.r (angDist p.θ q.θ) = hypLaw q.r p.r (angDist q.θ p.θ)
    rw [angDist_comm, hypLaw_comm]
  dist_triangle p q w := by
    show hypLaw p.r w.r (angDist p.θ w.θ) ≤
      hypLaw p.r q.r (angDist p.θ q.θ) + hypLaw q.r w.r (angDist q.θ w.θ)
    set a := angDist p.θ q.θ
    set b := angDist q.θ w.θ
    have ha := angDist_nonneg p.θ q.θ
    have hb := angDist_nonneg q.θ w.θ
    have ha' := angDist_le_pi p.θ q.θ
    have hb' := angDist_le_pi q.θ w.θ
    have hc := angDist_nonneg p.θ w.θ
    have htri := angDist_triangle p.θ q.θ w.θ
    set b' := min b (π - a) with hb'def
    have hb'0 : 0 ≤ b' := le_min hb (by linarith)
    have hb'b : b' ≤ b := min_le_left _ _
    have hsum : a + b' = min (a + b) π := by
      rw [hb'def]; simp only [min_def]; split_ifs <;> linarith
    calc hypLaw p.r w.r (angDist p.θ w.θ) ≤ hypLaw p.r w.r (a + b') :=
          hypLaw_mono p.r_nonneg w.r_nonneg hc (hsum ▸ htri)
            (by rw [hsum]; exact min_le_right _ _)
      _ ≤ hypLaw p.r q.r a + hypLaw q.r w.r b' := hypLaw_add_le _ _ _ _ _
      _ ≤ hypLaw p.r q.r a + hypLaw q.r w.r b := by
          linarith [hypLaw_mono q.r_nonneg w.r_nonneg hb'0 hb'b hb']

theorem dist_def (p q : HypPlaneConePoint α) : dist p q = hypLaw p.r q.r (angDist p.θ q.θ) := rfl

theorem abs_r_sub_le_dist (p q : HypPlaneConePoint α) : |p.r - q.r| ≤ dist p q :=
  abs_sub_le_hypLaw p.r_nonneg q.r_nonneg _

theorem dist_of_r_eq_zero {p q : HypPlaneConePoint α} (hp : p.r = 0) : dist p q = q.r := by
  rw [dist_def, hp, hypLaw_zero_left, abs_of_nonneg q.r_nonneg]

theorem dist_le_add (p q : HypPlaneConePoint α) : dist p q ≤ p.r + q.r :=
  hypLaw_le_add p.r_nonneg q.r_nonneg _

/-- Two points on one ray. -/
theorem dist_same_dir {p q : HypPlaneConePoint α} (h : p.θ = q.θ) : dist p q = |p.r - q.r| := by
  rw [dist_def, h, angDist_self, hypLaw_zero]

/-- **Two points whose directions are at least `π` apart: the distance runs through the apex**,
`d = r₁ + r₂`. -/
theorem dist_of_pi_le {p q : HypPlaneConePoint α} (h : π ≤ ‖p.θ - q.θ‖) :
    dist p q = p.r + q.r := by
  rw [dist_def, angDist, min_eq_right h, hypLaw_pi, abs_of_nonneg (add_nonneg p.r_nonneg q.r_nonneg)]

end HypPlaneConePoint

/-! ## 3. The cone -/

/-- **The hyperbolic cone of angle `α`**: the polar coordinates with the distance of the
hyperbolic law of cosines, the directions of the apex identified (the separation quotient). -/
def HypPlaneCone (α : ℝ) : Type := SeparationQuotient (HypPlaneConePoint α)

namespace HypPlaneCone

variable {α : ℝ}

noncomputable instance instMetricSpace : MetricSpace (HypPlaneCone α) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (HypPlaneConePoint α)))

/-- The point of polar coordinates `p`. -/
noncomputable def mk (p : HypPlaneConePoint α) : HypPlaneCone α := SeparationQuotient.mk p

theorem dist_mk (p q : HypPlaneConePoint α) : dist (mk p) (mk q) = dist p q := rfl

/-- **`cosh d` is the hyperbolic law of cosines** on the cone. -/
theorem cosh_dist_mk (p q : HypPlaneConePoint α) :
    cosh (dist (mk p) (mk q)) = cosh p.r * cosh q.r - sinh p.r * sinh q.r * cos (angDist p.θ q.θ) :=
  cosh_hypLaw _ _ _

theorem mk_surjective : Function.Surjective (mk : HypPlaneConePoint α → HypPlaneCone α) :=
  SeparationQuotient.surjective_mk

theorem mk_eq_mk_iff {p q : HypPlaneConePoint α} : mk p = mk q ↔ dist p q = 0 :=
  SeparationQuotient.mk_eq_mk.trans Metric.inseparable_iff

theorem mk_eq_mk_of_r_eq_zero {p q : HypPlaneConePoint α} (hp : p.r = 0) (hq : q.r = 0) :
    mk p = mk q :=
  mk_eq_mk_iff.2 (by rw [HypPlaneConePoint.dist_of_r_eq_zero hp, hq])

/-- **The apex** of the hyperbolic cone. -/
noncomputable def apex : HypPlaneCone α := mk ⟨0, 0, le_rfl⟩

/-- The distance to the apex. -/
noncomputable def rad (x : HypPlaneCone α) : ℝ := dist apex x

theorem rad_mk (p : HypPlaneConePoint α) : rad (mk p) = p.r :=
  HypPlaneConePoint.dist_of_r_eq_zero rfl

theorem rad_nonneg (x : HypPlaneCone α) : 0 ≤ rad x := dist_nonneg (x := apex)

theorem rad_eq_zero {x : HypPlaneCone α} : rad x = 0 ↔ x = apex := by
  rw [rad, dist_eq_zero, eq_comm]

theorem mk_eq_apex {p : HypPlaneConePoint α} (hp : p.r = 0) : mk p = apex :=
  mk_eq_mk_of_r_eq_zero hp rfl

/-- The polar point of radius `u` clamped to `[0, R]` in the direction `θ`. -/
noncomputable def polarClamp {R : ℝ} (hR0 : 0 ≤ R) (x : ℝ × AddCircle α) : HypPlaneCone α :=
  mk ⟨projIcc 0 R hR0 x.1, x.2, (projIcc 0 R hR0 x.1).2.1⟩

theorem continuous_polarClamp {R : ℝ} (hR0 : 0 ≤ R) :
    Continuous (polarClamp (α := α) hR0) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hb : ∀ x : ℝ × AddCircle α, dist (polarClamp hR0 x) (polarClamp hR0 y) ≤
      |x.1 - y.1| + hypLaw R R (angDist x.2 y.2) := fun x => by
    rw [polarClamp, polarClamp, dist_mk, HypPlaneConePoint.dist_def]
    refine (hypLaw_le_abs_sub_add _ _ _).trans (add_le_add ?_ ?_)
    · have := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := R) hR0).dist_le_mul x.1 y.1
      simpa [Real.dist_eq, Subtype.dist_eq] using this
    · exact hypLaw_self_mono (projIcc 0 R hR0 y.1).2.1 (projIcc 0 R hR0 y.1).2.2 _
  have hf : Continuous fun x : ℝ × AddCircle α => |x.1 - y.1| + hypLaw R R (angDist x.2 y.2) := by
    refine (by fun_prop : Continuous fun x : ℝ × AddCircle α => |x.1 - y.1|).add
      ((continuous_hypLaw_self R).comp ?_)
    unfold angDist
    fun_prop
  have h0 : |y.1 - y.1| + hypLaw R R (angDist y.2 y.2) = 0 := by
    rw [sub_self, abs_zero, angDist_self, hypLaw_zero, sub_self, abs_zero, add_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hb ?_
  have := hf.tendsto y
  rwa [h0] at this

/-- **Closed balls about the apex are compact.** -/
theorem isCompact_closedBall_apex [Fact (0 < α)] (R : ℝ) :
    IsCompact (closedBall (apex : HypPlaneCone α) R) := by
  rcases lt_or_ge R 0 with hR0 | hR0
  · rw [closedBall_eq_empty.2 hR0]; exact isCompact_empty
  refine (((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod isCompact_univ).image
    (continuous_polarClamp hR0)).of_isClosed_subset isClosed_closedBall fun z hz => ?_
  obtain ⟨q, rfl⟩ := mk_surjective z
  have hqR : q.r ≤ R := by
    rw [mem_closedBall, dist_comm] at hz; rw [← rad_mk]; exact hz
  refine ⟨(q.r, q.θ), ⟨⟨q.r_nonneg, hqR⟩, trivial⟩, ?_⟩
  rw [polarClamp]
  congr 1
  ext
  · simp [projIcc, q.r_nonneg, hqR]
  · rfl

/-- **The hyperbolic cone is proper** (`α > 0`): every closed ball lies in a closed ball about the
apex. -/
instance instProperSpace [Fact (0 < α)] : ProperSpace (HypPlaneCone α) :=
  ProperSpace.of_isCompact_closedBall_of_le 0 fun x r _ =>
    (isCompact_closedBall_apex (r + rad x)).of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall' (by rw [rad, dist_comm]))

/-! ## 4. Geodesics -/

/-- The point of radius `max 0 u` in the direction `θ`. -/
noncomputable def clampPt (u : ℝ) (θ : AddCircle α) : HypPlaneConePoint α :=
  ⟨max 0 u, θ, le_max_left _ _⟩

theorem clampPt_r {u : ℝ} (h0 : 0 ≤ u) (θ : AddCircle α) : (clampPt u θ).r = u := by
  simp [clampPt, h0]

theorem clampPt_self (p : HypPlaneConePoint α) : clampPt p.r p.θ = p := by
  ext
  · exact clampPt_r p.r_nonneg p.θ
  · rfl

/-- **The geodesic through the apex**: when one end is the apex, or the directions are at least
`π` apart, go straight to the apex and out again. -/
theorem exists_geodesic_through_apex (p q : HypPlaneConePoint α)
    (h : p.r = 0 ∨ q.r = 0 ∨ π ≤ ‖p.θ - q.θ‖) :
    ∃ g : ℝ → HypPlaneCone α, g 0 = mk p ∧ g 1 = mk q ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ s' ∈ Icc (0 : ℝ) 1, dist (g s) (g s') = |s - s'| * dist (mk p) (mk q) := by
  set T := p.r + q.r with hTdef
  have hT : 0 ≤ T := add_nonneg p.r_nonneg q.r_nonneg
  have hpq : dist (mk p) (mk q) = T := by
    rw [dist_mk]
    rcases h with h | h | h
    · rw [HypPlaneConePoint.dist_of_r_eq_zero h, hTdef, h, zero_add]
    · rw [dist_comm, HypPlaneConePoint.dist_of_r_eq_zero h, hTdef, h, add_zero]
    · exact HypPlaneConePoint.dist_of_pi_le h
  let P : ℝ → HypPlaneConePoint α := fun s =>
    if s * T ≤ p.r then clampPt (p.r - s * T) p.θ else clampPt (s * T - p.r) q.θ
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ s' →
      dist (P s) (P s') = (s' - s) * T := by
    intro s hs s' hs' hss
    have hsT : s * T ≤ s' * T := mul_le_mul_of_nonneg_right hss hT
    have hs'T : s' * T ≤ T := by nlinarith [hs'.2]
    have hs0 : 0 ≤ s * T := mul_nonneg hs.1 hT
    by_cases h1 : s' * T ≤ p.r
    · simp only [P, if_pos h1, if_pos (hsT.trans h1)]
      rw [HypPlaneConePoint.dist_same_dir (p := clampPt (p.r - s * T) p.θ)
        (q := clampPt (p.r - s' * T) p.θ) rfl, clampPt_r (by linarith),
        clampPt_r (by linarith), abs_of_nonneg (by linarith)]
      ring
    by_cases h2 : s * T ≤ p.r
    · simp only [P, if_pos h2, if_neg h1]
      push Not at h1
      have hr1 := clampPt_r (u := p.r - s * T) (by linarith) p.θ
      have hr2 := clampPt_r (u := s' * T - p.r) (by linarith) q.θ
      rcases h with h | h | h
      · rw [HypPlaneConePoint.dist_of_r_eq_zero (by rw [hr1]; linarith), hr2]; ring_nf
        rw [hTdef] at h1 ⊢; nlinarith
      · exfalso; linarith
      · rw [HypPlaneConePoint.dist_of_pi_le (p := clampPt (p.r - s * T) p.θ)
          (q := clampPt (s' * T - p.r) q.θ) h, hr1, hr2]; ring
    · simp only [P, if_neg h1, if_neg h2]
      push Not at h1 h2
      rw [HypPlaneConePoint.dist_same_dir (p := clampPt (s * T - p.r) q.θ)
        (q := clampPt (s' * T - p.r) q.θ) rfl, clampPt_r (by linarith),
        clampPt_r (by linarith), abs_of_nonpos (by linarith)]
      ring
  refine ⟨fun s => mk (P s), ?_, ?_, fun s hs s' hs' => ?_⟩
  · simp only [P, zero_mul, if_pos p.r_nonneg, sub_zero, clampPt_self p]
  · simp only [P, one_mul]
    split_ifs with h1
    · exact mk_eq_mk_of_r_eq_zero (clampPt_r (by linarith [q.r_nonneg]) _ |>.trans
        (by linarith [q.r_nonneg])) (by linarith [q.r_nonneg])
    · push Not at h1
      rw [show T - p.r = q.r by rw [hTdef]; ring, clampPt_self q]
  · rw [dist_mk, hpq]
    rcases le_total s s' with hss | hss
    · rw [key s hs s' hs' hss, abs_of_nonpos (by linarith)]; ring
    · rw [dist_comm, key s' hs' s hs hss, abs_of_nonneg (by linarith)]

/-- **The hyperbolic geodesic of a sector**: two points off the apex whose directions are less than
`π` apart span a sector of `ℍ²`, and the geodesic is the arc
`w(s) = (sinh((1 − s)D) u + sinh(sD) v) / sinh D` of the hyperboloid (`GX.sinh_slerp_identity`),
read back in polar coordinates (radius `arsinh √(A² + B²)`, angle `arctan(B/A)`; the arc stays in
the sector, `GX.abs_arctan_seg_le`). -/
theorem exists_geodesic_arc [hα : Fact (0 < α)] (p q : HypPlaneConePoint α) (hp : 0 < p.r)
    (hq : 0 < q.r) (h : ‖p.θ - q.θ‖ < π) :
    ∃ g : ℝ → HypPlaneCone α, g 0 = mk p ∧ g 1 = mk q ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ s' ∈ Icc (0 : ℝ) 1, dist (g s) (g s') = |s - s'| * dist (mk p) (mk q) := by
  set D := dist (mk p) (mk q) with hDdef
  rcases (dist_nonneg : 0 ≤ D).eq_or_lt with hD0 | hD0
  · refine ⟨fun _ => mk p, rfl, mk_eq_mk_iff.2 ?_, fun s _ s' _ => ?_⟩
    · rw [← dist_mk, ← hDdef, hD0]
    · show dist (mk p) (mk p) = _
      rw [dist_self, hDdef, ← hD0, mul_zero]
  have hS : 0 < sinh D := sinh_pos_iff.2 hD0
  obtain ⟨τ, hτ, hτn⟩ := GX.exists_addCircle_rep (q.θ - p.θ)
  rw [norm_sub_rev] at hτn
  set c := τ / 2 with hcdef
  have hc : |c| < π / 2 := by rw [hcdef, abs_div, abs_two]; linarith
  have hτα : |τ| ≤ α / 2 := by
    rw [hτn]
    have := AddCircle.norm_le_half_period α (x := p.θ - q.θ) hα.out.ne'
    rwa [abs_of_pos hα.out] at this
  have hcos : 0 < cos c :=
    cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩
  have hDK : cosh D = cosh p.r * cosh q.r - sinh p.r * sinh q.r * cos (2 * c) := by
    rw [hDdef, dist_mk, HypPlaneConePoint.dist_def, angDist, min_eq_left h.le, ← hτn, hypLaw_abs,
      cosh_hypLaw, hcdef]
    ring_nf
  have hsp : 0 < sinh p.r := sinh_pos_iff.2 hp
  have hsq : 0 < sinh q.r := sinh_pos_iff.2 hq
  have hcp := cosh_pos p.r
  have hcq := cosh_pos q.r
  set a : ℝ → ℝ := fun s => sinh (D - s * D) / sinh D with ha
  set b : ℝ → ℝ := fun s => sinh (s * D) / sinh D with hb
  set X : ℝ → ℝ := fun s => a s * cosh p.r + b s * cosh q.r with hX
  set L : ℝ → ℝ := fun s => a s * sinh p.r + b s * sinh q.r with hL
  set A : ℝ → ℝ := fun s => L s * cos c with hA
  set B : ℝ → ℝ := fun s => (b s * sinh q.r - a s * sinh p.r) * sin c with hB
  set ψ : ℝ → ℝ := fun s => arctan (B s / A s) with hψ
  have hab : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ a s ∧ 0 ≤ b s ∧ 0 < a s + b s := by
    intro s hs
    have h1 : 0 ≤ s * D := mul_nonneg hs.1 hD0.le
    have h2 : s * D ≤ D := by nlinarith [hs.2]
    refine ⟨div_nonneg (sinh_nonneg_iff.2 (by linarith)) hS.le,
      div_nonneg (sinh_nonneg_iff.2 h1) hS.le, ?_⟩
    simp only [ha, hb]
    rw [← add_div]
    refine div_pos ?_ hS
    rcases le_or_gt s (1 / 2) with h3 | h3
    · have : 0 < sinh (D - s * D) := sinh_pos_iff.2 (by nlinarith)
      linarith [sinh_nonneg_iff.2 h1]
    · have : 0 < sinh (s * D) := sinh_pos_iff.2 (by nlinarith)
      linarith [sinh_nonneg_iff.2 (by linarith : 0 ≤ D - s * D)]
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v : ℝ, 0 < u → 0 < v → 0 < a s * u + b s * v := by
    intro s hs u v hu hv
    obtain ⟨h1, h2, h3⟩ := hab s hs
    rcases h1.eq_or_lt with h4 | h4
    · rw [← h4]; nlinarith [mul_pos (by linarith : 0 < b s) hv]
    · nlinarith [mul_pos h4 hu, mul_nonneg h2 hv.le]
  have hXpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < X s := fun s hs => hpos s hs _ _ hcp hcq
  have hLpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < L s := fun s hs => hpos s hs _ _ hsp hsq
  have hApos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < A s := fun s hs => mul_pos (hLpos s hs) hcos
  have hinner : ∀ s s' : ℝ, X s * X s' - A s * A s' - B s * B s' = cosh ((s - s') * D) := by
    intro s s'
    have e1 := hyp_components (a s) (b s) (a s') (b s') p.r q.r c
    have e2 := sinh_slerp_identity hS.ne' (s * D) (s' * D)
    rw [← hDK] at e1
    rw [show (s - s') * D = s * D - s' * D by ring, ← e2]
    simp only [hX, hA, hL, hB, ha, hb] at e1 ⊢
    linear_combination e1
  have hnorm : ∀ s, X s ^ 2 - A s ^ 2 - B s ^ 2 = 1 := by
    intro s; have := hinner s s; rw [sub_self, zero_mul, cosh_zero] at this; linarith
  have hψc : ∀ s ∈ Icc (0 : ℝ) 1, |ψ s| ≤ |c| := by
    intro s hs
    have hLs := hLpos s hs
    obtain ⟨h1, h2, -⟩ := hab s hs
    set t := b s * sinh q.r / L s with ht
    have hsA : GX.segA (L s) (L s) c t = A s := by simp [GX.segA, hA]
    have hsB : GX.segB (L s) (L s) c t = B s := by
      have hLne : a s * sinh p.r + b s * sinh q.r ≠ 0 := hLs.ne'
      simp only [GX.segB, hB, ht, hL]
      field_simp
      ring
    have hb' : b s * sinh q.r ≤ L s := by
      simp only [hL]; nlinarith [mul_nonneg h1 hsp.le]
    have := GX.abs_arctan_seg_le hLs hLs hc
      ⟨div_nonneg (mul_nonneg h2 hsq.le) hLs.le, (div_le_one hLs).2 hb'⟩
    rwa [hsA, hsB] at this
  set ρ : ℝ → ℝ := fun s => arsinh √(A s ^ 2 + B s ^ 2) with hρ
  have hsinhρ : ∀ s, sinh (ρ s) = √(A s ^ 2 + B s ^ 2) := fun s => sinh_arsinh _
  have hcoshρ : ∀ s ∈ Icc (0 : ℝ) 1, cosh (ρ s) = X s := by
    intro s hs
    rw [hρ, cosh_arsinh, sq_sqrt (by positivity),
      show 1 + (A s ^ 2 + B s ^ 2) = X s ^ 2 by linarith [hnorm s], sqrt_sq (hXpos s hs).le]
  have hρ0 : ∀ s, 0 ≤ ρ s := fun s => arsinh_nonneg_iff.2 (sqrt_nonneg _)
  have hAc : ∀ u ∈ Icc (0 : ℝ) 1, √(A u ^ 2 + B u ^ 2) * cos (ψ u) = A u := fun u hu =>
    GX.sqrt_mul_cos_arctan (hApos u hu)
  have hAs : ∀ u ∈ Icc (0 : ℝ) 1, √(A u ^ 2 + B u ^ 2) * sin (ψ u) = B u := fun u hu =>
    GX.sqrt_mul_sin_arctan (hApos u hu)
  clear_value ψ ρ
  let P : ℝ → HypPlaneConePoint α := fun s =>
    ⟨ρ s, p.θ + ((c + ψ s : ℝ) : AddCircle α), hρ0 s⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ha0 : a 0 = 1 := by simp only [ha, zero_mul, sub_zero]; exact div_self hS.ne'
  have hb0 : b 0 = 0 := by simp [hb]
  have ha1 : a 1 = 0 := by simp [ha]
  have hb1 : b 1 = 1 := by simp only [hb, one_mul]; exact div_self hS.ne'
  have hcosh_inj : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → cosh x = cosh y → x = y := fun hx hy hxy =>
    cosh_injOn hx hy hxy
  refine ⟨fun s => mk (P s), ?_, ?_, fun s hs s' hs' => ?_⟩
  · have hψ0 : ψ 0 = -c := by
      rw [hψ]
      refine arctan_eq_of_tan_eq ?_ ⟨by linarith [le_abs_self c], by linarith [neg_abs_le c]⟩
      simp only [hB, hA, hL, ha0, hb0, tan_eq_sin_div_cos, sin_neg, cos_neg]
      field_simp
      ring
    refine congrArg mk ?_
    ext
    · show ρ 0 = p.r
      refine hcosh_inj (hρ0 0) p.r_nonneg ?_
      rw [hcoshρ 0 h0]
      simp only [hX, ha0, hb0, one_mul, zero_mul, add_zero]
    · show p.θ + ((c + ψ 0 : ℝ) : AddCircle α) = p.θ
      rw [hψ0, add_neg_cancel, AddCircle.coe_zero, add_zero]
  · have hψ1 : ψ 1 = c := by
      rw [hψ]
      refine arctan_eq_of_tan_eq ?_ ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩
      simp only [hB, hA, hL, ha1, hb1, tan_eq_sin_div_cos]
      field_simp
      ring
    refine congrArg mk ?_
    ext
    · show ρ 1 = q.r
      refine hcosh_inj (hρ0 1) q.r_nonneg ?_
      rw [hcoshρ 1 h1]
      simp only [hX, ha1, hb1, one_mul, zero_mul, zero_add]
    · show p.θ + ((c + ψ 1 : ℝ) : AddCircle α) = q.θ
      rw [hψ1, show c + c = τ by rw [hcdef]; ring, hτ, add_sub_cancel]
  · show dist (mk (P s)) (mk (P s')) = _
    have hd : |ψ s - ψ s'| ≤ |τ| := by
      have := abs_sub (ψ s) (ψ s')
      have h2 : |τ| = 2 * |c| := by rw [hcdef, abs_div, abs_two]; ring
      linarith [hψc s hs, hψc s' hs']
    have hang : angDist (P s).θ (P s').θ = |ψ s - ψ s'| := by
      show angDist (p.θ + ((c + ψ s : ℝ) : AddCircle α)) (p.θ + ((c + ψ s' : ℝ) : AddCircle α)) = _
      rw [angDist, add_sub_add_left_eq_sub, ← AddCircle.coe_sub,
        show c + ψ s - (c + ψ s') = ψ s - ψ s' by ring,
        (AddCircle.norm_coe_eq_abs_iff α hα.out.ne').2 (by rw [abs_of_pos hα.out]; linarith)]
      exact min_eq_left (by linarith)
    have harg : cosh (ρ s) * cosh (ρ s') - sinh (ρ s) * sinh (ρ s') * cos (ψ s - ψ s') =
        cosh ((s - s') * D) := by
      rw [hcoshρ s hs, hcoshρ s' hs', hsinhρ, hsinhρ, cos_sub]
      linear_combination hinner s s' - (√(A s' ^ 2 + B s' ^ 2) * cos (ψ s')) * hAc s hs -
        A s * hAc s' hs' - (√(A s' ^ 2 + B s' ^ 2) * sin (ψ s')) * hAs s hs - B s * hAs s' hs'
    rw [dist_mk, HypPlaneConePoint.dist_def, hang, hypLaw_abs]
    show hypLaw (ρ s) (ρ s') (ψ s - ψ s') = _
    refine hypLaw_eq_of_cosh (mul_nonneg (abs_nonneg _) hD0.le) ?_
    rw [harg, ← cosh_abs ((s - s') * D), abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ D from hD0.le)]

/-- **The hyperbolic cone is geodesic** (a `Causal.GeodesicSpace`): through the apex when the
directions are at least `π` apart (or one end is the apex), along the hyperbolic geodesic of the
sector they span otherwise. -/
instance instGeodesicSpace [Fact (0 < α)] : Causal.GeodesicSpace (HypPlaneCone α) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨q, rfl⟩ := mk_surjective y
  by_cases h : p.r = 0 ∨ q.r = 0 ∨ π ≤ ‖p.θ - q.θ‖
  · exact exists_geodesic_through_apex p q h
  · push Not at h
    exact exists_geodesic_arc p q (lt_of_le_of_ne p.r_nonneg (Ne.symm h.1))
      (lt_of_le_of_ne q.r_nonneg (Ne.symm h.2.1)) h.2.2

/-! ## 5. The static spacetime is globally hyperbolic -/

/-- **The static spacetime `ℝ × HypPlaneCone α` is globally hyperbolic** (lean-causal's
`Causal.staticCausality.globallyHyperbolic`, the cone being proper and geodesic). -/
theorem globallyHyperbolic [Fact (0 < α)] :
    (Causal.staticCausality (HypPlaneCone α)).GloballyHyperbolic :=
  Causal.staticCausality.globallyHyperbolic

/-- **Instance (`α = π < 2π`)**: the hyperbolic cone of angle `π` is geodesic. -/
theorem geodesicSpace_pi :
    haveI : Fact (0 < π) := ⟨pi_pos⟩
    Causal.GeodesicSpace (HypPlaneCone π) :=
  haveI : Fact (0 < π) := ⟨pi_pos⟩
  inferInstance

/-- **Instance (`α = 3π > 2π`)**: the hyperbolic cone of angle `3π` is geodesic. -/
theorem geodesicSpace_three_pi :
    haveI : Fact (0 < 3 * π) := ⟨by positivity⟩
    Causal.GeodesicSpace (HypPlaneCone (3 * π)) :=
  haveI : Fact (0 < 3 * π) := ⟨by positivity⟩
  inferInstance

/-- **Instance (`α = π < 2π`)**: the static spacetime over the hyperbolic cone of angle `π` is
globally hyperbolic. -/
theorem globallyHyperbolic_pi :
    haveI : Fact (0 < π) := ⟨pi_pos⟩
    (Causal.staticCausality (HypPlaneCone π)).GloballyHyperbolic :=
  haveI : Fact (0 < π) := ⟨pi_pos⟩
  globallyHyperbolic

/-- **Instance (`α = 3π > 2π`)**: the static spacetime over the hyperbolic cone of angle `3π` is
globally hyperbolic. -/
theorem globallyHyperbolic_three_pi :
    haveI : Fact (0 < 3 * π) := ⟨by positivity⟩
    (Causal.staticCausality (HypPlaneCone (3 * π))).GloballyHyperbolic :=
  haveI : Fact (0 < 3 * π) := ⟨by positivity⟩
  globallyHyperbolic

end HypPlaneCone

/-! ## 6. `HypPlaneCone (2π)` is the hyperbolic plane -/

namespace HypPlaneConePoint

/-- The point of the Poincaré disc of polar coordinates `p`: `tanh(r/2) e^{iθ}`. -/
noncomputable def toDisc (p : HypPlaneConePoint (2 * π)) : PoincareDisc :=
  hypDiscPt p.r (AddCircle.toCircle p.θ)

/-- **The Poincaré distance of the disc points is the distance of the cone of angle `2π`.** -/
theorem hypDist_toDisc (p q : HypPlaneConePoint (2 * π)) :
    hypDist p.toDisc q.toDisc = dist p q := by
  obtain ⟨σ, hσ, hσn⟩ := exists_addCircle_rep (q.θ - p.θ)
  have hq : q.θ = p.θ + (σ : AddCircle (2 * π)) := by rw [hσ]; abel
  have hπ : ‖p.θ - q.θ‖ ≤ π := by
    have := AddCircle.norm_le_half_period (2 * π) (x := p.θ - q.θ) (by positivity)
    rwa [abs_of_pos (by positivity), mul_div_cancel_left₀ _ two_ne_zero] at this
  rw [dist_def, angDist, min_eq_left hπ, norm_sub_rev, ← hσn, hypLaw_abs]
  symm
  refine hypLaw_eq_of_cosh dist_nonneg ?_
  rw [toDisc, toDisc, cosh_hypDist_hypDiscPt, hq, AddCircle.toCircle_add, Circle.coe_mul,
    Cone.toCircle_coe_two_pi]
  set u : ℂ := (AddCircle.toCircle p.θ : ℂ)
  have hu : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Circle.normSq_coe (AddCircle.toCircle p.θ)
    rw [Complex.normSq_apply] at this; linear_combination this
  simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination (-(sinh p.r * sinh q.r * cos σ)) * hu

end HypPlaneConePoint

namespace HypPlaneCone

/-- The map `HypPlaneCone (2π) → ℍ`: the Cayley image of the disc point `tanh(r/2) e^{iθ}`. -/
noncomputable def toUHPMap : HypPlaneCone (2 * π) → UpperHalfPlane :=
  SeparationQuotient.lift (fun p => toUHP p.toDisc) fun x y h => by
    rw [← dist_eq_zero]
    show hypDist x.toDisc y.toDisc = 0
    rw [HypPlaneConePoint.hypDist_toDisc]; exact Metric.inseparable_iff.1 h

theorem toUHPMap_mk (p : HypPlaneConePoint (2 * π)) : toUHPMap (mk p) = toUHP p.toDisc := rfl

theorem isometry_toUHPMap : Isometry toUHPMap := by
  refine Isometry.of_dist_eq fun x y => ?_
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨q, rfl⟩ := mk_surjective y
  rw [toUHPMap_mk, toUHPMap_mk, dist_mk]
  exact HypPlaneConePoint.hypDist_toDisc p q

/-- Polar coordinates of a point of `ℍ` read in the disc: `(2 artanh |z|, arg z)`, `z` its Cayley
image. -/
noncomputable def ofUHP (w : UpperHalfPlane) : HypPlaneCone (2 * π) :=
  mk ⟨2 * artanh ‖cay (w : ℂ)‖, (Complex.arg (cay (w : ℂ)) : ℝ),
    mul_nonneg zero_le_two (artanh_nonneg (norm_nonneg _))⟩

theorem toUHPMap_ofUHP (w : UpperHalfPlane) : toUHPMap (ofUHP w) = w := by
  have hz : Complex.normSq (cay (w : ℂ)) < 1 := normSq_cay_lt w.im_pos
  have hn : ‖cay (w : ℂ)‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq]; exact hz
  rw [ofUHP, toUHPMap_mk]
  apply UpperHalfPlane.ext
  show cayInv _ = (w : ℂ)
  have e : ((HypPlaneConePoint.toDisc ⟨2 * artanh ‖cay (w : ℂ)‖,
      (Complex.arg (cay (w : ℂ)) : ℝ),
      mul_nonneg zero_le_two (artanh_nonneg (norm_nonneg _))⟩ : PoincareDisc) : ℂ) =
      cay (w : ℂ) := by
    simp only [HypPlaneConePoint.toDisc, hypDiscPt, Cone.toCircle_coe_two_pi]
    rw [mul_div_cancel_left₀ _ two_ne_zero, tanh_artanh ⟨by linarith [norm_nonneg (cay (w : ℂ))], hn⟩,
      Complex.norm_mul_exp_arg_mul_I]
  rw [e, cayInv_cay w.im_pos]

end HypPlaneCone

/-- **`HypPlaneCone (2π)` is the hyperbolic plane** `ℍ` with mathlib's hyperbolic metric. -/
noncomputable def hypPlaneConeTwoPiIso : HypPlaneCone (2 * π) ≃ᵢ UpperHalfPlane :=
  IsometryEquiv.mk' HypPlaneCone.toUHPMap HypPlaneCone.ofUHP HypPlaneCone.toUHPMap_ofUHP
    HypPlaneCone.isometry_toUHPMap

/-- **The apex of `HypPlaneCone (2π)` goes to `i`.** -/
theorem hypPlaneConeTwoPiIso_apex : hypPlaneConeTwoPiIso HypPlaneCone.apex = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  show cayInv _ = Complex.I
  simp [HypPlaneConePoint.toDisc, hypDiscPt, cayInv]

end GX
