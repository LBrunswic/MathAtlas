import GX.Lorentz.StaticDomainCauchy
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# The spherical cone `H_α` of angle `α` and radius `π/2` is a geodesic metric space whose static domain over `π/2 − d(apex, ·)` has the Cauchy slice `t = 0`, and `H_{2π}` is the round hemisphere

Target `T-bbs-s6-spherical-cone` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N36 § 5, N37 § 5). No ledger label of `colI_v1.tex` is certified here
and nothing is marked: `H_α` is the space part of the static chart of a time-like line, a
research step behind T-bbs-s6-line-time, -pushup, -cone-slice-line and -gh-particle.
0 `sorry`, standard axioms only. Imports the strict `GX.Lorentz.StaticDomainCauchy` (which brings
`GX.AdSHemi`, the static lemma and the flat-cone tools of `GX.Singular.Quotient`) and one mathlib
module (the triangle inequality for angles); lean-causal only through them (DEC-33).

> A massive particle of cone angle `α` replaces `φ ∈ ℝ/2πℤ` by `φ ∈ ℝ/αℤ`. The space becomes
> `H_α`, the spherical cone of angle `α` and radius `π/2`, with distance given by the spherical
> law of cosines, `cos d = cos σ₁ cos σ₂ + sin σ₁ sin σ₂ cos(min(δ, π))`, and `d = σ₁ + σ₂`
> across `δ ≥ π`. (N36 § 5, **[r]**)

## Main declarations

* **The space.** `GX.SphHemiCone α`: polar coordinates `(σ, θ)`, `σ ∈ [0, π/2[`,
  `θ ∈ ℝ/αℤ` (`GX.SphHemiConePoint`), with the distance `GX.sphLaw σ₁ σ₂ (min(δ, π))`,
  `sphLaw r s a = arccos(cos r cos s + sin r sin s cos a)`, `δ = ‖θ₁ − θ₂‖` (`GX.angDist`), and
  the directions of `σ = 0` identified (the separation quotient, the apex `GX.SphHemiCone.apex`).
  **(i) It is a metric space** (`GX.SphHemiConePoint.instPseudoMetricSpace`,
  `GX.SphHemiCone.instMetricSpace`): the spherical triangle inequality after unfolding two
  sectors side by side (`GX.sphLaw_add_le`, mathlib's `angle_le_angle_add_angle` on the points
  `GX.sphVec` of the unit sphere of `ℝ³`) and the monotonicity in the angle on `[0, π]`
  (`GX.sphLaw_mono`). Across `δ ≥ π` the distance is `σ₁ + σ₂`
  (`GX.SphHemiConePoint.dist_of_pi_le`); `d(apex, x) = σ` (`GX.SphHemiCone.rad_mk`).
* **(ii) `Causal.GeodesicSpace (SphHemiCone α)`** (`GX.SphHemiCone.instGeodesicSpace`): through
  the apex (`GX.SphHemiCone.exists_geodesic_through_apex`), or along the great-circle arc of the
  sector the two directions span (`GX.SphHemiCone.exists_geodesic_arc`, the constant-speed arc
  `GX.slerp_identity` read in polar coordinates; its points stay in the open hemisphere).
* **(iii)** `x ↦ π/2 − d(apex, x)` is 1-Lipschitz (`GX.SphHemiCone.lipschitzWith_timeBound`);
  closed balls about the apex of radius `< π/2` are compact
  (`GX.SphHemiCone.isCompact_closedBall_apex`), hence the superlevel sets `{π/2 − d(apex, ·) ≥ c}`,
  `c > 0`, are complete (`GX.SphHemiCone.isComplete_superlevel_timeBound`), and `H_α` is
  σ-compact (the instance `GX.SphHemiCone.instSigmaCompactSpace`), so separable and second
  countable.
* **(iv)** The slice `t = 0` is a Cauchy surface of `{|t| < π/2 − d(apex, x)}` for
  `Causal.staticCausality (SphHemiCone α)`
  (`GX.SphHemiCone.isCauchySurfaceOn_staticDomain_timeBound`, by
  `GX.isCauchySurfaceOn_staticDomain_self`).
* **(v) `H_{2π}` is the round hemisphere**: `GX.sphHemiConeTwoPiIso : SphHemiCone (2π) ≃ᵢ
  AdSHemi 2`, `(σ, θ) ↦ tan σ · e^{iθ}` in the gnomonic coordinate, the apex going to the pole
  (`GX.sphHemiConeTwoPiIso_apex`).
* **Instances** (every hypothesis inhabited): `α = π` and `α = 3π`, on both sides of `2π`
  (`GX.SphHemiCone.isCauchySurfaceOn_staticDomain_timeBound_pi`, `…_three_pi`), and the point
  `(0, apex)` of the static domain (`GX.SphHemiCone.apex_mem_staticDomain`).

## Hypothesis checklist

| N36 § 5 / the target | here |
|---|---|
| `α > 0` | ✓ carried as `[Fact (0 < α)]` for (ii)–(iv); the metric space is defined for every `α` |
| `σ ∈ [0, π/2[` | ✓ (`SphHemiConePoint.σ_nonneg`, `σ_lt`) |
| distance `cos d = cos σ₁ cos σ₂ + sin σ₁ sin σ₂ cos(min(δ, π))` | ✓ definitional (`dist_def`, `cos_sphLaw`) |
| `d = σ₁ + σ₂` when `δ ≥ π` | ✓ `dist_of_pi_le` |
| (iii) complete superlevel sets, `c > 0` | ✓ |
| (v) apex at the pole | ✓ |

## SCOPE (disclosed)

* **The definition is the distance formula**, as for the flat cone (`GX.Cone`, lean-causal's
  `Causal.Model.Cone`): `H_α` is the open ball of radius `π/2` about the apex of the spherical
  `κ = 1` cone over the circle of length `α` (Bridson–Haefliger, Def. I.5.6, cited from memory).
  That it is the length metric of `dσ² + sin²σ dθ²` is argued in prose, not formalized (the
  library has no Riemannian metric); off the apex a sector of angle `< π` is a lune of the unit
  sphere (`angle_sphVec`), so the metric is locally the round one.
* **`H_α` is not complete** (the radius `π/2` is open); only the superlevel sets are, which is
  what the static lemma asks. Not proved here: that a non-apex point has a neighbourhood
  isometric to a round disc, and the comparison with the (G, X)-structure spherical cone
  `GX.SphCone` of `GX.Spherical.ConeSurface`, which carries no metric.
* **The static chart is not here**: that `staticCausality H_α` is the causality of a massive
  particle of `e(𝔢(L))` near its line is T-bbs-s6-line-time (N37 § 5).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through `GX.Lorentz.StaticDomainCauchy`.
-/

namespace GX

open Set Real Metric Topology InnerProductGeometry

/-! ## 1. The spherical law of cosines -/

/-- **The spherical law of cosines**: the distance on the unit sphere between two points at
distances `r`, `s` from a pole, seen from it under the angle `a`. -/
noncomputable def sphLaw (r s a : ℝ) : ℝ := arccos (cos r * cos s + sin r * sin s * cos a)
/-- The point of the unit sphere of `ℝ³` at distance `r` from the pole `(1, 0, 0)`, of
longitude `φ`. -/
noncomputable def sphVec (r φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos r, sin r * cos φ, sin r * sin φ]
theorem inner_sphVec (r φ s ψ : ℝ) :
    inner ℝ (sphVec r φ) (sphVec s ψ) = cos r * cos s + sin r * sin s * cos (ψ - φ) := by
  simp [sphVec, PiLp.inner_apply, Fin.sum_univ_three, cos_sub]
  ring

theorem norm_sphVec (r φ : ℝ) : ‖sphVec r φ‖ = 1 := by
  have h := inner_sphVec r φ r φ
  rw [real_inner_self_eq_norm_sq, sub_self, cos_zero, mul_one] at h
  have h2 : ‖sphVec r φ‖ ^ 2 = 1 := by rw [h]; nlinarith [sin_sq_add_cos_sq r]
  have := norm_nonneg (sphVec r φ)
  nlinarith

/-- The angle between two points of the sphere is the spherical law of cosines. -/
theorem angle_sphVec (r φ s ψ : ℝ) : angle (sphVec r φ) (sphVec s ψ) = sphLaw r s (ψ - φ) := by
  rw [angle, norm_sphVec, norm_sphVec, inner_sphVec, mul_one, div_one, sphLaw]

theorem sphLaw_comm (r s a : ℝ) : sphLaw r s a = sphLaw s r a := by
  unfold sphLaw; ring_nf

theorem sphLaw_neg (r s a : ℝ) : sphLaw r s (-a) = sphLaw r s a := by
  unfold sphLaw; rw [cos_neg]

theorem sphLaw_abs (r s a : ℝ) : sphLaw r s |a| = sphLaw r s a := by
  rcases abs_choice a with h | h <;> rw [h]; exact sphLaw_neg r s a

theorem sphLaw_nonneg (r s a : ℝ) : 0 ≤ sphLaw r s a := arccos_nonneg _

theorem sphLaw_le_pi (r s a : ℝ) : sphLaw r s a ≤ π := arccos_le_pi _

theorem sphLaw_add_le (r₁ r₂ r₃ a b : ℝ) :
    sphLaw r₁ r₃ (a + b) ≤ sphLaw r₁ r₂ a + sphLaw r₂ r₃ b := by
  have h := angle_le_angle_add_angle (sphVec r₁ 0) (sphVec r₂ a) (sphVec r₃ (a + b))
  rwa [angle_sphVec, angle_sphVec, angle_sphVec, sub_zero, sub_zero, add_sub_cancel_left] at h

theorem sphLaw_mono {r s a b : ℝ} (hr : 0 ≤ sin r) (hs : 0 ≤ sin s) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ π) : sphLaw r s a ≤ sphLaw r s b := by
  unfold sphLaw
  refine arccos_le_arccos ?_
  have := cos_le_cos_of_nonneg_of_le_pi ha hb hab
  nlinarith [mul_nonneg hr hs]

theorem arccos_cos_abs {x : ℝ} (hx : |x| ≤ π) : arccos (cos x) = |x| := by
  rw [← cos_abs, arccos_cos (abs_nonneg x) hx]

theorem sphLaw_zero {r s : ℝ} (h : |r - s| ≤ π) : sphLaw r s 0 = |r - s| := by
  unfold sphLaw
  rw [cos_zero, mul_one, ← cos_sub, arccos_cos_abs h]

theorem sphLaw_pi {r s : ℝ} (h0 : 0 ≤ r + s) (h : r + s ≤ π) : sphLaw r s π = r + s := by
  unfold sphLaw
  rw [cos_pi, show cos r * cos s + sin r * sin s * -1 = cos (r + s) by rw [cos_add]; ring,
    arccos_cos h0 h]

theorem sphLaw_zero_left {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ π) (a : ℝ) : sphLaw 0 s a = s := by
  unfold sphLaw
  rw [cos_zero, sin_zero, one_mul, zero_mul, zero_mul, add_zero, arccos_cos h0 h]

/-- Along a circle of radius `s` about the pole, the distance is at most the angle. -/
theorem sphLaw_self_le (s a : ℝ) : sphLaw s s a ≤ |a| := by
  rcases le_or_gt |a| π with h | h
  · rw [← arccos_cos_abs h]
    unfold sphLaw
    refine arccos_le_arccos ?_
    have h1 := sin_sq_add_cos_sq s
    have h2 := cos_le_one a
    nlinarith [sq_nonneg (cos s), mul_nonneg (sq_nonneg (cos s)) (sub_nonneg.2 h2)]
  · exact (sphLaw_le_pi _ _ _).trans h.le

theorem abs_sub_le_sphLaw {r s : ℝ} (hr : 0 ≤ sin r) (hs : 0 ≤ sin s) (h : |r - s| ≤ π) (a : ℝ) :
    |r - s| ≤ sphLaw r s a := by
  rw [← sphLaw_zero h]
  unfold sphLaw
  refine arccos_le_arccos ?_
  rw [cos_zero]
  nlinarith [mul_nonneg hr hs, cos_le_one a]

theorem sphLaw_le_add {r s : ℝ} (hr : 0 ≤ sin r) (hs : 0 ≤ sin s) (h0 : 0 ≤ r + s) (h : r + s ≤ π)
    (a : ℝ) : sphLaw r s a ≤ r + s := by
  rw [← sphLaw_pi h0 h]
  unfold sphLaw
  refine arccos_le_arccos ?_
  rw [cos_pi]
  nlinarith [mul_nonneg hr hs, neg_one_le_cos a]

/-- Moving radially, then along a circle. -/
theorem sphLaw_le_abs_sub_add {r s : ℝ} (h : |r - s| ≤ π) (a : ℝ) :
    sphLaw r s a ≤ |r - s| + |a| := by
  have h1 := sphLaw_add_le r s s 0 a
  rw [zero_add, sphLaw_zero h] at h1
  linarith [sphLaw_self_le s a]

/-- `cos d` is the spherical law of cosines. -/
theorem cos_sphLaw (r s a : ℝ) : cos (sphLaw r s a) = cos r * cos s + sin r * sin s * cos a := by
  have h := abs_real_inner_le_norm (sphVec r 0) (sphVec s a)
  rw [inner_sphVec, norm_sphVec, norm_sphVec, sub_zero, mul_one] at h
  exact cos_arccos (abs_le.1 h).1 (abs_le.1 h).2

/-- The great-circle arc `(sin((1 − s)D) u + sin(sD) v) / sin D` has constant speed `D`: the
inner product of two of its points is `cos((s − s')D)`. -/
theorem slerp_identity {D : ℝ} (hS : sin D ≠ 0) (x y : ℝ) :
    sin (D - x) / sin D * (sin (D - y) / sin D) + sin x / sin D * (sin y / sin D) +
      (sin (D - x) / sin D * (sin y / sin D) + sin (D - y) / sin D * (sin x / sin D)) * cos D =
      cos (x - y) := by
  rw [sin_sub, sin_sub, cos_sub]
  field_simp
  linear_combination (-(sin x * sin y)) * sin_sq_add_cos_sq D

/-- The inner product of two combinations `a u + b v`, `u, v` the points of the unit sphere at
distances `r`, `q` from the pole and longitudes `−c`, `c`. -/
theorem sph_components (a b a' b' r q c : ℝ) :
    (a * cos r + b * cos q) * (a' * cos r + b' * cos q) +
      (a * sin r + b * sin q) * cos c * ((a' * sin r + b' * sin q) * cos c) +
      (b * sin q - a * sin r) * sin c * ((b' * sin q - a' * sin r) * sin c) =
      a * a' + b * b' + (a * b' + a' * b) * (cos r * cos q + sin r * sin q * cos (2 * c)) := by
  rw [cos_two_mul']
  linear_combination (a * a') * sin_sq_add_cos_sq r + (b * b') * sin_sq_add_cos_sq q +
    (a * a' * sin r ^ 2 + b * b' * sin q ^ 2) * sin_sq_add_cos_sq c

/-! ## 2. Polar coordinates -/


/-- A point of `H_α` in polar coordinates: a radius `σ ∈ [0, π/2[` and a direction `θ` on the
circle of length `α`. -/
@[ext]
structure SphHemiConePoint (α : ℝ) where
  /-- The distance to the apex. -/
  σ : ℝ
  /-- The direction. -/
  θ : AddCircle α
  σ_nonneg : 0 ≤ σ
  σ_lt : σ < π / 2

namespace SphHemiConePoint

variable {α : ℝ}

theorem sin_σ_nonneg (p : SphHemiConePoint α) : 0 ≤ sin p.σ :=
  sin_nonneg_of_nonneg_of_le_pi p.σ_nonneg (by linarith [p.σ_lt, pi_pos])

theorem cos_σ_pos (p : SphHemiConePoint α) : 0 < cos p.σ :=
  cos_pos_of_mem_Ioo ⟨by linarith [p.σ_nonneg, pi_pos], p.σ_lt⟩

theorem abs_σ_sub_le (p q : SphHemiConePoint α) : |p.σ - q.σ| ≤ π := by
  rw [abs_le]; constructor <;> linarith [p.σ_nonneg, p.σ_lt, q.σ_nonneg, q.σ_lt, pi_pos]

/-- **The distance of `H_α`**: the spherical law of cosines with the angle `min(δ, π)`, `δ` the
distance of the directions on the circle of length `α`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (SphHemiConePoint α) where
  dist p q := sphLaw p.σ q.σ (angDist p.θ q.θ)
  dist_self p := by
    show sphLaw p.σ p.σ (angDist p.θ p.θ) = 0
    rw [angDist_self, sphLaw_zero (by rw [sub_self, abs_zero]; exact pi_pos.le), sub_self,
      abs_zero]
  dist_comm p q := by
    show sphLaw p.σ q.σ (angDist p.θ q.θ) = sphLaw q.σ p.σ (angDist q.θ p.θ)
    rw [angDist_comm, sphLaw_comm]
  dist_triangle p q w := by
    show sphLaw p.σ w.σ (angDist p.θ w.θ) ≤
      sphLaw p.σ q.σ (angDist p.θ q.θ) + sphLaw q.σ w.σ (angDist q.θ w.θ)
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
    calc sphLaw p.σ w.σ (angDist p.θ w.θ) ≤ sphLaw p.σ w.σ (a + b') :=
          sphLaw_mono p.sin_σ_nonneg w.sin_σ_nonneg hc (hsum ▸ htri)
            (by rw [hsum]; exact min_le_right _ _)
      _ ≤ sphLaw p.σ q.σ a + sphLaw q.σ w.σ b' := sphLaw_add_le _ _ _ _ _
      _ ≤ sphLaw p.σ q.σ a + sphLaw q.σ w.σ b := by
          linarith [sphLaw_mono q.sin_σ_nonneg w.sin_σ_nonneg hb'0 hb'b hb']

theorem dist_def (p q : SphHemiConePoint α) : dist p q = sphLaw p.σ q.σ (angDist p.θ q.θ) := rfl

theorem abs_σ_sub_le_dist (p q : SphHemiConePoint α) : |p.σ - q.σ| ≤ dist p q :=
  abs_sub_le_sphLaw p.sin_σ_nonneg q.sin_σ_nonneg (abs_σ_sub_le p q) _

theorem dist_of_σ_eq_zero {p q : SphHemiConePoint α} (hp : p.σ = 0) : dist p q = q.σ := by
  rw [dist_def, hp, sphLaw_zero_left q.σ_nonneg (by linarith [q.σ_lt, pi_pos])]

theorem dist_le_add (p q : SphHemiConePoint α) : dist p q ≤ p.σ + q.σ :=
  sphLaw_le_add p.sin_σ_nonneg q.sin_σ_nonneg (add_nonneg p.σ_nonneg q.σ_nonneg)
    (by linarith [p.σ_lt, q.σ_lt]) _

/-- Two points on one ray. -/
theorem dist_same_dir {p q : SphHemiConePoint α} (h : p.θ = q.θ) : dist p q = |p.σ - q.σ| := by
  rw [dist_def, h, angDist_self, sphLaw_zero (abs_σ_sub_le p q)]

/-- **Two points whose directions are at least `π` apart: the distance runs through the apex**,
`d = σ₁ + σ₂`. -/
theorem dist_of_pi_le {p q : SphHemiConePoint α} (h : π ≤ ‖p.θ - q.θ‖) :
    dist p q = p.σ + q.σ := by
  rw [dist_def, angDist, min_eq_right h,
    sphLaw_pi (add_nonneg p.σ_nonneg q.σ_nonneg) (by linarith [p.σ_lt, q.σ_lt])]

end SphHemiConePoint

/-! ## 3. The cone `H_α` -/

/-- **The spherical cone `H_α` of angle `α` and radius `π/2`**: the polar coordinates with the
distance of the spherical law of cosines, the directions of the apex identified (the separation
quotient). -/
def SphHemiCone (α : ℝ) : Type := SeparationQuotient (SphHemiConePoint α)

namespace SphHemiCone

variable {α : ℝ}

noncomputable instance instMetricSpace : MetricSpace (SphHemiCone α) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (SphHemiConePoint α)))

/-- The point of polar coordinates `p`. -/
noncomputable def mk (p : SphHemiConePoint α) : SphHemiCone α := SeparationQuotient.mk p

theorem dist_mk (p q : SphHemiConePoint α) : dist (mk p) (mk q) = dist p q := rfl

theorem mk_surjective : Function.Surjective (mk : SphHemiConePoint α → SphHemiCone α) :=
  SeparationQuotient.surjective_mk

theorem mk_eq_mk_iff {p q : SphHemiConePoint α} : mk p = mk q ↔ dist p q = 0 :=
  SeparationQuotient.mk_eq_mk.trans Metric.inseparable_iff

theorem mk_eq_mk_of_σ_eq_zero {p q : SphHemiConePoint α} (hp : p.σ = 0) (hq : q.σ = 0) :
    mk p = mk q :=
  mk_eq_mk_iff.2 (by rw [SphHemiConePoint.dist_of_σ_eq_zero hp, hq])

/-- **The apex** of `H_α`. -/
noncomputable def apex : SphHemiCone α := mk ⟨0, 0, le_rfl, by positivity⟩

/-- The distance to the apex. -/
noncomputable def rad (x : SphHemiCone α) : ℝ := dist apex x

theorem rad_mk (p : SphHemiConePoint α) : rad (mk p) = p.σ :=
  SphHemiConePoint.dist_of_σ_eq_zero rfl

theorem rad_nonneg (x : SphHemiCone α) : 0 ≤ rad x := dist_nonneg (x := apex)

theorem rad_lt (x : SphHemiCone α) : rad x < π / 2 := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [rad_mk]; exact p.σ_lt

theorem rad_eq_zero {x : SphHemiCone α} : rad x = 0 ↔ x = apex := by
  rw [rad, dist_eq_zero, eq_comm]

theorem mk_eq_apex {p : SphHemiConePoint α} (hp : p.σ = 0) : mk p = apex :=
  mk_eq_mk_of_σ_eq_zero hp rfl

/-- **The time bound `π/2 − d(apex, ·)` is 1-Lipschitz.** -/
theorem lipschitzWith_timeBound : LipschitzWith 1 fun x : SphHemiCone α => π / 2 - rad x :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq,
      show π / 2 - rad x - (π / 2 - rad y) = dist y apex - dist x apex by simp only [rad, dist_comm apex]; ring]
    rw [dist_comm x y]; exact abs_dist_sub_le y x apex

/-- The polar point of radius `u` clamped to `[0, R]`, `R < π/2`, in the direction `θ`. -/
noncomputable def polarClamp {R : ℝ} (hR0 : 0 ≤ R) (hR : R < π / 2) (x : ℝ × AddCircle α) :
    SphHemiCone α :=
  mk ⟨projIcc 0 R hR0 x.1, x.2, (projIcc 0 R hR0 x.1).2.1,
    lt_of_le_of_lt (projIcc 0 R hR0 x.1).2.2 hR⟩

theorem continuous_polarClamp {R : ℝ} (hR0 : 0 ≤ R) (hR : R < π / 2) :
    Continuous (polarClamp (α := α) hR0 hR) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hb : ∀ x : ℝ × AddCircle α, dist (polarClamp hR0 hR x) (polarClamp hR0 hR y) ≤
      |x.1 - y.1| + ‖x.2 - y.2‖ := fun x => by
    rw [polarClamp, polarClamp, dist_mk, SphHemiConePoint.dist_def]
    refine (sphLaw_le_abs_sub_add (SphHemiConePoint.abs_σ_sub_le _ _) _).trans (add_le_add ?_ ?_)
    · have := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := R) hR0).dist_le_mul x.1 y.1
      simpa [Real.dist_eq, Subtype.dist_eq] using this
    · rw [abs_of_nonneg (angDist_nonneg _ _)]
      exact min_le_left _ _
  have hf : Continuous fun x : ℝ × AddCircle α => |x.1 - y.1| + ‖x.2 - y.2‖ := by fun_prop
  have h0 : |y.1 - y.1| + ‖y.2 - y.2‖ = 0 := by simp
  refine squeeze_zero (fun _ => dist_nonneg) hb ?_
  have := hf.tendsto y
  rwa [h0] at this

/-- **Closed balls about the apex of radius `< π/2` are compact.** -/
theorem isCompact_closedBall_apex [Fact (0 < α)] {R : ℝ} (hR : R < π / 2) :
    IsCompact (closedBall (apex : SphHemiCone α) R) := by
  rcases lt_or_ge R 0 with hR0 | hR0
  · rw [closedBall_eq_empty.2 hR0]; exact isCompact_empty
  refine (((isCompact_Icc (a := (0 : ℝ)) (b := R)).prod isCompact_univ).image
    (continuous_polarClamp hR0 hR)).of_isClosed_subset isClosed_closedBall fun z hz => ?_
  obtain ⟨q, rfl⟩ := mk_surjective z
  have hqR : q.σ ≤ R := by
    rw [mem_closedBall, dist_comm] at hz; rw [← rad_mk]; exact hz
  refine ⟨(q.σ, q.θ), ⟨⟨q.σ_nonneg, hqR⟩, trivial⟩, ?_⟩
  rw [polarClamp]
  congr 1
  ext
  · simp [projIcc, q.σ_nonneg, hqR]
  · rfl

/-- **The superlevel sets of `π/2 − d(apex, ·)` are complete** for `c > 0`: closed in a compact
closed ball. -/
theorem isComplete_superlevel_timeBound [Fact (0 < α)] {c : ℝ} (hc : 0 < c) :
    _root_.IsComplete {x : SphHemiCone α | c ≤ π / 2 - rad x} := by
  have hS : IsClosed {x : SphHemiCone α | c ≤ π / 2 - rad x} :=
    isClosed_le continuous_const lipschitzWith_timeBound.continuous
  refine ((isCompact_closedBall_apex (α := α) (R := π / 2 - c) (by linarith)).of_isClosed_subset hS
    fun x hx => ?_).isComplete
  rw [mem_closedBall, dist_comm]
  simp only [mem_setOf_eq] at hx
  show rad x ≤ π / 2 - c
  linarith

/-- **`H_α` is σ-compact** (`α > 0`): the closed balls about the apex of radius `π/2 − 1/(n+1)`
are compact (`isCompact_closedBall_apex`) and exhaust it (`rad_lt`); hence, being metric, it is
separable and second countable. -/
instance instSigmaCompactSpace [Fact (0 < α)] : SigmaCompactSpace (SphHemiCone α) := by
  refine ⟨⟨fun n : ℕ => closedBall (apex : SphHemiCone α) (π / 2 - 1 / ((n : ℝ) + 1)),
    fun n => isCompact_closedBall_apex ?_, ?_⟩⟩
  · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (rad_lt x))
    refine ⟨n, ?_⟩
    rw [mem_closedBall, dist_comm]
    show rad x ≤ _
    linarith


/-! ## 4. Geodesics -/

/-- The point of radius `u` clamped to `[0, M]`, `M < π/2`, in the direction `θ`. -/
noncomputable def clampPt {M : ℝ} (hM : M < π / 2) (u : ℝ) (θ : AddCircle α) :
    SphHemiConePoint α :=
  ⟨max 0 (min u M), θ, le_max_left _ _,
    max_lt (by positivity) (lt_of_le_of_lt (min_le_right _ _) hM)⟩

theorem clampPt_σ {M : ℝ} (hM : M < π / 2) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ M) (θ : AddCircle α) :
    (clampPt hM u θ).σ = u := by
  simp [clampPt, h0, hu]

theorem clampPt_self {M : ℝ} (hM : M < π / 2) (p : SphHemiConePoint α) (hp : p.σ ≤ M) :
    clampPt hM p.σ p.θ = p := by
  ext
  · exact clampPt_σ hM p.σ_nonneg hp p.θ
  · rfl

/-- **The geodesic through the apex**: when one end is the apex, or the directions are at least
`π` apart, go straight to the apex and out again. -/
theorem exists_geodesic_through_apex (p q : SphHemiConePoint α)
    (h : p.σ = 0 ∨ q.σ = 0 ∨ π ≤ ‖p.θ - q.θ‖) :
    ∃ g : ℝ → SphHemiCone α, g 0 = mk p ∧ g 1 = mk q ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ s' ∈ Icc (0 : ℝ) 1, dist (g s) (g s') = |s - s'| * dist (mk p) (mk q) := by
  set M := max p.σ q.σ
  have hM : M < π / 2 := max_lt p.σ_lt q.σ_lt
  set T := p.σ + q.σ with hTdef
  have hT : 0 ≤ T := add_nonneg p.σ_nonneg q.σ_nonneg
  have hpq : dist (mk p) (mk q) = T := by
    rw [dist_mk]
    rcases h with h | h | h
    · rw [SphHemiConePoint.dist_of_σ_eq_zero h, hTdef, h, zero_add]
    · rw [dist_comm, SphHemiConePoint.dist_of_σ_eq_zero h, hTdef, h, add_zero]
    · exact SphHemiConePoint.dist_of_pi_le h
  have hpM : p.σ ≤ M := le_max_left _ _
  have hqM : q.σ ≤ M := le_max_right _ _
  let P : ℝ → SphHemiConePoint α := fun s =>
    if s * T ≤ p.σ then clampPt hM (p.σ - s * T) p.θ else clampPt hM (s * T - p.σ) q.θ
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ s' →
      dist (P s) (P s') = (s' - s) * T := by
    intro s hs s' hs' hss
    have hsT : s * T ≤ s' * T := mul_le_mul_of_nonneg_right hss hT
    have hs'T : s' * T ≤ T := by nlinarith [hs'.2]
    have hs0 : 0 ≤ s * T := mul_nonneg hs.1 hT
    by_cases h1 : s' * T ≤ p.σ
    · simp only [P, if_pos h1, if_pos (hsT.trans h1)]
      rw [SphHemiConePoint.dist_same_dir (p := clampPt hM (p.σ - s * T) p.θ)
        (q := clampPt hM (p.σ - s' * T) p.θ) rfl, clampPt_σ hM (by linarith) (by linarith),
        clampPt_σ hM (by linarith) (by linarith), abs_of_nonneg (by linarith)]
      ring
    by_cases h2 : s * T ≤ p.σ
    · simp only [P, if_pos h2, if_neg h1]
      push Not at h1
      have hσ1 := clampPt_σ hM (u := p.σ - s * T) (by linarith) (by linarith) p.θ
      have hσ2 := clampPt_σ hM (u := s' * T - p.σ) (by linarith) (by linarith) q.θ
      rcases h with h | h | h
      · rw [SphHemiConePoint.dist_of_σ_eq_zero (by rw [hσ1]; linarith), hσ2]; ring_nf
        rw [hTdef] at h1 ⊢; nlinarith
      · exfalso; linarith
      · rw [SphHemiConePoint.dist_of_pi_le (p := clampPt hM (p.σ - s * T) p.θ)
          (q := clampPt hM (s' * T - p.σ) q.θ) h, hσ1, hσ2]; ring
    · simp only [P, if_neg h1, if_neg h2]
      push Not at h1 h2
      rw [SphHemiConePoint.dist_same_dir (p := clampPt hM (s * T - p.σ) q.θ)
        (q := clampPt hM (s' * T - p.σ) q.θ) rfl, clampPt_σ hM (by linarith) (by linarith),
        clampPt_σ hM (by linarith) (by linarith), abs_of_nonpos (by linarith)]
      ring
  refine ⟨fun s => mk (P s), ?_, ?_, fun s hs s' hs' => ?_⟩
  · simp only [P, zero_mul, if_pos p.σ_nonneg, sub_zero, clampPt_self hM p hpM]
  · simp only [P, one_mul]
    split_ifs with h1
    · exact mk_eq_mk_of_σ_eq_zero (clampPt_σ hM (by linarith [q.σ_nonneg]) (by linarith) _ |>.trans
        (by linarith [q.σ_nonneg])) (by linarith [q.σ_nonneg])
    · push Not at h1
      rw [show T - p.σ = q.σ by rw [hTdef]; ring, clampPt_self hM q hqM]
  · rw [dist_mk, hpq]
    rcases le_total s s' with hss | hss
    · rw [key s hs s' hs' hss, abs_of_nonpos (by linarith)]; ring
    · rw [dist_comm, key s' hs' s hs hss, abs_of_nonneg (by linarith)]


/-- **The great-circle geodesic**: two points off the apex whose directions are less than `π`
apart span a spherical sector (a lune of the unit sphere), and the geodesic is the great-circle
arc between them, `w(s) = (sin((1 − s)D) u + sin(sD) v) / sin D` (`GX.slerp_identity`), read back
in polar coordinates through `arctan` (the arc stays in the sector, `GX.abs_arctan_seg_le`). -/
theorem exists_geodesic_arc [hα : Fact (0 < α)] (p q : SphHemiConePoint α) (hp : 0 < p.σ)
    (hq : 0 < q.σ) (h : ‖p.θ - q.θ‖ < π) :
    ∃ g : ℝ → SphHemiCone α, g 0 = mk p ∧ g 1 = mk q ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ s' ∈ Icc (0 : ℝ) 1, dist (g s) (g s') = |s - s'| * dist (mk p) (mk q) := by
  set D := dist (mk p) (mk q) with hDdef
  rcases (dist_nonneg : 0 ≤ D).eq_or_lt with hD0 | hD0
  · refine ⟨fun _ => mk p, rfl, mk_eq_mk_iff.2 ?_, fun s _ s' _ => ?_⟩
    · rw [← dist_mk, ← hDdef, hD0]
    · show dist (mk p) (mk p) = _
      rw [dist_self, hDdef, ← hD0, mul_zero]
  have hDπ : D < π :=
    (SphHemiConePoint.dist_le_add p q).trans_lt (by linarith [p.σ_lt, q.σ_lt])
  have hS : 0 < sin D := sin_pos_of_pos_of_lt_pi hD0 hDπ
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
  have hDK : cos D = cos p.σ * cos q.σ + sin p.σ * sin q.σ * cos (2 * c) := by
    rw [hDdef, dist_mk, SphHemiConePoint.dist_def, angDist, min_eq_left h.le, ← hτn, sphLaw_abs,
      cos_sphLaw, hcdef]
    ring_nf
  have hsp : 0 < sin p.σ := sin_pos_of_pos_of_lt_pi hp (by linarith [p.σ_lt, pi_pos])
  have hsq : 0 < sin q.σ := sin_pos_of_pos_of_lt_pi hq (by linarith [q.σ_lt, pi_pos])
  have hcp := p.cos_σ_pos
  have hcq := q.cos_σ_pos
  set a : ℝ → ℝ := fun s => sin (D - s * D) / sin D with ha
  set b : ℝ → ℝ := fun s => sin (s * D) / sin D with hb
  set X : ℝ → ℝ := fun s => a s * cos p.σ + b s * cos q.σ with hX
  set L : ℝ → ℝ := fun s => a s * sin p.σ + b s * sin q.σ with hL
  set A : ℝ → ℝ := fun s => L s * cos c with hA
  set B : ℝ → ℝ := fun s => (b s * sin q.σ - a s * sin p.σ) * sin c with hB
  set ψ : ℝ → ℝ := fun s => arctan (B s / A s) with hψ
  have hab : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ a s ∧ 0 ≤ b s ∧ 0 < a s + b s := by
    intro s hs
    have h1 : 0 ≤ s * D := mul_nonneg hs.1 hD0.le
    have h2 : s * D ≤ D := by nlinarith [hs.2]
    refine ⟨div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hS.le,
      div_nonneg (sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)) hS.le, ?_⟩
    simp only [ha, hb]
    rw [← add_div]
    refine div_pos ?_ hS
    rcases le_or_gt s (1 / 2) with h3 | h3
    · have : 0 < sin (D - s * D) := sin_pos_of_pos_of_lt_pi (by nlinarith) (by linarith)
      linarith [sin_nonneg_of_nonneg_of_le_pi h1 (by linarith : s * D ≤ π)]
    · have : 0 < sin (s * D) := sin_pos_of_pos_of_lt_pi (by nlinarith) (by linarith)
      linarith [sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ D - s * D)
        (by linarith : D - s * D ≤ π)]
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v : ℝ, 0 < u → 0 < v → 0 < a s * u + b s * v := by
    intro s hs u v hu hv
    obtain ⟨h1, h2, h3⟩ := hab s hs
    rcases h1.eq_or_lt with h4 | h4
    · rw [← h4]; nlinarith [mul_pos (by linarith : 0 < b s) hv]
    · nlinarith [mul_pos h4 hu, mul_nonneg h2 hv.le]
  have hXpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < X s := fun s hs => hpos s hs _ _ hcp hcq
  have hLpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < L s := fun s hs => hpos s hs _ _ hsp hsq
  have hApos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < A s := fun s hs => mul_pos (hLpos s hs) hcos
  have hinner : ∀ s s' : ℝ, X s * X s' + A s * A s' + B s * B s' = cos ((s - s') * D) := by
    intro s s'
    have e1 := sph_components (a s) (b s) (a s') (b s') p.σ q.σ c
    have e2 := slerp_identity hS.ne' (s * D) (s' * D)
    rw [← hDK] at e1
    rw [show (s - s') * D = s * D - s' * D by ring, ← e2]
    simp only [hX, hA, hL, hB, ha, hb] at e1 ⊢
    linear_combination e1
  have hnorm : ∀ s, X s ^ 2 + A s ^ 2 + B s ^ 2 = 1 := by
    intro s; have := hinner s s; rw [sub_self, zero_mul, cos_zero] at this; linarith
  have hψc : ∀ s ∈ Icc (0 : ℝ) 1, |ψ s| ≤ |c| := by
    intro s hs
    have hLs := hLpos s hs
    obtain ⟨h1, h2, -⟩ := hab s hs
    set t := b s * sin q.σ / L s with ht
    have hsA : GX.segA (L s) (L s) c t = A s := by simp [GX.segA, hA]
    have hsB : GX.segB (L s) (L s) c t = B s := by
      have hLne : a s * sin p.σ + b s * sin q.σ ≠ 0 := hLs.ne'
      simp only [GX.segB, hB, ht, hL]
      field_simp
      ring
    have hb' : b s * sin q.σ ≤ L s := by
      simp only [hL]; nlinarith [mul_nonneg h1 hsp.le]
    have := GX.abs_arctan_seg_le hLs hLs hc
      ⟨div_nonneg (mul_nonneg h2 hsq.le) hLs.le, (div_le_one hLs).2 hb'⟩
    rwa [hsA, hsB] at this
  have hXle : ∀ s, -1 ≤ X s ∧ X s ≤ 1 := by
    intro s
    have h1 := hnorm s
    have h2 : X s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (A s), sq_nonneg (B s)]
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have hsinX : ∀ s, sin (arccos (X s)) = √(A s ^ 2 + B s ^ 2) := by
    intro s; rw [sin_arccos]; congr 1; linarith [hnorm s]
  have hAc : ∀ u ∈ Icc (0 : ℝ) 1, √(A u ^ 2 + B u ^ 2) * cos (ψ u) = A u := fun u hu =>
    GX.sqrt_mul_cos_arctan (hApos u hu)
  have hAs : ∀ u ∈ Icc (0 : ℝ) 1, √(A u ^ 2 + B u ^ 2) * sin (ψ u) = B u := fun u hu =>
    GX.sqrt_mul_sin_arctan (hApos u hu)
  clear_value ψ
  let P : ℝ → SphHemiConePoint α := fun s =>
    if hXs : 0 < X s then
      ⟨arccos (X s), p.θ + ((c + ψ s : ℝ) : AddCircle α), arccos_nonneg _,
        arccos_lt_pi_div_two.2 hXs⟩
    else p
  have hPσ : ∀ s ∈ Icc (0 : ℝ) 1, (P s).σ = arccos (X s) := fun s hs => by
    simp only [P, dif_pos (hXpos s hs)]
  have hPθ : ∀ s ∈ Icc (0 : ℝ) 1, (P s).θ = p.θ + ((c + ψ s : ℝ) : AddCircle α) := fun s hs => by
    simp only [P, dif_pos (hXpos s hs)]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ha0 : a 0 = 1 := by simp only [ha, zero_mul, sub_zero]; exact div_self hS.ne'
  have hb0 : b 0 = 0 := by simp [hb]
  have ha1 : a 1 = 0 := by simp [ha]
  have hb1 : b 1 = 1 := by simp only [hb, one_mul]; exact div_self hS.ne'
  refine ⟨fun s => mk (P s), ?_, ?_, fun s hs s' hs' => ?_⟩
  · have hψ0 : ψ 0 = -c := by
      rw [hψ]
      refine arctan_eq_of_tan_eq ?_ ⟨by linarith [le_abs_self c], by linarith [neg_abs_le c]⟩
      simp only [hB, hA, hL, ha0, hb0, tan_eq_sin_div_cos, sin_neg, cos_neg]
      field_simp
      ring
    refine congrArg mk ?_
    ext
    · rw [hPσ 0 h0]
      simp only [hX, ha0, hb0, one_mul, zero_mul, add_zero]
      exact arccos_cos p.σ_nonneg (by linarith [p.σ_lt, pi_pos])
    · rw [hPθ 0 h0, hψ0, add_neg_cancel, AddCircle.coe_zero, add_zero]
  · have hψ1 : ψ 1 = c := by
      rw [hψ]
      refine arctan_eq_of_tan_eq ?_ ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩
      simp only [hB, hA, hL, ha1, hb1, tan_eq_sin_div_cos]
      field_simp
      ring
    refine congrArg mk ?_
    ext
    · rw [hPσ 1 h1]
      simp only [hX, ha1, hb1, one_mul, zero_mul, zero_add]
      exact arccos_cos q.σ_nonneg (by linarith [q.σ_lt, pi_pos])
    · rw [hPθ 1 h1, hψ1, show c + c = τ by rw [hcdef]; ring, hτ, add_sub_cancel]
  · show dist (mk (P s)) (mk (P s')) = _
    have hd : |ψ s - ψ s'| ≤ |τ| := by
      have := abs_sub (ψ s) (ψ s')
      have h2 : |τ| = 2 * |c| := by rw [hcdef, abs_div, abs_two]; ring
      linarith [hψc s hs, hψc s' hs']
    have hang : angDist (P s).θ (P s').θ = |ψ s - ψ s'| := by
      rw [angDist, hPθ s hs, hPθ s' hs', add_sub_add_left_eq_sub, ← AddCircle.coe_sub,
        show c + ψ s - (c + ψ s') = ψ s - ψ s' by ring,
        (AddCircle.norm_coe_eq_abs_iff α hα.out.ne').2 (by rw [abs_of_pos hα.out]; linarith)]
      exact min_eq_left (by linarith)
    have harg : cos (arccos (X s)) * cos (arccos (X s')) +
        sin (arccos (X s)) * sin (arccos (X s')) * cos (ψ s - ψ s') = cos ((s - s') * D) := by
      rw [cos_arccos (hXle s).1 (hXle s).2, cos_arccos (hXle s').1 (hXle s').2, hsinX, hsinX,
        cos_sub]
      linear_combination hinner s s' + (√(A s' ^ 2 + B s' ^ 2) * cos (ψ s')) * hAc s hs +
        A s * hAc s' hs' + (√(A s' ^ 2 + B s' ^ 2) * sin (ψ s')) * hAs s hs + B s * hAs s' hs'
    have hsD : |s - s'| * D ≤ π := by
      have : |s - s'| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
      calc |s - s'| * D ≤ 1 * D := mul_le_mul_of_nonneg_right this hD0.le
        _ ≤ π := by rw [one_mul]; exact hDπ.le
    rw [dist_mk, SphHemiConePoint.dist_def, hang, sphLaw_abs, hPσ s hs, hPσ s' hs', sphLaw, harg,
      arccos_cos_abs (by rw [abs_mul, abs_of_pos hD0]; exact hsD), abs_mul, abs_of_pos hD0]

/-- **`H_α` is geodesic** (a `Causal.GeodesicSpace`): through the apex when the directions are at
least `π` apart (or one end is the apex), along the great-circle arc of the sector they span
otherwise. -/
instance instGeodesicSpace [Fact (0 < α)] : Causal.GeodesicSpace (SphHemiCone α) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨q, rfl⟩ := mk_surjective y
  by_cases h : p.σ = 0 ∨ q.σ = 0 ∨ π ≤ ‖p.θ - q.θ‖
  · exact exists_geodesic_through_apex p q h
  · push Not at h
    exact exists_geodesic_arc p q (lt_of_le_of_ne p.σ_nonneg (Ne.symm h.1))
      (lt_of_le_of_ne q.σ_nonneg (Ne.symm h.2.1)) h.2.2

/-! ## 5. The slice `t = 0` of the static domain -/

/-- **The slice `t = 0` is a Cauchy surface of `{|t| < π/2 − d(apex, x)}`** for
`Causal.staticCausality H_α` (`GX.isCauchySurfaceOn_staticDomain_self`). -/
theorem isCauchySurfaceOn_staticDomain_timeBound [Fact (0 < α)] :
    (Causal.staticCausality (SphHemiCone α)).IsCauchySurfaceOn
      (staticDomain _ _ lipschitzWith_timeBound.continuous lipschitzWith_timeBound.continuous)
      {p | p.1 = 0} :=
  isCauchySurfaceOn_staticDomain_self lipschitzWith_timeBound
    fun _ hc => isComplete_superlevel_timeBound hc

/-- **Instance (`α = π < 2π`)**: the slice `t = 0` is a Cauchy surface of the static domain over
`H_π`. -/
theorem isCauchySurfaceOn_staticDomain_timeBound_pi :
    haveI : Fact (0 < π) := ⟨pi_pos⟩
    (Causal.staticCausality (SphHemiCone π)).IsCauchySurfaceOn
      (staticDomain _ _ lipschitzWith_timeBound.continuous lipschitzWith_timeBound.continuous)
      {p | p.1 = 0} :=
  haveI : Fact (0 < π) := ⟨pi_pos⟩
  isCauchySurfaceOn_staticDomain_timeBound

/-- **Instance (`α = 3π > 2π`)**: the slice `t = 0` is a Cauchy surface of the static domain
over `H_{3π}`. -/
theorem isCauchySurfaceOn_staticDomain_timeBound_three_pi :
    haveI : Fact (0 < 3 * π) := ⟨by positivity⟩
    (Causal.staticCausality (SphHemiCone (3 * π))).IsCauchySurfaceOn
      (staticDomain _ _ lipschitzWith_timeBound.continuous lipschitzWith_timeBound.continuous)
      {p | p.1 = 0} :=
  haveI : Fact (0 < 3 * π) := ⟨by positivity⟩
  isCauchySurfaceOn_staticDomain_timeBound

/-- The static domain is not empty: it contains `(0, apex)`, every `α`. -/
theorem apex_mem_staticDomain :
    ((0 : ℝ), (apex : SphHemiCone α)) ∈
      staticDomain _ _ lipschitzWith_timeBound.continuous lipschitzWith_timeBound.continuous := by
  rw [mem_staticDomain_self_iff, abs_zero, show rad (apex : SphHemiCone α) = 0 from
    rad_eq_zero.2 rfl, sub_zero]
  exact half_pos pi_pos

end SphHemiCone

/-! ## 6. `H_{2π}` is the open hemisphere -/

instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨by positivity⟩

namespace SphHemiConePoint

/-- The gnomonic coordinate of a point of `H_{2π}`: `tan σ · e^{iθ}`, read in `ℝ²`. -/
noncomputable def gnomonic (p : SphHemiConePoint (2 * π)) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr
    (GX.Cone.toPlane ⟨tan p.σ, p.θ, tan_nonneg_of_nonneg_of_le_pi_div_two p.σ_nonneg p.σ_lt.le⟩)

theorem norm_gnomonic (p : SphHemiConePoint (2 * π)) : ‖p.gnomonic‖ = tan p.σ := by
  rw [gnomonic, LinearIsometryEquiv.norm_map, GX.Cone.toPlane, norm_mul, Circle.norm_coe,
    mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two p.σ_nonneg p.σ_lt.le)]

theorem inner_gnomonic (p q : SphHemiConePoint (2 * π)) :
    inner ℝ p.gnomonic q.gnomonic = tan p.σ * tan q.σ * cos (angDist p.θ q.θ) := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    norm_gnomonic, norm_gnomonic, ← dist_eq_norm, gnomonic, gnomonic,
    LinearIsometryEquiv.dist_map, GX.Cone.dist_toPlane, GX.ConePoint.dist_def]
  have := GX.coneE_sq (tan p.σ) (tan q.σ) (angDist p.θ q.θ)
  dsimp only
  linear_combination (-1 / 2 : ℝ) * this

theorem dist_gnomonic (p q : SphHemiConePoint (2 * π)) :
    dist (AdSHemi.of p.gnomonic) (AdSHemi.of q.gnomonic) = dist p q := by
  rw [AdSHemi.dist_eq, adsSphDist_eq_angle, angle, norm_adsConfVec, norm_adsConfVec,
    WithLp.prod_inner_apply, dist_def, sphLaw]
  congr 1
  simp only [adsConfVec, AdSCover.space_mk, WithLp.ofLp_toLp]
  rw [inner_gnomonic, adsRad, adsRad, norm_gnomonic, norm_gnomonic]
  have h1 := inv_sqrt_one_add_tan_sq p.cos_σ_pos
  have h2 := inv_sqrt_one_add_tan_sq q.cos_σ_pos
  have hp0 : 0 < √(1 + tan p.σ ^ 2) := sqrt_pos.2 (by positivity)
  have hq0 : 0 < √(1 + tan q.σ ^ 2) := sqrt_pos.2 (by positivity)
  rw [div_eq_mul_inv, mul_inv, h1, h2, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  simp only [inner, mul_one, star_one, RCLike.one_re]
  field_simp [p.cos_σ_pos.ne', q.cos_σ_pos.ne']

end SphHemiConePoint

namespace SphHemiCone

/-- The map `H_{2π} → AdSHemi 2`, `(σ, θ) ↦ tan σ · e^{iθ}` in the gnomonic coordinate. -/
noncomputable def toAdSHemi : SphHemiCone (2 * π) → AdSHemi 2 :=
  SeparationQuotient.lift (fun p => AdSHemi.of p.gnomonic) fun x y h => by
    rw [← dist_eq_zero, SphHemiConePoint.dist_gnomonic]; exact Metric.inseparable_iff.1 h

theorem toAdSHemi_mk (p : SphHemiConePoint (2 * π)) :
    toAdSHemi (mk p) = AdSHemi.of p.gnomonic := rfl

theorem isometry_toAdSHemi : Isometry toAdSHemi := by
  refine Isometry.of_dist_eq fun x y => ?_
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨q, rfl⟩ := mk_surjective y
  rw [toAdSHemi_mk, toAdSHemi_mk, SphHemiConePoint.dist_gnomonic, dist_mk]

/-- Polar coordinates of the gnomonic coordinate: `(arctan |z|, arg z)`. -/
noncomputable def ofAdSHemi (y : AdSHemi 2) : SphHemiCone (2 * π) :=
  mk ⟨arctan ‖Complex.orthonormalBasisOneI.repr.symm y.coord‖,
    (Complex.arg (Complex.orthonormalBasisOneI.repr.symm y.coord) : ℝ),
    arctan_nonneg.2 (norm_nonneg _), arctan_lt_pi_div_two _⟩

theorem toAdSHemi_ofAdSHemi (y : AdSHemi 2) : toAdSHemi (ofAdSHemi y) = y := by
  rw [ofAdSHemi, toAdSHemi_mk]
  ext1
  simp only [SphHemiConePoint.gnomonic, tan_arctan]
  have := GX.Cone.planeMap_ofPlane (Complex.orthonormalBasisOneI.repr.symm y.coord)
  rw [GX.Cone.ofPlane, GX.Cone.planeMap_mk] at this
  rw [this, LinearIsometryEquiv.apply_symm_apply]

end SphHemiCone

/-- **`H_{2π}` is the open hemisphere** `AdSHemi 2` with its round metric. -/
noncomputable def sphHemiConeTwoPiIso : SphHemiCone (2 * π) ≃ᵢ AdSHemi 2 :=
  IsometryEquiv.mk' SphHemiCone.toAdSHemi SphHemiCone.ofAdSHemi SphHemiCone.toAdSHemi_ofAdSHemi
    SphHemiCone.isometry_toAdSHemi

/-- **The apex of `H_{2π}` is the pole** of the hemisphere. -/
theorem sphHemiConeTwoPiIso_apex : sphHemiConeTwoPiIso SphHemiCone.apex = AdSHemi.of 0 := by
  show AdSHemi.of _ = AdSHemi.of 0
  congr 1
  simp [SphHemiConePoint.gnomonic, GX.Cone.toPlane]

end GX
