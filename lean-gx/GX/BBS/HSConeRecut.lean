import GX.BBS.HSRegions
import GX.BBS.EllipticAngle
import GX.BBS.HSHypExpDisc

/-!
# Re-cutting a cone point of angle `≤ 2π` of a singular HS-surface, on the hyperbolic side

Research target `T-bbs-cone-recut` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 2, step 3), one step of a
proof on paper of `bbsprop:hypdegree0` (`papers/bbs/legacy/labeled/colI_v1.tex` l.1938–1944) which is not the printed
one. **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

> For every singularity $x$ in $T$, or every light-like singularity in $C$, let $L_{x}$ be the future oriented half-leaf of $\cF_{1}$
> emerging from $x$. […] Cut along $L_{x}$: we obtain a $\dS^2$-surface $T^\ast$ admitting in its boundary two copies of $L_{x}$. […]
> we can glue the two copies of $L_{x}$ in the boundary of $T^\ast$ by an isometry fixing their common point $x$. For the
> appropriate choice of this glueing map, we obtain a new $\dS^2$-spacetime where $x$ has been replaced by a regular point: we
> call this process, well defined, \textit{regularization at $x$} (l.2074–2082)

Here `x` is a cone point on the hyperbolic side, and the surface is not cut along a curve and glued again: a compact arc `K` is
removed, and the charts are changed in a sector.

## Main declarations

* **Polar coordinates about `X`** (§ 1). `F : GX.TFrame X` a frame at `X`; `pol F (t, φ) = [cos t X̂ + sin t w]`, `X̂ = hatVec F` the
  multiple of `X` with `B(X̂, X̂) = −1` (`minkQ_hatVec`), `w = dirVec F φ` with `w ∈ X̂^⊥`, `B(w, w) = 1` (`minkB_dirVec_hatVec`,
  `minkQ_dirVec`), every such `w` being of this form (`exists_dirVec_eq`). `hgt F` is the height. For `X ∈ ℍ²_b` and
  `0 ≤ t < 3π/4`: in `ℍ²_b` iff `t < π/4`, in `∂ℍ²_b` iff `t = π/4` (`pol_mem_hypPiece_iff`, `pol_mem_bdPiece_iff`).
  `sector F I t` is the sector `S(I, t)`.
* **HS-maps**: `GX.HypExpDisc.IsHSMap A S j`, the definition shared by the targets of N65 § 2.
* **Polar coordinates at a cone point** (§ 3): `ConePolar A x F θ δ Q`; they exist at every `x` with a link `C` at `p̄` over a point
  of `ℍ²_b`, with `θ = C.coneAngle` (`exists_conePolar`), and up to height `π` at `p̄` in `𝔢(L)` (`exists_conePolar_susp`).
* **The radial lemma** (§ 4), a section of its own, used in `GX.HypFirstCone.exists_thin`. `radial`: an HS-map `j` on an open set, read on a
  connected set `W` of polar parameters of height `< δ` about `X`, that tends to `x` along **one** path of `W` whose height
  tends to `0`, is read in the link, near each point of `W`, as one `G ∈ SO₀(1,2)` with `G X = p`; it tends to `x` uniformly on
  `W`, and is injective on `W` if the angles of `W` differ by less than the cone angle. `ConePolar.radial`: with the polar
  coordinates `Q` at `x`, `j (t, φ) = Q (t, φ + c)` near every point of `W`, one `c`.
* **The theorem** (§ 9): `exists_isConeRecut`, whose conclusion is the structure `IsConeRecut`, clause by clause; and
  `exists_isConeRecut_of_ray`, the same with the limit of `j` along the geodesic of one direction only.
  `IsConeRecut.exists_isHSMap`: clause (ii) as an HS-map `j ∘ Σ_h⁻¹` for `A′` on the widened sector.
* `no_widen_of_point`: with `I` reduced to a point and `θ < 2π` there is no `h` as in (ii).
* **Instances** (§ 10): `instance_pi` (the suspension of the elliptic circle of cone angle `π`, `x = p̄`, all the hypotheses at once;
  after the re-cut `𝒮′ = {−p̄}`), `instance_radial`; `ConePolar.exists_sectorMap`: a `j` as asked exists at every cone point, on
  every sector of angle `< θ`, `≤ 2π`, and small radius.

## Hypothesis checklist

| roadmap (T-bbs-cone-recut) | here |
|---|---|
| « `A : SingularHSStructure M`, `IsSingularHSSurface M A` » | ✓ carried; no compactness, causality, positivity |
| « `x ∈ A.sing` with a link `C` at `p̄` over a point of `ℍ²_b`, `θ = C.coneAngle ≤ 2π` » | ✓ carried (`x ∈ A.sing` follows from the link) |
| « `X ∈ ℍ²_b` » | ✓ carried, with any frame `F` at `X`, which only names the directions by angles |
| « `I` a closed arc not reduced to a point in the open arc `I′` of angle `α′ < θ` » | ✓ carried: `I = [a, b]`, `a < b`; for a point see `no_widen_of_point` |
| « `0 < t₁ < t₂ < π` » | ✓ carried |
| « `j` an injective HS-map on the open set `S(I′, t₂)` » | ✓ carried |
| « tending to `x` at `X` » | ✓ `Tendsto j (𝓝[S(I′, t₂)] X) (𝓝 x)`; weakened to one direction in `exists_isConeRecut_of_ray` |

| conclusion | field of `IsConeRecut` |
|---|---|
| `K` compact, `U = M ∖ K` | `isCompact_arc`, `coe_U`; more: `mem_U`, `sector_subset`, `isClosed_sector` |
| `IsSingularHSSurface U A′` | `isSingularHSSurface` |
| `A′.sing = A.sing ∩ U ∖ {x}`, the parts | `sing_eq`, `hypPart_eq` (both signs), `dsPart_eq`, `photonPart_eq` |
| (i) | `outside` |
| `h` | `strictMono`, `h_before`, `h_after`, `h_image` |
| (ii) | `inside`; `Σ_h ∘ j⁻¹` is there a chart of `U`, onto the sector of the arc `h(I′)` |

## SCOPE (disclosed)

* **(a) What is missing from `bbsprop:hypdegree0`.** This file says nothing of a circle of photons, nor of its `ℝP¹`-structure, and
  does not produce `j`: `GX.HypFirstCone.first_cone` does, and `GX.HypFirstCone.IsFirstCone.exists_isConeRecut` applies the theorem to it; for the circle see `GX.ConeRecutCircle.IsCircleRecut.exists_surjective`. The printed proof (l.1946–2016) is not followed.
* **(b) `U` and `M`.** `A′` is a structure on the subtype `U`; every equality of sets is an equality of subsets of `U`, the sets of `M`
  being taken by their preimages. `isCompact_arc` and `isClosed_sector` are statements in `M`.
* **(c) The sense of `h`.** `h` acts on the angles of `F`: it is the identity on `]a′, a]` and adds `2π − θ` on `[b, b′[`. For the other
  sense compose the chart of `inside` with the rotation `rot F (−(2π − θ))`, an element of `SO₀(1,2)`: argued, not stated.
  Whether increasing angles are positive for the orientation of `ℍ²_b` is not stated here; on `∂ℍ²_b` they increase in `ℝP̃¹`, for both signs `b`:
  `GX.ConeRecutCircle.exists_angle`.
* **(d) `h` is a homeomorphism of `ℝ`**, the space of angles; on directions only its restriction to `I′` has a meaning. It is affine in each
  piece by construction (`exists_widen`), which `IsConeRecut` does not record.
* **(e) `θ = 2π`** is included; `h_after` is then the identity. `θ ≤ 2π` is used in `exists_widen`; that it is necessary is not claimed.
* **(f) The chart at `x`.** That `x` is regular for `A′` is in `sing_eq`, and `x ∈ A′.hypPart b` in `hypPart_eq`; its chart, which sends `x` to
  `X`, is built in `exists_recut` and not recorded in `IsConeRecut`.
* **(g)** « Regularization » (l.2074–2096) is for the de Sitter side: tachyons and light-like points. That process is not formalized here.
* **(h)** Nothing printed is refuted, and OQ-175, OQ-176, OQ-179 and OQ-187, answered since (DEC-340, DEC-388), are not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSRegions` and
`GX.BBS.EllipticAngle`, and on `GX.BBS.HSHypExpDisc` for `IsHSMap`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology
open GX.HypExpDisc (IsHSMap)

namespace GX.ConeRecut

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Polar coordinates of `HS²` about a time-like point -/

section Polar

variable {X : HS 2} (F : TFrame X)

/-- The sign of the frame: `1` if `X ∈ ℍ²₊`, `−1` if `X ∈ ℍ²₋`. -/
def sg : ℝ := F.κ / |F.κ|

theorem sg_mul_self : sg F * sg F = 1 := by
  have h : |F.κ| ≠ 0 := abs_ne_zero.2 F.hκ
  rw [sg, div_mul_div_comm, abs_mul_abs_self, div_self (mul_ne_zero F.hκ F.hκ)]

theorem sg_sq : sg F ^ 2 = 1 := by rw [sq, sg_mul_self]

theorem sg_ne : sg F ≠ 0 := fun h => by
  have := sg_mul_self F; rw [h, zero_mul] at this; exact zero_ne_one this

theorem sg_mul_κ : sg F * F.κ = |F.κ| := by
  have h : |F.κ| ≠ 0 := abs_ne_zero.2 F.hκ
  rw [sg, div_mul_eq_mul_div, ← abs_mul_abs_self, mul_div_assoc, div_self h, mul_one]

/-- The direction of angle `φ` at `X`: a unit space-like vector orthogonal to `X`. -/
def dirVec (φ : ℝ) : 𝕄 :=
  ((F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 0 (Real.cos φ) (Real.sin φ))

/-- The multiple `X̂` of `X` by a positive number with `B(X̂, X̂) = −1`. -/
def hatVec : 𝕄 := |F.κ|⁻¹ • (X : 𝕄)

/-- `cos t X̂ + sin t w`, `w` the direction of angle `φ`. -/
def polVec (t φ : ℝ) : 𝕄 := Real.cos t • hatVec F + Real.sin t • dirVec F φ

/-- **The point of height `t` and direction `φ`**: `[cos t X̂ + sin t w]`. -/
def pol (v : ℝ × ℝ) : HS 2 := rayNormalize (HS.pole 2) (polVec F v.1 v.2)

theorem co_A (y : 𝕄) : F.co (((F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) y) = y := by
  show ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((F.A : 𝕄 ≃ₗ[ℝ] 𝕄) y) = _
  rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
  rfl

theorem ta_dirVec (φ : ℝ) : F.ta (dirVec F φ) = 0 := by
  rw [TFrame.ta, dirVec, co_A]; rfl

theorem cz_dirVec (φ : ℝ) : F.cz (dirVec F φ) = (Circle.exp φ : ℂ) := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  apply Complex.ext <;>
    simp [TFrame.cz, dirVec, co_A, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem ta_hatVec : F.ta (hatVec F) = sg F := by
  rw [hatVec, F.ta_smul, F.ta_p, sg, div_eq_inv_mul]

theorem cz_hatVec : F.cz (hatVec F) = 0 := by
  rw [hatVec, F.cz_smul, F.cz_p, mul_zero]

theorem ta_polVec (t φ : ℝ) : F.ta (polVec F t φ) = sg F * Real.cos t := by
  rw [polVec, F.ta_add, F.ta_smul, F.ta_smul, ta_hatVec, ta_dirVec]; ring

theorem cz_polVec (t φ : ℝ) : F.cz (polVec F t φ) = Real.sin t * (Circle.exp φ : ℂ) := by
  rw [polVec, F.cz_add, F.cz_smul, F.cz_smul, cz_hatVec, cz_dirVec]; ring

/-- `B(X̂, X̂) = −1`. -/
theorem minkQ_hatVec : Causal.Flat.minkQ (hatVec F) = -1 := by
  rw [F.minkQ_eq, ta_hatVec, cz_hatVec, norm_zero, sg_sq]; norm_num

/-- `w ∈ X̂^⊥`. -/
theorem minkB_dirVec_hatVec (φ : ℝ) : Causal.Flat.minkB (dirVec F φ) (hatVec F) = 0 := by
  rw [F.minkB_eq, ta_hatVec, cz_hatVec, ta_dirVec]; simp

/-- `B(w, w) = 1`. -/
theorem minkQ_dirVec (φ : ℝ) : Causal.Flat.minkQ (dirVec F φ) = 1 := by
  rw [F.minkQ_eq, ta_dirVec, cz_dirVec, Circle.norm_coe]; norm_num

theorem ext_ta_cz {y z : 𝕄} (h1 : F.ta y = F.ta z) (h2 : F.cz y = F.cz z) : y = z := by
  rw [F.eq_of_co y, F.eq_of_co z]
  congr 1
  refine mink3_ext h1 ?_ ?_
  · exact congrArg Complex.re h2
  · exact congrArg Complex.im h2

/-- Every unit vector of `X̂^⊥` is the direction of some angle. -/
theorem exists_dirVec_eq {w : 𝕄} (h0 : Causal.Flat.minkB w (hatVec F) = 0)
    (h1 : Causal.Flat.minkQ w = 1) : ∃ φ : ℝ, w = dirVec F φ := by
  have ht : F.ta w = 0 := by
    rw [F.minkB_eq, ta_hatVec, cz_hatVec] at h0
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, neg_eq_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_right (sg_ne F)
  have hn : ‖F.cz w‖ = 1 := by
    rw [F.minkQ_eq, ht] at h1
    have : ‖F.cz w‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (F.cz w)]
  obtain ⟨φ, hφ⟩ := Circle.exp_surjective ⟨F.cz w, by
    show F.cz w ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, hn]⟩
  refine ⟨φ, ext_ta_cz F (by rw [ht, ta_dirVec]) ?_⟩
  rw [cz_dirVec, hφ]

/-- The squared length `ta² + ‖cz‖²`, positive on nonzero vectors. -/
def rr (y : 𝕄) : ℝ := F.ta y ^ 2 + ‖F.cz y‖ ^ 2

theorem rr_pos {y : 𝕄} (hy : y ≠ 0) : 0 < rr F y := by
  rcases (by unfold rr; positivity : 0 ≤ rr F y).lt_or_eq with h | h
  · exact h
  · exfalso
    unfold rr at h
    have h1 : F.ta y = 0 := by nlinarith [sq_nonneg (F.ta y), sq_nonneg ‖F.cz y‖]
    have h2 : ‖F.cz y‖ = 0 := by nlinarith [sq_nonneg (F.ta y), sq_nonneg ‖F.cz y‖]
    refine hy (ext_ta_cz F ?_ ?_)
    · rw [h1, show (0 : 𝕄) = (0 : ℝ) • (0 : 𝕄) by simp, F.ta_smul, zero_mul]
    · rw [norm_eq_zero.1 h2, show (0 : 𝕄) = (0 : ℝ) • (0 : 𝕄) by simp, F.cz_smul]; simp

theorem rr_polVec (t φ : ℝ) : rr F (polVec F t φ) = 1 := by
  rw [rr, ta_polVec, cz_polVec, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, sg_sq, one_mul]
  exact Real.cos_sq_add_sin_sq t

theorem polVec_ne_zero (t φ : ℝ) : polVec F t φ ≠ 0 := by
  intro h
  have h1 := rr_polVec F t φ
  rw [h, rr, show (0 : 𝕄) = (0 : ℝ) • (0 : 𝕄) by simp, F.ta_smul, F.cz_smul] at h1
  simp at h1

theorem rr_smul (c : ℝ) (y : 𝕄) : rr F (c • y) = c ^ 2 * rr F y := by
  rw [rr, rr, F.ta_smul, F.cz_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs]; ring

/-- **The height over `X`** of a vector: the `t ∈ [0, π]` with `cos t = ± ta/√(ta² + ‖cz‖²)`. -/
def hgtV (y : 𝕄) : ℝ := Real.arccos (sg F * F.ta y / Real.sqrt (rr F y))

/-- **The height over `X`** of a point of `HS²`. -/
def hgt (y : HS 2) : ℝ := hgtV F (y : 𝕄)

theorem hgtV_smul {c : ℝ} (hc : 0 < c) (y : 𝕄) : hgtV F (c • y) = hgtV F y := by
  rw [hgtV, hgtV, rr_smul, F.ta_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    mul_left_comm, mul_div_mul_left _ _ hc.ne']

theorem hgt_rayNormalize {y : 𝕄} (hy : y ≠ 0) : hgt F (rayNormalize (HS.pole 2) y) = hgtV F y := by
  rw [hgt, coe_rayNormalize _ hy, hgtV_smul F (inv_pos.2 (norm_pos_iff.2 hy))]

theorem hgt_pol {t : ℝ} (ht : t ∈ Icc 0 Real.pi) (φ : ℝ) : hgt F (pol F (t, φ)) = t := by
  rw [pol, hgt_rayNormalize F (polVec_ne_zero F _ _), hgtV, rr_polVec, ta_polVec, ← mul_assoc,
    sg_mul_self, one_mul, Real.sqrt_one, div_one, Real.arccos_cos ht.1 ht.2]

theorem hgt_mem (y : HS 2) : hgt F y ∈ Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem continuous_hgt : Continuous (hgt F) := by
  have h1 : Continuous fun y : HS 2 => F.ta (y : 𝕄) := F.continuous_ta.comp continuous_subtype_val
  have h2 : Continuous fun y : HS 2 => F.cz (y : 𝕄) := F.continuous_cz.comp continuous_subtype_val
  refine Real.continuous_arccos.comp ((continuous_const.mul h1).div
    (Real.continuous_sqrt.comp ((h1.pow 2).add (h2.norm.pow 2))) fun y => ?_)
  exact (Real.sqrt_pos.2 (rr_pos F (raySphere_ne_zero y))).ne'

/-- A vector with the components of `r • polVec F t φ`, `r > 0`, is on the ray `pol F (t, φ)`. -/
theorem eq_pol_of {y : 𝕄} {r t φ : ℝ} (hr : 0 < r) (h1 : sg F * F.ta y = r * Real.cos t)
    (h2 : F.cz y = r * (Real.sin t * (Circle.exp φ : ℂ))) :
    rayNormalize (HS.pole 2) y = pol F (t, φ) := by
  have : y = r • polVec F t φ := by
    refine ext_ta_cz F ?_ ?_
    · rw [F.ta_smul, ta_polVec, ← mul_left_comm, ← h1, ← mul_assoc, sg_mul_self, one_mul]
    · rw [F.cz_smul, cz_polVec, h2]
  rw [this, pol, rayNormalize_smul_of_pos _ (polVec_ne_zero F _ _) hr]

theorem cos_hgt (y : HS 2) :
    sg F * F.ta (y : 𝕄) = Real.sqrt (rr F (y : 𝕄)) * Real.cos (hgt F y) := by
  have hr := Real.sqrt_pos.2 (rr_pos F (raySphere_ne_zero y))
  have hsq := Real.sq_sqrt (rr_pos F (raySphere_ne_zero y)).le
  have hle : (sg F * F.ta (y : 𝕄) / Real.sqrt (rr F (y : 𝕄))) ^ 2 ≤ 1 := by
    rw [div_pow, hsq, mul_pow, sg_sq, one_mul, div_le_one (rr_pos F (raySphere_ne_zero y))]
    unfold rr; nlinarith [sq_nonneg ‖F.cz (y : 𝕄)‖]
  have h := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hle)
  rw [hgt, hgtV, Real.cos_arccos h.1 h.2, mul_div_cancel₀ _ hr.ne']

theorem sin_hgt (y : HS 2) :
    ‖F.cz (y : 𝕄)‖ = Real.sqrt (rr F (y : 𝕄)) * Real.sin (hgt F y) := by
  have hr := Real.sqrt_pos.2 (rr_pos F (raySphere_ne_zero y))
  have hsq := Real.sq_sqrt (rr_pos F (raySphere_ne_zero y)).le
  have hs : 0 ≤ Real.sin (hgt F y) := Real.sin_nonneg_of_mem_Icc (hgt_mem F y)
  have hc := cos_hgt F y
  have h1 := Real.sin_sq_add_cos_sq (hgt F y)
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.le hs)).1 ?_
  have h2 : (sg F * F.ta (y : 𝕄)) ^ 2 = F.ta (y : 𝕄) ^ 2 := by rw [mul_pow, sg_sq, one_mul]
  rw [hc] at h2
  have h3 : rr F (y : 𝕄) = F.ta (y : 𝕄) ^ 2 + ‖F.cz (y : 𝕄)‖ ^ 2 := rfl
  nlinarith

/-- **Every point is in polar coordinates**, with any angle of its direction. -/
theorem eq_pol {y : HS 2} {φ : ℝ} (h : F.cz (y : 𝕄) = ‖F.cz (y : 𝕄)‖ * (Circle.exp φ : ℂ)) :
    y = pol F (hgt F y, φ) := by
  rw [← rayNormalize_raySphere (HS.pole 2) y]
  refine eq_pol_of F (Real.sqrt_pos.2 (rr_pos F (raySphere_ne_zero y))) ?_ ?_
  · rw [rayNormalize_raySphere]; exact cos_hgt F y
  · rw [rayNormalize_raySphere]
    refine h.trans ?_
    rw [← mul_assoc]
    congr 1
    exact_mod_cast sin_hgt F y

theorem exists_arg (z : ℂ) : ∃ φ : ℝ, z = ‖z‖ * (Circle.exp φ : ℂ) :=
  ⟨Complex.arg z, by rw [Circle.coe_exp]; exact (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem exists_eq_pol (y : HS 2) : ∃ φ : ℝ, y = pol F (hgt F y, φ) := by
  obtain ⟨φ, hφ⟩ := exists_arg (F.cz (y : 𝕄))
  exact ⟨φ, eq_pol F hφ⟩

theorem pol_zero (φ : ℝ) : pol F (0, φ) = X := by
  refine Eq.trans ?_ (rayNormalize_raySphere (HS.pole 2) X)
  refine (eq_pol_of F (abs_pos.2 F.hκ) ?_ ?_).symm
  · rw [F.ta_p, Real.cos_zero, mul_one, sg_mul_κ]
  · rw [F.cz_p, Real.sin_zero]; simp

theorem hgt_eq_zero_iff {y : HS 2} : hgt F y = 0 ↔ y = X := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_eq_pol F y
    rw [hφ, h, pol_zero]
  · rintro rfl
    exact (congrArg (hgt F) (pol_zero F 0)).symm.trans (hgt_pol F ⟨le_rfl, Real.pi_pos.le⟩ 0)

theorem continuous_pol : Continuous (pol F) := by
  have h : Continuous fun v : ℝ × ℝ => polVec F v.1 v.2 := by
    have hd : Continuous fun v : ℝ × ℝ => dirVec F v.2 := by
      refine (LinearMap.continuous_of_finiteDimensional
        (((F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).comp ?_
      refine continuous_const.prodMk ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact Real.continuous_cos.comp continuous_snd
      · exact Real.continuous_sin.comp continuous_snd
    exact ((Real.continuous_cos.comp continuous_fst).smul continuous_const).add
      ((Real.continuous_sin.comp continuous_fst).smul hd)
  exact continuous_iff_continuousAt.2 fun v =>
    (continuousAt_rayNormalize _ (polVec_ne_zero F v.1 v.2)).comp
      (f := fun v : ℝ × ℝ => polVec F v.1 v.2) h.continuousAt

theorem cz_pol (v : ℝ × ℝ) : ∃ r : ℝ, 0 < r ∧ F.cz (pol F v : 𝕄) = r * (Real.sin v.1 *
    (Circle.exp v.2 : ℂ)) := by
  refine ⟨‖polVec F v.1 v.2‖⁻¹, inv_pos.2 (norm_pos_iff.2 (polVec_ne_zero F _ _)), ?_⟩
  rw [pol, coe_rayNormalize _ (polVec_ne_zero F _ _), F.cz_smul, cz_polVec]

theorem circle_exp_eq_of_mul {a b φ φ' : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a : ℂ) * (Circle.exp φ : ℂ) = b * (Circle.exp φ' : ℂ)) :
    ∃ n : ℤ, φ = φ' + n * (2 * Real.pi) := by
  have hab : a = b := by
    have := congrArg norm h
    rwa [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le] at this
  rw [hab] at h
  have h' := mul_left_cancel₀ (by exact_mod_cast hb.ne' : (b : ℂ) ≠ 0) h
  exact Circle.exp_eq_exp.1 (Circle.ext h')

theorem pol_add_int (t φ : ℝ) (n : ℤ) : pol F (t, φ + n * (2 * Real.pi)) = pol F (t, φ) := by
  simp only [pol, polVec, dirVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- **Polar coordinates are unique off `±X`**, the angle modulo `2π`. -/
theorem pol_eq_pol_iff {v v' : ℝ × ℝ} (hv : v.1 ∈ Ioo 0 Real.pi) (hv' : v'.1 ∈ Icc 0 Real.pi) :
    pol F v = pol F v' ↔ v.1 = v'.1 ∧ ∃ n : ℤ, v.2 = v'.2 + n * (2 * Real.pi) := by
  obtain ⟨t, φ⟩ := v
  obtain ⟨t', φ'⟩ := v'
  constructor
  · intro h
    have h1 : t = t' := by
      exact (hgt_pol F (Ioo_subset_Icc_self hv) φ).symm.trans ((congrArg (hgt F) h).trans
        (hgt_pol F hv' φ'))
    refine ⟨h1, ?_⟩
    have hs : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo hv
    obtain ⟨r, hr, e⟩ := cz_pol F (t, φ)
    obtain ⟨r', hr', e'⟩ := cz_pol F (t', φ')
    rw [h, e'] at e
    refine circle_exp_eq_of_mul (a := r * Real.sin t) (b := r' * Real.sin t)
      (by positivity) (by positivity) ?_
    simp only [← h1] at e
    rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, mul_assoc]; exact e.symm
  · rintro ⟨h1, n, h2⟩
    simp only at h1 h2
    rw [h1, h2, pol_add_int]

/-- A local inverse of the polar coordinates, through the angle `φ₀`. -/
def polInv (φ₀ : ℝ) (y : HS 2) : ℝ × ℝ :=
  (hgt F y, φ₀ + Complex.arg (F.cz (y : 𝕄) * (Circle.exp (-φ₀) : ℂ)))

theorem pol_polInv (φ₀ : ℝ) (y : HS 2) : pol F (polInv F φ₀ y) = y := by
  refine (eq_pol F ?_).symm
  have h := Complex.norm_mul_exp_arg_mul_I (F.cz (y : 𝕄) * (Circle.exp (-φ₀) : ℂ))
  rw [norm_mul, Circle.norm_coe, mul_one] at h
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp (Complex.arg _), mul_left_comm, h,
    mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
    Circle.coe_one, mul_one]

theorem polInv_pol {t φ : ℝ} (ht : t ∈ Ioo 0 Real.pi) : polInv F φ (pol F (t, φ)) = (t, φ) := by
  obtain ⟨r, hr, e⟩ := cz_pol F (t, φ)
  have hs : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht
  have : F.cz (pol F (t, φ) : 𝕄) * (Circle.exp (-φ) : ℂ) = ((r * Real.sin t : ℝ) : ℂ) := by
    rw [e, mul_assoc, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, Circle.coe_one, mul_one]; push_cast; ring
  rw [polInv, this, hgt_pol F (Ioo_subset_Icc_self ht), Complex.arg_ofReal_of_nonneg (by positivity),
    add_zero]

/-- The points where `polInv φ₀` is continuous: an open set. -/
def polSlit (φ₀ : ℝ) : Set (HS 2) :=
  {y | F.cz (y : 𝕄) * (Circle.exp (-φ₀) : ℂ) ∈ Complex.slitPlane}

theorem continuous_czm (φ₀ : ℝ) :
    Continuous fun y : HS 2 => F.cz (y : 𝕄) * (Circle.exp (-φ₀) : ℂ) :=
  (F.continuous_cz.comp continuous_subtype_val).mul continuous_const

theorem isOpen_polSlit (φ₀ : ℝ) : IsOpen (polSlit F φ₀) :=
  Complex.isOpen_slitPlane.preimage (continuous_czm F φ₀)

theorem continuousOn_polInv (φ₀ : ℝ) : ContinuousOn (polInv F φ₀) (polSlit F φ₀) := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  exact (continuous_hgt F).continuousAt.prodMk (continuousAt_const.add
    ((Complex.continuousAt_arg hy).comp (f := fun y : HS 2 => F.cz (y : 𝕄) * (Circle.exp (-φ₀) : ℂ))
      (continuous_czm F φ₀).continuousAt))

theorem pol_mem_polSlit {t φ : ℝ} (ht : t ∈ Ioo 0 Real.pi) : pol F (t, φ) ∈ polSlit F φ := by
  obtain ⟨r, hr, e⟩ := cz_pol F (t, φ)
  have hs : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht
  have : F.cz (pol F (t, φ) : 𝕄) * (Circle.exp (-φ) : ℂ) = ((r * Real.sin t : ℝ) : ℂ) := by
    rw [e, mul_assoc, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, Circle.coe_one, mul_one]; push_cast; ring
  show _ ∈ Complex.slitPlane
  rw [this]
  exact Complex.ofReal_mem_slitPlane.2 (by positivity)

/-- **The polar coordinates are a local homeomorphism off `±X`.** -/
theorem map_pol_nhds {v : ℝ × ℝ} (hv : v.1 ∈ Ioo 0 Real.pi) : map (pol F) (𝓝 v) = 𝓝 (pol F v) := by
  refine le_antisymm (continuous_pol F).continuousAt ?_
  obtain ⟨t, φ⟩ := v
  have h : Tendsto (polInv F φ) (𝓝 (pol F (t, φ))) (𝓝 (t, φ)) := by
    have := (continuousOn_polInv F φ).continuousAt ((isOpen_polSlit F φ).mem_nhds
      (pol_mem_polSlit F hv))
    rw [ContinuousAt, polInv_pol F hv] at this
    exact this
  calc 𝓝 (pol F (t, φ)) = map (pol F) (map (polInv F φ) (𝓝 (pol F (t, φ)))) := by
        rw [Filter.map_map]
        conv_lhs => rw [← Filter.map_id (f := 𝓝 (pol F (t, φ)))]
        congr 1
        funext y; exact (pol_polInv F φ y).symm
    _ ≤ _ := map_mono h

/-- **A continuous nonnegative function on a compact space with one zero** measures the
neighbourhoods of that zero. -/
theorem exists_lt_subset {K : Type*} [TopologicalSpace K] [CompactSpace K] {f : K → ℝ}
    (hf : Continuous f) (h0 : ∀ y, 0 ≤ f y) {x : K} (hx : ∀ y, f y = 0 → y = x) {N : Set K}
    (hN : N ∈ 𝓝 x) : ∃ ε : ℝ, 0 < ε ∧ ∀ y, f y < ε → y ∈ N := by
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 hN
  rcases (Oᶜ).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun y _ => hON (by rw [compl_empty_iff.1 he]; trivial)⟩
  · obtain ⟨m, hm, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn hne hf.continuousOn
    have hpos : 0 < f m := lt_of_le_of_ne (h0 m) fun h => hm (by rw [hx m h.symm]; exact hxO)
    refine ⟨f m, hpos, fun y hy => hON (by_contra fun hyO => ?_)⟩
    exact absurd (hmin hyO) (not_le.2 hy)

theorem exists_hgt_lt_subset {N : Set (HS 2)} (hN : N ∈ 𝓝 X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, hgt F y < ε → y ∈ N :=
  exists_lt_subset (continuous_hgt F) (fun y => (hgt_mem F y).1)
    (fun _ h => (hgt_eq_zero_iff F).1 h) hN

/-- **Two frames of the same sign** differ by one element of `SO₀(1,2)`. -/
theorem smul_pol {X' : HS 2} (F' : TFrame X') (h : sg F' = sg F) (v : ℝ × ℝ) :
    (F'.A * F.A⁻¹) • pol F v = pol F' v := by
  rw [pol, smul_rayNormalize _ (polVec_ne_zero F _ _), pol]
  congr 1
  have key : ∀ y, F'.co ((((F'.A * F.A⁻¹ : Causal.Flat.lorentz 2)) : 𝕄 ≃ₗ[ℝ] 𝕄) y) = F.co y :=
    fun y => co_A F' _
  refine ext_ta_cz F' ?_ ?_
  · rw [ta_polVec, h, ← ta_polVec F _ v.2, TFrame.ta, key]; rfl
  · rw [cz_polVec, ← cz_polVec F]; simp only [TFrame.cz, key]

/-- **`Γ_X` acts by rotations in polar coordinates.** -/
theorem exists_smul_pol_eq (g : GammaP X) : ∃ c : ℝ, ∀ t φ : ℝ,
    (g : Causal.Flat.lorentz 2) • pol F (t, φ) = pol F (t, φ + c) := by
  obtain ⟨u, hu, hrot⟩ := F.exists_rot g
  obtain ⟨c, hc⟩ := exists_arg u
  rw [hu, Complex.ofReal_one, one_mul] at hc
  refine ⟨c, fun t φ => ?_⟩
  rw [pol, smul_rayNormalize _ (polVec_ne_zero F _ _), pol]
  congr 1
  refine ext_ta_cz F ?_ ?_
  · rw [(hrot _).1, ta_polVec, ta_polVec]
  · rw [(hrot _).2, cz_polVec, cz_polVec, Circle.exp_add, Circle.coe_mul, ← hc]; ring

/-- **The rotation of angle `c` about `X`**, an element of `SO₀(1,2)`. -/
def rot (c : ℝ) : Causal.Flat.lorentz 2 := (F.gammaRot (Circle.exp c) : GammaP X)

theorem rot_smul_pol (c t φ : ℝ) : rot F c • pol F (t, φ) = pol F (t, φ + c) := by
  rw [pol, rot, smul_rayNormalize _ (polVec_ne_zero F _ _), pol]
  congr 1
  refine ext_ta_cz F ?_ ?_
  · rw [F.ta_gammaRot, ta_polVec, ta_polVec]
  · rw [F.cz_gammaRot, cz_polVec, cz_polVec, Circle.exp_add, Circle.coe_mul]; ring

theorem rot_smul_self (c : ℝ) : rot F c • X = X := by
  have := rot_smul_pol F c 0 0
  rwa [pol_zero, pol_zero] at this

/-- **The five pieces of `HS²` are unions of circles of constant height about `X`.** -/
theorem region_pol (t φ φ' : ℝ) : HS.region (pol F (t, φ)) = HS.region (pol F (t, φ')) := by
  have := rot_smul_pol F (φ' - φ) t φ
  rw [add_sub_cancel] at this
  rw [← this, HS.region_smul]

include F in
/-- An element of `SO₀(1,2)` that fixes the ray `X` fixes the vector `X`, for a time-like `X`. -/
theorem coe_smul_eq {g : Causal.Flat.lorentz 2} (h : g • X = X) :
    ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (X : 𝕄) = X := by
  obtain ⟨c, hc, h⟩ := linRaySmul_eq_iff.1 h
  have h1 := Causal.Flat.lorentz.minkQ_apply g.2 (X : 𝕄)
  have h2 : Causal.Flat.minkQ (X : 𝕄) = -F.κ ^ 2 := by
    rw [F.minkQ_eq, F.ta_p, F.cz_p]; simp
  have h' : ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (X : 𝕄) = c • (X : 𝕄) := h
  have h3 : Causal.Flat.minkQ (c • (X : 𝕄)) = c ^ 2 * Causal.Flat.minkQ (X : 𝕄) := by
    simp only [F.minkQ_eq, F.ta_smul, F.cz_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  have h4 : Causal.Flat.minkQ (c • (X : 𝕄)) = Causal.Flat.minkQ (X : 𝕄) := by rw [← h']; exact h1
  rw [h3, h2] at h4
  have hκ : 0 < F.κ ^ 2 := by have := F.hκ; positivity
  have h5 : c ^ 2 = 1 := mul_right_cancel₀ hκ.ne' (by linarith : c ^ 2 * F.κ ^ 2 = 1 * F.κ ^ 2)
  have : c = 1 := by nlinarith
  rw [h', this, one_smul]

/-- Two elements of `SO₀(1,2)` that agree on polar points near one of them are equal. -/
theorem lorentz_eq_of_pol {g g' : Causal.Flat.lorentz 2} {v : ℝ × ℝ} (hv : v.1 ∈ Ioo 0 Real.pi)
    (h : ∀ᶠ w in 𝓝 v, g • pol F w = g' • pol F w) : g = g' := by
  have h' : ∀ᶠ y in 𝓝 (pol F v), g • y = g' • y := by
    rw [← map_pol_nhds F hv]; exact h
  obtain ⟨U, hU, hUo, hvU⟩ := eventually_nhds_iff.1 h'
  exact hs_eq_of_eqOn hUo ⟨_, hvU⟩ fun y hy => hU y hy

/-- The sign of a frame at a point of `ℍ²_b`. -/
theorem sg_eq {b : Bool} (hX : X ∈ HS.piece 2 (hypPiece b)) : sg F = if b then 1 else -1 := by
  have hA : Causal.Flat.IsFutureTimelike
      (((F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Causal.Flat.timeUnit 2)) := by
    rw [Causal.Flat.lorentz.isFutureTimelike_apply_iff F.A.2]
    refine ⟨by simp [Causal.Flat.timeUnit], ?_⟩
    rw [minkQ_two]; simp [Causal.Flat.timeUnit]
  have h1 := hA.1
  have h2 := congrArg Prod.fst F.hp
  simp only [Prod.smul_fst, smul_eq_mul] at h2
  cases b
  · have hX' : Causal.Flat.IsFutureTimelike (-(X : 𝕄)) := hX
    have h3 : (X : 𝕄).1 < 0 := by have := hX'.1; simpa using this
    have hκ : F.κ < 0 := by
      rw [h2] at h3; by_contra h; push Not at h; nlinarith
    rw [sg, abs_of_neg hκ, div_neg, div_self hκ.ne]; simp
  · have hX' : Causal.Flat.IsFutureTimelike (X : 𝕄) := hX
    have h3 : 0 < (X : 𝕄).1 := hX'.1
    have hκ : 0 < F.κ := by
      rw [h2] at h3; by_contra h; push Not at h; nlinarith
    rw [sg, abs_of_pos hκ, div_self hκ.ne']; simp

/-- `minkQ (cos t X̂ + sin t w) = −cos 2t`, whatever the direction `w`. -/
theorem minkQ_polVec (t φ : ℝ) : Causal.Flat.minkQ (polVec F t φ) = -Real.cos (2 * t) := by
  rw [F.minkQ_eq, ta_polVec, cz_polVec, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, sg_sq, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem minkQ_pol (t φ : ℝ) :
    ∃ k : ℝ, 0 < k ∧ Causal.Flat.minkQ (pol F (t, φ) : 𝕄) = -(k * Real.cos (2 * t)) := by
  have hk := inv_pos.2 (norm_pos_iff.2 (polVec_ne_zero F t φ))
  refine ⟨(‖polVec F t φ‖⁻¹) ^ 2, by positivity, ?_⟩
  have h : ∀ (c : ℝ) (y : 𝕄), Causal.Flat.minkQ (c • y) = c ^ 2 * Causal.Flat.minkQ y := fun c y => by
    simp only [F.minkQ_eq, F.ta_smul, F.cz_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  rw [pol, coe_rayNormalize _ (polVec_ne_zero F _ _), h, minkQ_polVec]; ring

/-- **`ℍ²_b` is the set of heights `< π/4` over `X ∈ ℍ²_b`**, among the heights `< 3π/4`. -/
theorem pol_mem_hypPiece_iff {b : Bool} (hX : X ∈ HS.piece 2 (hypPiece b)) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < 3 * Real.pi / 4) (φ : ℝ) :
    pol F (t, φ) ∈ HS.piece 2 (hypPiece b) ↔ t < Real.pi / 4 := by
  obtain ⟨k, hk, hQ⟩ := minkQ_pol F t φ
  constructor
  · intro h
    have h2 := minkQ_lt_zero_of_mem_hypPiece h
    by_contra hc
    push Not at hc
    have : Real.cos (2 * t) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    nlinarith
  · intro h
    -- the segment from `X` stays in the open and closed set `ℍ²_b` of the time-like rays
    set c : ℝ → HS 2 := fun s => pol F (s, φ)
    have hc : Continuous c := (continuous_pol F).comp (continuous_id.prodMk continuous_const)
    have hneg : ∀ s ∈ Icc 0 t, Causal.Flat.minkQ (c s : 𝕄) < 0 := fun s hs => by
      obtain ⟨k, hk, hQ⟩ := minkQ_pol F s φ
      have : 0 < Real.cos (2 * s) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
      show Causal.Flat.minkQ (pol F (s, φ) : 𝕄) < 0
      rw [hQ]; nlinarith
    have hsub : c '' Icc 0 t ⊆ HS.piece 2 (hypPiece b) := by
      refine (isPreconnected_Icc.image c hc.continuousOn).subset_left_of_subset_union
        (v := HS.piece 2 (hypPiece !b)) (isOpen_piece_hypPiece b) (isOpen_piece_hypPiece !b) ?_ ?_
        ⟨X, ⟨0, ⟨le_rfl, h0⟩, pol_zero F φ⟩, hX⟩
      · exact HS.pairwise_disjoint_piece (by cases b <;> decide)
      · rintro _ ⟨s, hs, rfl⟩
        have hq := hneg s hs
        have hne := HS.fst_ne_zero_of_minkQ_nonpos (c s) hq.le
        have hp : c s ∈ HS.piece 2 .hypPlus ∨ c s ∈ HS.piece 2 .hypMinus := by
          rcases lt_or_gt_of_ne hne with h | h
          · refine Or.inr ⟨by simpa using h, ?_⟩
            rw [minkQ_two] at hq ⊢; simpa using hq
          · exact Or.inl ⟨h, hq⟩
        cases b
        · exact hp.symm
        · exact hp
    exact hsub ⟨t, ⟨h0, le_rfl⟩, rfl⟩

/-- **`∂ℍ²_b` is the height `π/4` over `X ∈ ℍ²_b`**, among the heights `< 3π/4`. -/
theorem pol_mem_bdPiece_iff {b : Bool} (hX : X ∈ HS.piece 2 (hypPiece b)) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < 3 * Real.pi / 4) (φ : ℝ) :
    pol F (t, φ) ∈ HS.piece 2 (bdPiece b) ↔ t = Real.pi / 4 := by
  obtain ⟨k, hk, hQ⟩ := minkQ_pol F t φ
  constructor
  · intro h
    have h2 : Causal.Flat.minkQ (pol F (t, φ) : 𝕄) = 0 := by cases b <;> exact h.1
    rw [hQ, neg_eq_zero, mul_eq_zero] at h2
    have h3 := h2.resolve_left hk.ne'
    have h4 : Real.cos (2 * t) = Real.cos (Real.pi / 2) := by rw [h3, Real.cos_pi_div_two]
    by_contra hne
    rcases lt_or_gt_of_ne hne with h5 | h5
    · have : 0 < Real.cos (2 * t) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], by linarith⟩
      linarith
    · have : Real.cos (2 * t) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      linarith
  · rintro rfl
    have hcl : pol F (Real.pi / 4, φ) ∈ closure (HS.piece 2 (hypPiece b)) := by
      have hc : Continuous fun s : ℝ => pol F (s, φ) :=
        (continuous_pol F).comp (continuous_id.prodMk continuous_const)
      refine mem_closure_of_tendsto (hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (Real.pi / 4)))) ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 4 by positivity)] with s hs
      exact (pol_mem_hypPiece_iff F hX hs.1.le (by linarith [hs.2]) φ).2 hs.2
    rw [HypExpDisc.closure_hyp] at hcl
    rcases hcl with h | h
    · exact absurd ((pol_mem_hypPiece_iff F hX (by positivity) (by linarith [Real.pi_pos]) φ).1 h)
        (lt_irrefl _)
    · exact h

end Polar

/-! ## 2. HS-maps, and parametrisations read in polar coordinates -/

section Reads

variable {M : Type*} [TopologicalSpace M]

variable {X : HS 2}

/-- `J : ℝ × ℝ → M` **reads polar coordinates at `v`**: it is continuous at `v`, `J v` is regular, and
the charts of `A` read `J` near `v` as an element of `SO₀(1,2)` times the polar coordinates `pol F`. -/
structure Reads (A : SingularHSStructure M) (F : TFrame X) (J : ℝ × ℝ → M) (v : ℝ × ℝ) : Prop where
  cont : ContinuousAt J v
  reg : J v ∉ A.sing
  read : ∀ e ∈ A.atlas, J v ∈ e.source →
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ w in 𝓝 v, e (J w) = g • pol F w

variable {A : SingularHSStructure M} {F : TFrame X}

/-- Polar coordinates of constant angle shift. -/
theorem Reads.shift {J : ℝ × ℝ → M} {v : ℝ × ℝ} {c : ℝ} (h : Reads A F J (v.1, v.2 + c)) :
    Reads A F (fun w => J (w.1, w.2 + c)) v := by
  have hc : ContinuousAt (fun w : ℝ × ℝ => (w.1, w.2 + c)) v :=
    (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousAt
  refine ⟨h.cont.comp (f := fun w : ℝ × ℝ => (w.1, w.2 + c)) hc, h.reg, fun e he hv => ?_⟩
  obtain ⟨g, hg⟩ := h.read e he hv
  refine ⟨g * rot F c, ?_⟩
  filter_upwards [hc.eventually hg] with w hw
  rw [hw, mul_smul, ← rot_smul_pol]

/-- The reading does not depend on the frame, up to its sign. -/
theorem Reads.frame {X' : HS 2} {F' : TFrame X'} (hs : sg F' = sg F) {J : ℝ × ℝ → M} {v : ℝ × ℝ}
    (h : Reads A F J v) : Reads A F' J v := by
  refine ⟨h.cont, h.reg, fun e he hv => ?_⟩
  obtain ⟨g, hg⟩ := h.read e he hv
  refine ⟨g * (F'.A * F.A⁻¹)⁻¹, ?_⟩
  filter_upwards [hg] with w hw
  rw [hw, mul_smul, ← smul_pol F F' hs, inv_smul_smul]

/-- A map that reads polar coordinates is a local homeomorphism. -/
theorem Reads.map_nhds {J : ℝ × ℝ → M} {v : ℝ × ℝ} (hv : v.1 ∈ Ioo 0 Real.pi)
    (h : Reads A F J v) : map J (𝓝 v) = 𝓝 (J v) := by
  obtain ⟨e, he, hve⟩ := A.exists_chart h.reg
  obtain ⟨g, hg⟩ := h.read e he hve
  have h1 : J =ᶠ[𝓝 v] fun w => e.symm (g • pol F w) := by
    filter_upwards [hg, h.cont.preimage_mem_nhds (e.open_source.mem_nhds hve)] with w h1 h2
    rw [← h1, e.left_inv h2]
  have h2 : map (fun w => g • pol F w) (𝓝 v) = 𝓝 (g • pol F v) := by
    have := (Homeomorph.smul g).map_nhds_eq (pol F v)
    rw [← map_pol_nhds F hv, Filter.map_map] at this; exact this
  have h3 : g • pol F v = e (J v) := hg.self_of_nhds.symm
  calc map J (𝓝 v) = map (fun w => e.symm (g • pol F w)) (𝓝 v) := map_congr h1
    _ = map e.symm (map (fun w => g • pol F w) (𝓝 v)) := by rw [Filter.map_map]; rfl
    _ = map e.symm (𝓝 (e (J v))) := by rw [h2, h3]
    _ = 𝓝 (J v) := by
      rw [e.symm.map_nhds_eq (by exact e.map_source hve), e.left_inv hve]

/-- An HS-map of an open set, followed by the polar coordinates, reads polar coordinates. -/
theorem reads_of_isHSMap {j : HS 2 → M} {S : Set (HS 2)} (hj : IsHSMap A S j) (hS : IsOpen S)
    {v : ℝ × ℝ} (hv : pol F v ∈ S) : Reads A F (fun w => j (pol F w)) v := by
  refine ⟨(hj.1.continuousAt (hS.mem_nhds hv)).comp (f := pol F)
    (continuous_pol F).continuousAt, (hj.2 _ hv).1, fun e he hve => ?_⟩
  obtain ⟨G, hG⟩ := (hj.2 _ hv).2 e he hve
  rw [hS.nhdsWithin_eq hv] at hG
  exact ⟨G, (continuous_pol F).continuousAt.eventually hG⟩

/-- **Unique continuation**: two maps that read polar coordinates at the points of a connected set and
agree near one of its points agree near every one. -/
theorem eqOn_of_reads [T2Space M] {J J' : ℝ × ℝ → M} {W : Set (ℝ × ℝ)} (hWc : IsPreconnected W)
    (hW : ∀ v ∈ W, v.1 ∈ Ioo 0 Real.pi)
    (hJ : ∀ v ∈ W, Reads A F J v) (hJ' : ∀ v ∈ W, Reads A F J' v) {v₀ : ℝ × ℝ} (hv₀ : v₀ ∈ W)
    (h : J =ᶠ[𝓝 v₀] J') : ∀ v ∈ W, J =ᶠ[𝓝 v] J' := by
  set U : Set (ℝ × ℝ) := {v | J =ᶠ[𝓝 v] J'}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun v hv => eventually_eventually_nhds.2 hv
  have hsub : W ⊆ U := by
    refine hWc.subset_of_closure_inter_subset hU ⟨v₀, hv₀, h⟩ ?_
    rintro v ⟨hvc, hvW⟩
    have hR := hJ v hvW
    have hR' := hJ' v hvW
    have heq : J v = J' v := by
      by_contra hne
      have : ∀ᶠ w in 𝓝 v, J w ≠ J' w :=
        (hR.cont.prodMk hR'.cont).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)
      obtain ⟨w, hw, hwU⟩ := mem_closure_iff_nhds.1 hvc _ this
      exact hw hwU.self_of_nhds
    obtain ⟨e, he, hve⟩ := A.exists_chart hR.reg
    obtain ⟨g, hg⟩ := hR.read e he hve
    obtain ⟨g', hg'⟩ := hR'.read e he (heq ▸ hve)
    have hpi : ∀ᶠ w in 𝓝 v, w.1 ∈ Ioo 0 Real.pi :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds (hW v hvW))
    obtain ⟨w, ⟨⟨h1, h2⟩, h3⟩, hwU⟩ := mem_closure_iff_nhds.1 hvc _
      ((hg.eventually_nhds.and hg'.eventually_nhds).and hpi)
    have hgg : g = g' := by
      refine lorentz_eq_of_pol F h3 ?_
      filter_upwards [h1, h2, hwU] with u a b c
      rw [← a, ← b, c]
    filter_upwards [hg, hg', hR.cont.preimage_mem_nhds (e.open_source.mem_nhds hve),
      hR'.cont.preimage_mem_nhds (e.open_source.mem_nhds (heq ▸ hve))] with u a b c d
    refine e.injOn c d ?_
    rw [a, b, hgg]
  exact hsub

end Reads

/-! ## 3. Polar coordinates at a cone point -/

section Cone

variable {M : Type*} [TopologicalSpace M] {X : HS 2}

/-- **Polar coordinates `Q` of `A` at the cone point `x`**, of total angle `θ` and radius `δ`, read by the
frame `F`: `Q (t, u)`, `0 < t < δ`, is the point of height `t` and angle `u`, the angle being modulo `θ`;
with `x` these points form a neighbourhood of `x`, and they tend to `x` with `t`. -/
structure ConePolar (A : SingularHSStructure M) (x : M) (F : TFrame X) (θ δ : ℝ)
    (Q : ℝ × ℝ → M) : Prop where
  mem_sing : x ∈ A.sing
  θ_pos : 0 < θ
  δ_pos : 0 < δ
  δ_le : δ ≤ Real.pi
  reads : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 δ → Reads A F Q v
  eq_iff : ∀ v v' : ℝ × ℝ, v.1 ∈ Ioo 0 δ → v'.1 ∈ Ioo 0 δ →
    (Q v = Q v' ↔ v.1 = v'.1 ∧ ∃ n : ℤ, v.2 = v'.2 + n * θ)
  nhds : ∀ ε, 0 < ε → ε ≤ δ → insert x (Q '' {v | v.1 ∈ Ioo 0 ε}) ∈ 𝓝 x
  small : ∀ N ∈ 𝓝 x, ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 ε → Q v ∈ N

theorem ConePolar.frame {A : SingularHSStructure M} {x : M} {F : TFrame X} {θ δ : ℝ}
    {Q : ℝ × ℝ → M} (h : ConePolar A x F θ δ Q) {X' : HS 2} {F' : TFrame X'} (hs : sg F' = sg F) :
    ConePolar A x F' θ δ Q :=
  { h with reads := fun v hv => (h.reads v hv).frame hs }

/-- Polar coordinates at a cone point pass to the source of an HS-isomorphism. -/
theorem ConePolar.symm_comp {N : Type*} [TopologicalSpace N] {A : SingularHSStructure M}
    {B : SingularHSStructure N} {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso B φ) {x : M}
    (hx : x ∈ φ.source) {F : TFrame X} {θ δ : ℝ} {Q : ℝ × ℝ → N}
    (h : ConePolar B (φ x) F θ δ Q) : ∃ δ', 0 < δ' ∧ δ' ≤ δ ∧
      (∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 δ' → Q v ∈ φ.target) ∧
      ConePolar A x F θ δ' (fun v => φ.symm (Q v)) := by
  obtain ⟨δ', h0, hle, hN⟩ := h.small _ (φ.open_target.mem_nhds (φ.map_source hx))
  refine ⟨δ', h0, hle, hN, ⟨(hφ.1 x hx).1 h.mem_sing, h.θ_pos, h0, hle.trans h.δ_le, fun v hv => ?_,
    fun v v' hv hv' => ?_, fun ε hε hεδ => ?_, fun N hNx => ?_⟩⟩
  · have hvt := hN v hv
    have hvs := φ.map_target hvt
    have hR := h.reads v ⟨hv.1, hv.2.trans_le hle⟩
    have hreg : φ.symm (Q v) ∉ A.sing := by
      rw [← hφ.1 _ hvs, φ.right_inv hvt]; exact hR.reg
    refine ⟨(φ.continuousAt_symm hvt).comp (f := Q) hR.cont, hreg, fun e he hve => ?_⟩
    obtain ⟨e', he', hve'⟩ := B.exists_chart hR.reg
    obtain ⟨g, hg⟩ := hR.read e' he' hve'
    obtain ⟨g', hg'⟩ := hφ.2 _ hvs hreg e he hve e' he' (by rw [φ.right_inv hvt]; exact hve')
    refine ⟨g'⁻¹ * g, ?_⟩
    have ht : Tendsto (fun w => φ.symm (Q w)) (𝓝 v) (𝓝 (φ.symm (Q v))) :=
      (φ.continuousAt_symm hvt).comp (f := Q) hR.cont
    filter_upwards [hg, ht.eventually hg', hR.cont.preimage_mem_nhds (φ.open_target.mem_nhds hvt)]
      with w a b c
    rw [φ.right_inv c, a] at b
    rw [mul_smul, b, inv_smul_smul]
  · rw [← h.eq_iff v v' ⟨hv.1, hv.2.trans_le hle⟩ ⟨hv'.1, hv'.2.trans_le hle⟩]
    exact ⟨fun hh => φ.symm.injOn (hN v hv) (hN v' hv') hh, fun hh => congrArg φ.symm hh⟩
  · have h1 := h.nhds ε hε (hεδ.trans hle)
    have h2 := φ.continuousAt hx h1
    filter_upwards [h2, φ.open_source.mem_nhds hx] with y hy hys
    rcases hy with hy | ⟨v, hv, hy⟩
    · exact Or.inl (φ.injOn hys hx hy)
    · exact Or.inr ⟨v, hv, by show φ.symm (Q v) = y; rw [hy, φ.left_inv hys]⟩
  · have h1 : φ.symm ⁻¹' N ∈ 𝓝 (φ x) := by
      refine (φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds ?_
      rwa [φ.left_inv hx]
    obtain ⟨ε, he, hle', hsub⟩ := h.small _ h1
    exact ⟨min ε δ', lt_min he h0, min_le_right _ _,
      fun v hv => hsub v ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩⟩

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

theorem hgt_gammaP {p : HS 2} (F : TFrame p) (g : GammaP p) (y : HS 2) :
    hgt F ((g : Causal.Flat.lorentz 2) • y) = hgt F y := by
  obtain ⟨φ, hφ⟩ := exists_eq_pol F y
  obtain ⟨c, hc⟩ := exists_smul_pol_eq F g
  conv_lhs => rw [hφ, hc]
  exact hgt_pol F (hgt_mem F y) _

theorem cz_ne_of_hgt {p : HS 2} (F : TFrame p) {y : HS 2} (hy : hgt F y ∈ Ioo 0 Real.pi) :
    F.cz (y : 𝕄) ≠ 0 := by
  rw [← norm_ne_zero_iff, sin_hgt]
  exact mul_ne_zero (Real.sqrt_pos.2 (rr_pos F (raySphere_ne_zero y))).ne'
    (Real.sin_pos_of_mem_Ioo hy).ne'

/-- **Polar coordinates of `𝔢(L)` at `p̄`**, of total angle the cone angle, up to height `π`. -/
theorem exists_conePolar_susp (Δ : C.DevData) (F : TFrame C.pt) :
    haveI := C.nonempty
    ∃ Q : ℝ × ℝ → BiSusp L,
      ConePolar Δ.suspStructure (BiSusp.north L) F C.coneAngle Real.pi Q ∧
      ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 Real.pi → ∀ e ∈ Δ.suspAtlas, Q v ∈ e.source →
        ∃ g : GammaP C.pt, ∀ᶠ w in 𝓝 v, e (Q w) = (g : Causal.Flat.lorentz 2) • pol F w := by
  haveI := C.nonempty
  haveI := C.t2Space_susp
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  obtain ⟨Φ, c, hΦc, hΦ, hΦ1, hΦi, hc, hcone⟩ := Δ.exists_angle F
  have hπ := Real.pi_pos
  rw [hcone]
  -- the inverse of the angle
  have hΦm : ∀ (m : ℤ) (σ : ℝ), Φ (σ + m) = Φ σ + m * c := fun m σ => by
    have := add_int_mul_of_add hΦ1 m σ; rwa [mul_one] at this
  obtain ⟨s, hsc, hsΦ, hΦs⟩ : ∃ s : ℝ → ℝ, Continuous s ∧ (∀ σ, s (Φ σ) = σ) ∧
      ∀ u, Φ (s u) = u := by
    rcases lt_or_gt_of_ne hc with h | h
    · obtain ⟨hm, hsj⟩ := strictMono_surjective_of_add (φ := fun s => -Φ s) one_pos
        (neg_pos.2 h) hΦc.neg (fun a b hab => hΦi (neg_injective hab))
        (fun s => by show -Φ (s + 1) = -Φ s + -c; rw [hΦ1]; ring)
      set e := StrictMono.orderIsoOfSurjective _ hm hsj
      have h1 : ∀ u, -Φ (e.symm u) = u :=
        fun u => StrictMono.orderIsoOfSurjective_self_symm_apply _ hm hsj u
      refine ⟨fun u => e.symm (-u), e.symm.continuous.comp continuous_neg, fun σ => ?_, fun u => ?_⟩
      · exact StrictMono.orderIsoOfSurjective_symm_apply_self _ hm hsj σ
      · have := h1 (-u); linarith
    · obtain ⟨hm, hsj⟩ := strictMono_surjective_of_add one_pos h hΦc hΦi hΦ1
      set e := StrictMono.orderIsoOfSurjective _ hm hsj
      exact ⟨e.symm, e.symm.continuous,
        fun σ => StrictMono.orderIsoOfSurjective_symm_apply_self _ hm hsj σ,
        fun u => StrictMono.orderIsoOfSurjective_self_symm_apply _ hm hsj u⟩
  have habs1 : ∀ n : ℤ, ∃ m : ℤ, (n : ℝ) * |c| = m * c := fun n => by
    rcases abs_choice c with h | h
    · exact ⟨n, by rw [h]⟩
    · exact ⟨-n, by rw [h]; push_cast; ring⟩
  have habs2 : ∀ m : ℤ, ∃ n : ℤ, (m : ℝ) * c = n * |c| := fun m => by
    rcases abs_choice c with h | h
    · exact ⟨m, by rw [h]⟩
    · exact ⟨-m, by rw [h]; push_cast; ring⟩
  have hsm : ∀ (m : ℤ) (u : ℝ), s (u + m * c) = s u + m := fun m u => by
    rw [← hsΦ (s u + m), hΦm, hΦs]
  -- the direction of angle `u`
  have hczs : ∀ σ, F.cz (Δ.vlift σ) = ‖F.cz (Δ.vlift σ)‖ * (Circle.exp (Φ σ) : ℂ) := fun σ => by
    have h0 : (‖F.cz (Δ.vlift σ)‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 (Δ.cz_vlift_ne F σ)
    rw [hΦ, mul_div_cancel₀ _ h0]
  obtain ⟨θ₀, -, σ₁, -, hdir⟩ := F.exists_theta
  have hpne : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 Real.pi → tpMk C.pt (pol F v : 𝕄) ≠ 0 := fun v hv =>
    F.tpMk_ne_zero_iff.2 (cz_ne_of_hgt F (by
      rw [show v = (v.1, v.2) from rfl, hgt_pol F (Ioo_subset_Icc_self hv)]; exact hv))
  have hdeq : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 Real.pi →
      dirOf C.pt (pol F v : 𝕄) = dirOf C.pt (Δ.vlift (s v.2)) := fun v hv => by
    obtain ⟨r, hr, e⟩ := cz_pol F v
    have hsin := Real.sin_pos_of_mem_Ioo hv
    rw [hdir (pol F v : 𝕄) v.2 (r * Real.sin v.1) (by positivity) (by
      rw [e, Complex.ofReal_mul, mul_assoc]),
      hdir (Δ.vlift (s v.2)) v.2 _ (norm_pos_iff.2 (Δ.cz_vlift_ne F _)) (by
        have := hczs (s v.2); rwa [hΦs] at this)]
  set τ : ℝ × ℝ → ℝ := fun v => arcAngle C.pt (pol F v : 𝕄) (Δ.vlift (s v.2)) with hτ
  have hτm : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 Real.pi → τ v ∈ Ioo 0 Real.pi := fun v hv =>
    arcAngle_mem C.pt (hpne v hv) (Δ.tpMk_vlift_ne _)
  have hτe : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 Real.pi →
      arcPt C.pt (Δ.vlift (s v.2)) (τ v) = pol F v := fun v hv =>
    arcPt_arcAngle C.pt (hpne v hv) (Δ.tpMk_vlift_ne _) (hdeq v hv)
  have hτc : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 Real.pi → ContinuousAt τ v := fun v hv =>
    (continuousAt_arcAngle C.pt (hpne v hv) (Δ.tpMk_vlift_ne _)).comp
      (f := fun v : ℝ × ℝ => ((pol F v : 𝕄), Δ.vlift (s v.2)))
      ((continuous_subtype_val.comp (continuous_pol F)).continuousAt.prodMk
        (Δ.continuous_vlift.comp (hsc.comp continuous_snd)).continuousAt)
  set T : ℝ × ℝ → Icc (0 : ℝ) Real.pi := fun v => projIcc 0 Real.pi hπ.le (τ v)
  have hT : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 Real.pi → (T v : ℝ) = τ v := fun v hv =>
    coe_projIcc_of_mem (Ioo_subset_Icc_self (hτm v hv))
  set Q : ℝ × ℝ → BiSusp L := fun v => BiSusp.mk (Δ.E (s v.2)) (T v) with hQ
  -- the height over `p`, on `𝔢(L)`
  have hNE : ∀ (m : ℤ) (σ t : ℝ), hgt F (arcPt C.pt (Δ.vlift (σ + m)) t) =
      hgt F (arcPt C.pt (Δ.vlift σ) t) := fun m σ t => by
    rw [Δ.vlift_add_int, ← smul_arcPt C.pt (Δ.hol ^ m) (Δ.tpMk_vlift_ne σ), hgt_gammaP]
  have hsurj : Function.Surjective Δ.E := Δ.periodic.surjective
  set N : BiSusp L → ℝ := BiSusp.lift
    (fun l t => hgt F (arcPt C.pt (Δ.vlift (Function.surjInv hsurj l)) t))
    (fun _ _ => by simp only [arcPt_zero]) (fun _ _ => by simp only [arcPt_pi])
  have hN : ∀ σ (t : Icc (0 : ℝ) Real.pi), N (BiSusp.mk (Δ.E σ) t) =
      hgt F (arcPt C.pt (Δ.vlift σ) t) := fun σ t => by
    obtain ⟨n, hn⟩ := Δ.periodic.fiber σ _ (Function.surjInv_eq hsurj (Δ.E σ)).symm
    show hgt F (arcPt C.pt (Δ.vlift (Function.surjInv hsurj (Δ.E σ))) t) = _
    rw [hn, hNE]
  have hNc : Continuous N := by
    have hq1 : IsOpenQuotientMap (Prod.map Δ.E (id : Icc (0 : ℝ) Real.pi → Icc (0 : ℝ) Real.pi)) :=
      IsOpenQuotientMap.prodMap ⟨hsurj, Δ.periodic.isCoveringMap.continuous,
        Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap⟩ IsOpenQuotientMap.id
    have hq2 : IsQuotientMap (BiSusp.mk' : L × Icc (0 : ℝ) Real.pi → BiSusp L) :=
      isQuotientMap_quot_mk
    refine (hq2.comp hq1.isQuotientMap).continuous_iff.2 ?_
    have : (N ∘ BiSusp.mk' ∘ Prod.map Δ.E (id : Icc (0 : ℝ) Real.pi → Icc (0 : ℝ) Real.pi)) =
        fun q => hgt F (arcPt C.pt (Δ.vlift q.1) (q.2 : ℝ)) := funext fun q => hN q.1 q.2
    show Continuous (N ∘ BiSusp.mk' ∘ Prod.map Δ.E (id : Icc (0 : ℝ) Real.pi → Icc (0 : ℝ) Real.pi))
    rw [this]
    refine (continuous_hgt F).comp (continuous_iff_continuousAt.2 fun q => ?_)
    exact (continuousAt_arcPt C.pt (Δ.tpMk_vlift_ne q.1) q.2).comp
      (f := fun q : ℝ × Icc (0 : ℝ) Real.pi => (Δ.vlift q.1, (q.2 : ℝ)))
      ((Δ.continuous_vlift.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hNQ : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 Real.pi → N (Q v) = v.1 := fun v hv => by
    show N (BiSusp.mk (Δ.E (s v.2)) (T v)) = _
    rw [hN, hT v hv, hτe v hv]
    exact hgt_pol F (Ioo_subset_Icc_self hv) v.2
  have hNsurj : ∀ y, N y ∈ Ioo 0 Real.pi → ∃ u, Q (N y, u) = y := fun y hy => by
    obtain ⟨l, t, rfl⟩ := BiSusp.mk_surjective y
    obtain ⟨σ, rfl⟩ := hsurj l
    rw [hN] at hy ⊢
    have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => by
      rw [← h, arcPt_zero] at hy
      exact hy.1.ne' ((hgt_eq_zero_iff F).2 rfl)
    have h1 : (t : ℝ) < Real.pi := lt_of_le_of_ne t.2.2 fun h => by
      have := F.tpMk_ne_zero_iff.2 (cz_ne_of_hgt F hy)
      rw [h, arcPt_pi] at this
      exact ((tpMk_ne_zero_iff C.pt).1 this).2 rfl
    refine ⟨Φ σ, ?_⟩
    have hp : pol F (hgt F (arcPt C.pt (Δ.vlift σ) t), Φ σ) = arcPt C.pt (Δ.vlift σ) t := by
      refine (eq_pol F ?_).symm
      have hne := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne σ) t
      have hsin := Real.sin_pos_of_pos_of_lt_pi h0 h1
      have hk := inv_pos.2 (norm_pos_iff.2 hne)
      rw [arcPt, coe_rayNormalize _ hne, F.cz_smul, F.cz_arcVec, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk.le,
        Real.norm_of_nonneg hsin.le, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, mul_assoc,
        ← hczs σ]
    have hτ1 : τ (hgt F (arcPt C.pt (Δ.vlift σ) t), Φ σ) = t := by
      show arcAngle C.pt _ (Δ.vlift (s (Φ σ))) = _
      rw [hsΦ, hp, arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne σ) h0 h1]
    show BiSusp.mk (Δ.E (s (Φ σ))) (T _) = _
    rw [hsΦ]
    congr 1
    exact Subtype.ext (by rw [hT _ hy, hτ1])
  have hN0 : ∀ y, N y = 0 → y = BiSusp.north L := fun y hy => by
    obtain ⟨l, t, rfl⟩ := BiSusp.mk_surjective y
    obtain ⟨σ, rfl⟩ := hsurj l
    rw [hN, hgt_eq_zero_iff] at hy
    refine BiSusp.eq_north_of_ht ?_
    show (t : ℝ) = 0
    by_contra h
    have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h)
    rcases t.2.2.lt_or_eq with h1 | h1
    · have := tpMk_arcPt_ne_zero C.pt (Δ.tpMk_vlift_ne σ) h0 h1
      rw [hy] at this
      exact this (tpMk_self _)
    · rw [h1, arcPt_pi] at hy
      exact neg_ne_self_hs C.pt hy
  have hNn : N (BiSusp.north L) = 0 := by
    obtain ⟨σ, hσ⟩ := hsurj (Classical.arbitrary L)
    show N (BiSusp.mk (Classical.arbitrary L) _) = 0
    rw [← hσ, hN, hgt_eq_zero_iff]
    exact arcPt_zero C.pt _
  have hN_nonneg : ∀ y, 0 ≤ N y := fun y => by
    obtain ⟨l, t, rfl⟩ := BiSusp.mk_surjective y
    obtain ⟨σ, rfl⟩ := hsurj l
    rw [hN]; exact (hgt_mem F _).1
  have hread : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 Real.pi → ∀ e ∈ Δ.suspAtlas, Q v ∈ e.source →
      ∃ g : GammaP C.pt, ∀ᶠ w in 𝓝 v, e (Q w) = (g : Causal.Flat.lorentz 2) • pol F w := by
    intro v hv e he hve
    have hT0 := hT v hv
    have hT1 := hτm v hv
    obtain ⟨g, hg⟩ := Δ.chart_eq he (σ₀ := s v.2) (t₀ := T v) (by rw [hT0]; exact hT1.1)
      (by rw [hT0]; exact hT1.2) hve
    refine ⟨g, ?_⟩
    have h1 : ContinuousAt (fun w : ℝ × ℝ => s w.2) v := (hsc.comp continuous_snd).continuousAt
    filter_upwards [h1.eventually hg, continuous_fst.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hv)] with w a b
    show e (BiSusp.mk (Δ.E (s w.2)) (T w)) = _
    rw [a, hT w b, hτe w b]
  refine ⟨Q, ⟨Or.inl rfl, abs_pos.2 hc, hπ, le_rfl, fun v hv => ⟨?_, ?_, fun e he hve => ?_⟩,
    fun v v' hv hv' => ⟨fun h => ?_, ?_⟩, fun ε hε hεπ => ?_, fun O hO => ?_⟩, hread⟩
  · exact BiSusp.continuous_mk'.continuousAt.comp
      (f := fun v : ℝ × ℝ => (Δ.E (s v.2), T v))
      ((Δ.periodic.isCoveringMap.continuous.comp (hsc.comp continuous_snd)).continuousAt.prodMk
        (continuous_projIcc.continuousAt.comp (hτc v hv)))
  · show Q v ∉ BiSusp.poles L
    rw [BiSusp.notMem_poles_iff]
    show 0 < (T v : ℝ) ∧ (T v : ℝ) < Real.pi
    rw [hT v hv]; exact hτm v hv
  · obtain ⟨g, hg⟩ := hread v hv e he hve
    exact ⟨g, hg⟩
  · have h1 : v.1 = v'.1 := by rw [← hNQ v hv, h, hNQ v' hv']
    refine ⟨h1, ?_⟩
    have h2 : (Δ.E (s v.2), T v) = (Δ.E (s v'.2), T v') := by
      refine BiSusp.mk'_injOn_regSet ⟨trivial, ?_⟩ ⟨trivial, ?_⟩ h
      · show 0 < (T v : ℝ) ∧ (T v : ℝ) < Real.pi
        rw [hT v hv]; exact hτm v hv
      · show 0 < (T v' : ℝ) ∧ (T v' : ℝ) < Real.pi
        rw [hT v' hv']; exact hτm v' hv'
    obtain ⟨m, hm⟩ := Δ.periodic.fiber _ _ (congrArg Prod.fst h2).symm
    obtain ⟨n, hn⟩ := habs2 m
    refine ⟨n, ?_⟩
    rw [← hn, ← hΦs v.2, hm, hΦm, hΦs]
  · rintro ⟨h1, n, hn⟩
    obtain ⟨m, hm⟩ := habs1 n
    have hs' : s v.2 = s v'.2 + m := by rw [hn, hm, hsm]
    have hEE : Δ.E (s v.2) = Δ.E (s v'.2) := by rw [hs', Δ.periodic.add_int]
    show BiSusp.mk (Δ.E (s v.2)) (T v) = BiSusp.mk (Δ.E (s v'.2)) (T v')
    rw [hEE]
    congr 1
    refine Subtype.ext ?_
    rw [hT v hv, hT v' hv']
    -- the point of `𝔢(L)` over `s v'.2` with parameter `τ v` has height `v.1 = v'.1`
    have hh : hgt F (arcPt C.pt (Δ.vlift (s v'.2)) (τ v)) = v'.1 := by
      rw [← hNE m, ← hs', hτe v hv, ← h1]; exact hgt_pol F (Ioo_subset_Icc_self hv) v.2
    have hτv := hτm v hv
    have hp : arcPt C.pt (Δ.vlift (s v'.2)) (τ v) = pol F v' := by
      have := eq_pol F (y := arcPt C.pt (Δ.vlift (s v'.2)) (τ v)) (φ := v'.2) (by
        have hne := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne (s v'.2)) (τ v)
        have hsin := Real.sin_pos_of_mem_Ioo hτv
        have hk := inv_pos.2 (norm_pos_iff.2 hne)
        have h3 := hczs (s v'.2)
        rw [hΦs] at h3
        rw [arcPt, coe_rayNormalize _ hne, F.cz_smul, F.cz_arcVec, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk.le,
          Real.norm_of_nonneg hsin.le, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc,
          mul_assoc, ← h3])
      rw [hh] at this; exact this
    rw [← arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne (s v'.2)) hτv.1 hτv.2, hp]
  · have hO : {y | N y < ε} ∈ 𝓝 (BiSusp.north L) :=
      (isOpen_lt hNc continuous_const).mem_nhds (by show N _ < ε; rw [hNn]; exact hε)
    filter_upwards [hO] with y hy
    rcases (hN_nonneg y).lt_or_eq with h | h
    · obtain ⟨u, hu⟩ := hNsurj y ⟨h, lt_of_lt_of_le hy hεπ⟩
      exact Or.inr ⟨(N y, u), ⟨h, hy⟩, hu⟩
    · exact Or.inl (hN0 y h.symm)
  · obtain ⟨ε, hε, hsub⟩ := exists_lt_subset hNc hN_nonneg hN0 hO
    refine ⟨min ε Real.pi, lt_min hε hπ, min_le_right _ _, fun v hv => hsub _ ?_⟩
    rw [hNQ v ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩]
    exact hv.2.trans_le (min_le_left _ _)

/-- **Polar coordinates at a cone point**: a point `x` with a link `C` at `p̄` over a point of `ℍ²_b`
has polar coordinates of total angle `C.coneAngle`, read by any frame at any point of `ℍ²_b`. -/
theorem exists_conePolar {A : SingularHSStructure M} {x : M} (h : A.IsApexLink x C) {b : Bool}
    (hC : C.pt ∈ HS.piece 2 (hypPiece b)) (hX : X ∈ HS.piece 2 (hypPiece b)) (F : TFrame X) :
    ∃ (δ : ℝ) (Q : ℝ × ℝ → M), ConePolar A x F C.coneAngle δ Q := by
  haveI := C.nonempty
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  obtain ⟨F₀⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece hC)
  obtain ⟨Q, hQ, -⟩ := exists_conePolar_susp Δ F₀
  rw [← BiSusp.eq_north_of_ht h0] at hQ
  obtain ⟨δ', -, -, -, hQ'⟩ := hQ.symm_comp hφ hx
  exact ⟨δ', _, hQ'.frame (by rw [sg_eq F hX, sg_eq F₀ hC])⟩

end Cone

/-! ## 4. The radial lemma -/

section Radial

variable {M : Type*} [TopologicalSpace M] {X : HS 2}

/-- **A locally constant label is constant** on a connected set, if two labels that are both good at one
point are good at the same points. -/
theorem exists_const_of_isPreconnected {α β : Type*} [TopologicalSpace β] {W : Set β}
    (hW : IsPreconnected W) {P : α → β → Prop}
    (hopen : ∀ c, ∀ w ∈ W, P c w → ∀ᶠ w' in 𝓝[W] w, P c w')
    (hex : ∀ w ∈ W, ∃ c, P c w)
    (htr : ∀ c c' w w', P c w → P c' w → P c w' → P c' w') {w₀ : β} (hw₀ : w₀ ∈ W) :
    ∃ c, ∀ w ∈ W, P c w := by
  haveI : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.1 hW
  obtain ⟨c, hc⟩ := hex w₀ hw₀
  have hop : ∀ c, IsOpen {w : W | P c w} := fun c => isOpen_iff_mem_nhds.2 fun w hw => by
    have := hopen c w w.2 hw
    rw [nhdsWithin_eq_map_subtype_coe w.2] at this
    exact this
  have hcl : IsClosed {w : W | P c w} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro w hw
    obtain ⟨c', hc'⟩ := hex w w.2
    filter_upwards [(hop c').mem_nhds hc'] with w' hw' hcw'
    exact hw (htr c' c w' w hw' hcw' hc')
  have huniv := IsClopen.eq_univ ⟨hcl, hop c⟩ ⟨⟨w₀, hw₀⟩, hc⟩
  exact ⟨c, fun w hw => (huniv ▸ mem_univ (⟨w, hw⟩ : W) : (⟨w, hw⟩ : W) ∈ {w : W | P c w})⟩

variable {A : SingularHSStructure M} {x : M} {F : TFrame X} {θ δ : ℝ} {Q J : ℝ × ℝ → M}

/-- `J` lifts near `w` through the polar coordinates `Q`, the lift being read by `g`. -/
def LocLift (F : TFrame X) (δ : ℝ) (Q J : ℝ × ℝ → M) (g : Causal.Flat.lorentz 2) (w : ℝ × ℝ) :
    Prop :=
  ∃ O : Set (ℝ × ℝ), IsOpen O ∧ w ∈ O ∧ ∃ f : ℝ × ℝ → ℝ × ℝ, ContinuousOn f O ∧
    ∀ w' ∈ O, (f w').1 ∈ Ioo 0 δ ∧ Q (f w') = J w' ∧ pol F (f w') = g • pol F w'

theorem ConePolar.shift_int (hQ : ConePolar A x F θ δ Q) {v : ℝ × ℝ} (hv : v.1 ∈ Ioo 0 δ) (n : ℤ) :
    Q (v.1, v.2 + n * θ) = Q v :=
  (hQ.eq_iff (v.1, v.2 + n * θ) v hv hv).2 ⟨rfl, n, rfl⟩

theorem ConePolar.lt_pi (hQ : ConePolar A x F θ δ Q) {v : ℝ × ℝ} (hv : v.1 ∈ Ioo 0 δ) :
    v.1 ∈ Ioo 0 Real.pi := ⟨hv.1, hv.2.trans_le hQ.δ_le⟩

theorem ConePolar.exists_locLift (hQ : ConePolar A x F θ δ Q) {w v₀ : ℝ × ℝ}
    (hJ : Reads A F J w) (hv₀ : v₀.1 ∈ Ioo 0 δ) (h : J w = Q v₀) :
    ∃ g, LocLift F δ Q J g w := by
  obtain ⟨e, he, hwe⟩ := A.exists_chart hJ.reg
  have hR := hQ.reads v₀ hv₀
  obtain ⟨g₁, hg₁⟩ := hJ.read e he hwe
  obtain ⟨g₂, hg₂⟩ := hR.read e he (h ▸ hwe)
  have hπ := hQ.lt_pi hv₀
  set f : ℝ × ℝ → ℝ × ℝ := fun w' => polInv F v₀.2 ((g₂⁻¹ * g₁) • pol F w') with hf
  have hval : (g₂⁻¹ * g₁) • pol F w = pol F v₀ := by
    rw [mul_smul, ← hg₁.self_of_nhds, h, hg₂.self_of_nhds, inv_smul_smul]
  have hfw : f w = v₀ := by
    show polInv F v₀.2 _ = _
    rw [hval]; exact polInv_pol F hπ
  have hcm : Continuous fun w' => (g₂⁻¹ * g₁) • pol F w' :=
    (continuous_const_smul (g₂⁻¹ * g₁)).comp (continuous_pol F)
  set O₁ : Set (ℝ × ℝ) := (fun w' => (g₂⁻¹ * g₁) • pol F w') ⁻¹' polSlit F v₀.2
  have hO₁ : IsOpen O₁ := (isOpen_polSlit F v₀.2).preimage hcm
  have hwO₁ : w ∈ O₁ := by
    show (g₂⁻¹ * g₁) • pol F w ∈ polSlit F v₀.2
    rw [hval]; exact pol_mem_polSlit F hπ
  have hfc : ContinuousOn f O₁ := (continuousOn_polInv F v₀.2).comp hcm.continuousOn fun _ h => h
  have hfa : Tendsto f (𝓝 w) (𝓝 v₀) := by
    have := hfc.continuousAt (hO₁.mem_nhds hwO₁)
    rwa [ContinuousAt, hfw] at this
  have hev : ∀ᶠ w' in 𝓝 w, w' ∈ O₁ ∧ (f w').1 ∈ Ioo 0 δ ∧ Q (f w') = J w' := by
    filter_upwards [hO₁.mem_nhds hwO₁, hg₁, hfa.eventually hg₂,
      hJ.cont.preimage_mem_nhds (e.open_source.mem_nhds hwe),
      (hR.cont.tendsto.comp hfa).eventually (e.open_source.mem_nhds (h ▸ hwe)),
      hfa.eventually (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hv₀))]
      with w' a₀ a₁ a₂ a₃ a₄ a₅
    refine ⟨a₀, a₅, e.injOn a₄ a₃ ?_⟩
    rw [a₁]
    refine a₂.trans ?_
    show g₂ • pol F (polInv F v₀.2 _) = _
    rw [pol_polInv, mul_smul, smul_inv_smul]
  obtain ⟨O, hO, hOo, hwO⟩ := eventually_nhds_iff.1 hev
  exact ⟨g₂⁻¹ * g₁, O, hOo, hwO, f, hfc.mono fun w' h => (hO w' h).1,
    fun w' h => ⟨(hO w' h).2.1, (hO w' h).2.2, pol_polInv F _ _⟩⟩

/-- Polar coordinates `v`, `v'` close to each other with the same point are equal. -/
theorem eventually_eq_of_pol_eq {X : HS 2} (F : TFrame X) {f f' : ℝ × ℝ → ℝ × ℝ} {w : ℝ × ℝ}
    (hf : ContinuousAt f w) (hf' : ContinuousAt f' w) (h : f w = f' w)
    (hπ : (f w).1 ∈ Ioo 0 Real.pi) (he : ∀ᶠ w' in 𝓝 w, pol F (f w') = pol F (f' w')) :
    ∀ᶠ w' in 𝓝 w, f w' = f' w' := by
  have h1 : ∀ᶠ w' in 𝓝 w, |(f w').2 - (f' w').2| < 2 * Real.pi := by
    have hc : ContinuousAt (fun w' => |(f w').2 - (f' w').2|) w :=
      ((continuous_snd.continuousAt.comp hf).sub (continuous_snd.continuousAt.comp hf')).abs
    refine hc.eventually (isOpen_Iio.mem_nhds ?_)
    show |(f w).2 - (f' w).2| < _
    rw [h, sub_self, abs_zero]; positivity
  have hI := (isOpen_Ioo (a := (0 : ℝ)) (b := Real.pi))
  have hπ' : (f' w).1 ∈ Ioo 0 Real.pi := h ▸ hπ
  filter_upwards [h1, he,
    (continuous_fst.continuousAt.comp hf).preimage_mem_nhds (hI.mem_nhds hπ),
    (continuous_fst.continuousAt.comp hf').preimage_mem_nhds (hI.mem_nhds hπ')]
    with w' a b c d
  obtain ⟨e1, n, e2⟩ := (pol_eq_pol_iff F c (Ioo_subset_Icc_self d)).1 b
  have hn : n = 0 := by
    rw [e2, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at a
    have : |(n : ℝ)| < 1 := by
      by_contra hc; push Not at hc; nlinarith [Real.pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  refine Prod.ext e1 ?_
  rw [e2, hn]; simp

theorem ConePolar.locLift_trans (hQ : ConePolar A x F θ δ Q) {g g' : Causal.Flat.lorentz 2}
    {w w' : ℝ × ℝ} (hw : w.1 ∈ Ioo 0 Real.pi) (h : LocLift F δ Q J g w)
    (h' : LocLift F δ Q J g' w) (h₁ : LocLift F δ Q J g w') : LocLift F δ Q J g' w' := by
  obtain ⟨O, hO, hwO, f, hf, hfO⟩ := h
  obtain ⟨O', hO', hwO', f', hf', hfO'⟩ := h'
  obtain ⟨e1, n, e2⟩ := (hQ.eq_iff _ _ (hfO' w hwO').1 (hfO w hwO).1).1
    ((hfO' w hwO').2.1.trans (hfO w hwO).2.1.symm)
  -- the shift of `f` by `n θ`
  have hsh : Continuous fun v : ℝ × ℝ => (v.1, v.2 + n * θ) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hgg : g' = rot F (n * θ) * g := by
    have hpt : (f' w) = ((f w).1, (f w).2 + n * θ) := Prod.ext e1 e2
    have hfa := hf.continuousAt (hO.mem_nhds hwO)
    have hfa' := hf'.continuousAt (hO'.mem_nhds hwO')
    have hsf : ContinuousAt (fun u => ((f u).1, (f u).2 + n * θ)) w :=
      hsh.continuousAt.comp (f := f) hfa
    -- `Q ∘ f' = Q ∘ shift f`, and `Q` is locally injective
    have hR := hQ.reads _ (hfO' w hwO').1
    obtain ⟨e, he, hve⟩ := A.exists_chart hR.reg
    obtain ⟨k, hk⟩ := hR.read e he hve
    have hpol : ∀ᶠ u in 𝓝 w, pol F (f' u) = pol F ((f u).1, (f u).2 + n * θ) := by
      have hsf' : Tendsto (fun u => ((f u).1, (f u).2 + n * θ)) (𝓝 w) (𝓝 (f' w)) := by
        rw [hpt]; exact hsf
      filter_upwards [hfa'.eventually hk, hsf'.eventually hk, hO.mem_nhds hwO, hO'.mem_nhds hwO']
        with u a b c d
      have : Q (f' u) = Q ((f u).1, (f u).2 + n * θ) := by
        rw [hQ.shift_int (hfO u c).1, (hfO u c).2.1, (hfO' u d).2.1]
      rw [← this, a] at b
      exact smul_left_cancel k b
    refine lorentz_eq_of_pol F hw ?_
    filter_upwards [hpol, hO.mem_nhds hwO, hO'.mem_nhds hwO'] with u a c d
    rw [← (hfO' u d).2.2, a, ← rot_smul_pol, mul_smul, ← (hfO u c).2.2]
  obtain ⟨O₁, hO₁, hwO₁, f₁, hf₁, hfO₁⟩ := h₁
  refine ⟨O₁, hO₁, hwO₁, fun u => ((f₁ u).1, (f₁ u).2 + n * θ), hsh.comp_continuousOn hf₁,
    fun u hu => ⟨(hfO₁ u hu).1, ?_, ?_⟩⟩
  · rw [hQ.shift_int (hfO₁ u hu).1, (hfO₁ u hu).2.1]
  · rw [← rot_smul_pol, hgg, mul_smul, ← (hfO₁ u hu).2.2]

/-- **The radial lemma.** Let `Q` be polar coordinates of `A` at the cone point `x`, of radius `δ`, and
let `J` be read by the charts of `A` as elements of `SO₀(1,2)` times the polar coordinates about `X`, on
a connected set `W` of polar parameters of height `< δ`. If `J → x` along **one** path of `W` whose
height tends to `0`, then `J` is radial near every point of `W`: `J (t, φ) = Q (t, φ + c)` for one
constant `c`. -/
theorem ConePolar.radial [T2Space M] (hQ : ConePolar A x F θ δ Q) {W : Set (ℝ × ℝ)}
    (hWc : IsPreconnected W) (hW : ∀ v ∈ W, v.1 ∈ Ioo 0 δ)
    (hJ : ∀ v ∈ W, Reads A F J v) {w : ℝ → ℝ × ℝ} (hw : ContinuousOn w (Ico 0 1))
    (hwW : ∀ s ∈ Ico (0 : ℝ) 1, w s ∈ W) (hw0 : Tendsto (fun s => (w s).1) (𝓝[<] 1) (𝓝 0))
    (hx : Tendsto (fun s => J (w s)) (𝓝[<] 1) (𝓝 x)) :
    ∃ c : ℝ, ∀ v ∈ W, ∀ᶠ u in 𝓝 v, J u = Q (u.1, u.2 + c) := by
  -- the end of the path is read by `Q`
  have hevI : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ico (0 : ℝ) 1 :=
    Ico_mem_nhdsLT one_pos
  have hmem : ∀ ε, 0 < ε → ε ≤ δ → ∀ᶠ s in 𝓝[<] (1 : ℝ), ∃ v : ℝ × ℝ, v.1 ∈ Ioo 0 ε ∧
      Q v = J (w s) := fun ε hε hεδ => by
    filter_upwards [hx.eventually (hQ.nhds ε hε hεδ), hevI] with s hs hsI
    rcases hs with hs | ⟨v, hv, hs⟩
    · exact absurd (hs ▸ hQ.mem_sing) (hJ _ (hwW s hsI)).reg
    · exact ⟨v, hv, hs⟩
  obtain ⟨s₀, hs₀, hs₀'⟩ := (mem_nhdsLT_iff_exists_Ico_subset).1 (hmem δ hQ.δ_pos le_rfl)
  set s₁ := max s₀ 0
  have hs₁ : s₁ < 1 := max_lt hs₀ one_pos
  have hsub : Ico s₁ 1 ⊆ Ico 0 1 := Ico_subset_Ico_left (le_max_right _ _)
  -- one `g` along the end of the path
  obtain ⟨g, hg⟩ := exists_const_of_isPreconnected (W := Ico s₁ 1)
    (P := fun g s => (w s).1 ∈ Ioo 0 Real.pi ∧ LocLift F δ Q J g (w s)) isPreconnected_Ico
    (fun g s hs h => by
      obtain ⟨hπ, O, hO, hwO, f, hf, hfO⟩ := h
      have hc : ContinuousWithinAt w (Ico s₁ 1) s := (hw s (hsub hs)).mono hsub
      filter_upwards [hc.preimage_mem_nhdsWithin (hO.mem_nhds hwO), self_mem_nhdsWithin]
        with s' h1 h2
      exact ⟨hQ.lt_pi (hW _ (hwW s' (hsub h2))), O, hO, h1, f, hf, hfO⟩)
    (fun s hs => by
      obtain ⟨v, hv, h⟩ := hs₀' ⟨(le_max_left _ _).trans hs.1, hs.2⟩
      obtain ⟨g, hg⟩ := hQ.exists_locLift (hJ _ (hwW s (hsub hs))) hv h.symm
      exact ⟨g, hQ.lt_pi (hW _ (hwW s (hsub hs))), hg⟩)
    (fun g g' s s' h h' h₁ => ⟨h₁.1, hQ.locLift_trans h.1 h.2 h'.2 h₁.2⟩) ⟨le_rfl, hs₁⟩
  have hev₁ : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ico s₁ 1 := Ico_mem_nhdsLT hs₁
  -- `g` fixes `X`
  have hpolX : Tendsto (fun s => pol F (w s)) (𝓝[<] 1) (𝓝 X) := by
    intro N hN
    obtain ⟨ε, hε, hNε⟩ := exists_hgt_lt_subset F hN
    rw [mem_map]
    filter_upwards [hw0.eventually (isOpen_Iio.mem_nhds hε), hev₁] with s h1 h2
    refine hNε _ ?_
    have := hgt_pol F (Ioo_subset_Icc_self (hg s h2).1) (w s).2
    rw [show ((w s).1, (w s).2) = w s from rfl] at this
    rw [this]; exact h1
  have hgX : g • X = X := by
    rw [← hgt_eq_zero_iff F]
    have h1 : Tendsto (fun s => hgt F (g • pol F (w s))) (𝓝[<] 1) (𝓝 (hgt F (g • X))) :=
      (((continuous_hgt F).comp (continuous_const_smul g)).tendsto X).comp hpolX
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (hgt_mem F _).1
    rw [zero_add]
    refine lt_of_le_of_lt (le_of_tendsto h1 ?_) (half_lt_self hε)
    filter_upwards [hmem (min (ε / 2) δ) (lt_min (half_pos hε) hQ.δ_pos) (min_le_right _ _), hev₁]
      with s ⟨v, hv, hvJ⟩ hs
    obtain ⟨-, O, -, hwO, f, -, hfO⟩ := hg s hs
    obtain ⟨a1, a2, a3⟩ := hfO _ hwO
    have := ((hQ.eq_iff _ _ a1 ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩).1 (a2.trans hvJ.symm)).1
    rw [← a3]
    have h3 := hgt_pol F (Ioo_subset_Icc_self (hQ.lt_pi a1)) (f (w s)).2
    rw [show ((f (w s)).1, (f (w s)).2) = f (w s) from rfl] at h3
    rw [h3, this]
    exact (hv.2.trans_le (min_le_left _ _)).le
  have hgΓ : ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (X : 𝕄) = X := by
    have h := coe_smul_eq F hgX
    exact h
  obtain ⟨c₀, hc₀⟩ := exists_smul_pol_eq F ⟨g, hgΓ⟩
  -- near one point of the path `J` is `Q` up to a shift
  obtain ⟨hπ, O, hO, hwO, f, hf, hfO⟩ := hg s₁ ⟨le_rfl, hs₁⟩
  obtain ⟨a1, a2, a3⟩ := hfO _ hwO
  have hread : ∀ u ∈ O, pol F (f u) = pol F (u.1, u.2 + c₀) := fun u hu => by
    rw [(hfO u hu).2.2]; exact hc₀ u.1 u.2
  obtain ⟨e1, n, e2⟩ := (pol_eq_pol_iff F (hQ.lt_pi a1)
    (show ((w s₁).1, (w s₁).2 + c₀).1 ∈ Icc 0 Real.pi from Ioo_subset_Icc_self hπ)).1
    (hread _ hwO)
  set c := c₀ + n * (2 * Real.pi) with hc
  refine ⟨c, ?_⟩
  have hsh : Continuous fun v : ℝ × ℝ => (v.1, v.2 + c) :=
    continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hloc : J =ᶠ[𝓝 (w s₁)] fun v => Q (v.1, v.2 + c) := by
    have h1 : ∀ᶠ u in 𝓝 (w s₁), f u = (u.1, u.2 + c) := by
      refine eventually_eq_of_pol_eq F (hf.continuousAt (hO.mem_nhds hwO)) hsh.continuousAt
        (Prod.ext e1 ?_) (hQ.lt_pi a1) ?_
      · rw [e2, hc]; ring
      · filter_upwards [hO.mem_nhds hwO] with u hu
        rw [hread u hu, hc, ← add_assoc, pol_add_int]
    filter_upwards [h1, hO.mem_nhds hwO] with u h2 h3
    rw [← h2, (hfO u h3).2.1]
  exact eqOn_of_reads hWc (fun v hv => hQ.lt_pi (hW v hv)) hJ
    (fun v hv => (hQ.reads (v.1, v.2 + c) (hW v hv)).shift)
    (hwW s₁ (hsub ⟨le_rfl, hs₁⟩)) hloc

/-- A radial map tends to `x` with the height, whatever the angle. -/
theorem ConePolar.exists_forall_mem (hQ : ConePolar A x F θ δ Q) {W : Set (ℝ × ℝ)} {c : ℝ}
    (hJ : ∀ v ∈ W, J v = Q (v.1, v.2 + c)) (hW : ∀ v ∈ W, 0 < v.1) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ ε, 0 < ε ∧ ∀ v ∈ W, v.1 < ε → J v ∈ N := by
  obtain ⟨ε, hε, -, h⟩ := hQ.small N hN
  exact ⟨ε, hε, fun v hv hvε => by rw [hJ v hv]; exact h _ ⟨hW v hv, hvε⟩⟩

/-- A radial map is injective on a set of directions of total angle `< θ`. -/
theorem ConePolar.injOn (hQ : ConePolar A x F θ δ Q) {W : Set (ℝ × ℝ)} {c : ℝ}
    (hW : ∀ v ∈ W, v.1 ∈ Ioo 0 δ) (hJ : ∀ v ∈ W, J v = Q (v.1, v.2 + c))
    (hθ : ∀ v ∈ W, ∀ v' ∈ W, |v.2 - v'.2| < θ) : InjOn J W := by
  intro v hv v' hv' h
  rw [hJ v hv, hJ v' hv'] at h
  obtain ⟨h1, n, h2⟩ := (hQ.eq_iff (v.1, v.2 + c) (v'.1, v'.2 + c) (hW v hv) (hW v' hv')).1 h
  simp only at h1 h2
  have h3 := hθ v hv v' hv'
  rw [show v.2 - v'.2 = n * θ by linarith, abs_mul, abs_of_pos hQ.θ_pos] at h3
  have hn : n = 0 := by
    have : |(n : ℝ)| < 1 := by by_contra hc; push Not at hc; nlinarith [hQ.θ_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hn] at h2
  exact Prod.ext h1 (by simpa using h2)

/-- **The radial lemma, read in the link** (the evidence of T-bbs-cone-recut: « Near X, j is radial: read in
the link, j is G • with G X = p »). Let `x` have the link `C` at `p̄`, `p = C.pt ∈ ℍ²_b`, through the chart
`φ` onto an open set of `𝔢(L)`; let `X ∈ ℍ²_b` and let `j` be an HS-map on an open set `S`. There is a
radius `δ` such that for every **connected** set `W` of polar parameters `(t, φ)` about `X` with
`0 < t < δ` and `pol F (t, φ) ∈ S`, if `j → x` along **one** path of `W` whose height tends to `0`, then:
(1) `j` maps the points of `W` to `φ.source`, and near each of them every cone chart of `𝔢(L)` reads
`φ ∘ j` as one `G ∈ SO₀(1,2)` with `G X = p`; (2) `j → x` with the height, uniformly on `W`;
(3) if the angles of `W` differ by less than the cone angle, `j` is injective on `W`. -/
theorem radial [T2Space M] {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (BiSusp L)} (hx : x ∈ φ.source) (hφ : A.IsIso Δ.suspStructure φ)
    (h0 : BiSusp.ht (φ x) = 0) {b : Bool} (hC : C.pt ∈ HS.piece 2 (hypPiece b))
    (hX : X ∈ HS.piece 2 (hypPiece b)) (F : TFrame X) {S : Set (HS 2)} (hS : IsOpen S)
    {j : HS 2 → M} (hj : IsHSMap A S j) :
    ∃ δ, 0 < δ ∧ δ ≤ Real.pi ∧ ∀ W : Set (ℝ × ℝ), IsPreconnected W →
      (∀ v ∈ W, v.1 ∈ Ioo 0 δ ∧ pol F v ∈ S) → ∀ w : ℝ → ℝ × ℝ, ContinuousOn w (Ico 0 1) →
      (∀ s ∈ Ico (0 : ℝ) 1, w s ∈ W) → Tendsto (fun s => (w s).1) (𝓝[<] 1) (𝓝 0) →
      Tendsto (fun s => j (pol F (w s))) (𝓝[<] 1) (𝓝 x) →
      (∀ v ∈ W, j (pol F v) ∈ φ.source ∧ ∀ e ∈ Δ.suspAtlas, φ (j (pol F v)) ∈ e.source →
        ∃ G : Causal.Flat.lorentz 2, G • X = C.pt ∧ ∀ᶠ σ in 𝓝 (pol F v), e (φ (j σ)) = G • σ) ∧
      (∀ N ∈ 𝓝 x, ∃ ε, 0 < ε ∧ ∀ v ∈ W, v.1 < ε → j (pol F v) ∈ N) ∧
      ((∀ v ∈ W, ∀ v' ∈ W, |v.2 - v'.2| < C.coneAngle) → InjOn (fun v => j (pol F v)) W) := by
  haveI := C.nonempty
  obtain ⟨F₀⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece hC)
  have hsg : sg F₀ = sg F := by rw [sg_eq F hX, sg_eq F₀ hC]
  obtain ⟨Q, hQ, hQr⟩ := exists_conePolar_susp Δ F₀
  rw [← BiSusp.eq_north_of_ht h0] at hQ
  obtain ⟨δ, hδ, hδπ, hQt, hQ'⟩ := hQ.symm_comp hφ hx
  have hQF := hQ'.frame hsg.symm
  refine ⟨δ, hδ, hδπ, fun W hWc hW w hw hwW hw0 hwx => ?_⟩
  have hJ : ∀ v ∈ W, Reads A F (fun v => j (pol F v)) v := fun v hv =>
    reads_of_isHSMap hj hS (hW v hv).2
  obtain ⟨c, hcn⟩ := hQF.radial hWc (fun v hv => (hW v hv).1) hJ hw hwW hw0 hwx
  have hc : ∀ v ∈ W, j (pol F v) = φ.symm (Q (v.1, v.2 + c)) := fun v hv => (hcn v hv).self_of_nhds
  refine ⟨fun v hv => ?_, fun N hN => hQF.exists_forall_mem hc (fun v hv => (hW v hv).1.1) hN,
    fun hθ => hQF.injOn (fun v hv => (hW v hv).1) hc hθ⟩
  have hvc : (v.1, v.2 + c).1 ∈ Ioo 0 δ := (hW v hv).1
  have hvπ : v.1 ∈ Ioo 0 Real.pi := hQF.lt_pi (hW v hv).1
  have hcv : j (pol F v) = φ.symm (Q (v.1, v.2 + c)) := hc v hv
  have hsrc : j (pol F v) ∈ φ.source := by
    rw [hcv]; exact φ.map_target (hQt _ hvc)
  refine ⟨hsrc, fun e he hve => ?_⟩
  have hval : φ (j (pol F v)) = Q (v.1, v.2 + c) := by rw [hcv, φ.right_inv (hQt _ hvc)]
  obtain ⟨g, hg⟩ := hQr (v.1, v.2 + c) hvπ e he (hval ▸ hve)
  have hsh : ContinuousAt (fun u : ℝ × ℝ => (u.1, u.2 + c)) v :=
    (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousAt
  refine ⟨(g : Causal.Flat.lorentz 2) * (rot F₀ c * (F₀.A * F.A⁻¹)), ?_, ?_⟩
  · have h1 : (F₀.A * F.A⁻¹) • X = C.pt := by
      have := smul_pol F F₀ hsg (0, 0)
      rwa [pol_zero, pol_zero] at this
    rw [mul_smul, mul_smul, h1, rot_smul_self]
    have h2 := (hgt_eq_zero_iff F₀ (y := (g : Causal.Flat.lorentz 2) • C.pt)).1
      ((hgt_gammaP F₀ g C.pt).trans ((hgt_eq_zero_iff F₀).2 rfl))
    exact h2
  · rw [← map_pol_nhds F hvπ, eventually_map]
    filter_upwards [hcn v hv, hsh.eventually hg,
      (continuous_fst.continuousAt (x := v)).preimage_mem_nhds (isOpen_Ioo.mem_nhds (hW v hv).1)]
      with u a1 a2 a3
    rw [a1, φ.right_inv (hQt (u.1, u.2 + c) a3), a2, mul_smul, mul_smul, smul_pol F F₀ hsg,
      rot_smul_pol]

end Radial

/-! ## 5. The widening of a sector -/

/-- **The widening of the arc `[a, b]` by `2π − θ`**: a homeomorphism `H` of `ℝ`, increasing, the
identity on `[b − θ, a]`, the translation by `2π − θ` on `[b, a + θ]`, with `H (u + θ) = H u + 2π`. -/
theorem exists_widen {θ a b : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 2 * Real.pi) (hab : a < b)
    (hba : b < a + θ) : ∃ H : ℝ ≃ₜ ℝ, StrictMono H ∧
      (∀ (u : ℝ) (n : ℤ), H (u + n * θ) = H u + n * (2 * Real.pi)) ∧
      (∀ u ∈ Icc (b - θ) a, H u = u) ∧ ∀ u ∈ Icc b (a + θ), H u = u + (2 * Real.pi - θ) := by
  have hba0 : 0 < b - a := sub_pos.2 hab
  set k : ℝ → ℝ := fun r => min 1 (θ * r / (b - a)) with hk
  have hkc : Continuous k :=
    continuous_const.min ((continuous_const.mul continuous_id).div_const _)
  have hkm : Monotone k := fun r r' h => min_le_min le_rfl (by gcongr)
  have hk0 : k 0 = 0 := by simp [hk]
  have hk1 : ∀ r, (b - a) / θ ≤ r → k r = 1 := fun r hr => by
    refine min_eq_left ?_
    rw [le_div_iff₀ hba0, one_mul]
    rwa [div_le_iff₀ hθ0, mul_comm] at hr
  have hlt1 : (b - a) / θ < 1 := by rw [div_lt_one hθ0]; linarith
  set Γ : ℝ → ℝ := fun v => ⌊v⌋ + k (Int.fract v) with hΓ
  have hΓc : Continuous Γ := by
    have h1 : Continuous ((fun r => k r - r) ∘ Int.fract : ℝ → ℝ) :=
      ContinuousOn.comp_fract'' (hkc.sub continuous_id).continuousOn (by
        show k 0 - 0 = k 1 - 1
        rw [hk0, hk1 1 hlt1.le]; ring)
    have : Γ = fun v => v + ((fun r => k r - r) ∘ Int.fract) v := funext fun v => by
      simp only [hΓ, Function.comp_apply]
      linarith [Int.floor_add_fract v]
    rw [this]; exact continuous_id.add h1
  have hΓm : Monotone Γ := fun v w hvw => by
    rcases (Int.floor_mono hvw).lt_or_eq with h | h
    · have h1 : (⌊v⌋ : ℝ) + 1 ≤ ⌊w⌋ := by exact_mod_cast h
      have h2 : k (Int.fract v) ≤ 1 := min_le_left _ _
      have h3 : 0 ≤ k (Int.fract w) := by
        rw [← hk0]; exact hkm (Int.fract_nonneg w)
      show (⌊v⌋ : ℝ) + _ ≤ (⌊w⌋ : ℝ) + _
      linarith
    · show (⌊v⌋ : ℝ) + _ ≤ (⌊w⌋ : ℝ) + _
      rw [h]
      refine add_le_add le_rfl (hkm ?_)
      have := Int.floor_add_fract v; have := Int.floor_add_fract w
      rw [h] at *; linarith
  have hΓn : ∀ (v : ℝ) (n : ℤ), Γ (v + n) = Γ v + n := fun v n => by
    simp only [hΓ, Int.floor_add_intCast, Int.fract_add_intCast]; push_cast; ring
  set κ := 2 * Real.pi - θ with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; linarith
  set H₀ : ℝ → ℝ := fun u => u + κ * Γ ((u - a) / θ) with hH₀
  have hH₀c : Continuous H₀ := continuous_id.add
    (continuous_const.mul (hΓc.comp ((continuous_id.sub continuous_const).div_const _)))
  have hH₀n : ∀ (u : ℝ) (n : ℤ), H₀ (u + n * θ) = H₀ u + n * (2 * Real.pi) := fun u n => by
    simp only [hH₀]
    rw [show (u + n * θ - a) / θ = (u - a) / θ + n by field_simp; ring, hΓn, hκ]; ring
  have hH₀m : StrictMono H₀ := fun u u' h => by
    have : Γ ((u - a) / θ) ≤ Γ ((u' - a) / θ) := hΓm (by gcongr)
    show u + _ < u' + _
    have := mul_le_mul_of_nonneg_left this hκ0
    linarith
  have hsj := (strictMono_surjective_of_add hθ0 (d := 2 * Real.pi) (by positivity) hH₀c
    hH₀m.injective (fun s => by simpa using hH₀n s 1)).2
  refine ⟨(StrictMono.orderIsoOfSurjective H₀ hH₀m hsj).toHomeomorph, hH₀m, hH₀n, ?_, ?_⟩
  · intro u hu
    show H₀ u = u
    have : Γ ((u - a) / θ) = 0 := by
      rcases hu.2.lt_or_eq with h | h
      · have h1 : ⌊(u - a) / θ⌋ = -1 := by
          rw [Int.floor_eq_iff]; push_cast
          constructor
          · rw [le_div_iff₀ hθ0]; linarith [hu.1]
          · rw [div_lt_iff₀ hθ0]; linarith
        have h2 : Int.fract ((u - a) / θ) = (u - a) / θ + 1 := by
          rw [Int.fract, h1]; push_cast; ring
        show (⌊(u - a) / θ⌋ : ℝ) + _ = 0
        rw [h1, h2, hk1]
        · push_cast; ring
        · rw [div_le_iff₀ hθ0, add_mul, div_mul_cancel₀ _ hθ0.ne']; linarith [hu.1]
      · rw [h]; simp [hΓ, hk0]
    simp only [hH₀, this, mul_zero, add_zero]
  · intro u hu
    show H₀ u = _
    have : Γ ((u - a) / θ) = 1 := by
      rcases hu.2.lt_or_eq with h | h
      · have h1 : ⌊(u - a) / θ⌋ = 0 := by
          rw [Int.floor_eq_iff]; push_cast
          constructor
          · exact div_nonneg (by linarith [hu.1]) hθ0.le
          · rw [zero_add, div_lt_one hθ0]; linarith
        have h2 : Int.fract ((u - a) / θ) = (u - a) / θ := by
          rw [Int.fract, h1]; push_cast; ring
        show (⌊(u - a) / θ⌋ : ℝ) + _ = 1
        rw [h1, h2, hk1]
        · push_cast; ring
        · gcongr; exact hu.1
      · rw [h, add_sub_cancel_left, div_self hθ0.ne']; simp [hΓ, hk0]
    simp only [hH₀, this, mul_one]

/-! ## 6. Sectors, and charts given by a local homeomorphism -/

section Sector

variable {X : HS 2} (F : TFrame X)

/-- **The sector `S(I, t)`**: the points of height in `]0, t[` with direction in the arc `I` (given by
its angles in the frame `F`). -/
def sector (I : Set ℝ) (t : ℝ) : Set (HS 2) := pol F '' (Ioo 0 t ×ˢ I)

theorem isOpen_sector {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ≤ Real.pi) :
    IsOpen (sector F I t) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨v, hv, rfl⟩
  rw [← map_pol_nhds F ⟨hv.1.1, hv.1.2.trans_le ht⟩]
  exact image_mem_map ((isOpen_Ioo.prod hI).mem_nhds hv)

theorem injOn_pol {I : Set ℝ} {t : ℝ} (ht : t ≤ Real.pi)
    (hI : ∀ φ ∈ I, ∀ φ' ∈ I, |φ - φ'| < 2 * Real.pi) : InjOn (pol F) (Ioo 0 t ×ˢ I) := by
  intro v hv v' hv' h
  obtain ⟨h1, n, h2⟩ := (pol_eq_pol_iff F ⟨hv.1.1, hv.1.2.trans_le ht⟩
    ⟨hv'.1.1.le, (hv'.1.2.trans_le ht).le⟩).1 h
  have h3 := hI _ hv.2 _ hv'.2
  rw [show v.2 - v'.2 = n * (2 * Real.pi) by linarith, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h3
  have hn : n = 0 := by
    have : |(n : ℝ)| < 1 := by by_contra hc; push Not at hc; nlinarith [Real.pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hn] at h2
  exact Prod.ext h1 (by simpa using h2)

/-- The polar coordinates after an increasing change of the angle and a shift. -/
theorem map_pol_comp_nhds (H : ℝ ≃ₜ ℝ) (d : ℝ) {v : ℝ × ℝ} (hv : v.1 ∈ Ioo 0 Real.pi) :
    map (fun w : ℝ × ℝ => pol F (w.1, H (w.2 + d))) (𝓝 v) = 𝓝 (pol F (v.1, H (v.2 + d))) := by
  have h := ((Homeomorph.refl ℝ).prodCongr ((Homeomorph.addRight d).trans H)).map_nhds_eq v
  have h2 : ((Homeomorph.refl ℝ).prodCongr ((Homeomorph.addRight d).trans H)) v =
      (v.1, H (v.2 + d)) := rfl
  rw [h2] at h
  rw [← map_pol_nhds F (v := (v.1, H (v.2 + d))) hv, ← h, Filter.map_map]
  rfl

end Sector

/-- An injective map of an open set that carries neighbourhoods to neighbourhoods is a chart. -/
theorem exists_chart_of_map_nhds {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [Nonempty M]
    {Ω : Set M} (hΩ : IsOpen Ω) {f : M → N} (hi : InjOn f Ω)
    (hf : ∀ m ∈ Ω, map f (𝓝 m) = 𝓝 (f m)) :
    ∃ e : OpenPartialHomeomorph M N, e.source = Ω ∧ e.target = f '' Ω ∧ ∀ m, e m = f m := by
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f Ω)
    (fun m hm => ContinuousAt.continuousWithinAt (hf m hm).le) ?_ hΩ, rfl, rfl, fun _ => rfl⟩
  rw [isOpenMap_iff_nhds_le]
  rintro ⟨m, hm'⟩
  have hm : m ∈ Ω := hm'
  show 𝓝 (f m) ≤ map (Ω.restrict f) (𝓝 ⟨m, hm⟩)
  have : map (Ω.restrict f) (𝓝 ⟨m, hm⟩) = map f (𝓝 m) := by
    rw [Set.restrict_eq, ← Filter.map_map, ← nhdsWithin_eq_map_subtype_coe hm, hΩ.nhdsWithin_eq hm]
  rw [this, hf m hm]

theorem map_nhds_of_param {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {f : M → N} {J : ℝ × ℝ → M} {R : ℝ × ℝ → N} {v : ℝ × ℝ} (h : ∀ᶠ w in 𝓝 v, f (J w) = R w)
    (hJ : map J (𝓝 v) = 𝓝 (J v)) (hR : map R (𝓝 v) = 𝓝 (R v)) : map f (𝓝 (J v)) = 𝓝 (f (J v)) := by
  rw [← hJ, Filter.map_map, map_congr (show f ∘ J =ᶠ[𝓝 v] R from h), hR, h.self_of_nhds]

/-! ## 7. Re-cutting, on `M` -/

section Recut

variable {M : Type*} [TopologicalSpace M] {X : HS 2} {A : SingularHSStructure M} {F : TFrame X}

/-- If `f ∘ J` is read near `v` by an element of `SO₀(1,2)`, then so is `f` in the charts of `A`. -/
theorem Reads.transfer {J : ℝ × ℝ → M} {v : ℝ × ℝ} (hv : v.1 ∈ Ioo 0 Real.pi) (h : Reads A F J v)
    {f : M → HS 2} {k : Causal.Flat.lorentz 2} (hf : ∀ᶠ w in 𝓝 v, f (J w) = k • pol F w)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hve : J v ∈ e.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 (J v), f y = g • e y := by
  obtain ⟨g, hg⟩ := h.read e he hve
  refine ⟨k * g⁻¹, ?_⟩
  rw [← h.map_nhds hv, eventually_map]
  filter_upwards [hf, hg] with w a b
  rw [a, b, mul_smul, inv_smul_smul]

variable {x : M} {θ δ : ℝ} {Q : ℝ × ℝ → M}

/-- **The re-cut structure on `M`**, whose singular set is `(𝒮 ∖ {x}) ∪ K`: the charts of `A` off the
closed sector, one chart on the open sector where the angle is widened, and one chart at `x`. -/
theorem exists_recut [T2Space M] (hQ : ConePolar A x F θ δ Q)
    {a' a b b' : ℝ} (ha : a' < a) (hab : a < b) (hb : b < b') (hα : b' - a' < θ)
    {t₁ t₂ : ℝ} (h0 : 0 < t₁) (h12 : t₁ < t₂) (h2 : t₂ < Real.pi)
    {J : ℝ × ℝ → M} (hJ : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', Reads A F J v)
    (hinj : InjOn J (Ioo 0 t₂ ×ˢ Ioo a' b')) {c : ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ t₁)
    (ht₀δ : t₀ ≤ δ)
    (hrad : ∀ v ∈ Ioo 0 t₀ ×ˢ Ioo a' b', J v = Q (v.1, v.2 + c))
    {H : ℝ ≃ₜ ℝ} (hHn : ∀ (u : ℝ) (n : ℤ), H (u + n * θ) = H u + n * (2 * Real.pi))
    (hH2 : ∀ u ∈ Icc b (a + θ), H u = u + (2 * Real.pi - θ)) :
    IsClosed (insert x (J '' (Ioc 0 t₁ ×ˢ Icc a b))) ∧ IsCompact (J '' ({t₁} ×ˢ Icc a b)) ∧
    ∃ (B : SingularHSStructure M) (Ψ Θ : OpenPartialHomeomorph M (HS 2)),
      B.sing = (A.sing \ {x}) ∪ J '' ({t₁} ×ˢ Icc a b) ∧
      (∀ m ∉ insert x (J '' (Ioc 0 t₁ ×ˢ Icc a b)), ∀ e ∈ B.atlas, m ∈ e.source →
        ∀ e' ∈ A.atlas, m ∈ e'.source → ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 m, e y = g • e' y) ∧
      Ψ ∈ B.atlas ∧ Ψ.source = J '' (Ioo 0 t₁ ×ˢ Ioo a' b') ∧
      Ψ.target = (fun v : ℝ × ℝ => pol F (v.1, H v.2)) '' (Ioo 0 t₁ ×ˢ Ioo a' b') ∧
      (∀ v ∈ Ioo 0 t₁ ×ˢ Ioo a' b', Ψ (J v) = pol F (v.1, H v.2)) ∧
      Θ ∈ B.atlas ∧ x ∈ Θ.source ∧ Θ x = X := by
  classical
  haveI : Nonempty M := ⟨x⟩
  have hπ := Real.pi_pos
  have hIcc : Icc a b ⊆ Ioo a' b' := Icc_subset_Ioo ha hb
  have h12' : Ioo 0 t₁ ⊆ Ioo 0 t₂ := Ioo_subset_Ioo_right h12.le
  have hIoc : Ioc 0 t₁ ⊆ Ioo 0 t₂ := fun t ht => ⟨ht.1, ht.2.trans_lt h12⟩
  have hD2π : ∀ {v : ℝ × ℝ}, v ∈ Ioo 0 t₂ ×ˢ Ioo a' b' → v.1 ∈ Ioo 0 Real.pi :=
    fun hv => ⟨hv.1.1, hv.1.2.trans h2⟩
  have hreg : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', J v ≠ x := fun v hv h =>
    (hJ v hv).reg (h ▸ hQ.mem_sing)
  have hQreg : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 δ → Q v ≠ x := fun v hv h =>
    (hQ.reads v hv).reg (h ▸ hQ.mem_sing)
  have hJc : ContinuousOn J (Ioo 0 t₂ ×ˢ Ioo a' b') := fun v hv =>
    (hJ v hv).cont.continuousWithinAt
  -- the closed sector and the arc are compact
  set F0 : Set M := insert x (J '' (Ioc 0 t₁ ×ˢ Icc a b)) with hF0
  set K : Set M := J '' ({t₁} ×ˢ Icc a b) with hK
  have hKc : IsCompact K := (isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
    (hJc.mono (prod_mono (singleton_subset_iff.2 ⟨h0, h12⟩) hIcc))
  have hKF : K ⊆ F0 := by
    rintro _ ⟨v, hv, rfl⟩
    refine Or.inr ⟨v, ⟨?_, hv.2⟩, rfl⟩
    rw [mem_singleton_iff.1 hv.1]; exact ⟨h0, le_rfl⟩
  have hF0c : IsClosed F0 := by
    set J₀ : ℝ × ℝ → M := fun v => if v.1 ≤ 0 then x else J v with hJ₀
    have h1 : ContinuousOn J₀ (Icc 0 t₁ ×ˢ Icc a b) := by
      intro v hv
      rcases hv.1.1.lt_or_eq with h | h
      · refine ContinuousAt.continuousWithinAt ?_
        refine ((hJ v ⟨⟨h, hv.1.2.trans_lt h12⟩, hIcc hv.2⟩).cont).congr ?_
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds h)]
          with w hw
        exact (if_neg (not_le.2 hw)).symm
      · have hv0 : J₀ v = x := if_pos h.symm.le
        rw [ContinuousWithinAt, hv0]
        intro N hN
        rw [mem_map]
        obtain ⟨ε, hε, -, hsub⟩ := hQ.small N hN
        have hm : {w : ℝ × ℝ | w.1 < min ε t₀} ∈ 𝓝 v :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds (by
            show v.1 < _; rw [← h]; exact lt_min hε ht₀)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hm, self_mem_nhdsWithin] with w hw hwD
        show (if w.1 ≤ 0 then x else J w) ∈ N
        split_ifs with hc
        · exact mem_of_mem_nhds hN
        · have hw0 := not_le.1 hc
          rw [hrad w ⟨⟨hw0, lt_of_lt_of_le hw (min_le_right _ _)⟩, hIcc hwD.2⟩]
          exact hsub _ ⟨hw0, lt_of_lt_of_le hw (min_le_left _ _)⟩
    have h3 : F0 = J₀ '' (Icc 0 t₁ ×ˢ Icc a b) := by
      ext m
      constructor
      · rintro (rfl | ⟨v, hv, rfl⟩)
        · exact ⟨(0, a), ⟨⟨le_rfl, h0.le⟩, ⟨le_rfl, hab.le⟩⟩, if_pos le_rfl⟩
        · exact ⟨v, ⟨⟨hv.1.1.le, hv.1.2⟩, hv.2⟩, if_neg (not_le.2 hv.1.1)⟩
      · rintro ⟨v, hv, rfl⟩
        show (if v.1 ≤ 0 then x else J v) ∈ F0
        split_ifs with hc
        · exact Or.inl rfl
        · exact Or.inr ⟨v, ⟨⟨not_le.1 hc, hv.1.2⟩, hv.2⟩, rfl⟩
    rw [h3]
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn h1).isClosed
  refine ⟨hF0c, hKc, ?_⟩
  -- a radius below which the chart at `x` meets the closed sector only near `X`
  obtain ⟨t₃, ht₃, ht₃0, hsm⟩ : ∃ t₃, 0 < t₃ ∧ t₃ ≤ t₀ ∧ ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 t₃ →
      Q v ∉ J '' (Icc (t₀ / 2) t₁ ×ˢ Icc a b) := by
    have hsubD : Icc (t₀ / 2) t₁ ×ˢ Icc a b ⊆ Ioo 0 t₂ ×ˢ Ioo a' b' :=
      prod_mono (fun t ht => ⟨(half_pos ht₀).trans_le ht.1, ht.2.trans_lt h12⟩) hIcc
    have hc : IsClosed (J '' (Icc (t₀ / 2) t₁ ×ˢ Icc a b)) :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hJc.mono hsubD)).isClosed
    have hx : (J '' (Icc (t₀ / 2) t₁ ×ˢ Icc a b))ᶜ ∈ 𝓝 x := hc.isOpen_compl.mem_nhds (by
      rintro ⟨v, hv, h⟩; exact hreg v (hsubD hv) h)
    obtain ⟨ε, hε, -, hsub⟩ := hQ.small _ hx
    exact ⟨min ε t₀, lt_min hε ht₀, min_le_right _ _,
      fun v hv => hsub v ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩⟩
  have ht₃δ : t₃ ≤ δ := ht₃0.trans ht₀δ
  have hsmF : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 t₃ → Q v ∈ F0 →
      ∃ w ∈ Ioo 0 (t₀ / 2) ×ˢ Icc a b, J w = Q v := fun v hv h => by
    rcases h with h | ⟨w, hw, h⟩
    · exact absurd h (hQreg v ⟨hv.1, hv.2.trans_le ht₃δ⟩)
    · refine ⟨w, ⟨⟨hw.1.1, not_le.1 fun hc => ?_⟩, hw.2⟩, h⟩
      exact hsm v hv ⟨w, ⟨⟨hc, hw.1.2⟩, hw.2⟩, h⟩
  have hsmK : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 t₃ → Q v ∉ K := fun v hv h => by
    obtain ⟨w, hw, h⟩ := h
    refine hsm v hv ⟨w, ⟨?_, hw.2⟩, h⟩
    rw [mem_singleton_iff.1 hw.1]; exact ⟨by linarith, le_rfl⟩
  -- `H` is locally a translation off the closed arc
  have hHloc : ∀ u : ℝ, (∀ n : ℤ, u + n * θ ∉ Icc a b) → ∃ d : ℝ, ∀ᶠ u' in 𝓝 u, H u' = u' + d := by
    intro u hu
    set n : ℤ := ⌊(u - a) / θ⌋
    have h1 : (n : ℝ) * θ ≤ u - a := by
      rw [← le_div_iff₀ hQ.θ_pos]; exact Int.floor_le _
    have h3 : u - a < (n + 1) * θ := by
      rw [← div_lt_iff₀ hQ.θ_pos]; exact Int.lt_floor_add_one _
    have h4 := hu (-n)
    push_cast at h4
    have h5 : b < u - n * θ := by
      by_contra hc; push Not at hc
      exact h4 ⟨by linarith, by linarith⟩
    refine ⟨2 * Real.pi - θ + n * (2 * Real.pi) - n * θ, ?_⟩
    have hcs : Continuous fun u' : ℝ => u' - n * θ := continuous_id.sub continuous_const
    have ho : IsOpen {u' : ℝ | b < u' - n * θ ∧ u' - n * θ < a + θ} :=
      (isOpen_lt continuous_const hcs).inter (isOpen_lt hcs continuous_const)
    filter_upwards [ho.mem_nhds ⟨h5, by linarith⟩] with u' hu'
    have := hHn (u' - n * θ) n
    rw [sub_add_cancel] at this
    rw [this, hH2 _ ⟨hu'.1.le, hu'.2.le⟩]; ring
  have hnotI : ∀ φ ∈ Ioo a' b', φ ∉ Icc a b → ∀ n : ℤ, φ + n * θ ∉ Icc a b := by
    intro φ hφ hφI n hn
    have hθ0 := hQ.θ_pos
    rcases lt_trichotomy n 0 with h | h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [hφ.2, hn.1]
    · rw [h] at hn; simp at hn; exact hφI hn
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [hφ.1, hn.2]
  -- the chart on the open sector
  set Ω₂ : Set M := J '' (Ioo 0 t₁ ×ˢ Ioo a' b') with hΩ₂
  have hsub12 : Ioo 0 t₁ ×ˢ Ioo a' b' ⊆ Ioo 0 t₂ ×ˢ Ioo a' b' := prod_mono h12' le_rfl
  have hD1o : IsOpen (Ioo 0 t₁ ×ˢ Ioo a' b') := isOpen_Ioo.prod isOpen_Ioo
  have hΩ₂o : IsOpen Ω₂ := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨v, hv, rfl⟩
    rw [← (hJ v (hsub12 hv)).map_nhds (hD2π (hsub12 hv))]
    exact image_mem_map (hD1o.mem_nhds hv))
  set f₂ : M → HS 2 := fun m => if h : ∃ v ∈ Ioo 0 t₁ ×ˢ Ioo a' b', J v = m then
    pol F (h.choose.1, H h.choose.2) else X with hf₂
  have hf₂J : ∀ v ∈ Ioo 0 t₁ ×ˢ Ioo a' b', f₂ (J v) = pol F (v.1, H v.2) := fun v hv => by
    have h : ∃ w ∈ Ioo 0 t₁ ×ˢ Ioo a' b', J w = J v := ⟨v, hv, rfl⟩
    have he : h.choose = v := hinj (hsub12 h.choose_spec.1) (hsub12 hv) h.choose_spec.2
    show dite _ _ _ = _
    rw [dif_pos h, he]
  have hf₂i : InjOn f₂ Ω₂ := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hf₂J v hv, hf₂J w hw] at h
    obtain ⟨e1, n, e2⟩ := (pol_eq_pol_iff F (v := (v.1, H v.2)) (v' := (w.1, H w.2))
      (hD2π (v := v) (hsub12 hv)) (Ioo_subset_Icc_self (hD2π (v := w) (hsub12 hw)))).1 h
    simp only at e1 e2
    rw [← hHn] at e2
    have e3 := H.injective e2
    have hn : n = 0 := by
      have h1 : |(n : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hv.2.1, hv.2.2, hw.2.1, hw.2.2, hQ.θ_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hn] at e3
    exact congrArg J (Prod.ext e1 (by simpa using e3))
  obtain ⟨Ψ, hΨs, hΨt, hΨ⟩ := exists_chart_of_map_nhds hΩ₂o hf₂i (by
    rintro _ ⟨v, hv, rfl⟩
    refine map_nhds_of_param (R := fun w : ℝ × ℝ => pol F (w.1, H (w.2 + 0))) ?_
      ((hJ v (hsub12 hv)).map_nhds (hD2π (hsub12 hv)))
      (map_pol_comp_nhds F H 0 (hD2π (hsub12 hv)))
    filter_upwards [hD1o.mem_nhds hv] with w hw
    rw [hf₂J w hw, add_zero])
  -- the chart at `x`
  set Ω₃ : Set M := insert x (Q '' {v : ℝ × ℝ | v.1 ∈ Ioo 0 t₃}) with hΩ₃
  have hD3o : IsOpen {v : ℝ × ℝ | v.1 ∈ Ioo 0 t₃} := isOpen_Ioo.preimage continuous_fst
  have h3δ : ∀ {v : ℝ × ℝ}, v.1 ∈ Ioo 0 t₃ → v.1 ∈ Ioo 0 δ := fun hv => ⟨hv.1, hv.2.trans_le ht₃δ⟩
  have hQn : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 t₃ → map Q (𝓝 v) = 𝓝 (Q v) := fun v hv =>
    (hQ.reads v (h3δ hv)).map_nhds (hQ.lt_pi (h3δ hv))
  have hΩ₃o : IsOpen Ω₃ := isOpen_iff_mem_nhds.2 (by
    rintro _ (rfl | ⟨v, hv, rfl⟩)
    · exact hQ.nhds t₃ ht₃ ht₃δ
    · rw [← hQn v hv]
      exact mem_of_superset (image_mem_map (hD3o.mem_nhds hv)) (subset_insert _ _))
  set f₃ : M → HS 2 := fun m => if h : ∃ v : ℝ × ℝ, v.1 ∈ Ioo 0 t₃ ∧ Q v = m then
    pol F (h.choose.1, H (h.choose.2 + -c)) else X with hf₃
  have hf₃x : f₃ x = X := dif_neg (by
    rintro ⟨v, hv, h⟩; exact hQreg v (h3δ hv) h)
  have hf₃Q : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 t₃ → f₃ (Q v) = pol F (v.1, H (v.2 + -c)) := fun v hv => by
    have h : ∃ w : ℝ × ℝ, w.1 ∈ Ioo 0 t₃ ∧ Q w = Q v := ⟨v, hv, rfl⟩
    obtain ⟨e1, n, e2⟩ := (hQ.eq_iff _ _ (h3δ h.choose_spec.1) (h3δ hv)).1 h.choose_spec.2
    show dite _ _ _ = _
    rw [dif_pos h, e1, e2, show v.2 + n * θ + -c = v.2 + -c + n * θ by ring, hHn, pol_add_int]
  have hf₃i : InjOn f₃ Ω₃ := by
    have hne : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 t₃ → f₃ (Q v) ≠ X := fun v hv h => by
      rw [hf₃Q v hv, ← hgt_eq_zero_iff F,
        hgt_pol F (Ioo_subset_Icc_self (hQ.lt_pi (h3δ hv)))] at h
      exact hv.1.ne' h
    rintro _ (rfl | ⟨v, hv, rfl⟩) _ (rfl | ⟨w, hw, rfl⟩) h
    · rfl
    · exact absurd (h.symm.trans hf₃x) (hne w hw)
    · exact absurd (h.trans hf₃x) (hne v hv)
    · rw [hf₃Q v hv, hf₃Q w hw] at h
      obtain ⟨e1, n, e2⟩ := (pol_eq_pol_iff F (v := (v.1, H (v.2 + -c)))
        (v' := (w.1, H (w.2 + -c))) (hQ.lt_pi (h3δ hv))
        (Ioo_subset_Icc_self (hQ.lt_pi (h3δ hw)))).1 h
      simp only at e1 e2
      rw [← hHn] at e2
      exact (hQ.eq_iff v w (h3δ hv) (h3δ hw)).2 ⟨e1, n, by linarith [H.injective e2]⟩
  obtain ⟨Θ, hΘs, -, hΘ⟩ := exists_chart_of_map_nhds hΩ₃o hf₃i (by
    rintro _ (rfl | ⟨v, hv, rfl⟩)
    · rw [hf₃x]
      refine le_antisymm (fun N hN => ?_) (fun N hN => ?_)
      · obtain ⟨ε, hε, hsub⟩ := exists_hgt_lt_subset F hN
        rw [mem_map]
        refine mem_of_superset (hQ.nhds (min ε t₃) (lt_min hε ht₃) ((min_le_right _ _).trans ht₃δ)) ?_
        rintro _ (rfl | ⟨v, hv, rfl⟩)
        · show f₃ _ ∈ N
          rw [hf₃x]; exact mem_of_mem_nhds hN
        · have hv3 : v.1 ∈ Ioo 0 t₃ := ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩
          show f₃ _ ∈ N
          rw [hf₃Q v hv3]
          refine hsub _ ?_
          rw [hgt_pol F (Ioo_subset_Icc_self (hQ.lt_pi (h3δ hv3)))]
          exact hv.2.trans_le (min_le_left _ _)
      · have hN' := mem_map.1 hN
        obtain ⟨ε, hε, -, hsub⟩ := hQ.small _ hN'
        have hm : 0 < min ε t₃ := lt_min hε ht₃
        filter_upwards [(isOpen_lt (continuous_hgt F) continuous_const).mem_nhds
          (show hgt F X < min ε t₃ by rw [(hgt_eq_zero_iff F).2 rfl]; exact hm)] with y hy
        rcases (hgt_mem F y).1.lt_or_eq with h | h
        · obtain ⟨φ, hφ⟩ := exists_eq_pol F y
          have hv3 : hgt F y ∈ Ioo 0 t₃ := ⟨h, lt_of_lt_of_le hy (min_le_right _ _)⟩
          have h1 := hsub (hgt F y, H.symm φ + c) ⟨h, lt_of_lt_of_le hy (min_le_left _ _)⟩
          rw [mem_preimage, hf₃Q _ hv3, add_neg_cancel_right, H.apply_symm_apply, ← hφ] at h1
          exact h1
        · have h1 := mem_of_mem_nhds hN'
          rwa [mem_preimage, hf₃x, ← (hgt_eq_zero_iff F).1 h.symm] at h1
    · refine map_nhds_of_param (R := fun w : ℝ × ℝ => pol F (w.1, H (w.2 + -c))) ?_ (hQn v hv)
        (map_pol_comp_nhds F H (-c) (hQ.lt_pi (h3δ hv)))
      filter_upwards [hD3o.mem_nhds hv] with w hw
      exact hf₃Q w hw)
  -- off the closed sector every new chart is an element of `SO₀(1,2)` times the old ones
  set At : Set (OpenPartialHomeomorph M (HS 2)) :=
    {f | ∃ e ∈ A.atlas, f = e.restrOpen F0ᶜ hF0c.isOpen_compl} ∪ {Ψ, Θ} with hAt
  have hKL : ∀ m ∉ F0, ∀ e ∈ At, m ∈ e.source → ∀ e' ∈ A.atlas, m ∈ e'.source →
      ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 m, e y = g • e' y := by
    rintro m hm e (⟨e₀, he₀, rfl⟩ | rfl | rfl) hme e' he' hme'
    · rw [OpenPartialHomeomorph.restrOpen_source] at hme
      exact eventually_smul_eq_of_mem_gxGroupoid (A.compatible e' he' e₀ he₀) hme' hme.1
    · rw [hΨs] at hme
      obtain ⟨v, hv, rfl⟩ := hme
      have hvI : v.2 ∉ Icc a b := fun h =>
        hm (Or.inr ⟨v, ⟨⟨hv.1.1, hv.1.2.le⟩, h⟩, rfl⟩)
      obtain ⟨d, hd⟩ := hHloc v.2 (hnotI _ hv.2 hvI)
      refine (hJ v (hsub12 hv)).transfer (hD2π (hsub12 hv)) (k := rot F d) ?_ he' hme'
      filter_upwards [hD1o.mem_nhds hv, continuous_snd.continuousAt.eventually hd] with w hw h
      rw [hΨ, hf₂J w hw, h, ← rot_smul_pol]
    · rw [hΘs] at hme
      rcases hme with rfl | ⟨v, hv, rfl⟩
      · exact absurd (Or.inl rfl) hm
      have hvI : ∀ n : ℤ, v.2 + -c + n * θ ∉ Icc a b := fun n h => hm (Or.inr ?_)
      · obtain ⟨d, hd⟩ := hHloc (v.2 + -c) hvI
        refine (hQ.reads v (h3δ hv)).transfer (hQ.lt_pi (h3δ hv)) (k := rot F (d + -c)) ?_ he' hme'
        have hct : ContinuousAt (fun w : ℝ × ℝ => w.2 + -c) v :=
          (continuous_snd.add continuous_const).continuousAt
        filter_upwards [hD3o.mem_nhds hv, hct.eventually hd] with w hw h
        rw [hΘ, hf₃Q w hw, h, show w.2 + -c + d = w.2 + (d + -c) by ring, ← rot_smul_pol]
      · have hv0 : v.1 ∈ Ioo 0 t₀ := ⟨hv.1, hv.2.trans_le ht₃0⟩
        refine ⟨(v.1, v.2 + -c + n * θ), ⟨⟨hv.1, (hv0.2.trans_le ht₀1).le⟩, h⟩, ?_⟩
        rw [hrad (v.1, v.2 + -c + n * θ) ⟨hv0, hIcc h⟩]
        exact (hQ.eq_iff (v.1, v.2 + -c + n * θ + c) v (h3δ hv) (h3δ hv)).2 ⟨rfl, n, by ring⟩
  have hregs : ∀ e ∈ At, ∀ m ∈ e.source, m ∉ (A.sing \ {x}) ∪ K := by
    rintro e (⟨e₀, he₀, rfl⟩ | rfl | rfl) m hme
    · rw [OpenPartialHomeomorph.restrOpen_source] at hme
      have h1 : m ∈ support A.atlas := mem_support.2 ⟨e₀, he₀, hme.1⟩
      rw [A.support_eq] at h1
      rintro (h | h)
      · exact h1 h.1
      · exact hme.2 (hKF h)
    · rw [hΨs] at hme
      obtain ⟨v, hv, rfl⟩ := hme
      rintro (h | ⟨w, hw, h⟩)
      · exact (hJ v (hsub12 hv)).reg h.1
      · have hw1 := mem_singleton_iff.1 hw.1
        have := hinj ⟨by rw [hw1]; exact ⟨h0, h12⟩, hIcc hw.2⟩ (hsub12 hv) h
        have h3 := hv.1.2
        rw [← this, hw1] at h3
        exact lt_irrefl _ h3
    · rw [hΘs] at hme
      rcases hme with rfl | ⟨v, hv, rfl⟩
      · rintro (h | ⟨w, hw, h⟩)
        · exact h.2 rfl
        · refine hreg w ⟨?_, hIcc hw.2⟩ h
          rw [mem_singleton_iff.1 hw.1]; exact ⟨h0, h12⟩
      · rintro (h | h)
        · exact (hQ.reads v (h3δ hv)).reg h.1
        · exact hsmK v hv h
  -- the two new charts agree on the closed sector
  have hΨΘ : ∀ m ∈ F0, m ∈ Ψ.source → m ∈ Θ.source → ∀ᶠ y in 𝓝 m, Θ y = Ψ y := by
    intro m hm hm2 hm3
    rw [hΨs] at hm2
    rw [hΘs] at hm3
    rcases hm3 with rfl | ⟨v, hv, rfl⟩
    · obtain ⟨v, hv, h⟩ := hm2
      exact absurd h (hreg v (hsub12 hv))
    · obtain ⟨w, hw, hwv⟩ := hsmF v hv hm
      have hw0 : w ∈ Ioo 0 t₀ ×ˢ Ioo a' b' := ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, hIcc hw.2⟩
      have hw1 : w ∈ Ioo 0 t₁ ×ˢ Ioo a' b' := ⟨⟨hw0.1.1, hw0.1.2.trans_le ht₀1⟩, hw0.2⟩
      have hw3 : w.1 ∈ Ioo 0 t₃ := by
        have := hrad w hw0
        rw [hwv] at this
        rw [← ((hQ.eq_iff v (w.1, w.2 + c) (h3δ hv) ⟨hw0.1.1, hw0.1.2.trans_le ht₀δ⟩).1 this).1]
        exact hv
      rw [← hwv, ← (hJ w (hsub12 hw1)).map_nhds (hD2π (hsub12 hw1)), eventually_map]
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hw0, hD1o.mem_nhds hw1,
        hD3o.mem_nhds hw3] with u a0 a1 a3
      rw [hΨ, hf₂J u a1, hrad u a0, hΘ, hf₃Q (u.1, u.2 + c) a3, add_neg_cancel_right]
  refine ⟨⟨(A.sing \ {x}) ∪ K, At, fun e he e' he' => ?_, ?_⟩, Ψ, Θ, rfl, hKL,
    Or.inr (Or.inl rfl), hΨs, ?_, fun v hv => by rw [hΨ, hf₂J v hv], Or.inr (Or.inr rfl),
    by rw [hΘs]; exact Or.inl rfl, by rw [hΘ, hf₃x]⟩
  · refine symm_trans_mem_gxGroupoid fun m hm => ?_
    by_cases hmF : m ∈ F0
    · have key : ∀ e ∈ At, m ∈ e.source → e = Ψ ∨ e = Θ := by
        rintro e (⟨e₀, he₀, rfl⟩ | h) hme
        · rw [OpenPartialHomeomorph.restrOpen_source] at hme
          exact absurd hmF hme.2
        · exact h
      rcases key e he hm.1 with rfl | rfl <;> rcases key e' he' hm.2 with rfl | rfl
      · exact ⟨1, Eventually.of_forall fun y => (one_smul _ _).symm⟩
      · exact ⟨1, (hΨΘ m hmF hm.1 hm.2).mono fun y hy => by rw [one_smul, hy]⟩
      · exact ⟨1, (hΨΘ m hmF hm.2 hm.1).mono fun y hy => by rw [one_smul, hy]⟩
      · exact ⟨1, Eventually.of_forall fun y => (one_smul _ _).symm⟩
    · have hms : m ∉ A.sing := fun h => hregs e he m hm.1 (Or.inl ⟨h, fun hx =>
        hmF (Or.inl hx)⟩)
      obtain ⟨e₀, he₀, hme₀⟩ := A.exists_chart hms
      obtain ⟨g, hg⟩ := hKL m hmF e he hm.1 e₀ he₀ hme₀
      obtain ⟨g', hg'⟩ := hKL m hmF e' he' hm.2 e₀ he₀ hme₀
      exact ⟨_, eventually_smul_eq_of_eventually_smul_eq hg hg'⟩
  · ext m
    constructor
    · intro h
      obtain ⟨e, he, hme⟩ := mem_support.1 h
      exact hregs e he m hme
    · intro h
      rw [mem_support]
      by_cases hmF : m ∈ F0
      · rcases hmF with rfl | ⟨v, hv, rfl⟩
        · exact ⟨Θ, Or.inr (Or.inr rfl), by rw [hΘs]; exact Or.inl rfl⟩
        · refine ⟨Ψ, Or.inr (Or.inl rfl), ?_⟩
          rw [hΨs]
          refine ⟨v, ⟨⟨hv.1.1, lt_of_le_of_ne hv.1.2 fun hc => ?_⟩, hIcc hv.2⟩, rfl⟩
          exact h (Or.inr ⟨v, ⟨hc, hv.2⟩, rfl⟩)
      · have hms : m ∉ A.sing := fun hs => h (Or.inl ⟨hs, fun hx => hmF (Or.inl hx)⟩)
        obtain ⟨e₀, he₀, hme₀⟩ := A.exists_chart hms
        exact ⟨_, Or.inl ⟨e₀, he₀, rfl⟩, by
          rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hme₀, hmF⟩⟩
  · rw [hΨt, hΩ₂, image_image]
    exact image_congr fun v hv => hf₂J v hv

end Recut

/-! ## 8. The parts of a surface under an HS-isomorphism -/

section Parts

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M}
  {B : SingularHSStructure N} {φ : OpenPartialHomeomorph M N}

theorem regPiece_iff_of_isIso (hφ : A.IsIso B φ) {z : M} (hz : z ∈ φ.source) (P : HSPiece) :
    φ z ∈ B.regPiece P ↔ z ∈ A.regPiece P := by
  by_cases hs : z ∈ A.sing
  · exact iff_of_false (fun h => (SingularHSStructure.mem_regPiece_iff.1 h).1 ((hφ.1 z hz).2 hs))
      fun h => (SingularHSStructure.mem_regPiece_iff.1 h).1 hs
  · obtain ⟨e, he, hze⟩ := A.exists_chart hs
    obtain ⟨e', he', hze'⟩ := B.exists_chart (fun h => hs ((hφ.1 z hz).1 h))
    obtain ⟨g, hg⟩ := hφ.2 z hz hs e he hze e' he' hze'
    rw [SingularHSStructure.mem_regPiece_iff_region he' hze',
      SingularHSStructure.mem_regPiece_iff_region he hze, hg.self_of_nhds, HS.region_smul]

theorem isApexLink_iff_of_isIso (hφ : A.IsIso B φ) {z : M} (hz : z ∈ φ.source) {L : Type}
    [TopologicalSpace L] (C : GammaLinkCircle L) : B.IsApexLink (φ z) C ↔ A.IsApexLink z C := by
  constructor
  · rintro ⟨Δ, ψ, h1, h2, h3⟩
    exact ⟨Δ, φ.trans ψ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hz, h1⟩,
      hφ.trans h2, h3⟩
  · rintro ⟨Δ, ψ, h1, h2, h3⟩
    refine ⟨Δ, φ.symm.trans ψ, ?_, hφ.symm.trans h2, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨φ.map_source hz, ?_⟩
      show φ.symm (φ z) ∈ ψ.source
      rw [φ.left_inv hz]; exact h1
    · show BiSusp.ht (ψ (φ.symm (φ z))) = 0
      rw [φ.left_inv hz]; exact h3

theorem singPiece_iff_of_isIso (hφ : A.IsIso B φ) {z : M} (hz : z ∈ φ.source) (P : HSPiece) :
    φ z ∈ B.singPiece P ↔ z ∈ A.singPiece P :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun C =>
    and_congr_left fun _ => isApexLink_iff_of_isIso hφ hz C

end Parts

/-! ## 9. The theorem -/

section Main

variable {M : Type*} [TopologicalSpace M] {X : HS 2}

/-- **`A′` is `A` re-cut at the cone point `x`** along the sector seen by `j` (N65 § 2, step 3). The frame
`F` at `X` gives the angles of the directions; `[a, b]` is the closed arc `I`, `]a', b'[` the open arc
`I′`, `θ` the cone angle at `x`; `h` acts on the angles. -/
structure IsConeRecut (A : SingularHSStructure M) (x : M) (F : TFrame X) (θ a' a b b' t₁ : ℝ)
    (j : HS 2 → M) (U : TopologicalSpace.Opens M) (A' : SingularHSStructure U) (h : ℝ ≃ₜ ℝ) :
    Prop where
  /-- `U = M ∖ K`, `K` the image by `j` of the points of height `t₁` over `I` -/
  coe_U : (U : Set M) = (j '' (pol F '' ({t₁} ×ˢ Icc a b)))ᶜ
  /-- `K` is compact -/
  isCompact_arc : IsCompact (j '' (pol F '' ({t₁} ×ˢ Icc a b)))
  /-- the closed sector of heights `≤ t₁` over `I`, with `x`, is closed in `M` -/
  isClosed_sector : IsClosed (insert x (j '' (pol F '' (Ioc 0 t₁ ×ˢ Icc a b))))
  /-- `x ∈ U` -/
  mem_U : x ∈ U
  /-- `j(S(I′, t₁)) ⊆ U` -/
  sector_subset : j '' sector F (Ioo a' b') t₁ ⊆ U
  isSingularHSSurface : IsSingularHSSurface U A'
  /-- `𝒮′ = 𝒮 ∩ U ∖ {x}` -/
  sing_eq : A'.sing = Subtype.val ⁻¹' (A.sing \ {x})
  hypPart_eq : ∀ b₀, A'.hypPart b₀ = Subtype.val ⁻¹' A.hypPart b₀
  dsPart_eq : A'.dsPart = Subtype.val ⁻¹' A.dsPart
  photonPart_eq : A'.photonPart = Subtype.val ⁻¹' A.photonPart
  /-- (i) off `j(S(I, t₁)) ∪ {x}` the identity is an isomorphism between `A′` and `A` -/
  outside : ∃ ψ : OpenPartialHomeomorph U M,
    ψ.source = {z : U | (z : M) ∉ insert x (j '' sector F (Icc a b) t₁)} ∧ (∀ z, ψ z = z) ∧
      A'.IsIso A ψ
  /-- `h` is increasing -/
  strictMono : StrictMono h
  /-- `h` is the identity before `I` -/
  h_before : ∀ φ ∈ Ioc a' a, h φ = φ
  /-- `h` is the rotation of angle `2π − θ` after `I` -/
  h_after : ∀ φ ∈ Ico b b', h φ = φ + (2 * Real.pi - θ)
  /-- `h` maps `I′` onto an arc of angle `α′ + 2π − θ` -/
  h_image : h '' Ioo a' b' = Ioo a' (b' + (2 * Real.pi - θ))
  /-- (ii) `Σ_h ∘ j⁻¹`, on `j(S(I′, t₁))`, is a chart, and near each point the charts of `A′` read it as
  an element of `SO₀(1,2)` -/
  inside : ∃ Ψ : OpenPartialHomeomorph U (HS 2),
    Ψ.source = Subtype.val ⁻¹' (j '' sector F (Ioo a' b') t₁) ∧
    Ψ.target = sector F (Ioo a' (b' + (2 * Real.pi - θ))) t₁ ∧
    (∀ z : U, ∀ t ∈ Ioo 0 t₁, ∀ φ ∈ Ioo a' b', (z : M) = j (pol F (t, φ)) →
      Ψ z = pol F (t, h φ)) ∧
    ∀ e ∈ A'.atlas, ∀ z ∈ Ψ.source, z ∈ e.source →
      ∃ G : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 z, Ψ y = G • e y

variable {A : SingularHSStructure M} {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Re-cutting a cone point of angle `≤ 2π`** (T-bbs-cone-recut), with the limit of `j` at `X` along the
geodesic of one direction only. -/
theorem exists_isConeRecut_of_ray (hA : IsSingularHSSurface M A) (hx : A.IsApexLink x C) {b₀ : Bool}
    (hC : C.pt ∈ HS.piece 2 (hypPiece b₀)) (hθ : C.coneAngle ≤ 2 * Real.pi)
    (hX : X ∈ HS.piece 2 (hypPiece b₀)) (F : TFrame X) {a' a b b' : ℝ} (ha : a' < a) (hab : a < b)
    (hb : b < b') (hα : b' - a' < C.coneAngle) {t₁ t₂ : ℝ} (h0 : 0 < t₁) (h12 : t₁ < t₂)
    (h2 : t₂ < Real.pi) {j : HS 2 → M} (hj : IsHSMap A (sector F (Ioo a' b') t₂) j)
    (hinj : InjOn j (sector F (Ioo a' b') t₂)) {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Ioo a' b')
    (hlim : Tendsto (fun t => j (pol F (t, φ₀))) (𝓝[>] 0) (𝓝 x)) :
    ∃ (U : TopologicalSpace.Opens M) (A' : SingularHSStructure U) (h : ℝ ≃ₜ ℝ),
      IsConeRecut A x F C.coneAngle a' a b b' t₁ j U A' h := by
  haveI := hA.1.t2Space
  obtain ⟨δ, Q, hQ⟩ := exists_conePolar hx hC hX F
  set θ := C.coneAngle
  set J : ℝ × ℝ → M := fun v => j (pol F v) with hJdef
  have hSo : IsOpen (sector F (Ioo a' b') t₂) := isOpen_sector F isOpen_Ioo h2.le
  have hJ : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', Reads A F J v := fun v hv =>
    reads_of_isHSMap hj hSo (mem_image_of_mem _ hv)
  have hpi : InjOn (pol F) (Ioo 0 t₂ ×ˢ Ioo a' b') := injOn_pol F h2.le (fun φ h φ' h' => by
    rw [abs_lt]; constructor <;> linarith [h.1, h.2, h'.1, h'.2])
  have hJi : InjOn J (Ioo 0 t₂ ×ˢ Ioo a' b') := fun v hv w hw h =>
    hpi hv hw (hinj (mem_image_of_mem _ hv) (mem_image_of_mem _ hw) h)
  set t₀ := min δ t₁
  have ht₀ : 0 < t₀ := lt_min hQ.δ_pos h0
  have hW : Ioo 0 t₀ ×ˢ Ioo a' b' ⊆ Ioo 0 t₂ ×ˢ Ioo a' b' :=
    prod_mono (Ioo_subset_Ioo_right ((min_le_right _ _).trans h12.le)) le_rfl
  -- `j` is radial near `X`
  obtain ⟨c, hc⟩ := hQ.radial (W := Ioo 0 t₀ ×ˢ Ioo a' b') (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (fun v hv => ⟨hv.1.1, hv.1.2.trans_le (min_le_left _ _)⟩) (fun v hv => hJ v (hW hv))
    (w := fun s => ((1 - s) * (t₀ / 2), φ₀)) (by fun_prop)
    (fun s hs => ⟨⟨mul_pos (by linarith [hs.2]) (half_pos ht₀), by nlinarith [hs.1, hs.2]⟩, hφ₀⟩)
    (by
      have : Tendsto (fun s : ℝ => (1 - s) * (t₀ / 2)) (𝓝 1) (𝓝 ((1 - 1) * (t₀ / 2))) :=
        Continuous.tendsto (by fun_prop) 1
      rw [sub_self, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds)
    (by
      refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun s : ℝ => (1 - s) * (t₀ / 2)) (𝓝 1) (𝓝 ((1 - 1) * (t₀ / 2))) :=
          Continuous.tendsto (by fun_prop) 1
        rw [sub_self, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_pos (sub_pos.2 hs) (half_pos ht₀))
  obtain ⟨H, hHm, hHn, hH1, hH2⟩ := exists_widen hQ.θ_pos hθ hab (by linarith : b < a + θ)
  obtain ⟨hF0c, hKc, B, Ψ, Θ, hBs, hBA, hΨB, hΨs, hΨt, hΨ, hΘB, hxΘ, hΘx⟩ :=
    exists_recut hQ ha hab hb hα h0 h12 h2 hJ hJi ht₀ (min_le_right _ _) (min_le_left _ _)
      (fun v hv => (hc v hv).self_of_nhds) hHn hH2
  have him : ∀ S : Set (ℝ × ℝ), J '' S = j '' (pol F '' S) := fun S => by rw [image_image]
  have hD1 : Ioo 0 t₁ ×ˢ Ioo a' b' ⊆ Ioo 0 t₂ ×ˢ Ioo a' b' :=
    prod_mono (Ioo_subset_Ioo_right h12.le) le_rfl
  have hIcc : Icc a b ⊆ Ioo a' b' := Icc_subset_Ioo ha hb
  set K : Set M := J '' ({t₁} ×ˢ Icc a b) with hK
  set F0 : Set M := insert x (J '' (Ioc 0 t₁ ×ˢ Icc a b)) with hF0
  have hKF : K ⊆ F0 := by
    rintro _ ⟨v, hv, rfl⟩
    refine Or.inr ⟨v, ⟨?_, hv.2⟩, rfl⟩
    rw [mem_singleton_iff.1 hv.1]; exact ⟨h0, le_rfl⟩
  have hDK : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', v.1 ≠ t₁ → J v ∉ K := by
    rintro v hv hne ⟨w, hw, h⟩
    have hw1 := mem_singleton_iff.1 hw.1
    exact hne (by rw [← hJi ⟨by rw [hw1]; exact ⟨h0, h12⟩, hIcc hw.2⟩ hv h, hw1])
  have hregJ : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', J v ∉ A.sing := fun v hv => (hJ v hv).reg
  have hxK : x ∉ K := by
    rintro ⟨w, hw, h⟩
    refine hregJ w ⟨?_, hIcc hw.2⟩ (h ▸ hQ.mem_sing)
    rw [mem_singleton_iff.1 hw.1]; exact ⟨h0, h12⟩
  let U : TopologicalSpace.Opens M := ⟨Kᶜ, hKc.isClosed.isOpen_compl⟩
  have hU : Nonempty U := ⟨⟨x, hxK⟩⟩
  set A' := B.restrictTo U with hA'
  have hA's : A'.sing = Subtype.val ⁻¹' (A.sing \ {x}) := by
    show Subtype.val ⁻¹' B.sing = _
    rw [hBs]
    ext z
    exact ⟨fun h => h.resolve_right z.2, Or.inl⟩
  -- the identity off the closed sector
  set ι := U.openPartialHomeomorphSubtypeCoe hU
  have hιs : ι.source = univ := U.openPartialHomeomorphSubtypeCoe_source hU
  have hB : B.IsIso A ((OpenPartialHomeomorph.refl M).restrOpen F0ᶜ hF0c.isOpen_compl) := by
    refine ⟨fun m hm => ?_, fun m hm hms e he hme e' he' hme' => ?_⟩
    · have hmF : m ∉ F0 := hm.2
      show m ∈ A.sing ↔ m ∈ B.sing
      rw [hBs]
      exact ⟨fun h => Or.inl ⟨h, fun hx => hmF (Or.inl hx)⟩,
        fun h => h.elim (fun h => h.1) fun h => absurd (hKF h) hmF⟩
    · obtain ⟨g, hg⟩ := hBA m hm.2 e he hme e' he' hme'
      exact ⟨g⁻¹, hg.mono fun y hy => by rw [hy, inv_smul_smul]; rfl⟩
  set ψ := ι.trans ((OpenPartialHomeomorph.refl M).restrOpen F0ᶜ hF0c.isOpen_compl) with hψdef
  have hψ : A'.IsIso A ψ := (B.isIso_restrictTo U hU).trans hB
  have hψs : ∀ z : U, z ∈ ψ.source ↔ (z : M) ∉ F0 := fun z => by
    rw [hψdef, OpenPartialHomeomorph.trans_source, hιs, univ_inter]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have hψe : ∀ z : U, ψ z = z := fun _ => rfl
  -- the new charts on `U`
  set Ψ' := Ψ.subtypeRestr hU
  have hΨ'B : Ψ' ∈ A'.atlas := ⟨Ψ, hΨB, hU, rfl⟩
  have hΘ'B : Θ.subtypeRestr hU ∈ A'.atlas := ⟨Θ, hΘB, hU, rfl⟩
  have hΨ's : Ψ'.source = Subtype.val ⁻¹' (J '' (Ioo 0 t₁ ×ˢ Ioo a' b')) := by
    rw [OpenPartialHomeomorph.subtypeRestr_source, hΨs]
  have hhI : H '' Ioo a' b' = Ioo a' (b' + (2 * Real.pi - θ)) := by
    have h1 : H a' = a' := hH1 a' ⟨by linarith, ha.le⟩
    have h3 : H b' = b' + (2 * Real.pi - θ) := hH2 b' ⟨hb.le, by linarith⟩
    rw [← h3]; nth_rw 2 [← h1]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨hHm hu.1, hHm hu.2⟩
    · intro hy
      refine ⟨H.symm y, ⟨?_, ?_⟩, H.apply_symm_apply y⟩
      · rw [← hHm.lt_iff_lt, H.apply_symm_apply]; exact hy.1
      · rw [← hHm.lt_iff_lt, H.apply_symm_apply]; exact hy.2
  -- membership in the parts
  have hxsing : x ∈ A.sing := hQ.mem_sing
  have hxU : (⟨x, hxK⟩ : U) ∈ A'.hypPart b₀ := by
    refine Or.inl ⟨_, hΘ'B, by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hxΘ, ?_⟩
    show Θ x ∈ _
    rw [hΘx]; exact hX
  have hxA : x ∈ A.hypPart b₀ := Or.inr ⟨L, inferInstance, C, hx, hC⟩
  have hpieces : ∀ z : U, (z : M) ≠ x → ∀ P,
      (z ∈ A'.regPiece P ↔ (z : M) ∈ A.regPiece P) ∧
      (z ∈ A'.singPiece P ↔ (z : M) ∈ A.singPiece P) := by
    intro z hzx P
    by_cases hzF : (z : M) ∈ F0
    · obtain ⟨v, hv, hvz⟩ := hzF.resolve_left hzx
      have hv2 : v ∈ Ioo 0 t₂ ×ˢ Ioo a' b' := ⟨⟨hv.1.1, hv.1.2.trans_lt h12⟩, hIcc hv.2⟩
      have hv1 : v ∈ Ioo 0 t₁ ×ˢ Ioo a' b' := ⟨⟨hv.1.1, lt_of_le_of_ne hv.1.2 fun h =>
        z.2 (by rw [← hvz]; exact ⟨v, ⟨h, hv.2⟩, rfl⟩)⟩, hIcc hv.2⟩
      have hzs : (z : M) ∉ A.sing := hvz ▸ hregJ v hv2
      have hzs' : z ∉ A'.sing := by rw [hA's]; exact fun h => hzs h.1
      refine ⟨?_, iff_of_false (fun h => hzs' (A'.singPiece_subset_sing P h))
        fun h => hzs (A.singPiece_subset_sing P h)⟩
      obtain ⟨e, he, hze⟩ := A.exists_chart hzs
      have hze' : J v ∈ e.source := by rw [hvz]; exact hze
      obtain ⟨g, hg⟩ := (hJ v hv2).read e he hze'
      rw [SingularHSStructure.mem_regPiece_iff_region hΨ'B (x := z)
        (by rw [hΨ's]; exact ⟨v, hv1, hvz⟩), SingularHSStructure.mem_regPiece_iff_region he hze]
      have h1 : Ψ' z = pol F (v.1, H v.2) := by
        show Ψ (z : M) = _
        rw [← hvz]; exact hΨ v hv1
      have h2 : e z = g • pol F v := by rw [← hvz]; exact hg.self_of_nhds
      rw [h1, h2, HS.region_smul, region_pol F v.1 (H v.2) v.2]
    · have hz := (hψs z).2 hzF
      exact ⟨(regPiece_iff_of_isIso hψ hz P).symm, (singPiece_iff_of_isIso hψ hz P).symm⟩
  have hhyp : ∀ b₁, A'.hypPart b₁ = Subtype.val ⁻¹' A.hypPart b₁ := by
    intro b₁
    ext z
    by_cases hzx : (z : M) = x
    · obtain rfl : z = ⟨x, hxK⟩ := Subtype.ext hzx
      show _ ↔ x ∈ A.hypPart b₁
      by_cases hbb : b₁ = b₀
      · rw [hbb]; exact iff_of_true hxU hxA
      · have hd : ∀ {N : Type _} [TopologicalSpace N] {D : SingularHSStructure N},
            Disjoint (D.hypPart b₀) (D.hypPart b₁) := fun {N _ D} => by
          rcases b₀ with _ | _ <;> rcases b₁ with _ | _
          · exact absurd rfl hbb
          · exact D.disjoint_hypPart.symm
          · exact D.disjoint_hypPart
          · exact absurd rfl hbb
        exact iff_of_false (disjoint_left.1 hd hxU) (disjoint_left.1 hd hxA)
    · exact or_congr (hpieces z hzx _).1 (hpieces z hzx _).2
  have hds : A'.dsPart = Subtype.val ⁻¹' A.dsPart := by
    ext z
    by_cases hzx : (z : M) = x
    · obtain rfl : z = ⟨x, hxK⟩ := Subtype.ext hzx
      exact iff_of_false (disjoint_left.1 (A'.disjoint_hypPart_dsPart b₀) hxU)
        (disjoint_left.1 (A.disjoint_hypPart_dsPart b₀) hxA)
    · exact or_congr (hpieces z hzx .deSitter).1 (hpieces z hzx .deSitter).2
  have hsU : j '' sector F (Ioo a' b') t₁ ⊆ U := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact hDK v (hD1 hv) hv.1.2.ne
  refine ⟨U, A', H, ⟨?_, ?_, ?_, hxK, hsU, ⟨hA.1.ofOpens U, ?_, fun z hz => ?_⟩, hA's, hhyp, hds, ?_,
    ⟨ψ, ?_, hψe, hψ⟩, hHm, fun φ hφ => hH1 φ ⟨by linarith [hφ.1], hφ.2⟩,
    fun φ hφ => hH2 φ ⟨hφ.1, by linarith [hφ.2]⟩, hhI, ⟨Ψ', ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [← him]; rfl
  · rw [← him]; exact hKc
  · rw [← him]; exact hF0c
  · haveI := hA.2.1
    exact DiscreteTopology.of_continuous_injective
      (f := fun z : A'.sing => (⟨(z : U), ((Set.ext_iff.1 hA's z).1 z.2).1⟩ : A.sing))
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      (fun z z' h => Subtype.ext (Subtype.ext (congrArg (fun q : A.sing => (q : M)) h)))
  · have hz' := hz
    rw [hA's] at hz'
    have hzF : (z : M) ∉ F0 := by
      rintro (h | ⟨v, hv, h⟩)
      · exact hz'.2 h
      · exact hregJ v ⟨⟨hv.1.1, hv.1.2.trans_lt h12⟩, hIcc hv.2⟩ (h ▸ hz'.1)
    obtain ⟨L', _, C', Δ', φ, h1, h2⟩ := hA.2.2 z hz'.1
    exact ⟨L', inferInstance, C', Δ', ψ.trans φ, by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨(hψs z).2 hzF, h1⟩, hψ.trans h2⟩
  · show (A'.hypPart true ∪ A'.hypPart false ∪ A'.dsPart)ᶜ = _
    rw [hhyp, hhyp, hds]; rfl
  · ext z
    rw [hψs]
    refine not_congr ⟨?_, ?_⟩
    · rintro (h | ⟨v, hv, h⟩)
      · exact Or.inl h
      · refine Or.inr ⟨pol F v, ⟨v, ⟨⟨hv.1.1, lt_of_le_of_ne hv.1.2 fun hc => ?_⟩, hv.2⟩, rfl⟩, h⟩
        exact z.2 (by rw [← h]; exact ⟨v, ⟨hc, hv.2⟩, rfl⟩)
    · rintro (h | ⟨_, ⟨v, hv, rfl⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, ⟨⟨hv.1.1, hv.1.2.le⟩, hv.2⟩, h⟩
  · rw [hΨ's, him]; rfl
  · have h1 : Ψ'.target = Ψ '' (J '' (Ioo 0 t₁ ×ˢ Ioo a' b')) := by
      rw [← Ψ'.image_source_eq_target, hΨ's]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨⟨J v, hDK v (hD1 hv) hv.1.2.ne⟩, ⟨v, hv, rfl⟩, rfl⟩
    rw [h1, ← hhI]
    ext y
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨(v.1, H v.2), ⟨hv.1, mem_image_of_mem _ hv.2⟩, (hΨ v hv).symm⟩
    · rintro ⟨⟨t, _⟩, ⟨ht, φ, hφ, rfl⟩, rfl⟩
      exact ⟨J (t, φ), ⟨(t, φ), ⟨ht, hφ⟩, rfl⟩, hΨ (t, φ) ⟨ht, hφ⟩⟩
  · intro z t ht φ hφ hz
    show Ψ (z : M) = _
    rw [hz]; exact hΨ (t, φ) ⟨ht, hφ⟩
  · intro e he z hz hze
    exact eventually_smul_eq_of_mem_gxGroupoid (A'.compatible e he Ψ' hΨ'B) hze hz

/-- **Re-cutting a cone point of angle `≤ 2π`** (`papers/bbs/NOTES-3+1.md` N65 § 2, step 3; roadmap
T-bbs-cone-recut). `(M, A)` a singular HS-surface, `x` a point with a link `C` at `p̄` over a point of
`ℍ²_b`, `θ = C.coneAngle ≤ 2π`, `X ∈ ℍ²_b`; `I = [a, b]`, `a < b`, a closed arc of directions at `X` in
the open arc `I′ = ]a', b'[` of angle `< θ`; `0 < t₁ < t₂ < π`; `j` an injective HS-map on the open
sector `S(I′, t₂)`, tending to `x` at `X`. Then on `U = M ∖ K` there is a re-cut structure `A′`. -/
theorem exists_isConeRecut (hA : IsSingularHSSurface M A) (hx : A.IsApexLink x C) {b₀ : Bool}
    (hC : C.pt ∈ HS.piece 2 (hypPiece b₀)) (hθ : C.coneAngle ≤ 2 * Real.pi)
    (hX : X ∈ HS.piece 2 (hypPiece b₀)) (F : TFrame X) {a' a b b' : ℝ} (ha : a' < a) (hab : a < b)
    (hb : b < b') (hα : b' - a' < C.coneAngle) {t₁ t₂ : ℝ} (h0 : 0 < t₁) (h12 : t₁ < t₂)
    (h2 : t₂ < Real.pi) {j : HS 2 → M} (hj : IsHSMap A (sector F (Ioo a' b') t₂) j)
    (hinj : InjOn j (sector F (Ioo a' b') t₂))
    (hlim : Tendsto j (𝓝[sector F (Ioo a' b') t₂] X) (𝓝 x)) :
    ∃ (U : TopologicalSpace.Opens M) (A' : SingularHSStructure U) (h : ℝ ≃ₜ ℝ),
      IsConeRecut A x F C.coneAngle a' a b b' t₁ j U A' h := by
  have hφ₀ : a ∈ Ioo a' b' := ⟨ha, hab.trans hb⟩
  refine exists_isConeRecut_of_ray hA hx hC hθ hX F ha hab hb hα h0 h12 h2 hj hinj hφ₀
    (hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
  · have h1 : Tendsto (fun t : ℝ => pol F (t, a)) (𝓝 0) (𝓝 (pol F (0, a))) :=
      ((continuous_pol F).comp (continuous_id.prodMk continuous_const)).tendsto 0
    rw [pol_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (h0.trans h12)] with t ht
    exact ⟨(t, a), ⟨ht, hφ₀⟩, rfl⟩

/-- **`j ∘ Σ_h⁻¹` is an HS-map for `A′`** on the widened sector, injective, with `(j ∘ Σ_h⁻¹) (t, h φ) = j (t, φ)`:
clause (ii) in the words of `IsHSMap`. Hypothesis: `j` has regular values on `S(I′, t₁)`, as every HS-map. -/
theorem IsConeRecut.exists_isHSMap {F : TFrame X} {θ a' a b b' t₁ : ℝ} {j : HS 2 → M}
    {U : TopologicalSpace.Opens M} {A' : SingularHSStructure U} {h : ℝ ≃ₜ ℝ}
    (hR : IsConeRecut A x F θ a' a b b' t₁ j U A' h)
    (hreg : ∀ σ ∈ sector F (Ioo a' b') t₁, j σ ∉ A.sing) :
    ∃ k : HS 2 → U, IsHSMap A' (sector F (Ioo a' (b' + (2 * Real.pi - θ))) t₁) k ∧
      InjOn k (sector F (Ioo a' (b' + (2 * Real.pi - θ))) t₁) ∧
      ∀ t ∈ Ioo 0 t₁, ∀ φ ∈ Ioo a' b', (k (pol F (t, h φ)) : M) = j (pol F (t, φ)) := by
  obtain ⟨Ψ, hs, ht, hv, hr⟩ := hR.inside
  refine ⟨Ψ.symm, ⟨by rw [← ht]; exact Ψ.continuousOn_symm, fun σ hσ => ?_⟩,
    by rw [← ht]; exact Ψ.symm.injOn, fun t htt φ hφ => ?_⟩
  · rw [← ht] at hσ
    have h1 := Ψ.map_target hσ
    have h2 := h1
    rw [hs] at h2
    obtain ⟨τ, hτ, hτe⟩ := h2
    refine ⟨fun hsing => hreg τ hτ ?_, fun e he hσe => ?_⟩
    · rw [hR.sing_eq] at hsing
      rw [hτe]; exact hsing.1
    · obtain ⟨G, hG⟩ := hr e he _ h1 hσe
      refine ⟨G⁻¹, ?_⟩
      rw [← ht]
      filter_upwards [((Ψ.continuousAt_symm hσ).eventually hG).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy hyt
      rw [Ψ.right_inv hyt] at hy
      rw [eq_inv_smul_iff]; exact hy.symm
  · have hmem : j (pol F (t, φ)) ∈ j '' sector F (Ioo a' b') t₁ :=
      mem_image_of_mem _ ⟨(t, φ), ⟨htt, hφ⟩, rfl⟩
    have h1 := hv ⟨_, hR.sector_subset hmem⟩ t htt φ hφ rfl
    rw [← h1, Ψ.left_inv (by rw [hs]; exact hmem)]

/-- **The arc `I` must not be reduced to a point**: if it is `{a}` and `θ < 2π`, no continuous `h` is the
identity before `a` and the translation by `2π − θ` after `a`. -/
theorem no_widen_of_point {θ a' a b' : ℝ} (ha : a' < a) (hb : a < b') (hθ : θ < 2 * Real.pi)
    {h : ℝ → ℝ} (hc : ContinuousAt h a) (h1 : ∀ φ ∈ Ioo a' a, h φ = φ)
    (h2 : ∀ φ ∈ Ioo a b', h φ = φ + (2 * Real.pi - θ)) : False := by
  have e1 : h a = a := tendsto_nhds_unique (hc.mono_left (nhdsWithin_le_nhds (s := Iio a)))
    ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [Ioo_mem_nhdsLT ha] with φ hφ; exact (h1 φ hφ).symm))
  have e2 : h a = a + (2 * Real.pi - θ) :=
    tendsto_nhds_unique (hc.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
      (((tendsto_id.add_const (2 * Real.pi - θ)).mono_left nhdsWithin_le_nhds).congr' (by
        filter_upwards [Ioo_mem_nhdsGT hb] with φ hφ; exact (h2 φ hφ).symm))
  linarith

end Main

/-! ## 10. Instances -/

section Instances

variable {M : Type*} [TopologicalSpace M] {X : HS 2} {A : SingularHSStructure M} {x : M}
  {F : TFrame X} {θ δ : ℝ} {Q : ℝ × ℝ → M}

theorem polInv_pol_of_lt (F : TFrame X) {t φ φ₀ : ℝ} (ht : t ∈ Ioo 0 Real.pi)
    (h : |φ - φ₀| < Real.pi) : polInv F φ₀ (pol F (t, φ)) = (t, φ) := by
  have h1 := pol_polInv F φ₀ (pol F (t, φ))
  obtain ⟨e1, n, e2⟩ := (pol_eq_pol_iff F (v := polInv F φ₀ (pol F (t, φ))) (v' := (t, φ)) (by
    show hgt F _ ∈ _
    rw [hgt_pol F (Ioo_subset_Icc_self ht)]; exact ht) (Ioo_subset_Icc_self ht)).1 h1
  have h2 : |(polInv F φ₀ (pol F (t, φ))).2 - φ₀| ≤ Real.pi := by
    rw [show (polInv F φ₀ (pol F (t, φ))).2 - φ₀ =
      Complex.arg (F.cz (pol F (t, φ) : 𝕄) * (Circle.exp (-φ₀) : ℂ)) from add_sub_cancel_left _ _]
    exact Complex.abs_arg_le_pi _
  have hn : n = 0 := by
    rw [e2] at h2
    have h3 := abs_le.1 h2
    have h4 := abs_lt.1 h
    simp only at h3
    have : |(n : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [Real.pi_pos]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hn] at e2
  exact Prod.ext e1 (by simpa using e2)

/-- **The hypotheses on `j` can be met at every cone point**: polar coordinates of radius `δ` give an
injective HS-map on every sector of angle less than the cone angle and at most `2π`, up to height `δ`,
tending to `x` at `X`. -/
theorem ConePolar.exists_sectorMap (hQ : ConePolar A x F θ δ Q) {a' b' t₂ : ℝ}
    (hθ : b' - a' < θ) (hπ : b' - a' ≤ 2 * Real.pi) (h2 : t₂ ≤ δ) :
    ∃ j : HS 2 → M, IsHSMap A (sector F (Ioo a' b') t₂) j ∧ InjOn j (sector F (Ioo a' b') t₂) ∧
      Tendsto j (𝓝[sector F (Ioo a' b') t₂] X) (𝓝 x) := by
  set φ₀ := (a' + b') / 2
  set j : HS 2 → M := fun y => Q (polInv F φ₀ y)
  have hj : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', j (pol F v) = Q v := fun v hv => by
    show Q (polInv F φ₀ (pol F (v.1, v.2))) = _
    rw [polInv_pol_of_lt F (hQ.lt_pi ⟨hv.1.1, hv.1.2.trans_le h2⟩) (by
      rw [abs_lt]; constructor <;> simp only [φ₀] <;> linarith [hv.2.1, hv.2.2])]
  have hev : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', ∀ᶠ w in 𝓝 v, j (pol F w) = Q w := fun v hv => by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hv] with w hw using hj w hw
  refine ⟨j, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hvδ : v.1 ∈ Ioo 0 δ := ⟨hv.1.1, hv.1.2.trans_le h2⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← map_pol_nhds F (hQ.lt_pi hvδ), tendsto_map'_iff, hj v hv]
    exact ((hQ.reads v hvδ).cont.tendsto).congr' ((hev v hv).mono fun _ h => h.symm)
  · rintro _ ⟨v, hv, rfl⟩
    have hvδ : v.1 ∈ Ioo 0 δ := ⟨hv.1.1, hv.1.2.trans_le h2⟩
    have hR := hQ.reads v hvδ
    rw [hj v hv]
    refine ⟨hR.reg, fun e he hve => ?_⟩
    obtain ⟨g, hg⟩ := hR.read e he hve
    refine ⟨g, Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
    rw [← map_pol_nhds F (hQ.lt_pi hvδ), eventually_map]
    filter_upwards [hg, hev v hv] with w a b
    rw [b, a]
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hj v hv, hj w hw] at h
    exact congrArg (pol F) (hQ.injOn (J := Q) (c := 0) (W := Ioo 0 t₂ ×ˢ Ioo a' b')
      (fun v hv => ⟨hv.1.1, hv.1.2.trans_le h2⟩) (fun v _ => by rw [add_zero])
      (fun v hv w hw => by
        rw [abs_lt]; constructor <;> linarith [hv.2.1, hv.2.2, hw.2.1, hw.2.2]) hv hw h)
  · intro N hN
    obtain ⟨ε, hε, -, hsub⟩ := hQ.small N hN
    have h1 : {y | hgt F y < ε} ∈ 𝓝 X := (isOpen_lt (continuous_hgt F) continuous_const).mem_nhds
      (by show hgt F X < ε; rw [(hgt_eq_zero_iff F).2 rfl]; exact hε)
    rw [mem_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with y hy hyS
    obtain ⟨v, hv, rfl⟩ := hyS
    show j (pol F v) ∈ N
    rw [hj v hv]
    have h3 := hgt_pol F (Ioo_subset_Icc_self (hQ.lt_pi ⟨hv.1.1, hv.1.2.trans_le h2⟩)) v.2
    exact hsub v ⟨hv.1.1, by rw [← h3]; exact hy⟩

/-- **Instance**: the suspension `𝔢(L)` of the elliptic circle of cone angle `π` at `p = X ∈ ℍ²₊`,
`x = p̄`, with `I′ = ]0, 2[`, `I = [1/2, 1]`, `t₁ = 1` (beyond `∂ℍ²₊`, of height `π/4`), `t₂ = 2`. All the
hypotheses of `exists_isConeRecut` hold at once, and the only singular point left is `−p̄`. -/
theorem instance_pi {X : HS 2} (hX : X ∈ HS.piece 2 .hypPlus) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI := C.nonempty
      C.pt = X ∧ C.coneAngle = Real.pi ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      Δ.suspStructure.IsApexLink (BiSusp.north L) C ∧
      ∃ (F : TFrame X) (j : HS 2 → BiSusp L),
        IsHSMap Δ.suspStructure (sector F (Ioo 0 2) 2) j ∧ InjOn j (sector F (Ioo 0 2) 2) ∧
        Tendsto j (𝓝[sector F (Ioo 0 2) 2] X) (𝓝 (BiSusp.north L)) ∧ Real.pi / 4 < 1 ∧
        ∃ (U : TopologicalSpace.Opens (BiSusp L)) (A' : SingularHSStructure U) (h : ℝ ≃ₜ ℝ),
          IsConeRecut Δ.suspStructure (BiSusp.north L) F Real.pi 0 (1 / 2) 1 2 1 j U A' h ∧
          A'.sing = Subtype.val ⁻¹' {BiSusp.south L} := by
  have hX' : X ∈ HS.piece 2 (hypPiece true) := hX
  obtain ⟨L, _, C, hpt, hca, -⟩ :=
    exists_elliptic_coneAngle (minkQ_lt_zero_of_mem_hypPiece hX') Real.pi_pos
  subst hpt
  haveI := C.nonempty
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece hX')
  obtain ⟨Q, hQ, -⟩ := exists_conePolar_susp Δ F
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  obtain ⟨j, hj, hji, hjx⟩ := hQ.exists_sectorMap (a' := 0) (b' := 2) (t₂ := 2) (by rw [hca]; linarith)
    (by linarith) (by linarith)
  obtain ⟨U, A', h, hR⟩ := exists_isConeRecut Δ.isSingularHSSurface Δ.isApexLink_north hX'
    (by rw [hca]; linarith) hX' F (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hca]; linarith) (t₁ := 1) one_pos one_lt_two (by linarith) hj hji hjx
  rw [hca] at hR
  refine ⟨L, inferInstance, C, Δ, rfl, hca, Δ.isSingularHSSurface, Δ.isApexLink_north, F, j, hj, hji,
    hjx, by linarith, U, A', h, hR, ?_⟩
  rw [hR.sing_eq]
  congr 1
  show BiSusp.poles L \ {BiSusp.north L} = _
  rw [BiSusp.poles_eq]
  ext y
  simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact h1.resolve_left h2
  · rintro rfl; exact ⟨Or.inr rfl, (BiSusp.north_ne_south (S := L)).symm⟩

/-- **Instance of the radial lemma** `radial`, on the same suspension: all its hypotheses hold at once, for
the chart `φ = id` of `𝔢(L)` and the path `s ↦ (height (1 − s) δ/2, angle 1)`; so its three conclusions. -/
theorem instance_radial {X : HS 2} (hX : X ∈ HS.piece 2 .hypPlus) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI := C.nonempty
      C.pt = X ∧ C.coneAngle = Real.pi ∧
      ∃ (F : TFrame X) (j : HS 2 → BiSusp L) (δ : ℝ), 0 < δ ∧
        IsHSMap Δ.suspStructure (sector F (Ioo 0 2) 2) j ∧
        (∀ v ∈ Ioo 0 δ ×ˢ Ioo (0 : ℝ) 2, pol F v ∈ sector F (Ioo 0 2) 2) ∧
        Tendsto (fun s : ℝ => j (pol F ((1 - s) * (δ / 2), 1))) (𝓝[<] 1) (𝓝 (BiSusp.north L)) ∧
        (∀ v ∈ Ioo 0 δ ×ˢ Ioo (0 : ℝ) 2, ∀ e ∈ Δ.suspAtlas, j (pol F v) ∈ e.source →
          ∃ G : Causal.Flat.lorentz 2, G • X = C.pt ∧ ∀ᶠ σ in 𝓝 (pol F v), e (j σ) = G • σ) ∧
        (∀ N ∈ 𝓝 (BiSusp.north L), ∃ ε, 0 < ε ∧ ∀ v ∈ Ioo 0 δ ×ˢ Ioo (0 : ℝ) 2, v.1 < ε →
          j (pol F v) ∈ N) ∧
        InjOn (fun v => j (pol F v)) (Ioo 0 δ ×ˢ Ioo 0 2) := by
  have hX' : X ∈ HS.piece 2 (hypPiece true) := hX
  obtain ⟨L, _, C, Δ, hpt, hca, -, -, F, j, hj, -, hjx, -⟩ := instance_pi hX
  haveI := C.nonempty
  haveI := C.t2Space_susp
  have hC : C.pt ∈ HS.piece 2 (hypPiece true) := hpt ▸ hX'
  have hπ3 := Real.pi_gt_three
  obtain ⟨δ₁, h1, -, hR⟩ := radial (x := BiSusp.north L) (φ := OpenPartialHomeomorph.refl (BiSusp L))
    trivial Δ.suspStructure.isIso_refl rfl hC hX' F (isOpen_sector F isOpen_Ioo (by linarith)) hj
  set δ := min δ₁ 2
  have hδ : 0 < δ := lt_min h1 two_pos
  have hS : ∀ v ∈ Ioo 0 δ ×ˢ Ioo (0 : ℝ) 2, pol F v ∈ sector F (Ioo 0 2) 2 := fun v hv =>
    ⟨v, ⟨⟨hv.1.1, hv.1.2.trans_le (min_le_right _ _)⟩, hv.2⟩, rfl⟩
  have hwW : ∀ s ∈ Ico (0 : ℝ) 1, ((1 - s) * (δ / 2), (1 : ℝ)) ∈ Ioo 0 δ ×ˢ Ioo (0 : ℝ) 2 := fun s hs =>
    ⟨⟨mul_pos (by linarith [hs.2]) (half_pos hδ), by nlinarith [hs.1, hs.2]⟩, one_pos, one_lt_two⟩
  have hw0 : Tendsto (fun s : ℝ => (1 - s) * (δ / 2)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => (1 - s) * (δ / 2)) (𝓝 1) (𝓝 ((1 - 1) * (δ / 2))) :=
      Continuous.tendsto (by fun_prop) 1
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℝ => j (pol F ((1 - s) * (δ / 2), 1))) (𝓝[<] 1)
      (𝓝 (BiSusp.north L)) := by
    refine hjx.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h2 : Tendsto (fun t : ℝ => pol F (t, 1)) (𝓝 0) (𝓝 (pol F (0, 1))) :=
        ((continuous_pol F).comp (continuous_id.prodMk continuous_const)).tendsto 0
      rw [pol_zero] at h2
      exact h2.comp hw0
    · filter_upwards [Ico_mem_nhdsLT one_pos] with s hs using hS _ (hwW s hs)
  obtain ⟨c1, c2, c3⟩ := hR (Ioo 0 δ ×ˢ Ioo 0 2) (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (fun v hv => ⟨⟨hv.1.1, hv.1.2.trans_le (min_le_left _ _)⟩, hS v hv⟩)
    (fun s => ((1 - s) * (δ / 2), 1)) (by fun_prop) hwW hw0 hlim
  exact ⟨L, inferInstance, C, Δ, hpt, hca, F, j, δ, hδ, hj, hS, hlim, fun v hv => (c1 v hv).2, c2,
    c3 fun v hv w hw => by
      rw [hca, abs_lt]; constructor <;> linarith [hv.2.1, hv.2.2, hw.2.1, hw.2.2]⟩

end Instances

end GX.ConeRecut
