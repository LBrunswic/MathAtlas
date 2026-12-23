import Lorentz.Schwarzschild
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The radius as a function of the tortoise coordinate, and the convexity of `r D^{-1/2}`

Programme target T-loc-schw-exterior-one-connected (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 2: one real variable, every `d ≥ 3` and `m > 0`. **No label is marked.**

* `radius d m : ℝ → ]r₊, ∞[`: the inverse of the tortoise coordinate `r^*` that vanishes at `r₊ + 1`; smooth, `r′ = D(r)` (`hasDerivAt_radius`, `contDiff_radius`), with limits `r₊` and `∞`
  (`tendsto_radius_atBot`, `tendsto_radius_atTop`).
* `optRadius d m ρ = r / √D(r)` at `r = radius ρ`: the function `f` for which `D⁻¹ g_ext = -dt² + dρ² + f(ρ)² γ̊` (Sbierski 1507.00601, `InexSchwarzschild2.tex:848`).
* **`convexOn_optRadius`**: `f` is convex on `ℝ`. With `s = √D`, `f′ = (d/2) s - (d/2 - 1)/s`, which increases with `s`, and `s` with `ρ`. No bound on `ρ` from below: it holds up to the horizon,
  `ρ → -∞`. It is the sign of the Gauss curvature `K_F = -f″/f` of the paper (`:977–980`).
* `cone_convex`: the cone `t′ > 0`, `ρ′² + F² < t′²` is convex.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried, `[Fact (3 ≤ d)]`, `[Fact (0 < m)]` |

## SCOPE (disclosed)

* The curvature is not defined here; the link with `K_F` is by hand: `-f″/f = D D″/2 - D′²/4`.
* The zero of `r^*` at `r₊ + 1` is a choice; another one translates `ρ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Lorentz

/-- **Convex combinations in the cone `t² > v² + F²`**: `(v, F, s)` and `(w, G, t)` are in it, and `0 ≤ H ≤ a F + b G`. -/
theorem cone_convex {a b v w F G H s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hs : 0 < s) (ht : 0 < t) (h1 : v ^ 2 + F ^ 2 < s ^ 2) (h2 : w ^ 2 + G ^ 2 < t ^ 2)
    (hH : 0 ≤ H) (hH' : H ≤ a * F + b * G) : 0 < a * s + b * t ∧ (a * v + b * w) ^ 2 + H ^ 2 < (a * s + b * t) ^ 2 := by
  -- Cauchy–Schwarz
  have h3 : v * w + F * G < s * t := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    calc (v * w + F * G) ^ 2 ≤ (v ^ 2 + F ^ 2) * (w ^ 2 + G ^ 2) := by nlinarith [sq_nonneg (v * G - w * F)]
      _ ≤ s ^ 2 * (w ^ 2 + G ^ 2) := mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ < s ^ 2 * t ^ 2 := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = (s * t) ^ 2 := by ring
  have h4 : H ^ 2 ≤ (a * F + b * G) ^ 2 := pow_le_pow_left₀ hH hH' 2
  have h5 := mul_nonneg ha hb
  rcases ha.eq_or_lt with h | h
  · subst h
    obtain rfl : b = 1 := by linarith
    simp only [zero_mul, zero_add, one_mul] at h4 ⊢
    exact ⟨ht, by linarith⟩
  · have h6 := mul_lt_mul_of_pos_left h1 (pow_pos h 2)
    have h7 := mul_le_mul_of_nonneg_left h2.le (sq_nonneg b)
    have h8 := mul_le_mul_of_nonneg_left h3.le h5
    exact ⟨by nlinarith [mul_pos h hs, mul_nonneg hb ht.le], by nlinarith⟩

namespace Schwarzschild

variable (d : ℕ) (m : ℝ)

/-- The tortoise coordinate normalised by `r^*(r₊ + 1) = 0`. -/
def tort (r : ℝ) : ℝ := rStar d m (rPlus d m + 1) r

/-- **The radius as a function of the tortoise coordinate**, the inverse of `tort` on `]r₊, ∞[`. -/
def radius (x : ℝ) : ℝ := Function.invFunOn (tort d m) (Ioi (rPlus d m)) x

/-- `f = r / √D(r)`, as a function of the tortoise coordinate. -/
def optRadius (x : ℝ) : ℝ := radius d m x / √(D d m (radius d m x))

variable {d m} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

omit hd in
private theorem c_nonneg : 0 ≤ rPlus d m + 1 := by linarith [rPlus_pos (d := d) (m := m)]

theorem lt_radius (x : ℝ) : rPlus d m < radius d m x := Function.invFunOn_mem ((bijOn_rStar c_nonneg).surjOn (mem_univ x))

theorem tort_radius (x : ℝ) : tort d m (radius d m x) = x := Function.invFunOn_eq ((bijOn_rStar c_nonneg).surjOn (mem_univ x))

theorem radius_tort {r : ℝ} (hr : rPlus d m < r) : radius d m (tort d m r) = r := (strictMonoOn_rStar c_nonneg).injOn (lt_radius _) hr (tort_radius _)

theorem radius_pos (x : ℝ) : 0 < radius d m x := rPlus_pos.trans (lt_radius x)

theorem D_radius_pos (x : ℝ) : 0 < D d m (radius d m x) := D_pos (lt_radius x)

theorem strictMono_radius : StrictMono (radius d m) := fun x y hxy ↦ by
  rw [← (strictMonoOn_rStar (d := d) (m := m) (c_nonneg (d := d) (m := m))).lt_iff_lt (lt_radius x) (lt_radius y)]
  change tort d m _ < tort d m _
  rwa [tort_radius, tort_radius]

theorem continuous_radius : Continuous (radius d m) := continuous_iff_continuousAt.2 fun x ↦ by
  refine ((strictMono_radius (d := d) (m := m)).strictMonoOn univ).continuousAt_of_image_mem_nhds univ_mem ?_
  exact mem_of_superset (Ioi_mem_nhds (lt_radius (d := d) (m := m) x)) fun r hr ↦ ⟨tort d m r, mem_univ _, radius_tort hr⟩

/-- `r → ∞` as `r^* → ∞`. -/
theorem tendsto_radius_atTop : Tendsto (radius d m) atTop atTop :=
  strictMono_radius.monotone.tendsto_atTop_atTop fun b ↦ ⟨tort d m (max b (rPlus d m + 1)), by
    rw [radius_tort ((lt_add_one _).trans_le (le_max_right _ _))]; exact le_max_left _ _⟩

/-- `r → r₊` as `r^* → -∞`. -/
theorem tendsto_radius_atBot : Tendsto (radius d m) atBot (𝓝 (rPlus d m)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun x ↦ ha.trans (lt_radius x), fun a ha ↦ ?_⟩
  filter_upwards [eventually_lt_atBot (tort d m a)] with x hx
  have := strictMono_radius (d := d) (m := m) hx
  rwa [radius_tort ha] at this

/-- **`dr/dr^* = D(r)`.** -/
theorem hasDerivAt_radius (x : ℝ) : HasDerivAt (radius d m) (D d m (radius d m x)) x := by
  have h1 := hasDerivAt_rStar (c := rPlus d m + 1) c_nonneg (radius_pos (d := d) (m := m) x) (lt_radius x).ne'
  have h2 := HasDerivAt.of_local_left_inverse (f := tort d m) continuous_radius.continuousAt h1 (inv_ne_zero (D_radius_pos x).ne') (Eventually.of_forall tort_radius)
  rwa [inv_inv] at h2

/-- The radius is a smooth function of the tortoise coordinate. -/
theorem contDiff_radius : ContDiff ℝ ∞ (radius d m) := by
  refine contDiff_infty.2 fun j ↦ ?_
  induction j with
  | zero => exact contDiff_zero.2 continuous_radius
  | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℕ∞ω) = j + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_radius x).differentiableAt, by simp, ?_⟩
    rw [show deriv (radius d m) = fun x ↦ D d m (radius d m x) from funext fun x ↦ (hasDerivAt_radius x).deriv]
    exact contDiff_iff_contDiffAt.2 fun x ↦
      ((contDiffOn_D (d := d) (m := m) j).contDiffAt (isOpen_compl_singleton.mem_nhds (radius_pos x).ne')).comp x ih.contDiffAt

/-- The tortoise coordinate is smooth on `]r₊, ∞[`. -/
theorem contDiffOn_tort : ContDiffOn ℝ ∞ (tort d m) (Ioi (rPlus d m)) :=
  (contDiffOn_rStar c_nonneg).mono fun _ hr ↦ ⟨rPlus_pos.trans hr, ne_of_gt hr⟩

theorem optRadius_pos (x : ℝ) : 0 < optRadius d m x := div_pos (radius_pos x) (Real.sqrt_pos.2 (D_radius_pos x))

theorem optRadius_sq (x : ℝ) : D d m (radius d m x) * optRadius d m x ^ 2 = radius d m x ^ 2 := by
  have h := D_radius_pos (d := d) (m := m) x
  rw [optRadius, div_pow, Real.sq_sqrt h.le]
  field_simp

/-- `f′ = (d/2) √D - (d/2 - 1)/√D`. -/
theorem hasDerivAt_optRadius (x : ℝ) :
    HasDerivAt (optRadius d m) ((d : ℝ) / 2 * √(D d m (radius d m x)) - ((d : ℝ) / 2 - 1) * (√(D d m (radius d m x)))⁻¹) x := by
  have hD := D_radius_pos (d := d) (m := m) x
  have hr := radius_pos (d := d) (m := m) x
  -- `D′ = (d - 2)(1 - D)/r`
  have h1 : HasDerivAt (D d m) (((d : ℝ) - 2) * (1 - D d m (radius d m x)) / radius d m x) (radius d m x) := by
    refine (hasDerivAt_D hr).congr_deriv ?_
    have e : radius d m x ^ (d - 1) = radius d m x ^ (d - 2) * radius d m x := by rw [← pow_succ]; congr 1; have := hd.out; omega
    have h0 := (pow_pos hr (d - 2)).ne'
    rw [e, D]
    field_simp
    ring
  have h2 : HasDerivAt (fun x ↦ D d m (radius d m x)) _ x := h1.comp x (hasDerivAt_radius x)
  refine ((hasDerivAt_radius x).div (h2.sqrt hD.ne') (Real.sqrt_pos.2 hD).ne').congr_deriv ?_
  have h3 := Real.sq_sqrt hD.le
  have h4 := Real.sqrt_pos.2 hD
  set s := √(D d m (radius d m x))
  rw [← h3]
  field_simp
  ring

/-- **`f = r D^{-1/2}` is convex in the tortoise coordinate**, on all of `ℝ`, for every `d ≥ 3` and `m > 0`. -/
theorem convexOn_optRadius : ConvexOn ℝ univ (optRadius d m) := by
  have hdiff : Differentiable ℝ (optRadius d m) := fun x ↦ (hasDerivAt_optRadius x).differentiableAt
  refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn hdiff.differentiableOn (Monotone.monotoneOn (fun x y hxy ↦ ?_) _)
  rw [(hasDerivAt_optRadius x).deriv, (hasDerivAt_optRadius y).deriv]
  have h1 : D d m (radius d m x) ≤ D d m (radius d m y) := by
    rw [D_eq, D_eq]
    have h2 := pow_le_pow_left₀ (radius_pos (d := d) (m := m) x).le (strictMono_radius.monotone hxy) (d - 2)
    have h3 := div_le_div_of_nonneg_left (pow_pos (rPlus_pos (d := d) (m := m)) (d - 2)).le (pow_pos (radius_pos x) _) h2
    linarith
  have h2 := Real.sqrt_le_sqrt h1
  have h3 := inv_anti₀ (Real.sqrt_pos.2 (D_radius_pos x)) h2
  have h4 : (3 : ℝ) ≤ d := by exact_mod_cast hd.out
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ d / 2)
  have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ d / 2 - 1)
  linarith

end Schwarzschild

end Lorentz
