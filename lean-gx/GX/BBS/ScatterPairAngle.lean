import GX.BBS.ScatterSubsystem
import GX.BBS.HSConeRecutCircle

/-!
# The total momentum of two particles: elliptic, parabolic or hyperbolic, as one number is less than, equal to or greater than `1`

Research target `T-gx-scatter-pair-angle` (`roadmap/roadmap.toml`), for Chapter 8 of `lectures/particles`.
Source: `lectures/particles/audit/dossier-5-scattering.md`, § 4.1, § 4.2 and § 10, F2. No ledger label is
claimed. 0 `sorry`.

> Two particles of half-angles `β₁`, `β₂` and relative rapidity `η > 0`. Put
> `Δ = cosh η sin β₁ sin β₂ − cos β₁ cos β₂` […] If `β₁ + β₂ > π`, every `η > 0` gives one disc. `𝒟^ell` is
> `Δ < 1`, and there `cos(Θ/2) = Δ`, `Θ` decreasing from `2(β₁ + β₂) − 2π` to 0. `𝒟^par` is `Δ = 1`. `𝒟^hyp`
> is `Δ > 1`, with a boost of rapidity `2ℓ`, `cosh ℓ = Δ`. (dossier 5, § 4.1)

## The objects (namespace `GX.Scatter`)

* `cross u v`, the cross product of `ℝ^{1,2}`, `⟨u × v | w⟩ = det(u, v, w)`; `lorentz_cross`.
  `axial a b u : v ↦ v + a (u × v) + b u × (u × v)`, one formula for the turns, the boosts and the null turns
  of axis `u`; `minkB_axial`, `axial_eq_self_iff` (the fixed vectors are the line of `u`).
* `turn p φ`, **the turn of angle `φ` around `p ∈ ℍ²`**; `Hyp` is `ℍ²`, in `ℝ^{1,2}`.
* `IsTurnLift p φ P`, **its lift to `G̃`**, for `φ` real: `P = h R̃(φ) h⁻¹` with `h · (1,0,0) = p`. It exists
  (`exists_isTurnLift`), is unique (`IsTurnLift.unique`), is over the turn (`IsTurnLift.lor_apply`), and is the
  end of the path of the lifts of the turns of angles `0` to `φ` (`isTurnLift_of_path`).
* `IsMat A f`: the matrix `A ∈ SL(2,ℝ)` of `f ∈ G̃`, with its sign: `A e^{iπt}` is a positive multiple of
  `e^{iπ f(t)}`. It exists, is unique, multiplicative, and `δ` has the matrix `−1`.

## The theorems

`f = total [P̃₁, P̃₂] = δ^{−1} P̃₁ P̃₂`, `Δ = Dl η β₁ β₂`, `β₁, β₂ ∈ ]0, π[`, `cosh η = −⟨p₁ | p₂⟩`.

* `pair_angle`, **the statement**: for `β₁ + β₂ > π`, the three cases. Here `Δ = 1` implies `p₁ ≠ p₂`.
* `existsUnique_rapidity`: for `β₁ + β₂ > π`, every `Θ ∈ ]0, 2(β₁ + β₂) − 2π[` is the total angle for one and only
  one `η > 0`.
* `pair_elliptic`: `f` is the lift of the turn of angle `Θ = 2 arccos Δ` around a point `c` of `ℍ²`.
  `pair_angle_lt`: `Θ < 2β₁ + 2β₂ − 2π` if `η ≠ 0`, the motion adds mass.
* `pair_hyperbolic`, with `ℓ > 0`, `cosh ℓ = Δ`, and `f` over a boost of rapidity `2ℓ`; `pair_parabolic`, with
  `x ≤ f x` for every `x`. Both without the condition `β₁ + β₂ > π` (the sign in the parabolic case excepted).
* `pair_negative`: if `β₁ + β₂ < π` and `Δ < 1`, `f` is elliptic of angle `−2 arccos Δ < 0`. So the condition on
  `β₁ + β₂` is needed in the elliptic case. `one_le_Dl`: if `β₁ + β₂ = π` then `Δ ≥ 1`.
* `pair_at_rest`: if `p₁ = p₂`, `f` is the lift of the turn of angle `2β₁ + 2β₂ − 2π`. In particular for
  `Δ = 1`, that is `β₁ + β₂ = π`, it is `1` and not parabolic. So `pair_parabolic`, which has no condition on
  `β₁ + β₂`, needs `p₁ ≠ p₂`, and it needs it for `β₁ + β₂ = π` only.
* Instances: `example_golden` (two angles of `270°`, `cosh η = (1 + √5)/2`, `Θ = 4π/5`), `example_thresholds`
  (`cosh η = 3`, `Δ = 1`; `cosh η = 5`, `Δ = 2`), `example_three_moving` (an instance of the theorem on the parts of a
  system, with three different centres).

**The proof.** The dossier proposes a continuity argument in `η`. Here the sign is read directly: the sum of
`det(v, A v)` over an orthonormal basis is `−2 (cosh η cos β₁ sin β₂ + sin β₁ cos β₂)`, which is positive if
`β₁ + β₂ > π` and `Δ ≤ 1`; so `f` moves one point to the right.

## Hypothesis checklist

| target | here |
|---|---|
| turns of angles `2β₁`, `2β₂` « around points at distance `η` » | ✓ points of `Hyp`, `cosh η = −⟨p₁ \| p₂⟩`; the sign of `η` is not used |
| « lifted to the universal cover » | ✓ `IsTurnLift` |
| « the product less one turn » | ✓ `total`, as in `GX.BBS.ScatterSubsystem` |
| `β₁ + β₂ > π` if `Δ < 1` | ✓ carried, and needed: `pair_negative` |
| `Δ = 1` | ✓ nothing more if `β₁ + β₂ > π` (`pair_angle`). ⚠ For any `β₁`, `β₂`, `pair_parabolic` asks `η ≠ 0`, which the dossier has and the title of the target does not say |
| angles | `β_i ∈ ]0, π[`, angles of particles in `]0, 2π[`, the convention of the dossier |

## SCOPE (disclosed)

* **(a)** Algebra in `G̃`. That a disc with two particles has this momentum is relation (N), not proved here; that
  every `η` gives one disc, and that every disc is a double, are F7 of the dossier, not proved here.
* **(b)** The distance is given by `cosh η = −⟨p₁ | p₂⟩`; the metric of `ℍ²` is not defined here.
* **(c)** That `Θ` is decreasing in `η` with limit `0` at `Δ = 1` is clear on `Θ = 2 arccos Δ`; not stated. That it
  takes every value once is `existsUnique_rapidity`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal (`Causal.Flat`) through
`GX.BBS.HSConeRecutCircle` and `GX.BBS.PhotonCircles`, no `Causal.*` import (DEC-33).
-/

noncomputable section

open Set Real Filter Topology
open scoped MatrixGroups ComplexConjugate
open GX.ConeRecutCircle (lor lor_mul lor_inv lor_surjective)

namespace GX.Scatter

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

open Causal.Flat (minkB)

/-! ### The cross product of `ℝ^{1,2}` and the turns -/

/-- The cross product of `ℝ^{1,2}`: `⟨u × v | w⟩ = det (u, v, w)`. The map `v ↦ u × v` is the element
of the Lie algebra of `SO₀(1,2)` of axis `u`. -/
def cross (u : 𝕄) : 𝕄 →ₗ[ℝ] 𝕄 where
  toFun v := mink3 (u.2 1 * v.2 0 - u.2 0 * v.2 1) (u.2 1 * v.1 - u.1 * v.2 1)
    (u.1 * v.2 0 - u.2 0 * v.1)
  map_add' v w := by
    apply mink3_ext <;> simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.fst_add,
      Prod.snd_add, PiLp.add_apply] <;> ring
  map_smul' r v := by
    apply mink3_ext <;> simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.smul_fst,
      Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

theorem cross_apply (u v : 𝕄) : cross u v = mink3 (u.2 1 * v.2 0 - u.2 0 * v.2 1)
    (u.2 1 * v.1 - u.1 * v.2 1) (u.1 * v.2 0 - u.2 0 * v.1) := rfl

theorem minkB_cross (u v w : 𝕄) : minkB (cross u v) w = vol3 u v w := by
  rw [minkB_coords, vol3_eq, cross_apply, mink3_fst, mink3_snd_zero, mink3_snd_one]; ring

/-- The form is not degenerate. -/
theorem eq_of_minkB {x y : 𝕄} (h : ∀ w, minkB x w = minkB y w) : x = y := by
  have h0 := h (mink3 1 0 0)
  have h1 := h (mink3 0 1 0)
  have h2 := h (mink3 0 0 1)
  simp only [minkB_coords, mink3_fst, mink3_snd_zero, mink3_snd_one] at h0 h1 h2
  apply mink3_ext <;> linarith

theorem minkB_lorentz (g : Causal.Flat.lorentz 2) (v w : 𝕄) :
    minkB ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) w) = minkB v w := by
  have h := Causal.Flat.lorentz.minkQ_apply g.2 (v + w)
  have h1 := Causal.Flat.lorentz.minkQ_apply g.2 v
  have h2 := Causal.Flat.lorentz.minkQ_apply g.2 w
  rw [map_add] at h
  simp only [minkQ_coords, minkB_coords, Prod.fst_add, Prod.snd_add, PiLp.add_apply] at h h1 h2 ⊢
  linarith

/-- **`SO₀(1,2)` preserves the cross product.** -/
theorem lorentz_cross (g : Causal.Flat.lorentz 2) (u v : 𝕄) :
    (g : 𝕄 ≃ₗ[ℝ] 𝕄) (cross u v) = cross ((g : 𝕄 ≃ₗ[ℝ] 𝕄) u) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) := by
  refine eq_of_minkB fun w => ?_
  obtain ⟨w, rfl⟩ := (g : 𝕄 ≃ₗ[ℝ] 𝕄).surjective w
  rw [minkB_lorentz, minkB_cross, minkB_cross, vol3_lorentz]

/-- `u × (u × (u × v)) = Q(u) (u × v)`. -/
theorem cross_cross_cross (u v : 𝕄) : cross u (cross u (cross u v)) =
    Causal.Flat.minkQ u • cross u v := by
  simp only [cross_apply, mink3_fst, mink3_snd_zero, mink3_snd_one, minkQ_coords]
  apply mink3_ext <;> simp <;> ring

theorem cross_self (u : 𝕄) : cross u u = 0 := by
  rw [cross_apply]; apply mink3_ext <;> simp <;> ring

theorem cross_smul_self (u : 𝕄) (c : ℝ) : cross u (c • u) = 0 := by
  rw [map_smul, cross_self, smul_zero]

/-- The kernel of `v ↦ u × v` is the line of `u`. -/
theorem cross_eq_zero_iff {u : 𝕄} (hu : u ≠ 0) {v : 𝕄} : cross u v = 0 ↔ ∃ c : ℝ, v = c • u := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => by rw [hc, cross_smul_self]⟩
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun w : 𝕄 => w.2 0) h
  have h2 := congrArg (fun w : 𝕄 => w.2 1) h
  simp only [cross_apply, mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.fst_zero, Prod.snd_zero,
    PiLp.zero_apply] at h0 h1 h2
  by_cases hu0 : u.1 = 0
  · by_cases hu1 : u.2 0 = 0
    · have hu2 : u.2 1 ≠ 0 := fun hu2 => hu (mink3_ext hu0 hu1 hu2)
      refine ⟨v.2 1 / u.2 1, mink3_ext ?_ ?_ ?_⟩ <;> simp <;> field_simp <;>
        simp only [hu0, hu1] at * <;> linarith
    · refine ⟨v.2 0 / u.2 0, mink3_ext ?_ ?_ ?_⟩ <;> simp <;> field_simp <;> linarith
  · refine ⟨v.1 / u.1, mink3_ext ?_ ?_ ?_⟩ <;> simp <;> field_simp <;> linarith

/-- **The element of axis `u`, in one formula**: `v ↦ v + a (u × v) + b u × (u × v)`. It is in `O(1,2)`
if `a² = 2b + b² Q(u)`, `GX.Scatter.minkB_axial`. For `Q(u) = −1`, `a = sin φ`, `b = 1 − cos φ` it is
the turn of angle `φ` around `u`; for `Q(u) = 1`, `a = sinh ζ`, `b = cosh ζ − 1` the boost of rapidity `ζ`
of axis `u`; for `Q(u) = 0`, `b = a²/2`, a null turn. -/
def axial (a b : ℝ) (u : 𝕄) : 𝕄 →ₗ[ℝ] 𝕄 :=
  LinearMap.id + a • cross u + b • (cross u ∘ₗ cross u)

theorem axial_apply (a b : ℝ) (u v : 𝕄) :
    axial a b u v = v + a • cross u v + b • cross u (cross u v) := rfl

/-- The formula gives an isometry of `ℝ^{1,2}`. -/
theorem minkB_axial {a b : ℝ} {u : 𝕄} (h : a ^ 2 = 2 * b + b ^ 2 * Causal.Flat.minkQ u) (v w : 𝕄) :
    minkB (axial a b u v) (axial a b u w) = minkB v w := by
  rw [minkQ_coords] at h
  simp only [axial_apply, cross_apply, minkB_coords, mink3_fst, mink3_snd_zero, mink3_snd_one,
    Prod.fst_add, Prod.snd_add, PiLp.add_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
    smul_eq_mul]
  linear_combination (-(u.2 1 * v.2 0 - u.2 0 * v.2 1) * (u.2 1 * w.2 0 - u.2 0 * w.2 1) +
    (u.2 1 * v.1 - u.1 * v.2 1) * (u.2 1 * w.1 - u.1 * w.2 1) +
    (u.1 * v.2 0 - u.2 0 * v.1) * (u.1 * w.2 0 - u.2 0 * w.1)) * h

/-- **The vectors fixed by an element of axis `u` are the multiples of `u`**, if the element is not the
identity (`b ≠ 0`: if `b = 0`, then `a = 0`). -/
theorem axial_eq_self_iff {a b : ℝ} {u : 𝕄} (h : a ^ 2 = 2 * b + b ^ 2 * Causal.Flat.minkQ u)
    (hb : b ≠ 0) {v : 𝕄} : axial a b u v = v ↔ cross u v = 0 := by
  refine ⟨fun h1 => ?_, fun h1 => by rw [axial_apply, h1, map_zero]; simp⟩
  have h2 : a • cross u v + b • cross u (cross u v) = 0 := by
    rw [axial_apply, add_assoc] at h1
    exact left_eq_add.1 h1.symm
  have h3 := congrArg (cross u) h2
  rw [map_add, map_smul, map_smul, cross_cross_cross, map_zero] at h3
  have h4 : (2 * b) • cross u v = 0 := by
    have : (2 * b) • cross u v = a • (a • cross u v + b • cross u (cross u v)) -
        b • (a • cross u (cross u v) + b • Causal.Flat.minkQ u • cross u v) := by
      rw [show 2 * b = a ^ 2 - b ^ 2 * Causal.Flat.minkQ u by linarith]
      module
    rw [this, h2, h3]; simp
  exact (smul_eq_zero.1 h4).resolve_left (by simpa using hb)

theorem lorentz_axial (g : Causal.Flat.lorentz 2) (a b : ℝ) (u v : 𝕄) :
    (g : 𝕄 ≃ₗ[ℝ] 𝕄) (axial a b u v) = axial a b ((g : 𝕄 ≃ₗ[ℝ] 𝕄) u) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) := by
  simp only [axial_apply, map_add, map_smul, lorentz_cross]

/-- **The turn of angle `φ` around `p ∈ ℍ²`**, in `ℝ^{1,2}`:
`v ↦ v + sin φ (p × v) + (1 − cos φ) p × (p × v)`. -/
def turn (p : 𝕄) (φ : ℝ) : 𝕄 →ₗ[ℝ] 𝕄 := axial (Real.sin φ) (1 - Real.cos φ) p

theorem turn_apply (p : 𝕄) (φ : ℝ) (v : 𝕄) :
    turn p φ v = v + Real.sin φ • cross p v + (1 - Real.cos φ) • cross p (cross p v) := rfl

theorem lorentz_turn (g : Causal.Flat.lorentz 2) (p : 𝕄) (φ : ℝ) (v : 𝕄) :
    (g : 𝕄 ≃ₗ[ℝ] 𝕄) (turn p φ v) = turn ((g : 𝕄 ≃ₗ[ℝ] 𝕄) p) φ ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) :=
  lorentz_axial g _ _ p v

/-- The turn fixes its centre. -/
theorem turn_self (p : 𝕄) (φ : ℝ) : turn p φ p = p := by
  rw [turn_apply, cross_self]; simp

/-- **The hyperbolic plane** `ℍ²`, the future sheet of `{Q = −1}`. -/
def Hyp : Set 𝕄 := {p | Causal.Flat.minkQ p = -1 ∧ 0 < p.1}

/-- The base point `(1, 0, 0)` of `ℍ²`. -/
abbrev base : 𝕄 := Causal.Flat.timeUnit 2

theorem sin_sq_eq (φ : ℝ) {p : 𝕄} (hp : p ∈ Hyp) :
    Real.sin φ ^ 2 = 2 * (1 - Real.cos φ) + (1 - Real.cos φ) ^ 2 * Causal.Flat.minkQ p := by
  rw [hp.1]; linear_combination Real.sin_sq_add_cos_sq φ

/-- Two points of `ℍ²` on one line of `ℝ^{1,2}` are equal. -/
theorem eq_of_cross_eq_zero {p q : 𝕄} (hp : p ∈ Hyp) (hq : q ∈ Hyp) (h : cross p q = 0) : q = p := by
  have hp0 : p ≠ 0 := by rintro rfl; exact lt_irrefl _ hp.2
  obtain ⟨c, rfl⟩ := (cross_eq_zero_iff hp0).1 h
  have h1 := hq.1
  rw [Causal.Flat.minkQ_smul, hp.1] at h1
  have h2 : 0 < c := by
    have := hq.2
    rw [Prod.smul_fst, smul_eq_mul] at this
    exact pos_of_mul_pos_left this hp.2.le
  have : c = 1 := by nlinarith
  rw [this, one_smul]

/-- A turn which is not the identity fixes one point of `ℍ²` only. -/
theorem eq_of_turn_eq {p q : 𝕄} (hp : p ∈ Hyp) (hq : q ∈ Hyp) {φ : ℝ} (hφ : Real.cos φ ≠ 1)
    (h : turn p φ q = q) : q = p :=
  eq_of_cross_eq_zero hp hq ((axial_eq_self_iff (sin_sq_eq φ hp) (sub_ne_zero.2 hφ.symm)).1 h)

theorem base_mem : base ∈ Hyp := ⟨Causal.Flat.minkQ_timeUnit, by simp [Causal.Flat.timeUnit]⟩

theorem lorentz_mem_hyp (g : Causal.Flat.lorentz 2) {p : 𝕄} (hp : p ∈ Hyp) :
    (g : 𝕄 ≃ₗ[ℝ] 𝕄) p ∈ Hyp := by
  refine ⟨by rw [Causal.Flat.lorentz.minkQ_apply g.2, hp.1], ?_⟩
  have h := Causal.Flat.lorentz.isFutureTimelike_apply g.2 (v := p)
    ⟨hp.2, by rw [hp.1]; norm_num⟩
  exact h.1

/-- `SO₀(1,2)` is transitive on `ℍ²`. -/
theorem exists_lor_base {p : 𝕄} (hp : p ∈ Hyp) : ∃ h : GTilde, (lor h : 𝕄 ≃ₗ[ℝ] 𝕄) base = p := by
  obtain ⟨hq, h0⟩ := hp
  rw [minkQ_coords] at hq
  have h1 : 0 < p.1 + p.2 0 := by
    by_contra hn
    push Not at hn
    nlinarith [sq_nonneg (p.2 1)]
  set a := √(p.1 + p.2 0) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 h1
  have ha2 : a ^ 2 = p.1 + p.2 0 := Real.sq_sqrt h1.le
  let M : SL(2, ℝ) := ⟨!![a, 0; p.2 1 / a, 1 / a], by rw [Matrix.det_fin_two_of]; field_simp; ring⟩
  obtain ⟨h, hh⟩ := GTilde.toPSL_surjective (pslMk M)
  refine ⟨h, ?_⟩
  have e : (p.2 1 / a) ^ 2 + (1 / a) ^ 2 = p.1 - p.2 0 := by
    rw [div_pow, div_pow, ha2]; field_simp; linarith
  rw [lor, hh, pslEquivLorentz_mk, spinLorentz_apply, base, timeUnit_eq, spinLinL, spinL_apply]
  have e' : p.2 1 / a * a = p.2 1 := by field_simp
  apply mink3_ext
  · simp [M]; simp only [one_div, inv_pow] at e; linarith
  · simp [M]; simp only [one_div, inv_pow] at e; linarith
  · simp [M]; linarith

theorem lor_rot (φ : ℝ) (v : 𝕄) : (lor (GTilde.rot φ) : 𝕄 ≃ₗ[ℝ] 𝕄) v = turn base φ v := by
  have h1 : Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 = Real.cos φ := by
    have := Real.cos_sq_add_sin_sq (φ / 2)
    have h := Real.cos_two_mul (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h; linarith
  have h2 : 2 * Real.sin (φ / 2) * Real.cos (φ / 2) = Real.sin φ := by
    have h := Real.sin_two_mul (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h; linarith
  have h3 := Real.cos_sq_add_sin_sq (φ / 2)
  rw [lor, GTilde.toPSL_rot, pslEquivLorentz_mk, spinLorentz_apply, base, timeUnit_eq, spinLinL,
    spinL_apply, turn_apply, cross_apply, cross_apply]
  apply mink3_ext
  · simp [slRot]; linear_combination v.1 / 2 * h3
  · simp [slRot]; linear_combination v.2 0 * h1 - v.2 1 * h2 - v.1 / 2 * h3
  · simp [slRot]; linear_combination v.2 1 * h1 + v.2 0 * h2

/-! ### The lift of a turn -/

/-- **`P` is the lift to `G̃` of the turn of real angle `φ` around `p`**, along the one-parameter
group. -/
def IsTurnLift (p : 𝕄) (φ : ℝ) (P : GTilde) : Prop :=
  ∃ h : GTilde, (lor h : 𝕄 ≃ₗ[ℝ] 𝕄) base = p ∧ P = h * GTilde.rot φ * h⁻¹

theorem exists_isTurnLift {p : 𝕄} (hp : p ∈ Hyp) (φ : ℝ) : ∃ P, IsTurnLift p φ P := by
  obtain ⟨h, hh⟩ := exists_lor_base hp
  exact ⟨_, h, hh, rfl⟩

theorem IsTurnLift.isRotLift {p : 𝕄} {φ : ℝ} {P : GTilde} (h : IsTurnLift p φ P) :
    GTilde.IsRotLift φ P := ⟨h.choose, h.choose_spec.2⟩

theorem IsTurnLift.mem_hyp {p : 𝕄} {φ : ℝ} {P : GTilde} (h : IsTurnLift p φ P) : p ∈ Hyp := by
  obtain ⟨h, rfl, -⟩ := h
  exact lorentz_mem_hyp _ base_mem

theorem lor_conj_rot (h : GTilde) (φ : ℝ) (v : 𝕄) : (lor (h * GTilde.rot φ * h⁻¹) : 𝕄 ≃ₗ[ℝ] 𝕄) v =
    turn ((lor h : 𝕄 ≃ₗ[ℝ] 𝕄) base) φ v := by
  rw [lor_mul, lor_mul, lor_inv]
  show (lor h : 𝕄 ≃ₗ[ℝ] 𝕄) ((lor (GTilde.rot φ) : 𝕄 ≃ₗ[ℝ] 𝕄) ((lor h : 𝕄 ≃ₗ[ℝ] 𝕄).symm v)) = _
  rw [lor_rot, lorentz_turn, LinearEquiv.apply_symm_apply]

/-- Its image in `SO₀(1,2)` is the turn of angle `φ` around `p`. -/
theorem IsTurnLift.lor_apply {p : 𝕄} {φ : ℝ} {P : GTilde} (h : IsTurnLift p φ P) (v : 𝕄) :
    (lor P : 𝕄 ≃ₗ[ℝ] 𝕄) v = turn p φ v := by
  obtain ⟨h, rfl, rfl⟩ := h
  exact lor_conj_rot h φ v

theorem toPSL_eq_of_lor {f g : GTilde} (h : ∀ v, (lor f : 𝕄 ≃ₗ[ℝ] 𝕄) v = (lor g : 𝕄 ≃ₗ[ℝ] 𝕄) v) :
    GTilde.toPSL f = GTilde.toPSL g :=
  pslEquivLorentz.injective (Subtype.ext (LinearEquiv.ext h))

/-- **It is the lift along the one-parameter group, and the only one**: a path `φ ↦ R φ` of lifts of
the turns around `p`, continuous, from `1`, is made of the elements of `IsTurnLift`. -/
theorem isTurnLift_of_path {p : 𝕄} (hp : p ∈ Hyp) {R : ℝ → GTilde}
    (hR : ∀ φ v, (lor (R φ) : 𝕄 ≃ₗ[ℝ] 𝕄) v = turn p φ v) (hc : Continuous fun φ => R φ 0)
    (h0 : R 0 = 1) (φ : ℝ) : IsTurnLift p φ (R φ) := by
  obtain ⟨h, rfl⟩ := exists_lor_base hp
  exact ⟨h, rfl, GTilde.eq_conj_rot_of_lift h
    (fun ψ => toPSL_eq_of_lor fun v => by rw [hR, lor_conj_rot]) hc h0 φ⟩

/-- The lift depends only on the centre and on the real angle. -/
theorem IsTurnLift.unique {p : 𝕄} {φ : ℝ} {P P' : GTilde} (h : IsTurnLift p φ P)
    (h' : IsTurnLift p φ P') : P = P' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  refine GTilde.eq_conj_rot_of_lift g' (R := fun ψ => g * GTilde.rot ψ * g⁻¹)
    (fun ψ => toPSL_eq_of_lor fun v => by rw [lor_conj_rot, lor_conj_rot, hg, hg']) ?_ ?_ φ
  · show Continuous fun ψ : ℝ => g (g⁻¹ 0 + ψ / (2 * π))
    exact (GTilde.continuous g).comp (continuous_const.add (continuous_id.div_const _))
  · rw [GTilde.rot_zero, mul_one, mul_inv_cancel]

/-! ### The matrix of an element of `G̃`: the sign is determined -/

/-- The direction `e^{iπt}` of `ℝ²` over the point `t` of `ℝP̃¹`. -/
def dir (t : ℝ) : ℂ := (Circle.exp (π * t) : ℂ)

theorem dir_ne (t : ℝ) : dir t ≠ 0 := Circle.coe_ne_zero _

theorem dir_re (t : ℝ) : (dir t).re = Real.cos (π * t) := by
  rw [dir, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem dir_im (t : ℝ) : (dir t).im = Real.sin (π * t) := by
  rw [dir, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- **The matrix `A ∈ SL(2,ℝ)` of `f ∈ G̃`**: `A e^{iπt}` is a *positive* multiple of `e^{iπ f(t)}`. -/
def IsMat (A : SL(2, ℝ)) (f : GTilde) : Prop :=
  ∀ t, ∃ r : ℝ, 0 < r ∧ slLin A (dir t) = (r : ℂ) * dir (f t)

theorem slLin_ofReal_mul (A : SL(2, ℝ)) (r : ℝ) (z : ℂ) : slLin A ((r : ℂ) * z) = (r : ℂ) * slLin A z := by
  have := (slLin A).map_smul r z
  simpa [Complex.real_smul] using this

theorem IsMat.mul {A B : SL(2, ℝ)} {f g : GTilde} (hA : IsMat A f) (hB : IsMat B g) :
    IsMat (A * B) (f * g) := fun t => by
  obtain ⟨r, hr, h1⟩ := hB t
  obtain ⟨s, hs, h2⟩ := hA (g t)
  refine ⟨r * s, by positivity, ?_⟩
  rw [slLin_mul, LinearMap.comp_apply, h1, slLin_ofReal_mul, h2, GTilde.coe_mul_apply]
  push_cast; ring

theorem IsMat.inv {A : SL(2, ℝ)} {f : GTilde} (hA : IsMat A f) : IsMat A⁻¹ f⁻¹ := fun t => by
  obtain ⟨r, hr, h1⟩ := hA (f⁻¹ t)
  rw [GTilde.apply_inv_apply] at h1
  refine ⟨r⁻¹, by positivity, ?_⟩
  have h2 : dir t = (r⁻¹ : ℝ) * slLin A (dir (f⁻¹ t)) := by
    rw [h1, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  rw [h2, slLin_ofReal_mul, slLin_inv_apply]

theorem isMat_rot (φ : ℝ) : IsMat (slRot (φ / 2)) (GTilde.rot φ) := fun t => by
  refine ⟨1, one_pos, ?_⟩
  rw [slLin_slRot, dir, dir, GTilde.rot_apply, ← Circle.coe_mul, ← Circle.exp_add, Complex.ofReal_one,
    one_mul]
  congr 2
  field_simp; ring

theorem slLin_neg (A : SL(2, ℝ)) (z : ℂ) : slLin (-A) z = -slLin A z := by
  rw [slLin_apply, slLin_apply]
  apply Complex.ext <;> simp <;> ring

/-- Every element of `G̃` has a matrix. -/
theorem exists_isMat (f : GTilde) : ∃ A, IsMat A f := by
  obtain ⟨A, hA⟩ := pslMk_surjective (GTilde.toPSL f)
  have hne : ∀ t, slLin A (dir t) ≠ 0 := fun t => slLin_ne_zero A (dir_ne t)
  have h1 : ∀ t, ∃ c : ℝ, slLin A (dir t) = (c : ℂ) * dir (f t) := fun t => by
    refine (RP1.mk_eq_mk_iff (dir_ne _) (hne t)).1 ?_
    have h := GTilde.proj_apply f t
    rw [← hA, pslMk_smul, RP1.proj_eq_mk, RP1.proj_eq_mk, RP1.sl_smul_mk A (Circle.coe_ne_zero _)] at h
    exact h
  choose c hc using h1
  have hc0 : ∀ t, c t ≠ 0 := fun t h => hne t (by rw [hc, h]; simp)
  have hce : c = fun t => (slLin A (dir t) * conj (dir (f t))).re := by
    funext t
    rw [hc, mul_assoc, Complex.mul_conj, dir, Circle.normSq_coe]
    simp
  have hdir : Continuous dir := by
    have : Continuous fun t : ℝ => Circle.exp (π * t) := by fun_prop
    exact RP1.continuous_coe.comp this
  have hcc : Continuous c := by
    rw [hce]
    exact Complex.continuous_re.comp (((continuous_slLin A).comp hdir).mul
      (Complex.continuous_conj.comp (hdir.comp (GTilde.continuous f))))
  have hs : (∀ t, 0 < c t) ∨ ∀ t, c t < 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨⟨s, hs⟩, t, ht⟩ := hn
    obtain ⟨z, hz⟩ := intermediate_value_univ s t hcc (show (0 : ℝ) ∈ Icc (c s) (c t) from ⟨hs, ht⟩)
    exact hc0 z hz
  rcases hs with hs | hs
  · exact ⟨A, fun t => ⟨c t, hs t, hc t⟩⟩
  · refine ⟨-A, fun t => ⟨-c t, by linarith [hs t], ?_⟩⟩
    rw [slLin_neg, hc]; push_cast; ring

/-- The matrix is over the class in `PSL(2,ℝ)`. -/
theorem IsMat.toPSL_eq {A : SL(2, ℝ)} {f : GTilde} (hA : IsMat A f) : GTilde.toPSL f = pslMk A := by
  refine psl_eq_of_forall_proj fun t => ?_
  obtain ⟨r, hr, h⟩ := hA t
  rw [← GTilde.proj_apply, pslMk_smul, RP1.proj_eq_mk, RP1.proj_eq_mk,
    RP1.sl_smul_mk A (Circle.coe_ne_zero _)]
  rw [show slLin A (Circle.exp (π * t) : ℂ) = (r : ℂ) * dir (f t) from h, RP1.mk_ofReal_mul hr.ne']
  rfl

theorem isMat_delta_inv : IsMat (-1) GTilde.delta⁻¹ := fun t => by
  refine ⟨1, one_pos, ?_⟩
  have e : GTilde.delta⁻¹ t = t - 1 := by
    have := GTilde.delta_zpow_apply (-1) t
    rw [zpow_neg_one] at this
    rw [this]; push_cast; ring
  rw [slLin_neg, slLin_one, LinearMap.id_apply, e, Complex.ofReal_one, one_mul]
  apply Complex.ext
  · rw [Complex.neg_re, dir_re, dir_re, show π * (t - 1) = π * t - π by ring, Real.cos_sub_pi]
  · rw [Complex.neg_im, dir_im, dir_im, show π * (t - 1) = π * t - π by ring, Real.sin_sub_pi]

/-- The form `det (v, A v)` in the direction of `t` has the sign of `sin π(f t − t)`. -/
theorem IsMat.slQuad_dir {A : SL(2, ℝ)} {f : GTilde} (hA : IsMat A f) (t : ℝ) :
    ∃ r : ℝ, 0 < r ∧ slQuad A (Real.cos (π * t)) (Real.sin (π * t)) = r * Real.sin (π * (f t - t)) := by
  obtain ⟨r, hr, h⟩ := hA t
  refine ⟨r, hr, ?_⟩
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [slLin_apply] at h1 h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, dir_re, dir_im] at h1 h2
  rw [mul_sub, Real.sin_sub]
  unfold slQuad
  linear_combination Real.cos (π * t) * h2 - Real.sin (π * t) * h1

/-- **Two matrices of one element are equal.** -/
theorem IsMat.unique {A B : SL(2, ℝ)} {f : GTilde} (hA : IsMat A f) (hB : IsMat B f) : A = B := by
  have h1 : pslMk A = pslMk B := hA.toPSL_eq.symm.trans hB.toPSL_eq
  rw [pslMk_eq_pslMk_iff] at h1
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h1
  simp only [Fintype.card_fin] at hr
  have e : ∀ z, slLin (A⁻¹ * B) z = (r : ℂ) * z := fun z => by
    have e' : ∀ i j, ((A⁻¹ * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j = if i = j then r else 0 := by
      intro i j; rw [← hrA, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [slLin_apply]
    apply Complex.ext <;> simp [e']
  obtain ⟨a, ha, h2⟩ := hA 0
  obtain ⟨b, hb, h3⟩ := hB 0
  have h4 : slLin B (dir 0) = (r : ℂ) * slLin A (dir 0) := by
    have := congrArg (slLin A) (e (dir 0))
    rwa [slLin_mul, LinearMap.comp_apply, slLin_apply_inv, slLin_ofReal_mul] at this
  rw [h2, h3, ← mul_assoc, ← Complex.ofReal_mul] at h4
  have h5 : b = r * a := by
    have := mul_right_cancel₀ (dir_ne _) h4
    exact_mod_cast this
  have hr1 : r = 1 := by
    have h6 : 0 < r := by
      by_contra hn
      push Not at hn
      nlinarith
    nlinarith
  have h7 : A⁻¹ * B = 1 := by
    ext i j
    rw [← hrA, hr1]; simp
  rw [inv_mul_eq_one] at h7
  exact h7

/-! ### Two particles -/

theorem IsMat.trace_eq {A : SL(2, ℝ)} {f : GTilde} (hA : IsMat A f) (he : GTilde.IsElliptic f) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) = 2 * Real.cos (GTilde.angle f / 2) := by
  obtain ⟨h, hf⟩ := GTilde.isRotLift_angle (Or.inl he)
  obtain ⟨H, hH⟩ := exists_isMat h
  have h1 : IsMat (H * slRot (GTilde.angle f / 2) * H⁻¹) f := by
    have := (hH.mul (isMat_rot (GTilde.angle f))).mul hH.inv
    rwa [← hf] at this
  rw [hA.unique h1, sl_trace_conj]
  simp [slRot, Matrix.trace_fin_two_of]; ring

/-- Where an element moves a point by less than one turn, the sign of `det (v, A v)` says in which
direction. -/
theorem IsMat.lt_iff {A : SL(2, ℝ)} {f : GTilde} (hA : IsMat A f) {t : ℝ} (h1 : t - 1 < f t)
    (h2 : f t < t + 1) :
    (0 < slQuad A (Real.cos (π * t)) (Real.sin (π * t)) ↔ t < f t) ∧
      (slQuad A (Real.cos (π * t)) (Real.sin (π * t)) < 0 ↔ f t < t) := by
  obtain ⟨r, hr, h⟩ := hA.slQuad_dir t
  rw [h]
  have hpi := Real.pi_pos
  rcases lt_trichotomy (f t) t with h3 | h3 | h3
  · have : Real.sin (π * (f t - t)) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    exact ⟨⟨fun h => by nlinarith, fun h => by linarith⟩, ⟨fun _ => h3, fun _ => by nlinarith⟩⟩
  · rw [h3]; simp
  · have : 0 < Real.sin (π * (f t - t)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    exact ⟨⟨fun _ => h3, fun _ => by positivity⟩, ⟨fun h => by nlinarith, fun h => by linarith⟩⟩

/-- **The number `Δ`** of two particles of half-angles `β₁`, `β₂` at the distance `η`. -/
def Dl (η β₁ β₂ : ℝ) : ℝ :=
  Real.cosh η * Real.sin β₁ * Real.sin β₂ - Real.cos β₁ * Real.cos β₂

/-- The matrix of the pair, in the frame of the first particle. -/
theorem pair_frame {p₁ p₂ : 𝕄} {η β₁ β₂ : ℝ} (hη : Real.cosh η = -minkB p₁ p₂) {P₁ P₂ : GTilde}
    (h₁ : IsTurnLift p₁ (2 * β₁) P₁) (h₂ : IsTurnLift p₂ (2 * β₂) P₂) :
    ∃ (h : GTilde) (F : SL(2, ℝ)), IsMat F (h⁻¹ * total [P₁, P₂] * h) ∧
      Matrix.trace (F : Matrix (Fin 2) (Fin 2) ℝ) = 2 * Dl η β₁ β₂ ∧
      slQuad F 1 0 + slQuad F 0 1 =
        -2 * (Real.cos β₁ * Real.sin β₂ * Real.cosh η + Real.sin β₁ * Real.cos β₂) := by
  obtain ⟨h, rfl, rfl⟩ := h₁
  obtain ⟨g, rfl, rfl⟩ := h₂
  obtain ⟨K, hK⟩ := exists_isMat (h⁻¹ * g)
  refine ⟨h, (-1) * (slRot β₁ * (K * slRot β₂ * K⁻¹)), ?_, ?_⟩
  · have e : h⁻¹ * total [h * GTilde.rot (2 * β₁) * h⁻¹, g * GTilde.rot (2 * β₂) * g⁻¹] * h =
        GTilde.delta⁻¹ * (GTilde.rot (2 * β₁) * ((h⁻¹ * g) * GTilde.rot (2 * β₂) * (h⁻¹ * g)⁻¹)) := by
      have hc : h⁻¹ * GTilde.delta⁻¹ = GTilde.delta⁻¹ * h⁻¹ :=
        Subgroup.mem_center_iff.1 (Subgroup.inv_mem _ GTilde.delta_mem_center) h⁻¹
      have hd : GTilde.delta ^ (1 - (([h * GTilde.rot (2 * β₁) * h⁻¹,
          g * GTilde.rot (2 * β₂) * g⁻¹] : List GTilde).length : ℤ)) = GTilde.delta⁻¹ := by
        rw [show (1 - (([h * GTilde.rot (2 * β₁) * h⁻¹,
          g * GTilde.rot (2 * β₂) * g⁻¹] : List GTilde).length : ℤ)) = -1 by simp, zpow_neg_one]
      rw [total, hd, ← mul_assoc, hc]
      simp only [List.prod_cons, List.prod_nil]
      group
    rw [e]
    have hr : ∀ β, IsMat (slRot β) (GTilde.rot (2 * β)) := fun β => by
      have := isMat_rot (2 * β)
      rwa [show 2 * β / 2 = β by ring] at this
    exact isMat_delta_inv.mul ((hr β₁).mul ((hK.mul (hr β₂)).mul hK.inv))
  · -- `cosh η` is half the sum of the squares of the entries of `K`
    have hch : Real.cosh η = ((K : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        (K : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 + (K : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
        (K : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2) / 2 := by
      have e1 : minkB ((lor h : 𝕄 ≃ₗ[ℝ] 𝕄) base) ((lor g : 𝕄 ≃ₗ[ℝ] 𝕄) base) =
          minkB base ((lor (h⁻¹ * g) : 𝕄 ≃ₗ[ℝ] 𝕄) base) := by
        rw [← minkB_lorentz (lor h) base]
        congr 1
        show _ = ((lor h * lor (h⁻¹ * g) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) base
        rw [← lor_mul, mul_inv_cancel_left]
      rw [hη, e1, lor, hK.toPSL_eq, pslEquivLorentz_mk, spinLorentz_apply, base, timeUnit_eq, spinLinL,
        spinL_apply, minkB_coords]
      simp
    have hdet := sl_det K
    rw [Dl, hch]
    constructor
    · rw [neg_one_mul, sl_trace_neg, Matrix.trace_fin_two]
      simp [slRot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
      linear_combination (-2 * Real.cos β₁ * Real.cos β₂) * hdet
    · rw [neg_one_mul, slQuad_neg, slQuad_neg]
      simp [slQuad, slRot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
      linear_combination (-2 * Real.sin β₁ * Real.cos β₂) * hdet

/-- An element which is not elliptic and moves every point by less than one turn has a fixed point. -/
theorem exists_fixed_of_bounds {f : GTilde} (hb : ∀ x, x - 1 < f x ∧ f x < x + 1)
    (hf : ¬ GTilde.IsElliptic f) : ∃ x, f x = x := by
  obtain ⟨k, f₀, ⟨x, hx⟩, rfl⟩ := GTilde.exists_delta_zpow_mul_of_not_isElliptic hf
  refine ⟨x, ?_⟩
  have h := hb x
  rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply, hx] at h ⊢
  have h1 : (k : ℝ) < 1 := by linarith [h.2]
  have h2 : (-1 : ℝ) < k := by linarith [h.1]
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  simp

theorem cos_two_mul_ne_one {β : ℝ} (hβ : β ∈ Ioo 0 π) : Real.cos (2 * β) ≠ 1 := by
  have := Real.sin_pos_of_mem_Ioo hβ
  rw [Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq β]

/-- Two points at the distance `0` are equal. -/
theorem eq_of_cosh_eq_one {p q : 𝕄} (hp : p ∈ Hyp) (hq : q ∈ Hyp) (h : -minkB p q = 1) : p = q := by
  obtain ⟨g, rfl⟩ := exists_lor_base hp
  obtain ⟨q, rfl⟩ := (lor g : 𝕄 ≃ₗ[ℝ] 𝕄).surjective q
  have h1 : (lor g : 𝕄 ≃ₗ[ℝ] 𝕄) q ∈ Hyp := hq
  rw [minkB_lorentz] at h
  have h2 := h1.1
  rw [Causal.Flat.lorentz.minkQ_apply (lor g).2, minkQ_coords] at h2
  rw [base, timeUnit_eq, minkB_coords] at h
  simp at h
  congr 1
  rw [base, timeUnit_eq]
  have h3 : q.2 0 ^ 2 + q.2 1 ^ 2 = 0 := by rw [h] at h2; linarith
  apply mink3_ext
  · simp [h]
  · simp; nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
  · simp; nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]

section Pair

variable {p₁ p₂ : 𝕄} {η β₁ β₂ : ℝ} {P₁ P₂ : GTilde}

theorem pair_bounds (h₁ : IsTurnLift p₁ (2 * β₁) P₁) (h₂ : IsTurnLift p₂ (2 * β₂) P₂)
    (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π) (x : ℝ) :
    x - 1 < total [P₁, P₂] x ∧ total [P₁, P₂] x < x + 1 := by
  have h1 := isSlow_iff.1 (h₁.isRotLift.isSlow (by linarith [hβ₁.1]) (by linarith [hβ₁.2])) (P₂ x)
  have h2 := isSlow_iff.1 (h₂.isRotLift.isSlow (by linarith [hβ₂.1]) (by linarith [hβ₂.2])) x
  rw [GTilde.delta_apply] at h1 h2
  have e : total [P₁, P₂] x = P₁ (P₂ x) - 1 := by
    rw [total_apply]
    simp only [List.prod_cons, List.prod_nil, mul_one, GTilde.coe_mul_apply, List.length_cons, List.length_nil]
    push_cast; ring
  rw [e]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The matrix of the pair has trace `2Δ`. -/
theorem pair_trace (hη : Real.cosh η = -minkB p₁ p₂) (h₁ : IsTurnLift p₁ (2 * β₁) P₁)
    (h₂ : IsTurnLift p₂ (2 * β₂) P₂) : ∃ A, IsMat A (total [P₁, P₂]) ∧
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) = 2 * Dl η β₁ β₂ := by
  obtain ⟨h, F, hF, ht, -⟩ := pair_frame hη h₁ h₂
  obtain ⟨H, hH⟩ := exists_isMat h
  refine ⟨H * F * H⁻¹, ?_, by rw [sl_trace_conj, ht]⟩
  have := (hH.mul hF).mul hH.inv
  rwa [show h * (h⁻¹ * total [P₁, P₂] * h) * h⁻¹ = total [P₁, P₂] by group] at this

theorem pair_trSq (hη : Real.cosh η = -minkB p₁ p₂) (h₁ : IsTurnLift p₁ (2 * β₁) P₁)
    (h₂ : IsTurnLift p₂ (2 * β₂) P₂) :
    PSL2.trSq (GTilde.toPSL (total [P₁, P₂])) = 4 * Dl η β₁ β₂ ^ 2 := by
  obtain ⟨A, hA, ht⟩ := pair_trace hη h₁ h₂
  rw [hA.toPSL_eq, PSL2.trSq_mk, ht]; ring

/-- The pair moves one point in the direction given by the sign of one number. -/
theorem pair_moves (hη : Real.cosh η = -minkB p₁ p₂) (h₁ : IsTurnLift p₁ (2 * β₁) P₁)
    (h₂ : IsTurnLift p₂ (2 * β₂) P₂) (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π) :
    (Real.cos β₁ * Real.sin β₂ * Real.cosh η + Real.sin β₁ * Real.cos β₂ < 0 →
      ∃ x, x < total [P₁, P₂] x) ∧
    (0 < Real.cos β₁ * Real.sin β₂ * Real.cosh η + Real.sin β₁ * Real.cos β₂ →
      ∃ x, total [P₁, P₂] x < x) := by
  obtain ⟨h, F, hF, -, hq⟩ := pair_frame hη h₁ h₂
  set f := total [P₁, P₂] with hf
  have hb := pair_bounds h₁ h₂ hβ₁ hβ₂
  have hb' : ∀ x, x - 1 < (h⁻¹ * f * h) x ∧ (h⁻¹ * f * h) x < x + 1 := fun x => by
    have e : (h⁻¹ * f * h) x = h⁻¹ (f (h x)) := rfl
    have h1 := GTilde.strictMono h⁻¹ (hb (h x)).1
    have h2 := GTilde.strictMono h⁻¹ (hb (h x)).2
    rw [show h x - 1 = h x + ((-1 : ℤ) : ℝ) by push_cast; ring, GTilde.map_add_int,
      GTilde.inv_apply_apply] at h1
    rw [show h x + 1 = h x + ((1 : ℤ) : ℝ) by push_cast; ring, GTilde.map_add_int,
      GTilde.inv_apply_apply] at h2
    rw [Int.cast_neg, Int.cast_one] at h1
    rw [Int.cast_one] at h2
    rw [e]; constructor <;> linarith
  have hup : ∀ x, x < (h⁻¹ * f * h) x → h x < f (h x) := fun x hx => by
    have := GTilde.strictMono h hx
    rwa [show (h⁻¹ * f * h) x = h⁻¹ (f (h x)) from rfl, GTilde.apply_inv_apply] at this
  have hdn : ∀ x, (h⁻¹ * f * h) x < x → f (h x) < h x := fun x hx => by
    have := GTilde.strictMono h hx
    rwa [show (h⁻¹ * f * h) x = h⁻¹ (f (h x)) from rfl, GTilde.apply_inv_apply] at this
  have h0 := hF.lt_iff (hb' 0).1 (hb' 0).2
  have h1 := hF.lt_iff (hb' (1 / 2)).1 (hb' (1 / 2)).2
  rw [show π * (0 : ℝ) = 0 by ring, Real.cos_zero, Real.sin_zero] at h0
  rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
  constructor
  · intro hs
    rcases lt_or_ge 0 (slQuad F 1 0) with h3 | h3
    · exact ⟨_, hup _ (h0.1.1 h3)⟩
    · exact ⟨_, hup _ (h1.1.1 (by linarith))⟩
  · intro hs
    rcases lt_or_ge (slQuad F 1 0) 0 with h3 | h3
    · exact ⟨_, hdn _ (h0.2.1 h3)⟩
    · exact ⟨_, hdn _ (h1.2.1 (by linarith))⟩

/-- The sign of the number above, if `Δ ≤ 1`. -/
theorem sign_neg (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π) (hs : π < β₁ + β₂) (hΔ : Dl η β₁ β₂ ≤ 1) :
    Real.cos β₁ * Real.sin β₂ * Real.cosh η + Real.sin β₁ * Real.cos β₂ < 0 := by
  have s1 := Real.sin_pos_of_mem_Ioo hβ₁
  have s2 := Real.sin_pos_of_mem_Ioo hβ₂
  have hc := Real.one_le_cosh η
  rw [Dl] at hΔ
  rcases le_or_gt (Real.cos β₁) 0 with h | h
  · have h1 : Real.sin (β₁ + β₂) < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hβ₁.2, hβ₂.2]) (by linarith)
    rw [Real.sin_add] at h1
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 h) s2.le) (sub_nonneg.2 hc)]
  · have h1 : Real.cos β₁ + Real.cos β₂ < 0 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := π - β₂) (y := β₁) (by linarith [hβ₂.2])
        hβ₁.2.le (by linarith)
      rw [Real.cos_pi_sub] at this; linarith
    have h2 : Real.sin β₁ * (Real.cos β₁ * Real.sin β₂ * Real.cosh η + Real.sin β₁ * Real.cos β₂) < 0 := by
      have := Real.sin_sq_add_cos_sq β₁
      nlinarith
    exact (pos_iff_neg_of_mul_neg h2).1 s1

theorem sign_pos (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π) (hs : β₁ + β₂ < π) (hΔ : Dl η β₁ β₂ ≤ 1) :
    0 < Real.cos β₁ * Real.sin β₂ * Real.cosh η + Real.sin β₁ * Real.cos β₂ := by
  have := sign_neg (η := η) (β₁ := π - β₁) (β₂ := π - β₂) ⟨by linarith [hβ₁.2], by linarith [hβ₁.1]⟩
    ⟨by linarith [hβ₂.2], by linarith [hβ₂.1]⟩ (by linarith) (by
      rw [Dl] at hΔ ⊢
      simp only [Real.cos_pi_sub, Real.sin_pi_sub]; linarith)
  simp only [Real.cos_pi_sub, Real.sin_pi_sub] at this
  linarith

theorem neg_one_lt_Dl (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π) :
    -1 < Dl η β₁ β₂ := by
  have s1 := Real.sin_pos_of_mem_Ioo hβ₁
  have s2 := Real.sin_pos_of_mem_Ioo hβ₂
  have hc := Real.one_le_cosh η
  have h1 : Real.cos (β₁ + β₂) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
    have h2 : (0 : ℝ) < n := by
      by_contra h3
      push Not at h3
      nlinarith [hβ₁.1, hβ₂.1, Real.pi_pos]
    have h3 : (n : ℝ) < 1 := by
      by_contra h3
      push Not at h3
      nlinarith [hβ₁.2, hβ₂.2, Real.pi_pos]
    have : 0 < n := by exact_mod_cast h2
    have : n < 1 := by exact_mod_cast h3
    omega
  rw [Real.cos_add] at h1
  rw [Dl]
  nlinarith [mul_nonneg (mul_nonneg s1.le s2.le) (sub_nonneg.2 hc)]

/-- **Two particles at rest**: turns of angles `φ₁`, `φ₂` around one point. The total momentum is the lift of
the turn of angle `φ₁ + φ₂ − 2π` around it. If `φ₁ + φ₂ = 2π` it is `1`. -/
theorem pair_at_rest {p : 𝕄} {φ₁ φ₂ : ℝ} {P₁ P₂ : GTilde} (h₁ : IsTurnLift p φ₁ P₁)
    (h₂ : IsTurnLift p φ₂ P₂) : IsTurnLift p (φ₁ + φ₂ - 2 * π) (total [P₁, P₂]) := by
  obtain ⟨h, hh, rfl⟩ := h₁
  obtain rfl := h₂.unique ⟨h, hh, rfl⟩
  refine ⟨h, hh, GTilde.ext' fun x => ?_⟩
  have e1 : total [h * GTilde.rot φ₁ * h⁻¹, h * GTilde.rot φ₂ * h⁻¹] x =
      h (h⁻¹ x + φ₂ / (2 * π) + φ₁ / (2 * π)) - 1 := by
    rw [total_apply]
    simp only [List.prod_cons, List.prod_nil, mul_one, GTilde.coe_mul_apply, GTilde.inv_apply_apply,
      GTilde.rot_apply, List.length_cons, List.length_nil]
    push_cast; ring
  have e2 : (h * GTilde.rot (φ₁ + φ₂ - 2 * π) * h⁻¹) x =
      h (h⁻¹ x + φ₂ / (2 * π) + φ₁ / (2 * π) + ((-1 : ℤ) : ℝ)) := by
    simp only [GTilde.coe_mul_apply, GTilde.rot_apply]
    congr 1
    push_cast; field_simp; ring
  rw [e1, e2, GTilde.map_add_int]; push_cast; ring

/-- **Slower than light.** If `β₁ + β₂ > π` and `Δ < 1`, the total momentum is a turn of real angle
`Θ ∈ ]0, 2π[` around a point `c` of `ℍ²`, with `cos(Θ/2) = Δ`. -/
theorem pair_elliptic (hη : Real.cosh η = -minkB p₁ p₂) (h₁ : IsTurnLift p₁ (2 * β₁) P₁)
    (h₂ : IsTurnLift p₂ (2 * β₂) P₂) (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π) (hs : π < β₁ + β₂)
    (hΔ : Dl η β₁ β₂ < 1) :
    IsSlow (total [P₁, P₂]) ∧ Real.cos (GTilde.angle (total [P₁, P₂]) / 2) = Dl η β₁ β₂ ∧
      GTilde.angle (total [P₁, P₂]) = 2 * Real.arccos (Dl η β₁ β₂) ∧
      ∃ c, IsTurnLift c (GTilde.angle (total [P₁, P₂])) (total [P₁, P₂]) := by
  have hl := neg_one_lt_Dl (η := η) hβ₁ hβ₂
  have he : GTilde.IsElliptic (total [P₁, P₂]) := by
    show PSL2.trSq _ < 4
    rw [pair_trSq hη h₁ h₂]; nlinarith
  obtain ⟨x, hx⟩ := (pair_moves hη h₁ h₂ hβ₁ hβ₂).1 (sign_neg hβ₁ hβ₂ hs hΔ.le)
  have hslow : IsSlow (total [P₁, P₂]) := isSlow_iff.2 fun y =>
    ⟨GTilde.lt_apply_of_forall_ne he.apply_ne hx y, by
      rw [GTilde.delta_apply]; exact (pair_bounds h₁ h₂ hβ₁ hβ₂ y).2⟩
  obtain ⟨A, hA, ht⟩ := pair_trace hη h₁ h₂
  have hcos : Real.cos (GTilde.angle (total [P₁, P₂]) / 2) = Dl η β₁ β₂ := by
    have := hA.trace_eq he
    linarith
  refine ⟨hslow, hcos, ?_, ?_⟩
  · rw [← hcos, Real.arccos_cos (by linarith [hslow.2.1]) (by linarith [hslow.2.2])]; ring
  · obtain ⟨h, hh⟩ := GTilde.isRotLift_angle (Or.inl he)
    exact ⟨_, h, rfl, hh⟩

/-- **Motion adds mass**: the total angle is less than `2(β₁ + β₂) − 2π`, its value at rest. -/
theorem pair_angle_lt (hη : Real.cosh η = -minkB p₁ p₂) (h0 : η ≠ 0) (h₁ : IsTurnLift p₁ (2 * β₁) P₁)
    (h₂ : IsTurnLift p₂ (2 * β₂) P₂) (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π) (hs : π < β₁ + β₂)
    (hΔ : Dl η β₁ β₂ < 1) : GTilde.angle (total [P₁, P₂]) < 2 * β₁ + 2 * β₂ - 2 * π := by
  obtain ⟨hsl, hc, -, -⟩ := pair_elliptic hη h₁ h₂ hβ₁ hβ₂ hs hΔ
  have s1 := Real.sin_pos_of_mem_Ioo hβ₁
  have s2 := Real.sin_pos_of_mem_Ioo hβ₂
  have hch : 1 < Real.cosh η := Real.one_lt_cosh.2 h0
  have h3 : Real.cos (β₁ + β₂ - π) < Real.cos (GTilde.angle (total [P₁, P₂]) / 2) := by
    rw [hc, Real.cos_sub_pi, Real.cos_add, Dl]
    nlinarith [mul_pos (mul_pos s1 s2) (sub_pos.2 hch)]
  by_contra hn
  push Not at hn
  exact h3.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hsl.2.2]) (by linarith))

/-- **Faster than light.** If `Δ > 1`, the total momentum is hyperbolic, with a fixed point; it is
over a boost of rapidity `2ℓ`, `cosh ℓ = Δ`. No condition on `β₁ + β₂`. -/
theorem pair_hyperbolic (hη : Real.cosh η = -minkB p₁ p₂) (h₁ : IsTurnLift p₁ (2 * β₁) P₁)
    (h₂ : IsTurnLift p₂ (2 * β₂) P₂) (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π)
    (hΔ : 1 < Dl η β₁ β₂) :
    GTilde.IsHyperbolic (total [P₁, P₂]) ∧ (∃ x, total [P₁, P₂] x = x) ∧
      ∃ ℓ, 0 < ℓ ∧ Real.cosh ℓ = Dl η β₁ β₂ ∧
        ∃ g : Causal.Flat.lorentz 2, lor (total [P₁, P₂]) = g * HS.boost (d := 2) 0 (2 * ℓ) * g⁻¹ := by
  have hh : GTilde.IsHyperbolic (total [P₁, P₂]) := by
    show 4 < PSL2.trSq _
    rw [pair_trSq hη h₁ h₂]; nlinarith
  refine ⟨hh, ?_, Real.arcosh (Dl η β₁ β₂), Real.arcosh_pos hΔ, Real.cosh_arcosh hΔ.le, ?_⟩
  · exact exists_fixed_of_bounds (pair_bounds h₁ h₂ hβ₁ hβ₂) hh.not_isElliptic
  · set ℓ := Real.arcosh (Dl η β₁ β₂)
    have h3 : PSL2.trSq (pslMk (boostSL (2 * ℓ))) = 4 * Dl η β₁ β₂ ^ 2 := by
      rw [PSL2.trSq_mk, ← Real.cosh_arcosh hΔ.le, Real.cosh_eq]
      simp only [boostSL, Matrix.trace_fin_two_of]
      rw [show 2 * ℓ / 2 = ℓ by ring]; ring
    obtain ⟨c, hc⟩ := PSL2.IsHyperbolic.exists_conj_of_trSq_eq (g := pslMk (boostSL (2 * ℓ)))
      (g' := GTilde.toPSL (total [P₁, P₂])) (by show 4 < PSL2.trSq _; rw [h3]; nlinarith) hh
      (by rw [h3, pair_trSq hη h₁ h₂])
    refine ⟨pslEquivLorentz c, ?_⟩
    rw [lor, hc, map_mul, map_mul, map_inv, pslEquivLorentz_mk, spinLorentz_boostSL]

/-- **At the speed of light.** If `Δ = 1` and the points are different, the total momentum is
parabolic, with a fixed point; if moreover `β₁ + β₂ > π` it is positive, `x ≤ f x` for every `x`. -/
theorem pair_parabolic (hη : Real.cosh η = -minkB p₁ p₂) (h0 : η ≠ 0) (h₁ : IsTurnLift p₁ (2 * β₁) P₁)
    (h₂ : IsTurnLift p₂ (2 * β₂) P₂) (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π)
    (hΔ : Dl η β₁ β₂ = 1) :
    GTilde.IsParabolic (total [P₁, P₂]) ∧ (∃ x, total [P₁, P₂] x = x) ∧
      (π < β₁ + β₂ → ∀ x, x ≤ total [P₁, P₂] x) := by
  have hb := pair_bounds h₁ h₂ hβ₁ hβ₂
  have ht : PSL2.trSq (GTilde.toPSL (total [P₁, P₂])) = 4 := by rw [pair_trSq hη h₁ h₂, hΔ]; norm_num
  have hfix : ∃ x, total [P₁, P₂] x = x :=
    exists_fixed_of_bounds hb fun h => (show PSL2.trSq _ < 4 from h).ne ht
  have hp : GTilde.IsParabolic (total [P₁, P₂]) := by
    refine ⟨ht, fun h1 => h0 ?_⟩
    -- otherwise the product of the two turns is the identity, and they have the same centre
    have hl1 : lor (total [P₁, P₂]) = 1 := by rw [lor, h1, map_one]
    have hl2 : lor P₁ * lor P₂ = 1 := by
      have e : P₁ * P₂ = GTilde.delta * total [P₁, P₂] := by
        rw [total]; simp
      rw [← lor_mul, e, lor_mul, hl1, lor, GTilde.toPSL_delta, map_one, mul_one]
    have h3 : turn p₁ (2 * β₁) p₂ = p₂ := by
      rw [← h₁.lor_apply]
      have := congrArg (fun g : Causal.Flat.lorentz 2 => (g : 𝕄 ≃ₗ[ℝ] 𝕄) p₂) hl2
      have h4 : (lor P₁ : 𝕄 ≃ₗ[ℝ] 𝕄) ((lor P₂ : 𝕄 ≃ₗ[ℝ] 𝕄) p₂) = p₂ := this
      rwa [h₂.lor_apply, turn_self] at h4
    have h5 := eq_of_turn_eq h₁.mem_hyp h₂.mem_hyp (cos_two_mul_ne_one hβ₁) h3
    rw [h5, ← Causal.Flat.minkQ_eq_minkB, h₁.mem_hyp.1] at hη
    by_contra h6
    exact (Real.one_lt_cosh.2 h6).ne' (by linarith)
  refine ⟨hp, hfix, fun hs => hp.le_apply hfix ?_⟩
  exact (pair_moves hη h₁ h₂ hβ₁ hβ₂).1 (sign_neg hβ₁ hβ₂ hs hΔ.le)

/-- **The condition `β₁ + β₂ > π` is needed in the elliptic case.** If `β₁ + β₂ < π` and `Δ < 1`, the
total momentum is elliptic, with `cos(Θ/2) = Δ`, but its real angle is in `]−2π, 0[`: no disc has it.
(If `β₁ + β₂ = π`, then `Δ ≥ 1`: `GX.Scatter.one_le_Dl`.) -/
theorem pair_negative (hη : Real.cosh η = -minkB p₁ p₂) (h₁ : IsTurnLift p₁ (2 * β₁) P₁)
    (h₂ : IsTurnLift p₂ (2 * β₂) P₂) (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π) (hs : β₁ + β₂ < π)
    (hΔ : Dl η β₁ β₂ < 1) :
    GTilde.IsElliptic (total [P₁, P₂]) ∧ GTilde.angle (total [P₁, P₂]) = -(2 * Real.arccos (Dl η β₁ β₂)) ∧
      GTilde.angle (total [P₁, P₂]) ∈ Ioo (-(2 * π)) 0 := by
  have hl := neg_one_lt_Dl (η := η) hβ₁ hβ₂
  have he : GTilde.IsElliptic (total [P₁, P₂]) := by
    show PSL2.trSq _ < 4
    rw [pair_trSq hη h₁ h₂]; nlinarith
  obtain ⟨x, hx⟩ := (pair_moves hη h₁ h₂ hβ₁ hβ₂).2 (sign_pos hβ₁ hβ₂ hs hΔ.le)
  have hlt : ∀ y, total [P₁, P₂] y < y := by
    intro y
    by_contra hy
    push Not at hy
    exact (GTilde.lt_apply_of_forall_ne he.apply_ne
      (lt_of_le_of_ne hy (he.apply_ne y).symm) x).not_ge hx.le
  have h3 : GTilde.angle (total [P₁, P₂]) < 0 := by
    have := CircleDeg1Lift.translationNumber_lt_of_forall_lt_add
      ((total [P₁, P₂] : CircleDeg1Liftˣ) : CircleDeg1Lift) (GTilde.continuous _) (z := 0)
      fun y => by rw [add_zero]; exact hlt y
    rw [GTilde.angle]; nlinarith [Real.pi_pos]
  have h4 : -(2 * π) < GTilde.angle (total [P₁, P₂]) := by
    have := CircleDeg1Lift.lt_translationNumber_of_forall_add_lt
      ((total [P₁, P₂] : CircleDeg1Liftˣ) : CircleDeg1Lift) (GTilde.continuous _) (z := -1)
      fun y => by rw [← sub_eq_add_neg]; exact (pair_bounds h₁ h₂ hβ₁ hβ₂ y).1
    rw [GTilde.angle]; nlinarith [Real.pi_pos]
  obtain ⟨A, hA, ht⟩ := pair_trace hη h₁ h₂
  have hcos : Real.cos (GTilde.angle (total [P₁, P₂]) / 2) = Dl η β₁ β₂ := by
    have := hA.trace_eq he
    linarith
  refine ⟨he, ?_, h4, h3⟩
  rw [← hcos, ← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith)]; ring

theorem one_le_Dl (hβ₁ : β₁ ∈ Ioo 0 π) (hs : β₁ + β₂ = π) : 1 ≤ Dl η β₁ β₂ := by
  obtain rfl : β₂ = π - β₁ := by linarith
  have s1 := Real.sin_pos_of_mem_Ioo hβ₁
  rw [Dl, Real.sin_pi_sub, Real.cos_pi_sub]
  nlinarith [Real.sin_sq_add_cos_sq β₁, mul_nonneg (mul_self_nonneg (Real.sin β₁))
    (sub_nonneg.2 (Real.one_le_cosh η))]

/-- **Two particles: the total momentum.** Turns of angles `2β₁`, `2β₂ ∈ ]0, 2π[` around points `p₁`, `p₂`
of `ℍ²` at the distance `η`, lifted to `G̃`; `f = δ^{−1} P̃₁ P̃₂`;
`Δ = cosh η sin β₁ sin β₂ − cos β₁ cos β₂`. If `β₁ + β₂ > π`, `f` is a turn of real angle `Θ ∈ ]0, 2π[`
with `cos(Θ/2) = Δ`, parabolic with a fixed point, or hyperbolic with a fixed point, as `Δ < 1`, `Δ = 1`
or `Δ > 1`; in every case `Δ > −1`. The points may be equal: then `Δ = −cos(β₁ + β₂) < 1`. -/
theorem pair_angle (hη : Real.cosh η = -minkB p₁ p₂) (h₁ : IsTurnLift p₁ (2 * β₁) P₁)
    (h₂ : IsTurnLift p₂ (2 * β₂) P₂) (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π) (hs : π < β₁ + β₂) :
    (Dl η β₁ β₂ < 1 → IsSlow (total [P₁, P₂]) ∧
      Real.cos (GTilde.angle (total [P₁, P₂]) / 2) = Dl η β₁ β₂) ∧
    (Dl η β₁ β₂ = 1 → GTilde.IsParabolic (total [P₁, P₂]) ∧ ∃ x, total [P₁, P₂] x = x) ∧
    (1 < Dl η β₁ β₂ → GTilde.IsHyperbolic (total [P₁, P₂]) ∧ ∃ x, total [P₁, P₂] x = x) ∧
    -1 < Dl η β₁ β₂ := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, neg_one_lt_Dl hβ₁ hβ₂⟩
  · exact ⟨(pair_elliptic hη h₁ h₂ hβ₁ hβ₂ hs h).1, (pair_elliptic hη h₁ h₂ hβ₁ hβ₂ hs h).2.1⟩
  · have h0' : η ≠ 0 := by
      rintro rfl
      rw [Dl, Real.cosh_zero] at h
      have h1 : Real.cos (β₁ + β₂ - π) = 1 := by rw [Real.cos_sub_pi, Real.cos_add]; linarith
      have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hβ₁.2, hβ₂.2])
        (show 0 < β₁ + β₂ - π by linarith)
      rw [Real.cos_zero, h1] at h2
      exact lt_irrefl _ h2
    exact ⟨(pair_parabolic hη h0' h₁ h₂ hβ₁ hβ₂ h).1, (pair_parabolic hη h0' h₁ h₂ hβ₁ hβ₂ h).2.1⟩
  · exact ⟨(pair_hyperbolic hη h₁ h₂ hβ₁ hβ₂ h).1, (pair_hyperbolic hη h₁ h₂ hβ₁ hβ₂ h).2.1⟩

end Pair

/-! ### Instances -/

/-- The point of `ℍ²` at the distance `η` of the base point, in the direction `x`. -/
def pt (η : ℝ) : 𝕄 := mink3 (Real.cosh η) (Real.sinh η) 0

theorem pt_mem (η : ℝ) : pt η ∈ Hyp := by
  refine ⟨?_, by simpa [pt] using Real.cosh_pos η⟩
  rw [minkQ_coords]; simp [pt]
  linarith [Real.cosh_sq η]

theorem cosh_pt (η : ℝ) : Real.cosh η = -minkB base (pt η) := by
  rw [base, timeUnit_eq, minkB_coords]; simp [pt]

/-- **The total angle determines the rapidity.** If `β₁ + β₂ > π`, every `Θ ∈ ]0, 2(β₁ + β₂) − 2π[` is the
total angle of two turns of angles `2β₁`, `2β₂` at the distance `η`, for one and only one `η > 0`. -/
theorem existsUnique_rapidity {β₁ β₂ Θ : ℝ} (hβ₁ : β₁ ∈ Ioo 0 π) (hβ₂ : β₂ ∈ Ioo 0 π) (h0 : 0 < Θ)
    (h1 : Θ < 2 * β₁ + 2 * β₂ - 2 * π) :
    ∃! η : ℝ, 0 < η ∧ ∀ ⦃p₁ p₂ : 𝕄⦄ ⦃P₁ P₂ : GTilde⦄, Real.cosh η = -minkB p₁ p₂ → IsTurnLift p₁ (2 * β₁) P₁ →
      IsTurnLift p₂ (2 * β₂) P₂ → IsSlow (total [P₁, P₂]) ∧ GTilde.angle (total [P₁, P₂]) = Θ := by
  have hπ := Real.pi_pos
  have s1 := Real.sin_pos_of_mem_Ioo hβ₁
  have s2 := Real.sin_pos_of_mem_Ioo hβ₂
  have hs : 0 < Real.sin β₁ * Real.sin β₂ := mul_pos s1 s2
  have hlt : Real.cos (Θ / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hβ₁.2, hβ₂.2]) (by linarith)
  have hgt : -Real.cos (β₁ + β₂) < Real.cos (Θ / 2) := by
    rw [← Real.cos_sub_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hβ₁.2, hβ₂.2]) (by linarith)
  have hc : 1 < (Real.cos (Θ / 2) + Real.cos β₁ * Real.cos β₂) / (Real.sin β₁ * Real.sin β₂) := by
    rw [lt_div_iff₀ hs]; rw [Real.cos_add] at hgt; linarith
  have hD : Dl (Real.arcosh ((Real.cos (Θ / 2) + Real.cos β₁ * Real.cos β₂) /
      (Real.sin β₁ * Real.sin β₂))) β₁ β₂ = Real.cos (Θ / 2) := by
    rw [Dl, Real.cosh_arcosh hc.le]; field_simp; ring
  refine ⟨_, ⟨Real.arcosh_pos hc, fun p₁ p₂ P₁ P₂ hη h₁ h₂ => ?_⟩, fun η' ⟨h0', h'⟩ => ?_⟩
  · have h := pair_elliptic hη h₁ h₂ hβ₁ hβ₂ (by linarith) (by rw [hD]; exact hlt)
    refine ⟨h.1, ?_⟩
    rw [h.2.2.1, hD, Real.arccos_cos (by linarith) (by linarith [hβ₁.2, hβ₂.2])]; ring
  · obtain ⟨P₁, hP₁⟩ := exists_isTurnLift base_mem (2 * β₁)
    obtain ⟨P₂, hP₂⟩ := exists_isTurnLift (pt_mem η') (2 * β₂)
    obtain ⟨h2, h3⟩ := h' (cosh_pt η') hP₁ hP₂
    obtain ⟨A, hA, ht⟩ := pair_trace (cosh_pt η') hP₁ hP₂
    have h4 := hA.trace_eq h2.1
    rw [ht, h3, Dl] at h4
    have h5 : Real.cosh η' = (Real.cos (Θ / 2) + Real.cos β₁ * Real.cos β₂) / (Real.sin β₁ * Real.sin β₂) := by
      rw [eq_div_iff hs.ne']; linarith
    rw [← h5, Real.arcosh_cosh h0'.le]

theorem base_ne_pt {η : ℝ} (h : η ≠ 0) : base ≠ pt η := fun e => by
  have h1 := congrArg Prod.fst e
  rw [base, timeUnit_eq] at h1
  simp only [pt, mink3_fst] at h1
  exact (Real.one_lt_cosh.2 h).ne h1

theorem Dl_three_quarters (η : ℝ) : Dl η (3 * π / 4) (3 * π / 4) = (Real.cosh η - 1) / 2 := by
  rw [Dl, show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four,
    Real.cos_pi_div_four]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linear_combination (Real.cosh η / 4 - 1 / 4) * this

theorem three_quarters_mem : 3 * π / 4 ∈ Ioo 0 π := ⟨by positivity, by linarith [Real.pi_pos]⟩

theorem cos_two_pi_div_five : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination this / 8

/-- **The example**: two particles of angle `270°`, `cosh η = (1 + √5)/2`. All the hypotheses of
`GX.Scatter.pair_angle` hold, and the total angle is `144° = 4π/5`. -/
theorem example_golden : ∃ (η : ℝ) (P₁ P₂ : GTilde), 0 < η ∧ Real.cosh η = (1 + √5) / 2 ∧
    Real.cosh η = -minkB base (pt η) ∧ base ≠ pt η ∧
    IsTurnLift base (2 * (3 * π / 4)) P₁ ∧ IsTurnLift (pt η) (2 * (3 * π / 4)) P₂ ∧
    3 * π / 4 ∈ Ioo 0 π ∧ π < 3 * π / 4 + 3 * π / 4 ∧ Dl η (3 * π / 4) (3 * π / 4) < 1 ∧
    IsSlow (total [P₁, P₂]) ∧ GTilde.angle (total [P₁, P₂]) = 4 * π / 5 := by
  have h5 : 1 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5' : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : 1 < (1 + √5) / 2 := by linarith
  set η := Real.arcosh ((1 + √5) / 2)
  have hc : Real.cosh η = (1 + √5) / 2 := Real.cosh_arcosh h1.le
  have h0 : 0 < η := Real.arcosh_pos h1
  obtain ⟨P₁, hP₁⟩ := exists_isTurnLift base_mem (2 * (3 * π / 4))
  obtain ⟨P₂, hP₂⟩ := exists_isTurnLift (pt_mem η) (2 * (3 * π / 4))
  have hD : Dl η (3 * π / 4) (3 * π / 4) = Real.cos (2 * π / 5) := by
    rw [Dl_three_quarters, hc, cos_two_pi_div_five]; ring
  have hD1 : Dl η (3 * π / 4) (3 * π / 4) < 1 := by rw [Dl_three_quarters, hc]; linarith
  have hs : π < 3 * π / 4 + 3 * π / 4 := by linarith [Real.pi_pos]
  have h := pair_elliptic (cosh_pt η) hP₁ hP₂ three_quarters_mem three_quarters_mem hs hD1
  refine ⟨η, P₁, P₂, h0, hc, cosh_pt η, base_ne_pt h0.ne', hP₁, hP₂, three_quarters_mem, hs, hD1, h.1, ?_⟩
  rw [h.2.2.1, hD, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]; ring

/-- The two other cases, for the same angles: `cosh η = 3` gives `Δ = 1`, `cosh η = 5` gives `Δ = 2`. -/
theorem example_thresholds :
    (∃ (η : ℝ) (P₁ P₂ : GTilde), base ≠ pt η ∧ Real.cosh η = 3 ∧ IsTurnLift base (2 * (3 * π / 4)) P₁ ∧
      IsTurnLift (pt η) (2 * (3 * π / 4)) P₂ ∧ Dl η (3 * π / 4) (3 * π / 4) = 1 ∧
      GTilde.IsParabolic (total [P₁, P₂]) ∧ (∃ x, total [P₁, P₂] x = x) ∧ ∀ x, x ≤ total [P₁, P₂] x) ∧
    ∃ (η : ℝ) (P₁ P₂ : GTilde), base ≠ pt η ∧ Real.cosh η = 5 ∧ IsTurnLift base (2 * (3 * π / 4)) P₁ ∧
      IsTurnLift (pt η) (2 * (3 * π / 4)) P₂ ∧ Dl η (3 * π / 4) (3 * π / 4) = 2 ∧
      GTilde.IsHyperbolic (total [P₁, P₂]) ∧ ∃ x, total [P₁, P₂] x = x := by
  have hs : π < 3 * π / 4 + 3 * π / 4 := by linarith [Real.pi_pos]
  constructor
  · have hc : Real.cosh (Real.arcosh 3) = 3 := Real.cosh_arcosh (by norm_num)
    have h0 : Real.arcosh 3 ≠ 0 := (Real.arcosh_pos (by norm_num)).ne'
    obtain ⟨P₁, hP₁⟩ := exists_isTurnLift base_mem (2 * (3 * π / 4))
    obtain ⟨P₂, hP₂⟩ := exists_isTurnLift (pt_mem (Real.arcosh 3)) (2 * (3 * π / 4))
    have hD : Dl (Real.arcosh 3) (3 * π / 4) (3 * π / 4) = 1 := by rw [Dl_three_quarters, hc]; norm_num
    have h := pair_parabolic (cosh_pt _) h0 hP₁ hP₂ three_quarters_mem three_quarters_mem hD
    exact ⟨_, P₁, P₂, base_ne_pt h0, hc, hP₁, hP₂, hD, h.1, h.2.1, h.2.2 hs⟩
  · have hc : Real.cosh (Real.arcosh 5) = 5 := Real.cosh_arcosh (by norm_num)
    have h0 : Real.arcosh 5 ≠ 0 := (Real.arcosh_pos (by norm_num)).ne'
    obtain ⟨P₁, hP₁⟩ := exists_isTurnLift base_mem (2 * (3 * π / 4))
    obtain ⟨P₂, hP₂⟩ := exists_isTurnLift (pt_mem (Real.arcosh 5)) (2 * (3 * π / 4))
    have hD : Dl (Real.arcosh 5) (3 * π / 4) (3 * π / 4) = 2 := by rw [Dl_three_quarters, hc]; norm_num
    have h := pair_hyperbolic (cosh_pt _) hP₁ hP₂ three_quarters_mem three_quarters_mem
      (by rw [hD]; norm_num)
    exact ⟨_, P₁, P₂, base_ne_pt h0, hc, hP₁, hP₂, hD, h.1, h.2.1⟩

/-- **An instance of the theorem on the parts of a system, with three different centres**
(`GX.Scatter.isSlow_part_of_isRotLift`): the two particles of `GX.Scatter.example_golden`, and a third
one of angle `300°` at the centre `c` of their total momentum. The whole has the angle `84° = 7π/15`. -/
theorem example_three_moving : ∃ (p₁ p₂ c : 𝕄) (P₁ P₂ P₃ : GTilde), p₁ ≠ p₂ ∧ c ≠ p₁ ∧ c ≠ p₂ ∧
    IsTurnLift p₁ (3 * π / 2) P₁ ∧ IsTurnLift p₂ (3 * π / 2) P₂ ∧ IsTurnLift c (5 * π / 3) P₃ ∧
    GTilde.angle (total ([] ++ [P₁, P₂] ++ [P₃])) = 7 * π / 15 ∧
    GTilde.angle (total [P₁, P₂]) = 4 * π / 5 ∧
    (∀ P ∈ [] ++ [P₁, P₂] ++ [P₃], ∃ θ, 0 < θ ∧ θ < 2 * π ∧ GTilde.IsRotLift θ P) ∧
    IsSlow (total [P₁, P₂]) := by
  obtain ⟨η, P₁, P₂, h0, -, hη, hne, h₁, h₂, hm, hs, hD, hsl, hang⟩ := example_golden
  obtain ⟨-, -, -, c, hc⟩ := pair_elliptic hη h₁ h₂ hm hm hs hD
  rw [hang] at hc
  obtain ⟨h, hh, hf⟩ := id hc
  rw [show 2 * (3 * π / 4) = 3 * π / 2 by ring] at h₁ h₂
  have hcos : Real.cos (3 * π / 2) ≠ 1 := by
    rw [show 3 * π / 2 = 2 * (3 * π / 4) by ring]; exact cos_two_mul_ne_one hm
  have hl : ∀ v, turn c (4 * π / 5) v = turn base (3 * π / 2) (turn (pt η) (3 * π / 2) v) := fun v => by
    rw [← hc.lor_apply, ← h₂.lor_apply, ← h₁.lor_apply]
    have e : lor (total [P₁, P₂]) = lor P₁ * lor P₂ := by
      have e : P₁ * P₂ = GTilde.delta * total [P₁, P₂] := by
        rw [total]; simp
      rw [← lor_mul, e, lor_mul, lor, lor, GTilde.toPSL_delta, map_one, one_mul]
    rw [e]; rfl
  have hinj : ∀ v, turn base (3 * π / 2) v = base → v = base := fun v hv => by
    rw [← h₁.lor_apply] at hv
    have h3 : (lor P₁ : 𝕄 ≃ₗ[ℝ] 𝕄) base = base := by rw [h₁.lor_apply, turn_self]
    exact (lor P₁ : 𝕄 ≃ₗ[ℝ] 𝕄).injective (hv.trans h3.symm)
  have hcp : c ≠ base := by
    rintro rfl
    have h3 := hl base
    rw [turn_self] at h3
    exact hne (eq_of_turn_eq (pt_mem η) base_mem hcos (hinj _ h3.symm))
  have hcq : c ≠ pt η := by
    rintro rfl
    have h3 := hl (pt η)
    rw [turn_self, turn_self] at h3
    exact hne (eq_of_turn_eq base_mem (pt_mem η) hcos h3.symm).symm
  let P₃ := h * GTilde.rot (5 * π / 3) * h⁻¹
  have h₃ : IsTurnLift c (5 * π / 3) P₃ := ⟨h, hh, rfl⟩
  have hw : GTilde.angle (total ([] ++ [P₁, P₂] ++ [P₃])) = 7 * π / 15 := by
    have e : total ([] ++ [P₁, P₂] ++ [P₃]) = h * GTilde.rot (7 * π / 15) * h⁻¹ := by
      refine GTilde.ext' fun x => ?_
      rw [total_append, hf]
      have e1 : (h * GTilde.rot (4 * π / 5) * h⁻¹) ([P₃].prod x) =
          (h * GTilde.rot (4 * π / 5 + 5 * π / 3) * h⁻¹) x := by
        rw [GTilde.rot_add, List.prod_singleton, ← GTilde.coe_mul_apply]
        congr 2
        simp only [P₃]; group
      have e2 : h * GTilde.rot (4 * π / 5 + 5 * π / 3) * h⁻¹ =
          GTilde.delta ^ (1 : ℤ) * (h * GTilde.rot (7 * π / 15) * h⁻¹) := by
        rw [show 4 * π / 5 + 5 * π / 3 = 2 * π + 7 * π / 15 by ring, GTilde.rot_add, GTilde.rot_two_pi,
          zpow_one]
        have := Subgroup.mem_center_iff.1 GTilde.delta_mem_center h
        rw [← mul_assoc, this]; group
      rw [e1, e2, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]
      simp
    rw [e, GTilde.angle_conj, GTilde.angle_rot]
  have hl' : ∀ P ∈ [] ++ [P₁, P₂] ++ [P₃], ∃ θ, 0 < θ ∧ θ < 2 * π ∧ GTilde.IsRotLift θ P := by
    intro P hP
    have hpi := Real.pi_pos
    simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨_, by positivity, by linarith, h₁.isRotLift⟩
    · exact ⟨_, by positivity, by linarith, h₂.isRotLift⟩
    · exact ⟨_, by positivity, by linarith, h₃.isRotLift⟩
  exact ⟨base, pt η, c, P₁, P₂, P₃, hne, hcp, hcq, h₁, h₂, h₃, hw, hang, hl',
    (isSlow_part_of_isRotLift hl' (by simp) (by rw [hw]; positivity)).1⟩

end GX.Scatter
