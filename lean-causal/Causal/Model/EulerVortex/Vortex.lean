import Causal.Model.PdeNegative.Fluid

/-!
# The moving vortex, a solution of the equations of Euler

Target `T-loc-euler-vortex` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: there is no label. The hand proof is the argument (2) of
the entry `euler-incompressible` of `programme/pde/atlas.toml`:

> The steady vortex f(r)(-y_2, y_1), f(r) a smooth function of r^2, 0 for r >= R, has the pressure - int_r^infinity s f(s)^2 ds, which is 0 for r >= R; it
> does not depend on the other coordinates. Moved at the velocity c, with c added, it is a solution v equal to the constant solution (c,0) outside a cylinder B
> […]. Place B in { sigma >= sigma(p) }, tangent to { sigma = sigma(p) } at p

Let `a`, `b` be orthonormal in `ℝⁿ`, `A = a.(x - x(p) - c (t - t(p))) - 1`, `B = b.(x - x(p) - c (t - t(p)))`, `S = A² + B²`.

* `velocity a b c p = c + f(S) (A b - B a)`, `pressure a b c p = ½ ∫_1^S f²`, with `f = profile`, of class `C^∞`, `0` exactly on `[1, ∞[`. The radius is `1`.
* **`navierStokesAt_vortex`**: the pair satisfies the equations of Euler on `ℝ × ℝⁿ` (`NavierStokesAt 0`, the predicate of `Causal.Model.PdeNegative.Fluid`).
* `vortex_eq`: it is `(c, 0)` for `S ≥ 1`. `vortex_eq_of_lt`: so where `a.(x - c t)` is less than at `p`. **`velocity_not_eventuallyEq`**: the velocity is not `c`
  near `p`.
* `exists_orthogonal`: `b` exists for `n ≥ 2`.

## The sign of the pressure

Along the flow, `A' = -f B`, `B' = f A`, `S' = 0`. So the acceleration is `-f(S)² (A a + B b)`, and `∇q = f(S)² (A a + B b)`: `q` increases with the distance to
the axis, and is `≤ 0`. This is the sign of the atlas: `½ ∫_1^{r²} f(s)² ds = - ∫_r^1 s f(s²)² ds`.

## Hypothesis checklist

No text. All the hypotheses are in the statements.

## SCOPE (disclosed)

* `movingForm`, `primitive`, `coordA`, `coordB`, `sq` are auxiliary.
* The Laplacian of the vortex is not `0`: it is not a solution for a viscosity `ν ≠ 0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.EulerVortex

open Set TopologicalSpace Topology Filter Causality PdeNegative
open scoped ContDiff

section Vortex

variable {n : ℕ} {a b c : Fin n → ℝ} {p z : ℝ × (Fin n → ℝ)}

/-- The linear form `a.(x - c t)` on `ℝ × ℝⁿ`: it is `0` at `(1, c)`. -/
noncomputable def movingForm (a c : Fin n → ℝ) : ℝ × (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j, a j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)) -
    c j • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ))

theorem movingForm_apply (w : ℝ × (Fin n → ℝ)) : movingForm a c w = ∑ j, a j * (w.2 j - c j * w.1) := by
  simp [movingForm]

theorem movingForm_one : movingForm a c (1, c) = 0 := by simp [movingForm_apply]

theorem movingForm_space (w : Fin n → ℝ) : movingForm a c (0, w) = ∑ j, a j * w j := by simp [movingForm_apply]

/-- The profile of the vortex: of class `C^∞`, and `0` exactly on `[1, ∞[`. -/
noncomputable def profile : ℝ → ℝ := flat 1 (-1)

theorem profile_contDiff : ContDiff ℝ ∞ profile := flat_contDiff

theorem profile_eq_zero_iff {s : ℝ} : profile s = 0 ↔ 1 ≤ s := flat_eq_zero_iff.trans ⟨fun h => by linarith, fun h => by linarith⟩

/-- Twice the pressure: the primitive of `profile²` which is `0` at `1`, so on `[1, ∞[`. -/
noncomputable def primitive (s : ℝ) : ℝ := ∫ r in (1 : ℝ)..s, profile r ^ 2

theorem primitive_hasDerivAt (s : ℝ) : HasDerivAt primitive (profile s ^ 2) s := by
  have h : Continuous fun r => profile r ^ 2 := profile_contDiff.continuous.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem primitive_contDiff : ContDiff ℝ ∞ primitive := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s => (primitive_hasDerivAt s).differentiableAt, ?_⟩
  rw [show deriv primitive = fun s => profile s ^ 2 from funext fun s => (primitive_hasDerivAt s).deriv]
  exact profile_contDiff.pow 2

theorem primitive_eq_zero {s : ℝ} (hs : 1 ≤ s) : primitive s = 0 := by
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun r hr => ?_)
  rw [uIoc_of_le hs] at hr
  rw [profile_eq_zero_iff.2 hr.1.le]; simp

/-- The coordinate along `a`, from the axis of the vortex. -/
noncomputable def coordA (a c : Fin n → ℝ) (p z : ℝ × (Fin n → ℝ)) : ℝ := movingForm a c (z - p) - 1

/-- The coordinate along `b`. -/
noncomputable def coordB (b c : Fin n → ℝ) (p z : ℝ × (Fin n → ℝ)) : ℝ := movingForm b c (z - p)

/-- The square of the distance to the axis. -/
noncomputable def sq (a b c : Fin n → ℝ) (p z : ℝ × (Fin n → ℝ)) : ℝ := coordA a c p z ^ 2 + coordB b c p z ^ 2

/-- **The moving vortex**: `c + f(A² + B²) (A b - B a)`. -/
noncomputable def velocity (a b c : Fin n → ℝ) (p z : ℝ × (Fin n → ℝ)) : Fin n → ℝ := fun i =>
  c i + profile (sq a b c p z) * (coordA a c p z * b i - coordB b c p z * a i)

/-- **Its pressure**, `½ ∫_1^{A² + B²} f²`. -/
noncomputable def pressure (a b c : Fin n → ℝ) (p z : ℝ × (Fin n → ℝ)) : ℝ := primitive (sq a b c p z) / 2

theorem coordA_hasFDerivAt : HasFDerivAt (coordA a c p) (movingForm a c) z :=
  ((movingForm a c).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)).sub_const 1

theorem coordB_hasFDerivAt : HasFDerivAt (coordB b c p) (movingForm b c) z :=
  (movingForm b c).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)

theorem sq_hasFDerivAt : HasFDerivAt (sq a b c p)
    ((2 * coordA a c p z) • movingForm a c + (2 * coordB b c p z) • movingForm b c) z := by
  have h := ((coordA_hasFDerivAt (a := a) (c := c) (p := p) (z := z)).pow 2).add ((coordB_hasFDerivAt (b := b) (c := c) (p := p) (z := z)).pow 2)
  exact h.congr_fderiv (by simp)

theorem coordA_contDiff : ContDiff ℝ ∞ (coordA a c p) := ((movingForm a c).contDiff.comp (contDiff_id.sub contDiff_const)).sub contDiff_const

theorem coordB_contDiff : ContDiff ℝ ∞ (coordB b c p) := (movingForm b c).contDiff.comp (contDiff_id.sub contDiff_const)

theorem sq_contDiff : ContDiff ℝ ∞ (sq a b c p) := (coordA_contDiff.pow 2).add (coordB_contDiff.pow 2)

theorem velocity_contDiff : ContDiff ℝ ∞ (velocity a b c p) := contDiff_pi.2 fun _ =>
  contDiff_const.add ((profile_contDiff.comp sq_contDiff).mul ((coordA_contDiff.mul contDiff_const).sub (coordB_contDiff.mul contDiff_const)))

theorem pressure_contDiff : ContDiff ℝ ∞ (pressure a b c p) := (primitive_contDiff.comp sq_contDiff).div_const 2

theorem velocity_hasFDerivAt (i : Fin n) : HasFDerivAt (fun y => velocity a b c p y i)
    (profile (sq a b c p z) • (b i • movingForm a c - a i • movingForm b c) +
      (coordA a c p z * b i - coordB b c p z * a i) • (deriv profile (sq a b c p z) •
        ((2 * coordA a c p z) • movingForm a c + (2 * coordB b c p z) • movingForm b c))) z := by
  have h1 := (profile_contDiff.differentiable (by simp) (sq a b c p z)).hasDerivAt.comp_hasFDerivAt z (sq_hasFDerivAt (a := a) (b := b) (c := c) (p := p))
  have h2 := (((coordA_hasFDerivAt (a := a) (c := c) (p := p) (z := z)).mul_const (b i)).sub
    ((coordB_hasFDerivAt (b := b) (c := c) (p := p) (z := z)).mul_const (a i)))
  exact (h1.mul h2).const_add (c i)

theorem pressure_hasFDerivAt : HasFDerivAt (pressure a b c p)
    ((profile (sq a b c p z) ^ 2) • (coordA a c p z • movingForm a c + coordB b c p z • movingForm b c)) z := by
  have h1 := ((primitive_hasDerivAt (sq a b c p z)).comp_hasFDerivAt z (sq_hasFDerivAt (a := a) (b := b) (c := c) (p := p))).mul_const (2⁻¹)
  refine (h1.congr_fderiv ?_)
  ext w <;> simp <;> ring

/-- **The moving vortex satisfies the equations of Euler**, with the pressure `½ ∫_1^{A² + B²} f²`, if `a` and `b` are orthonormal. -/
theorem navierStokesAt_vortex (ha : ∑ j, a j * a j = 1) (hb : ∑ j, b j * b j = 1) (hab : ∑ j, a j * b j = 0) (z : ℝ × (Fin n → ℝ)) :
    NavierStokesAt 0 (velocity a b c p) (pressure a b c p) z := by
  have hba : ∑ j, b j * a j = 0 := by rw [← hab]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hA : ∀ j, movingForm a c (0, Pi.single j 1) = a j := fun j => by simp [movingForm_space, Pi.single_apply]
  have hB : ∀ j, movingForm b c (0, Pi.single j 1) = b j := fun j => by simp [movingForm_space, Pi.single_apply]
  set F := profile (sq a b c p z) with hF
  set A := coordA a c p z with hAd
  set B := coordB b c p z with hBd
  have hd : ∀ i, DifferentiableAt ℝ (fun y => velocity a b c p y i) z := fun i => (velocity_hasFDerivAt i).differentiableAt
  refine ⟨velocity_contDiff.contDiffAt, pressure_contDiff.contDiffAt, fun i => ?_, ?_⟩
  · -- the derivative along the flow
    have h1 : dt (fun y => velocity a b c p y i) z + ∑ j, velocity a b c p z j * dx j (fun y => velocity a b c p y i) z =
        fderiv ℝ (fun y => velocity a b c p y i) z (1, velocity a b c p z) := by
      rw [dt_eq_fderiv (hd i), ← fderiv_space (hd i), ← map_add]; simp
    have h2 : ((1 : ℝ), velocity a b c p z) = (1, c) + F • ((0 : ℝ), A • b - B • a) := by
      refine Prod.ext (by simp) (funext fun j => ?_)
      simp [velocity, ← hF, ← hAd, ← hBd]
    have h3 : movingForm a c (1, velocity a b c p z) = -(F * B) := by
      rw [h2, map_add, movingForm_one, map_smul, movingForm_space]
      have : ∑ j, a j * (A • b - B • a) j = A * ∑ j, a j * b j - B * ∑ j, a j * a j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp; ring
      rw [this, ha, hab, smul_eq_mul]; ring
    have h4 : movingForm b c (1, velocity a b c p z) = F * A := by
      rw [h2, map_add, movingForm_one, map_smul, movingForm_space]
      have : ∑ j, b j * (A • b - B • a) j = A * ∑ j, b j * b j - B * ∑ j, b j * a j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp; ring
      rw [this, hb, hba, smul_eq_mul]; ring
    rw [h1, dx_eq_fderiv i pressure_hasFDerivAt.differentiableAt, pressure_hasFDerivAt.fderiv, (velocity_hasFDerivAt i).fderiv]
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, h3, h4, hA, hB, ← hF, ← hAd, ← hBd]
    ring
  · -- the divergence
    have h1 : ∀ j, dx j (fun y => velocity a b c p y j) z = (F * 0 + 2 * deriv profile (sq a b c p z) * (A ^ 2 - B ^ 2)) * (a j * b j) +
        2 * deriv profile (sq a b c p z) * A * B * (b j * b j) - 2 * deriv profile (sq a b c p z) * A * B * (a j * a j) := fun j => by
      rw [dx_eq_fderiv j (hd j), (velocity_hasFDerivAt j).fderiv]
      simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, hA, hB, ← hF, ← hAd, ← hBd]
      ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ha, hb, hab]
    ring

/-- Outside the cylinder, the vortex is the constant `c`, and its pressure is `0`. -/
theorem vortex_eq (h : 1 ≤ sq a b c p z) : velocity a b c p z = c ∧ pressure a b c p z = 0 :=
  ⟨funext fun i => by simp [velocity, profile_eq_zero_iff.2 h], by simp [pressure, primitive_eq_zero h]⟩

/-- The open cylinder is in the half-space `{a.(x - c t) > a.(x(p) - c t(p))}`. -/
theorem vortex_eq_of_lt (h : movingForm a c z < movingForm a c p) : velocity a b c p z = c ∧ pressure a b c p z = 0 := by
  refine vortex_eq ?_
  have h1 : coordA a c p z < -1 := by rw [coordA, map_sub]; linarith
  have h2 := sq_nonneg (coordB b c p z)
  unfold sq; nlinarith

/-- **The velocity is not `c` near `p`**: the cylinder touches the hyperplane at `p`. -/
theorem velocity_not_eventuallyEq (ha : ∑ j, a j * a j = 1) (hb : ∑ j, b j * b j = 1) (hab : ∑ j, a j * b j = 0) :
    ¬ velocity a b c p =ᶠ[𝓝 p] fun _ => c := fun h => by
  have hba : ∑ j, b j * a j = 0 := by rw [← hab]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc : Tendsto (fun s : ℝ => p + s • ((0 : ℝ), a)) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous fun s : ℝ => p + s • ((0 : ℝ), a) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, h1, h2⟩ := ((hc.eventually h).and (Ioo_mem_nhdsGT one_pos)).exists
  have hA : coordA a c p (p + s • ((0 : ℝ), a)) = s - 1 := by
    rw [coordA, add_sub_cancel_left, map_smul, movingForm_space, ha]; simp
  have hB : coordB b c p (p + s • ((0 : ℝ), a)) = 0 := by
    rw [coordB, add_sub_cancel_left, map_smul, movingForm_space, hba]; simp
  have hS : profile (sq a b c p (p + s • ((0 : ℝ), a))) ≠ 0 := fun h0 => by
    have := profile_eq_zero_iff.1 h0
    rw [sq, hA, hB] at this
    nlinarith [h2.1, h2.2]
  have h3 : ∀ i, b i = 0 := fun i => by
    have h4 := congrFun h1 i
    simp only [velocity, hA, hB, zero_mul, sub_zero, add_eq_left, mul_eq_zero, hS, false_or] at h4
    exact h4.resolve_left (by linarith [h2.2])
  simp [h3] at hb

/-- **For `n ≥ 2`, a unit vector has a unit vector orthogonal to it.** -/
theorem exists_orthogonal (hn : 2 ≤ n) (ha : a ≠ 0) : ∃ b : Fin n → ℝ, ∑ j, b j * b j = 1 ∧ ∑ j, a j * b j = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨k, hk⟩ := exists_ne i
  set w : Fin n → ℝ := a i • Pi.single k 1 - a k • Pi.single i 1 with hw
  have h1 : ∑ j, a j * w j = 0 := by
    simp [hw, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]; ring
  have h2 : 0 < ∑ j, w j * w j := by
    refine Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨k, Finset.mem_univ _, ?_⟩
    have : w k = a i := by simp [hw, hk]
    rw [this]; exact mul_self_pos.2 hi
  refine ⟨(√(∑ j, w j * w j))⁻¹ • w, ?_, ?_⟩
  · have : ∀ j, ((√(∑ j, w j * w j))⁻¹ • w) j * ((√(∑ j, w j * w j))⁻¹ • w) j = (√(∑ j, w j * w j))⁻¹ ^ 2 * (w j * w j) := fun j => by
      simp; ring
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']
  · have : ∀ j, a j * ((√(∑ j, w j * w j))⁻¹ • w) j = (√(∑ j, w j * w j))⁻¹ * (a j * w j) := fun j => by simp; ring
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.mul_sum, h1, mul_zero]

end Vortex

end Causal.EulerVortex
