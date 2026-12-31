import Causal.GalileoCurveForm
import Causal.Model.ConeFieldConstant
import Causal.Model.PdeNegative.Criterion
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Incompressible fluids: no causality along which the time increases dominates the equations of Euler and of Navier-Stokes

Target `T-loc-pde-negative-examples` (`programme/roadmap.toml`), its item 1; layer 3: a model. **No label is marked**: there is no label. The
hand notes give the change of frame, `u(t, x - b(t) e) + b'(t) e` with the pressure `q(t, x - b(t) e) - b''(t) e.x`: it takes a solution to a
solution, and changes nothing where `b = 0`. At `u = 0` it is `a(t) e`, `-a'(t) e.x`, with `a = b'` (`fluidEquation_uniform`).

* `NavierStokesAt ν u q z`: `∂ₜuᵢ + ∑ⱼ uⱼ ∂ⱼuᵢ + ∂ᵢq = ν ∑ⱼ ∂ⱼ∂ⱼuᵢ`, `∑ⱼ ∂ⱼuⱼ = 0` at `z`, with `u` and `q` of class `C^∞` near `z`, on `ℝ × ℝⁿ`; the
  partial derivatives `dt`, `dx j` are derivatives of functions of one variable. `EulerAt`: `ν = 0`.
* `velocityEquation n ν`, `eulerEquation n`: the unknown is the velocity `u`. `fluidEquation n ν`: the unknown is the pair `(u, q)`.
* `NavierStokesAt.boost`: the change of frame.
* **`not_dominates_euler`, `not_dominates_navierStokes`, `not_dominates_fluid`**: for `n ≥ 1`, a causality such that `y ≤_U p` and `y ≠ p` imply
  `t(y) < t(p)` does not dominate the equation, at any solution.
* `not_determinedByPast_velocity`, `not_determinedByFuture_velocity`, `not_determinedByPast_fluid`, `not_determinedByFuture_fluid`: the two halves
  separately, with a hypothesis on the points before `p`, or after `p`, in one open set which contains one point `p`.
* `not_determined_velocity_of_cone`: a closed cone field with `dt > 0` on its cone at one point.
* `galileoCurve_not_dominates_fluid`, `slopePair_not_determined_velocity`: Galileo's causality, and the cones `‖dx‖ ≤ c dt`. The hypotheses hold
  together.

## The proof

Let `v` be the solution in the moving frame, `b` flat at `t(p)` and `0` before. If `v = u` near `p`, then on the vertical line of `p`,
`|b'(t)| ‖e‖ = ‖u(t, x) - u(t, x - b(t) e)‖ ≤ K |b(t)| ‖e‖`, with a Lipschitz constant `K` of `u`. By Grönwall's lemma `b = 0` near `t(p)`.

## Hypothesis checklist

| the target | here |
|---|---|
| `n ≥ 1` | ✓ `[NeZero n]` |
| `u` of class `C^∞`, for which a pressure of class `C^∞` exists locally | ✓ `velocityEquation` |
| `y ≤_U p`, `y ≠ p` imply `t(y) < t(p)`, for every `U` and `p` | ✓ carried; ⚠ weakened to one `U` and one `p` in the theorems on the two halves |
| at the solution `0` | ⚠ weakened: at every solution |

## SCOPE (disclosed)

* « A pressure exists on `U` » is not a local condition: the local pressures may not glue if `U` has holes. So a velocity is a map
  `u` such that **near each point** there is a pressure. If the pressure of `u` is on the whole of `ℝ × ℝⁿ`, so is the pressure of the new
  solution (`fluidEquation_boost`).
* The pressure of the pair `(u, q)` is not normalised: a function of `t` can be added to it. This gives another proof for the pair, not for `u`.
* Not here: the closed cone fields with `dt = 0` on some vector of the cone (the hand notes use a vortex for them, for Euler), the weak solutions, and the half-lines
  in space, which are expected to dominate the equation of Navier-Stokes.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.PdeNegative

open Set TopologicalSpace Topology Filter Causality
open scoped ContDiff

/-! ### The equations -/

section Equations

variable {n : ℕ}

/-- The partial derivative `∂ₜf` at `z`, on `ℝ × ℝⁿ`. -/
noncomputable def dt (f : ℝ × (Fin n → ℝ) → ℝ) (z : ℝ × (Fin n → ℝ)) : ℝ := deriv (fun s => f (s, z.2)) z.1

/-- The partial derivative `∂ⱼf` at `z`, on `ℝ × ℝⁿ`. -/
noncomputable def dx (j : Fin n) (f : ℝ × (Fin n → ℝ) → ℝ) (z : ℝ × (Fin n → ℝ)) : ℝ :=
  deriv (fun s => f (z.1, Function.update z.2 j s)) (z.2 j)

/-- **The equations of Navier-Stokes** at `z`, with the viscosity `ν`: the velocity `u` and the pressure `q` are of class `C^∞` near `z`, and
`∂ₜuᵢ + ∑ⱼ uⱼ ∂ⱼuᵢ + ∂ᵢq = ν ∑ⱼ ∂ⱼ∂ⱼuᵢ` for each `i`, `∑ⱼ ∂ⱼuⱼ = 0` at `z`. -/
def NavierStokesAt (ν : ℝ) (u : ℝ × (Fin n → ℝ) → Fin n → ℝ) (q : ℝ × (Fin n → ℝ) → ℝ) (z : ℝ × (Fin n → ℝ)) : Prop :=
  ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ q z ∧
    (∀ i, dt (fun y => u y i) z + ∑ j, u z j * dx j (fun y => u y i) z + dx i q z = ν * ∑ j, dx j (dx j fun y => u y i) z) ∧
    ∑ j, dx j (fun y => u y j) z = 0

/-- **The equations of Euler** at `z`: `∂ₜuᵢ + ∑ⱼ uⱼ ∂ⱼuᵢ + ∂ᵢq = 0` for each `i`, and `∑ⱼ ∂ⱼuⱼ = 0`; `u` and `q` of class `C^∞`. -/
def EulerAt (u : ℝ × (Fin n → ℝ) → Fin n → ℝ) (q : ℝ × (Fin n → ℝ) → ℝ) (z : ℝ × (Fin n → ℝ)) : Prop :=
  ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ q z ∧
    (∀ i, dt (fun y => u y i) z + ∑ j, u z j * dx j (fun y => u y i) z + dx i q z = 0) ∧ ∑ j, dx j (fun y => u y j) z = 0

theorem navierStokesAt_zero_iff {u : ℝ × (Fin n → ℝ) → Fin n → ℝ} {q : ℝ × (Fin n → ℝ) → ℝ} {z : ℝ × (Fin n → ℝ)} :
    NavierStokesAt 0 u q z ↔ EulerAt u q z := by simp only [NavierStokesAt, EulerAt, zero_mul]

variable {f g : ℝ × (Fin n → ℝ) → ℝ} {z : ℝ × (Fin n → ℝ)}

theorem dt_congr (h : f =ᶠ[𝓝 z] g) : dt f z = dt g z :=
  Filter.EventuallyEq.deriv_eq ((by fun_prop : Continuous fun s : ℝ => (s, z.2)).continuousAt.eventually h)

theorem dx_congr (j : Fin n) (h : f =ᶠ[𝓝 z] g) : dx j f z = dx j g z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : Tendsto (fun s : ℝ => (z.1, Function.update z.2 j s)) (𝓝 (z.2 j)) (𝓝 z) := by
    have : Continuous fun s : ℝ => (z.1, Function.update z.2 j s) := by fun_prop
    simpa using this.tendsto (z.2 j)
  exact hc.eventually h

theorem dx_eventuallyEq (j : Fin n) (h : f =ᶠ[𝓝 z] g) : dx j f =ᶠ[𝓝 z] dx j g :=
  h.eventuallyEq_nhds.mono fun _ hy => dx_congr j hy

/-- `∂ₜf` is the derivative in the direction `(1, 0)`. -/
theorem dt_eq_fderiv (h : DifferentiableAt ℝ f z) : dt f z = fderiv ℝ f z (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, z.2)) ((1 : ℝ), (0 : Fin n → ℝ)) z.1 := (hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, z.2)) z.1 h.hasFDerivAt h1).deriv

/-- `∂ⱼf` is the derivative in the direction `(0, eⱼ)`. -/
theorem dx_eq_fderiv (j : Fin n) (h : DifferentiableAt ℝ f z) : dx j f z = fderiv ℝ f z (0, Pi.single j 1) := by
  have h1 : HasDerivAt (fun s : ℝ => (z.1, Function.update z.2 j s)) ((0 : ℝ), (Pi.single j 1 : Fin n → ℝ)) (z.2 j) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_update z.2 j (z.2 j))
  have h2 : (z.1, Function.update z.2 j (z.2 j)) = z := by simp
  exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (z.1, Function.update z.2 j s)) (z.2 j) (h2.symm ▸ h.hasFDerivAt) h1).deriv

/-- The derivative in a direction of space. -/
theorem fderiv_space (h : DifferentiableAt ℝ f z) (w : Fin n → ℝ) : fderiv ℝ f z (0, w) = ∑ j, w j * dx j f z := by
  have h1 : ((0 : ℝ), w) = ∑ j, w j • ((0 : ℝ), (Pi.single j 1 : Fin n → ℝ)) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun i => ?_)
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, dx_eq_fderiv j h, smul_eq_mul]

theorem NavierStokesAt.congr {ν : ℝ} {u v : ℝ × (Fin n → ℝ) → Fin n → ℝ} {q r : ℝ × (Fin n → ℝ) → ℝ} (h : NavierStokesAt ν u q z)
    (huv : u =ᶠ[𝓝 z] v) (hqr : q =ᶠ[𝓝 z] r) : NavierStokesAt ν v r z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : ∀ i, (fun y => u y i) =ᶠ[𝓝 z] fun y => v y i := fun i => huv.mono fun y hy => congrFun hy i
  refine ⟨h1.congr_of_eventuallyEq huv.symm, h2.congr_of_eventuallyEq hqr.symm, fun i => ?_, ?_⟩
  · have e1 : ∀ j, dx j (fun y => v y i) z = dx j (fun y => u y i) z := fun j => (dx_congr j (hc i)).symm
    have e2 : ∀ j, dx j (dx j fun y => v y i) z = dx j (dx j fun y => u y i) z := fun j => (dx_congr j (dx_eventuallyEq j (hc i))).symm
    simp only [e1, e2, ← dt_congr (hc i), ← dx_congr i hqr, ← huv.self_of_nhds]
    exact h3 i
  · rw [← h4]
    exact Finset.sum_congr rfl fun j _ => (dx_congr j (hc j)).symm

/-- `u` is a velocity near `z`: for some pressure `q`, `(u, q)` satisfies the equations of Navier-Stokes near `z`. -/
def VelocityAt (ν : ℝ) (u : ℝ × (Fin n → ℝ) → Fin n → ℝ) (z : ℝ × (Fin n → ℝ)) : Prop :=
  ∃ q : ℝ × (Fin n → ℝ) → ℝ, ∀ᶠ y in 𝓝 z, NavierStokesAt ν u q y

variable (n) in
/-- **The equation of Navier-Stokes, for the velocity `u`**, on `ℝ × ℝⁿ`, with the viscosity `ν`: near each point there is a pressure. -/
noncomputable def velocityEquation (ν : ℝ) : Equation (ℝ × (Fin n → ℝ)) (Fin n → ℝ) :=
  localEquation (VelocityAt ν) fun _ _ _ h ⟨q, hq⟩ =>
    ⟨q, (hq.and h.eventuallyEq_nhds).mono fun _ hy => hy.1.congr hy.2 EventuallyEq.rfl⟩

variable (n) in
/-- **The equation of Euler, for the velocity `u`**, on `ℝ × ℝⁿ`: near each point there is a pressure. -/
noncomputable def eulerEquation : Equation (ℝ × (Fin n → ℝ)) (Fin n → ℝ) :=
  localEquation (fun u z => ∃ q : ℝ × (Fin n → ℝ) → ℝ, ∀ᶠ y in 𝓝 z, EulerAt u q y) fun _ _ _ h ⟨q, hq⟩ =>
    ⟨q, (hq.and h.eventuallyEq_nhds).mono fun _ hy =>
      navierStokesAt_zero_iff.1 ((navierStokesAt_zero_iff.2 hy.1).congr hy.2 EventuallyEq.rfl)⟩

/-- It is the equation of Navier-Stokes with the viscosity `0`. -/
theorem eulerEquation_eq : eulerEquation n = velocityEquation n 0 := by
  have h : (fun (u : ℝ × (Fin n → ℝ) → Fin n → ℝ) z => ∃ q : ℝ × (Fin n → ℝ) → ℝ, ∀ᶠ y in 𝓝 z, EulerAt u q y) = VelocityAt 0 := by
    funext u z
    simp only [VelocityAt, navierStokesAt_zero_iff]
  unfold eulerEquation velocityEquation
  congr 1

theorem velocityEquation_isSolution_iff {ν : ℝ} {u : ℝ × (Fin n → ℝ) → Fin n → ℝ} : (velocityEquation n ν).IsSolution u ↔
    ∀ z, ∃ q : ℝ × (Fin n → ℝ) → ℝ, ∀ᶠ y in 𝓝 z, NavierStokesAt ν u q y := localEquation_isSolution_iff

variable (n) in
/-- **The equations of Navier-Stokes, for the pair `(u, q)`** of the velocity and of the pressure. -/
noncomputable def fluidEquation (ν : ℝ) : Equation (ℝ × (Fin n → ℝ)) ((Fin n → ℝ) × ℝ) :=
  localEquation (fun w => NavierStokesAt ν (fun y => (w y).1) fun y => (w y).2) fun _ _ _ h hf =>
    hf.congr (h.mono fun _ hy => congrArg Prod.fst hy) (h.mono fun _ hy => congrArg Prod.snd hy)

theorem fluidEquation_isSolution_iff {ν : ℝ} {w : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ} : (fluidEquation n ν).IsSolution w ↔
    ∀ z, NavierStokesAt ν (fun y => (w y).1) (fun y => (w y).2) z := localEquation_isSolution_iff

end Equations

/-! ### The change of frame -/

section Boost

variable {n : ℕ} {ν : ℝ} {b : ℝ → ℝ} {e : Fin n → ℝ} {u : ℝ × (Fin n → ℝ) → Fin n → ℝ} {q : ℝ × (Fin n → ℝ) → ℝ}

/-- The map `(t, x) ↦ (t, x - b(t) e)`. -/
def shift (b : ℝ → ℝ) (e : Fin n → ℝ) (z : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) := (z.1, z.2 - b z.1 • e)

/-- The velocity `u` in the frame which moves along `b(t) e`: `u(t, x - b(t) e) + b'(t) e`. -/
noncomputable def boostVelocity (b : ℝ → ℝ) (e : Fin n → ℝ) (u : ℝ × (Fin n → ℝ) → Fin n → ℝ) (z : ℝ × (Fin n → ℝ)) : Fin n → ℝ :=
  u (shift b e z) + deriv b z.1 • e

/-- Its pressure, `q(t, x - b(t) e) - b''(t) e.x`. -/
noncomputable def boostPressure (b : ℝ → ℝ) (e : Fin n → ℝ) (q : ℝ × (Fin n → ℝ) → ℝ) (z : ℝ × (Fin n → ℝ)) : ℝ :=
  q (shift b e z) - deriv (deriv b) z.1 * ∑ j, e j * z.2 j

theorem shift_contDiff (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (shift b e) :=
  contDiff_fst.prodMk (contDiff_snd.sub ((hb.comp contDiff_fst).smul contDiff_const))

theorem shift_hasFDerivAt (hb : ContDiff ℝ ∞ b) (z : ℝ × (Fin n → ℝ)) : ∃ L : (ℝ × (Fin n → ℝ)) →L[ℝ] (ℝ × (Fin n → ℝ)),
    HasFDerivAt (shift b e) L z ∧ ∀ s w, L (s, w) = (s, w - (s * deriv b z.1) • e) := by
  have h1 : HasDerivAt b (deriv b z.1) z.1 := (hb.differentiable (by simp) z.1).hasDerivAt
  have h2 : HasFDerivAt (fun z : ℝ × (Fin n → ℝ) => b z.1) _ z := h1.comp_hasFDerivAt (f := Prod.fst) z (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Fin n → ℝ))
  refine ⟨_, hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (h2.smul_const e)), fun s w => ?_⟩
  simp [mul_comm]

theorem dt_shift (hb : ContDiff ℝ ∞ b) {f : ℝ × (Fin n → ℝ) → ℝ} {z : ℝ × (Fin n → ℝ)} (hf : DifferentiableAt ℝ f (shift b e z)) :
    dt (fun y => f (shift b e y)) z = dt f (shift b e z) - deriv b z.1 * ∑ j, e j * dx j f (shift b e z) := by
  obtain ⟨L, hL, hL'⟩ := shift_hasFDerivAt (e := e) hb z
  have h1 : HasFDerivAt (fun y => f (shift b e y)) _ z := hf.hasFDerivAt.comp z hL
  rw [dt_eq_fderiv h1.differentiableAt, h1.fderiv, ContinuousLinearMap.comp_apply, hL', dt_eq_fderiv hf, ← fderiv_space hf,
    show ((1 : ℝ), (0 : Fin n → ℝ) - (1 * deriv b z.1) • e) = (1, 0) - deriv b z.1 • ((0 : ℝ), e) by simp, map_sub, map_smul, smul_eq_mul]

theorem dx_shift (hb : ContDiff ℝ ∞ b) (j : Fin n) {f : ℝ × (Fin n → ℝ) → ℝ} {z : ℝ × (Fin n → ℝ)}
    (hf : DifferentiableAt ℝ f (shift b e z)) : dx j (fun y => f (shift b e y)) z = dx j f (shift b e z) := by
  obtain ⟨L, hL, hL'⟩ := shift_hasFDerivAt (e := e) hb z
  have h1 : HasFDerivAt (fun y => f (shift b e y)) _ z := hf.hasFDerivAt.comp z hL
  rw [dx_eq_fderiv j h1.differentiableAt, h1.fderiv, ContinuousLinearMap.comp_apply, hL', dx_eq_fderiv j hf]
  simp

/-- `∂ⱼ` does not see a function of the time. -/
theorem dx_add_time (j : Fin n) (f : ℝ × (Fin n → ℝ) → ℝ) (c : ℝ → ℝ) (z : ℝ × (Fin n → ℝ)) :
    dx j (fun y => f y + c y.1) z = dx j f z := deriv_add_const (f := fun s => f (z.1, Function.update z.2 j s)) (c z.1)

theorem dt_add_time {f : ℝ × (Fin n → ℝ) → ℝ} {c : ℝ → ℝ} {z : ℝ × (Fin n → ℝ)} (hf : DifferentiableAt ℝ f z)
    (hc : DifferentiableAt ℝ c z.1) : dt (fun y => f y + c y.1) z = dt f z + deriv c z.1 :=
  deriv_fun_add (hf.comp (f := fun s : ℝ => (s, z.2)) z.1 (differentiableAt_id.prodMk (differentiableAt_const _))) hc

theorem contDiffAt_dx (j : Fin n) {f : ℝ × (Fin n → ℝ) → ℝ} {z : ℝ × (Fin n → ℝ)} (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (dx j f) z := by
  have h1 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y (0, Pi.single j 1)) z :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 f y := (hf.of_le (by simp)).eventually (by simp)
  exact h2.mono fun y hy => dx_eq_fderiv j (hy.differentiableAt (by simp))

/-- **The change of frame**: `(u(t, x - b(t)e) + b'(t)e, q(t, x - b(t)e) - b''(t) e.x)` satisfies the equations at `z` if `(u, q)` does so at
`(t, x - b(t)e)`. -/
theorem NavierStokesAt.boost (hb : ContDiff ℝ ∞ b) {z : ℝ × (Fin n → ℝ)} (h : NavierStokesAt ν u q (shift b e z)) :
    NavierStokesAt ν (boostVelocity b e u) (boostPressure b e q) z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hb1 : ContDiff ℝ ∞ (deriv b) := (contDiff_infty_iff_deriv.1 hb).2
  have hb2 : ContDiff ℝ ∞ (deriv (deriv b)) := (contDiff_infty_iff_deriv.1 hb1).2
  have hs := (shift_contDiff (e := e) hb).contDiffAt (x := z)
  have hu : ∀ i, ContDiffAt ℝ ∞ (fun y => u y i) (shift b e z) := fun i => contDiffAt_pi.1 h1 i
  have hud : ∀ i, DifferentiableAt ℝ (fun y => u y i) (shift b e z) := fun i => (hu i).differentiableAt (by simp)
  have hud' : ∀ i, DifferentiableAt ℝ (fun y => u (shift b e y) i) z := fun i => ((hu i).comp z hs).differentiableAt (by simp)
  have e0 : ∀ i, (fun y => boostVelocity b e u y i) = fun y => u (shift b e y) i + (fun t => deriv b t * e i) y.1 := fun i => rfl
  have e1 : ∀ i j, dx j (fun y => boostVelocity b e u y i) z = dx j (fun y => u y i) (shift b e z) := fun i j => by
    rw [e0]; exact (dx_add_time j _ (fun t => deriv b t * e i) z).trans (dx_shift hb j (hud i))
  have e2 : ∀ i, dt (fun y => boostVelocity b e u y i) z = dt (fun y => u y i) (shift b e z) -
      deriv b z.1 * ∑ j, e j * dx j (fun y => u y i) (shift b e z) + deriv (deriv b) z.1 * e i := fun i => by
    have hd := hb1.differentiable (by simp) z.1
    rw [e0, dt_add_time (hud' i) (hd.mul_const _), dt_shift hb (hud i), deriv_mul_const hd]
  have e3 : ∀ i j, dx j (dx j fun y => boostVelocity b e u y i) z = dx j (dx j fun y => u y i) (shift b e z) := fun i j => by
    have h5 : (dx j fun y => boostVelocity b e u y i) =ᶠ[𝓝 z] fun y => dx j (fun y => u y i) (shift b e y) := by
      have h6 : ∀ᶠ y in 𝓝 (shift b e z), ContDiffAt ℝ 1 (fun y => u y i) y := ((hu i).of_le (by simp)).eventually (by simp)
      filter_upwards [hs.continuousAt.eventually h6] with y hy
      rw [e0]; exact (dx_add_time j _ (fun t => deriv b t * e i) y).trans (dx_shift hb j (hy.differentiableAt (by simp)))
    rw [dx_congr j h5, dx_shift hb j ((contDiffAt_dx j (hu i)).differentiableAt (by simp))]
  have hl : ContDiff ℝ ∞ fun y : ℝ × (Fin n → ℝ) => ∑ j, e j * y.2 j := by fun_prop
  have hq : ContDiffAt ℝ ∞ (fun y => q (shift b e y)) z := h2.comp z hs
  have hr : ContDiff ℝ ∞ fun y : ℝ × (Fin n → ℝ) => deriv (deriv b) y.1 * ∑ j, e j * y.2 j := (hb2.comp contDiff_fst).mul hl
  have e4 : ∀ i, dx i (boostPressure b e q) z = dx i q (shift b e z) - deriv (deriv b) z.1 * e i := fun i => by
    have h8 : dx i (fun y : ℝ × (Fin n → ℝ) => deriv (deriv b) y.1 * ∑ j, e j * y.2 j) z = deriv (deriv b) z.1 * e i := by
      have h9 : HasDerivAt (fun s : ℝ => ∑ j, e j * Function.update z.2 i s j) (∑ j, e j * (Pi.single i 1 : Fin n → ℝ) j) (z.2 i) :=
        HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 (hasDerivAt_update z.2 i (z.2 i)) j).const_mul _
      refine (h9.const_mul (deriv (deriv b) z.1)).deriv.trans ?_
      simp [Pi.single_apply]
    have hd := dx_eq_fderiv i ((hq.sub hr.contDiffAt).differentiableAt (by simp))
    rw [← h8, ← dx_shift hb i (h2.differentiableAt (by simp)), dx_eq_fderiv i (hq.differentiableAt (by simp)),
      dx_eq_fderiv i (hr.differentiable (by simp) z), ← _root_.sub_apply,
      ← fderiv_sub (hq.differentiableAt (by simp)) (hr.differentiable (by simp) z)]
    exact hd
  refine ⟨?_, hq.sub hr.contDiffAt, fun i => ?_, ?_⟩
  · exact (h1.comp z hs).add ((hb1.comp contDiff_fst).contDiffAt.smul contDiffAt_const)
  · rw [e2, e4, Finset.sum_congr rfl fun j _ => e3 i j, ← h3 i]
    have h6 : ∑ j, boostVelocity b e u z j * dx j (fun y => boostVelocity b e u y i) z =
        ∑ j, u (shift b e z) j * dx j (fun y => u y i) (shift b e z) + deriv b z.1 * ∑ j, e j * dx j (fun y => u y i) (shift b e z) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e1]
      simp only [boostVelocity, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h6]; ring
  · rw [Finset.sum_congr rfl fun j _ => e1 j j]; exact h4

/-- Near a point where `b` is `0`, nothing changes. -/
theorem boost_eventuallyEq {y : ℝ × (Fin n → ℝ)} (h : b =ᶠ[𝓝 y.1] fun _ => 0) (u : ℝ × (Fin n → ℝ) → Fin n → ℝ) (q : ℝ × (Fin n → ℝ) → ℝ) :
    boostVelocity b e u =ᶠ[𝓝 y] u ∧ boostPressure b e q =ᶠ[𝓝 y] q := by
  have h1 := h.eventuallyEq_nhds
  have h2 : ∀ᶠ z : ℝ × (Fin n → ℝ) in 𝓝 y, b =ᶠ[𝓝 z.1] fun _ => 0 := continuous_fst.continuousAt.eventually h1
  have h3 : ∀ {t : ℝ}, b =ᶠ[𝓝 t] (fun _ => 0) → b t = 0 ∧ deriv b t = 0 ∧ deriv (deriv b) t = 0 := fun {t} ht => by
    have hd : deriv b =ᶠ[𝓝 t] fun _ => 0 := by simpa using ht.deriv
    exact ⟨ht.self_of_nhds, hd.self_of_nhds, by simpa using hd.deriv_eq⟩
  constructor <;> filter_upwards [h2] with z hz
  · simp [boostVelocity, shift, (h3 hz).1, (h3 hz).2.1]
  · simp [boostPressure, shift, (h3 hz).1, (h3 hz).2.2]

/-- **The velocity changes near `p`**, if `b(t(p)) = 0` and `b` is not `0` near `t(p)`: if not, `|b'| ≤ K |b|` with a Lipschitz constant `K`
of `u`, and `b = 0`. -/
theorem boostVelocity_not_eventuallyEq (hb : ContDiff ℝ ∞ b) (he : e ≠ 0) {p : ℝ × (Fin n → ℝ)} (hu : ContDiffAt ℝ ∞ u p) (h0 : b p.1 = 0)
    (hb0 : ¬ ∀ᶠ s in 𝓝 p.1, b s = 0) : ¬ boostVelocity b e u =ᶠ[𝓝 p] u := fun h => hb0 <| by
  obtain ⟨K, T, hT, hK⟩ := (hu.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
  have hc : Continuous fun s : ℝ => (s, p.2) := by fun_prop
  have hs : Tendsto (shift b e) (𝓝 p) (𝓝 p) := by
    have := (shift_contDiff (e := e) hb).continuous.tendsto p
    rwa [show shift b e p = p by simp [shift, h0]] at this
  have hne : 0 < ‖e‖ := norm_pos_iff.2 he
  refine eventually_eq_zero_of_abs_deriv_le (f' := deriv b) (K := K)
    (Eventually.of_forall fun s => (hb.differentiable (by simp) s).hasDerivAt) ?_ h0
  filter_upwards [hc.continuousAt.eventually ((h.and hT).and (hs.eventually hT))] with s hs'
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs'
  have h4 := hK.dist_le_mul _ h2 _ h3
  have h5 : u (s, p.2) - u (shift b e (s, p.2)) = deriv b s • e := by
    rw [← h1]; simp [boostVelocity]
  have h6 : dist ((s, p.2) : ℝ × (Fin n → ℝ)) (shift b e (s, p.2)) = |b s| * ‖e‖ := by
    simp [shift, dist_eq_norm, norm_smul]
    positivity
  rw [dist_eq_norm, h5, h6, norm_smul, Real.norm_eq_abs, ← mul_assoc] at h4
  exact le_of_mul_le_mul_right h4 hne

end Boost

/-! ### No causality along which the time increases dominates -/

section Theorems

variable {n : ℕ} {ν : ℝ} {C : Causality (ℝ × (Fin n → ℝ))} {p : ℝ × (Fin n → ℝ)}

/-- The change of frame takes a velocity to a velocity. -/
theorem velocityEquation_boost {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (e : Fin n → ℝ) {u : ℝ × (Fin n → ℝ) → Fin n → ℝ}
    (hu : (velocityEquation n ν).IsSolution u) : (velocityEquation n ν).IsSolution (boostVelocity b e u) := by
  refine localEquation_isSolution_iff.2 fun z => ?_
  obtain ⟨q, hq⟩ := localEquation_isSolution_iff.1 hu (shift b e z)
  exact ⟨boostPressure b e q, ((shift_contDiff hb).continuous.continuousAt.eventually hq).mono fun _ hy => hy.boost hb⟩

theorem fluidEquation_boost {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (e : Fin n → ℝ) {w : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ}
    (hw : (fluidEquation n ν).IsSolution w) : (fluidEquation n ν).IsSolution fun z =>
      (boostVelocity b e (fun y => (w y).1) z, boostPressure b e (fun y => (w y).2) z) :=
  localEquation_isSolution_iff.2 fun z => (localEquation_isSolution_iff.1 hw (shift b e z)).boost hb

/-- The common part of the theorems: `σ = 1` for the past, `σ = -1` for the future. -/
theorem not_determined_velocity_aux [NeZero n] {σ : ℝ} (hσ : σ ≠ 0) (N : Opens (ℝ × (Fin n → ℝ))) (hpN : p ∈ N)
    (hC : ∀ y, C.le N y p → y ≠ p → σ * (y.1 - p.1) < 0) {u : ℝ × (Fin n → ℝ) → Fin n → ℝ}
    (hu : (velocityEquation n ν).IsSolution u) : ¬ C.DeterminedByPast (velocityEquation n ν) u := by
  have hsm : ContDiffAt ℝ ∞ u p := by
    obtain ⟨q, hq⟩ := localEquation_isSolution_iff.1 hu p
    exact hq.self_of_nhds.1
  exact not_determinedByPast_of_nhds (velocityEquation_boost (flat_contDiff (a := p.1) (σ := σ)) 1 hu) N hpN
    (fun y hy hne => (boost_eventuallyEq (flat_eventuallyEq_zero (hC y hy hne)) u fun _ => 0).1)
    (boostVelocity_not_eventuallyEq flat_contDiff one_ne_zero hsm flat_self (flat_not_eventually_zero hσ))

theorem not_determined_fluid_aux [NeZero n] {σ : ℝ} (hσ : σ ≠ 0) (N : Opens (ℝ × (Fin n → ℝ))) (hpN : p ∈ N)
    (hC : ∀ y, C.le N y p → y ≠ p → σ * (y.1 - p.1) < 0) {w : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ}
    (hw : (fluidEquation n ν).IsSolution w) : ¬ C.DeterminedByPast (fluidEquation n ν) w := by
  have hsm : ContDiffAt ℝ ∞ (fun y => (w y).1) p := (localEquation_isSolution_iff.1 hw p).1
  refine not_determinedByPast_of_nhds (fluidEquation_boost (flat_contDiff (a := p.1) (σ := σ)) 1 hw) N hpN (fun y hy hne => ?_) fun h => ?_
  · obtain ⟨h1, h2⟩ := boost_eventuallyEq (e := (1 : Fin n → ℝ)) (flat_eventuallyEq_zero (hC y hy hne)) (fun y => (w y).1) fun y => (w y).2
    exact (h1.and h2).mono fun z hz => Prod.ext hz.1 hz.2
  · exact boostVelocity_not_eventuallyEq flat_contDiff one_ne_zero hsm flat_self (flat_not_eventually_zero hσ)
      (h.mono fun z hz => congrArg Prod.fst hz)

/-- **No causality along which the time increases towards `p` determines a velocity by the past**, whatever the viscosity `ν`, and at every
solution `u`: it is enough that `y ≤_N p` and `y ≠ p` imply `t(y) < t(p)` for one open set `N` which contains one point `p`. -/
theorem not_determinedByPast_velocity [NeZero n] (N : Opens (ℝ × (Fin n → ℝ))) (hpN : p ∈ N)
    (hC : ∀ y, C.le N y p → y ≠ p → y.1 < p.1) {u : ℝ × (Fin n → ℝ) → Fin n → ℝ} (hu : (velocityEquation n ν).IsSolution u) :
    ¬ C.DeterminedByPast (velocityEquation n ν) u :=
  not_determined_velocity_aux one_ne_zero N hpN (fun y hy hne => by linarith [hC y hy hne]) hu

/-- **Nor by the future.** -/
theorem not_determinedByFuture_velocity [NeZero n] (N : Opens (ℝ × (Fin n → ℝ))) (hpN : p ∈ N)
    (hC : ∀ y, C.le N p y → y ≠ p → p.1 < y.1) {u : ℝ × (Fin n → ℝ) → Fin n → ℝ} (hu : (velocityEquation n ν).IsSolution u) :
    ¬ C.DeterminedByFuture (velocityEquation n ν) u :=
  not_determined_velocity_aux (C := C.dual) (neg_ne_zero.2 one_ne_zero) N hpN (fun y hy hne => by linarith [hC y hy hne]) hu

/-- The same for the pair of the velocity and of the pressure. -/
theorem not_determinedByPast_fluid [NeZero n] (N : Opens (ℝ × (Fin n → ℝ))) (hpN : p ∈ N)
    (hC : ∀ y, C.le N y p → y ≠ p → y.1 < p.1) {w : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ} (hw : (fluidEquation n ν).IsSolution w) :
    ¬ C.DeterminedByPast (fluidEquation n ν) w :=
  not_determined_fluid_aux one_ne_zero N hpN (fun y hy hne => by linarith [hC y hy hne]) hw

/-- The same for the pair of the velocity and of the pressure. -/
theorem not_determinedByFuture_fluid [NeZero n] (N : Opens (ℝ × (Fin n → ℝ))) (hpN : p ∈ N)
    (hC : ∀ y, C.le N p y → y ≠ p → p.1 < y.1) {w : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ} (hw : (fluidEquation n ν).IsSolution w) :
    ¬ C.DeterminedByFuture (fluidEquation n ν) w :=
  not_determined_fluid_aux (C := C.dual) (neg_ne_zero.2 one_ne_zero) N hpN (fun y hy hne => by linarith [hC y hy hne]) hw

/-- **No causality along which the time increases dominates the equation of Navier-Stokes**, for the velocity, at any solution. -/
theorem not_dominates_navierStokes [NeZero n] (hC : ∀ (U : Opens (ℝ × (Fin n → ℝ))) (y p : ℝ × (Fin n → ℝ)), C.le U y p → y ≠ p → y.1 < p.1)
    {u : ℝ × (Fin n → ℝ) → Fin n → ℝ} (hu : (velocityEquation n ν).IsSolution u) : ¬ C.Dominates (velocityEquation n ν) u := fun h =>
  not_determinedByPast_velocity (p := 0) ⊤ trivial (fun y => hC ⊤ y 0) hu h.1

/-- **No causality along which the time increases dominates the equation of Euler**, for the velocity, at any solution. -/
theorem not_dominates_euler [NeZero n] (hC : ∀ (U : Opens (ℝ × (Fin n → ℝ))) (y p : ℝ × (Fin n → ℝ)), C.le U y p → y ≠ p → y.1 < p.1)
    {u : ℝ × (Fin n → ℝ) → Fin n → ℝ} (hu : (eulerEquation n).IsSolution u) : ¬ C.Dominates (eulerEquation n) u := by
  rw [eulerEquation_eq] at hu ⊢
  exact not_dominates_navierStokes hC hu

/-- The same for the pair of the velocity and of the pressure; `ν = 0` is the equation of Euler (`navierStokesAt_zero_iff`). -/
theorem not_dominates_fluid [NeZero n] (hC : ∀ (U : Opens (ℝ × (Fin n → ℝ))) (y p : ℝ × (Fin n → ℝ)), C.le U y p → y ≠ p → y.1 < p.1)
    {w : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ} (hw : (fluidEquation n ν).IsSolution w) : ¬ C.Dominates (fluidEquation n ν) w := fun h =>
  not_determinedByPast_fluid (p := 0) ⊤ trivial (fun y => hC ⊤ y 0) hw h.1

/-- **No closed cone field along which the time increases at one point** determines a velocity by the past or by the future. -/
theorem not_determined_velocity_of_cone [NeZero n] (P : ConePair (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)))
    (hP : ∀ v : ℝ × (Fin n → ℝ), v ∈ coneAt P.causal.carrier p → 0 < v.1) {u : ℝ × (Fin n → ℝ) → Fin n → ℝ}
    (hu : (velocityEquation n ν).IsSolution u) :
    ¬ P.causality.DeterminedByPast (velocityEquation n ν) u ∧ ¬ P.causality.DeterminedByFuture (velocityEquation n ν) u := by
  obtain ⟨N, hpN, hN⟩ := exists_opens_lt P (p := p) (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)) hP
  exact ⟨not_determinedByPast_velocity N hpN (fun y hy hne => hN y p hy hne) hu,
    not_determinedByFuture_velocity N hpN (fun y hy hne => hN p y hy hne.symm) hu⟩

end Theorems

/-! ### Instances -/

section Instances

variable {n : ℕ} {ν : ℝ}

/-- The fluid at rest is a solution: `u = 0`, `q = 0`. -/
theorem fluidEquation_zero : (fluidEquation n ν).IsSolution fun _ => 0 :=
  localEquation_isSolution_iff.2 fun z => ⟨contDiffAt_const, contDiffAt_const, by simp [dt, dx], by simp [dx]⟩

/-- If `(u, q)` is a solution, `u` is a velocity. -/
theorem velocityEquation_of_fluid {w : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ} (hw : (fluidEquation n ν).IsSolution w) :
    (velocityEquation n ν).IsSolution fun z => (w z).1 :=
  velocityEquation_isSolution_iff.2 fun _ => ⟨fun y => (w y).2, Eventually.of_forall (fluidEquation_isSolution_iff.1 hw)⟩

theorem velocityEquation_zero : (velocityEquation n ν).IsSolution fun _ => 0 := velocityEquation_of_fluid fluidEquation_zero

/-- **The example of the text**: `u = a(t) e` and `q = - a'(t) e.x` is a solution, on `ℝ × ℝⁿ`, for every `a = b'` of class `C^∞`. -/
theorem fluidEquation_uniform {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (e : Fin n → ℝ) :
    (fluidEquation n ν).IsSolution fun z => (deriv b z.1 • e, -(deriv (deriv b) z.1 * ∑ j, e j * z.2 j)) := by
  have h := fluidEquation_boost hb e (fluidEquation_zero (n := n) (ν := ν))
  have h1 : (fun z => (boostVelocity b e (fun y : ℝ × (Fin n → ℝ) => ((0 : (Fin n → ℝ) × ℝ)).1) z,
      boostPressure b e (fun y => ((0 : (Fin n → ℝ) × ℝ)).2) z)) =
      fun z => (deriv b z.1 • e, -(deriv (deriv b) z.1 * ∑ j, e j * z.2 j)) := by
    funext z
    simp [boostVelocity, boostPressure]
  rwa [h1] at h

theorem galileoCurve_fst_lt {U : Opens (ℝ × (Fin n → ℝ))} {y p : ℝ × (Fin n → ℝ)} (h : (galileoCurve n).le U y p) (hne : y ≠ p) :
    y.1 < p.1 := by
  rcases h with h | h
  · exact galileoCurve_lt_fst h
  · exact absurd h.1 hne

/-- **Galileo's causality does not dominate the equations of Euler and of Navier-Stokes**, at any solution, `u = 0` for instance. -/
theorem galileoCurve_not_dominates_fluid [NeZero n] :
    (∀ u, (eulerEquation n).IsSolution u → ¬ (galileoCurve n).Dominates (eulerEquation n) u) ∧
    (∀ u, (velocityEquation n ν).IsSolution u → ¬ (galileoCurve n).Dominates (velocityEquation n ν) u) ∧
    (∀ w, (fluidEquation n ν).IsSolution w → ¬ (galileoCurve n).Dominates (fluidEquation n ν) w) ∧
    (eulerEquation n).IsSolution (fun _ => 0) ∧ (velocityEquation n ν).IsSolution (fun _ => 0) ∧ (fluidEquation n ν).IsSolution fun _ => 0 :=
  ⟨fun _ => not_dominates_euler fun _ _ _ => galileoCurve_fst_lt, fun _ => not_dominates_navierStokes fun _ _ _ => galileoCurve_fst_lt,
    fun _ => not_dominates_fluid fun _ _ _ => galileoCurve_fst_lt, eulerEquation_eq (n := n) ▸ velocityEquation_zero, velocityEquation_zero,
    fluidEquation_zero⟩

/-- **The cones `‖dx‖ ≤ c dt`**, whatever the speed `c`, determine no velocity by the past or by the future. -/
theorem slopePair_not_determined_velocity [NeZero n] {c : ℝ} (hc : 0 < c) {u : ℝ × (Fin n → ℝ) → Fin n → ℝ}
    (hu : (velocityEquation n ν).IsSolution u) :
    ¬ (slopePair (Fin n → ℝ) c c hc le_rfl).causality.DeterminedByPast (velocityEquation n ν) u ∧
      ¬ (slopePair (Fin n → ℝ) c c hc le_rfl).causality.DeterminedByFuture (velocityEquation n ν) u :=
  not_determined_velocity_of_cone (p := 0) (slopePair (Fin n → ℝ) c c hc le_rfl)
    (fun v (hv : v ∈ slopeClosed (Fin n → ℝ) c) => fst_pos_of_slopeClosed hc hv) hu

end Instances

end Causal.PdeNegative
