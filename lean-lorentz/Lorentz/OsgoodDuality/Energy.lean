import Lorentz.OsgoodDuality.Galerkin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The energy estimate of the dual problem, with the loss of the moving scale

Programme target `T-lor-osgood-duality`, step 3. For a solution `ψ` of the backward problem (`exists_galerkin`) let `a = J ψ'`, `b = D ψ`, `z = J ψ`, `p = a + b`. The
energy `(1/2) (-⟪A a, a⟫ + ⟪A b, b⟫) - ⟪b, B z⟫ + Λ ‖z‖²` has the derivative
`(1/2) ⟪A' p, p⟫ - ⟪h, a⟫ - ⟪p, B' z⟫ - ⟪p, B a⟫ + ⟪C a, z⟫ + 2 Λ ⟪z, a⟫`: the mixed terms of `A` cancel by symmetry, and no derivative of `A` other
than `A'` occurs. `OsgoodDuality.energy_bound`: if `8 (‖A'‖ + ‖B'‖) δ ≤ c δ'` and `δ ≤ r` then
`‖a‖² + ‖b‖² + ‖z‖² ≤ energyConst · √r / √δ` on `[0, T]`, where the constant depends on `c`, on the bounds of `B`, `C`, `h` and on `T`, and not on `U`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter
open scoped RealInnerProductSpace

noncomputable section

namespace Lorentz.OsgoodDuality

variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {J D : U →L[ℝ] H} {A B C : ℝ → H →L[ℝ] H} {h : ℝ → H} {T c : ℝ}

/-- The factor of `‖z‖²` in the energy. -/
def energyShift (c β : ℝ) : ℝ := β ^ 2 / c + c / 4

/-- The rate of growth due to the terms of lower order. -/
def energyRate (c β γ : ℝ) : ℝ := 4 / c * (2 * β + γ + energyShift c β + 1)

/-- The constant of the energy estimate. -/
def energyConst (c β γ T m : ℝ) : ℝ := 2 / c * (T * m ^ 2 * Real.exp (energyRate c β γ * T))

/-- The energy of `ψ` at time `t`. -/
def energy (J D : U →L[ℝ] H) (A B : ℝ → H →L[ℝ] H) (Λ : ℝ) (ψ : ℝ → U) (t : ℝ) : ℝ :=
  (1 / 2) * (-⟪A t (J (deriv ψ t)), J (deriv ψ t)⟫ + ⟪A t (D (ψ t)), D (ψ t)⟫) - ⟪D (ψ t), B t (J (ψ t))⟫ + Λ * ⟪J (ψ t), J (ψ t)⟫

/-- **The energy identity.** -/
theorem hasDerivAt_energy {A' B' : H →L[ℝ] H} {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t)
    (hsymm : ∀ s x y, ⟪A s x, y⟫ = ⟪x, A s y⟫) {ψ : ℝ → U} (hψ : ContDiff ℝ 2 ψ) (Λ : ℝ)
    (heq : ∀ u, HasDerivAt (fun s ↦ ⟪A s (J (deriv ψ s) + D (ψ s)), J u⟫ - ⟪J u, B s (J (ψ s))⟫)
        (⟪A t (J (deriv ψ t) + D (ψ t)), D u⟫ - ⟪D u, B t (J (ψ t))⟫ - ⟪C t (J u), J (ψ t)⟫ + ⟪h t, J u⟫) t) :
    HasDerivAt (energy J D A B Λ ψ)
      ((1 / 2) * ⟪A' (J (deriv ψ t) + D (ψ t)), J (deriv ψ t) + D (ψ t)⟫ - ⟪h t, J (deriv ψ t)⟫
        - ⟪J (deriv ψ t) + D (ψ t), B' (J (ψ t))⟫ - ⟪J (deriv ψ t) + D (ψ t), B t (J (deriv ψ t))⟫
        + ⟪C t (J (deriv ψ t)), J (ψ t)⟫ + 2 * Λ * ⟪J (ψ t), J (deriv ψ t)⟫) t := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψ2 : ContDiff ℝ 1 (deriv ψ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hψ
    exact hψ.2.2
  have d1 : HasDerivAt ψ (deriv ψ t) t := (hψ1.differentiable one_ne_zero t).hasDerivAt
  have d2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) t) t := (hψ2.differentiable one_ne_zero t).hasDerivAt
  set e := deriv ψ t with he
  set e' := deriv (deriv ψ) t
  have da : HasDerivAt (fun s ↦ J (deriv ψ s)) (J e') t := J.hasFDerivAt.comp_hasDerivAt t d2
  have db : HasDerivAt (fun s ↦ D (ψ s)) (D e) t := D.hasFDerivAt.comp_hasDerivAt t d1
  have dz : HasDerivAt (fun s ↦ J (ψ s)) (J e) t := J.hasFDerivAt.comp_hasDerivAt t d1
  -- the derivative of `A` is symmetric
  have hs' : ∀ x y, ⟪A' x, y⟫ = ⟪x, A' y⟫ := by
    intro x y
    have h1 := (hA.clm_apply (hasDerivAt_const t x)).inner ℝ (hasDerivAt_const t y)
    have h2 := (hasDerivAt_const t x).inner ℝ (hA.clm_apply (hasDerivAt_const t y))
    have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hsymm s x y))
    simpa using h3
  have key := ((((hA.clm_apply (da.add db)).inner ℝ (hasDerivAt_const t (J e))).sub
    ((hasDerivAt_const t (J e)).inner ℝ (hB.clm_apply dz))).unique (heq e))
  have hE := ((((hA.clm_apply da).inner ℝ da).neg.add ((hA.clm_apply db).inner ℝ db)).const_mul (1 / 2)).sub
    (db.inner ℝ (hB.clm_apply dz)) |>.add ((dz.inner ℝ dz).const_mul Λ)
  refine hE.congr_deriv ?_
  simp only [Pi.add_apply, map_add, inner_add_left, inner_add_right, inner_zero_left, inner_zero_right, zero_add, add_zero] at key ⊢
  have s1 := hsymm t (J e') (J e)
  have s2 := hsymm t (D e) (J e)
  have s3 := hsymm t (D e) (D (ψ t))
  have s4 := hs' (D (ψ t)) (J e)
  have c1 := real_inner_comm (J e') (A t (J e))
  have c2 := real_inner_comm (D e) (A t (J e))
  have c3 := real_inner_comm (D e) (A t (D (ψ t)))
  have c4 := real_inner_comm (D (ψ t)) (A' (J e))
  have c5 := real_inner_comm (J e) (J (ψ t))
  simp only [← he]
  rw [c5]
  linarith

/-- The inequality between real numbers behind the energy estimate. -/
private theorem rate_bound {x y w p α α' β γ Λ m IA Ih I3 I4 I5 I6 vA vh v3 v4 v5 : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hp0 : 0 ≤ p)
    (hα : 0 ≤ α) (hα' : 0 ≤ α') (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hΛ : 0 ≤ Λ) (hp : p ≤ x + y)
    (i1 : -(vA * p) ≤ IA) (j1 : vA ≤ α * p) (i2 : Ih ≤ vh * x) (j2 : vh ≤ m) (i3 : I3 ≤ p * v3) (j3 : v3 ≤ α' * w)
    (i4 : I4 ≤ p * v4) (j4 : v4 ≤ β * x) (i5 : -(v5 * w) ≤ I5) (j5 : v5 ≤ γ * x) (i6 : -(w * x) ≤ I6) :
    -((α + α') * (x ^ 2 + y ^ 2 + w ^ 2) + (2 * β + γ + Λ + 1) * (x ^ 2 + y ^ 2 + w ^ 2)) - m ^ 2 / 2 ≤
      1 / 2 * IA - Ih - I3 - I4 + I5 + 2 * Λ * I6 := by
  have hp2 : p ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have hx2 := sq_nonneg x
  have hy2 := sq_nonneg y
  have hw2 := sq_nonneg w
  have k1 : vA * p ≤ α * (2 * (x ^ 2 + y ^ 2 + w ^ 2)) := by
    calc _ ≤ α * p * p := by gcongr
      _ = α * p ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have k2 : vh * x ≤ m ^ 2 / 2 + (x ^ 2 + y ^ 2 + w ^ 2) := by
    calc _ ≤ m * x := by gcongr
      _ ≤ _ := by linarith [two_mul_le_add_sq m x]
  have k3 : p * v3 ≤ α' * (x ^ 2 + y ^ 2 + w ^ 2) := by
    calc _ ≤ p * (α' * w) := by gcongr
      _ = α' * (p * w) := by ring
      _ ≤ _ := by gcongr; linarith [two_mul_le_add_sq p w]
  have k4 : p * v4 ≤ β * (2 * (x ^ 2 + y ^ 2 + w ^ 2)) := by
    calc _ ≤ p * (β * x) := by gcongr
      _ = β * (p * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [two_mul_le_add_sq p x]) hβ
  have k5 : v5 * w ≤ γ * (x ^ 2 + y ^ 2 + w ^ 2) := by
    calc _ ≤ γ * x * w := by gcongr
      _ = γ * (x * w) := by ring
      _ ≤ _ := by gcongr; linarith [two_mul_le_add_sq x w]
  have k6 : Λ * (2 * (w * x)) ≤ Λ * (x ^ 2 + y ^ 2 + w ^ 2) := by gcongr; linarith [two_mul_le_add_sq w x]
  have k7 : Λ * (-(w * x)) ≤ Λ * I6 := by gcongr
  linarith

/-- **The energy estimate.** -/
theorem energy_bound (hT : 0 ≤ T) (hc : 0 < c) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hsymm : ∀ s x y, ⟪A s x, y⟫ = ⟪x, A s y⟫) (htime : ∀ t u, ⟪A t (J u), J u⟫ ≤ -c * ‖J u‖ ^ 2)
    (hspace : ∀ t u, c * ‖D u‖ ^ 2 ≤ ⟪A t (D u), D u⟫) {β γ m r : ℝ} (hβ : ∀ t ∈ Icc 0 T, ‖B t‖ ≤ β) (hγ : ∀ t ∈ Icc 0 T, ‖C t‖ ≤ γ)
    (hm : ∀ t ∈ Icc 0 T, ‖h t‖ ≤ m) {ψ : ℝ → U} (hψ : ContDiff ℝ 2 ψ) (hψT : ∀ t, T ≤ t → ψ t = 0)
    (heq : ∀ t u, HasDerivAt (fun s ↦ ⟪A s (J (deriv ψ s) + D (ψ s)), J u⟫ - ⟪J u, B s (J (ψ s))⟫)
        (⟪A t (J (deriv ψ t) + D (ψ t)), D u⟫ - ⟪D u, B t (J (ψ t))⟫ - ⟪C t (J u), J (ψ t)⟫ + ⟪h t, J u⟫) t)
    {δ : ℝ → ℝ} (hδ : ContDiff ℝ 1 δ) (hδ0 : ∀ t, 0 < δ t) (hδr : ∀ t ∈ Icc 0 T, δ t ≤ r)
    (hδ' : ∀ t ∈ Icc 0 T, 8 * (‖deriv A t‖ + ‖deriv B t‖) * δ t ≤ c * deriv δ t) :
    ∀ s ∈ Icc 0 T, ‖J (deriv ψ s)‖ ^ 2 + ‖D (ψ s)‖ ^ 2 + ‖J (ψ s)‖ ^ 2 ≤ energyConst c β γ T m * (√r / √(δ s)) := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0 ⟨le_rfl, hT⟩)
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hγ 0 ⟨le_rfl, hT⟩)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨le_rfl, hT⟩)
  set Λ := energyShift c β with hΛ
  have hΛ0 : 0 ≤ Λ := by rw [hΛ, energyShift]; positivity
  set κ := energyRate c β γ with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ, energyRate]; positivity
  let F : ℝ → ℝ := energy J D A B Λ ψ
  let n : ℝ → ℝ := fun s ↦ ‖J (deriv ψ s)‖ ^ 2 + ‖D (ψ s)‖ ^ 2 + ‖J (ψ s)‖ ^ 2
  -- the energy controls the norms
  have hnF : ∀ t ∈ Icc 0 T, c / 4 * n t ≤ F t := by
    intro t ht
    have h1 := htime t (deriv ψ t)
    have h2 := hspace t (ψ t)
    have h3 : ⟪D (ψ t), B t (J (ψ t))⟫ ≤ β * (‖D (ψ t)‖ * ‖J (ψ t)‖) := by
      refine (real_inner_le_norm _ _).trans ?_
      have := (B t).le_of_opNorm_le (hβ t ht) (J (ψ t))
      nlinarith [norm_nonneg (D (ψ t))]
    have h4 : β * (‖D (ψ t)‖ * ‖J (ψ t)‖) ≤ c / 4 * ‖D (ψ t)‖ ^ 2 + β ^ 2 / c * ‖J (ψ t)‖ ^ 2 := by
      have h5 : c / 4 * ‖D (ψ t)‖ ^ 2 + β ^ 2 / c * ‖J (ψ t)‖ ^ 2 - β * (‖D (ψ t)‖ * ‖J (ψ t)‖) =
          (c / 2 * ‖D (ψ t)‖ - β * ‖J (ψ t)‖) ^ 2 / c := by field_simp; ring
      have h6 : 0 ≤ (c / 2 * ‖D (ψ t)‖ - β * ‖J (ψ t)‖) ^ 2 / c := by positivity
      linarith
    simp only [F, n, energy, hΛ, energyShift, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖J (deriv ψ t)‖]
  have hdA : ∀ t, HasDerivAt A (deriv A t) t := fun t ↦ (hA.differentiable one_ne_zero t).hasDerivAt
  have hdB : ∀ t, HasDerivAt B (deriv B t) t := fun t ↦ (hB.differentiable one_ne_zero t).hasDerivAt
  have hdδ : ∀ t, HasDerivAt δ (deriv δ t) t := fun t ↦ (hδ.differentiable one_ne_zero t).hasDerivAt
  have hdF := fun t ↦ hasDerivAt_energy (hdA t) (hdB t) hsymm hψ Λ (heq t)
  -- the lower bound of the derivative
  have hF' : ∀ t ∈ Icc 0 T, -((1 / 2) * (deriv δ t / δ t) * F t + κ * F t) - m ^ 2 / 2 ≤ deriv F t := by
    intro t ht
    rw [(hdF t).deriv]
    have hδt := hδ0 t
    have hn : n t = ‖J (deriv ψ t)‖ ^ 2 + ‖D (ψ t)‖ ^ 2 + ‖J (ψ t)‖ ^ 2 := rfl
    have hα : 0 ≤ ‖deriv A t‖ := norm_nonneg _
    have hα' : 0 ≤ ‖deriv B t‖ := norm_nonneg _
    have hr := rate_bound (norm_nonneg (J (deriv ψ t))) (norm_nonneg (D (ψ t))) (norm_nonneg (J (ψ t)))
      (norm_nonneg (J (deriv ψ t) + D (ψ t))) hα hα' hβ0 hγ0 hΛ0 (norm_add_le _ _)
      (neg_le_of_abs_le (abs_real_inner_le_norm (deriv A t (J (deriv ψ t) + D (ψ t))) (J (deriv ψ t) + D (ψ t))))
      ((deriv A t).le_opNorm _) (real_inner_le_norm (h t) (J (deriv ψ t))) (hm t ht)
      (real_inner_le_norm (J (deriv ψ t) + D (ψ t)) (deriv B t (J (ψ t)))) ((deriv B t).le_opNorm _)
      (real_inner_le_norm (J (deriv ψ t) + D (ψ t)) (B t (J (deriv ψ t)))) ((B t).le_of_opNorm_le (hβ t ht) _)
      (neg_le_of_abs_le (abs_real_inner_le_norm (C t (J (deriv ψ t))) (J (ψ t)))) ((C t).le_of_opNorm_le (hγ t ht) _)
      (neg_le_of_abs_le (abs_real_inner_le_norm (J (ψ t)) (J (deriv ψ t))))
    rw [← hn] at hr
    have hFt := hnF t ht
    have hn0 : 0 ≤ n t := by rw [hn]; positivity
    have hF0 : 0 ≤ F t := le_trans (by positivity) hFt
    have hnF' : n t ≤ 4 / c * F t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
    have k1 : (‖deriv A t‖ + ‖deriv B t‖) * n t ≤ (1 / 2) * (deriv δ t / δ t) * F t := by
      have h1 := hδ' t ht
      have h2 : 4 / c * (‖deriv A t‖ + ‖deriv B t‖) ≤ (1 / 2) * (deriv δ t / δ t) := by
        rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hc hδt]; linarith
      calc _ ≤ (‖deriv A t‖ + ‖deriv B t‖) * (4 / c * F t) := by gcongr
        _ = 4 / c * (‖deriv A t‖ + ‖deriv B t‖) * F t := by ring
        _ ≤ _ := by gcongr
    have k2 : (2 * β + γ + Λ + 1) * n t ≤ κ * F t := by
      calc _ ≤ (2 * β + γ + Λ + 1) * (4 / c * F t) := by gcongr
        _ = _ := by rw [hκ, energyRate]; ring
    linarith
  -- the monotone quantity
  have hsq : ∀ t, HasDerivAt (fun t ↦ √(δ t)) (deriv δ t / (2 * √(δ t))) t := fun t ↦ (hdδ t).sqrt (hδ0 t).ne'
  let N : ℝ → ℝ := fun t ↦ Real.exp (κ * t) * √(δ t) * F t + (m ^ 2 / 2 * (Real.exp (κ * T) * √r)) * t
  have hN : ∀ t, HasDerivAt N ((Real.exp (κ * t) * κ * √(δ t) + Real.exp (κ * t) * (deriv δ t / (2 * √(δ t)))) * F t
      + Real.exp (κ * t) * √(δ t) * deriv F t + m ^ 2 / 2 * (Real.exp (κ * T) * √r)) t := by
    intro t
    have h1 : HasDerivAt (fun t ↦ Real.exp (κ * t)) (Real.exp (κ * t) * κ) t := by
      simpa using ((hasDerivAt_id t).const_mul κ).exp
    have h2 := ((h1.mul (hsq t)).mul (hdF t)).add ((hasDerivAt_id t).const_mul (m ^ 2 / 2 * (Real.exp (κ * T) * √r)))
    exact h2.congr_deriv (by rw [(hdF t).deriv, mul_one]; rfl)
  have hmono : MonotoneOn N (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ ↦ (hN t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hN t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have ht := interior_subset ht
    rw [(hN t).deriv]
    have hδt := hδ0 t
    have hs := Real.sqrt_pos.2 hδt
    have hss : √(δ t) * √(δ t) = δ t := Real.mul_self_sqrt hδt.le
    have h1 := hF' t ht
    have h2 : deriv δ t / (2 * √(δ t)) = √(δ t) * ((1 / 2) * (deriv δ t / δ t)) := by
      have h3 : deriv δ t / δ t = deriv δ t / (√(δ t) * √(δ t)) := by rw [hss]
      rw [h3]; field_simp
    have h3 : Real.exp (κ * t) * √(δ t) ≤ Real.exp (κ * T) * √r := by
      gcongr
      exacts [ht.2, hδr t ht]
    have h4 : 0 < Real.exp (κ * t) * √(δ t) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h1 h4.le
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ m ^ 2 / 2 by positivity)
    rw [h2]
    linarith
  intro s hs
  have h1 := hmono hs ⟨hT, le_rfl⟩ hs.2
  have hdT : deriv ψ T = 0 := by
    have h2 : HasDerivAt ψ (deriv ψ T) T := ((hψ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero T).hasDerivAt
    have h3 : HasDerivWithinAt ψ 0 (Ici T) T :=
      (hasDerivWithinAt_const T (Ici T) (0 : U)).congr (fun t ht ↦ hψT t ht) (hψT T le_rfl)
    exact (uniqueDiffWithinAt_Ici T).eq_deriv _ h2.hasDerivWithinAt h3
  have hFT : F T = 0 := by simp [F, energy, hdT, hψT T le_rfl]
  simp only [N, hFT, mul_zero, zero_add] at h1
  have hsδ := Real.sqrt_pos.2 (hδ0 s)
  have hFs := hnF s hs
  have hF0 : 0 ≤ F s := le_trans (by have : 0 ≤ n s := by simp only [n]; positivity
                                     positivity) hFs
  have hr0 : 0 ≤ √r := Real.sqrt_nonneg _
  have h2 : √(δ s) * F s ≤ m ^ 2 / 2 * (Real.exp (κ * T) * √r) * T := by
    have h3 : 1 ≤ Real.exp (κ * s) := Real.one_le_exp (mul_nonneg hκ0 hs.1)
    have h4 : √(δ s) * F s ≤ Real.exp (κ * s) * √(δ s) * F s := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) h3
    have h5 : 0 ≤ m ^ 2 / 2 * (Real.exp (κ * T) * √r) * s := mul_nonneg (by positivity) hs.1
    linarith
  have h3 : n s ≤ 4 / c * F s := by rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  have h4 : F s ≤ m ^ 2 / 2 * (Real.exp (κ * T) * √r) * T / √(δ s) := by rw [le_div_iff₀ hsδ]; linarith
  calc n s ≤ 4 / c * (m ^ 2 / 2 * (Real.exp (κ * T) * √r) * T / √(δ s)) := h3.trans (by gcongr)
    _ = _ := by rw [energyConst]; ring

end Lorentz.OsgoodDuality
