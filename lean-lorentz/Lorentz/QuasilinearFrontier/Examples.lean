import Lorentz.AmbientReading.Examples
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Lorentz.QuasilinearFrontier.Ers

/-!
# The frontier of a common development: two instances with a light cone in the frontier

Programme target T-loc-quasilinear-frontier (`programme/roadmap.toml`). **No label is marked.**

`g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²` on `ℝ × F` (`Quasilinear.exG`), `S = {t = 0}`, and functions `u = f(t)`:
`u₁ = t`, and `u₂ = t` for `t ≤ 1/2`, `u₂ > t` for `t > 1/2` (`bent`, smooth).

1. `profile_le_iff`, `profile_globallyHyperbolic`, `profile_isCauchySurface`: for `f` of class C³ the band
   `{a < t < b}`, `a < 0 < b`, is globally hyperbolic for `g(u, du)` with Cauchy surface `S`.
2. `coneRegion`: the points of `{-1 < t < 1/2}` that are not in the causal future of `p = (1/4, 0)`. It is a common development
   (`coneRegion_isCommonDevelopment`), and `∂V` contains the light cone of `p` for `-1 < t < 1/2` (`cone_mem_frontier`).
3. `instance_frontierStaysIn`: `U₁ = {-1 < t < 1}`, `U₂ = {-2 < t < 3/4}`; every causal vector of `g(u₂)` is
   timelike for `g(u₁)` where `t > 1/2`, so the two metrics are not conformal on `U₁ ∩ U₂`; `V = coneRegion`;
   there are two distinct points `p ≤ q` of `∂V ∩ U₁ ∩ U₂` in the future of `S`; every hypothesis holds, and so does the conclusion.
4. `instance_ers_theorem_4_64_of_restart`: Theorem 4.64 with every hypothesis proved, the two that remain included; `U₂ = {-2 < t < 1/2}`.
   The common development `V` is not the greatest, and `∂V ∩ U₁ ∩ U₂` is not empty.

5. `instance_ers_theorem_4_64_of_restart_timelike`: the same for the timelike form, `S` the image of `x ↦ (0, x)`.

## SCOPE (disclosed)

* `t` and `bent` do not solve one equation (4.61) with a smooth `F`: for `u = f(t)` it is `-f'' = F(f, f' dt)`, and `f = t`,
  `f = bent` have the same data at `t = 1/2`. The theorems do not use the equation. Two solutions could not serve in 3: by
  Theorem 4.64 they agree on a connected `U₁ ∩ U₂`, and so do their metrics. In 4 the two metrics agree on `U₁ ∩ U₂`.
* The conclusion of 3 is evident here: `U₁ ∩ U₂` is a band. The instance tests the hypotheses, with two metrics that
  are different near points of `∂V` (those with `t = 1/2`).
* In 4 the restart is `U₁ ∩ U₂`, a common development.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u

/-! ## 1. The metric of `u = f(t)` -/

/-- `f² + f'²`: the metric of `u = f(t)` is `-dt² + (1 + f² + f'²) |dx|²`. -/
def profileCoef (f : ℝ → ℝ) (t : ℝ) : ℝ := f t ^ 2 + deriv f t ^ 2

/-- The time in which the light cones of `-dt² + (1 + f² + f'²) |dx|²` have slope 1. -/
def profileClock (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (√(1 + profileCoef f s))⁻¹

section Clock

variable {f : ℝ → ℝ}

theorem profileCoef_nonneg (f : ℝ → ℝ) (t : ℝ) : 0 ≤ profileCoef f t := by unfold profileCoef; positivity

theorem one_add_profileCoef_pos (f : ℝ → ℝ) (t : ℝ) : 0 < 1 + profileCoef f t := by
  linarith [profileCoef_nonneg f t]

theorem hasDerivAt_profileClock (hf : ContDiff ℝ 3 f) (t : ℝ) :
    HasDerivAt (profileClock f) (√(1 + profileCoef f t))⁻¹ t := by
  have h1 : Continuous (profileCoef f) :=
    (hf.continuous.pow 2).add ((hf.continuous_deriv (by norm_num)).pow 2)
  have h2 : Continuous fun s ↦ (√(1 + profileCoef f s))⁻¹ :=
    (Real.continuous_sqrt.comp (continuous_const.add h1)).inv₀ fun s ↦
      (Real.sqrt_pos.2 (one_add_profileCoef_pos f s)).ne'
  exact (h2.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem slope_pos (f : ℝ → ℝ) (t : ℝ) : 0 < (√(1 + profileCoef f t))⁻¹ :=
  inv_pos.2 (Real.sqrt_pos.2 (one_add_profileCoef_pos f t))

theorem slope_sq_mul (f : ℝ → ℝ) (t : ℝ) : (√(1 + profileCoef f t))⁻¹ ^ 2 * (1 + profileCoef f t) = 1 := by
  rw [inv_pow, Real.sq_sqrt (one_add_profileCoef_pos f t).le, inv_mul_cancel₀ (one_add_profileCoef_pos f t).ne']

theorem continuous_profileClock (hf : ContDiff ℝ 3 f) : Continuous (profileClock f) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_profileClock hf t).continuousAt

theorem profileClock_strictMono (hf : ContDiff ℝ 3 f) : StrictMono (profileClock f) :=
  strictMono_of_deriv_pos fun t ↦ by rw [(hasDerivAt_profileClock hf t).deriv]; exact slope_pos f t

end Clock

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The function `u(t, x) = f(t)`. -/
def profile (f : ℝ → ℝ) (x : ℝ × F) : ℝ := f x.1

variable {f : ℝ → ℝ}

omit [InnerProductSpace ℝ F] in
theorem contDiff_profile [NormedSpace ℝ F] {n : ℕ∞ω} (hf : ContDiff ℝ n f) : ContDiff ℝ n (profile F f) :=
  hf.comp contDiff_fst

theorem field_profile (hf : ContDiff ℝ 3 f) (x : ℝ × F) :
    field (exG F) (profile F f) x = stretchForm F (profileCoef f x.1) := by
  have h : HasFDerivAt (profile F f) (deriv f x.1 • ContinuousLinearMap.fst ℝ ℝ F) x :=
    ((hf.differentiable (by norm_num)) x.1).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst
  rw [field, h.fderiv]
  simp [exG, profile, profileCoef]

set_option maxSynthPendingDepth 3 in
theorem profile_isHyperbolicOn (hf : ContDiff ℝ 3 f) (U : Opens (ℝ × F)) :
    IsHyperbolicOn (exG F) (profile F f) U :=
  .of_contDiffOn (exG_isLorentzForm F) (contDiff_exG F 0).continuous
    (contDiff_profile F (hf.of_le (by norm_num))).contDiffOn

/-- The time orientation of the band by `∂₀`. -/
def profileTime (hf : ContDiff ℝ 3 f) (a b : ℝ) :
    TimeOrientation (metric (profile_isHyperbolicOn F hf (band F a b))) :=
  TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × F)) continuousOn_const fun x ↦ by
    change field (exG F) (profile F f) x _ _ < 0
    rw [field_profile F hf, stretchForm_apply]; simp

theorem profileTime_isFutureCausal_iff (hf : ContDiff ℝ 3 f) {a b : ℝ} (x : band F a b) (v : ℝ × F) :
    (profileTime F hf a b).IsFutureCausal (x := x) v ↔
      0 < v.1 ∧ (1 + profileCoef f x.1.1) * ‖v.2‖ ^ 2 ≤ v.1 ^ 2 := by
  have e1 : ∀ w : ℝ × F, (metric (profile_isHyperbolicOn F hf (band F a b))).form x w v =
      -(w.1 * v.1) + (1 + profileCoef f x.1.1) * inner ℝ w.2 v.2 := fun w ↦ by
    change field (exG F) (profile F f) x w v = _
    rw [field_profile F hf, stretchForm_apply]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    change (metric (profile_isHyperbolicOn F hf (band F a b))).form x v v ≤ 0 at h1
    change (metric (profile_isHyperbolicOn F hf (band F a b))).form x ((1, 0) : ℝ × F) v < 0 at h2
    rw [e1] at h1 h2
    rw [real_inner_self_eq_norm_sq] at h1
    simp only [one_mul, inner_zero_left, mul_zero, add_zero, neg_lt_zero] at h2
    exact ⟨h2, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
    · have h : v = 0 := h
      rw [h] at h1; exact lt_irrefl _ h1
    · change (metric (profile_isHyperbolicOn F hf (band F a b))).form x v v ≤ 0
      rw [e1, real_inner_self_eq_norm_sq]; nlinarith
    · change (metric (profile_isHyperbolicOn F hf (band F a b))).form x ((1, 0) : ℝ × F) v < 0
      rw [e1]; simpa using h1

/-- A causal arc is in the cone of the clock: the mean value inequality. -/
theorem profileTime_causalStep_norm_le (hf : ContDiff ℝ 3 f) {a b : ℝ} {O : Opens (band F a b)} {x y : band F a b}
    (h : (profileTime F hf a b).CausalStep O x y) :
    ‖y.1.2 - x.1.2‖ ≤ profileClock f y.1.1 - profileClock f x.1.1 := by
  obtain ⟨γ, h⟩ := h
  have hc : ContDiffOn ℝ 1 (fun t ↦ (γ t).1) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_opens_iff.1 h.contMDiffOn)
  let w : ℝ → ℝ × F := fun t ↦ derivWithin (fun t ↦ (γ t).1) (Icc 0 1) t
  let κ : ℝ → ℝ := fun t ↦ (√(1 + profileCoef f (γ t).1.1))⁻¹
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (γ t).1) (w t) (Icc 0 1) t ∧ ‖(w t).2‖ ≤ κ t * (w t).1 :=
    fun t ht ↦ by
    refine ⟨(hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt, ?_⟩
    have hv := h.velocity t ht
    have e : (velocity (E := ℝ × F) γ t : ℝ × F) = w t := by
      rw [← velocity_opens h.contMDiffOn ht]
      unfold velocity
      rw [mfderivWithin_eq_fderivWithin]
      rfl
    obtain ⟨h1, h2⟩ := (profileTime_isFutureCausal_iff F hf (γ t) _).1 hv
    rw [e] at h1 h2
    refine abs_le_of_sq_le_sq' ?_ (mul_pos (slope_pos f _) h1).le |>.2
    calc ‖(w t).2‖ ^ 2 = κ t ^ 2 * ((1 + profileCoef f (γ t).1.1) * ‖(w t).2‖ ^ 2) := by
          rw [← mul_assoc, slope_sq_mul, one_mul]
      _ ≤ κ t ^ 2 * (w t).1 ^ 2 := by gcongr
      _ = _ := by ring
  have hder : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (γ t).1) (w t) (Ici t) t := fun t ht ↦
    (hw t (Ico_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
    (f := fun t ↦ (γ t).1.2 - (γ 0).1.2) (f' := fun t ↦ (w t).2)
    (B := fun t ↦ profileClock f (γ t).1.1 - profileClock f (γ 0).1.1) (B' := fun t ↦ κ t * (w t).1)
    ((continuous_snd.comp_continuousOn hc.continuousOn).sub continuousOn_const)
    (fun t ht ↦ ((hasFDerivAt_snd (𝕜 := ℝ) (p := (γ t).1)).comp_hasDerivWithinAt t
      (hder t ht)).sub_const _)
    (by simp) (((continuous_profileClock hf |>.comp continuous_fst).comp_continuousOn hc.continuousOn).sub
      continuousOn_const)
    (fun t ht ↦ ((hasDerivAt_profileClock hf _).comp_hasDerivWithinAt t
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (γ t).1)).comp_hasDerivWithinAt t (hder t ht))).sub_const _)
    (fun t ht ↦ (hw t (Ico_subset_Icc_self ht)).2) (right_mem_Icc.2 zero_le_one)
  simpa only [h.source, h.target] using key

/-- **The causal relation of `-dt² + (1 + f² + f'²) |dx|²` on the band.** -/
theorem profileTime_le_iff (hf : ContDiff ℝ 3 f) {a b : ℝ} (x y : band F a b) :
    (profileTime F hf a b).causality.le ⊤ x y ↔ ‖y.1.2 - x.1.2‖ ≤ profileClock f y.1.1 - profileClock f x.1.1 := by
  constructor
  · rintro (⟨rfl, -⟩ | h)
    · simp
    · induction h with
      | single h => exact profileTime_causalStep_norm_le F hf h
      | @tail p q _ h ih =>
        have h1 := profileTime_causalStep_norm_le F hf h
        have h2 := norm_sub_le_norm_sub_add_norm_sub q.1.2 p.1.2 x.1.2
        linarith
  · intro h
    rcases ((norm_nonneg _).trans h).eq_or_lt with h0 | h0
    · refine Or.inl ⟨Subtype.ext (Prod.ext ?_ ?_), trivial⟩
      · exact (profileClock_strictMono hf).injective (by linarith)
      · rw [← h0, norm_le_zero_iff, sub_eq_zero] at h; exact h.symm
    set δ := profileClock f y.1.1 - profileClock f x.1.1 with hδ
    have hxy : x.1.1 < y.1.1 := (profileClock_strictMono hf).lt_iff_lt.1 (by linarith)
    set τ := y.1.1 - x.1.1 with hτ
    have hτ0 : 0 < τ := sub_pos.2 hxy
    -- the curve with first component affine, in the direction `y₂ - x₂` with the speed of the clock
    let θ : ℝ → ℝ := fun s ↦ (profileClock f (x.1.1 + s * τ) - profileClock f x.1.1) / δ
    let c : ℝ → ℝ × F := fun s ↦ (x.1.1 + s * τ, x.1.2 + θ s • (y.1.2 - x.1.2))
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ band F a b := fun s hs ↦
      ⟨x.2.1.trans_le (by change x.1.1 ≤ x.1.1 + s * τ; nlinarith [hs.1]),
        lt_of_le_of_lt (by change x.1.1 + s * τ ≤ y.1.1; nlinarith [hs.2]) y.2.2⟩
    classical
    let γ : ℝ → band F a b := fun s ↦ if hs : c s ∈ band F a b then ⟨c s, hs⟩ else x
    have hγ : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 = c s := fun s hs ↦ by simp only [γ, dif_pos (hmem s hs)]
    let κ : ℝ → ℝ := fun s ↦ (√(1 + profileCoef f (x.1.1 + s * τ)))⁻¹
    have ht : ∀ s, HasDerivAt (fun s ↦ x.1.1 + s * τ) τ s := fun s ↦ by
      simpa using ((hasDerivAt_id s).mul_const τ).const_add x.1.1
    have hθ : ∀ s, HasDerivAt θ (κ s * τ / δ) s := fun s ↦
      (((hasDerivAt_profileClock hf _).comp s (ht s)).sub_const _).div_const _
    have hd : ∀ s, HasDerivAt c (τ, (κ s * τ / δ) • (y.1.2 - x.1.2)) s := fun s ↦
      (ht s).prodMk (((hθ s).smul_const _).const_add _)
    have hcoef : Continuous (profileCoef f) :=
      (hf.continuous.pow 2).add ((hf.continuous_deriv (by norm_num)).pow 2)
    have hκ : Continuous κ := (Real.continuous_sqrt.comp (continuous_const.add
      (hcoef.comp (by fun_prop)))).inv₀ fun s ↦ (Real.sqrt_pos.2 (one_add_profileCoef_pos f _)).ne'
    have hcd : ContDiff ℝ 1 c := by
      refine contDiff_one_iff_deriv.2 ⟨fun s ↦ (hd s).differentiableAt, ?_⟩
      rw [show deriv c = _ from funext fun s ↦ (hd s).deriv]
      fun_prop
    have hcM : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × F) 1 γ (Icc 0 1) :=
      contMDiffOn_opens_iff.2 ((contMDiffOn_iff_contDiffOn.2 hcd.contDiffOn).congr hγ)
    refine Or.inr (TransGen.single ⟨γ, hcM, fun _ _ ↦ trivial, fun s hs ↦ ?_, Subtype.ext ?_, Subtype.ext ?_⟩)
    · have e : (velocity (E := ℝ × F) γ s : ℝ × F) = (τ, (κ s * τ / δ) • (y.1.2 - x.1.2)) := by
        rw [← velocity_opens hcM hs]
        unfold velocity
        rw [mfderivWithin_eq_fderivWithin]
        exact ((hd s).hasDerivWithinAt.congr hγ (hγ s hs)).derivWithin (uniqueDiffOn_Icc_zero_one s hs)
      refine (profileTime_isFutureCausal_iff F hf (γ s) _).2 ?_
      rw [e, hγ s hs]
      refine ⟨hτ0, ?_⟩
      change (1 + profileCoef f (x.1.1 + s * τ)) * ‖(κ s * τ / δ) • (y.1.2 - x.1.2)‖ ^ 2 ≤ τ ^ 2
      have h1 : κ s ^ 2 * (1 + profileCoef f (x.1.1 + s * τ)) = 1 := slope_sq_mul f _
      have h2 : ‖y.1.2 - x.1.2‖ ^ 2 / δ ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).2 (pow_le_pow_left₀ (norm_nonneg _) h 2)
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      calc (1 + profileCoef f (x.1.1 + s * τ)) * ((κ s * τ / δ) ^ 2 * ‖y.1.2 - x.1.2‖ ^ 2)
          = (κ s ^ 2 * (1 + profileCoef f (x.1.1 + s * τ))) * τ ^ 2 * (‖y.1.2 - x.1.2‖ ^ 2 / δ ^ 2) := by
            field_simp
        _ ≤ 1 * τ ^ 2 * 1 := by rw [h1]; gcongr
        _ = τ ^ 2 := by ring
    · rw [hγ 0 ⟨le_rfl, zero_le_one⟩]
      refine Prod.ext ?_ ?_
      · change x.1.1 + 0 * τ = x.1.1; ring
      · change x.1.2 + ((profileClock f (x.1.1 + 0 * τ) - profileClock f x.1.1) / δ) • (y.1.2 - x.1.2) = x.1.2
        simp
    · rw [hγ 1 ⟨zero_le_one, le_rfl⟩]
      have h1 : x.1.1 + 1 * τ = y.1.1 := by rw [hτ]; ring
      refine Prod.ext h1 ?_
      change x.1.2 + ((profileClock f (x.1.1 + 1 * τ) - profileClock f x.1.1) / δ) • (y.1.2 - x.1.2) = y.1.2
      rw [h1, div_self h0.ne', one_smul, add_sub_cancel]

/-- The relation read in `ℝ × F`. -/
theorem profileTime_ambient_le_iff (hf : ContDiff ℝ 3 f) {a b : ℝ} {x y : ℝ × F} (hx : x ∈ band F a b)
    (hy : y ∈ band F a b) : (profileTime F hf a b).ambientCausality.le (band F a b) x y ↔
      ‖y.2 - x.2‖ ≤ profileClock f y.1 - profileClock f x.1 := by
  rw [← profileTime_le_iff F hf ⟨x, hx⟩ ⟨y, hy⟩,
    (profileTime F hf a b).ambientCausality_le_iff le_rfl ⟨x, hx⟩ ⟨y, hy⟩]
  exact iff_of_eq (congrArg (fun N ↦ (profileTime F hf a b).causality.le N _ _)
    (Opens.ext (Set.ext fun z ↦ ⟨fun _ ↦ trivial, fun _ ↦ z.2⟩)))

/-- **The band is globally hyperbolic for `g(u, du)`, `u = f(t)`.** -/
theorem profile_globallyHyperbolic [FiniteDimensional ℝ F] (hf : ContDiff ℝ 3 f) (a b : ℝ) :
    (profileTime F hf a b).causality.GloballyHyperbolic := by
  haveI := FiniteDimensional.proper ℝ F
  have hs := (exG_isSubluminal F).isSubluminalOn (profile_isHyperbolicOn F hf (band F a b))
  refine ⟨TimeOrientation.causality_isCausal_of_ambient
    (ambientCausality_isCausal hs (σ := profileTime F hf a b) fun _ ↦ one_pos), fun p q ↦ ?_⟩
  set K : Set (ℝ × F) := (Icc p.1.1 q.1.1 ×ˢ univ) ∩ {z | ‖z.2 - p.1.2‖ ≤ profileClock f z.1 - profileClock f p.1.1 ∧
    ‖q.1.2 - z.2‖ ≤ profileClock f q.1.1 - profileClock f z.1} with hK
  have hc := continuous_profileClock hf
  have hmono := profileClock_strictMono hf
  have hKc : IsCompact K := by
    have hcl : IsClosed K := (isClosed_Icc.prod isClosed_univ).inter (IsClosed.and
      (isClosed_le (f := fun z : ℝ × F ↦ ‖z.2 - p.1.2‖) (g := fun z ↦ profileClock f z.1 - profileClock f p.1.1)
        (by fun_prop) (by fun_prop))
      (isClosed_le (f := fun z : ℝ × F ↦ ‖q.1.2 - z.2‖) (g := fun z ↦ profileClock f q.1.1 - profileClock f z.1)
        (by fun_prop) (by fun_prop)))
    refine ((isCompact_Icc (a := p.1.1) (b := q.1.1)).prod
      (isCompact_closedBall p.1.2 (profileClock f q.1.1 - profileClock f p.1.1))).of_isClosed_subset hcl ?_
    rintro z ⟨⟨h1, -⟩, h2, -⟩
    refine ⟨h1, ?_⟩
    rw [mem_closedBall_iff_norm]
    exact h2.trans (sub_le_sub_right (hmono.monotone h1.2) _)
  have hKW : K ⊆ range (Subtype.val : band F a b → ℝ × F) := by
    rintro z ⟨⟨h1, -⟩, -⟩
    exact ⟨⟨z, p.2.1.trans_le h1.1, h1.2.trans_lt q.2.2⟩, rfl⟩
  have e : (profileTime F hf a b).causality.diamond ⊤ p q = Subtype.val ⁻¹' K := by
    ext z
    rw [Causal.Causality.mem_diamond, profileTime_le_iff, profileTime_le_iff]
    refine ⟨fun h ↦ ⟨⟨⟨?_, ?_⟩, trivial⟩, h⟩, fun h ↦ h.2⟩
    · exact hmono.le_iff_le.1 (sub_nonneg.1 ((norm_nonneg _).trans h.1))
    · exact hmono.le_iff_le.1 (sub_nonneg.1 ((norm_nonneg _).trans h.2))
  rw [e]
  exact (IsInducing.subtypeVal.isCompact_preimage_iff hKW).2 hKc

/-- **`{t = 0}` is a Cauchy surface of the band for `g(u, du)`, `u = f(t)`, in ETT's sense.** -/
theorem profile_isCauchySurfaceOn [FiniteDimensional ℝ F] (hf : ContDiff ℝ 3 f) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (profileTime F hf a b).ambientCausality.IsCauchySurfaceOn (band F a b) {z : ℝ × F | z.1 = 0} := by
  set σ := profileTime F hf a b with hσ
  have hs := (exG_isSubluminal F).isSubluminalOn (profile_isHyperbolicOn F hf (band F a b))
  have hk : (metric (profile_isHyperbolicOn F hf (band F a b))).IsCkMetric 2 :=
    metric_isCkMetric _ (contDiff_exG F 2) (contDiff_profile F (by norm_num; exact hf)).contDiffOn
  have hcaus := ambientCausality_isCausal hs (σ := σ) fun _ ↦ one_pos
  have hcaus' : ∀ ⦃x y : ℝ × F⦄, σ.ambientCausality.le (band F a b) x y →
      σ.ambientCausality.le (band F a b) y x → x = y := fun x y h h' ↦
    hcaus (σ.ambientCausality.le_mono le_top h) (σ.ambientCausality.le_mono le_top h')
  have hF : ∀ x : band F a b, σ.IsFutureCausal (x := x) (exT F x : ℝ × F) := fun x ↦
    (profileTime_isFutureCausal_iff F hf x _).2 ⟨by change 0 < 1 + x.1.1 ^ 2; positivity, by
      simp only [exT, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; positivity⟩
  intro I c hc
  exact existsUnique_mem_of_no_end F ha hb hc.1.nonempty hc.1.ordConnected hc.1.continuousOn
    (fun t ht ↦ hc.1.mem ht) (fun s hs' t ht h ↦ minkowskiTime_norm_le_of_le
      ((nested_minkowski hs (σ := σ) fun _ ↦ one_pos).1 (hc.1.le_of_le hs' ht h)))
    (fun y hy ↦ TimeOrientation.not_isFutureEnd_of_inextensible hk (contDiff_exT F).contDiffOn hF hcaus' hc hy)
    fun y hy ↦ TimeOrientation.not_isPastEnd_of_inextensible hk (contDiff_exT F).contDiffOn hF hcaus' hc hy

theorem profile_isCauchySurface [FiniteDimensional ℝ F] (hf : ContDiff ℝ 3 f) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (profileTime F hf a b).causality.IsCauchySurface (Subtype.val ⁻¹' {z : ℝ × F | z.1 = 0}) :=
  (profileTime F hf a b).ambientCausality_isCauchySurfaceOn_iff.1 (profile_isCauchySurfaceOn F hf ha hb)

/-! ## 2. Two functions and a region bounded by a light cone -/

theorem contDiff_id₃ : ContDiff ℝ 3 fun t : ℝ ↦ t := contDiff_id

/-- `t` for `t ≤ 1/2`, larger than `t` for `t > 1/2`, smooth. -/
def bent (t : ℝ) : ℝ := t + expNegInvGlue (t - 1 / 2)

theorem contDiff_bent : ContDiff ℝ 3 bent :=
  contDiff_id.add ((expNegInvGlue.contDiff (n := 3)).comp (contDiff_id.sub contDiff_const))

theorem bent_of_le {t : ℝ} (h : t ≤ 1 / 2) : bent t = t := by
  rw [bent, expNegInvGlue.zero_of_nonpos (by linarith), add_zero]

theorem lt_bent {t : ℝ} (h : 1 / 2 < t) : t < bent t :=
  lt_add_of_pos_right _ (expNegInvGlue.pos_of_pos (by linarith))

/-- For `t > 1/2` the coefficient of `u₂` is larger than that of `u₁`. -/
theorem profileCoef_lt_bent {t : ℝ} (h : 1 / 2 < t) : profileCoef (fun t ↦ t) t < profileCoef bent t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ expNegInvGlue (t - 1 / 2)) (deriv (fun t : ℝ ↦ expNegInvGlue (t - 1 / 2)) t) t :=
    ((((expNegInvGlue.contDiff (n := 3)).comp (contDiff_id.sub contDiff_const)).differentiable
      (by norm_num)) t).hasDerivAt
  have h2 : 0 ≤ deriv (fun t : ℝ ↦ expNegInvGlue (t - 1 / 2)) t :=
    Monotone.deriv_nonneg fun a b hab ↦ expNegInvGlue.monotone (by linarith)
  have h3 : deriv bent t = 1 + deriv (fun t : ℝ ↦ expNegInvGlue (t - 1 / 2)) t := ((hasDerivAt_id t).add h1).deriv
  have h4 := lt_bent h
  simp only [profileCoef, deriv_id'', h3]
  nlinarith

variable [FiniteDimensional ℝ F]

/-- The points of `{-1 < t < 1/2}` that are not in the causal future of `(1/4, 0)`, for `g(u, du)`, `u = t`. -/
def coneRegion : Opens (ℝ × F) :=
  ⟨{x | -1 < x.1 ∧ x.1 < 1 / 2 ∧ profileClock (fun t ↦ t) x.1 - profileClock (fun t ↦ t) (1 / 4) < ‖x.2‖}, by
    have := continuous_profileClock contDiff_id₃
    exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt ((this.comp continuous_fst).sub continuous_const) continuous_snd.norm))⟩

omit [FiniteDimensional ℝ F] [InnerProductSpace ℝ F] in
theorem zero_subset_coneRegion : {z : ℝ × F | z.1 = 0} ⊆ coneRegion F := fun z hz ↦ by
  have hz : z.1 = 0 := hz
  refine ⟨by rw [hz]; norm_num, by rw [hz]; norm_num, lt_of_lt_of_le (sub_neg.2 ?_) (norm_nonneg _)⟩
  exact profileClock_strictMono contDiff_id₃ (by rw [hz]; norm_num)

omit [FiniteDimensional ℝ F] [InnerProductSpace ℝ F] in
theorem coneRegion_le {a b : ℝ} (ha : a ≤ -1) (hb : 1 / 2 ≤ b) : coneRegion F ≤ band F a b := fun _ hx ↦
  ⟨ha.trans_lt hx.1, hx.2.1.trans_le hb⟩

omit [FiniteDimensional ℝ F] [InnerProductSpace ℝ F] in
theorem eqOn_bent {O : Opens (ℝ × F)} (hO : ∀ x ∈ O, x.1 ≤ 1 / 2) : EqOn (profile F fun t ↦ t) (profile F bent) O :=
  fun x hx ↦ (bent_of_le (hO x hx)).symm

/-- **The region is a common development** of `u₁ = t` on `{-1 < t < 1}` and `u₂` on any `U₂` that contains it. -/
theorem coneRegion_isCommonDevelopment {U₂ : Opens (ℝ × F)} (hU₂ : coneRegion F ≤ U₂) :
    (profileTime F contDiff_id₃ (-1) 1).ambientCausality.IsCommonDevelopment {z : ℝ × F | z.1 = 0} (band F (-1) 1) U₂
      (fun O : Opens (ℝ × F) ↦ EqOn (profile F fun t ↦ t) (profile F bent) O) (coneRegion F) := by
  haveI := FiniteDimensional.proper ℝ F
  have hle : coneRegion F ≤ band F (-1) 1 := coneRegion_le F le_rfl (by norm_num)
  refine ⟨le_inf hle hU₂, zero_subset_coneRegion F, eqOn_bent F fun x hx ↦ hx.2.1.le, ?_⟩
  refine (profile_isCauchySurfaceOn F contDiff_id₃ (by norm_num) one_pos).of_causallyConvexIn ⟨hle, ?_⟩
    (zero_subset_coneRegion F)
  intro p hp q hq z hz
  obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
  have hzb := (profileTime F contDiff_id₃ (-1) 1).ambientCausality.le_mem_right h1
  have h2 := (profileTime_ambient_le_iff F contDiff_id₃ hzb (hle hq)).1 h2
  have h3 : z.1 ≤ q.1 := (profileClock_strictMono contDiff_id₃).le_iff_le.1 (sub_nonneg.1 ((norm_nonneg _).trans h2))
  refine ⟨hzb.1, h3.trans_lt hq.2.1, ?_⟩
  have h4 := hq.2.2
  have h5 := norm_sub_norm_le q.2 z.2
  linarith

omit [FiniteDimensional ℝ F] [InnerProductSpace ℝ F] in
/-- **The light cone of `(1/4, 0)` is in the frontier of the region.** -/
theorem cone_mem_frontier {q : ℝ × F} (h1 : -1 < q.1) (h2 : q.1 < 1 / 2)
    (h3 : ‖q.2‖ = profileClock (fun t ↦ t) q.1 - profileClock (fun t ↦ t) (1 / 4)) :
    q ∈ frontier (coneRegion F : Set (ℝ × F)) := by
  rw [(coneRegion F).isOpen.frontier_eq]
  refine ⟨?_, fun h ↦ (h3 ▸ h.2.2).false⟩
  refine mem_closure_of_frequently_of_tendsto (f := fun t : ℝ ↦ ((t, q.2) : ℝ × F)) (b := 𝓝[<] q.1) ?_ ?_
  · refine Filter.Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h1)] with t ht ht'
    refine ⟨ht', lt_trans ht h2, ?_⟩
    change _ < ‖q.2‖
    rw [h3]
    exact sub_lt_sub_right (profileClock_strictMono contDiff_id₃ ht) _
  · exact ((continuous_id.prodMk continuous_const).tendsto q.1).mono_left nhdsWithin_le_nhds

/-! ## 3. The two instances -/

omit [FiniteDimensional ℝ F] in
theorem sameFutureOn_profileTime {a b a' b' : ℝ} {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 3 f₁) (hf₂ : ContDiff ℝ 3 f₂)
    (A : Set (ℝ × F)) : (profileTime F hf₁ a b).SameFutureOn (profileTime F hf₂ a' b') A := fun x h₁ _ _ ↦
  (profileTime F hf₁ a b).timelike ⟨x, h₁⟩

omit [FiniteDimensional ℝ F] in
/-- Two distinct points of the light cone, one in the past of the other, in the future of `S`. -/
theorem exists_two_points [Nontrivial F] : ∃ p q : ℝ × F, p ≠ q ∧ p.1 < 1 / 2 ∧ q.1 < 1 / 2 ∧
    p ∈ frontier (coneRegion F : Set (ℝ × F)) ∧ q ∈ frontier (coneRegion F : Set (ℝ × F)) ∧
    p ∈ band F (-1) 1 ∧ q ∈ band F (-1) 1 ∧
    (profileTime F contDiff_id₃ (-1) 1).ambientCausality.le (band F (-1) 1) p q ∧
    p ∈ (profileTime F contDiff_id₃ (-1) 1).ambientCausality.Jplus (band F (-1) 1) {z : ℝ × F | z.1 = 0} := by
  have hmono := profileClock_strictMono contDiff_id₃
  set K := profileClock fun t : ℝ ↦ t with hK
  obtain ⟨e, he⟩ := exists_norm_eq F (sub_nonneg.2 (hmono.monotone (show (1 / 4 : ℝ) ≤ 3 / 8 by norm_num)))
  have hp : ((1 / 4, 0) : ℝ × F) ∈ band F (-1) 1 := by constructor <;> norm_num
  have hq : ((3 / 8, e) : ℝ × F) ∈ band F (-1) 1 := by constructor <;> norm_num
  have h0 : ((0, 0) : ℝ × F) ∈ band F (-1) 1 := by constructor <;> norm_num
  refine ⟨(1 / 4, 0), (3 / 8, e), fun h ↦ ?_, by norm_num, by norm_num, cone_mem_frontier F (by norm_num) (by norm_num) (by simp),
    cone_mem_frontier F (by norm_num) (by norm_num) he, hp, hq, ?_, (0, 0), rfl, ?_⟩
  · have := congrArg Prod.fst h; norm_num at this
  · rw [profileTime_ambient_le_iff F contDiff_id₃ hp hq, sub_zero]
    exact he.le
  · rw [profileTime_ambient_le_iff F contDiff_id₃ h0 hp, sub_zero, norm_zero, sub_nonneg]
    exact hmono.monotone (by norm_num)

/-- **Step 2 of Theorem 4.64 on a frontier that contains a light cone.** `u₁ = t` on `U₁ = {-1 < t < 1}`, `u₂ = bent t` on
`U₂ = {-2 < t < 3/4}`, `V = coneRegion`. (1) Where `t > 1/2` the causal vectors of `g(u₂)` are timelike for `g(u₁)`: the
two metrics are not conformal. (2) `V` is a common development. (3) Two distinct points `p ≤ q` of `∂V ∩ U₁ ∩ U₂`, in
the future of `S`. (4) The conclusion of `frontierStaysIn_of_isCommonDevelopment`, all its hypotheses being proved. -/
theorem instance_frontierStaysIn [Nontrivial F] :
    (∀ x ∈ band F (-1) 1 ⊓ band F (-2) (3 / 4), 1 / 2 < x.1 → ∀ v : ℝ × F, v ≠ 0 →
      field (exG F) (profile F bent) x v v ≤ 0 → field (exG F) (profile F fun t ↦ t) x v v < 0) ∧
    (profileTime F contDiff_id₃ (-1) 1).ambientCausality.IsCommonDevelopment {z : ℝ × F | z.1 = 0} (band F (-1) 1)
      (band F (-2) (3 / 4)) (fun O : Opens (ℝ × F) ↦ EqOn (profile F fun t ↦ t) (profile F bent) O) (coneRegion F) ∧
    (∃ p q : ℝ × F, p ≠ q ∧ (profileTime F contDiff_id₃ (-1) 1).ambientCausality.le (band F (-1) 1) p q ∧
      p ∈ (profileTime F contDiff_id₃ (-1) 1).ambientCausality.Jplus (band F (-1) 1) {z : ℝ × F | z.1 = 0} ∧
      p ∈ frontier (coneRegion F : Set (ℝ × F)) ∩ (band F (-1) 1 ⊓ band F (-2) (3 / 4) : Opens (ℝ × F)) ∧
      q ∈ frontier (coneRegion F : Set (ℝ × F)) ∩ (band F (-1) 1 ⊓ band F (-2) (3 / 4) : Opens (ℝ × F))) ∧
    (profileTime F contDiff_id₃ (-1) 1).ambientCausality.FrontierStaysIn (band F (-1) 1) {z : ℝ × F | z.1 = 0}
      (coneRegion F) ((band F (-1) 1 ⊓ band F (-2) (3 / 4) : Opens (ℝ × F)) : Set (ℝ × F)) := by
  have hV := coneRegion_isCommonDevelopment F (coneRegion_le F (a := -2) (b := 3 / 4) (by norm_num) (by norm_num))
  refine ⟨fun x _ hx v hv h ↦ ?_, hV, ?_, ?_⟩
  · rw [field_profile F contDiff_bent, stretchForm_apply, real_inner_self_eq_norm_sq] at h
    rw [field_profile F contDiff_id₃, stretchForm_apply, real_inner_self_eq_norm_sq]
    have h1 := profileCoef_lt_bent hx
    rcases (norm_nonneg v.2).eq_or_lt with h2 | h2
    · have h3 : v.1 ≠ 0 := fun h3 ↦ hv (Prod.ext h3 (norm_eq_zero.1 h2.symm))
      rw [← h2]
      have := mul_self_pos.2 h3
      nlinarith
    · nlinarith [mul_pos (sub_pos.2 h1) (pow_pos h2 2)]
  · obtain ⟨p, q, hne, hp2, hq2, hp, hq, hpb, hqb, hpq, hpS⟩ := exists_two_points F
    exact ⟨p, q, hne, hpq, hpS, ⟨hp, hpb, by linarith [hpb.1], by linarith⟩, hq, hqb, by linarith [hqb.1], by linarith⟩
  · exact frontierStaysIn_of_isCommonDevelopment (profileTime F contDiff_id₃ (-1) 1)
      (profileTime F contDiff_bent (-2) (3 / 4)) (contDiff_exG F 2) (contDiff_profile F contDiff_id₃).contDiffOn
      (profile_globallyHyperbolic F _ _ _) (profile_isCauchySurface F _ (by norm_num) one_pos)
      (profile_globallyHyperbolic F _ _ _) (profile_isCauchySurface F _ (by norm_num) (by norm_num))
      (sameFutureOn_profileTime F _ _ _) hV

omit [FiniteDimensional ℝ F] in
theorem isPreconnected_overlap :
    IsPreconnected ((band F (-1) 1 ⊓ band F (-2) (1 / 2) : Opens (ℝ × F)) : Set (ℝ × F)) := by
  have e : (band F (-1) 1 ⊓ band F (-2) (1 / 2) : Opens (ℝ × F)) = band F (-1) (1 / 2) := by
    ext x
    exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (by norm_num)⟩, by linarith [h.1], h.2⟩⟩
  rw [e]; exact isPreconnected_band F _ _

/-- For `U₂ = {-2 < t < 1/2}`, `U₁ ∩ U₂` is itself a common development, so the restart is `U₁ ∩ U₂`. -/
theorem overlap_sliceRestart (O : Opens (ℝ × F)) (hO : (profileTime F contDiff_id₃ (-1) 1).ambientCausality.IsCommonDevelopment
      {z : ℝ × F | z.1 = 0} (band F (-1) 1) (band F (-2) (1 / 2))
      (fun O : Opens (ℝ × F) ↦ EqOn (profile F fun t ↦ t) (profile F bent) O) O) :
    (profileTime F contDiff_id₃ (-1) 1).ambientCausality.SliceRestart (band F (-1) 1) {z : ℝ × F | z.1 = 0} O
      ((band F (-1) 1 ⊓ band F (-2) (1 / 2) : Opens (ℝ × F)) : Set (ℝ × F)) (fun _ ↦ ∃ O',
        (profileTime F contDiff_id₃ (-1) 1).ambientCausality.IsCommonDevelopment {z : ℝ × F | z.1 = 0} (band F (-1) 1)
          (band F (-2) (1 / 2)) (fun O : Opens (ℝ × F) ↦ EqOn (profile F fun t ↦ t) (profile F bent) O) O' ∧ O < O') := by
  haveI := FiniteDimensional.proper ℝ F
  have hV := coneRegion_isCommonDevelopment F (coneRegion_le F (a := -2) (b := 1 / 2) (by norm_num) le_rfl)
  intro p hp _
  refine ⟨band F (-1) 1 ⊓ band F (-2) (1 / 2), ⟨le_rfl, fun x hx ↦ hV.le (hV.subset hx), eqOn_bent F fun x hx ↦
    hx.2.2.le, ?_⟩, lt_of_le_of_ne hO.le (by
      rintro rfl
      exact ((band F (-1) 1 ⊓ band F (-2) (1 / 2) : Opens (ℝ × F)).isOpen.frontier_eq ▸ hp.1).2 hp.2)⟩
  refine (profile_isCauchySurfaceOn F contDiff_id₃ (by norm_num) one_pos).of_causallyConvexIn ⟨inf_le_left, ?_⟩
    fun x hx ↦ hV.le (hV.subset hx)
  intro p hp q hq z hz
  obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
  have hzb := (profileTime F contDiff_id₃ (-1) 1).ambientCausality.le_mem_right h1
  have h2 := (profileTime_ambient_le_iff F contDiff_id₃ hzb hq.1).1 h2
  have h3 := (profileClock_strictMono contDiff_id₃).le_iff_le.1 (sub_nonneg.1 ((norm_nonneg _).trans h2))
  exact ⟨hzb, by linarith [hzb.1], h3.trans_lt hq.2.2⟩

/-- **Theorem 4.64 with every hypothesis proved**: `u₁ = t` on `U₁ = {-1 < t < 1}`, `u₂ = bent t` on `U₂ = {-2 < t < 1/2}`,
two functions that differ. There is a common development, `V = coneRegion`, whose frontier meets `U₁ ∩ U₂`. -/
theorem instance_ers_theorem_4_64_of_restart [Nontrivial F] :
    (∃ x, profile F (fun t ↦ t) x ≠ profile F bent x) ∧
    (∃ O, (profileTime F contDiff_id₃ (-1) 1).ambientCausality.IsCommonDevelopment {z : ℝ × F | z.1 = 0} (band F (-1) 1)
      (band F (-2) (1 / 2)) (fun O : Opens (ℝ × F) ↦ EqOn (profile F fun t ↦ t) (profile F bent) O) O ∧
      (frontier (O : Set (ℝ × F)) ∩ (band F (-1) 1 ⊓ band F (-2) (1 / 2) : Opens (ℝ × F))).Nonempty) ∧
    EqOn (profile F fun t ↦ t) (profile F bent) (band F (-1) 1 ⊓ band F (-2) (1 / 2) : Opens (ℝ × F)) ∧
    (profileTime F contDiff_id₃ (-1) 1).ambientCausality.GloballyHyperbolicOn
      (band F (-1) 1 ⊓ band F (-2) (1 / 2)) := by
  haveI := FiniteDimensional.proper ℝ F
  have hV := coneRegion_isCommonDevelopment F (coneRegion_le F (a := -2) (b := 1 / 2) (by norm_num) le_rfl)
  have key := ers_theorem_4_64_of_restart (profileTime F contDiff_id₃ (-1) 1)
    (profileTime F contDiff_bent (-2) (1 / 2)) (contDiff_exG F 2) (contDiff_profile F contDiff_id₃).contDiffOn
    (profile_globallyHyperbolic F _ _ _) (profile_isCauchySurface F _ (by norm_num) one_pos)
    (profile_globallyHyperbolic F _ _ _) (profile_isCauchySurface F _ (by norm_num) (by norm_num))
    (isConnected_zero F).isPreconnected (isPreconnected_overlap F) ⟨_, hV⟩ (overlap_sliceRestart F)
  refine ⟨⟨(1, 0), (lt_bent (t := 1) (by norm_num)).ne⟩, ⟨_, hV, ?_⟩, key.1, key.2.2.1⟩
  obtain ⟨p, -, -, hp2, -, hp, -, hpb, -⟩ := exists_two_points F
  exact ⟨p, hp, hpb, by linarith [hpb.1], hp2⟩

/-! ### The timelike form -/

/-- The slice `{t = 0}` in the band. -/
def bandSlice {a b : ℝ} (ha : a < 0) (hb : 0 < b) (x : F) : band F a b := ⟨(0, x), ha, hb⟩

theorem bandSlice_isSpacelikeHypersurface (hf : ContDiff ℝ 3 f) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (metric (profile_isHyperbolicOn F hf (band F a b))).IsSpacelikeHypersurface F (bandSlice F ha hb) := by
  have h0 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) 1 fun x ↦ (bandSlice F ha hb x).1 :=
    contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id)
  have h1 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) 1 (bandSlice F ha hb) := fun x ↦
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 (h0 x)
  refine ⟨h1, fun x y h ↦ congrArg (fun z ↦ z.1.2) h, by rw [Module.finrank_prod, Module.finrank_self, add_comm],
    fun x v hv ↦ ?_⟩
  have e : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (bandSlice F ha hb) x : F →L[ℝ] ℝ × F) = ContinuousLinearMap.inr ℝ ℝ F := by
    have h2 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x ↦ (bandSlice F ha hb x).1) x = ContinuousLinearMap.inr ℝ ℝ F := by
      rw [mfderiv_eq_fderiv]
      exact ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x)).fderiv
    rw [← h2]
    unfold mfderiv
    rw [if_pos ((h1 x).mdifferentiableAt one_ne_zero), if_pos ((h0 x).mdifferentiableAt one_ne_zero)]
    rfl
  have h3 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (bandSlice F ha hb) x v = ((0, v) : ℝ × F) :=
    congrArg (fun L : F →L[ℝ] ℝ × F ↦ L v) e
  rw [h3]
  obtain ⟨v, rfl⟩ : ∃ w : F, w = v := ⟨v, rfl⟩
  change 0 < field (exG F) (profile F f) (0, x) (0, v) (0, v)
  rw [field_profile F hf, stretchForm_apply, real_inner_self_eq_norm_sq]
  have h4 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have := one_add_profileCoef_pos f 0
  simp only [mul_zero, neg_zero, zero_add]
  positivity

omit [FiniteDimensional ℝ F] [InnerProductSpace ℝ F] in
theorem bandSlice_isEmbedding {a b : ℝ} (ha : a < 0) (hb : 0 < b) : IsEmbedding (bandSlice F ha hb) :=
  .of_comp (g := fun z : band F a b ↦ z.1.2) (by unfold bandSlice; fun_prop) (by fun_prop) .id

omit [FiniteDimensional ℝ F] [InnerProductSpace ℝ F] in
theorem range_bandSlice {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    range (fun x ↦ (bandSlice F ha hb x).1) = {z : ℝ × F | z.1 = 0} := by
  ext ⟨t, x⟩
  exact ⟨fun ⟨y, hy⟩ ↦ (congrArg Prod.fst hy).symm, fun h ↦ ⟨x, Prod.ext (show (0 : ℝ) = t from h.symm) rfl⟩⟩

theorem bandSlice_isTimelikeCauchyOn (hf : ContDiff ℝ 3 f) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (profileTime F hf a b).IsTimelikeCauchyOn ((1 : ℕ∞) : ℕ∞ω) ⊤ (range (bandSlice F ha hb)) := by
  have e : range (bandSlice F ha hb) = Subtype.val ⁻¹' {z : ℝ × F | z.1 = 0} := by
    rw [← range_bandSlice F ha hb, show range (fun x ↦ (bandSlice F ha hb x).1) = Subtype.val '' range (bandSlice F ha hb) from
      range_comp Subtype.val _, preimage_image_eq _ Subtype.val_injective]
  rw [e]
  exact TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) (profile_isCauchySurface F hf ha hb)

/-- **The timelike form of Theorem 4.64 with every hypothesis proved**, for the same two functions and the slice `{t = 0}`. -/
theorem instance_ers_theorem_4_64_of_restart_timelike :
    EqOn (profile F fun t ↦ t) (profile F bent) (band F (-1) 1 ⊓ band F (-2) (1 / 2) : Opens (ℝ × F)) :=
  ers_theorem_4_64_of_restart_timelike (profileTime F contDiff_id₃ (-1) 1) (profileTime F contDiff_bent (-2) (1 / 2))
    (m := 1) one_ne_zero (n := 2) (by norm_num) (contDiff_exG F 2)
    (contDiff_profile F (by norm_num; exact contDiff_id₃)).contDiffOn
    (contDiff_profile F (by norm_num; exact contDiff_bent)).contDiffOn (profile_globallyHyperbolic F _ _ _)
    (profile_globallyHyperbolic F _ _ _) (isConnected_zero F).isPreconnected
    (bandSlice_isSpacelikeHypersurface F contDiff_id₃ (by norm_num) one_pos) (bandSlice_isEmbedding F _ _) (range_bandSlice F _ _)
    (bandSlice_isSpacelikeHypersurface F contDiff_bent (by norm_num) (by norm_num)) (bandSlice_isEmbedding F _ _)
    (range_bandSlice F _ _) (bandSlice_isTimelikeCauchyOn F contDiff_id₃ _ _) (bandSlice_isTimelikeCauchyOn F contDiff_bent _ _)
    (isPreconnected_overlap F)
    ⟨_, coneRegion_isCommonDevelopment F (coneRegion_le F (a := -2) (b := 1 / 2) (by norm_num) le_rfl)⟩
    (overlap_sliceRestart F)

end Quasilinear

end Lorentz
