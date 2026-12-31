import Causal.GalileoCurveForm
import Causal.Model.Determination
import Causal.Dominating
import Causal.Model.Ray
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Dominating causalities: `du = 0`, holomorphic functions, and the equation of heat

Target `T-abs-dominating` (`programme/roadmap.toml`, DEC-386); layer 3: models are imported. **No label is marked**: no label of
`ETT.tex`. The examples are those of the lecture notes, `lectures/ett/16-dominating.tex`, sections « Domination » and « Exercises ».

> A causality which is slower than both has $x\leq_Uy$ only if $x=y$. It does not dominate: nothing is before $p$, so Definition
> `def:determined` would give $v=u$ near $p$ for all solutions $u$ and $v$. (`ex:no-slowest`)

> Let $\mathscr C$ be a causality on $\R^2$ such that $y\leq_Up$ and $y\neq p$ imply $t(y)<t(p)$ […] So $\mathscr C$ does not dominate the
> equation at the solution $0$. (`ex:heat-dominated`)

> On $\mathbb C=\R^2$, let $\mathrm{Sol}(U)$ be the set of the holomorphic functions on $U$. Show that the causality $\mathscr C_1$ of Example
> `ex:no-slowest` dominates this equation. Is every function of class $C^\infty$ on $\{t=0\}$ the restriction of a solution?
> (`ex:holomorphic`)

| the text | theorem |
|---|---|
| `ex:no-slowest`: `du = 0` | `constEquation`; `mem_constEquation_iff_hasFDerivAt`: it is `df = 0` |
| — `𝒞₁`, `𝒞₂`, the constant cone fields of `(1, 0)` and `(1, 1)`, with `≪` empty | `rayOne`, `rayTwo`, from `rayCausality` (`Causal.Model.Ray`) |
| — both dominate | `rayOne_rayTwo_dominate`; in every normed space and direction: `rayCausality_dominates_const` |
| — time goes forward for both | `rayOne_fst_lt`, `rayTwo_fst_lt` |
| — slower than both: `x ≤_U y` only if `x = y`, and it does not dominate | `eq_of_le_of_slower`, `not_dominates_of_slower` (at any solution) |
| — **there is no slowest dominating causality** | `not_exists_slowest_dominatesEquation` |
| — even if it is only asked to be slower than those which are causally arc-connected and along which the time increases | `not_exists_slowest_dominatesEquation_of_fst_lt`; at each solution, `not_exists_slowest_dominates` |
| `ex:heat-dominated`: the solution of Tychonoff | **`exists_tychonoff`**, proved |
| — no causality along which the time increases dominates the equation of heat | `not_dominates_heat_zero` as in the text; `not_dominates_heat` at any solution; `not_determinedByPast_heat_of_sol_subset` with a hypothesis at one point `p` only |
| — Galileo's one, for instance | `galileoPlane_not_dominates_heat` |
| `ex:holomorphic` | `rayCausality_dominates_holomorphic`, `exists_smooth_not_restrict_holomorphic` |

Not in the text: on `ℝ`, `du = 0` has a slowest dominating causality among those which are causally arc-connected and along which the time
increases (`rayLine_leNested`, `rayLine_dominates_iff`). This is an instance of `dominates_iff_leNested_of_slowest`.

The hypotheses of the general theorems hold together: `dominatedDomain_example` (with `v ≠ u`), `cauchySurface_dominates_example`,
`not_exists_slowest_dominates'`.

## The solution of Tychonoff

`h(t, x) = ∑ g⁽ᵏ⁾(t) x²ᵏ / (2k)!`, with `g(t) = exp (-1/t²)` for `t > 0` and `0` for `t ≤ 0`. Cauchy's estimate on the circle of centre `t` and
radius `t/4` gives `|g⁽ᵏ⁾(t)| ≤ k! (4/t)ᵏ exp (-1/(5t²)) ≤ K (k!)² εᵏ` for every `ε > 0` (`Tychonoff.coef_bound`), uniformly in `t`. With
the coefficients `H (2k) = g⁽ᵏ⁾`, `H (2k+1) = 0`, the derivative `∂ₜ` shifts the series by two and `∂ₓ` by one
(`Tychonoff.IsHeatChain.hasFDerivAt`), so it is of class `C^∞` by induction.

## Hypothesis checklist

| the text | here |
|---|---|
| `y ≤_U p`, `y ≠ p` imply `t(y) < t(p)`, for every `U` and `p` | ✓ carried; ⚠ weakened to `U = ℝ²` and one `p` in `not_determinedByPast_heat_of_sol_subset` |
| `h` of class `C^∞`, `∂ₜh = ∂ₓ²h`, `h = 0` for `t ≤ 0`, `h(t, 0) = exp (-1/t²)` for `t > 0` | ✓ proved, no hypothesis is left |
| `𝒞₁` on `ℂ = ℝ²` | ✓ the direction `1` of `ℂ`; every direction |

## SCOPE (disclosed)

* The solutions of `heatEquation` are of class `C^∞`; the text does not say which class it takes. For a larger class of solutions the
  statement is weaker, and it is proved for every equation with these solutions among its own (`hE`).
* A map on an open `U` is differentiated through its extension by `0` (`zeroExt`, in
  `Causal.Dominating`), at points of `U` only; `mem_localEquation_iff` says that
  for the restriction of a map of `M` it is the map itself.
* `ex:holomorphic`: « the restriction of a solution » is read as the restriction of a solution on some open set which contains the line
  `{t = 0}`; so the answer « no » covers the solutions on `ℂ`. Two sentences of the printed solution are not formalized: « its solutions are
  determined by `{t = 0}` » and « most initial conditions have no solution ». For the second, one initial condition without solution is given.
* « It comes from nowhere in the past » and « in Example `ex:heat`, the signal came from infinity » are comments, and are not formalized.
* `galileoPlane` is `galileoCurve 1`, on `ℝ × ℝ¹`, carried to `ℝ × ℝ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Metric Causality
open scoped ContDiff

universe u v

/-! ### A signal which goes in one direction dominates if solutions are determined by one point -/

section Ray

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {e : V}

/-- **If two solutions on a small ball are equal as soon as they are near one point, every such causality dominates the equation.** -/
theorem rayCausality_dominatesEquation {B : Type v} {E : Equation V B}
    (hE : ∀ (p : V) (r : ℝ), 0 < r → ∀ v ∈ E.Sol ⟨ball p r, isOpen_ball⟩, ∀ w ∈ E.Sol ⟨ball p r, isOpen_ball⟩, ∀ y ∈ ball p r,
      (∀ᶠ z in 𝓝 y, ∀ hz : z ∈ ball p r, v ⟨z, hz⟩ = w ⟨z, hz⟩) → v = w) (he : e ≠ 0) :
    (rayCausality e he).DominatesEquation E := fun u hu => by
  refine Dominates.of_continuation (fun p N hN => ?_) (fun U p hp => ?_) fun U p hp => ?_
  · obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hN
    exact ⟨⟨ball p r, isOpen_ball⟩, mem_ball_self hr, hb, fun v hv y hy h z hz =>
      congrFun (hE p r hr v hv _ (hu.restrict _) y hy h) ⟨z, hz⟩⟩
  · obtain ⟨k, hk, h, -⟩ := rayCausality_exists_ball (e := e) (he := he) hp
    exact ⟨_, h, by simp [hk.ne', he]⟩
  · obtain ⟨k, hk, -, h⟩ := rayCausality_exists_ball (e := e) (he := he) hp
    exact ⟨_, h, by simp [hk.ne', he]⟩

end Ray

/-! ### `ex:no-slowest`: the equation `du = 0` -/

section Constant

/-- **The equation `du = 0`**: the solutions are the locally constant maps. -/
def constEquation (M : Type u) (B : Type v) [TopologicalSpace M] : Equation M B where
  Sol U := {u | IsLocallyConstant u}
  restrict h _ hu := hu.comp_continuous (continuous_inclusion h)
  glue {U} 𝒪 h𝒪 hcov u hu := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    obtain ⟨O, hO, hx⟩ := hcov x x.2
    have h1 := (IsLocallyConstant.iff_eventually_eq _).1 (hu O hO) ⟨x, hx⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h1 ⊢
    filter_upwards [h1, O.isOpen.mem_nhds hx] with z hz hzO w hw
    subst hw
    exact hz ⟨w, hzO⟩ rfl

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For the restriction of a function `f` to `U`, the equation is `df = 0` at each point of `U`. -/
theorem mem_constEquation_iff_hasFDerivAt {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Opens V} {f : V → F} :
    (fun x : U => f x) ∈ (constEquation V F).Sol U ↔ ∀ p ∈ U, HasFDerivAt f (0 : V →L[ℝ] F) p := by
  constructor
  · intro h p hp
    have h1 := (IsLocallyConstant.iff_eventually_eq _).1 h ⟨p, hp⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    refine (hasFDerivAt_const (f p) p).congr_of_eventuallyEq ?_
    filter_upwards [h1, U.isOpen.mem_nhds hp] with z hz hzU using hz ⟨z, hzU⟩ rfl
  · intro h
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 U.isOpen x x.2
    filter_upwards [continuous_subtype_val.continuousAt (ball_mem_nhds (x : V) hr)] with z hz
    exact isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball (x : V) r).isPreconnected
      (fun y hy => (h y (hb hy)).differentiableAt.differentiableWithinAt) (fun y hy => (h y (hb hy)).fderiv) hz (mem_ball_self hr)

/-- **Each causality with one direction dominates `du = 0`**, at every solution. -/
theorem rayCausality_dominates_const (B : Type v) {e : V} (he : e ≠ 0) :
    (rayCausality e he).DominatesEquation (constEquation V B) :=
  rayCausality_dominatesEquation (fun p r hr v hv w hw y hy h => by
    haveI : PreconnectedSpace (⟨ball p r, isOpen_ball⟩ : Opens V) :=
      Subtype.preconnectedSpace (convex_ball p r).isPreconnected
    funext z
    rw [hv.apply_eq_of_preconnectedSpace z ⟨y, hy⟩, hw.apply_eq_of_preconnectedSpace z ⟨y, hy⟩]
    exact h.self_of_nhds hy) he

/-- The direction `(1, 1)` is not `0`. -/
theorem one_one_ne_zero : ((1, 1) : ℝ × ℝ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)

/-- `𝒞₁` of `ex:no-slowest`: a signal goes in the direction `(1, 0)`. -/
noncomputable def rayOne : Causality (ℝ × ℝ) := rayCausality (1, 0) (one_zero_ne_zero ℝ)

/-- `𝒞₂` of `ex:no-slowest`: a signal goes in the direction `(1, 1)`. -/
noncomputable def rayTwo : Causality (ℝ × ℝ) := rayCausality (1, 1) one_one_ne_zero

theorem rayCausality_fst_lt {e : ℝ × ℝ} {he : e ≠ 0} (h1 : 0 < e.1) {U : Opens (ℝ × ℝ)} {x y : ℝ × ℝ}
    (h : (rayCausality e he).le U x y) (hne : x ≠ y) : x.1 < y.1 := by
  obtain ⟨k, hk, hxy⟩ := rayCausality_sub_mem h
  have hk' : 0 < k := hk.lt_of_ne fun h0 => hne (by rw [← h0, zero_smul, sub_eq_zero] at hxy; exact hxy.symm)
  have := congrArg Prod.fst hxy
  simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at this
  nlinarith [mul_pos hk' h1]

/-- **Time increases strictly along `𝒞₁`**, on every open set. -/
theorem rayOne_fst_lt {U : Opens (ℝ × ℝ)} {x y : ℝ × ℝ} (h : rayOne.le U x y) (hne : x ≠ y) : x.1 < y.1 :=
  rayCausality_fst_lt one_pos h hne

/-- **Time increases strictly along `𝒞₂`**, on every open set. -/
theorem rayTwo_fst_lt {U : Opens (ℝ × ℝ)} {x y : ℝ × ℝ} (h : rayTwo.le U x y) (hne : x ≠ y) : x.1 < y.1 :=
  rayCausality_fst_lt one_pos h hne

/-- **Both causalities dominate `du = 0`.** -/
theorem rayOne_rayTwo_dominate : rayOne.DominatesEquation (constEquation (ℝ × ℝ) ℝ) ∧
    rayTwo.DominatesEquation (constEquation (ℝ × ℝ) ℝ) :=
  ⟨rayCausality_dominates_const ℝ _, rayCausality_dominates_const ℝ _⟩

/-- **A causality which is slower than both has `x ≤_U y` only if `x = y`.** -/
theorem eq_of_le_of_slower {C : Causality (ℝ × ℝ)} (h1 : C.LeNested rayOne) (h2 : C.LeNested rayTwo) {U : Opens (ℝ × ℝ)}
    {x y : ℝ × ℝ} (h : C.le U x y) : x = y := by
  obtain ⟨k, -, hk⟩ := rayCausality_sub_mem (h1 h)
  obtain ⟨l, -, hl⟩ := rayCausality_sub_mem (h2 h)
  have e1 := congrArg Prod.fst hk
  have e2 := congrArg Prod.snd hk
  have e3 := congrArg Prod.fst hl
  have e4 := congrArg Prod.snd hl
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero] at e1 e2 e3 e4
  exact Prod.ext (by linarith) (by linarith)

/-- **It does not dominate `du = 0`, at any solution**: `u` is not even determined by the past. -/
theorem not_determinedByPast_of_slower {C : Causality (ℝ × ℝ)} (h1 : C.LeNested rayOne) (h2 : C.LeNested rayTwo)
    {u : ℝ × ℝ → ℝ} (hu : (constEquation (ℝ × ℝ) ℝ).IsSolution u) : ¬ C.DeterminedByPast (constEquation (ℝ × ℝ) ℝ) u :=
  not_determinedByPast_of_eventuallyEq (v := fun z => u z + 1) (p := 0) (hu.comp (· + 1))
    (fun _ hy hne => absurd (eq_of_le_of_slower h1 h2 hy) hne) fun h => by simpa using h.self_of_nhds

theorem not_dominates_of_slower {C : Causality (ℝ × ℝ)} (h1 : C.LeNested rayOne) (h2 : C.LeNested rayTwo)
    {u : ℝ × ℝ → ℝ} (hu : (constEquation (ℝ × ℝ) ℝ).IsSolution u) : ¬ C.Dominates (constEquation (ℝ × ℝ) ℝ) u :=
  fun h => not_determinedByPast_of_slower h1 h2 hu h.1

/-- **There is no slowest dominating causality at `u`**, for any solution `u` of `du = 0`; not even one which is slower than the
dominating ones which are causally arc-connected and along which the time increases strictly. -/
theorem not_exists_slowest_dominates {u : ℝ × ℝ → ℝ} (hu : (constEquation (ℝ × ℝ) ℝ).IsSolution u) :
    ¬ ∃ C : Causality (ℝ × ℝ), C.Dominates (constEquation (ℝ × ℝ) ℝ) u ∧ ∀ D : Causality (ℝ × ℝ),
      D.Dominates (constEquation (ℝ × ℝ) ℝ) u → D.CausallyArcConnected → (∀ U x y, D.le U x y → x ≠ y → x.1 < y.1) →
        C.LeNested D := by
  rintro ⟨C, hC, hmin⟩
  exact not_dominates_of_slower
    (hmin _ (rayOne_rayTwo_dominate.1 u hu) rayCausality_causallyArcConnected fun _ _ _ => rayOne_fst_lt)
    (hmin _ (rayOne_rayTwo_dominate.2 u hu) rayCausality_causallyArcConnected fun _ _ _ => rayTwo_fst_lt) hu hC

/-- **`ex:no-slowest`, with the direction of time fixed**: no causality which dominates the equation `du = 0` on `ℝ²` is slower than all
those which dominate it, are causally arc-connected, and along which the time increases strictly. -/
theorem not_exists_slowest_dominatesEquation_of_fst_lt :
    ¬ ∃ C : Causality (ℝ × ℝ), C.DominatesEquation (constEquation (ℝ × ℝ) ℝ) ∧ ∀ D : Causality (ℝ × ℝ),
      D.DominatesEquation (constEquation (ℝ × ℝ) ℝ) → D.CausallyArcConnected → (∀ U x y, D.le U x y → x ≠ y → x.1 < y.1) →
        C.LeNested D := by
  rintro ⟨C, hC, hmin⟩
  have h0 : (constEquation (ℝ × ℝ) ℝ).IsSolution fun _ => 0 := IsLocallyConstant.const 0
  exact not_dominates_of_slower
    (hmin _ rayOne_rayTwo_dominate.1 rayCausality_causallyArcConnected fun _ _ _ => rayOne_fst_lt)
    (hmin _ rayOne_rayTwo_dominate.2 rayCausality_causallyArcConnected fun _ _ _ => rayTwo_fst_lt) h0 (hC _ h0)

/-- With no condition on the direction of time, time reversal is enough: an instance of `not_exists_slowest_of_isCausal`. -/
theorem not_exists_slowest_dominates' {u : ℝ × ℝ → ℝ} (hu : (constEquation (ℝ × ℝ) ℝ).IsSolution u) :
    ¬ ∃ C : Causality (ℝ × ℝ), C.Dominates (constEquation (ℝ × ℝ) ℝ) u ∧
      ∀ D : Causality (ℝ × ℝ), D.Dominates (constEquation (ℝ × ℝ) ℝ) u → C.LeNested D :=
  not_exists_slowest_of_isCausal (v := fun z => u z + 1) (p := 0) (hu.comp (· + 1)) (fun h => by simpa using h.self_of_nhds)
    (rayOne_rayTwo_dominate.1 u hu) fun x y hxy hyx => by
      by_contra hne
      exact lt_asymm (rayOne_fst_lt hxy hne) (rayOne_fst_lt hyx (Ne.symm hne))

/-- An instance of `not_exists_slowest_dominatesEquation_of_isCausal`: all its hypotheses hold for `du = 0` and `𝒞₁`. -/
example : ¬ ∃ C : Causality (ℝ × ℝ), C.DominatesEquation (constEquation (ℝ × ℝ) ℝ) ∧
    ∀ D : Causality (ℝ × ℝ), D.DominatesEquation (constEquation (ℝ × ℝ) ℝ) → C.LeNested D :=
  not_exists_slowest_dominatesEquation_of_isCausal (u := fun _ => 0) (v := fun _ => 1) (p := 0) (IsLocallyConstant.const 0)
    (IsLocallyConstant.const 1) (fun h => one_ne_zero h.self_of_nhds) rayOne_rayTwo_dominate.1 fun x y hxy hyx => by
      by_contra hne
      exact lt_asymm (rayOne_fst_lt hxy hne) (rayOne_fst_lt hyx (Ne.symm hne))

/-- **`ex:no-slowest`: the equation `du = 0` on `ℝ²` has no slowest dominating causality.** -/
theorem not_exists_slowest_dominatesEquation :
    ¬ ∃ C : Causality (ℝ × ℝ), C.DominatesEquation (constEquation (ℝ × ℝ) ℝ) ∧
      ∀ D : Causality (ℝ × ℝ), D.DominatesEquation (constEquation (ℝ × ℝ) ℝ) → C.LeNested D :=
  fun ⟨C, hC, hmin⟩ => not_exists_slowest_dominatesEquation_of_fst_lt ⟨C, hC, fun D hD _ _ => hmin D hD⟩

end Constant

/-! ### `du = 0` on a line has a slowest one, among those along which the time increases -/

section Line

/-- On `ℝ`, a relation `x ≤_U y`, `x ≤ y`, of a causally arc-connected causality passes through each point between. -/
theorem le_of_mem_Icc_of_arc {D : Causality ℝ} (hD : D.CausallyArcConnected) {U : Opens ℝ} {x y z : ℝ} (h : D.le U x y)
    (hz : z ∈ Icc x y) : D.le U x z ∧ D.le U z y := by
  obtain ⟨c, hc, rfl, rfl⟩ := (hD U le_top x y).1.1 h
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one (CurveOn.continuousOn D.isRelFamily_le hc) hz
  exact ⟨hc.le_of_le le_rfl hs.1 hs.2, hc.le_of_le hs.1 hs.2 le_rfl⟩

/-- **On `ℝ`, a causally arc-connected causality along which the time increases, and which dominates `du = 0` at one solution, is faster
than the causality of the direction `1`.** -/
theorem rayLine_leNested {D : Causality ℝ} (hD : D.CausallyArcConnected) (ht : ∀ U x y, D.le U x y → x ≠ y → x < y) {u : ℝ → ℝ}
    (hu : (constEquation ℝ ℝ).IsSolution u) (hdom : D.Dominates (constEquation ℝ ℝ) u) :
    (rayCausality (1 : ℝ) one_ne_zero).LeNested D := by
  have hv : (constEquation ℝ ℝ).IsSolution fun z => u z + 1 := hu.comp (· + 1)
  have hne : ∀ p, ¬ (fun z => u z + 1) =ᶠ[𝓝 p] u := fun p h => by simpa using h.self_of_nhds
  -- each point has another one before it, and another one after it
  have hP : ∀ (U : Opens ℝ) (p : ℝ), p ∈ U → ∃ y < p, D.le U y p := fun U p hp =>
    let ⟨y, h, hy⟩ := hdom.1.exists_le hv (hne p) hp
    ⟨y, ht _ _ _ h hy, h⟩
  have hF : ∀ (U : Opens ℝ) (p : ℝ), p ∈ U → ∃ y > p, D.le U p y := fun U p hp =>
    let ⟨y, h, hy⟩ := DeterminedByPast.exists_le (C := D.dual) hdom.2 hv (hne p) hp
    ⟨y, ht _ _ _ h hy.symm, h⟩
  intro U y p h
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  have hsub : Icc (γ a) (γ b) ⊆ U := fun z hz => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hγ.le hγ.continuousOn hz
    exact hγ.mem s hs
  have hab : γ a ≤ γ b := by
    obtain ⟨k, hk, h⟩ := rayCausality_sub_mem (he := one_ne_zero (α := ℝ)) (U := U) ⟨γ, a, b, hγ, rfl, rfl⟩
    rw [smul_eq_mul, mul_one] at h; linarith
  generalize γ a = y at hsub hab
  generalize γ b = p at hsub hab
  -- the first point of `[y, p]` which is before `p`
  set A : Set ℝ := {z | z ∈ Icc y p ∧ D.le U z p} with hA
  have hpA : p ∈ A := ⟨⟨hab, le_rfl⟩, D.le_refl (hsub ⟨hab, le_rfl⟩)⟩
  have hbdd : BddBelow A := ⟨y, fun z hz => hz.1.1⟩
  set m := sInf A with hm
  have hmI : m ∈ Icc y p := ⟨le_csInf ⟨p, hpA⟩ fun z hz => hz.1.1, csInf_le hbdd hpA⟩
  have hmA : m ∈ A := by
    obtain ⟨w, hw, hmw⟩ := hF U m (hsub hmI)
    obtain ⟨z, hz, hzw⟩ := exists_lt_of_csInf_lt ⟨p, hpA⟩ hw
    exact ⟨hmI, D.le_trans (le_of_mem_Icc_of_arc hD hmw ⟨csInf_le hbdd hz, hzw.le⟩).1 hz.2⟩
  obtain ⟨w, hw, hwm⟩ := hP U m (hsub hmI)
  have h1 : max y w ∈ A := ⟨⟨le_max_left _ _, max_le hab (hw.le.trans hmI.2)⟩,
    D.le_trans (le_of_mem_Icc_of_arc hD hwm ⟨le_max_right _ _, max_le hmI.1 hw.le⟩).2 hmA.2⟩
  have h2 : m ≤ max y w := csInf_le hbdd h1
  have h3 : m ≤ y := (le_max_iff.1 h2).resolve_right (not_le.2 hw)
  rw [le_antisymm hmI.1 h3]
  exact hmA.2

/-- **An instance with a slowest one**: `du = 0` on `ℝ`, among the causally arc-connected causalities along which the time increases. So the
dominating ones, among these, are those which are faster than the one of the direction `1`. -/
theorem rayLine_dominates_iff {D : Causality ℝ} (hD : D.CausallyArcConnected) (ht : ∀ U x y, D.le U x y → x ≠ y → x < y) :
    D.Dominates (constEquation ℝ ℝ) (fun _ => 0) ↔ (rayCausality (1 : ℝ) one_ne_zero).LeNested D := by
  have h0 : (constEquation ℝ ℝ).IsSolution fun _ => 0 := IsLocallyConstant.const 0
  exact dominates_iff_leNested_of_slowest (P := fun D => D.CausallyArcConnected ∧ ∀ U x y, D.le U x y → x ≠ y → x < y)
    (rayCausality_dominates_const ℝ _ _ h0) (fun D hD hdom => rayLine_leNested hD.1 hD.2 h0 hdom) ⟨hD, ht⟩

/-- The causality of the direction `1` on `ℝ` is in this class. -/
theorem rayLine_mem : (rayCausality (1 : ℝ) one_ne_zero).CausallyArcConnected ∧
    ∀ U x y, (rayCausality (1 : ℝ) one_ne_zero).le U x y → x ≠ y → x < y := by
  refine ⟨rayCausality_causallyArcConnected, fun U x y h hne => ?_⟩
  obtain ⟨k, hk, h⟩ := rayCausality_sub_mem h
  rw [smul_eq_mul, mul_one] at h
  exact lt_of_le_of_ne (by linarith) hne

end Line

/-! ### `ex:holomorphic` -/

section Holomorphic

/-- **The equation of the holomorphic functions** on `ℂ = ℝ²`, with `t` the real part. -/
noncomputable def holomorphicEquation : Equation ℂ ℂ :=
  localEquation (fun f p => DifferentiableAt ℂ f p) fun _ _ _ h hf => hf.congr_of_eventuallyEq h.symm

/-- On an open set, two solutions which are equal near a point of a connected `U` are equal. -/
theorem holomorphicEquation_eq {U : Opens ℂ} (hU : IsPreconnected (U : Set ℂ)) {v w : U → ℂ}
    (hv : v ∈ holomorphicEquation.Sol U) (hw : w ∈ holomorphicEquation.Sol U) {y : ℂ} (hy : y ∈ U)
    (h : ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, v ⟨z, hz⟩ = w ⟨z, hz⟩) : v = w := by
  have ha : ∀ {f : U → ℂ}, f ∈ holomorphicEquation.Sol U → AnalyticOnNhd ℂ (zeroExt U f) U := fun hf =>
    DifferentiableOn.analyticOnNhd (fun p hp => (hf p hp).differentiableWithinAt) U.isOpen
  have h1 := (ha hv).eqOn_of_preconnected_of_eventuallyEq (ha hw) hU hy (by
    filter_upwards [h, U.isOpen.mem_nhds hy] with z hz hzU
    rw [zeroExt_of_mem hzU, zeroExt_of_mem hzU]; exact hz hzU)
  funext z
  have h2 := h1 z.2
  rwa [zeroExt_of_mem z.2, zeroExt_of_mem z.2] at h2

/-- **`ex:holomorphic`: the causality `𝒞₁`, along the real axis, dominates the equation**; so does each direction. -/
theorem rayCausality_dominates_holomorphic {e : ℂ} (he : e ≠ 0) :
    (rayCausality e he).DominatesEquation holomorphicEquation :=
  rayCausality_dominatesEquation (fun p r _ _ hv _ hw _ hy h =>
    holomorphicEquation_eq (U := ⟨ball p r, isOpen_ball⟩) (convex_ball p r).isPreconnected hv hw hy h) he

/-- **`ex:holomorphic`, the question**: a function of class `C^∞` on `{t = 0}` which is not the restriction of a solution, even of one
which is defined only near this line. -/
theorem exists_smooth_not_restrict_holomorphic : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    ∀ (U : Opens ℂ) (hU : ∀ x : ℝ, (x * Complex.I : ℂ) ∈ U) (v : U → ℂ), v ∈ holomorphicEquation.Sol U →
      ¬ ∀ x : ℝ, v ⟨x * Complex.I, hU x⟩ = φ x := by
  refine ⟨expNegInvGlue, expNegInvGlue.contDiff, fun U hU v hv h => ?_⟩
  have ha : AnalyticOnNhd ℂ (zeroExt U v) U :=
    DifferentiableOn.analyticOnNhd (fun p hp => (hv p hp).differentiableWithinAt) U.isOpen
  have h1 : AnalyticOnNhd ℝ (fun x : ℝ => zeroExt U v (x * Complex.I)) univ := fun x _ => by
    have h2 : AnalyticAt ℝ (fun x : ℝ => (x * Complex.I : ℂ)) x :=
      (Complex.ofRealCLM.analyticAt x).mul analyticAt_const
    exact AnalyticAt.fun_comp (f := fun x : ℝ => (x * Complex.I : ℂ)) ((ha _ (hU x)).restrictScalars (𝕜 := ℝ)) h2
  have h3 := h1.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_univ
    (mem_univ (-1)) (by
      filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
      rw [zeroExt_of_mem (hU x), h, expNegInvGlue.zero_of_nonpos (le_of_lt hx), Complex.ofReal_zero]) (mem_univ 1)
  simp only at h3
  rw [zeroExt_of_mem (hU 1), h] at h3
  exact (expNegInvGlue.pos_of_pos one_pos).ne' (Complex.ofReal_eq_zero.1 h3)

end Holomorphic

/-! ### `ex:heat-dominated`: the solution of Tychonoff -/

namespace Tychonoff

/-- The coefficients of a series `∑ H m (t) x ^ m / m!` which satisfies `∂ₜ = ∂ₓ²`: the derivative of `H m` is `H (m + 2)`, and
`H m` is, uniformly in `t`, smaller than `m! ε ^ m` for every `ε > 0`. -/
structure IsHeatChain (H : ℕ → ℝ → ℝ) : Prop where
  hasDerivAt : ∀ m t, HasDerivAt (H m) (H (m + 2) t) t
  bound : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ m t, |H m t| ≤ K * (m.factorial * ε ^ m)

/-- The series. -/
noncomputable def series (H : ℕ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∑' m, H m p.1 * (p.2 ^ m / m.factorial)

variable {H : ℕ → ℝ → ℝ}

theorem IsHeatChain.shift (h : IsHeatChain H) : IsHeatChain fun m => H (m + 1) where
  hasDerivAt m t := h.hasDerivAt (m + 1) t
  bound ε hε := by
    obtain ⟨K, hK, hb⟩ := h.bound (ε / 2) (by positivity)
    refine ⟨K * (ε / 2), by positivity, fun m t => (hb (m + 1) t).trans ?_⟩
    have h1 : ((m : ℝ) + 1) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have h2 : ((m + 1).factorial : ℝ) * (ε / 2) ^ (m + 1) = (((m : ℝ) + 1) / 2 ^ m) * ((ε / 2) * (m.factorial * ε ^ m)) := by
      rw [Nat.factorial_succ, div_pow, pow_succ, pow_succ]; push_cast; field_simp
    rw [h2, mul_assoc K]
    refine mul_le_mul_of_nonneg_left ?_ hK
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 h1)

theorem IsHeatChain.summable (h : IsHeatChain H) (p : ℝ × ℝ) : Summable fun m => H m p.1 * (p.2 ^ m / m.factorial) := by
  obtain ⟨K, hK, hb⟩ := h.bound (1 / (2 * (|p.2| + 1))) (by positivity)
  refine Summable.of_norm_bounded (summable_geometric_two.mul_left K) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_right (hb m p.1) (by positivity)).trans ?_
  have h1 : (|p.2| / (|p.2| + 1)) ^ m ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h2 : K * (m.factorial * (1 / (2 * (|p.2| + 1))) ^ m) * (|p.2| ^ m / m.factorial) =
      K * (1 / 2) ^ m * (|p.2| / (|p.2| + 1)) ^ m := by
    simp only [div_pow, mul_pow, one_pow]; field_simp
  rw [h2]
  exact mul_le_of_le_one_right (by positivity) h1

/-- **The derivative of the series**: `∂ₜ` shifts the coefficients by two, and `∂ₓ` by one. -/
theorem IsHeatChain.hasFDerivAt (h : IsHeatChain H) (p : ℝ × ℝ) : HasFDerivAt (series H)
    (series (fun m => H (m + 2)) p • ContinuousLinearMap.fst ℝ ℝ ℝ + series (fun m => H (m + 1)) p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  set R : ℝ := |p.2| + 1 with hR
  have hR1 : 1 ≤ R := by rw [hR]; linarith [abs_nonneg p.2]
  have hR0 : 0 < R := by linarith
  set s : Set (ℝ × ℝ) := {q | |q.2| < R} with hs
  have hso : IsOpen s := isOpen_lt (by fun_prop) continuous_const
  have hsc : Convex ℝ s := by
    have : s = Prod.snd ⁻¹' ball (0 : ℝ) R := by ext q; simp [hs]
    rw [this]; exact (convex_ball 0 R).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hps : p ∈ s := by show |p.2| < R; rw [hR]; linarith
  set f' : ℕ → ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun m q =>
    (H (m + 2) q.1 * (q.2 ^ m / m.factorial)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (H m q.1 * (m * q.2 ^ (m - 1) / m.factorial)) • ContinuousLinearMap.snd ℝ ℝ ℝ with hf'
  obtain ⟨K, hK, hb⟩ := h.bound (1 / (4 * R)) (by positivity)
  obtain ⟨K', hK', hb'⟩ := h.shift.shift.bound (1 / (4 * R)) (by positivity)
  -- the terms
  have key : ∀ (m : ℕ) (a x : ℝ), 0 ≤ a → |x| ≤ R ^ m → a * (m.factorial * (1 / (4 * R)) ^ m) * (|x| / m.factorial) ≤ a * (1 / 4) ^ m := by
    intro m a x ha hx
    have h1 : a * (m.factorial * (1 / (4 * R)) ^ m) * (|x| / m.factorial) = a * (1 / 4) ^ m * (|x| / R ^ m) := by
      simp only [div_pow, mul_pow, one_pow]; field_simp
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 hx)
  have hquarter : ∀ m : ℕ, (m : ℝ) * (1 / 4) ^ m ≤ (1 / 2) ^ m := fun m => by
    have h1 : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    calc (m : ℝ) * (1 / 4) ^ m ≤ 2 ^ m * (1 / 4) ^ m := by gcongr
      _ = (1 / 2) ^ m := by rw [← mul_pow]; norm_num
  have hbound : ∀ m q, q ∈ s → ‖f' m q‖ ≤ (K' + K) * (1 / 2) ^ m := by
    intro m q hq
    have hq : |q.2| ≤ R := le_of_lt hq
    have t1 : ‖H (m + 2) q.1 * (q.2 ^ m / m.factorial)‖ ≤ K' * (1 / 2) ^ m := by
      rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast]
      refine (mul_le_mul_of_nonneg_right (hb' m q.1) (by positivity)).trans ((key m K' _ hK' ?_).trans ?_)
      · rw [abs_pow]; gcongr
      · gcongr; norm_num
    have t2 : ‖H m q.1 * (m * q.2 ^ (m - 1) / m.factorial)‖ ≤ K * (1 / 2) ^ m := by
      rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_mul, Nat.abs_cast]
      refine (mul_le_mul_of_nonneg_right (hb m q.1) (by positivity)).trans ?_
      have h1 : |q.2 ^ (m - 1)| ≤ R ^ m := by
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hq _).trans (pow_le_pow_right₀ hR1 (Nat.sub_le _ _))
      calc K * (m.factorial * (1 / (4 * R)) ^ m) * (m * |q.2 ^ (m - 1)| / m.factorial)
          = m * (K * (m.factorial * (1 / (4 * R)) ^ m) * (|q.2 ^ (m - 1)| / m.factorial)) := by ring
        _ ≤ m * (K * (1 / 4) ^ m) := mul_le_mul_of_nonneg_left (key m K _ hK h1) (Nat.cast_nonneg _)
        _ = K * (m * (1 / 4) ^ m) := by ring
        _ ≤ K * (1 / 2) ^ m := mul_le_mul_of_nonneg_left (hquarter m) hK
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, add_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans t1)
      ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans t2)
  have hd : ∀ m q, q ∈ s → HasFDerivAt (fun q : ℝ × ℝ => H m q.1 * (q.2 ^ m / m.factorial)) (f' m q) q := by
    intro m q _
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => H m q.1) (H (m + 2) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      (h.hasDerivAt m q.1).comp_hasFDerivAt q hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ m / m.factorial)
        ((m * q.2 ^ (m - 1) / m.factorial) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      ((hasDerivAt_pow m q.2).div_const _).comp_hasFDerivAt q hasFDerivAt_snd
    refine (h1.mul h2).congr_fderiv ?_
    simp only [hf', smul_smul]
    rw [add_comm, mul_comm (q.2 ^ m / _)]
  have hsum := hasFDerivAt_tsum_of_isPreconnected (summable_geometric_two.mul_left (K' + K)) hso hsc.isPreconnected hd hbound
    hps (h.summable p) hps
  refine hsum.congr_fderiv ?_
  -- the sum of the derivatives
  have s1 : HasSum (fun m => H (m + 2) p.1 * (p.2 ^ m / m.factorial)) (series (fun m => H (m + 2)) p) :=
    (h.shift.shift.summable p).hasSum
  have s2 : HasSum (fun m : ℕ => H m p.1 * (m * p.2 ^ (m - 1) / m.factorial)) (series (fun m => H (m + 1)) p) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_div, mul_zero, sub_zero]
    refine (h.shift.summable p).hasSum.congr_fun fun m => ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; field_simp
  exact ((s1.smul_const _).add (s2.smul_const _)).tsum_eq

theorem IsHeatChain.contDiff (h : IsHeatChain H) : ContDiff ℝ ∞ (series H) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing H with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => (h.hasFDerivAt p).continuousAt)
  | succ n ih =>
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, ?_, h.hasFDerivAt⟩
    exact ((ih h.shift.shift).smul contDiff_const).add ((ih h.shift).smul contDiff_const)

theorem IsHeatChain.hasDerivAt_fst (h : IsHeatChain H) (t x : ℝ) :
    HasDerivAt (fun s => series H (s, x)) (series (fun m => H (m + 2)) (t, x)) t := by
  have h1 := (h.hasFDerivAt (t, x)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  simpa [Function.comp_def] using h1

theorem IsHeatChain.hasDerivAt_snd (h : IsHeatChain H) (t x : ℝ) :
    HasDerivAt (fun y => series H (t, y)) (series (fun m => H (m + 1)) (t, x)) x := by
  have h1 := (h.hasFDerivAt (t, x)).comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  simpa [Function.comp_def] using h1

theorem series_zero (H : ℕ → ℝ → ℝ) (t : ℝ) : series H (t, 0) = H 0 t := by
  refine (tsum_eq_single 0 fun m hm => ?_).trans (by simp)
  simp [hm]

/-! #### The derivatives of `exp (-1/t²)` -/

/-- `exp (-1/z²)`, on `ℂ`. -/
noncomputable def cg (z : ℂ) : ℂ := Complex.exp (-(z ^ 2)⁻¹)

theorem analyticAt_cg {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ cg z :=
  ((analyticAt_id.pow 2).inv (pow_ne_zero 2 hz)).neg.cexp

/-- On the circle of centre `t > 0` and radius `t/4`, `|exp (-1/z²)| ≤ exp (-1/(5 t²))`. -/
theorem norm_cg_le {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ sphere (t : ℂ) (t / 4)) : ‖cg z‖ ≤ Real.exp (-(1 / (5 * t ^ 2))) := by
  have h1 : (z.re - t) ^ 2 + z.im ^ 2 = (t / 4) ^ 2 := by
    rw [mem_sphere_iff_norm] at hz
    rw [← hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [cg, Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, Complex.inv_re, neg_le_neg_iff]
  have e1 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [pow_two]
  have e2 : Complex.normSq (z ^ 2) = (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    rw [map_pow, Complex.normSq_apply]; ring
  rw [e1, e2]
  have ha : 3 / 4 * t ≤ z.re := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - t + t / 4)]
  have ha' : z.re ≤ 5 / 4 * t := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - t - t / 4)]
  have hb : z.im ^ 2 ≤ t ^ 2 / 16 := by nlinarith [sq_nonneg (z.re - t)]
  have h2 : z.re ^ 2 + z.im ^ 2 ≤ 25 / 16 * t ^ 2 := by nlinarith
  have h3 : t ^ 2 / 2 ≤ z.re ^ 2 - z.im ^ 2 := by nlinarith
  have h4 : 0 < z.re ^ 2 + z.im ^ 2 := by nlinarith [sq_nonneg z.im, sq_pos_of_pos ht]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : (z.re ^ 2 + z.im ^ 2) ^ 2 ≤ (25 / 16 * t ^ 2) ^ 2 := pow_le_pow_left₀ h4.le h2 2
  nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg t), sq_nonneg (t ^ 2)]

/-- **Cauchy's estimate.** -/
theorem norm_iteratedDeriv_cg_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ‖iteratedDeriv n cg t‖ ≤ n.factorial * Real.exp (-(1 / (5 * t ^ 2))) / (t / 4) ^ n := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) ?_ fun z hz => norm_cg_le ht hz
  refine DifferentiableOn.diffContOnCl fun z hz => ?_
  refine (analyticAt_cg fun h0 => ?_).differentiableAt.differentiableWithinAt
  have h1 := closure_ball_subset_closedBall hz
  rw [h0, mem_closedBall, dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h1
  linarith

/-- The `n`-th derivative of the function which is `exp (-1/t²)` for `t > 0` and `0` for `t ≤ 0`. -/
noncomputable def coef (n : ℕ) (t : ℝ) : ℝ := if 0 < t then (iteratedDeriv n cg t).re else 0

theorem coef_of_nonpos (n : ℕ) {t : ℝ} (ht : t ≤ 0) : coef n t = 0 := if_neg (not_lt.2 ht)

theorem coef_zero {t : ℝ} (ht : 0 < t) : coef 0 t = Real.exp (-1 / t ^ 2) := by
  rw [coef, if_pos ht, iteratedDeriv_zero, cg, show (-((t : ℂ) ^ 2)⁻¹) = ((-1 / t ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re]

/-- For every `c > 0`, `t⁻ⁿ exp (-1/(5t²)) ≤ exp (5c²/4) n! / cⁿ`. -/
theorem exp_bound {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (n : ℕ) :
    Real.exp (-(1 / (5 * t ^ 2))) / t ^ n ≤ Real.exp (5 * c ^ 2 / 4) * (n.factorial / c ^ n) := by
  have h1 := Real.pow_div_factorial_le_exp (c / t) (by positivity) n
  have h2 : c / t - 1 / (5 * t ^ 2) ≤ 5 * c ^ 2 / 4 := by
    have : 5 * c ^ 2 / 4 - (c / t - 1 / (5 * t ^ 2)) = (5 * c / 2 - 1 / t) ^ 2 / 5 := by field_simp; ring
    have := sq_nonneg (5 * c / 2 - 1 / t)
    linarith
  have h3 : Real.exp (-(1 / (5 * t ^ 2))) * Real.exp (c / t) ≤ Real.exp (5 * c ^ 2 / 4) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-(1 / (5 * t ^ 2))) / t ^ n =
      Real.exp (-(1 / (5 * t ^ 2))) * ((c / t) ^ n / n.factorial) * (n.factorial / c ^ n) := by
    rw [div_pow]; field_simp
  rw [h4]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ h3) (by positivity)
  gcongr

theorem abs_coef_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    |coef n t| ≤ n.factorial * 4 ^ n * (Real.exp (-(1 / (5 * t ^ 2))) / t ^ n) := by
  rw [coef, if_pos ht]
  refine (Complex.abs_re_le_norm _).trans ((norm_iteratedDeriv_cg_le ht n).trans_eq ?_)
  rw [div_pow]; field_simp

theorem coef_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n t, |coef n t| ≤ K * (n.factorial * n.factorial * ε ^ n) := by
  refine ⟨Real.exp (5 * (4 / ε) ^ 2 / 4), (Real.exp_pos _).le, fun n t => ?_⟩
  rcases le_or_gt t 0 with ht | ht
  · rw [coef_of_nonpos n ht, abs_zero]; positivity
  · refine (abs_coef_le ht n).trans ((mul_le_mul_of_nonneg_left (exp_bound ht (show 0 < 4 / ε by positivity) n)
      (by positivity)).trans_eq ?_)
    rw [div_pow]; field_simp; rw [← mul_pow, div_mul_cancel₀ _ hε.ne']

theorem hasDerivAt_coef (n : ℕ) (t : ℝ) : HasDerivAt (coef n) (coef (n + 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [coef_of_nonpos _ ht.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using coef_of_nonpos n (le_of_lt hs)
  · -- `coef n = O(t²)`
    rw [coef_of_nonpos _ le_rfl]
    set K : ℝ := n.factorial * 4 ^ n * (Real.exp (5 * 1 ^ 2 / 4) * ((n + 2).factorial / 1 ^ (n + 2))) with hK
    have h1 : ∀ s : ℝ, |coef n s| ≤ K * s ^ 2 := fun s => by
      rcases le_or_gt s 0 with hs | hs
      · rw [coef_of_nonpos n hs, abs_zero]; positivity
      · have h2 := exp_bound hs one_pos (n + 2)
        refine (abs_coef_le hs n).trans ?_
        have h3 : Real.exp (-(1 / (5 * s ^ 2))) / s ^ n = Real.exp (-(1 / (5 * s ^ 2))) / s ^ (n + 2) * s ^ 2 := by
          rw [pow_add]; field_simp
        rw [h3, hK, ← mul_assoc]
        gcongr
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, coef_of_nonpos n le_rfl, smul_zero, sub_zero]
    refine (Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun s => ?_) : coef n =O[𝓝 0] fun s : ℝ => s ^ 2).trans_isLittleO ?_
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]; exact h1 s
    · simpa using (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (show 1 < 2 by norm_num))
  · have h1 : HasDerivAt (iteratedDeriv n cg) (iteratedDeriv (n + 1) cg t) (t : ℂ) := by
      rw [iteratedDeriv_succ]
      have := (analyticAt_cg (z := t) (by exact_mod_cast ht.ne')).iterated_deriv n
      rw [← iteratedDeriv_eq_iterate] at this
      exact this.differentiableAt.hasDerivAt
    have h2 : coef (n + 1) t = (iteratedDeriv (n + 1) cg t).re := if_pos ht
    rw [h2]
    refine h1.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using if_pos hs

/-- The coefficients of the series of Tychonoff: `coef k` for `m = 2 k`, and `0` for `m` odd. -/
noncomputable def chain (m : ℕ) (t : ℝ) : ℝ := if Even m then coef (m / 2) t else 0

theorem isHeatChain_chain : IsHeatChain chain where
  hasDerivAt m t := by
    by_cases hm : Even m
    · have h1 : chain m = coef (m / 2) := by funext s; exact if_pos hm
      have h2 : chain (m + 2) t = coef (m / 2 + 1) t := by
        rw [chain, if_pos (hm.add even_two), Nat.add_div_right _ (by norm_num)]
      rw [h1, h2]; exact hasDerivAt_coef _ t
    · have h1 : chain m = fun _ => 0 := by funext s; exact if_neg hm
      have h2 : chain (m + 2) t = 0 := if_neg fun h => hm ((Nat.even_add.1 h).2 even_two)
      rw [h1, h2]; exact hasDerivAt_const t 0
  bound ε hε := by
    obtain ⟨K, hK, hb⟩ := coef_bound (ε := ε ^ 2) (by positivity)
    refine ⟨K, hK, fun m t => ?_⟩
    by_cases hm : Even m
    · obtain ⟨k, rfl⟩ := hm
      have h1 : chain (k + k) t = coef k t := by rw [chain, if_pos ⟨k, rfl⟩, ← two_mul, Nat.mul_div_cancel_left _ two_pos]
      rw [h1]
      refine (hb k t).trans (mul_le_mul_of_nonneg_left ?_ hK)
      have h2 : ((k.factorial * k.factorial : ℕ) : ℝ) ≤ ((k + k).factorial : ℕ) :=
        Nat.cast_le.2 (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add k k))
      rw [← pow_mul, two_mul]
      push_cast at h2
      gcongr
    · rw [chain, if_neg hm, abs_zero]; positivity

end Tychonoff

/-- **The solution of Tychonoff**: a function `h` of class `C^∞` on `ℝ²`, with `∂ₜh = ∂ₓ²h`, `h = 0` for `t ≤ 0`, and
`h(t, 0) = exp (-1/t²)` for `t > 0`. -/
theorem exists_tychonoff : ∃ h : ℝ × ℝ → ℝ, ContDiff ℝ ∞ h ∧
    (∀ t x, deriv (fun s => h (s, x)) t = deriv (fun y => deriv (fun z => h (t, z)) y) x) ∧
    (∀ t x, t ≤ 0 → h (t, x) = 0) ∧ ∀ t, 0 < t → h (t, 0) = Real.exp (-1 / t ^ 2) := by
  have h := Tychonoff.isHeatChain_chain
  refine ⟨Tychonoff.series Tychonoff.chain, h.contDiff, fun t x => ?_, fun t x ht => ?_, fun t ht => ?_⟩
  · rw [(h.hasDerivAt_fst t x).deriv]
    simp only [fun y => (h.hasDerivAt_snd t y).deriv]
    exact (h.shift.hasDerivAt_snd t x).deriv.symm
  · refine (tsum_congr fun m => ?_).trans tsum_zero
    have : Tychonoff.chain m t = 0 := by
      unfold Tychonoff.chain
      split_ifs
      · exact Tychonoff.coef_of_nonpos _ ht
      · rfl
    rw [show ((t, x) : ℝ × ℝ).1 = t from rfl, this, zero_mul]
  · rw [Tychonoff.series_zero]
    exact Tychonoff.coef_zero ht

/-! ### `ex:heat-dominated`: no causality along which time increases dominates the equation of heat -/

section Heat

/-- `f` is of class `C^∞` near `p`, and `∂ₜf = ∂ₓ²f` at `p`. -/
def HeatAt (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  ContDiffAt ℝ ∞ f p ∧ deriv (fun s => f (s, p.2)) p.1 = deriv (fun y => deriv (fun z => f (p.1, z)) y) p.2

theorem HeatAt.congr (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (h : f =ᶠ[𝓝 p] g) (hf : HeatAt f p) : HeatAt g p := by
  have h1 : (fun s => f (s, p.2)) =ᶠ[𝓝 p.1] fun s => g (s, p.2) :=
    (by fun_prop : Continuous fun s : ℝ => (s, p.2)).continuousAt.eventually h
  have h2 : (fun z => f (p.1, z)) =ᶠ[𝓝 p.2] fun z => g (p.1, z) :=
    (by fun_prop : Continuous fun z : ℝ => (p.1, z)).continuousAt.eventually h
  exact ⟨hf.1.congr_of_eventuallyEq h.symm, h1.deriv_eq ▸ h2.deriv.deriv_eq ▸ hf.2⟩

/-- **The equation of heat** `∂ₜu = ∂ₓ²u` on `ℝ²`, with the solutions of class `C^∞`. -/
noncomputable def heatEquation : Equation (ℝ × ℝ) ℝ := localEquation HeatAt HeatAt.congr

theorem mem_heatEquation_iff {U : Opens (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} :
    (fun x : U => f x) ∈ heatEquation.Sol U ↔ ∀ p ∈ U, HeatAt f p := mem_localEquation_iff

theorem heatEquation_isSolution_iff {f : ℝ × ℝ → ℝ} : heatEquation.IsSolution f ↔ ContDiff ℝ ∞ f ∧
    ∀ t x, deriv (fun s => f (s, x)) t = deriv (fun y => deriv (fun z => f (t, z)) y) x :=
  localEquation_isSolution_iff.trans ⟨fun h => ⟨contDiff_iff_contDiffAt.2 fun p => (h p).1, fun t x => (h (t, x)).2⟩,
    fun h p => ⟨h.1.contDiffAt, h.2 p.1 p.2⟩⟩

/-- The sum of a solution and of a translated one is a solution. -/
theorem heatEquation_add_translate {u h : ℝ × ℝ → ℝ} (hu : heatEquation.IsSolution u) (hh : heatEquation.IsSolution h) (p : ℝ × ℝ) :
    heatEquation.IsSolution fun z => u z + h (z - p) := by
  rw [heatEquation_isSolution_iff] at hu hh ⊢
  have hc : ContDiff ℝ ∞ fun z => h (z - p) := hh.1.comp (contDiff_id.sub contDiff_const)
  have d1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ x, Differentiable ℝ fun s => f (s, x) := fun hf x =>
    (hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have c2 : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, ContDiff ℝ ∞ fun z => f (t, z) := fun hf t =>
    hf.comp (contDiff_const.prodMk contDiff_id)
  have d3 : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, Differentiable ℝ (deriv fun z => f (t, z)) := fun hf t =>
    ((contDiff_infty_iff_deriv.1 (c2 hf t)).2).differentiable (by simp)
  refine ⟨hu.1.add hc, fun t x => ?_⟩
  rw [deriv_fun_add (d1 hu.1 x t) (d1 hc x t)]
  have e1 : (fun y => deriv (fun z => u (t, z) + h ((t, z) - p)) y) =
      fun y => deriv (fun z => u (t, z)) y + deriv (fun z => h ((t, z) - p)) y := by
    funext y
    exact deriv_fun_add ((c2 hu.1 t).differentiable (by simp) y) ((c2 hc t).differentiable (by simp) y)
  rw [e1, deriv_fun_add (d3 hu.1 t x) (d3 hc t x), hu.2 t x]
  congr 1
  have e2 : (fun s => h ((s, x) - p)) = fun s => (fun s' => h (s', x - p.2)) (s - p.1) := rfl
  have e3 : ∀ y, deriv (fun z => h ((t, z) - p)) y = deriv (fun z => h (t - p.1, z)) (y - p.2) := fun y =>
    deriv_comp_sub_const (fun z => h (t - p.1, z)) p.2 y
  rw [e2, deriv_comp_sub_const (fun s' => h (s', x - p.2)) p.1 t, hh.2]
  rw [show (deriv fun z => h ((t, z) - p)) = fun y => deriv (fun z => h (t - p.1, z)) (y - p.2) from funext e3]
  exact (deriv_comp_sub_const (fun y => deriv (fun z => h (t - p.1, z)) y) p.2 x).symm

/-- **`ex:heat-dominated`**. Let `C` be a causality on `ℝ²`, and `p` a point such that `y ≤ p` and `y ≠ p` imply `t(y) < t(p)`. No
solution `u` of the equation of heat is determined by the past for `C`. More generally, for an equation `E` which has all the solutions of
class `C^∞` of the equation of heat among its solutions, for instance with solutions of class `C²`. -/
theorem not_determinedByPast_heat_of_sol_subset {E : Equation (ℝ × ℝ) ℝ} (hE : ∀ U, heatEquation.Sol U ⊆ E.Sol U)
    {C : Causality (ℝ × ℝ)} {p : ℝ × ℝ} (hC : ∀ y, C.le ⊤ y p → y ≠ p → y.1 < p.1) {u : ℝ × ℝ → ℝ}
    (hu : heatEquation.IsSolution u) : ¬ C.DeterminedByPast E u := by
  intro hdet
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_tychonoff
  refine not_determinedByPast_of_eventuallyEq (p := p)
    (heatEquation_add_translate hu (heatEquation_isSolution_iff.2 ⟨h1, h2⟩) p) (fun y hy hne => ?_) (fun hp => ?_)
    (hdet.of_sol_subset hE)
  · have h5 : ∀ᶠ z : ℝ × ℝ in 𝓝 y, z.1 < p.1 := continuous_fst.continuousAt.eventually_lt continuousAt_const (hC y hy hne)
    filter_upwards [h5] with z hz
    rw [show z - p = (z.1 - p.1, z.2 - p.2) from rfl, h3 _ _ (by linarith), add_zero]
  · have h6 : Tendsto (fun s : ℝ => p + (s, 0)) (𝓝[>] 0) (𝓝 p) := by
      have : Tendsto (fun s : ℝ => p + (s, 0)) (𝓝 0) (𝓝 (p + ((0 : ℝ), (0 : ℝ)))) :=
        (by fun_prop : Continuous fun s : ℝ => p + ((s, 0) : ℝ × ℝ)).tendsto 0
      rw [show p + ((0 : ℝ), (0 : ℝ)) = p from add_zero p] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((h6.eventually hp).and self_mem_nhdsWithin).exists
    simp only [add_sub_cancel_left, h4 s hs0] at hs
    linarith [Real.exp_pos (-1 / s ^ 2)]

/-- **`ex:heat-dominated`, as in the text**: a causality along which the time increases does not dominate the equation of heat at the
solution `0`. -/
theorem not_dominates_heat_zero {C : Causality (ℝ × ℝ)}
    (hC : ∀ (U : Opens (ℝ × ℝ)) (y p : ℝ × ℝ), C.le U y p → y ≠ p → y.1 < p.1) : ¬ C.Dominates heatEquation fun _ => 0 := fun h =>
  not_determinedByPast_heat_of_sol_subset (fun _ => Subset.rfl) (p := 0) (fun y => hC ⊤ y 0)
    (heatEquation_isSolution_iff.2 ⟨contDiff_const, by simp⟩) h.1

/-- **It does not dominate it at any solution.** -/
theorem not_dominates_heat {C : Causality (ℝ × ℝ)}
    (hC : ∀ (U : Opens (ℝ × ℝ)) (y p : ℝ × ℝ), C.le U y p → y ≠ p → y.1 < p.1) {u : ℝ × ℝ → ℝ} (hu : heatEquation.IsSolution u) :
    ¬ C.Dominates heatEquation u := fun h =>
  not_determinedByPast_heat_of_sol_subset (fun _ => Subset.rfl) (p := 0) (fun y => hC ⊤ y 0) hu h.1

/-- **Galileo's causality on `ℝ²`**: the one of `ℝ × ℝ¹` (`galileoCurve 1`, the curves along which the time increases strictly). -/
def galileoPlane : Causality (ℝ × ℝ) :=
  (galileoCurve 1).transport ((Homeomorph.refl ℝ).prodCongr (Homeomorph.funUnique (Fin 1) ℝ))

theorem galileoPlane_fst_lt {U : Opens (ℝ × ℝ)} {x y : ℝ × ℝ} (h : galileoPlane.le U x y) (hne : x ≠ y) : x.1 < y.1 := by
  rcases h with h | h
  · exact galileoCurve_lt_fst h
  · exact absurd (Homeomorph.injective _ h.1) hne

/-- **Galileo's causality does not dominate the equation of heat**, at any solution. -/
theorem galileoPlane_not_dominates_heat {u : ℝ × ℝ → ℝ} (hu : heatEquation.IsSolution u) : ¬ galileoPlane.Dominates heatEquation u :=
  not_dominates_heat (fun _ _ _ => galileoPlane_fst_lt) hu

end Heat

/-! ### Instances: the hypotheses of the general theorems hold together -/

section Instances

/-- The solutions of « `u` does not depend on `t` » are determined by the future too, for the static causality. -/
theorem verticalEquation_determinedByFuture {X : Type u} {B : Type v} [MetricSpace X] [GeodesicSpace X] {u : ℝ × X → B}
    (hu : (verticalEquation X B).IsSolution u) : (staticCausality X).DeterminedByFuture (verticalEquation X B) u := by
  intro p N hN
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨⟨ball p ρ, isOpen_ball⟩, mem_ball_self hρ, hball, fun v hv hfut => ?_⟩
  have hle : (staticCausality X).le ⟨ball p ρ, isOpen_ball⟩ p (p.1 + ρ / 4, p.2) :=
    staticLe_of_ball (ρ := ρ / 2) (fun z hz => mem_ball.2 (by linarith [mem_ball.1 hz])) (by simp only; linarith)
      (by simp only [dist_self]; linarith) (by simp only; linarith)
  have hne : ((p.1 + ρ / 4, p.2) : ℝ × X) ≠ p := fun h => by
    have := congrArg Prod.fst h; simp only at this; linarith
  have hy := hfut _ hle hne
  have hcont : Tendsto (fun z : ℝ × X => ((p.1 + ρ / 4, z.2) : ℝ × X)) (𝓝 p) (𝓝 (p.1 + ρ / 4, p.2)) :=
    (by fun_prop : Continuous fun z : ℝ × X => ((p.1 + ρ / 4, z.2) : ℝ × X)).tendsto p
  filter_upwards [hcont.eventually hy, ball_mem_nhds p hρ] with z hz hzb hzU
  have hzb' : |z.1 - p.1| < ρ ∧ dist z.2 p.2 < ρ := by
    rwa [mem_ball, Prod.dist_eq, max_lt_iff] at hzb
  have hseg : ∀ t ∈ uIcc (p.1 + ρ / 4) z.1, (t, z.2) ∈ (⟨ball p ρ, isOpen_ball⟩ : Opens (ℝ × X)) := fun t ht => by
    refine mem_ball.2 ((Prod.dist_eq ..).trans_lt (max_lt ?_ hzb'.2))
    rw [Real.dist_eq]
    have h1 := abs_lt.1 hzb'.1
    rcases mem_uIcc.1 ht with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  have h1 := verticalEquation_eq hv hseg
  have h2 := verticalEquation_eq (hu.restrict ⟨ball p ρ, isOpen_ball⟩) hseg
  exact h1.symm.trans ((hz (hseg _ left_mem_uIcc)).trans h2)

theorem staticCausality_dominates_vertical (X : Type u) (B : Type v) [MetricSpace X] [GeodesicSpace X] :
    (staticCausality X).DominatesEquation (verticalEquation X B) := fun _ hu =>
  ⟨verticalEquation_determinedByPast hu, verticalEquation_determinedByFuture hu⟩

/-- **An instance of the theorem on the union of the domains**: `u = 0` and `v(t, x) = max(0, |x| - 2)` are two solutions of `∂ₜu = 0`,
equal near `S = {0} × [-1, 1]` and different, and the static causality dominates. The union contains the square `|x| + |t| ≤ 1`, and is
not the whole of `ℝ²`. -/
theorem dominatedDomain_example :
    let u : ℝ × ℝ → ℝ := fun _ => 0
    let v : ℝ × ℝ → ℝ := fun p => max 0 (|p.2| - 2)
    let S : Set (ℝ × ℝ) := {0} ×ˢ closedBall 0 1
    ((staticCausality ℝ).CausallyArcConnected ∧ (staticCausality ℝ).Dominates (verticalEquation ℝ ℝ) u ∧
      IsClosed S ∧ (verticalEquation ℝ ℝ).IsSolution v ∧ (∀ x ∈ S, v =ᶠ[𝓝 x] u) ∧ v ≠ u) ∧
    {p : ℝ × ℝ | |p.2| + |p.1| ≤ 1} ⊆ (verticalEquation ℝ ℝ).dominatedDomain u S ∧
    (verticalEquation ℝ ℝ).dominatedDomain u S ≠ univ := by
  intro u v S
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, -⟩ := determination_example
  have hsol : (verticalEquation ℝ ℝ).IsSolution u := fun _ => Eventually.of_forall fun _ _ => rfl
  have hdom := staticCausality_dominates_vertical ℝ ℝ u hsol
  refine ⟨⟨h1, hdom, h3, h4, h5, h6⟩, fun p hp => ?_, fun h => h6 (funext fun p => ?_)⟩
  · refine Equation.domains_subset_dominatedDomain h1 hdom ?_
    have hp : |p.2| + |p.1| ≤ 1 := hp
    rcases le_total 0 p.1 with h0 | h0
    · refine Or.inl (h7.symm.subset ⟨h0, ?_⟩)
      rwa [abs_of_nonneg h0] at hp
    · refine Or.inr ?_
      have h8 := speed_pastDomain_ball one_pos (0 : ℝ) 1 (exists_dist_eq_add 0)
      rw [speedCausality_one] at h8
      refine h8.symm.subset ⟨h0, ?_⟩
      rw [abs_of_nonpos h0] at hp
      rw [dist_zero_right, Real.norm_eq_abs]; linarith
  · exact (Equation.eventuallyEq_of_mem_dominatedDomain h3 h4 h5 (h.symm.subset (mem_univ p))).self_of_nhds

/-- **An instance of the theorem on the Cauchy surfaces**: `{t = 0}` for the static causality, and every solution of `∂ₜu = 0`. -/
theorem cauchySurface_dominates_example (f : ℝ → ℝ) :
    let u : ℝ × ℝ → ℝ := fun p => f p.2
    let S : Set (ℝ × ℝ) := {p | p.1 = 0}
    (staticCausality ℝ).IsCauchySurface S ∧ (staticCausality ℝ).CausallyArcConnected ∧
      (staticCausality ℝ).Dominates (verticalEquation ℝ ℝ) u ∧ IsClosed S ∧
      ∀ v : ℝ × ℝ → ℝ, (verticalEquation ℝ ℝ).IsSolution v → (∀ x ∈ S, v =ᶠ[𝓝 x] u) → v = u := by
  intro u S
  have h1 : (staticCausality ℝ).IsCauchySurface S := staticCausality.isCauchySurface_slice 0
  have h2 : (staticCausality ℝ).Dominates (verticalEquation ℝ ℝ) u :=
    staticCausality_dominates_vertical ℝ ℝ u fun _ => Eventually.of_forall fun _ _ => rfl
  have h3 : IsClosed S := isClosed_eq continuous_fst continuous_const
  exact ⟨h1, staticCausality.causallyArcConnected, h2, h3, fun v hv huv =>
    h1.eq_of_dominates staticCausality.causallyArcConnected h2 h3 hv huv⟩

end Instances

end Causal
