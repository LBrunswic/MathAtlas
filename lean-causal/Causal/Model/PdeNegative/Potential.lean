import Causal.Model.Ray
import Causal.Model.PdeNegative.Criterion
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The potential of Maxwell: no closed cone field with regular fibres dominates

Target `T-loc-pde-negative-examples` (`programme/roadmap.toml`), its item 2; layer 3: a model. **No label is marked**: there is no label.

* `curvature A`: the field `F = dA` of a one-form `A` on a normed space, `F_z(v, w) = D_v A(w) - D_w A(v)`; it is the exterior derivative of
  mathlib (`extDeriv_eq_curvature`).
* `potentialEquation Q`: the equation, for `A` of class `C^∞`, given by any condition `Q` on the germ of `F = dA`. Two of them:
  `fieldEquation F`, which is `dA = F` for a given field; `maxwellEquation n`, which is `d*dA = 0` in Minkowski space `ℝ × ℝⁿ`.
* `IsGaugeInvariant E`: `A + dχ` is a solution if `A` is one. `potentialEquation_isGaugeInvariant`: it holds for all of them, as
  `d(dχ) = 0`. In particular `dχ` is a solution, for every `χ` (`gauge_isSolution`, `maxwell_gauge_isSolution`).
* `IsGaugeInvariant.not_determinedByPast`, `.not_determinedByFuture`: for a causality along which a function `φ` of class `C^∞`
  increases towards `p`, or from `p`, with `dφ_p ≠ 0`; at every solution `A`.
* **`IsGaugeInvariant.not_determined_of_cone`**: a closed cone field whose fibre at one point is regular determines no solution, by the past or
  by the future. **`not_dominates_field`, `not_dominates_maxwell`**: the two equations. `not_dominates_maxwell_of_fst_lt`: every causality
  along which the time increases.
* `rayPair_not_dominates_field`: an instance, with regular and not empty fibres.

## The proof

`A + d(g ∘ φ)`, with `g` flat at `φ(p)`, is equal to `A` where `φ < φ(p)`. If it is `A` near `p`, then `g ∘ φ` is constant near `p`, so `φ ≤ φ(p)` near `p`
and `dφ_p = 0`. For a cone field, `φ` is a linear form which is positive on `C(p)`; it increases along `≤_N` for an open set `N ∋ p` (`exists_opens_lt`).

## Hypothesis checklist

| the target | here |
|---|---|
| a closed cone field with regular fibres | ⚠ weakened: one regular fibre, which may be empty, in a space which is not `0` |
| « does not dominate at `0` » | ⚠ weakened: at every solution |
| `d*dA = 0` on `ℝ × ℝⁿ` | ✓ for every `n`, `n = 0` included |

## SCOPE (disclosed)

* The spaces are vector spaces, not manifolds. No charge: `d*dA = 0`; `potentialEquation` contains the equation `d*dA = J` for a given `J`.
* `maxwellEquation` is written with coordinates, `-∂ₜF(∂ₜ, w) + ∑ⱼ ∂ⱼF(∂ⱼ, w) = 0` for each constant `w`: this is `d*dA = 0` up to the sign.
* A field which is not closed has no potential: `fieldEquation F` may have no solution, and then the theorem says nothing.
* The condition `d*A = 0` of Lorenz is not used: with it the equation is not invariant by all the changes of gauge.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.PdeNegative

open Set TopologicalSpace Topology Filter Causality
open scoped ContDiff

universe u

/-! ### The equations -/

section Equations

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The field `F = dA` of a potential `A`, a one-form: `F_z(v, w) = D_v A(w) - D_w A(v)`. -/
noncomputable def curvature (A : V → V →L[ℝ] ℝ) (z v w : V) : ℝ := fderiv ℝ A z v w - fderiv ℝ A z w v

/-- **`curvature` is the exterior derivative of mathlib**: `A` is read as the alternating form `α` of degree one with `α(v) = A(v)`. -/
theorem extDeriv_eq_curvature {A : V → V →L[ℝ] ℝ} {α : V → V [⋀^Fin 1]→L[ℝ] ℝ} (h : ∀ y v, α y ![v] = A y v) {z : V}
    (hα : DifferentiableAt ℝ α z) (hA : DifferentiableAt ℝ A z) (v w : V) : extDeriv α z ![v, w] = curvature A z v w := by
  have key : ∀ v w, fderiv ℝ α z v ![w] = fderiv ℝ A z v w := fun v w => by
    have h1 : fderiv ℝ (fun y => α y ![w]) z v = fderiv ℝ α z v ![w] := by
      have h2 := ((ContinuousAlternatingMap.apply ℝ V ℝ ![w]).hasFDerivAt (x := α z)).comp z hα.hasFDerivAt
      exact congrArg (fun L : V →L[ℝ] ℝ => L v) (HasFDerivAt.fderiv h2)
    rw [← h1, funext fun y => h y w, fderiv_clm_apply hA (differentiableAt_const w)]
    simp
  have e1 : Fin.removeNth (0 : Fin 2) ![v, w] = ![w] := by ext i; fin_cases i; rfl
  have e2 : Fin.removeNth (1 : Fin 2) ![v, w] = ![v] := by ext i; fin_cases i; rfl
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, e1, e2]
  simp [curvature, key, sub_eq_add_neg]

theorem curvature_congr {A A' : V → V →L[ℝ] ℝ} {z : V} (h : A =ᶠ[𝓝 z] A') : curvature A =ᶠ[𝓝 z] curvature A' :=
  h.eventuallyEq_nhds.mono fun y hy => by funext v w; simp only [curvature, hy.fderiv_eq]

/-- **An equation on the field `F = dA`, for the potential `A`**, a one-form of class `C^∞`: at each point `z`, a condition `Q F z` on the germ
of `F` at `z`. -/
noncomputable def potentialEquation (Q : (V → V → V → ℝ) → V → Prop) (hQ : ∀ F G z, F =ᶠ[𝓝 z] G → Q F z → Q G z) :
    Equation V (V →L[ℝ] ℝ) :=
  localEquation (fun A z => ContDiffAt ℝ ∞ A z ∧ Q (curvature A) z) fun _ _ z h hA =>
    ⟨hA.1.congr_of_eventuallyEq h.symm, hQ _ _ z (curvature_congr h) hA.2⟩

/-- **The equation `dA = F`**, for a given field `F`. -/
noncomputable def fieldEquation (F : V → V → V → ℝ) : Equation V (V →L[ℝ] ℝ) :=
  potentialEquation (fun G z => G z = F z) fun _ _ _ h hG => h.self_of_nhds.symm.trans hG

/-- The divergence of `F` in Minkowski space `ℝ × ℝⁿ`: `-∂ₜ F(∂ₜ, w) + ∑ⱼ ∂ⱼ F(∂ⱼ, w)`, for each constant `w`. -/
noncomputable def fieldDivergence {n : ℕ} (F : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) → ℝ) (z w : ℝ × (Fin n → ℝ)) : ℝ :=
  -fderiv ℝ (fun y => F y (1, 0) w) z (1, 0) + ∑ j, fderiv ℝ (fun y => F y (0, Pi.single j 1) w) z (0, Pi.single j 1)

variable (n : ℕ) in
/-- **The equation of Maxwell in the vacuum, for the potential `A`**: `d*dA = 0` in Minkowski space `ℝ × ℝⁿ`. -/
noncomputable def maxwellEquation : Equation (ℝ × (Fin n → ℝ)) ((ℝ × (Fin n → ℝ)) →L[ℝ] ℝ) :=
  potentialEquation (fun F z => ∀ w, fieldDivergence F z w = 0) fun F G z h hF w => by
    have h1 : ∀ v, (fun y => F y v w) =ᶠ[𝓝 z] fun y => G y v w := fun v => h.mono fun y hy => by simp only [hy]
    rw [← hF w]
    simp only [fieldDivergence, (h1 _).fderiv_eq]

end Equations

/-! ### A change of gauge is not seen by the equation -/

section Gauge

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Equation V (V →L[ℝ] ℝ)}

/-- **An equation for a one-form `A` which does not see the changes of gauge**: `A + dχ` is a solution if `A` is one, for each function
`χ` of class `C^∞`. -/
def IsGaugeInvariant (E : Equation V (V →L[ℝ] ℝ)) : Prop :=
  ∀ A : V → V →L[ℝ] ℝ, E.IsSolution A → ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → E.IsSolution fun z => A z + fderiv ℝ χ z

theorem curvature_add_fderiv {A : V → V →L[ℝ] ℝ} (hA : ContDiff ℝ ∞ A) {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    curvature (fun z => A z + fderiv ℝ χ z) = curvature A := by
  funext z v w
  have h1 : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have h2 := (hχ.contDiffAt (x := z)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) v w
  simp only [curvature]
  rw [fderiv_fun_add (hA.differentiable (by simp) z) (h1.differentiable (by simp) z)]
  simp only [_root_.add_apply, h2]
  ring

theorem potentialEquation_isSolution_iff {Q : (V → V → V → ℝ) → V → Prop} {hQ : ∀ F G z, F =ᶠ[𝓝 z] G → Q F z → Q G z}
    {A : V → V →L[ℝ] ℝ} : (potentialEquation Q hQ).IsSolution A ↔ ContDiff ℝ ∞ A ∧ ∀ z, Q (curvature A) z :=
  localEquation_isSolution_iff.trans ⟨fun h => ⟨contDiff_iff_contDiffAt.2 fun z => (h z).1, fun z => (h z).2⟩,
    fun h z => ⟨h.1.contDiffAt, h.2 z⟩⟩

/-- **Every equation on `dA` is invariant by the changes of gauge.** -/
theorem potentialEquation_isGaugeInvariant (Q : (V → V → V → ℝ) → V → Prop) (hQ : ∀ F G z, F =ᶠ[𝓝 z] G → Q F z → Q G z) :
    IsGaugeInvariant (potentialEquation Q hQ) := fun A hA χ hχ => by
  rw [potentialEquation_isSolution_iff] at hA ⊢
  exact ⟨hA.1.add (hχ.fderiv_right (by simp)), by rw [curvature_add_fderiv hA.1 hχ]; exact hA.2⟩

/-- **No causality along which a function `φ` increases towards `p` determines a potential by the past**, if `dφ_p ≠ 0`: `A + d(g ∘ φ)`, with
`g` flat, is another solution, equal to `A` where `φ < φ(p)`. -/
theorem IsGaugeInvariant.not_determinedByPast (hE : IsGaugeInvariant E) {C : Causality V} {p : V} (N : Opens V) (hpN : p ∈ N) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφp : fderiv ℝ φ p ≠ 0) (hC : ∀ y, C.le N y p → y ≠ p → φ y < φ p) {A : V → V →L[ℝ] ℝ}
    (hA : E.IsSolution A) : ¬ C.DeterminedByPast E A := by
  set χ : V → ℝ := fun z => flat (φ p) 1 (φ z) with hχ
  have hs : ContDiff ℝ ∞ χ := flat_contDiff.comp hφ
  refine not_determinedByPast_of_nhds (hE A hA χ hs) N hpN (fun y hy hne => ?_) fun h => hφp ?_
  · have h1 : χ =ᶠ[𝓝 y] fun _ => 0 :=
      hφ.continuous.continuousAt.eventually (flat_eventuallyEq_zero (a := φ p) (σ := 1) (by linarith [hC y hy hne]))
    filter_upwards [h1.eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]; simp
  · obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
    have h1 : ∀ z ∈ Metric.ball p r, χ z = 0 := fun z hz => by
      have h2 := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
        (hs.differentiable (by simp)).differentiableOn (fun x hx => by simpa using hb x hx) hz (Metric.mem_ball_self hr)
      exact h2.trans flat_self
    refine IsLocalMax.fderiv_eq_zero ?_
    filter_upwards [Metric.ball_mem_nhds p hr] with z hz
    have := flat_eq_zero_iff.1 (h1 z hz)
    linarith

/-- **Nor by the future**, if `φ` increases from `p`. -/
theorem IsGaugeInvariant.not_determinedByFuture (hE : IsGaugeInvariant E) {C : Causality V} {p : V} (N : Opens V) (hpN : p ∈ N) {φ : V → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφp : fderiv ℝ φ p ≠ 0) (hC : ∀ y, C.le N p y → y ≠ p → φ p < φ y) {A : V → V →L[ℝ] ℝ}
    (hA : E.IsSolution A) : ¬ C.DeterminedByFuture E A :=
  hE.not_determinedByPast (C := C.dual) (φ := fun z => -φ z) N hpN hφ.neg (by rw [fderiv_fun_neg]; exact neg_ne_zero.2 hφp)
    (fun y hy hne => neg_lt_neg (hC y hy hne)) hA

/-- **No closed cone field with one regular fibre dominates an equation which does not see the changes of gauge**: at the point `p` where the
fibre is regular, nothing is determined, by the past or by the future, at any solution. The fibre may be empty. -/
theorem IsGaugeInvariant.not_determined_of_cone [FiniteDimensional ℝ V] [Nontrivial V] (hE : IsGaugeInvariant E) (P : ConePair V V) {p : V}
    (hp : IsRegularCone (coneAt P.causal.carrier p)) {A : V → V →L[ℝ] ℝ} (hA : E.IsSolution A) :
    ¬ P.causality.DeterminedByPast E A ∧ ¬ P.causality.DeterminedByFuture E A := by
  obtain ⟨l, hl0, hl⟩ : ∃ l : V →L[ℝ] ℝ, l ≠ 0 ∧ ∀ v : V, v ∈ coneAt P.causal.carrier p → 0 < l v := by
    obtain ⟨l, hl⟩ := hp
    by_cases h0 : l = 0
    · obtain ⟨x, hx⟩ := exists_ne (0 : V)
      obtain ⟨m, hm⟩ := SeparatingDual.exists_eq_one (R := ℝ) hx
      refine ⟨m, fun h => by simp [h] at hm, fun v hv => absurd (hl v hv) ?_⟩
      rw [h0]; exact lt_irrefl _
    · exact ⟨l, h0, hl⟩
  obtain ⟨N, hpN, hN⟩ := exists_opens_lt P (p := p) l hl
  have hd : fderiv ℝ l p ≠ 0 := by rwa [l.fderiv]
  exact ⟨hE.not_determinedByPast N hpN l.contDiff hd (fun y hy hne => hN y p hy hne) hA,
    hE.not_determinedByFuture N hpN l.contDiff hd (fun y hy hne => hN p y hy hne.symm) hA⟩

/-- **No closed cone field with one regular fibre dominates it.** -/
theorem IsGaugeInvariant.not_dominates_of_cone [FiniteDimensional ℝ V] [Nontrivial V] (hE : IsGaugeInvariant E) (P : ConePair V V) {p : V}
    (hp : IsRegularCone (coneAt P.causal.carrier p)) {A : V → V →L[ℝ] ℝ} (hA : E.IsSolution A) : ¬ P.causality.Dominates E A :=
  fun h => (hE.not_determined_of_cone P hp hA).1 h.1

end Gauge

/-! ### The equation `dA = F`, and the equation of Maxwell -/

section Maxwell

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **No closed cone field with regular fibres dominates `dA = F`**, at any solution. -/
theorem not_dominates_field [FiniteDimensional ℝ V] [Nontrivial V] (F : V → V → V → ℝ) (P : ConePair V V)
    (hP : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) {A : V → V →L[ℝ] ℝ} (hA : (fieldEquation F).IsSolution A) :
    ¬ P.causality.Dominates (fieldEquation F) A :=
  (potentialEquation_isGaugeInvariant _ _).not_dominates_of_cone P (hP 0) hA

variable {n : ℕ}

/-- **No closed cone field with regular fibres dominates the equation of Maxwell for the potential**, at any solution. -/
theorem not_dominates_maxwell (P : ConePair (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)))
    (hP : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) {A : ℝ × (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ}
    (hA : (maxwellEquation n).IsSolution A) : ¬ P.causality.Dominates (maxwellEquation n) A :=
  (potentialEquation_isGaugeInvariant _ _).not_dominates_of_cone P (hP 0) hA

/-- **Nor does any causality along which the time increases**, with cones or not. -/
theorem not_dominates_maxwell_of_fst_lt {C : Causality (ℝ × (Fin n → ℝ))}
    (hC : ∀ (U : Opens (ℝ × (Fin n → ℝ))) (y p : ℝ × (Fin n → ℝ)), C.le U y p → y ≠ p → y.1 < p.1)
    {A : ℝ × (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ} (hA : (maxwellEquation n).IsSolution A) : ¬ C.Dominates (maxwellEquation n) A := fun h => by
  refine (potentialEquation_isGaugeInvariant _ _).not_determinedByPast (p := 0) ⊤ trivial
    (φ := ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)) (ContinuousLinearMap.contDiff _) ?_ (fun y => hC ⊤ y 0) hA h.1
  rw [ContinuousLinearMap.fderiv]
  exact fun h0 => one_ne_zero (congrArg (fun l : (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ => l (1, 0)) h0)

/-- `A = dχ` is a solution, for every `χ` of class `C^∞`: of `dA = 0` and of the equation of Maxwell. -/
theorem gauge_isSolution {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) : (fieldEquation fun _ _ _ => 0).IsSolution (fderiv ℝ χ) := by
  have h0 : (fieldEquation (V := V) fun _ _ _ => 0).IsSolution fun _ => 0 :=
    potentialEquation_isSolution_iff.2 ⟨contDiff_const, fun z => by funext v w; simp [curvature]⟩
  have h1 := potentialEquation_isGaugeInvariant _ _ _ h0 χ hχ
  simp only [zero_add] at h1
  exact h1

theorem maxwell_gauge_isSolution {χ : ℝ × (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) : (maxwellEquation n).IsSolution (fderiv ℝ χ) := by
  have h0 : (maxwellEquation n).IsSolution fun _ => 0 :=
    potentialEquation_isSolution_iff.2 ⟨contDiff_const, fun z w => by simp [fieldDivergence, curvature]⟩
  have h1 := potentialEquation_isGaugeInvariant _ _ _ h0 χ hχ
  simp only [zero_add] at h1
  exact h1

/-- **An instance**: the half-line of any `e ≠ 0`, whose fibres are regular and not empty, does not dominate `dA = 0` at `A = 0`. The hypotheses
of the theorems hold together. -/
theorem rayPair_not_dominates_field [FiniteDimensional ℝ V] {e : V} (he : e ≠ 0) :
    (∀ x, IsRegularCone (coneAt (rayPair e he).causal.carrier x)) ∧ (∀ x, (coneAt (rayPair e he).causal.carrier x).Nonempty) ∧
      (fieldEquation (V := V) fun _ _ _ => 0).IsSolution (fun _ => 0) ∧
      ¬ (rayCausality e he).Dominates (fieldEquation fun _ _ _ => 0) fun _ => 0 := by
  have h0 : (fieldEquation (V := V) fun _ _ _ => 0).IsSolution fun _ => 0 :=
    potentialEquation_isSolution_iff.2 ⟨contDiff_const, fun z => by funext v w; simp [curvature]⟩
  have : Nontrivial V := ⟨⟨e, 0, he⟩⟩
  exact ⟨rayPair_regular, rayPair_nonempty, h0, not_dominates_field _ _ rayPair_regular h0⟩

end Maxwell

end Causal.PdeNegative
