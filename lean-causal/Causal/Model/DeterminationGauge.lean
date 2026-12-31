import Causal.DominatingSlab.Slab
import Causal.Model.Determination
import Causal.ExtensibleAlongCurve
import Causal.Model.PdeNegative.Potential
import Causal.PuncturedPlaneCurve
import Causal.DeterminationGauge
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The potential of Maxwell is determined by the past up to gauge

Target `T-abs-determination-gauge` (`programme/roadmap.toml`; `programme/pde/QUESTIONS.md`, Q7); layer 3: models are imported. **No label is
marked**: there is no label. The theorems are those of `Causal.DeterminationGauge`; `Causal.Model.PdeNegative.Potential` shows that no cone field
with regular fibres determines the potential itself.

## Maxwell's potential

* `gaugeAction Q hQ`: the functions `χ` of class `C^∞` act by `A ↦ A + dχ` on the solutions of `potentialEquation Q hQ`, an equation on `dA`.
* **`field_determinedByPast_iff`**: for the equation `dA = F`, with `F` given, a potential is determined by the past up to gauge if and only if the
  causality is connected before each point (`ConnectedBefore`). `determinedByPast_of_connectedBefore`: for any equation on `dA`, if the field is
  determined by the past (`FieldDeterminedByPast`); `connectedBefore_of_determinedByPast`: the converse, at any solution.
* `stabiliserDeterminedByPast`: the stabilisers are the locally constant functions; they are determined by the past if there are events before each point.
* **`exists_gauge_of_futureDomain`**: if `A' = A + dχ₀` near `S`, then `A' = A + dχ` near `D⁺(S)`, with `χ = χ₀` near `S`;
  `exists_gauge_of_isCauchySurface`: on the whole space.
* The causalities which are connected before each point: `constPair_connectedBefore`, every constant cone which is regular, a half-line for instance;
  `static_hypotheses`: `ℝ × F`, `F` a normed space, with the cones `‖dx‖ ≤ dt`.
* Instances: **`static_field_exists_gauge`**, a ball of `ℝ × F`, `F` of finite dimension; **`maxwell_one_exists_gauge`**: Maxwell's equation in `ℝ × ℝ`;
  `maxwell_exists_gauge`: in `ℝ × ℝⁿ`, if the field is determined by the past.

## The hypotheses are necessary, for an equivalence prescribed near `S`

| left out | theorem | the example |
|---|---|---|
| `S` is not reached again | `not_exists_gauge_two_slices` | `ℝ × ℝ`, light cones, `S = {t = 0} ∪ {t = 1}`, `A = A' = 0`, `χ₀ = 0` and `1` |
| the stabilisers are determined by the past | `not_exists_equiv_winding` | `ℝ × ℝ`, light cones, `S = {t = -1}`: a circle which one cannot unroll |
| `≤` is locally closed | `not_exists_gauge_leaves` | `ℝ × ℝ`, lines which stop at a wall, `S = {(0, 0)} ∪ {(0, x) : x ≥ 1}`, `A = A' = 0`; `≪` is empty |

In each of them all the other hypotheses are proved, and the equivalence near `S` does not extend to a neighbourhood of `D⁺(S)`.

## Hypothesis checklist

| the target | here |
|---|---|
| « the past minus `p` connected near `p` » | ⚠ weakened to `ConnectedBefore`, which is necessary and sufficient; `connectedBefore_of_isPreconnected` |
| `ℝ × ℝⁿ` with the static cones | ✓ for every normed space `F` of finite dimension; for `n = 0` the space `F` is excluded in the instance of the ball |

## SCOPE (disclosed)

* The potentials are on vector spaces, not on manifolds, and of class `C^∞`.
* **That the light cones determine the field of a solution of Maxwell's equation is proved for `n = 1` only** (the field is locally constant). For `n ≥ 2` it
  is a hypothesis of `maxwell_exists_gauge`; it is the energy lemma, which is in `lean-lorentz` (`T-loc-dominating-energy`) and cannot be imported here.
* On `ℝ × (Fin n → ℝ)` the norm is the maximum of the coordinates: the cones of `static_hypotheses` contain the light cones, and are equal to them for `n = 1`.
* The equation of `not_exists_equiv_winding` is made for the example. In `not_exists_gauge_leaves`, the relation `≪` is empty.
* The three examples prove that the theorem is false for an equivalence given near `S`; in the first and the third one, `A' = A`.
  For the conclusion « equivalent near `D⁺(S)`, by some equivalence », only the second one says something; see SCOPE of `Causal.DeterminationGauge`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.PotentialGauge

open Set TopologicalSpace Topology Filter Causality PdeNegative
open scoped ContDiff

universe u

section Action

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The functions of class `C^∞`, on the open sets of `V`. -/
noncomputable def smoothFunctions (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] : Equation V ℝ :=
  localEquation (fun χ z => ContDiffAt ℝ ∞ χ z) fun _ _ _ h hf => hf.congr_of_eventuallyEq h.symm

/-- `A + dχ`, on an open set `U`. -/
noncomputable def addDeriv (U : Opens V) (χ : U → ℝ) (A : U → V →L[ℝ] ℝ) : U → V →L[ℝ] ℝ := fun x => A x + fderiv ℝ (zeroExt U χ) x

/-- `d(A + dχ) = dA`, at a point near which `A` and `χ` are of class `C^∞`. -/
theorem curvature_add_fderiv_at {A : V → V →L[ℝ] ℝ} {χ : V → ℝ} {z : V} (hA : ContDiffAt ℝ ∞ A z) (hχ : ContDiffAt ℝ ∞ χ z) :
    curvature (fun y => A y + fderiv ℝ χ y) z = curvature A z := by
  funext v w
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ χ) z := hχ.fderiv_right (by simp)
  have h2 := hχ.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) v w
  simp only [curvature]
  rw [fderiv_fun_add (hA.differentiableAt (by simp)) (h1.differentiableAt (by simp))]
  simp only [_root_.add_apply, h2]
  ring

theorem zeroExt_addDeriv (U : Opens V) (χ : U → ℝ) (A : U → V →L[ℝ] ℝ) {z : V} (hz : z ∈ U) :
    zeroExt U (addDeriv U χ A) =ᶠ[𝓝 z] fun y => zeroExt U A y + fderiv ℝ (zeroExt U χ) y := by
  filter_upwards [U.isOpen.mem_nhds hz] with y hy
  rw [zeroExt_of_mem hy, zeroExt_of_mem hy]; rfl

variable (Q : (V → V → V → ℝ) → V → Prop) (hQ : ∀ F G z, F =ᶠ[𝓝 z] G → Q F z → Q G z)

/-- **The changes of gauge of a potential**: the functions `χ` of class `C^∞` act by `A ↦ A + dχ` on the solutions of an equation on `dA`.
The group is `ℝ`, written multiplicatively. -/
noncomputable def gaugeAction : GaugeAction (potentialEquation Q hQ) (Multiplicative ℝ) where
  gauge := show Equation V (Multiplicative ℝ) from smoothFunctions V
  one_mem U p hp := by
    refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hp] with z hz using zeroExt_of_mem (B := ℝ) hz
  mul_mem {U χ χ'} h h' p hp := by
    refine (ContDiffAt.add (h p hp) (h' p hp)).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hp] with z hz
    rw [zeroExt_of_mem (B := ℝ) hz, zeroExt_of_mem (B := ℝ) hz, zeroExt_of_mem (B := ℝ) hz]; rfl
  inv_mem {U χ} h p hp := by
    refine (ContDiffAt.neg (h p hp)).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds hp] with z hz
    rw [zeroExt_of_mem (B := ℝ) hz, zeroExt_of_mem (B := ℝ) hz]; rfl
  act U χ A := addDeriv U (show U → ℝ from χ) A
  act_mem {U χ A} hχ hA p hp := by
    have h1 := zeroExt_addDeriv U (show U → ℝ from χ) A hp
    refine ⟨((hA p hp).1.add ((hχ p hp).fderiv_right (by simp))).congr_of_eventuallyEq h1, hQ _ _ p ?_ (hA p hp).2⟩
    refine .trans ?_ (curvature_congr h1).symm
    filter_upwards [U.isOpen.mem_nhds hp] with z hz
    exact (curvature_add_fderiv_at (hA z hz).1 (hχ z hz)).symm
  act_restrict {U W} h χ A _ _ := by
    funext x
    show A ⟨x, h x.2⟩ + fderiv ℝ (zeroExt W fun x : W => (show ℝ from χ ⟨x, h x.2⟩)) x = A ⟨x, h x.2⟩ + fderiv ℝ (zeroExt (B := ℝ) U χ) x
    rw [(zeroExt_eventuallyEq (B := ℝ) h χ x.2).fderiv_eq]
  act_one {U A} _ := by
    funext x
    show A x + fderiv ℝ (zeroExt U fun _ => (0 : ℝ)) x = A x
    have : zeroExt U (fun _ => (0 : ℝ)) =ᶠ[𝓝 (x : V)] fun _ => 0 := by
      filter_upwards [U.isOpen.mem_nhds x.2] with z hz using zeroExt_of_mem hz
    rw [this.fderiv_eq]; simp
  act_mul {U χ χ' A} hχ hχ' _ := by
    funext x
    show A x + fderiv ℝ (zeroExt U fun x => (show ℝ from χ x) + (show ℝ from χ' x)) x =
      A x + fderiv ℝ (zeroExt (B := ℝ) U χ') x + fderiv ℝ (zeroExt (B := ℝ) U χ) x
    have : zeroExt U (fun x => (show ℝ from χ x) + (show ℝ from χ' x)) =ᶠ[𝓝 (x : V)] fun z => zeroExt (B := ℝ) U χ z + zeroExt (B := ℝ) U χ' z := by
      filter_upwards [U.isOpen.mem_nhds x.2] with z hz
      rw [zeroExt_of_mem (B := ℝ) hz, zeroExt_of_mem (B := ℝ) hz, zeroExt_of_mem (B := ℝ) hz]
    rw [this.fderiv_eq, fderiv_fun_add (ContDiffAt.differentiableAt (hχ x x.2) (by simp))
      (ContDiffAt.differentiableAt (hχ' x x.2) (by simp))]
    abel

variable {Q hQ}

/-- **An equivalence between two potentials** is a function `χ` of class `C^∞` with `A' = A + dχ`. -/
theorem isEquiv_iff {O : Opens V} {χ : O → Multiplicative ℝ} {f : V → ℝ} {A A' : V → V →L[ℝ] ℝ} (hf : ∀ x : O, f x = χ x) :
    (gaugeAction Q hQ).IsEquiv O χ (fun x => A x) (fun x => A' x) ↔ ∀ z ∈ O, ContDiffAt ℝ ∞ f z ∧ A' z = A z + fderiv ℝ f z := by
  have h1 : ∀ z ∈ O, zeroExt (B := ℝ) O χ =ᶠ[𝓝 z] f := fun z hz => by
    filter_upwards [O.isOpen.mem_nhds hz] with y hy
    rw [zeroExt_of_mem (B := ℝ) hy]; exact (hf ⟨y, hy⟩).symm
  constructor
  · rintro ⟨h2, h3⟩ z hz
    refine ⟨ContDiffAt.congr_of_eventuallyEq (h2 z hz) (h1 z hz).symm, ?_⟩
    rw [← (h1 z hz).fderiv_eq]; exact (congrFun h3 ⟨z, hz⟩).symm
  · refine fun h => ⟨fun z hz => (h z hz).1.congr_of_eventuallyEq (h1 z hz), funext fun z => ?_⟩
    show A z + fderiv ℝ (zeroExt (B := ℝ) O χ) z = A' z
    rw [(h1 z z.2).fderiv_eq, (h z z.2).2]

end Action

/-! ### For which causalities is a potential determined up to gauge? -/

section Potential

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : (V → V → V → ℝ) → V → Prop}
  {hQ : ∀ F G z, F =ᶠ[𝓝 z] G → Q F z → Q G z} {C : Causality V} {A A' : V → V →L[ℝ] ℝ}

/-- **The lemma of Poincaré near a point**: if `dA' = dA` near `p`, then `A' = A + dψ` on a ball. -/
theorem exists_primitive {O : Opens V} {p : V} (hp : p ∈ O) (hA : ∀ z ∈ O, ContDiffAt ℝ ∞ A z) (hA' : ∀ z ∈ O, ContDiffAt ℝ ∞ A' z)
    (hc : curvature A' =ᶠ[𝓝 p] curvature A) :
    ∃ r > 0, Metric.ball p r ⊆ O ∧ ∃ ψ : V → ℝ, ∀ z ∈ Metric.ball p r, ContDiffAt ℝ ∞ ψ z ∧ A' z = A z + fderiv ℝ ψ z := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (O.isOpen.mem_nhds hp) hc)
  have hd : ∀ z ∈ Metric.ball p r, ContDiffAt ℝ ∞ (fun y => A' y - A y) z := fun z hz => (hA' z (hb hz).1).sub (hA z (hb hz).1)
  obtain ⟨ψ, hψ⟩ := (convex_ball p r).exists_forall_hasFDerivAt_of_fderiv_symmetric Metric.isOpen_ball
    (fun z hz => ((hd z hz).differentiableAt (by simp)).differentiableWithinAt) fun z hz x y => by
      have h1 := congrFun (congrFun (show curvature A' z = curvature A z from (hb hz).2) x) y
      rw [fderiv_fun_sub ((hA' z (hb hz).1).differentiableAt (by simp)) ((hA z (hb hz).1).differentiableAt (by simp))]
      simp only [curvature] at h1
      simp only [_root_.sub_apply]
      linarith
  have hsm : ContDiffOn ℝ ∞ ψ (Metric.ball p r) := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball]
    exact ⟨fun z hz => (hψ z hz).differentiableAt.differentiableWithinAt, fun z hz =>
      ((hd z hz).contDiffWithinAt).congr (fun y hy => (hψ y hy).fderiv) (hψ z hz).fderiv⟩
  exact ⟨r, hr, fun z hz => (hb hz).1, ψ, fun z hz => ⟨hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hz), by
    rw [(hψ z hz).fderiv]; abel⟩⟩

/-- A function of class `C^∞` whose differential is `0` near `y` is constant near `y`. -/
theorem eventually_eq_of_fderiv_eq_zero {f : V → ℝ} {y : V} (h : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z ∧ fderiv ℝ f z = 0) :
    ∃ r > 0, ∀ z ∈ Metric.ball y r, f z = f y := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨r, hr, fun z hz => Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball y r).isPreconnected
    (fun x hx => (hb x hx).1.differentiableWithinAt) (fun x hx => (hb x hx).2) hz (Metric.mem_ball_self hr)⟩

/-- **The field `dA` is determined by the past**, for the equation `E` on the potential, at the solution `A`: if `dv = dA` near the events before `p`, for a
solution `v` on a small `U`, then `dv = dA` near `p`. -/
def FieldDeterminedByPast (C : Causality V) (E : Equation V (V →L[ℝ] ℝ)) (A : V → V →L[ℝ] ℝ) : Prop :=
  ∀ p : V, ∀ N ∈ 𝓝 p, ∃ U : Opens V, p ∈ U ∧ (U : Set V) ⊆ N ∧ ∀ v ∈ E.Sol U,
    (∀ y, C.le U y p → y ≠ p → curvature (zeroExt U v) =ᶠ[𝓝 y] curvature A) → curvature (zeroExt U v) =ᶠ[𝓝 p] curvature A

/-- **If the field is determined by the past, the potential is determined up to gauge**, for a causality which is connected before each point. -/
theorem determinedByPast_of_connectedBefore (hA : (potentialEquation Q hQ).IsSolution A) (hF : FieldDeterminedByPast C (potentialEquation Q hQ) A)
    (hC : C.ConnectedBefore) : (gaugeAction Q hQ).DeterminedByPast C A := by
  intro p N hN
  obtain ⟨U, hpU, hUN, hU⟩ := hF p N hN
  have hAs := (potentialEquation_isSolution_iff.1 hA).1
  refine ⟨U, hpU, hUN, fun v hv O hO hPO χ hχ => ?_⟩
  have hvs : ∀ z ∈ U, ContDiffAt ℝ ∞ (zeroExt U v) z := fun z hz => (hv z hz).1
  have hχ' := (isEquiv_iff (f := zeroExt (B := ℝ) O χ) (A := A) (A' := zeroExt U v) fun x => zeroExt_of_mem (B := ℝ) x.2).1
    (by convert hχ using 2 with x; exact zeroExt_of_mem (hO x.2))
  -- a primitive near `p`
  have hcurv := hU v hv fun y hy hne => by
    have h1 : zeroExt U v =ᶠ[𝓝 y] fun z => A z + fderiv ℝ (zeroExt (B := ℝ) O χ) z := by
      filter_upwards [O.isOpen.mem_nhds (hPO y hy hne)] with z hz using (hχ' z hz).2
    refine (curvature_congr h1).trans ?_
    filter_upwards [O.isOpen.mem_nhds (hPO y hy hne)] with z hz
    exact curvature_add_fderiv_at hAs.contDiffAt (hχ' z hz).1
  obtain ⟨r, hr, hbU, ψ, hψ⟩ := exists_primitive hpU (fun z _ => hAs.contDiffAt) hvs hcurv
  -- `χ - ψ` is constant near `p`, on the past of `p`
  obtain ⟨U₂, hpU₂, hU₂b, hU₂⟩ := hC p _ (Metric.ball_mem_nhds p hr)
  have hU₂U : U₂ ≤ U := fun z hz => hbU (hU₂b hz)
  have hloc : ∀ y ∈ O ⊓ U₂, ∀ᶠ z in 𝓝 y, zeroExt (B := ℝ) O χ z - ψ z = zeroExt (B := ℝ) O χ y - ψ y := fun y hy => by
    obtain ⟨r', hr', hb'⟩ := eventually_eq_of_fderiv_eq_zero (f := fun z => zeroExt (B := ℝ) O χ z - ψ z) (y := y) (by
      filter_upwards [O.isOpen.mem_nhds hy.1, U₂.isOpen.mem_nhds hy.2] with z hz hz'
      have h1 := hχ' z hz
      have h2 := hψ z (hU₂b hz')
      refine ⟨(h1.1.differentiableAt (by simp)).sub (h2.1.differentiableAt (by simp)), ?_⟩
      rw [fderiv_fun_sub (h1.1.differentiableAt (by simp)) (h2.1.differentiableAt (by simp)), sub_eq_zero]
      exact add_left_cancel (h1.2.symm.trans h2.2))
    exact Filter.mem_of_superset (Metric.ball_mem_nhds y hr') hb'
  obtain ⟨N', hpN', hN'U₂, hconst⟩ := hU₂ (O ⊓ U₂) (fun y hy hne => ⟨hPO y (C.le_mono hU₂U hy) hne, C.le_mem_left hy⟩)
    (fun z => zeroExt (B := ℝ) O χ z - ψ z) hloc
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ y, C.le N' y p → y ≠ p → zeroExt (B := ℝ) O χ y - ψ y = k := by
    by_cases h : ∃ y, C.le N' y p ∧ y ≠ p
    · obtain ⟨y₀, h0, h1⟩ := h
      exact ⟨_, fun y hy hne => hconst y y₀ hy hne h0 h1⟩
    · push Not at h
      exact ⟨0, fun y hy hne => absurd (h y hy) hne⟩
  refine ⟨N', hN'U₂.trans hU₂U, hpN', fun x => Multiplicative.ofAdd (ψ x + k), ?_, fun y hy hne => ?_⟩
  · have := (isEquiv_iff (Q := Q) (hQ := hQ) (O := N') (χ := fun x => Multiplicative.ofAdd (ψ x + k)) (f := fun z => ψ z + k)
      (A := A) (A' := zeroExt U v) fun x => rfl).2 fun z hz =>
        ⟨(hψ z (hU₂b (hN'U₂ hz))).1.add contDiffAt_const, by
          rw [fderiv_add_const]; exact (hψ z (hU₂b (hN'U₂ hz))).2⟩
    convert this using 2 with x
    exact (zeroExt_of_mem (hU₂U (hN'U₂ x.2))).symm
  · have hyO : y ∈ O ⊓ U₂ := ⟨hPO y (C.le_mono (hN'U₂.trans hU₂U) hy) hne, C.le_mem_left (C.le_mono hN'U₂ hy)⟩
    filter_upwards [hloc y hyO] with z hz _ hzO
    rw [hk y hy hne, zeroExt_of_mem (B := ℝ) hzO] at hz
    exact (sub_eq_iff_eq_add'.1 hz).symm

/-- **The converse**: a causality for which one potential is determined by the past up to gauge is connected before each point. -/
theorem connectedBefore_of_determinedByPast (hA : (potentialEquation Q hQ).IsSolution A) (h : (gaugeAction Q hQ).DeterminedByPast C A) :
    C.ConnectedBefore := by
  intro p N hN
  obtain ⟨U, hpU, hUN, hU⟩ := h p N hN
  refine ⟨U, hpU, hUN, fun O hO c hc => ?_⟩
  have hcd : ∀ z ∈ O, ContDiffAt ℝ ∞ c z ∧ A z = A z + fderiv ℝ c z := fun z hz => by
    have h1 : c =ᶠ[𝓝 z] fun _ => c z := hc z hz
    exact ⟨contDiffAt_const.congr_of_eventuallyEq h1, by rw [h1.fderiv_eq]; simp⟩
  obtain ⟨N', hN'U, hpN', χ', hχ', hagr⟩ := hU _ (hA.restrict U) (O ⊓ U) inf_le_right (fun y hy hne => ⟨hO y hy hne, C.le_mem_left hy⟩)
    (fun x => Multiplicative.ofAdd (c x)) ((isEquiv_iff (f := c) fun x => rfl).2 fun z hz => hcd z hz.1)
  have h1 := (isEquiv_iff (f := zeroExt (B := ℝ) N' χ') fun x => zeroExt_of_mem (B := ℝ) x.2).1 hχ'
  obtain ⟨r, hr, hb⟩ := eventually_eq_of_fderiv_eq_zero (f := zeroExt (B := ℝ) N' χ') (y := p) (by
    filter_upwards [N'.isOpen.mem_nhds hpN'] with z hz
    exact ⟨(h1 z hz).1.differentiableAt (by simp), by simpa using (h1 z hz).2⟩)
  refine ⟨N' ⊓ ⟨Metric.ball p r, Metric.isOpen_ball⟩, ⟨hpN', Metric.mem_ball_self hr⟩, inf_le_left.trans hN'U, fun y y' hy hne hy' hne' => ?_⟩
  have key : ∀ y, C.le (N' ⊓ ⟨Metric.ball p r, Metric.isOpen_ball⟩) y p → y ≠ p → c y = zeroExt (B := ℝ) N' χ' p := fun y hy hne => by
    have hyN := C.le_mem_left hy
    have h2 := (hagr y (C.le_mono inf_le_left hy) hne).self_of_nhds hyN.1
      ⟨hO y (C.le_mono (inf_le_left.trans hN'U) hy) hne, hN'U hyN.1⟩
    rw [← hb y hyN.2, zeroExt_of_mem (B := ℝ) hyN.1]; exact h2.symm
  rw [key y hy hne, key y' hy' hne']

/-- **For a given field, the potential is determined by the past up to gauge if and only if the causality is connected before each point.** -/
theorem field_determinedByPast_iff {F : V → V → V → ℝ} (hA : (fieldEquation F).IsSolution A) :
    (gaugeAction _ _ : GaugeAction (fieldEquation F) (Multiplicative ℝ)).DeterminedByPast C A ↔ C.ConnectedBefore := by
  refine ⟨connectedBefore_of_determinedByPast hA, determinedByPast_of_connectedBefore hA fun p N hN => ?_⟩
  refine ⟨⟨interior N, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hN, interior_subset, fun v hv _ => ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hN)] with z hz
  exact (hv z hz).2.trans ((potentialEquation_isSolution_iff.1 hA).2 z).symm

/-- **The stabilisers**, which are the locally constant functions, are determined by the past, if there are events before each `p`, as near as one wants. -/
theorem stabiliserDeterminedByPast (hP : ∀ (U : Opens V) (p : V), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p) :
    (gaugeAction Q hQ).StabiliserDeterminedByPast C A := fun p N hN => by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨⟨Metric.ball p r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr, hb, fun χ hχ h => ?_⟩
  have h1 := (isEquiv_iff (f := zeroExt (B := ℝ) _ χ) fun x => zeroExt_of_mem (B := ℝ) x.2).1 hχ
  obtain ⟨y, hy, hne⟩ := hP ⟨Metric.ball p r, Metric.isOpen_ball⟩ p (Metric.mem_ball_self hr)
  have hy0 := (h y hy hne).self_of_nhds (C.le_mem_left hy)
  refine Eventually.of_forall fun z hz => ?_
  have h2 := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
    (fun x hx => ((h1 x hx).1.differentiableAt (by simp)).differentiableWithinAt) (fun x hx => by simpa using (h1 x hx).2) hz (C.le_mem_left hy)
  rw [zeroExt_of_mem (B := ℝ) hz, zeroExt_of_mem (B := ℝ) (C.le_mem_left hy)] at h2
  exact h2.trans hy0

/-- **The potential on the domain of dependence, up to gauge.** -/
theorem exists_gauge_of_futureDomain [FiniteDimensional ℝ V] (hC : C.CausallyArcConnected) (hL : C.SmallClosedLe) (hB : C.ConnectedBefore)
    (hP : ∀ (U : Opens V) (p : V), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p) (hF : FieldDeterminedByPast C (potentialEquation Q hQ) A)
    (hA : (potentialEquation Q hQ).IsSolution A) (hA' : (potentialEquation Q hQ).IsSolution A') {S : Set V} (hS : IsClosed S)
    (hSr : C.NotReachedAgain S) {O₀ : Opens V} (hO₀ : S ⊆ O₀) {χ₀ : V → ℝ}
    (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ (O : Opens V) (χ : V → ℝ), C.futureDomain ⊤ S ⊆ O ∧ (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A' z = A z + fderiv ℝ χ z) ∧
      ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ := by
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨O, χ, hO, hχ, hs⟩ := (determinedByPast_of_connectedBefore hA hF hB).exists_equiv hC hL (stabiliserDeterminedByPast hP) hA hA' hS hSr hO₀
    ((isEquiv_iff (χ := fun x => Multiplicative.ofAdd (χ₀ x)) (f := χ₀) fun x => rfl).2 hχ₀)
  refine ⟨O, zeroExt (B := ℝ) O χ, hO, (isEquiv_iff fun x => zeroExt_of_mem (B := ℝ) x.2).1 hχ, fun s hsS => ?_⟩
  filter_upwards [hs s hsS, O.isOpen.mem_nhds (hO (subset_futureDomain (W := ⊤) (subset_univ _) hsS)), O₀.isOpen.mem_nhds (hO₀ hsS)] with z hz hzO hz0
  rw [zeroExt_of_mem (B := ℝ) hzO]; exact hz hzO hz0

/-- **With a Cauchy surface, the potential on the whole space, up to gauge.** -/
theorem exists_gauge_of_isCauchySurface [FiniteDimensional ℝ V] (hC : C.CausallyArcConnected) (hL : C.SmallClosedLe) (hcaus : C.IsCausal)
    (hB : C.ConnectedBefore) (hB' : C.dual.ConnectedBefore) (hP : ∀ (U : Opens V) (p : V), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p)
    (hP' : ∀ (U : Opens V) (p : V), p ∈ U → ∃ y, C.le U p y ∧ y ≠ p) (hF : FieldDeterminedByPast C (potentialEquation Q hQ) A)
    (hF' : FieldDeterminedByPast C.dual (potentialEquation Q hQ) A) (hA : (potentialEquation Q hQ).IsSolution A) (hA' : (potentialEquation Q hQ).IsSolution A')
    {S : Set V} (hSc : C.IsCauchySurface S) (hJp : IsClosed (C.Jplus ⊤ S)) (hJm : IsClosed (C.Jminus ⊤ S)) {O₀ : Opens V} (hO₀ : S ⊆ O₀)
    {χ₀ : V → ℝ} (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, A' z = A z + fderiv ℝ χ z) ∧ ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ := by
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨χ, hχ, hs⟩ := (determinedByPast_of_connectedBefore hA hF hB).exists_equiv_of_isCauchySurface hC hL hcaus hSc hJp hJm
    (determinedByPast_of_connectedBefore hA hF' hB') (stabiliserDeterminedByPast hP) (stabiliserDeterminedByPast (C := C.dual) hP') hA hA' hO₀
    ((isEquiv_iff (χ := fun x => Multiplicative.ofAdd (χ₀ x)) (f := χ₀) fun x => rfl).2 hχ₀)
  have h1 := (isEquiv_iff (f := zeroExt (B := ℝ) ⊤ χ) fun x => zeroExt_of_mem (B := ℝ) x.2).1 hχ
  refine ⟨zeroExt (B := ℝ) ⊤ χ, contDiff_iff_contDiffAt.2 fun z => (h1 z trivial).1, fun z => (h1 z trivial).2, fun s hsS => ?_⟩
  filter_upwards [hs s hsS, O₀.isOpen.mem_nhds (hO₀ hsS)] with z hz hz0
  rw [zeroExt_of_mem (B := ℝ) (show z ∈ (⊤ : Opens V) from trivial)]; exact hz hz0

end Potential

/-! ### Constant cones, and static spacetimes -/

section Cones

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω K : Set V} {hΩ : IsCone Ω} {ho : IsOpen Ω} {hK : IsCone K}
  {hr : K = univ ∨ IsRegularCone K} {hcl : IsClosed (K ∪ {0})} {hΩK : Ω ⊆ K}

/-- In a convex open set, the events before `p`, without `p`, are those of `p - K`: a convex set. -/
theorem constPair_past_eq (hreg : IsRegularCone K) {U : Opens V} (hU : Convex ℝ (U : Set V)) {p : V} (hp : p ∈ U) :
    {y | (constPair Ω K hΩ ho hK hr hcl hΩK).causality.le U y p ∧ y ≠ p} = {y | y ∈ U ∧ p - y ∈ K} := by
  have h0 : (0 : V) ∉ K := fun h => by obtain ⟨l, hl⟩ := hreg; simpa using hl 0 h
  ext y
  simp only [mem_setOf_eq, constPair_le_iff_of_convex hU]
  constructor
  · rintro ⟨⟨hy, -, h | h⟩, hne⟩
    · exact ⟨hy, h⟩
    · exact absurd (sub_eq_zero.1 h).symm hne
  · exact fun ⟨hy, h⟩ => ⟨⟨hy, hp, Or.inl h⟩, fun h' => h0 (by rwa [h', sub_self] at h)⟩

/-- The same after `p`. -/
theorem constPair_future_eq (hreg : IsRegularCone K) {U : Opens V} (hU : Convex ℝ (U : Set V)) {p : V} (hp : p ∈ U) :
    {y | (constPair Ω K hΩ ho hK hr hcl hΩK).causality.le U p y ∧ y ≠ p} = {y | y ∈ U ∧ y - p ∈ K} := by
  have h0 : (0 : V) ∉ K := fun h => by obtain ⟨l, hl⟩ := hreg; simpa using hl 0 h
  ext y
  simp only [mem_setOf_eq, constPair_le_iff_of_convex hU]
  constructor
  · rintro ⟨⟨-, hy, h | h⟩, hne⟩
    · exact ⟨hy, h⟩
    · exact absurd (sub_eq_zero.1 h) hne
  · exact fun ⟨hy, h⟩ => ⟨⟨hp, hy, Or.inl h⟩, fun h' => h0 (by rwa [h', sub_self] at h)⟩

/-- They are a connected set. -/
theorem constPair_past_isPreconnected (hreg : IsRegularCone K) {U : Opens V} (hU : Convex ℝ (U : Set V)) {p : V} (hp : p ∈ U) :
    IsPreconnected {y | (constPair Ω K hΩ ho hK hr hcl hΩK).causality.le U y p ∧ y ≠ p} := by
  rw [constPair_past_eq hreg hU hp]
  refine Convex.isPreconnected fun x hx y hy a b ha hb' hab => ⟨hU hx.1 hy.1 ha hb' hab, ?_⟩
  have e : p - (a • x + b • y) = a • (p - x) + b • (p - y) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  show p - (a • x + b • y) ∈ K
  rw [e]
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab; subst hab; simpa using hy.2
  rcases hb'.eq_or_lt with rfl | hb'
  · rw [add_zero] at hab; subst hab; simpa using hx.2
  exact hK.add (hK.smul ha hx.2) (hK.smul hb' hy.2)

/-- **A constant regular cone is connected before each point**: `p - K` is convex. The half-lines are examples. -/
theorem constPair_connectedBefore (hreg : IsRegularCone K) : (constPair Ω K hΩ ho hK hr hcl hΩK).causality.ConnectedBefore := by
  refine connectedBefore_of_isPreconnected fun p N hN => ?_
  obtain ⟨r, hr', hb⟩ := Metric.mem_nhds_iff.1 hN
  exact ⟨⟨Metric.ball p r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr', hb,
    constPair_past_isPreconnected hreg (convex_ball p r) (Metric.mem_ball_self hr')⟩

/-- The same after each point. -/
theorem constPair_dual_connectedBefore (hreg : IsRegularCone K) :
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality.dual.ConnectedBefore := by
  refine connectedBefore_of_isPreconnected fun p N hN => ?_
  obtain ⟨r, hr', hb⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨⟨Metric.ball p r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr', hb, ?_⟩
  change IsPreconnected {y | (constPair Ω K hΩ ho hK hr hcl hΩK).causality.le ⟨Metric.ball p r, Metric.isOpen_ball⟩ p y ∧ y ≠ p}
  rw [constPair_future_eq hreg (convex_ball p r) (Metric.mem_ball_self hr')]
  refine Convex.isPreconnected fun x hx y hy a b ha hb' hab => ⟨convex_ball p r hx.1 hy.1 ha hb' hab, ?_⟩
  have e : (a • x + b • y) - p = a • (x - p) + b • (y - p) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  show (a • x + b • y) - p ∈ K
  rw [e]
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab; subst hab; simpa using hy.2
  rcases hb'.eq_or_lt with rfl | hb'
  · rw [add_zero] at hab; subst hab; simpa using hx.2
  exact hK.add (hK.smul ha hx.2) (hK.smul hb' hy.2)

/-- A cone which is not empty has events before each point, as near as one wants. -/
theorem constPair_exists_past (hreg : IsRegularCone K) (hne : K.Nonempty) (U : Opens V) (p : V) (hp : p ∈ U) :
    (∃ y, (constPair Ω K hΩ ho hK hr hcl hΩK).causality.le U y p ∧ y ≠ p) ∧
      ∃ y, (constPair Ω K hΩ ho hK hr hcl hΩK).causality.le U p y ∧ y ≠ p := by
  obtain ⟨r, hr', hb⟩ := Metric.isOpen_iff.1 U.isOpen p hp
  obtain ⟨v, hv⟩ := hne
  have hsm : ∀ᶠ k : ℝ in 𝓝[>] 0, p - k • v ∈ Metric.ball p r ∧ p + k • v ∈ Metric.ball p r := by
    refine nhdsWithin_le_nhds (Filter.Eventually.and ?_ ?_)
    · exact (by fun_prop : Continuous fun k : ℝ => p - k • v).continuousAt.eventually_mem
        (Metric.isOpen_ball.mem_nhds (by simpa using hr'))
    · exact (by fun_prop : Continuous fun k : ℝ => p + k • v).continuousAt.eventually_mem
        (Metric.isOpen_ball.mem_nhds (by simpa using hr'))
  obtain ⟨k, ⟨hk, hk'⟩, hk0⟩ := (hsm.and self_mem_nhdsWithin).exists
  set B : Opens V := ⟨Metric.ball p r, Metric.isOpen_ball⟩
  have h1 : p - k • v ∈ {y | (constPair Ω K hΩ ho hK hr hcl hΩK).causality.le B y p ∧ y ≠ p} := by
    rw [constPair_past_eq hreg (convex_ball p r) (Metric.mem_ball_self hr')]
    exact ⟨hk, by rw [sub_sub_cancel]; exact hK.smul hk0 hv⟩
  have h2 : p + k • v ∈ {y | (constPair Ω K hΩ ho hK hr hcl hΩK).causality.le B p y ∧ y ≠ p} := by
    rw [constPair_future_eq hreg (convex_ball p r) (Metric.mem_ball_self hr')]
    exact ⟨hk', by rw [add_sub_cancel_left]; exact hK.smul hk0 hv⟩
  exact ⟨⟨_, Precausality.le_mono _ (fun _ hz => hb hz) h1.1, h1.2⟩, _, Precausality.le_mono _ (fun _ hz => hb hz) h2.1, h2.2⟩

end Cones

section Static

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a convex open set, the relations of a static spacetime over a normed space are its cones. -/
theorem static_segment {U : Set (ℝ × F)} (hU : Convex ℝ U) {p q : ℝ × F} (hp : p ∈ U) (hq : q ∈ U) (hpq : p.1 < q.1) {L : ℝ}
    (hL : ‖q.2 - p.2‖ ≤ L * (q.1 - p.1)) : ∃ γ : ℝ → F, γ p.1 = p.2 ∧ γ q.1 = q.2 ∧ StaticCurve L U γ p.1 q.1 := by
  have hΔ : 0 < q.1 - p.1 := sub_pos.2 hpq
  set γ : ℝ → F := fun τ => p.2 + ((τ - p.1) / (q.1 - p.1)) • (q.2 - p.2)
  refine ⟨γ, by simp [γ], ?_, ⟨fun τ _ τ' _ => ?_, fun τ hτ => ?_⟩⟩
  · simp only [γ, div_self hΔ.ne', one_smul, add_sub_cancel]
  · rw [dist_eq_norm]
    simp only [γ, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    rw [show (τ - p.1) / (q.1 - p.1) - (τ' - p.1) / (q.1 - p.1) = (τ - τ') / (q.1 - p.1) by ring,
      abs_div, abs_of_pos hΔ, div_mul_eq_mul_div, div_le_iff₀ hΔ]
    calc |τ - τ'| * ‖q.2 - p.2‖ ≤ |τ - τ'| * (L * (q.1 - p.1)) := mul_le_mul_of_nonneg_left hL (abs_nonneg _)
      _ = L * |τ - τ'| * (q.1 - p.1) := by ring
  · have hs : (τ - p.1) / (q.1 - p.1) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hτ.1]) hΔ.le, (div_le_one hΔ).2 (by linarith [hτ.2])⟩
    have hmem := hU.add_smul_sub_mem hp hq hs
    convert hmem using 1
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    ring

/-- **The static causality of a normed space is the causality of the cones `‖dx‖ ≤ dt`.** -/
theorem slopePair_causality_eq_static : (slopePair F 1 1 one_pos le_rfl).causality = staticCausality F := by
  refine constPair_causality_eq (fun U hU x y ↦ ?_) (fun U hU x y ↦ ?_)
  · rw [slopeClosed_union_zero]
    constructor
    · intro h
      exact ⟨Precausality.le_mem_left _ h, Precausality.le_mem_right _ h, by
        have := staticCausality.le_top_iff.1 (Precausality.le_mono _ le_top h)
        rw [dist_comm, dist_eq_norm] at this; simpa using this⟩
    · rintro ⟨hx, hy, h⟩
      have h' : ‖y.2 - x.2‖ ≤ 1 * (y.1 - x.1) := h
      rcases (sub_nonneg.1 ((norm_nonneg _).trans (h'.trans_eq (one_mul _)))).eq_or_lt with he | hlt
      · have : x = y := Prod.ext he (by
          rw [he, sub_self, mul_zero] at h'; exact (sub_eq_zero.1 (norm_le_zero_iff.1 h')).symm)
        subst this; exact Precausality.le_refl _ hx
      · exact ⟨hlt.le, static_segment hU hx hy hlt h'⟩
  · constructor
    · intro h
      exact ⟨Precausality.lt_mem_left _ h, Precausality.lt_mem_right _ h, by
        have := staticCausality.lt_top_iff.1 (Precausality.lt_mono _ le_top h)
        rw [dist_comm, dist_eq_norm] at this; simpa [slopeOpen] using this⟩
    · rintro ⟨hx, hy, h⟩
      have h' : ‖y.2 - x.2‖ < 1 * (y.1 - x.1) := h
      rw [one_mul] at h'
      have hlt : 0 < y.1 - x.1 := (norm_nonneg _).trans_lt h'
      exact ⟨sub_pos.1 hlt, _, (div_lt_one hlt).2 h', static_segment hU hx hy (sub_pos.1 hlt)
        (L := ‖y.2 - x.2‖ / (y.1 - x.1)) (by rw [div_mul_cancel₀ _ hlt.ne'])⟩

/-- **A static spacetime over a normed space has all the properties which the theorems ask.** -/
theorem static_hypotheses (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (staticCausality F).CausallyArcConnected ∧ (staticCausality F).SmallClosedLe ∧ (staticCausality F).ConnectedBefore ∧
      (staticCausality F).dual.ConnectedBefore ∧
      (∀ (U : Opens (ℝ × F)) (p : ℝ × F), p ∈ U → ∃ y, (staticCausality F).le U y p ∧ y ≠ p) ∧
      ∀ (U : Opens (ℝ × F)) (p : ℝ × F), p ∈ U → ∃ y, (staticCausality F).le U p y ∧ y ≠ p := by
  have hreg : IsRegularCone (slopeClosed F 1) := slopeClosed_isRegular one_pos
  have hne : (slopeClosed F 1).Nonempty := ⟨(1, 0), fun h => one_ne_zero (congrArg Prod.fst h), by simp⟩
  refine ⟨staticCausality.causallyArcConnected, smallClosedLe_of_isClosed_le staticCausality.causallyArcConnected ?_
    staticCausality.stronglyCausalOpen, ?_, ?_, ?_, ?_⟩
  · simp only [staticCausality.le_top_iff]; exact _root_.isClosed_le (by fun_prop) (by fun_prop)
  all_goals rw [← slopePair_causality_eq_static]
  · exact constPair_connectedBefore hreg
  · exact constPair_dual_connectedBefore hreg
  · exact fun U p hp => (constPair_exists_past hreg hne U p hp).1
  · exact fun U p hp => (constPair_exists_past hreg hne U p hp).2

/-- Two related events at the same time are equal. -/
theorem static_eq_of_fst_eq {x y : ℝ × F} (h : (staticCausality F).le ⊤ x y) (he : x.1 = y.1) : x = y := staticLe.eq_of_fst_eq h he

/-- **An instance**: two potentials of one field, on `ℝ × F`, which are equivalent near the ball `{0} × B(x₀, r)`, are equivalent near its domain
of dependence, the cone `{t ≥ 0, ‖x - x₀‖ + t ≤ r}`, by an equivalence which is the given one near the ball. -/
theorem static_field_exists_gauge [FiniteDimensional ℝ F] [Nontrivial F] {G : ℝ × F → ℝ × F → ℝ × F → ℝ} (x₀ : F) (r : ℝ)
    {A A' : ℝ × F → ℝ × F →L[ℝ] ℝ} (hA : (fieldEquation G).IsSolution A) (hA' : (fieldEquation G).IsSolution A') {O₀ : Opens (ℝ × F)}
    (hO₀ : ({0} ×ˢ Metric.closedBall x₀ r : Set (ℝ × F)) ⊆ O₀) {χ₀ : ℝ × F → ℝ}
    (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ (O : Opens (ℝ × F)) (χ : ℝ × F → ℝ), {p : ℝ × F | 0 ≤ p.1 ∧ dist p.2 x₀ + p.1 ≤ r} ⊆ O ∧
      (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A' z = A z + fderiv ℝ χ z) ∧ ∀ s ∈ ({0} ×ˢ Metric.closedBall x₀ r : Set (ℝ × F)), χ =ᶠ[𝓝 s] χ₀ := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := static_hypotheses F
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hD := static_futureDomain_ball x₀ r (exists_dist_eq_add x₀)
  have hS : IsClosed ({0} ×ˢ Metric.closedBall x₀ r : Set (ℝ × F)) := isClosed_singleton.prod Metric.isClosed_closedBall
  have hSr : (staticCausality F).NotReachedAgain ({0} ×ˢ Metric.closedBall x₀ r) := by
    refine IsAcausal.notReachedAgain (fun x hx y hy hxy => static_eq_of_fst_eq hxy (hx.1.trans hy.1.symm)) staticCausality.isCausal ?_
    have c1 : IsClosed {p : ℝ × F | 0 ≤ p.1} := _root_.isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : ℝ × F | dist p.2 x₀ + p.1 ≤ r} := _root_.isClosed_le (by fun_prop) (by fun_prop)
    rw [hD]; exact c1.inter c2
  obtain ⟨O, χ, hO, h⟩ := exists_gauge_of_futureDomain h1 h2 h3 h5 (C := staticCausality F) (fun p N hN =>
    ⟨⟨interior N, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hN, interior_subset, fun v hv _ => by
      filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hN)] with z hz
      exact (hv z hz).2.trans ((potentialEquation_isSolution_iff.1 hA).2 z).symm⟩) hA hA' hS hSr hO₀ hχ₀
  exact ⟨O, χ, hD ▸ hO, h⟩

end Static

/-! ### The equation of Maxwell -/

section Maxwell

/-- **Maxwell's potential, for a causality which determines the field**: if the field `dA` of a solution of Maxwell's equation is determined by the
past, then two solutions equivalent near `S` are equivalent near its domain of dependence. -/
theorem maxwell_exists_gauge {n : ℕ} {C : Causality (ℝ × (Fin n → ℝ))} {A A' : ℝ × (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) →L[ℝ] ℝ}
    (hC : C.CausallyArcConnected) (hL : C.SmallClosedLe) (hB : C.ConnectedBefore) (hP : ∀ (U : Opens _) (p : _), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p)
    (hF : FieldDeterminedByPast C (maxwellEquation n) A) (hA : (maxwellEquation n).IsSolution A) (hA' : (maxwellEquation n).IsSolution A')
    {S : Set (ℝ × (Fin n → ℝ))} (hS : IsClosed S) (hSr : C.NotReachedAgain S) {O₀ : Opens _} (hO₀ : S ⊆ O₀) {χ₀ : _ → ℝ}
    (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ (O : Opens _) (χ : _ → ℝ), C.futureDomain ⊤ S ⊆ O ∧ (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A' z = A z + fderiv ℝ χ z) ∧
      ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ :=
  exists_gauge_of_futureDomain hC hL hB hP hF hA hA' hS hSr hO₀ hχ₀

/-- **In `ℝ × ℝ` the field of a solution of Maxwell's equation is locally constant**, so it is determined by the past for every causality
which has events before each `p`. -/
theorem maxwell_one_fieldDeterminedByPast {C : Causality (ℝ × (Fin 1 → ℝ))} (hP : ∀ (U : Opens _) (p : _), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p)
    {A : ℝ × (Fin 1 → ℝ) → (ℝ × (Fin 1 → ℝ)) →L[ℝ] ℝ} (hA : (maxwellEquation 1).IsSolution A) :
    FieldDeterminedByPast C (maxwellEquation 1) A := by
  -- the only component of the field
  set e : ℝ × (Fin 1 → ℝ) := (0, Pi.single 0 1) with he
  have hdec : ∀ v : ℝ × (Fin 1 → ℝ), v = v.1 • ((1, 0) : ℝ × (Fin 1 → ℝ)) + v.2 0 • e := fun v => by
    refine Prod.ext (by simp [he]) (funext fun i => ?_)
    fin_cases i; simp [he]
  have hcomp : ∀ (B : ℝ × (Fin 1 → ℝ) → (ℝ × (Fin 1 → ℝ)) →L[ℝ] ℝ) z v w,
      curvature B z v w = (v.1 * w.2 0 - v.2 0 * w.1) * curvature B z (1, 0) e := fun B z v w => by
    conv_lhs => rw [hdec v, hdec w]
    simp only [curvature, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  have hconst : ∀ B : ℝ × (Fin 1 → ℝ) → (ℝ × (Fin 1 → ℝ)) →L[ℝ] ℝ, ∀ z, ContDiffAt ℝ ∞ B z → (∀ w, fieldDivergence (curvature B) z w = 0) →
      DifferentiableAt ℝ (fun y => curvature B y (1, 0) e) z ∧ fderiv ℝ (fun y => curvature B y (1, 0) e) z = 0 := fun B z hB h => by
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ B) z := hB.fderiv_right (by simp)
    have hdiff : DifferentiableAt ℝ (fun y => curvature B y (1, 0) e) z := by
      have h1 : ∀ a b : ℝ × (Fin 1 → ℝ), DifferentiableAt ℝ (fun y => fderiv ℝ B y a b) z := fun a b =>
        ((hd.differentiableAt (by simp)).clm_apply (differentiableAt_const a)).clm_apply (differentiableAt_const b)
      exact (h1 _ _).sub (h1 _ _)
    refine ⟨hdiff, ?_⟩
    have h1 := h e
    have h2 := h (1, 0)
    have e1 : (fun y => curvature B y e e) = fun _ => 0 := by funext y; simp [curvature]
    have e2 : (fun y => curvature B y (1, 0) (1, 0)) = fun _ => 0 := by funext y; simp [curvature]
    have e3 : (fun y => curvature B y e (1, 0)) = fun y => -curvature B y (1, 0) e := by funext y; simp [curvature]
    simp only [fieldDivergence, Fin.sum_univ_one, ← he, e1, e2, e3, fderiv_fun_neg] at h1 h2
    simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, _root_.neg_apply, neg_zero, zero_add, add_zero, neg_eq_zero] at h1 h2
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hdec v, map_add, map_smul, map_smul, h1, h2]; simp
  have hA' := potentialEquation_isSolution_iff.1 hA
  intro p N hN
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨⟨Metric.ball p r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr, hb, fun v hv h => ?_⟩
  obtain ⟨y, hy, hne⟩ := hP ⟨Metric.ball p r, Metric.isOpen_ball⟩ p (Metric.mem_ball_self hr)
  have hy0 := congrFun (congrFun (h y hy hne).self_of_nhds (1, 0)) e
  have hyb : y ∈ Metric.ball p r := C.le_mem_left hy
  have key : ∀ B : ℝ × (Fin 1 → ℝ) → (ℝ × (Fin 1 → ℝ)) →L[ℝ] ℝ, (∀ z ∈ Metric.ball p r, ContDiffAt ℝ ∞ B z ∧ ∀ w, fieldDivergence (curvature B) z w = 0) →
      ∀ z ∈ Metric.ball p r, curvature B z (1, 0) e = curvature B y (1, 0) e := fun B hB z hz =>
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
      (fun x hx => (hconst B x (hB x hx).1 (hB x hx).2).1.differentiableWithinAt) (fun x hx => (hconst B x (hB x hx).1 (hB x hx).2).2) hz hyb
  filter_upwards [Metric.ball_mem_nhds p hr] with z hz
  funext a b
  rw [hcomp _ z a b, hcomp A z a b, key _ hv z hz, key A (fun x _ => ⟨hA'.1.contDiffAt, hA'.2 x⟩) z hz, hy0]

/-- **Maxwell's equation in `ℝ × ℝ`**: two solutions which are equivalent near `{t = 0}` are equivalent, by an equivalence which is the given one near `{t = 0}`. -/
theorem maxwell_one_exists_gauge {A A' : ℝ × (Fin 1 → ℝ) → (ℝ × (Fin 1 → ℝ)) →L[ℝ] ℝ} (hA : (maxwellEquation 1).IsSolution A)
    (hA' : (maxwellEquation 1).IsSolution A') {O₀ : Opens (ℝ × (Fin 1 → ℝ))} (hO₀ : {p : ℝ × (Fin 1 → ℝ) | p.1 = 0} ⊆ O₀) {χ₀ : _ → ℝ}
    (hχ₀ : ∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A' z = A z + fderiv ℝ χ₀ z) :
    ∃ χ : ℝ × (Fin 1 → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, A' z = A z + fderiv ℝ χ z) ∧ ∀ s, s.1 = 0 → χ =ᶠ[𝓝 s] χ₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := static_hypotheses (Fin 1 → ℝ)
  have hSc := staticCausality.isCauchySurface_slice (X := Fin 1 → ℝ) 0
  exact exists_gauge_of_isCauchySurface h1 h2 staticCausality.isCausal h3 h4 h5 h6 (maxwell_one_fieldDeterminedByPast h5 hA)
    (maxwell_one_fieldDeterminedByPast (C := (staticCausality (Fin 1 → ℝ)).dual) h6 hA) hA hA' hSc
    (hSc.isClosed_Jplus_of_tarentin staticCausality.tarentin h1 staticCausality.isCausal)
    (hSc.isClosed_Jminus_of_tarentin staticCausality.tarentin h1 staticCausality.isCausal) hO₀ hχ₀

end Maxwell

/-! ### The three hypotheses are necessary -/

section Trivial

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An equivalence between `A = 0` and itself is constant on each connected set of its domain. -/
theorem eq_of_fderiv_eq_zero {O : Set V} (hO : IsOpen O) {χ : V → ℝ} (h : ∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ (0 : V →L[ℝ] ℝ) = 0 + fderiv ℝ χ z)
    {Z : Set V} (hZ : IsPreconnected Z) (hZO : Z ⊆ O) {a b : V} (ha : a ∈ Z) (hb : b ∈ Z) : χ a = χ b := by
  haveI := Subtype.preconnectedSpace hZ
  have hloc : IsLocallyConstant fun x : Z => χ x := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    obtain ⟨r, hr, hr'⟩ := eventually_eq_of_fderiv_eq_zero (f := χ) (y := (x : V)) (by
      filter_upwards [hO.mem_nhds (hZO x.2)] with z hz
      exact ⟨(h z hz).1.differentiableAt (by simp), by simpa using (h z hz).2.symm⟩)
    exact (continuous_subtype_val.tendsto x).eventually (Filter.mem_of_superset (Metric.ball_mem_nhds (x : V) hr) hr')
  exact hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

theorem zero_isSolution : (fieldEquation (V := V) fun _ _ _ => 0).IsSolution fun _ => 0 :=
  potentialEquation_isSolution_iff.2 ⟨contDiff_const, fun z => by funext v w; simp [curvature]⟩

theorem zero_fieldDeterminedByPast (C : Causality V) : FieldDeterminedByPast C (fieldEquation (V := V) fun _ _ _ => 0) fun _ => 0 := fun p N hN =>
  ⟨⟨interior N, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hN, interior_subset, fun v hv _ => by
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hN)] with z hz
    exact (hv z hz).2.trans ((potentialEquation_isSolution_iff.1 zero_isSolution).2 z).symm⟩

/-- A function which is constant near each point of an open set is an equivalence between `A = 0` and itself. -/
theorem equiv_of_eventually_eq {O : Set V} {χ : V → ℝ} (h : ∀ z ∈ O, ∀ᶠ y in 𝓝 z, χ y = χ z) :
    ∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ (0 : V →L[ℝ] ℝ) = 0 + fderiv ℝ χ z := fun z hz => by
  have h1 : χ =ᶠ[𝓝 z] fun _ => χ z := h z hz
  exact ⟨contDiffAt_const.congr_of_eventuallyEq h1, by rw [h1.fderiv_eq]; simp⟩

end Trivial

/-- **`S` must not be reached again.** In `ℝ × ℝ`, with the light cones, let `S = {t = 0} ∪ {t = 1}`, `A = A' = 0`, and `χ₀ = 0` near `{t = 0}`,
`χ₀ = 1` near `{t = 1}`. All the other hypotheses of the theorem hold, and `χ₀` does not extend to `D⁺(S)`. -/
theorem not_exists_gauge_two_slices :
    let C := staticCausality ℝ
    let S : Set (ℝ × ℝ) := {p | p.1 = 0} ∪ {p | p.1 = 1}
    let A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun _ => 0
    (C.CausallyArcConnected ∧ C.SmallClosedLe ∧ (gaugeAction _ _ : GaugeAction (fieldEquation fun _ _ _ => 0) _).DeterminedByPast C A ∧
      (gaugeAction _ _ : GaugeAction (fieldEquation fun _ _ _ => 0) _).StabiliserDeterminedByPast C A ∧ IsClosed S) ∧ ¬ C.NotReachedAgain S ∧
    ∃ (O₀ : Opens (ℝ × ℝ)) (χ₀ : ℝ × ℝ → ℝ), S ⊆ O₀ ∧ (∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A z = A z + fderiv ℝ χ₀ z) ∧
      ¬ ∃ (O : Opens (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ), C.futureDomain ⊤ S ⊆ O ∧ (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A z = A z + fderiv ℝ χ z) ∧
        ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ := by
  intro C S A
  obtain ⟨h1, h2, h3, -, h5, -⟩ := static_hypotheses ℝ
  have hS : IsClosed S := (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))
  have hO₀ : IsOpen {p : ℝ × ℝ | p.1 ≠ 1 / 2} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  set χ₀ : ℝ × ℝ → ℝ := fun p => if p.1 < 1 / 2 then 0 else 1 with hχ₀
  have hSO : S ⊆ {p : ℝ × ℝ | p.1 ≠ 1 / 2} := by
    rintro p (h | h) <;> simp only [mem_setOf_eq] at h ⊢ <;> rw [h] <;> norm_num
  have heq : ∀ z ∈ {p : ℝ × ℝ | p.1 ≠ 1 / 2}, ContDiffAt ℝ ∞ χ₀ z ∧ (0 : ℝ × ℝ →L[ℝ] ℝ) = 0 + fderiv ℝ χ₀ z := by
    refine equiv_of_eventually_eq fun z hz => ?_
    rcases lt_or_gt_of_ne hz with h | h
    · filter_upwards [(isOpen_lt (by fun_prop) (by fun_prop) : IsOpen {p : ℝ × ℝ | p.1 < 1 / 2}).mem_nhds h] with y hy
      simp only [hχ₀, if_pos h, if_pos (show y.1 < 1 / 2 from hy)]
    · filter_upwards [(isOpen_lt (by fun_prop) (by fun_prop) : IsOpen {p : ℝ × ℝ | 1 / 2 < p.1}).mem_nhds h] with y hy
      simp only [hχ₀, if_neg (not_lt.2 (le_of_lt h)), if_neg (not_lt.2 (le_of_lt (show 1 / 2 < y.1 from hy)))]
  have hno : ¬ ∃ (O : Opens (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ), C.futureDomain ⊤ S ⊆ O ∧ (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A z = A z + fderiv ℝ χ z) ∧
      ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ := by
    rintro ⟨O, χ, hO, hχ, hs⟩
    have hD : {p : ℝ × ℝ | 0 ≤ p.1} ⊆ C.futureDomain ⊤ S := by
      refine Subset.trans ?_ (futureDomain_mono subset_union_left)
      rw [IsCauchySurface.futureDomain_eq h1 staticCausality.isCausal (staticCausality.isCauchySurface_slice (X := ℝ) 0)]
      exact fun p hp => ⟨(0, p.2), rfl, staticCausality.le_top_iff.2 (by simpa using hp)⟩
    have hconv : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1} := fun x hx y hy a b ha hb _ => by
      simp only [mem_setOf_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hx hy ⊢; positivity
    have h0 := eq_of_fderiv_eq_zero O.isOpen hχ hconv.isPreconnected (hD.trans hO) (a := (0, 0)) (b := (1, 0)) (by simp) (by simp)
    rw [(hs (0, 0) (Or.inl rfl)).self_of_nhds, (hs (1, 0) (Or.inr rfl)).self_of_nhds] at h0
    norm_num [hχ₀] at h0
  refine ⟨⟨h1, h2, (field_determinedByPast_iff zero_isSolution).2 h3, stabiliserDeterminedByPast h5, hS⟩, fun h => hno ?_,
    ⟨_, hO₀⟩, χ₀, hSO, heq, hno⟩
  exact exists_gauge_of_futureDomain h1 h2 h3 h5 (zero_fieldDeterminedByPast _) zero_isSolution zero_isSolution hS h (O₀ := ⟨_, hO₀⟩) hSO heq

/-! ### Without the hypothesis on the stabilisers -/

section Circle

/-- The functions `χ` which are `0` where `t < 0`, `x ≤ 0` or `x ≥ 1`, and continuous on `{t ≥ 0}`; a condition near each point. -/
def StripAt (χ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  (p.1 < 0 → χ p = 0) ∧ (p.2 ≤ 0 → χ p = 0) ∧ (1 ≤ p.2 → χ p = 0) ∧ (0 ≤ p.1 → ContinuousWithinAt χ {z | 0 ≤ z.1} p)

theorem StripAt.congr {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) (hf : StripAt f p) : StripAt g p := by
  have h0 := h.self_of_nhds
  exact ⟨fun h' => h0 ▸ hf.1 h', fun h' => h0 ▸ hf.2.1 h', fun h' => h0 ▸ hf.2.2.1 h', fun h' =>
    (hf.2.2.2 h').congr_of_eventuallyEq (h.symm.filter_mono nhdsWithin_le_nhds) h0.symm⟩

theorem StripAt.add {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : StripAt f p) (hg : StripAt g p) : StripAt (fun z => f z + g z) p :=
  ⟨fun h => by simp only [hf.1 h, hg.1 h, add_zero], fun h => by simp only [hf.2.1 h, hg.2.1 h, add_zero],
    fun h => by simp only [hf.2.2.1 h, hg.2.2.1 h, add_zero], fun h => (hf.2.2.2 h).add (hg.2.2.2 h)⟩

theorem StripAt.neg {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : StripAt f p) : StripAt (fun z => -f z) p :=
  ⟨fun h => by simp only [hf.1 h, neg_zero], fun h => by simp only [hf.2.1 h, neg_zero], fun h => by simp only [hf.2.2.1 h, neg_zero], fun h => (hf.2.2.2 h).neg⟩

theorem StripAt.zero (p : ℝ × ℝ) : StripAt (fun _ => 0) p :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => continuousWithinAt_const⟩

/-- The sheaf of these functions. -/
noncomputable def stripFunctions : Equation (ℝ × ℝ) ℝ := localEquation StripAt fun _ _ _ h hf => hf.congr h

/-- The equation: the maps with values in the circle `ℝ/ℤ` which are, near each point, the class of one of these functions. -/
noncomputable def circleEquation : Equation (ℝ × ℝ) (AddCircle (1 : ℝ)) :=
  localEquation (fun w p => ∃ χ : ℝ × ℝ → ℝ, (∀ᶠ z in 𝓝 p, StripAt χ z) ∧ w =ᶠ[𝓝 p] fun z => (χ z : AddCircle (1 : ℝ)))
    fun _ _ _ h ⟨χ, h1, h2⟩ => ⟨χ, h1, h.symm.trans h2⟩

/-- These functions act by translation on the maps with values in the circle. -/
noncomputable def circleAction : GaugeAction circleEquation (Multiplicative ℝ) where
  gauge := show Equation (ℝ × ℝ) (Multiplicative ℝ) from stripFunctions
  one_mem U p hp := (StripAt.zero p).congr (g := zeroExt (B := ℝ) U fun _ => 0) (by
    filter_upwards [U.isOpen.mem_nhds hp] with z hz
    rw [zeroExt_of_mem (B := ℝ) hz])
  mul_mem {U χ χ'} h h' p hp := (StripAt.add (h p hp) (h' p hp)).congr (g := zeroExt (B := ℝ) U (χ * χ')) (by
    filter_upwards [U.isOpen.mem_nhds hp] with z hz
    rw [zeroExt_of_mem (B := ℝ) hz, zeroExt_of_mem (B := ℝ) hz, zeroExt_of_mem (B := ℝ) hz]; rfl)
  inv_mem {U χ} h p hp := (StripAt.neg (h p hp)).congr (g := zeroExt U fun x => -(show ℝ from χ x)) (by
    filter_upwards [U.isOpen.mem_nhds hp] with z hz
    rw [zeroExt_of_mem (B := ℝ) hz, zeroExt_of_mem (B := ℝ) hz])
  act U χ w := fun x => ((show ℝ from χ x) : AddCircle (1 : ℝ)) + w x
  act_mem {U χ w} hχ hw p hp := by
    obtain ⟨f, hf, he⟩ := hw p hp
    refine ⟨fun z => zeroExt (B := ℝ) U χ z + f z, ?_, ?_⟩
    · filter_upwards [hf, U.isOpen.mem_nhds hp] with z hz hzU using (hχ z hzU).add hz
    · filter_upwards [he, U.isOpen.mem_nhds hp] with z hz hzU
      rw [zeroExt_of_mem hzU] at hz ⊢
      rw [AddCircle.coe_add, zeroExt_of_mem (B := ℝ) hzU, hz]
  act_restrict _ _ _ _ _ := rfl
  act_one _ := funext fun x => by
    show ((0 : ℝ) : AddCircle (1 : ℝ)) + _ = _
    rw [AddCircle.coe_zero, zero_add]
  act_mul {U χ χ' w} _ _ _ := funext fun x => by
    show (((show ℝ from χ x) + (show ℝ from χ' x) : ℝ) : AddCircle (1 : ℝ)) + w x = _
    rw [AddCircle.coe_add, add_assoc]

/-- The map `x mod 1`, for `t ≥ 0` and `0 < x < 1`, and `0` elsewhere. -/
noncomputable def winding (z : ℝ × ℝ) : AddCircle (1 : ℝ) := if 0 ≤ z.1 ∧ 0 < z.2 ∧ z.2 < 1 then (z.2 : AddCircle (1 : ℝ)) else 0

/-- A function with values in `ℤ` which is continuous at `y` is constant near `y`. -/
theorem eventually_eq_of_coe_eq_zero {f : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (hf : ContinuousAt f y) (h : ∀ᶠ z in 𝓝 y, (f z : AddCircle (1 : ℝ)) = 0) :
    ∀ᶠ z in 𝓝 y, f z = f y := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h.self_of_nhds
  filter_upwards [h, hf (Metric.ball_mem_nhds (f y) one_pos)] with z hz hz'
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hz
  simp only [zsmul_eq_mul, mul_one] at hm hn
  have h1 : |f z - f y| < 1 := by simpa [Real.dist_eq] using hz'
  rw [← hm, ← hn, ← Int.cast_sub, ← Int.cast_abs] at h1
  have h2 : |n - m| < 1 := by exact_mod_cast h1
  rw [← hm, ← hn, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)]

/-- It is a solution: near `x = 1`, it is the class of `x - 1`. -/
theorem winding_isSolution : circleEquation.IsSolution winding := by
  refine localEquation_isSolution_iff.2 fun p => ?_
  have hc : IsOpen {z : ℝ × ℝ | z.2 < 1} := isOpen_lt (by fun_prop) (by fun_prop)
  have hc' : IsOpen {z : ℝ × ℝ | 0 < z.2} := isOpen_lt (by fun_prop) (by fun_prop)
  rcases lt_or_ge p.2 1 with h | h
  · refine ⟨fun z => if 0 ≤ z.1 then max z.2 0 else 0, ?_, ?_⟩
    · filter_upwards [hc.mem_nhds h] with z hz
      refine ⟨fun h' => if_neg (not_le.2 h'), fun h' => ?_, fun h' => absurd hz (not_lt.2 h'), fun h' => ?_⟩
      · simp only [max_eq_right h', ite_self]
      · exact ((by fun_prop : Continuous fun z : ℝ × ℝ => max z.2 0).continuousWithinAt).congr (fun y hy => if_pos hy) (if_pos h')
    · filter_upwards [hc.mem_nhds h] with z hz
      have hz1 : z.2 < 1 := hz
      by_cases h1 : 0 ≤ z.1 <;> by_cases h2 : 0 < z.2 <;> simp only [winding, h1, h2, hz1, and_true, and_false, if_true, if_false]
      · rw [max_eq_left h2.le]
      · rw [max_eq_right (not_lt.1 h2)]; rfl
      · rfl
      · rfl
  · refine ⟨fun z => if 0 ≤ z.1 then min (z.2 - 1) 0 else 0, ?_, ?_⟩
    · filter_upwards [hc'.mem_nhds (zero_lt_one.trans_le h)] with z hz
      refine ⟨fun h' => if_neg (not_le.2 h'), fun h' => absurd hz (not_lt.2 h'), fun h' => ?_, fun h' => ?_⟩
      · simp only [min_eq_right (sub_nonneg.2 h'), ite_self]
      · exact ((by fun_prop : Continuous fun z : ℝ × ℝ => min (z.2 - 1) 0).continuousWithinAt).congr (fun y hy => if_pos hy) (if_pos h')
    · filter_upwards [hc'.mem_nhds (zero_lt_one.trans_le h)] with z hz
      have hz1 : 0 < z.2 := hz
      by_cases h1 : 0 ≤ z.1 <;> by_cases h2 : z.2 < 1 <;> simp only [winding, h1, h2, hz1, and_true, and_false, if_true, if_false]
      · rw [min_eq_left (by linarith), AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      · rw [min_eq_right (by linarith)]; rfl
      · rfl
      · rfl

/-- An equivalence between `0` and `w` is a lift of `w`. -/
theorem isEquiv_circle_iff {O : Opens (ℝ × ℝ)} {χ : O → Multiplicative ℝ} {f : ℝ × ℝ → ℝ} {w : O → AddCircle (1 : ℝ)} (hf : ∀ x : O, f x = χ x) :
    circleAction.IsEquiv O χ (fun _ => 0) w ↔ ∀ z (hz : z ∈ O), StripAt f z ∧ (f z : AddCircle (1 : ℝ)) = w ⟨z, hz⟩ := by
  have h1 : ∀ z ∈ O, zeroExt (B := ℝ) O χ =ᶠ[𝓝 z] f := fun z hz => by
    filter_upwards [O.isOpen.mem_nhds hz] with y hy
    rw [zeroExt_of_mem (B := ℝ) hy]; exact (hf ⟨y, hy⟩).symm
  have h2 : ∀ x : O, circleAction.act O χ (fun _ => 0) x = (f x : AddCircle (1 : ℝ)) := fun x => by
    show ((show ℝ from χ x) : AddCircle (1 : ℝ)) + 0 = _
    rw [add_zero, hf x]
  constructor
  · rintro ⟨h3, h4⟩ z hz
    exact ⟨StripAt.congr (h1 z hz) (h3 z hz), by rw [← h2 ⟨z, hz⟩, h4]⟩
  · exact fun h => ⟨fun z hz => (h z hz).1.congr (h1 z hz).symm, funext fun x => (h2 x).trans (h x x.2).2⟩

/-- The solution `0` is determined by the past, up to these changes of gauge. -/
theorem circle_determinedByPast : circleAction.DeterminedByPast (staticCausality ℝ) fun _ => 0 := by
  intro p N hN
  obtain ⟨U, hpU, hUN⟩ : ∃ U : Opens (ℝ × ℝ), p ∈ U ∧ (U : Set (ℝ × ℝ)) ⊆ N :=
    ⟨⟨interior N, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hN, interior_subset⟩
  refine ⟨U, hpU, hUN, fun v hv O hO hPO χ hχ => ?_⟩
  have hχ' := (isEquiv_circle_iff (f := zeroExt (B := ℝ) O χ) fun x => zeroExt_of_mem (B := ℝ) x.2).1 hχ
  obtain ⟨l, hl, hle⟩ := hv p hpU
  -- a small ball, on one side of each of the walls which do not contain `p`
  have hA : ∀ᶠ z in 𝓝 p, (z ∈ U ∧ StripAt l z ∧ zeroExt U v z = (l z : AddCircle (1 : ℝ))) ∧ (0 < p.1 → 0 < z.1) ∧ (0 < p.2 → 0 < z.2) ∧ (p.2 < 1 → z.2 < 1) := by
    refine ((U.isOpen.eventually_mem hpU).and (hl.and hle)).and (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
    · by_cases h : 0 < p.1
      · exact ((isOpen_lt continuous_const continuous_fst).eventually_mem h).mono fun _ hz _ => hz
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : 0 < p.2
      · exact ((isOpen_lt continuous_const continuous_snd).eventually_mem h).mono fun _ hz _ => hz
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : p.2 < 1
      · exact ((isOpen_lt continuous_snd continuous_const).eventually_mem h).mono fun _ hz _ => hz
      · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hA
  set N' : Opens (ℝ × ℝ) := ⟨Metric.ball p r, Metric.isOpen_ball⟩ with hN'
  have hpN' : p ∈ N' := Metric.mem_ball_self hr
  have hN'U : N' ≤ U := fun z hz => (hb z hz).1.1
  have hPN : ∀ y, (staticCausality ℝ).le N' y p → y ≠ p → y ∈ O := fun y hy => hPO y ((staticCausality ℝ).le_mono hN'U hy)
  -- the difference is constant on the past of `p`
  obtain ⟨k, hk, hkS⟩ : ∃ k : ℝ, (∀ y, (staticCausality ℝ).le N' y p → y ≠ p → ∀ᶠ z in 𝓝 y, z ∈ O → zeroExt (B := ℝ) O χ z = l z + k) ∧
      ((k : AddCircle (1 : ℝ)) = 0 ∧ ∀ z ∈ N', StripAt (fun z => l z + k) z) := by
    rcases le_or_gt p.1 0 with hp1 | hp1
    · refine ⟨0, fun y hy hne => ?_, by simp, fun z hz => by simpa using (hb z hz).1.2.1⟩
      have h1 : y.1 < 0 := lt_of_lt_of_le (staticCausality.fst_lt_of_le ((staticCausality ℝ).le_mono le_top hy) hne) hp1
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h1, N'.isOpen.mem_nhds ((staticCausality ℝ).le_mem_left hy)] with z hz hzN hzO
      rw [(hχ' z hzO).1.1 hz, (hb z hzN).1.2.1.1 hz, add_zero]
    · have hint : ∀ z ∈ N', z ∈ O → ((zeroExt (B := ℝ) O χ z - l z : ℝ) : AddCircle (1 : ℝ)) = 0 := fun z hz hzO => by
        rw [AddCircle.coe_sub, (hχ' z hzO).2, ← (hb z hz).1.2.2, zeroExt_of_mem (hN'U hz), sub_self]
      have hcont : ∀ {f : ℝ × ℝ → ℝ} {y : ℝ × ℝ}, StripAt f y → 0 < y.1 → ContinuousAt f y := fun hf hy =>
        (hf.2.2.2 hy.le).continuousAt (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hy) fun z hz => LT.lt.le (show (0 : ℝ) < z.1 from hz))
      have hloc : ∀ y ∈ N', y ∈ O → ∀ᶠ z in 𝓝 y, zeroExt (B := ℝ) O χ z - l z = zeroExt (B := ℝ) O χ y - l y := fun y hy hyO => by
        have hy1 := (hb y hy).2.1 hp1
        refine eventually_eq_of_coe_eq_zero (f := fun z => zeroExt (B := ℝ) O χ z - l z) ((hcont (hχ' y hyO).1 hy1).sub (hcont (hb y hy).1.2.1 hy1)) ?_
        filter_upwards [N'.isOpen.mem_nhds hy, O.isOpen.mem_nhds hyO] with z hz hzO using hint z hz hzO
      have hpre : IsPreconnected {y | (staticCausality ℝ).le N' y p ∧ y ≠ p} := by
        rw [← slopePair_causality_eq_static]
        exact constPair_past_isPreconnected (slopeClosed_isRegular one_pos) (convex_ball p r) hpN'
      haveI := Subtype.preconnectedSpace hpre
      have hlc : IsLocallyConstant fun x : {y | (staticCausality ℝ).le N' y p ∧ y ≠ p} => zeroExt (B := ℝ) O χ x - l x :=
        (IsLocallyConstant.iff_eventually_eq _).2 fun x => (continuous_subtype_val.tendsto x).eventually
          (hloc x ((staticCausality ℝ).le_mem_left x.2.1) (hPN x x.2.1 x.2.2))
      -- a point just before `p`, on its vertical
      have hy₀ : (staticCausality ℝ).le N' (p.1 - r / 2, p.2) p := by
        have hm : ((p.1 - r / 2, p.2) : ℝ × ℝ) ∈ Metric.ball p r := by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, show p.1 - r / 2 - p.1 = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith),
            max_eq_left (by linarith)]
          linarith
        rw [← slopePair_causality_eq_static]
        refine (constPair_le_iff_of_convex (convex_ball p r)).2 ⟨hm, hpN', ?_⟩
        rw [slopeClosed_union_zero]; simp; linarith
      have hne₀ : ((p.1 - r / 2, p.2) : ℝ × ℝ) ≠ p := fun h => by
        have := congrArg Prod.fst h; simp only at this; linarith
      set y₀ : ℝ × ℝ := (p.1 - r / 2, p.2) with hy₀'
      have hy₀N : y₀ ∈ N' := (staticCausality ℝ).le_mem_left hy₀
      have hy₀O : y₀ ∈ O := hPN y₀ hy₀ hne₀
      refine ⟨zeroExt (B := ℝ) O χ y₀ - l y₀, fun y hy hne => ?_, hint y₀ hy₀N hy₀O, ?_⟩
      · filter_upwards [hloc y ((staticCausality ℝ).le_mem_left hy) (hPN y hy hne)] with z hz _
        have := hlc.apply_eq_of_preconnectedSpace ⟨y, hy, hne⟩ ⟨y₀, hy₀, hne₀⟩
        simp only at this
        rw [← this, ← hz]; ring
      · by_cases h : 0 < p.2 ∧ p.2 < 1
        · intro z hz
          have h1 := hb z hz
          refine ⟨fun h' => absurd (h1.2.1 hp1) (not_lt.2 h'.le), fun h' => absurd (h1.2.2.1 h.1) (not_lt.2 h'),
            fun h' => absurd (h1.2.2.2 h.2) (not_lt.2 h'), fun h' => (h1.1.2.1.2.2.2 h').add continuousWithinAt_const⟩
        · have hk0 : zeroExt (B := ℝ) O χ y₀ - l y₀ = 0 := by
            have h1 := (hχ' y₀ hy₀O).1
            have h2 := (hb y₀ hy₀N).1.2.1
            rcases not_and_or.1 h with h | h
            · rw [h1.2.1 (not_lt.1 h), h2.2.1 (not_lt.1 h), sub_zero]
            · rw [h1.2.2.1 (not_lt.1 h), h2.2.2.1 (not_lt.1 h), sub_zero]
          intro z hz
          rw [hk0]; simpa using (hb z hz).1.2.1
  refine ⟨N', hN'U, hpN', fun x => Multiplicative.ofAdd (l x + k), ?_, fun y hy hne => ?_⟩
  · refine (isEquiv_circle_iff (f := fun z => l z + k) fun x => rfl).2 fun z hz => ⟨hkS.2 z hz, ?_⟩
    rw [AddCircle.coe_add, hkS.1, add_zero, ← (hb z hz).1.2.2, zeroExt_of_mem (hN'U hz)]
  · filter_upwards [hk y hy hne] with z hz _ hzO
    have := hz hzO
    rw [zeroExt_of_mem (B := ℝ) hzO] at this
    exact this.symm

/-- **The hypothesis on the stabilisers is necessary.** In `ℝ × ℝ`, with the light cones and `S = {t = -1}`, which is a Cauchy surface: the solution `0`
is determined by the past up to gauge; `winding` is a solution, equal to `0` near `S`, and it is not equivalent to `0` on a neighbourhood of `D⁺(S)`. -/
theorem not_exists_equiv_winding :
    let C := staticCausality ℝ
    let S : Set (ℝ × ℝ) := {p | p.1 = -1}
    (C.CausallyArcConnected ∧ C.SmallClosedLe ∧ circleAction.DeterminedByPast C (fun _ => 0) ∧ circleEquation.IsSolution (fun _ => 0) ∧
      circleEquation.IsSolution winding ∧ IsClosed S ∧ C.NotReachedAgain S ∧ ∀ s ∈ S, winding =ᶠ[𝓝 s] fun _ => 0) ∧
    ¬ circleAction.StabiliserDeterminedByPast C (fun _ => 0) ∧
    ¬ ∃ (O : Opens (ℝ × ℝ)) (χ : O → Multiplicative ℝ), C.futureDomain ⊤ S ⊆ O ∧ circleAction.IsEquiv O χ (fun _ => 0) fun x => winding x := by
  intro C S
  obtain ⟨h1, h2, -⟩ := static_hypotheses ℝ
  have hSc : C.IsCauchySurface S := staticCausality.isCauchySurface_slice (X := ℝ) (-1)
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have hSr : C.NotReachedAgain S := hSc.notReachedAgain h1 staticCausality.isCausal
    (hSc.isClosed_Jplus_of_tarentin staticCausality.tarentin h1 staticCausality.isCausal)
  have h0 : circleEquation.IsSolution fun _ => 0 := localEquation_isSolution_iff.2 fun p =>
    ⟨fun _ => 0, Eventually.of_forall StripAt.zero, Eventually.of_forall fun _ => rfl⟩
  have hO₀ : IsOpen {z : ℝ × ℝ | z.1 < 0} := isOpen_lt (by fun_prop) (by fun_prop)
  have hSO : S ⊆ {z : ℝ × ℝ | z.1 < 0} := fun z hz => by
    have : z.1 = -1 := hz
    show z.1 < 0
    linarith
  have hw0 : ∀ z ∈ {z : ℝ × ℝ | z.1 < 0}, winding z = 0 := fun z hz => if_neg fun h => absurd h.1 (not_le.2 hz)
  have hno : ¬ ∃ (O : Opens (ℝ × ℝ)) (χ : O → Multiplicative ℝ), C.futureDomain ⊤ S ⊆ O ∧
      circleAction.IsEquiv O χ (fun _ => 0) fun x => winding x := by
    rintro ⟨O, χ, hO, hχ⟩
    have hχ' := (isEquiv_circle_iff (f := zeroExt (B := ℝ) O χ) fun x => zeroExt_of_mem (B := ℝ) x.2).1 hχ
    have hD : ∀ x : ℝ, ((1, x) : ℝ × ℝ) ∈ O := fun x => hO (by
      rw [IsCauchySurface.futureDomain_eq h1 staticCausality.isCausal hSc]
      exact ⟨(-1, x), rfl, staticCausality.le_top_iff.2 (by simp)⟩)
    set f : ℝ → ℝ := fun x => zeroExt (B := ℝ) O χ (1, x) with hf
    have hcont : ∀ x, ContinuousAt (zeroExt (B := ℝ) O χ) (1, x) := fun x =>
      ((hχ' _ (hD x)).1.2.2.2 zero_le_one).continuousAt
        (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds (show (0 : ℝ) < ((1, x) : ℝ × ℝ).1 from one_pos)) fun z hz =>
          LT.lt.le (show (0 : ℝ) < z.1 from hz))
    have hval : ∀ x ∈ Icc (0 : ℝ) 1, ((f x - x : ℝ) : AddCircle (1 : ℝ)) = 0 := fun x hx => by
      have h3 : (f x : AddCircle (1 : ℝ)) = winding (1, x) := (hχ' _ (hD x)).2
      rw [AddCircle.coe_sub, h3]
      rcases hx.1.eq_or_lt with rfl | h
      · simp [winding]
      rcases hx.2.eq_or_lt with rfl | h'
      · rw [AddCircle.coe_period]; simp [winding]
      · simp [winding, h, h']
    have hfc : ContinuousOn (fun x => f x - x) (Icc 0 1) := fun x _ =>
      (((hcont x).comp (f := fun x : ℝ => ((1, x) : ℝ × ℝ)) (by fun_prop)).sub continuousAt_id).continuousWithinAt
    have hf0 : f 0 = 0 := (hχ' _ (hD 0)).1.2.1 le_rfl
    have hf1 : f 1 = 0 := (hχ' _ (hD 1)).1.2.2.1 le_rfl
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc' zero_le_one hfc
      (show (-1 / 2 : ℝ) ∈ Icc (f 1 - 1) (f 0 - 0) by rw [hf0, hf1]; constructor <;> norm_num)
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (hval x hx)
    simp only [zsmul_eq_mul, mul_one] at hn hx'
    rw [hx'] at hn
    have h3 : (2 * n : ℝ) = -1 := by linarith
    have h4 : 2 * n = -1 := by exact_mod_cast h3
    omega
  refine ⟨⟨h1, h2, circle_determinedByPast, h0, winding_isSolution, hS, hSr, fun s hs => ?_⟩, fun hst => hno ?_, hno⟩
  · filter_upwards [hO₀.mem_nhds (hSO hs)] with z hz using hw0 z hz
  · obtain ⟨O, χ, hO, hχ, -⟩ := circle_determinedByPast.exists_equiv h1 h2 hst h0 winding_isSolution hS hSr (O₀ := ⟨_, hO₀⟩) hSO
      (χ₀ := fun _ => Multiplicative.ofAdd (0 : ℝ))
      ((isEquiv_circle_iff (f := fun _ => 0) fun x => rfl).2 fun z hz => ⟨StripAt.zero z, by rw [hw0 z hz]; rfl⟩)
    exact ⟨O, χ, hO, hχ⟩

end Circle

/-! ### Without the hypothesis « `≤` is locally closed » -/

section Leaves

/-- A signal goes along the leaves: the verticals in `{x ≤ 0}`, and the lines `x + t = const.` in `{x > 0}`, which stop at the wall `{x = 0}`. -/
def LeafRel (x y : ℝ × ℝ) : Prop := x.1 ≤ y.1 ∧ ((x.2 ≤ 0 ∧ y.2 = x.2) ∨ (0 < x.2 ∧ 0 < y.2 ∧ x.2 + x.1 = y.2 + y.1))

theorem LeafRel.trans {x y z : ℝ × ℝ} (h : LeafRel x y) (h' : LeafRel y z) : LeafRel x z := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  refine ⟨h1.trans h1', ?_⟩
  rcases h2 with ⟨a, b⟩ | ⟨a, b, c⟩ <;> rcases h2' with ⟨a', b'⟩ | ⟨a', b', c'⟩
  · exact Or.inl ⟨a, b'.trans b⟩
  · exact absurd a' (not_lt.2 (b.symm ▸ a))
  · exact absurd b (not_lt.2 a')
  · exact Or.inr ⟨a, b', c.trans c'⟩

/-- The precausality: `x ≤_U y` if `x, y ∈ U` are on one leaf, in this order; `≪` is empty. -/
def leafOrder : Precausality (ℝ × ℝ) where
  le U x y := x ∈ U ∧ y ∈ U ∧ LeafRel x y
  lt _ _ _ := False
  le_mem_left h := h.1
  le_mem_right h := h.2.1
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl {U x} hx := ⟨hx, hx, le_rfl, by
    rcases le_or_gt x.2 0 with h | h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, h, rfl⟩⟩
  le_trans h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  lt_trans h := h.elim
  le_mono h _ _ h' := ⟨h h'.1, h h'.2.1, h'.2.2⟩
  lt_mono _ _ _ h' := h'.elim

/-- **The causality of the leaves**: `x ≤_U y` if one goes from `x` to `y` along a leaf in `U`. -/
def leafCausality : Causality (ℝ × ℝ) where
  toPrecausality := leafOrder.byCurves
  le_of_lt h := (leafOrder.lt_of_byCurves_lt h).elim
  isOpen_lt_right U x := by
    have : {y | leafOrder.byCurves.lt U x y} = ∅ := eq_empty_of_forall_notMem fun y h => leafOrder.lt_of_byCurves_lt h
    rw [this]; exact isOpen_empty
  isOpen_lt_left U x := by
    have : {y | leafOrder.byCurves.lt U y x} = ∅ := eq_empty_of_forall_notMem fun y h => leafOrder.lt_of_byCurves_lt h
    rw [this]; exact isOpen_empty
  glues := leafOrder.byCurves_glues

theorem leafCausality_causallyArcConnected : leafCausality.CausallyArcConnected :=
  leafCausality.causallyArcConnected_iff_toPrecausality.2 leafOrder.byCurves_causallyArcConnected

theorem leafRel_of_le {U : Opens (ℝ × ℝ)} {x y : ℝ × ℝ} (h : leafCausality.le U x y) : LeafRel x y := (leafOrder.le_of_byCurves_le h).2.2

/-- A continuous map which goes along the leaves is a causal curve. -/
theorem leaf_curveOn {U : Opens (ℝ × ℝ)} {c : ℝ → ℝ × ℝ} {a b : ℝ} (hc : ContinuousOn c (Icc a b)) (hU : MapsTo c (Icc a b) U)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → LeafRel (c s) (c t)) : leafCausality.CausalCurveOn U c a b :=
  ((curveOn_restrict_iff (T := LeafRel) (fun _ _ _ => LeafRel.trans)).2 ⟨hc, hU, h⟩ : CurveOn leafOrder.le U c a b).curveOn_joined leafOrder.isRelFamily_le

/-- On a convex open set, the relation is that of the leaves. -/
theorem leaf_le_iff_of_convex {U : Opens (ℝ × ℝ)} (hU : Convex ℝ (U : Set (ℝ × ℝ))) {x y : ℝ × ℝ} :
    leafCausality.le U x y ↔ x ∈ U ∧ y ∈ U ∧ LeafRel x y := by
  refine ⟨fun h => leafOrder.le_of_byCurves_le h, fun ⟨hx, hy, h⟩ => ?_⟩
  have h1 : leafCausality.CausalCurveOn U (fun t : ℝ => x + t • (y - x)) 0 1 := by
    refine leaf_curveOn (by fun_prop) (fun t ht => hU.add_smul_sub_mem hx hy ht) fun s hs t ht hst => ?_
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.2 hst.le) (sub_nonneg.2 h1)]
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.snd_add, Prod.smul_snd, Prod.snd_sub]
      rcases h2 with ⟨a, b⟩ | ⟨a, b, c⟩
      · rw [b]; exact Or.inl ⟨by simpa using a, by ring⟩
      · refine Or.inr ⟨?_, ?_, by linear_combination (t - s) * c⟩
        · rcases hs.1.eq_or_lt with rfl | h
          · simpa using a
          · nlinarith [mul_pos h b, mul_nonneg (sub_nonneg.2 hs.2) a.le]
        · rcases ht.1.eq_or_lt with rfl | h
          · simpa using a
          · nlinarith [mul_pos h b, mul_nonneg (sub_nonneg.2 ht.2) a.le]
  have h2 := h1.le_of_le le_rfl zero_le_one le_rfl
  simpa using h2

/-- The leaf of `p`, by the time. -/
noncomputable def leaf (p : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := (s, p.2 + (if p.2 ≤ 0 then 0 else p.1 - s))

theorem continuous_leaf (p : ℝ × ℝ) : Continuous (leaf p) := by
  unfold leaf; by_cases h : p.2 ≤ 0
  · simp only [if_pos h]; fun_prop
  · simp only [if_neg h]; fun_prop

theorem eq_leaf_of_leafRel {p y : ℝ × ℝ} (h : LeafRel y p ∨ LeafRel p y) : y = leaf p y.1 ∧ (p.2 ≤ 0 ∨ y.1 < p.1 + p.2) := by
  rcases h with ⟨h1, ⟨a, b⟩ | ⟨a, b, c⟩⟩ | ⟨h1, ⟨a, b⟩ | ⟨a, b, c⟩⟩
  · have h2 : p.2 ≤ 0 := b.symm ▸ a
    exact ⟨Prod.ext rfl (by simp only [leaf, if_pos h2, add_zero]; exact b.symm), Or.inl h2⟩
  · exact ⟨Prod.ext rfl (by simp only [leaf, if_neg (not_le.2 b)]; linarith), Or.inr (by linarith)⟩
  · exact ⟨Prod.ext rfl (by simp [leaf, a, b]), Or.inl a⟩
  · exact ⟨Prod.ext rfl (by simp only [leaf, if_neg (not_le.2 a)]; linarith), Or.inr (by linarith)⟩

theorem leafRel_leaf {p : ℝ × ℝ} {s t : ℝ} (hst : s ≤ t) (ht : p.2 ≤ 0 ∨ t < p.1 + p.2) : LeafRel (leaf p s) (leaf p t) := by
  refine ⟨hst, ?_⟩
  by_cases h : p.2 ≤ 0
  · exact Or.inl (by simp [leaf, h])
  · have := ht.resolve_left h
    simp only [leaf, if_neg h]
    exact Or.inr ⟨by linarith, by linarith, by ring⟩

/-- The leaf of `p` is a causal curve. -/
theorem leaf_causalCurveIn (p : ℝ × ℝ) : leafCausality.CausalCurveIn ⊤ {s | p.2 ≤ 0 ∨ s < p.1 + p.2} (leaf p) := by
  refine ⟨⟨p.1, ?_⟩, ⟨fun x _ y hy z hz => hy.imp id fun h => hz.2.trans_lt h⟩, fun a _ b hb => ?_⟩
  · rcases le_or_gt p.2 0 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · exact leaf_curveOn (continuous_leaf p).continuousOn (fun _ _ => trivial) fun s _ t ht hst =>
      leafRel_leaf hst.le (hb.imp id fun h => ht.2.trans_lt h)

/-- What is before `p` in a convex open set, without `p`, is a segment of its leaf. -/
theorem leaf_past_eq {U : Opens (ℝ × ℝ)} (hU : Convex ℝ (U : Set (ℝ × ℝ))) {p : ℝ × ℝ} (hp : p ∈ U) :
    {y | leafCausality.le U y p ∧ y ≠ p} = {y | y ∈ U ∧ y.1 < p.1 ∧ y.2 = p.2 + (if p.2 ≤ 0 then 0 else p.1 - y.1)} := by
  have hself : leaf p p.1 = p := Prod.ext rfl (by simp [leaf])
  ext y
  simp only [mem_setOf_eq, leaf_le_iff_of_convex hU]
  constructor
  · rintro ⟨⟨hy, -, h⟩, hne⟩
    have h1 := (eq_leaf_of_leafRel (Or.inl h)).1
    refine ⟨hy, h.1.lt_of_ne fun h' => hne (by rw [h1, h', hself]), congrArg Prod.snd h1⟩
  · rintro ⟨hy, h1, h2⟩
    have h3 : y = leaf p y.1 := Prod.ext rfl h2
    refine ⟨⟨hy, hp, ?_⟩, fun h => by rw [h] at h1; exact lt_irrefl _ h1⟩
    rw [h3]
    conv_rhs => rw [← hself]
    refine leafRel_leaf h1.le ?_
    rcases le_or_gt p.2 0 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- The causality of the leaves is connected before each point. -/
theorem leaf_connectedBefore : leafCausality.ConnectedBefore := by
  refine connectedBefore_of_isPreconnected fun p N hN => ?_
  obtain ⟨r, hr', hb⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨⟨Metric.ball p r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr', hb, ?_⟩
  rw [leaf_past_eq (convex_ball p r) (Metric.mem_ball_self hr')]
  refine Convex.isPreconnected fun x hx y hy a b ha hb' hab => ⟨convex_ball p r hx.1 hy.1 ha hb' hab, ?_, ?_⟩
  · have h1 := hx.2.1
    have h2 := hy.2.1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab; subst hab; simpa using h2
    · nlinarith [mul_pos ha (sub_pos.2 h1), mul_nonneg hb' (sub_nonneg.2 h2.le), congrArg (· * p.1) hab]
  · have h1 := hx.2.2
    have h2 := hy.2.2
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
    rw [h1, h2]
    split_ifs
    · linear_combination p.2 * hab
    · linear_combination (p.2 + p.1) * hab

/-- There are events before each point. -/
theorem leaf_exists_past (U : Opens (ℝ × ℝ)) (p : ℝ × ℝ) (hp : p ∈ U) : ∃ y, leafCausality.le U y p ∧ y ≠ p := by
  obtain ⟨r, hr', hb⟩ := Metric.isOpen_iff.1 U.isOpen p hp
  have hself : leaf p p.1 = p := Prod.ext rfl (by simp [leaf])
  have h1 : ∀ᶠ s in 𝓝[<] p.1, leaf p s ∈ Metric.ball p r := nhdsWithin_le_nhds
    ((continuous_leaf p).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (by rw [hself]; exact Metric.mem_ball_self hr')))
  obtain ⟨s, hs, hsp⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 : leaf p s ∈ {y | leafCausality.le ⟨Metric.ball p r, Metric.isOpen_ball⟩ y p ∧ y ≠ p} := by
    rw [leaf_past_eq (convex_ball p r) (Metric.mem_ball_self hr')]
    exact ⟨hs, hsp, rfl⟩
  exact ⟨_, leafCausality.le_mono (fun _ hz => hb hz) h2.1, h2.2⟩

/-- A point after the time `0` whose leaf meets `S` at the time `0` is in `D⁺(S)`, if `S` is in `{t = 0}`. -/
theorem leaf_mem_futureDomain {S : Set (ℝ × ℝ)} (hS : ∀ s ∈ S, s.1 = 0) {p : ℝ × ℝ} (hp : 0 < p.1) (h : leaf p 0 ∈ S) :
    p ∈ leafCausality.futureDomain ⊤ S := by
  have hdep : p ∈ leafCausality.dependenceDomain ⊤ S := by
    refine ⟨trivial, ?_⟩
    rintro I c hc ⟨t₀, ht₀, hcp⟩
    by_contra hno
    have hrel : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → LeafRel (c s) (c t) := fun s hs t ht hst => leafRel_of_le (hc.1.le_of_le hs ht hst)
    have hle : ∀ s ∈ I, c s = leaf p (c s).1 ∧ (p.2 ≤ 0 ∨ (c s).1 < p.1 + p.2) := fun s hs => eq_leaf_of_leafRel (by
      rcases le_total s t₀ with h' | h'
      · exact Or.inl (hcp ▸ hrel s hs t₀ ht₀ h')
      · exact Or.inr (hcp ▸ hrel t₀ ht₀ s hs h'))
    have hne : ∀ s ∈ I, (c s).1 ≠ 0 := fun s hs h' => hno ⟨c s, ⟨s, hs, rfl⟩, by rw [(hle s hs).1, h']; exact h⟩
    have hcont : ∀ s ∈ I, ∀ t ∈ I, ContinuousOn (fun t => (c t).1) (Icc s t) := fun s hs t ht =>
      continuous_fst.comp_continuousOn (CurveOn.continuousOn leafCausality.isRelFamily_le (hc.1.curve s hs t ht))
    have hpos : ∀ s ∈ I, 0 < (c s).1 := fun s hs => by
      rcases le_total s t₀ with h' | h'
      · by_contra h0
        obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc h' (hcont s hs t₀ ht₀) ⟨not_lt.1 h0, by rw [hcp]; exact hp.le⟩
        exact hne t (hc.1.ordConnected.out hs ht₀ ht) ht0
      · exact hp.trans_le (hcp ▸ (hrel t₀ ht₀ s hs h').1)
    refine hc.2 (Extensible.of_dual_reverse (extensible_of_eq_comp_monotoneOn (C := leafCausality.dual) (γ := fun t => leaf p (-t))
      (h := fun t => -(c (-t)).1) (t' := 0) (leaf_causalCurveIn p).reverse hc.1.reverse ?_ ?_ ?_ ?_ ?_ ?_ ?_))
    · intro s hs t ht hst
      exact neg_le_neg (hrel (-t) ht (-s) hs (neg_le_neg hst)).1
    · have h1 : ContinuousOn c I := hc.1.continuousOn_interval
      exact (continuous_fst.comp_continuousOn (h1.comp continuous_neg.continuousOn fun t ht => ht)).neg
    · intro t ht
      show p.2 ≤ 0 ∨ - -(c (-t)).1 < p.1 + p.2
      rw [neg_neg]; exact (hle (-t) ht).2
    · intro t ht
      simp only [neg_neg]; exact (hle (-t) ht).1.symm
    · show p.2 ≤ 0 ∨ -(0 : ℝ) < p.1 + p.2
      rcases le_or_gt p.2 0 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by linarith)
    · intro t ht
      exact neg_nonpos.2 (hpos (-t) ht).le
    · intro t ht h'
      rw [neg_zero] at h'
      exact hne (-t) ht (by rw [← h']; rfl)
  rcases dependenceDomain_subset_union hdep with h' | h'
  · exact h'
  · obtain ⟨s, hs, hsp⟩ := futureDomain_subset_Jplus (C := leafCausality.dual) h'
    have h1 : LeafRel p s := leafRel_of_le hsp
    exact absurd h1.1 (not_le.2 (by rw [hS s hs]; exact hp))

/-- **« `≤` is locally closed » is necessary.** In `ℝ × ℝ`, with the causality of the leaves, let `S = {(0, 0)} ∪ {(0, x) : x ≥ 1}`, an acausal
closed set, `A = A' = 0`, and `χ₀ = 0` near `(0, 0)`, `χ₀ = 1` near the other points. All the other hypotheses hold, and `χ₀` does not extend to
`D⁺(S)`: at `(1, 0)`, the events which come from `(0, 0)` and those which come from the half-line are as near as one wants. -/
theorem not_exists_gauge_leaves :
    let C := leafCausality
    let S : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ (p.2 = 0 ∨ 1 ≤ p.2)}
    let A : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun _ => 0
    (C.CausallyArcConnected ∧ (gaugeAction _ _ : GaugeAction (fieldEquation fun _ _ _ => 0) _).DeterminedByPast C A ∧
      (gaugeAction _ _ : GaugeAction (fieldEquation fun _ _ _ => 0) _).StabiliserDeterminedByPast C A ∧ IsClosed S ∧ C.IsAcausal S ∧
      C.NotReachedAgain S) ∧ ¬ C.SmallClosedLe ∧
    ∃ (O₀ : Opens (ℝ × ℝ)) (χ₀ : ℝ × ℝ → ℝ), S ⊆ O₀ ∧ (∀ z ∈ O₀, ContDiffAt ℝ ∞ χ₀ z ∧ A z = A z + fderiv ℝ χ₀ z) ∧
      ¬ ∃ (O : Opens (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ), C.futureDomain ⊤ S ⊆ O ∧ (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A z = A z + fderiv ℝ χ z) ∧
        ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ := by
  intro C S A
  have h1 := leafCausality_causallyArcConnected
  have hS : IsClosed S := (isClosed_eq continuous_fst continuous_const).inter
    ((isClosed_eq continuous_snd continuous_const).union (_root_.isClosed_le continuous_const continuous_snd))
  have hac : C.IsAcausal S := fun x hx y hy hxy => by
    refine Prod.ext (hx.1.trans hy.1.symm) ?_
    rcases (leafRel_of_le hxy).2 with ⟨-, h⟩ | ⟨-, -, h⟩
    · exact h.symm
    · rw [hx.1, hy.1] at h; linarith
  have hSr : C.NotReachedAgain S := fun s hs => ⟨⊤, trivial, fun y hy hys => by
    have hD : C.futureDomain ⊤ S ⊆ {p | 0 ≤ p.1} := fun p hp => by
      obtain ⟨x, hx, hxp⟩ := futureDomain_subset_Jplus hp
      have := (leafRel_of_le hxp).1
      rw [hx.1] at this; exact this
    have hy0 : 0 ≤ y.1 := closure_minimal (sdiff_subset.trans hD) (_root_.isClosed_le continuous_const continuous_fst) hy
    have hr := leafRel_of_le hys
    have hy1 : y.1 = s.1 := le_antisymm hr.1 (by rw [hs.1]; exact hy0)
    refine Prod.ext hy1 ?_
    rcases hr.2 with ⟨-, h⟩ | ⟨-, -, h⟩
    · exact h.symm
    · rw [hy1] at h; linarith⟩
  have hO₀ : IsOpen {p : ℝ × ℝ | p.2 ≠ 1 / 2} := isOpen_ne_fun continuous_snd continuous_const
  set χ₀ : ℝ × ℝ → ℝ := fun p => if p.2 < 1 / 2 then 0 else 1 with hχ₀
  have hSO : S ⊆ {p : ℝ × ℝ | p.2 ≠ 1 / 2} := by
    rintro p ⟨-, h | h⟩
    · show p.2 ≠ 1 / 2
      rw [h]; norm_num
    · show p.2 ≠ 1 / 2
      intro h'; rw [h'] at h; norm_num at h
  have heq : ∀ z ∈ {p : ℝ × ℝ | p.2 ≠ 1 / 2}, ContDiffAt ℝ ∞ χ₀ z ∧ (0 : ℝ × ℝ →L[ℝ] ℝ) = 0 + fderiv ℝ χ₀ z := by
    refine equiv_of_eventually_eq fun z hz => ?_
    rcases lt_or_gt_of_ne hz with h | h
    · filter_upwards [(isOpen_lt continuous_snd continuous_const : IsOpen {p : ℝ × ℝ | p.2 < 1 / 2}).mem_nhds h] with y hy
      simp only [hχ₀, if_pos h, if_pos (show y.2 < 1 / 2 from hy)]
    · filter_upwards [(isOpen_lt continuous_const continuous_snd : IsOpen {p : ℝ × ℝ | 1 / 2 < p.2}).mem_nhds h] with y hy
      simp only [hχ₀, if_neg (not_lt.2 (LT.lt.le h)), if_neg (not_lt.2 (LT.lt.le (show 1 / 2 < y.2 from hy)))]
  have hno : ¬ ∃ (O : Opens (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ), C.futureDomain ⊤ S ⊆ O ∧ (∀ z ∈ O, ContDiffAt ℝ ∞ χ z ∧ A z = A z + fderiv ℝ χ z) ∧
      ∀ s ∈ S, χ =ᶠ[𝓝 s] χ₀ := by
    rintro ⟨O, χ, hO, hχ, hs⟩
    have hSD : S ⊆ C.futureDomain ⊤ S := subset_futureDomain (W := ⊤) (subset_univ _)
    have hS0 : ∀ s ∈ S, s.1 = 0 := fun s hs => hs.1
    -- the vertical of `(0, 0)`
    have hZ₁ : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} ⊆ C.futureDomain ⊤ S := fun p hp => by
      rcases hp.1.eq_or_lt with h | h
      · exact hSD ⟨h.symm, Or.inl hp.2⟩
      · exact leaf_mem_futureDomain hS0 h ⟨rfl, Or.inl (by simp [leaf, hp.2])⟩
    have hc₁ : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0} := fun x hx y hy a b ha hb _ => by
      refine ⟨?_, ?_⟩
      · have h1 := hx.1
        have h2 := hy.1
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; positivity
      · simp [hx.2, hy.2]
    -- the leaves of the half-line
    have hZ₂ : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 ∧ 1 ≤ p.1 + p.2} ⊆ C.futureDomain ⊤ S := fun p hp => by
      rcases hp.1.eq_or_lt with h | h
      · exact hSD ⟨h.symm, Or.inr (by have := hp.2.2; rwa [← h, zero_add] at this)⟩
      · refine leaf_mem_futureDomain hS0 h ⟨rfl, Or.inr ?_⟩
        simp only [leaf, if_neg (not_le.2 hp.2.1), sub_zero]
        linarith [hp.2.2]
    have hc₂ : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 ∧ 1 ≤ p.1 + p.2} := by
      have a1 : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1} := convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0
      have a2 : Convex ℝ {p : ℝ × ℝ | 0 < p.2} := convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0
      have a3 : Convex ℝ {p : ℝ × ℝ | 1 ≤ p.1 + p.2} := convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear 1
      exact a1.inter (a2.inter a3)
    have e1 : χ (0, 0) = χ (1, 0) := eq_of_fderiv_eq_zero O.isOpen hχ hc₁.isPreconnected (hZ₁.trans hO) (by simp) (by simp)
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (O.isOpen.mem_nhds (hO (hZ₁ (show ((1, 0) : ℝ × ℝ) ∈ _ from ⟨zero_le_one, rfl⟩))))
    have hm : ((1, r / 2) : ℝ × ℝ) ∈ Metric.ball ((1, 0) : ℝ × ℝ) r := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr), max_eq_right (half_pos hr).le]
      linarith
    have e2 : χ (1, 0) = χ (1, r / 2) := eq_of_fderiv_eq_zero O.isOpen hχ (convex_ball _ r).isPreconnected hb (Metric.mem_ball_self hr) hm
    have e3 : χ (1, r / 2) = χ (0, 1) := eq_of_fderiv_eq_zero O.isOpen hχ hc₂.isPreconnected (hZ₂.trans hO)
      ⟨zero_le_one, half_pos hr, by simp only; linarith⟩ ⟨le_rfl, one_pos, by simp⟩
    have h0 := e1.trans (e2.trans e3)
    rw [(hs (0, 0) ⟨rfl, Or.inl rfl⟩).self_of_nhds, (hs (0, 1) ⟨rfl, Or.inr le_rfl⟩).self_of_nhds] at h0
    norm_num [hχ₀] at h0
  refine ⟨⟨h1, (field_determinedByPast_iff zero_isSolution).2 leaf_connectedBefore, stabiliserDeterminedByPast leaf_exists_past, hS, hac, hSr⟩,
    fun h => hno ?_, ⟨_, hO₀⟩, χ₀, hSO, heq, hno⟩
  exact exists_gauge_of_futureDomain h1 h leaf_connectedBefore leaf_exists_past (zero_fieldDeterminedByPast _) zero_isSolution zero_isSolution hS hSr
    (O₀ := ⟨_, hO₀⟩) hSO heq

end Leaves

end Causal.PotentialGauge
