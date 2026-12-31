import Causal.Model.ConeFieldConstant
import Causal.Dominating
import Causal.DominatingSlab.Riemannian
import Causal.Model.DominatingBridge
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Domination on a slab: examples

Target `T-loc-dominating-slab` (`programme/roadmap.toml`, DEC-386); layer 3. **No label is marked.** Lecture notes: `lectures/ett/16-dominating.tex`, `ex:too-fast`
and Exercise `ex:growing`.

* `lineField F`: the half-lines of the vector field `(1, F)` on `ℝ × E`.
* `determinedByPast_of_transport`: a criterion for the equations whose solutions are constant along curves.

**`ex:too-fast`**, namespace `TooFast`: the half-lines of `(1, x²)` on `ℝ × ℝ`, and the equation `∂ₜu + x² ∂ₓu = 0`.

| the text | theorem |
|---|---|
| the curve `x(s) = -1/(s - c)` comes from `-∞` after the time `c` | `inextensible_escape` |
| the event `(t, x)`, `t > 0`, `x < -1/t`, is on it for `c = t + 1/x ∈ ]0, t[`, and it does not meet `{t = 0}` | `escape_through` |
| the slice is not a Cauchy surface | `not_isCauchySurface_slice`, for every slice |
| `v = ψ(t + 1/x)` if `x < 0`, `0` if `x ≥ 0`, is a solution of class `C^∞` | `isSolution_wave` |
| `v` is `0` for `t ≤ 0`, near each point of `{t = 0}`, and is not `0` | `wave_eq_zero_of_nonpos`, `wave_eventuallyEq_zero_of_slice`, `wave_pos` |
| the equation is dominated by the half-lines | `determinedByPast`, `determinedByFuture`, at every solution |
| `ω` cannot be any continuous positive function | **`too_fast`**, with `ω(r) = 1 + r²` (`not_slowGrowth`) |

**`ex:growing`**, namespace `Growing`: `eventuallyEq`; `dist_zero`: the distance from `0` is `log(1 + ‖x‖)`, as in the solution of the exercise.

**Instances**: `isCauchySurface_lineField` (an ordinary differential equation of bounded growth), `isCauchySurface_linear` (`x' = x`), `isCauchySurface_strip` (`I = ]0, 1[`, `λ(t) = 1/t`),
`isCauchySurface_euclideanManifold` (a complete Riemannian manifold), `growing_example` (all the hypotheses of `Growing.eventuallyEq` and of `thm:slab` (3), but for « `v = u` near the
whole slice »).

## Hypothesis checklist

| the text | here |
|---|---|
| `ψ` of class `C^∞`, zero on `]-∞, 0]`, positive on `]0, ∞[` | mathlib's `expNegInvGlue` |
| `ex:growing`: `N = ℝⁿ`; `R > 0`; a symmetric system | ⚠ weakened: `E` of finite dimension with any norm; `R ≥ 0`; an equation at a solution `u` determined by the past |

## SCOPE (disclosed)

* `isCauchySurface_euclideanManifold` is a Euclidean space seen as a manifold (`EuclideanManifold`), so an instance of the hypotheses only: its metric is not curved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold NNReal

noncomputable section

namespace Causal

universe u

/-! ### The half-lines of a vector field `(1, F)` -/

section Line

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A tangent vector of a normed space, as a vector. -/
def tvec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (z : TangentBundle 𝓘(ℝ, V) V) : V := z.2

theorem continuous_tvec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] : Continuous (tvec : TangentBundle 𝓘(ℝ, V) V → V) :=
  continuous_snd_tangent

/-- **The half-lines of `(1, F)`**, `F` continuous: the closed cone field `{k (1, F p) : k > 0}` on `ℝ × E`. -/
def lineField (F : ℝ × E → E) (hF : Continuous F) : ClosedConeField (ℝ × E) (ℝ × E) where
  carrier := {z | 0 < (tvec z).1 ∧ (tvec z).2 = (tvec z).1 • F z.1}
  isCone p := by
    refine ⟨fun k v hk hv => ⟨mul_pos hk hv.1, ?_⟩, fun v w hv hw => ⟨add_pos hv.1 hw.1, ?_⟩⟩
    · exact (congrArg (k • ·) hv.2).trans (smul_smul _ _ _)
    · exact (congrArg₂ (· + ·) hv.2 hw.2).trans (add_smul _ _ _).symm
  full_or_regular p := Or.inr ⟨ContinuousLinearMap.fst ℝ ℝ E, fun _ hv => hv.1⟩
  isClosed := by
    have : {z : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E) | 0 < (tvec z).1 ∧ (tvec z).2 = (tvec z).1 • F z.1} ∪ zeroVec (ℝ × E) (ℝ × E) =
        {z | 0 ≤ (tvec z).1 ∧ (tvec z).2 = (tvec z).1 • F z.1} := by
      ext z
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨h1.le, h2⟩
        · have h : tvec z = 0 := h
          rw [mem_setOf_eq, h]; simp
      · rintro ⟨h1, h2⟩
        rcases h1.eq_or_lt with h | h
        · rw [← h, zero_smul] at h2
          exact Or.inr (show tvec z = 0 from Prod.ext h.symm h2)
        · exact Or.inl ⟨h, h2⟩
    rw [this]
    have h1 : Continuous fun z : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E) => F z.1 := hF.comp (FiberBundle.continuous_proj (ℝ × E) _)
    have h2 := continuous_tvec (V := ℝ × E)
    have h3 : Continuous fun z : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E) => (tvec z).1 := continuous_fst.comp h2
    exact (isClosed_le continuous_const h3).inter (isClosed_eq (continuous_snd.comp h2) (h3.smul h1))

theorem mem_lineField {F : ℝ × E → E} {hF : Continuous F} (p z : ℝ × E) :
    ⟨p, z⟩ ∈ (lineField F hF).carrier ↔ 0 < z.1 ∧ z.2 = z.1 • F p := Iff.rfl

theorem lineField_nonempty {F : ℝ × E → E} {hF : Continuous F} (p : ℝ × E) : (coneAt (lineField F hF).carrier p).Nonempty :=
  ⟨((1, F p) : ℝ × E), one_pos, (one_smul _ _).symm⟩

/-- The graph of a map of class `C¹` is an arc. -/
theorem isTimeArc_graph {S : Set (TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E))} {U : Set (ℝ × E)} {ξ ξ' : ℝ → E} {a b : ℝ} (hab : a < b)
    (hU : ∀ s ∈ Icc a b, (s, ξ s) ∈ U) (hξ : ∀ s ∈ Icc a b, ContDiffAt ℝ 1 ξ s) (hd : ∀ s ∈ Icc a b, HasDerivAt ξ (ξ' s) s)
    (hS : ∀ s ∈ Icc a b, (⟨(s, ξ s), ((1 : ℝ), ξ' s)⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E)) ∈ S) :
    IsTimeArc S U (fun s => (s, ξ s)) a b where
  lt := hab
  mem := hU
  contMDiffAt s hs := contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.prodMk (hξ s hs))
  vel_mem s hs := by
    have h : HasDerivAt (fun s => (s, ξ s)) ((1 : ℝ), ξ' s) s := (hasDerivAt_id s).prodMk (hd s hs)
    rw [vel_eq_of_hasDerivAt h]
    exact hS s hs

/-- The graph of a solution of `ξ' = F(s, ξ)` is a causal curve of the half-lines of `(1, F)`. -/
theorem le_of_solution {F : ℝ × E → E} {hF : Continuous F} {U : Opens (ℝ × E)} {ξ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hU : ∀ s ∈ Icc a b, (s, ξ s) ∈ U) (hξ : ∀ s ∈ Icc a b, ContDiffAt ℝ 1 ξ s) (hd : ∀ s ∈ Icc a b, HasDerivAt ξ (F (s, ξ s)) s)
    {P : ConePair (ℝ × E) (ℝ × E)} (hP : (lineField F hF).carrier ⊆ P.causal.carrier) :
    P.causality.le U (a, ξ a) (b, ξ b) :=
  ⟨_, a, b, (isTimeArc_graph (S := P.causal.withZero) (ξ' := fun s => F (s, ξ s)) hab hU hξ hd fun _ _ =>
    Or.inl (hP ⟨one_pos, (one_smul _ _).symm⟩)).isLipCurve, rfl, rfl⟩

end Line

/-! ### Equations of transport are determined by the past -/

/-- **A criterion**: `u` is determined by the past if near each `p`, in small open sets `U ∋ p`, the value at `z` of a solution on `U` is its value at
a point `σ z`, `σ` being continuous at `p`, with `σ p ≤_U p` and `σ p ≠ p`. -/
theorem determinedByPast_of_transport {M B : Type*} [TopologicalSpace M] {C : Causality M} {Eq : Equation M B} {u : M → B}
    (hu : Eq.IsSolution u) (h : ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∃ σ : M → M, ContinuousAt σ p ∧
      C.le U (σ p) p ∧ σ p ≠ p ∧ ∀ v ∈ Eq.Sol U, ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ U, ∃ hσ : σ z ∈ U, v ⟨z, hz⟩ = v ⟨σ z, hσ⟩) :
    C.DeterminedByPast Eq u := fun p N hN => by
  obtain ⟨U, hpU, hUN, σ, hσ, hle, hne, hv⟩ := h p N hN
  refine ⟨U, hpU, hUN, fun v hvU hy => ?_⟩
  filter_upwards [hv v hvU, hv _ (hu.restrict U), hσ.eventually (hy _ hle hne)] with z h1 h2 h3 hz
  obtain ⟨hσz, h4⟩ := h1 hz
  obtain ⟨_, h5⟩ := h2 hz
  rw [h4, h3 hσz]
  exact h5.symm

/-! ### `ex:too-fast`: the speed `x²` -/

namespace TooFast

/-- The half-lines of `(1, x²)` on `ℝ × ℝ`. -/
def cone : ClosedConeField (ℝ × ℝ) (ℝ × ℝ) := lineField (fun p => p.2 ^ 2) (by fun_prop)

/-- Their speed is at most `ω(|x|)`, with `ω(r) = 1 + r²` continuous and positive: only the integral of `1/ω` is missing. -/
theorem speed_le (p z : ℝ × ℝ) (hz : ⟨p, z⟩ ∈ cone.carrier) : 0 < z.1 ∧ ‖z.2‖ ≤ (1 + ‖p.2‖ ^ 2) * z.1 := by
  obtain ⟨h1, h2⟩ := (mem_lineField p z).1 hz
  refine ⟨h1, ?_⟩
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos h1, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs]
  nlinarith

/-- The integral of `1/(1 + r²)` is finite. -/
theorem not_slowGrowth : ¬ SlowGrowth fun r => 1 + r ^ 2 := fun h => by
  obtain ⟨R, hR⟩ := (h.diverges.eventually_gt_atTop (Real.pi / 2)).exists
  rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero] at hR
  exact absurd (Real.arctan_lt_pi_div_two R) (not_lt.2 hR.le)

/-- The curve `s ↦ (s, -1/(s - c))`, which comes from `x = -∞` just after the time `c`. -/
def escape (c s : ℝ) : ℝ × ℝ := (s, -(s - c)⁻¹)

theorem escape_eq (c s : ℝ) : (escape c s).2 = -1 / (s - c) := by rw [escape, neg_div, one_div]

/-- **The event `(t, x)`, `t > 0`, `x < -1/t`, is on the curve with `c = t + 1/x`**; we have `0 < c < t`, so this curve, which is defined after the time `c`, does not
meet `{t = 0}`. -/
theorem escape_through {t x : ℝ} (ht : 0 < t) (hx : x < -(1 / t)) : 0 < t + 1 / x ∧ t + 1 / x < t ∧ escape (t + 1 / x) t = (t, x) ∧
    ∀ s ∈ Ioi (t + 1 / x), (escape (t + 1 / x) s).1 ≠ 0 := by
  have hx0 : x < 0 := hx.trans (neg_neg_of_pos (one_div_pos.2 ht))
  have h1 : 1 / -x < t := by rw [one_div_lt (by linarith) ht]; linarith
  rw [one_div_neg_eq_neg_one_div] at h1
  have h2 := one_div_neg.2 hx0
  have hc : 0 < t + 1 / x := by linarith
  refine ⟨hc, by linarith, Prod.ext rfl ?_, fun s hs => (hc.trans hs).ne'⟩
  show -(t - (t + 1 / x))⁻¹ = x
  rw [sub_add_cancel_left, one_div, inv_neg, neg_neg, inv_inv]

theorem hasDerivAt_escape {c s : ℝ} (hs : c < s) : HasDerivAt (fun s => -(s - c)⁻¹) ((-(s - c)⁻¹) ^ 2) s := by
  have h : s - c ≠ 0 := (sub_pos.2 hs).ne'
  refine (((hasDerivAt_id s).sub_const c).inv h).neg.congr_deriv ?_
  simp only [id]
  field_simp

variable {P : ConePair (ℝ × ℝ) (ℝ × ℝ)}

/-- It is inextensible. -/
theorem inextensible_escape (hP : P.causal = cone) (c : ℝ) : P.causality.Inextensible ⊤ (Ioi c) (escape c) := by
  have hcurve : P.causality.CausalCurveIn ⊤ (Ioi c) (escape c) := by
    refine ⟨⟨c + 1, by simp⟩, ordConnected_Ioi, fun a ha b _ => ?_⟩
    rcases lt_or_ge b a with h | h
    · exact CurveOn.of_lt h
    rcases h.eq_or_lt with rfl | h
    · refine (Causality.causalCurveOn_const (C := P.causality) (p := escape c a) (W := ⊤) trivial).congr fun t ht => ?_
      rw [le_antisymm ht.2 ht.1]
    · refine (isTimeArc_graph (S := P.causal.withZero) (U := ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ))) (ξ' := fun s => (-(s - c)⁻¹) ^ 2) h (fun _ _ => trivial) (fun s hs => ?_)
        (fun s hs => hasDerivAt_escape (lt_of_lt_of_le ha hs.1)) fun s _ => Or.inl ?_).isLipCurve.curveOn
      · have h1 : s - c ≠ 0 := (sub_pos.2 (lt_of_lt_of_le ha hs.1)).ne'
        exact ((contDiffAt_id.sub contDiffAt_const).inv h1).neg
      · rw [hP]
        exact ⟨one_pos, (one_smul _ _).symm⟩
  refine Causality.inextensible_iff.2 ⟨⟨hcurve, fun h => ?_⟩, Causality.dual_pastInextensible_iff.1 ⟨hcurve.reverse, fun h => ?_⟩⟩
  · -- towards the past the position is not bounded
    obtain ⟨x, -, hx⟩ := h.exists_first ⟨c + 1, by simp⟩
    obtain ⟨t, ht, hle⟩ := hx ⟨{q | x.2 - 1 < q.2}, isOpen_lt continuous_const continuous_snd⟩ le_top (show x.2 - 1 < x.2 by linarith)
    set K := |x.2 - 1| + 1 with hK
    have hK0 : 0 < K := by positivity
    have h1 : c < min t (c + 1 / K) := lt_min ht (by have := one_div_pos.2 hK0; linarith)
    have h2 : x.2 - 1 < -(min t (c + 1 / K) - c)⁻¹ := P.causality.le_mem_right (hle _ h1 (min_le_left _ _))
    have h3 : K ≤ (min t (c + 1 / K) - c)⁻¹ := by
      rw [le_inv_comm₀ hK0 (sub_pos.2 h1), ← one_div]
      linarith [min_le_right t (c + 1 / K)]
    linarith [neg_abs_le (x.2 - 1)]
  · -- towards the future the time is not bounded
    obtain ⟨x, -, hx⟩ := h.exists_first ⟨-(c + 1), by simp⟩
    obtain ⟨t, ht, hle⟩ := hx ⟨{q | q.1 < x.1 + 1}, isOpen_lt continuous_fst continuous_const⟩ le_top (show x.1 < x.1 + 1 by linarith)
    have ht : c < -t := ht
    have h1 : min t (-(x.1 + 1)) ∈ -Ioi c := by
      show c < -min t (-(x.1 + 1))
      exact ht.trans_le (neg_le_neg (min_le_left _ _))
    have h2 : -min t (-(x.1 + 1)) < x.1 + 1 := P.causality.dual.le_mem_right (hle _ h1 (min_le_left _ _))
    linarith [min_le_right t (-(x.1 + 1))]

/-- **The slice `{t = a}` is not a Cauchy surface** for the half-lines of `(1, x²)`, for any `a`. -/
theorem not_isCauchySurface_slice (hP : P.causal = cone) (a : ℝ) : ¬ P.causality.IsCauchySurface {p | p.1 = a} := fun h => by
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsa⟩, -⟩ := h _ _ (inextensible_escape hP a)
  exact lt_irrefl a (lt_of_lt_of_eq hs hsa)

/-! #### The equation `∂ₜu + x² ∂ₓu = 0` -/

/-- **The equation `∂ₜu + x² ∂ₓu = 0`**, for the functions of class `C^∞`: near each point `u` is of class `C^∞`, and its differential
vanishes there on `(1, x²)`. -/
def equation : Equation (ℝ × ℝ) ℝ :=
  localEquation (fun u p => ContDiffAt ℝ (↑(⊤ : ℕ∞)) u p ∧ fderiv ℝ u p (1, p.2 ^ 2) = 0) fun _ _ _ h hf =>
    ⟨hf.1.congr_of_eventuallyEq h.symm, by rw [h.symm.fderiv_eq]; exact hf.2⟩

/-- On the whole plane, a solution is a function of class `C^∞` with `∂ₜu + x² ∂ₓu = 0`. -/
theorem isSolution_iff {u : ℝ × ℝ → ℝ} : equation.IsSolution u ↔ ContDiff ℝ (↑(⊤ : ℕ∞)) u ∧ ∀ p : ℝ × ℝ, fderiv ℝ u p (1, p.2 ^ 2) = 0 := by
  rw [equation, localEquation_isSolution_iff, contDiff_iff_contDiffAt]
  exact forall_and

/-- A solution is constant along the curves `ξ' = ξ²`. -/
theorem eq_along {U : Opens (ℝ × ℝ)} {v : U → ℝ} (hv : v ∈ equation.Sol U) {ξ : ℝ → ℝ} {a b : ℝ} (hU : ∀ s ∈ uIcc a b, (s, ξ s) ∈ U)
    (hd : ∀ s ∈ uIcc a b, HasDerivAt ξ (ξ s ^ 2) s) : v ⟨(a, ξ a), hU a left_mem_uIcc⟩ = v ⟨(b, ξ b), hU b right_mem_uIcc⟩ := by
  have h0 : ∀ s ∈ uIcc a b, HasDerivWithinAt (fun s => zeroExt U v (s, ξ s)) 0 (uIcc a b) s := fun s hs => by
    obtain ⟨h1, h2⟩ := hv _ (hU s hs)
    have h3 := (h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hd s hs))
    exact (h3.congr_deriv h2).hasDerivWithinAt
  have h7 := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h0 (fun _ _ => by simp)
    left_mem_uIcc right_mem_uIcc
  rw [zero_mul] at h7
  have h8 := sub_eq_zero.1 (norm_le_zero_iff.1 h7)
  rw [zeroExt_of_mem (hU b right_mem_uIcc), zeroExt_of_mem (hU a left_mem_uIcc)] at h8
  exact h8.symm

/-- The solution of `ξ' = ξ²` with the value `x` at the time `t`. -/
def flow (t x s : ℝ) : ℝ := x / (1 - (s - t) * x)

theorem flow_self (t x : ℝ) : flow t x t = x := by simp [flow]

theorem hasDerivAt_flow {t x s : ℝ} (h : 1 - (s - t) * x ≠ 0) : HasDerivAt (flow t x) (flow t x s ^ 2) s := by
  have h1 : HasDerivAt (fun s => 1 - (s - t) * x) (-x) s := by
    simpa using (((hasDerivAt_id s).sub_const t).mul_const x).const_sub 1
  refine ((hasDerivAt_const s x).div h1 h).congr_deriv ?_
  rw [flow]; field_simp; ring

/-- Near `p`, the curves stay in a given ball during a time which does not depend on the curve. -/
theorem exists_flow_mem (p : ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > 0, ∀ z : ℝ × ℝ, |z.1 - p.1| < δ → |z.2 - p.2| < ρ / 2 → ∀ s, |s - p.1| ≤ δ →
    1 - (s - z.1) * z.2 ≠ 0 ∧ (s, flow z.1 z.2 s) ∈ Metric.ball p ρ := by
  set A := |p.2| + ρ + 1 with hA
  have hA1 : 1 ≤ A := by have := abs_nonneg p.2; linarith
  have hA0 : 0 < A := by linarith
  refine ⟨min (1 / (4 * A)) (ρ / (16 * A ^ 2)), by positivity, fun z hz1 hz2 s hs => ?_⟩
  set δ := min (1 / (4 * A)) (ρ / (16 * A ^ 2)) with hδ
  have hδ1 : δ * (4 * A) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hδ2 : δ * (16 * A ^ 2) ≤ ρ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hs
  have hx : |z.2| ≤ A := by
    have := abs_sub_abs_le_abs_sub z.2 p.2
    linarith
  have hst : |s - z.1| ≤ 2 * δ := by
    have := abs_sub_le s p.1 z.1
    rw [abs_sub_comm p.1] at this
    linarith
  have h1 : |(s - z.1) * z.2| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |s - z.1| * |z.2| ≤ 2 * δ * A := mul_le_mul hst hx (abs_nonneg _) (by linarith)
      _ ≤ 1 / 2 := by linarith
  have h2 : 1 / 2 ≤ 1 - (s - z.1) * z.2 := by linarith [le_abs_self ((s - z.1) * z.2)]
  have h3 : 0 < 1 - (s - z.1) * z.2 := by linarith
  refine ⟨h3.ne', ?_⟩
  have h4 : flow z.1 z.2 s - z.2 = (s - z.1) * z.2 ^ 2 / (1 - (s - z.1) * z.2) := by
    rw [flow, eq_div_iff h3.ne', sub_mul, div_mul_cancel₀ _ h3.ne']; ring
  have h5 : |flow z.1 z.2 s - z.2| ≤ ρ / 4 := by
    rw [h4, abs_div, abs_of_pos h3, div_le_iff₀ h3, abs_mul, abs_of_nonneg (sq_nonneg z.2)]
    have h6 : z.2 ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h7 : |s - z.1| * z.2 ^ 2 ≤ 2 * δ * A ^ 2 := mul_le_mul hst h6 (sq_nonneg _) (by linarith)
    nlinarith
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  refine ⟨hs.trans_lt ?_, ?_⟩
  · have : δ * 16 ≤ ρ := le_trans (by nlinarith [mul_nonneg hδ0 (by nlinarith : (0 : ℝ) ≤ A ^ 2 - 1)]) hδ2
    show δ < ρ
    linarith
  · have := abs_sub_le (flow z.1 z.2 s) z.2 p.2
    show |flow z.1 z.2 s - p.2| < ρ
    linarith

theorem transport (p : ℝ × ℝ) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 p) : ∃ U : Opens (ℝ × ℝ), p ∈ U ∧ (U : Set (ℝ × ℝ)) ⊆ N ∧ ∃ δ > 0, ∀ s₀, |s₀ - p.1| = δ →
    ContinuousAt (fun z : ℝ × ℝ => (s₀, flow z.1 z.2 s₀)) p ∧
    (∀ s, |s - p.1| ≤ δ → (s, flow p.1 p.2 s) ∈ U ∧ 1 - (s - p.1) * p.2 ≠ 0) ∧
    ∀ v ∈ equation.Sol U, ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ U, ∃ hσ : (s₀, flow z.1 z.2 s₀) ∈ U, v ⟨z, hz⟩ = v ⟨_, hσ⟩ := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨δ, hδ, h⟩ := exists_flow_mem p hρ
  have hp : ∀ s, |s - p.1| ≤ δ → 1 - (s - p.1) * p.2 ≠ 0 ∧ (s, flow p.1 p.2 s) ∈ Metric.ball p ρ :=
    h p (by simpa using hδ) (by simpa using hρ)
  refine ⟨⟨Metric.ball p ρ, Metric.isOpen_ball⟩, Metric.mem_ball_self hρ, hball, δ, hδ, fun s₀ hs₀ => ⟨?_, fun s hs => (hp s hs).symm, fun v hv => ?_⟩⟩
  · have h1 := (hp s₀ hs₀.le).1
    exact continuousAt_const.prodMk (continuousAt_snd.div (by fun_prop) h1)
  · have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 p, |z.1 - p.1| < δ ∧ |z.2 - p.2| < ρ / 2 :=
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const) :
        IsOpen ({z : ℝ × ℝ | |z.1 - p.1| < δ} ∩ {z : ℝ × ℝ | |z.2 - p.2| < ρ / 2})).mem_nhds ⟨by simpa using hδ, by simpa using hρ⟩
    filter_upwards [h2] with z hz hzU
    have hs : ∀ s ∈ uIcc z.1 s₀, |s - p.1| ≤ δ := fun s hs => by
      rw [abs_le]
      have h3 := abs_lt.1 hz.1
      have h4 := abs_le.1 hs₀.le
      rcases mem_uIcc.1 hs with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> constructor <;> linarith
    have h5 := eq_along hv (ξ := flow z.1 z.2) (a := z.1) (b := s₀) (fun s hs' => (h z hz.1 hz.2 s (hs s hs')).2)
      fun s hs' => hasDerivAt_flow (h z hz.1 hz.2 s (hs s hs')).1
    refine ⟨(h z hz.1 hz.2 s₀ hs₀.le).2, Eq.trans ?_ h5⟩
    congr 2
    exact Prod.ext rfl (flow_self _ _).symm

theorem contDiffAt_flow {t x s : ℝ} (h : 1 - (s - t) * x ≠ 0) : ContDiffAt ℝ 1 (flow t x) s :=
  contDiffAt_const.div (by fun_prop) h

/-- **The equation is dominated by the half-lines of `(1, x²)`**: its solutions are determined by the past, -/
theorem determinedByPast (hP : P.causal = cone) {u : ℝ × ℝ → ℝ} (hu : equation.IsSolution u) : P.causality.DeterminedByPast equation u := by
  refine determinedByPast_of_transport hu fun p N hN => ?_
  obtain ⟨U, hpU, hUN, δ, hδ, h⟩ := transport p hN
  obtain ⟨h1, h2, h3⟩ := h (p.1 - δ) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ])
  refine ⟨U, hpU, hUN, _, h1, ?_, fun he => ?_, h3⟩
  · have hI : ∀ s ∈ Icc (p.1 - δ) p.1, |s - p.1| ≤ δ := fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := le_of_solution (F := fun p : ℝ × ℝ => p.2 ^ 2) (hF := by fun_prop) (P := P) (U := U) (ξ := flow p.1 p.2) (a := p.1 - δ) (b := p.1) (by linarith)
      (fun s hs => (h2 s (hI s hs)).1) (fun s hs => contDiffAt_flow (h2 s (hI s hs)).2) (fun s hs => hasDerivAt_flow (h2 s (hI s hs)).2)
      (by rw [hP]; exact Subset.rfl)
    rwa [flow_self] at this
  · have := congrArg Prod.fst he
    simp only at this
    linarith

/-- and by the future. -/
theorem determinedByFuture (hP : P.causal = cone) {u : ℝ × ℝ → ℝ} (hu : equation.IsSolution u) :
    P.causality.DeterminedByFuture equation u := by
  refine determinedByPast_of_transport (C := P.causality.dual) hu fun p N hN => ?_
  obtain ⟨U, hpU, hUN, δ, hδ, h⟩ := transport p hN
  obtain ⟨h1, h2, h3⟩ := h (p.1 + δ) (by rw [add_sub_cancel_left, abs_of_pos hδ])
  refine ⟨U, hpU, hUN, _, h1, ?_, fun he => ?_, h3⟩
  · have hI : ∀ s ∈ Icc p.1 (p.1 + δ), |s - p.1| ≤ δ := fun s hs => abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := le_of_solution (F := fun p : ℝ × ℝ => p.2 ^ 2) (hF := by fun_prop) (P := P) (U := U) (ξ := flow p.1 p.2) (a := p.1) (b := p.1 + δ) (by linarith)
      (fun s hs => (h2 s (hI s hs)).1) (fun s hs => contDiffAt_flow (h2 s (hI s hs)).2) (fun s hs => hasDerivAt_flow (h2 s (hI s hs)).2)
      (by rw [hP]; exact Subset.rfl)
    rwa [flow_self] at this
  · have := congrArg Prod.fst he
    simp only at this
    linarith

/-! #### The solution which comes from infinity -/

/-- **The solution** `v(t, x) = ψ(t + 1/x)` if `x < 0`, and `0` if `x ≥ 0`; `ψ` is of class `C^∞`, zero on `]-∞, 0]` and positive on `]0, +∞[`
(`expNegInvGlue`). -/
def wave (p : ℝ × ℝ) : ℝ := if p.2 < 0 then expNegInvGlue (p.1 + 1 / p.2) else 0

theorem wave_of_neg {p : ℝ × ℝ} (h : p.2 < 0) : wave p = expNegInvGlue (p.1 + 1 / p.2) := if_pos h

/-- `v` is zero near each point with `x ≥ 0`, -/
theorem wave_eventuallyEq_zero {p : ℝ × ℝ} (h : 0 ≤ p.2) : wave =ᶠ[𝓝 p] fun _ => 0 := by
  have hT : 0 < |p.1| + 1 := by positivity
  have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 p, z.1 < |p.1| + 1 ∧ -(1 / (|p.1| + 1)) < z.2 :=
    ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd) :
      IsOpen ({z : ℝ × ℝ | z.1 < |p.1| + 1} ∩ {z : ℝ × ℝ | -(1 / (|p.1| + 1)) < z.2})).mem_nhds
        ⟨by have := le_abs_self p.1; show p.1 < _; linarith, by have := one_div_pos.2 hT; show _ < p.2; linarith⟩
  filter_upwards [h1] with z hz
  by_cases hz2 : z.2 < 0
  · rw [wave_of_neg hz2]
    refine expNegInvGlue.zero_of_nonpos ?_
    have h2 : |p.1| + 1 < 1 / -z.2 := by
      rw [lt_one_div hT (by linarith)]; linarith [hz.2]
    rw [one_div_neg_eq_neg_one_div] at h2
    linarith [hz.1]
  · exact if_neg hz2

/-- and where `t ≤ 0`; -/
theorem wave_eq_zero_of_nonpos {p : ℝ × ℝ} (h : p.1 ≤ 0) : wave p = 0 := by
  by_cases h2 : p.2 < 0
  · rw [wave_of_neg h2]
    exact expNegInvGlue.zero_of_nonpos (by have := one_div_neg.2 h2; linarith)
  · exact if_neg h2

/-- **`v` is zero near each point of `{t = 0}`**, -/
theorem wave_eventuallyEq_zero_of_slice {p : ℝ × ℝ} (h : p.1 = 0) : wave =ᶠ[𝓝 p] fun _ => 0 := by
  rcases le_or_gt 0 p.2 with h2 | h2
  · exact wave_eventuallyEq_zero h2
  · have h1 : ContinuousAt (fun z : ℝ × ℝ => z.1 + 1 / z.2) p := continuousAt_fst.add (continuousAt_const.div continuousAt_snd h2.ne)
    have h3 : p.1 + 1 / p.2 < 0 := by rw [h, zero_add]; exact one_div_neg.2 h2
    filter_upwards [h1.eventually (Iio_mem_nhds h3)] with z hz
    by_cases hz2 : z.2 < 0
    · rw [wave_of_neg hz2]; exact expNegInvGlue.zero_of_nonpos (le_of_lt hz)
    · exact if_neg hz2

/-- and it is not zero. -/
theorem wave_pos {p : ℝ × ℝ} (h : 0 < p.1) (h' : p.2 < -(1 / p.1)) : 0 < wave p := by
  have h2 : p.2 < 0 := h'.trans (neg_neg_of_pos (one_div_pos.2 h))
  rw [wave_of_neg h2]
  refine expNegInvGlue.pos_of_pos ?_
  have h3 : 1 / -p.2 < p.1 := by rw [one_div_lt (by linarith) h]; linarith
  rw [one_div_neg_eq_neg_one_div] at h3
  linarith

/-- **`v` is a solution of class `C^∞` on the whole plane.** -/
theorem isSolution_wave : equation.IsSolution wave := by
  have key : ∀ p : ℝ × ℝ, ContDiffAt ℝ (↑(⊤ : ℕ∞)) wave p ∧ fderiv ℝ wave p (1, p.2 ^ 2) = 0 := fun p => by
    rcases le_or_gt 0 p.2 with h | h
    · have h1 := wave_eventuallyEq_zero h
      refine ⟨contDiffAt_const.congr_of_eventuallyEq h1, ?_⟩
      rw [h1.fderiv_eq]; simp
    · have h1 : wave =ᶠ[𝓝 p] fun z => expNegInvGlue (z.1 + 1 / z.2) := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const : IsOpen {z : ℝ × ℝ | z.2 < 0}).mem_nhds h] with z hz
        exact wave_of_neg hz
      have h2 : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun z : ℝ × ℝ => z.1 + 1 / z.2) p := contDiffAt_fst.add (contDiffAt_const.div contDiffAt_snd h.ne)
      have hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) expNegInvGlue := expNegInvGlue.contDiff
      refine ⟨(hψ.contDiffAt.comp p h2).congr_of_eventuallyEq h1, ?_⟩
      rw [h1.fderiv_eq]
      have h3 : HasFDerivAt (fun z : ℝ × ℝ => z.1 + 1 / z.2)
          (ContinuousLinearMap.fst ℝ ℝ ℝ + (-(p.2 ^ 2)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have h4 := (hasDerivAt_inv h.ne).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
        have h5 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).add h4
        refine h5.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        simp [one_div]
      have h6 := ((hψ.differentiable (by simp)) (p.1 + 1 / p.2)).hasDerivAt.comp_hasFDerivAt p h3
      have h7 : fderiv ℝ (fun z : ℝ × ℝ => expNegInvGlue (z.1 + 1 / z.2)) p = _ := h6.fderiv
      rw [h7]
      have h8 : p.2 ≠ 0 := h.ne
      simp [h8]
  exact isSolution_iff.2 ⟨contDiff_iff_contDiffAt.2 fun p => (key p).1, fun p => (key p).2⟩

/-- **`ex:too-fast`: the condition on `ω` cannot be removed.** The half-lines of `(1, x²)` are a closed cone field without empty fibre, whose speed is at
most `ω(|x|)`, `ω(r) = 1 + r²`. Each solution of `∂ₜu + x² ∂ₓu = 0` is determined by the past and by the future for its causality. The
solution `v` is zero near each point of `{t = 0}`, as the solution `0`, and is not `0`. So `{t = 0}` is not a Cauchy surface. -/
theorem too_fast (hP : P.causal = cone) :
    (∀ p z : ℝ × ℝ, ⟨p, z⟩ ∈ P.causal.carrier → 0 < z.1 ∧ ‖z.2‖ ≤ (1 + ‖p.2‖ ^ 2) * z.1) ∧ (∀ p, (coneAt P.causal.carrier p).Nonempty) ∧
    (∀ u, equation.IsSolution u → P.causality.DeterminedByPast equation u ∧ P.causality.DeterminedByFuture equation u) ∧
    equation.IsSolution (fun _ => 0) ∧ equation.IsSolution wave ∧ (∀ p : ℝ × ℝ, p.1 = 0 → wave =ᶠ[𝓝 p] fun _ => 0) ∧ wave ≠ (fun _ => 0) ∧
    ¬ P.causality.IsCauchySurface {p | p.1 = 0} := by
  refine ⟨fun p z hz => speed_le p z (by rwa [hP] at hz), fun p => by rw [hP]; exact lineField_nonempty p,
    fun u hu => ⟨determinedByPast hP hu, determinedByFuture hP hu⟩, isSolution_iff.2 ⟨contDiff_const, fun p => by simp⟩, isSolution_wave,
    fun p => wave_eventuallyEq_zero_of_slice, fun h => ?_, not_isCauchySurface_slice hP 0⟩
  have h1 := wave_pos (p := (2, -1)) (by norm_num) (by norm_num)
  rw [h] at h1
  exact lt_irrefl _ h1

end TooFast

/-! ### `ex:growing`: the speed `1 + ‖x‖` -/

namespace Growing

theorem hasDerivAt_log {r : ℝ} (hr : 0 ≤ r) : HasDerivAt (fun r => Real.log (1 + r)) (1 + r)⁻¹ r := by
  have := ((hasDerivAt_id r).const_add 1).log (show 1 + id r ≠ 0 by simp only [id]; linarith)
  simpa using this

theorem integral_eq {R : ℝ} (hR : 0 ≤ R) : ∫ r in (0 : ℝ)..R, (1 + r)⁻¹ = Real.log (1 + R) := by
  have h1 : ∀ r ∈ uIcc 0 R, HasDerivAt (fun r => Real.log (1 + r)) (1 + r)⁻¹ r := fun r hr => by
    rw [uIcc_of_le hR] at hr; exact hasDerivAt_log hr.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 ?_]
  · simp
  · refine ContinuousOn.intervalIntegrable fun r hr => ?_
    rw [uIcc_of_le hR] at hr
    exact ((continuousAt_const.add continuousAt_id).inv₀ (show (1 : ℝ) + r ≠ 0 by linarith [hr.1])).continuousWithinAt

/-- `ω(r) = 1 + r` grows slowly, -/
theorem slowGrowth : SlowGrowth fun r => 1 + r where
  continuousOn := by fun_prop
  pos r hr := by linarith
  diverges := by
    refine Tendsto.congr' (f₁ := fun R => Real.log (1 + R)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with R hR using (integral_eq hR).symm
    · exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)

/-- and the time to go to the distance `r` is `log(1 + r)`. -/
theorem growthTime_eq_log {r : ℝ} (hr : 0 ≤ r) : growthTime (fun r => 1 + r) r = Real.log (1 + r) := by
  rw [growthTime_eq hr, integral_eq hr]

theorem clock_one (t : ℝ) : Slab.clock (fun _ => 1) 0 t = t := by simp [Slab.clock]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The distance from `0`, for the speed `1 + ‖x‖`, is `log(1 + ‖x‖)`** (solution of `ex:growing`): at least, by the bound of the growth; at most,
by the radial run `s ↦ (eˢ - 1) x/‖x‖`. -/
theorem dist_zero [FiniteDimensional ℝ E] (x : E) :
    dist ((slowGrowth.speedFn (0 : E)).toSpace 0) ((slowGrowth.speedFn (0 : E)).toSpace x) = Real.log (1 + ‖x‖) := by
  refine le_antisymm (SpeedFn.dist_toSpace_le_iff.2 ?_) ?_
  · have hL : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
    rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero, add_zero, Real.log_one]
      exact ⟨le_rfl, _, .const (slowGrowth.speedFn (0 : E)).pos 0 0 0, rfl, rfl⟩
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    set e : E := ‖x‖⁻¹ • x with he
    have hen : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
    refine ⟨hL, fun s => (Real.exp s - 1) • e, ⟨by fun_prop, fun s s' hs hss _ K hK => ?_⟩, by simp, ?_⟩
    · have h1 : 1 + dist ((Real.exp s' - 1) • e) 0 ≤ K := hK s' ⟨hss, le_rfl⟩
      have h2 : 1 ≤ Real.exp s' := Real.one_le_exp (hs.trans hss)
      rw [dist_zero_right, norm_smul, hen, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h1
      have h3 : Real.exp s ≤ Real.exp s' := Real.exp_le_exp.2 hss
      rw [dist_eq_norm, ← sub_smul, norm_smul, hen, mul_one, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
      have h4 := Real.add_one_le_exp (s - s')
      have h5 : Real.exp s = Real.exp s' * Real.exp (s - s') := by rw [← Real.exp_add]; congr 1; ring
      have h6 : 0 < Real.exp s' := Real.exp_pos _
      nlinarith [mul_le_mul_of_nonneg_left h4 h6.le, mul_nonneg (show 0 ≤ K - Real.exp s' by linarith) (sub_nonneg.2 hss)]
    · simp only
      rw [Real.exp_log (by linarith), add_sub_cancel_left, he, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  · have := slowGrowth.growthTime_dist_le (0 : E) 0 x
    rwa [dist_self, dist_zero_right, growthTime_eq_log (norm_nonneg _), growthTime_eq_log le_rfl, add_zero, Real.log_one, zero_add] at this

variable [FiniteDimensional ℝ E] {P : ConePair (ℝ × E) (ℝ × E)}

omit [FiniteDimensional ℝ E] in
theorem subset_speedCone (hP : ∀ p z : ℝ × E, ⟨p, z⟩ ∈ P.causal.carrier → 0 < z.1 ∧ ‖z.2‖ ≤ (1 + ‖p.2‖) * z.1) :
    P.causal.carrier ⊆ ((normedSlabUniv E).speedCone (.ofNormed E) (lam := fun _ => 1) continuousOn_const slowGrowth 0).carrier :=
  fun ⟨p, z⟩ hz => (mem_speedCone_normedSlabUniv _ slowGrowth 0 p z).2 (by rw [sub_zero, one_mul]; exact hP p z hz)

/-- **`ex:growing`**: let the speed be at most `1 + ‖x‖`. Let `u` be determined by the past, and `v` a solution equal to `u` on a neighbourhood
of `{0} × {‖x‖ ≤ R}`. Then `v = u` near each `(t, x)` with `t ≥ 0` and `1 + ‖x‖ ≤ e⁻ᵗ (1 + R)`. -/
theorem eventuallyEq (hP : ∀ p z : ℝ × E, ⟨p, z⟩ ∈ P.causal.carrier → 0 < z.1 ∧ ‖z.2‖ ≤ (1 + ‖p.2‖) * z.1)
    (hne : ∀ p, (coneAt P.causal.carrier p).Nonempty) {B : Type*} {Eq : Equation (ℝ × E) B} {u v : ℝ × E → B}
    (hu : P.causality.DeterminedByPast Eq u) (hv : Eq.IsSolution v) {R : ℝ} (hR : 0 ≤ R) {O : Set (ℝ × E)}
    (hO : O ∈ 𝓝ˢ {p : ℝ × E | p.1 = 0 ∧ ‖p.2‖ ≤ R}) (huv : EqOn v u O) {p : ℝ × E} (hp : 0 ≤ p.1)
    (hpR : 1 + ‖p.2‖ ≤ Real.exp (-p.1) * (1 + R)) : v =ᶠ[𝓝 p] u := by
  refine (normedSlabUniv E).eventuallyEq_of_determined (.ofNormed E) slowGrowth 0 P isOpen_univ ordConnected_univ
    (lam := fun _ => 1) continuousOn_const (fun _ _ => one_pos) (subset_speedCone hP) hne (mem_univ 0) (R := R) hu hv (O := O) ?_ huv hp ?_
  · have h : {p : ℝ × E | (normedSlabUniv E).time p = 0 ∧ dist ((normedSlabUniv E).pos p) 0 ≤ R} = {p | p.1 = 0 ∧ ‖p.2‖ ≤ R} := by
      ext p; exact and_congr Iff.rfl (by rw [dist_zero_right]; exact Iff.rfl)
    rwa [h]
  · change Slab.clock (fun _ => 1) 0 p.1 + growthTime (fun r => 1 + r) (dist p.2 0) ≤ _
    rw [clock_one, dist_zero_right, growthTime_eq_log (norm_nonneg _), growthTime_eq_log hR]
    have h1 : 0 < 1 + ‖p.2‖ := by linarith [norm_nonneg p.2]
    have h2 := Real.log_le_log h1 hpR
    rw [Real.log_mul (Real.exp_ne_zero _) (by linarith), Real.log_exp] at h2
    linarith

end Growing

/-! ### Instances of the hypotheses -/

section Instances

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **An ordinary differential equation `x' = F(t, x)` with `‖F(t, x)‖ ≤ λ(t) ω(‖x‖)`**: each slice is a Cauchy surface for the half-lines of `(1, F)`. For
`F(t, x) = x²` the slices are not (`TooFast.not_isCauchySurface_slice`). -/
theorem isCauchySurface_lineField [FiniteDimensional ℝ E] {F : ℝ × E → E} (hF : Continuous F) {lam ω : ℝ → ℝ} (hlam : Continuous lam)
    (hpos : ∀ t, 0 < lam t) (hω : SlowGrowth ω) (hle : ∀ p, ‖F p‖ ≤ lam p.1 * ω ‖p.2‖) {P : ConePair (ℝ × E) (ℝ × E)}
    (hP : P.causal = lineField F hF) (a : ℝ) : P.causality.IsCauchySurface {p | p.1 = a} := by
  refine (normedSlabUniv E).isCauchySurface_slice (.ofNormed E) hω 0 P isOpen_univ ordConnected_univ hlam.continuousOn (fun t _ => hpos t)
    ?_ (fun p => by rw [hP]; exact lineField_nonempty p) (mem_univ a)
  rintro ⟨p, z⟩ hz
  rw [hP] at hz
  obtain ⟨h1, h2⟩ := (mem_lineField p z).1 hz
  refine (mem_speedCone_normedSlabUniv _ hω 0 p z).2 ⟨h1, ?_⟩
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos h1, sub_zero, mul_comm]
  exact mul_le_mul_of_nonneg_right (hle p) h1.le

/-- An instance with an unbounded speed: `x' = x`. -/
theorem isCauchySurface_linear (a : ℝ) :
    (ConePair.ofClosed (lineField (fun p : ℝ × ℝ => p.2) continuous_snd)).causality.IsCauchySurface {p | p.1 = a} :=
  isCauchySurface_lineField continuous_snd continuous_const (fun _ => one_pos) Growing.slowGrowth (fun p => by simp) rfl a

/-- **An instance on the strip `]0, 1[ × ℝ`**, where the speed is not bounded at the time `0`, nor in space: `|x'| ≤ (1 + |x|) t'/t`. -/
theorem isCauchySurface_strip {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    let I : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
    ∃ C : ClosedConeField (ℝ × ℝ) (slabOpens ℝ I),
      (∀ (p : slabOpens ℝ I) (z : ℝ × ℝ), ⟨p, z⟩ ∈ C.carrier ↔ 0 < z.1 ∧ ‖z.2‖ ≤ (p.1.1)⁻¹ * (1 + ‖p.1.2‖) * z.1) ∧
      (∀ p, (coneAt C.carrier p).Nonempty) ∧ (ConePair.ofClosed C).causality.IsCauchySurface {p : slabOpens ℝ I | p.1.1 = a} := by
  intro I
  have hlam : ContinuousOn (fun t : ℝ => t⁻¹) I := continuousOn_inv₀.mono fun t ht => (show (0 : ℝ) < t from ht.1).ne'
  have hpos : ∀ t ∈ I, (0 : ℝ) < t⁻¹ := fun t ht => inv_pos.2 ht.1
  have hne := (normedSlab ℝ I).speedCone_nonempty (.ofNormed ℝ) Growing.slowGrowth 0 hlam hpos
  have hmem := fun (p : slabOpens ℝ I) (z : ℝ × ℝ) => mem_speedCone_normedSlab hlam Growing.slowGrowth (0 : ℝ) p z
  simp only [sub_zero] at hmem
  exact ⟨_, hmem, hne, isCauchySurface_slice_normedSlab ordConnected_Ioo hlam hpos Growing.slowGrowth 0 ha _
    (fun p z hz => (mem_speedCone_normedSlab hlam Growing.slowGrowth 0 p z).1 hz) hne⟩

/-- A Euclidean space, seen as a manifold: no structure of vector space. -/
def EuclideanManifold (V : Type u) : Type u := V

section Euclidean

variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

instance : MetricSpace (EuclideanManifold V) := inferInstanceAs (MetricSpace V)
instance : ChartedSpace V (EuclideanManifold V) := inferInstanceAs (ChartedSpace V V)
instance : IsManifold 𝓘(ℝ, V) 1 (EuclideanManifold V) := inferInstanceAs (IsManifold 𝓘(ℝ, V) 1 V)
instance : RiemannianBundle fun x : EuclideanManifold V => TangentSpace 𝓘(ℝ, V) x := inferInstanceAs (RiemannianBundle fun x : V => TangentSpace 𝓘(ℝ, V) x)
instance : IsContinuousRiemannianBundle V fun x : EuclideanManifold V => TangentSpace 𝓘(ℝ, V) x :=
  ⟨(riemannianMetricVectorSpace V).inner, (riemannianMetricVectorSpace V).contMDiff.continuous, fun _ _ _ => rfl⟩
instance : IsRiemannianManifold 𝓘(ℝ, V) (EuclideanManifold V) := inferInstanceAs (IsRiemannianManifold 𝓘(ℝ, V) V)
instance [CompleteSpace V] : CompleteSpace (EuclideanManifold V) := inferInstanceAs (CompleteSpace V)

/-- **An instance on a complete Riemannian manifold**: a Euclidean space, with the Riemannian metric which mathlib gives it. -/
theorem isCauchySurface_euclideanManifold [FiniteDimensional ℝ V] (x₀ : EuclideanManifold V) (a : ℝ) :
    letI := prodSelfChartedSpace V (EuclideanManifold V)
    haveI := isManifold_prodSelf (E := V) (N := EuclideanManifold V)
    let C := (manifoldSlab V (EuclideanManifold V) ⊤).speedCone (.ofRiemannian V (EuclideanManifold V)) (lam := fun _ => 1) continuousOn_const Growing.slowGrowth x₀
    (∀ p, (coneAt C.carrier p).Nonempty) ∧ (ConePair.ofClosed C).causality.IsCauchySurface {p : slabOpens (EuclideanManifold V) ⊤ | p.1.1 = a} := by
  letI := prodSelfChartedSpace V (EuclideanManifold V)
  haveI := isManifold_prodSelf (E := V) (N := EuclideanManifold V)
  intro C
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hne := (manifoldSlab V (EuclideanManifold V) ⊤).speedCone_nonempty (.ofRiemannian V (EuclideanManifold V)) (lam := fun _ => 1) Growing.slowGrowth x₀
    continuousOn_const fun _ _ => one_pos
  exact ⟨hne, isCauchySurface_slice_manifoldSlab ordConnected_univ (lam := fun _ => 1) continuousOn_const (fun _ _ => one_pos) Growing.slowGrowth x₀ (mem_univ a) _ Subset.rfl hne⟩

end Euclidean

omit [NormedSpace ℝ E] in
/-- Two solutions on a ball, equal near one point of the vertical line of the centre `p`, are equal near `p`. -/
theorem verticalEquation_eventuallyEq_of_near {B : Type*} {u : ℝ × E → B} (hu : (verticalEquation E B).IsSolution u) {p q : ℝ × E} {ρ : ℝ}
    {v : (⟨Metric.ball p ρ, Metric.isOpen_ball⟩ : Opens (ℝ × E)) → B} (hv : v ∈ (verticalEquation E B).Sol _) (hρ : 0 < ρ)
    (hq : q ∈ Metric.ball p ρ) (hqp : q.2 = p.2) (h : ∀ᶠ z in 𝓝 q, ∀ hz : z ∈ (⟨Metric.ball p ρ, Metric.isOpen_ball⟩ : Opens (ℝ × E)), v ⟨z, hz⟩ = u z) :
    ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ (⟨Metric.ball p ρ, Metric.isOpen_ball⟩ : Opens (ℝ × E)), v ⟨z, hz⟩ = u z := by
  obtain ⟨O, hO, hOo, hqO⟩ := mem_nhds_iff.1 h
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
  exact verticalEquation_eventuallyEq hu hv (a := q.1) hρ Subset.rfl hq.1 hOo (by rwa [← hqp]) fun z hz => hO hz z.2

/-- The equation « `u` does not depend on `t` » is determined by the past and by the future for every cone field which contains `∂ₜ`. -/
theorem verticalEquation_determined {B : Type*} {P : ConePair (ℝ × E) (ℝ × E)} (hP : ∀ (p : ℝ × E) (k : ℝ), 0 < k →
    (⟨p, ((k, 0) : ℝ × E)⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E)) ∈ P.causal.carrier) {u : ℝ × E → B} (hu : (verticalEquation E B).IsSolution u) :
    P.causality.DeterminedByPast (verticalEquation E B) u ∧ P.causality.DeterminedByFuture (verticalEquation E B) u := by
  have hle : (rayCausality ((1, 0) : ℝ × E) (one_zero_ne_zero E)).LeNested P.causality := ConePair.leNested_of_subset fun ⟨p, w⟩ hw => by
    obtain ⟨h1, h2⟩ := mem_rayCone_one_zero.1 (show (w : ℝ × E) ∈ rayCone ((1, 0) : ℝ × E) from hw)
    have h3 := hP p _ h1
    rwa [← h2] at h3
  -- for the half-line of `(1, 0)`: a point of the small ball on the same vertical line, before or after `p`
  refine Causality.Dominates.of_faster hle ⟨fun p N hN => ?_, fun p N hN => ?_⟩ <;> obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hN <;>
    obtain ⟨k, hk, h1, h2⟩ := rayCausality_exists_ball (e := ((1, 0) : ℝ × E)) (he := one_zero_ne_zero E)
      (U := ⟨Metric.ball p ρ, Metric.isOpen_ball⟩) (Metric.mem_ball_self hρ) <;>
    refine ⟨⟨Metric.ball p ρ, Metric.isOpen_ball⟩, Metric.mem_ball_self hρ, hball, fun v hv h => ?_⟩
  · have h3 := h _ h1 (by simp [hk.ne'])
    exact verticalEquation_eventuallyEq_of_near hu hv hρ ((rayCausality _ _).le_mem_left h1) (by simp) h3
  · have h3 := h _ h2 (by simp [hk.ne'])
    exact verticalEquation_eventuallyEq_of_near hu hv hρ ((rayCausality _ _).le_mem_right h2) (by simp) h3

/-- **An instance of `ex:growing`, and of `thm:slab` (3)**: all the hypotheses hold for the cones `‖x'‖ ≤ (1 + ‖x‖) t'` on `ℝ × ℝ` and the equation « `u` does not
depend on `t` », at `u = 0`; the solution `v(t, x) = max(0, |x| - 2)` is equal to `u` near `{0} × [-1, 1]`, and different from it. -/
theorem growing_example :
    let P := ConePair.ofClosed ((normedSlabUniv ℝ).speedCone (.ofNormed ℝ) (lam := fun _ => 1) continuousOn_const Growing.slowGrowth 0)
    let u : ℝ × ℝ → ℝ := fun _ => 0
    let v : ℝ × ℝ → ℝ := fun p => max 0 (|p.2| - 2)
    (∀ p z : ℝ × ℝ, ⟨p, z⟩ ∈ P.causal.carrier → 0 < z.1 ∧ ‖z.2‖ ≤ (1 + ‖p.2‖) * z.1) ∧ (∀ p, (coneAt P.causal.carrier p).Nonempty) ∧
      P.causality.DeterminedByPast (verticalEquation ℝ ℝ) u ∧ P.causality.DeterminedByFuture (verticalEquation ℝ ℝ) u ∧
      (verticalEquation ℝ ℝ).IsSolution v ∧ (∃ O ∈ 𝓝ˢ {p : ℝ × ℝ | p.1 = 0 ∧ ‖p.2‖ ≤ 1}, EqOn v u O) ∧ v ≠ u := by
  intro P u v
  have hmem := fun (p z : ℝ × ℝ) => mem_speedCone_normedSlabUniv (E := ℝ) (lam := fun _ => 1) continuousOn_const Growing.slowGrowth 0 p z
  simp only [sub_zero, one_mul] at hmem
  have hsol : ∀ f : ℝ → ℝ, (verticalEquation ℝ ℝ).IsSolution fun p => f p.2 := fun f p => Eventually.of_forall fun s _ => rfl
  have hdet := verticalEquation_determined (P := P) (fun p k hk => (hmem p (k, 0)).2 ⟨hk, by
    rw [norm_zero]; exact mul_nonneg (by positivity) hk.le⟩) (hsol fun _ => 0)
  refine ⟨fun p z hz => (hmem p z).1 hz, (normedSlabUniv ℝ).speedCone_nonempty (.ofNormed ℝ) Growing.slowGrowth 0 continuousOn_const
    fun _ _ => one_pos, hdet.1, hdet.2, hsol fun x => max 0 (|x| - 2), ⟨{p | |p.2| < 2}, ?_, fun p hp => ?_⟩, fun h => ?_⟩
  · refine (isOpen_lt (by fun_prop) continuous_const : IsOpen {p : ℝ × ℝ | |p.2| < 2}).mem_nhdsSet.2 fun p hp => ?_
    have h1 : |p.2| ≤ 1 := hp.2
    show |p.2| < 2
    linarith
  · have h1 : |p.2| < 2 := hp
    exact max_eq_left (by linarith)
  · have h1 := congrFun h (0, 3)
    norm_num [u, v] at h1

end Instances

end Causal
