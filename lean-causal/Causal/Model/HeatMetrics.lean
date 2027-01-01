import Causal.Model.HeatCones.Dominates

/-!
# Metrics which follow the equation of heat

Layer 3: a model. No paper label. It is Example `ex:heat-metrics` of the lecture notes `lectures/ett` (chapter on the equations on
metrics), from the author's answer of 2027-01-01: « As soon as a lorentzian metric field is defined, a causality is inherited. But it is a
theorem that this causality actually coincides with the PDE dependence domain causality. For instance, a lorentzian metric valued heat flow. »

On the open sets of `ℝ × F`, `F` Euclidean, a *solution* is a field `g` of Lorentzian forms whose coefficients `g(v, w)`, `v`, `w` constant, are of
class `C^∞` and satisfy `∂ₜ g(v, w) = Δ g(v, w)` (`metricHeatEq`).

* `minkowskiForm_isSolution`: the constant form `-dt² + |dy|²` is a solution.
* **`not_determinedByPast_minkowskiForm`**: it is not determined by the past, for any causality along which the time increases strictly.
  So this is so for its own light cones, and for those of any other solution `g` for which `t` increases along the causal curves.
* **`not_dominatesEquation_metricHeatEq`**: no such causality dominates the equation.
* `isMinkowskiLike_add`: what makes it work: `-dt² + |dy|² + h ⟨e, dy⟩²` is Lorentzian if `h > -1`, `|e| = 1`.

## Hypothesis checklist

| the notes | here |
|---|---|
| `ℝ × ℝⁿ`, `n ≥ 1` | ✓ `F` Euclidean of finite dimension, `Nontrivial F` |
| the components `g_{μν}` satisfy the equation | ✓ `g(v, w)` for all constant `v`, `w` |
| `g` Lorentzian at each point | ✓ `IsLorentzForm`: symmetric, negative on a vector `e`, positive on `e^⊥ ∖ {0}` |

## SCOPE (disclosed)

* Not here: the other half of the example (a solution given by the heat kernel stays in a convex set of Lorentzian matrices, so that its light
  cones have a bounded speed). It is proved in the notes.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.HeatMetrics

open Set Topology Filter TopologicalSpace Causal.HeatCones
open scoped ContDiff InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The bilinear forms of `ℝ × F`. -/
abbrev Form (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Type _ := (ℝ × F) → (ℝ × F) → ℝ

/-- A **Lorentzian form**: bilinear, symmetric, negative on a vector `e` and positive on the non-zero vectors orthogonal to `e`. -/
structure IsLorentzForm (m : Form F) : Prop where
  add_left : ∀ v v' w, m (v + v') w = m v w + m v' w
  smul_left : ∀ (c : ℝ) v w, m (c • v) w = c * m v w
  symm : ∀ v w, m v w = m w v
  exists_neg : ∃ e, m e e < 0 ∧ ∀ v, m e v = 0 → v ≠ 0 → 0 < m v v

/-- `-dt² + |dy|² + h ⟨e, dy⟩²`. -/
noncomputable def minkowskiAdd (e : F) (h : ℝ) : Form F := fun v w => -(v.1 * w.1) + ⟪v.2, w.2⟫_ℝ + h * (⟪e, v.2⟫_ℝ * ⟪e, w.2⟫_ℝ)

/-- The form `-dt² + |dy|²` of Minkowski space. -/
noncomputable def minkowskiForm (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Form F := minkowskiAdd 0 0

omit [FiniteDimensional ℝ F] in
theorem minkowskiForm_apply (v w : ℝ × F) : minkowskiForm F v w = -(v.1 * w.1) + ⟪v.2, w.2⟫_ℝ := by
  simp [minkowskiForm, minkowskiAdd]

omit [FiniteDimensional ℝ F] in
theorem isLorentzForm_minkowskiAdd {e : F} (he : ‖e‖ ≤ 1) {h : ℝ} (hh : -1 < h) : IsLorentzForm (minkowskiAdd e h) where
  add_left v v' w := by simp only [minkowskiAdd, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]; ring
  smul_left c v w := by simp only [minkowskiAdd, Prod.smul_fst, Prod.smul_snd, inner_smul_left, inner_smul_right, smul_eq_mul,
    RCLike.conj_to_real]; ring
  symm v w := by simp only [minkowskiAdd, real_inner_comm v.2 w.2]; ring
  exists_neg := by
    refine ⟨(1, 0), by simp [minkowskiAdd], fun v hv hv0 => ?_⟩
    have h1 : v.1 = 0 := by simpa [minkowskiAdd] using hv
    have h2 : v.2 ≠ 0 := fun h => hv0 (Prod.ext h1 h)
    have h3 : 0 < ‖v.2‖ ^ 2 := by positivity
    have h4 : ⟪e, v.2⟫_ℝ ^ 2 ≤ ‖v.2‖ ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · have := abs_le.1 (abs_real_inner_le_norm e v.2)
        nlinarith [norm_nonneg v.2]
      · have := real_inner_le_norm e v.2
        nlinarith [norm_nonneg v.2]
    simp only [minkowskiAdd, h1, real_inner_self_eq_norm_sq]
    rw [← pow_two]
    rcases le_total 0 h with h0 | h0
    · have := mul_nonneg h0 (sq_nonneg ⟪e, v.2⟫_ℝ)
      linarith
    · have h5 := mul_le_mul_of_nonpos_left h4 h0
      have h6 := mul_pos (by linarith : 0 < 1 + h) h3
      linarith

/-- `g` is a solution near `p`: it is Lorentzian at `p`, and its coefficients satisfy the equation of heat at `p`. -/
def MetricHeatAt (g : ℝ × F → Form F) (p : ℝ × F) : Prop := IsLorentzForm (g p) ∧ ∀ v w, HeatSolAt (fun q => g q v w) p

variable (F) in
/-- **The equation of heat on the fields of Lorentzian forms** of `ℝ × F`. -/
noncomputable def metricHeatEq : Equation (ℝ × F) (Form F) := localEquation MetricHeatAt fun _ _ p h hf =>
  ⟨h.self_of_nhds ▸ hf.1, fun v w => HeatSolAt.congr _ _ p (h.mono fun q hq => by simp only [hq]) (hf.2 v w)⟩

theorem heatSolAt_const (c : ℝ) (p : ℝ × F) : HeatSolAt (fun _ => c) p := ⟨contDiffAt_const, by simp⟩

theorem _root_.Causal.HeatCones.HeatSolAt.mul_const {f : ℝ × F → ℝ} {p : ℝ × F} (hf : HeatSolAt f p) (c : ℝ) :
    HeatSolAt (fun q => f q * c) p := by
  refine ⟨hf.1.mul contDiffAt_const, ?_⟩
  have h1 : ContDiffAt ℝ 2 (fun y => f (p.1, y)) p.2 :=
    (ContDiffAt.comp p.2 (f := fun y : F => (p.1, y)) hf.1 (by fun_prop)).of_le (WithTop.coe_le_coe.2 le_top)
  have h2 := InnerProductSpace.laplacian_smul c h1
  have h3 : (c • fun y => f (p.1, y)) = fun y => f (p.1, y) * c := by ext y; simp [mul_comm]
  rw [h3, smul_eq_mul] at h2
  rw [h2, ← hf.2, deriv_mul_const_field, mul_comm]

/-- The constant form of Minkowski space is a solution. -/
theorem minkowskiForm_isSolution : (metricHeatEq F).IsSolution fun _ => minkowskiForm F :=
  localEquation_isSolution_iff.2 fun p => ⟨isLorentzForm_minkowskiAdd (by simp) (by norm_num), fun _ _ => heatSolAt_const _ p⟩

variable [Nontrivial F] {C : Causality (ℝ × F)}

/-- **Minkowski's metric, among the metrics which follow the equation of heat, is not determined by the past**, for any causality along which
the time increases strictly towards `p`, near `p`. -/
theorem not_determinedByPast_minkowskiForm {p : ℝ × F}
    (hC : ∀ (U : Opens (ℝ × F)) (y : ℝ × F), C.le U y p → y ≠ p → y.1 < p.1) :
    ¬ C.DeterminedByPast (metricHeatEq F) fun _ => minkowskiForm F := by
  intro hdet
  obtain ⟨e, he⟩ := exists_norm_eq F zero_le_one
  obtain ⟨h, h1, h2, h3⟩ := exists_planeTychonoff he p
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun q => (h1 q).1.continuousAt
  have hN : {q | -1 < h q} ∈ 𝓝 p := (isOpen_lt continuous_const hcont).mem_nhds (by simp [h2 p le_rfl])
  obtain ⟨U, hpU, hUN, hU⟩ := hdet p _ hN
  refine h3 ?_
  have hsol : (fun x : U => minkowskiAdd e (h x)) ∈ (metricHeatEq F).Sol U :=
    (mem_localEquation_iff (f := fun q => minkowskiAdd e (h q))).2 fun q hq =>
      ⟨isLorentzForm_minkowskiAdd he.le (hUN hq), fun v w => (heatSolAt_const _ q).add ((h1 q).mul_const _)⟩
  have h0 : minkowskiAdd e 0 = minkowskiForm F := by ext v w; simp [minkowskiForm, minkowskiAdd]
  have hnear := hU _ hsol fun y hy hne => by
    filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const (hC U y hy hne)] with z hz hzU
    simp only [h2 z (le_of_lt hz), h0]
  filter_upwards [hnear, U.isOpen.mem_nhds hpU] with q hq hqU
  have h5 := congrFun (congrFun (hq hqU) (0, e)) (0, e)
  simpa [minkowskiAdd, minkowskiForm, real_inner_self_eq_norm_sq, he] using h5

/-- **No causality along which the time increases dominates the equation of heat on the metrics**: not the one of a given field of light cones
for which `t` is a time function, and not the light cones of the solution. -/
theorem not_dominatesEquation_metricHeatEq (hC : ∀ (U : Opens (ℝ × F)) (y p : ℝ × F), C.le U y p → y ≠ p → y.1 < p.1) :
    ¬ C.DominatesEquation (metricHeatEq F) := fun h =>
  not_determinedByPast_minkowskiForm (p := 0) (fun U y => hC U y 0) (h _ minkowskiForm_isSolution).1

end Causal.HeatMetrics
