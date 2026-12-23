import Lorentz.C0ConeSandwich.Chart
import Lorentz.ConvexCausality.Relations
import Mathlib.Algebra.Order.Chebyshev

/-!
# The cone sandwich of a near-Minkowskian chart: Sbierski 1507.00601, Theorem 3.1, Steps 1.1 and 1.2

Target T-loc-c0-cone-sandwich (`programme/roadmap.toml`; layer 3, model C0). No label is marked: these are steps of the
proofs of `schwthm:MinkInex` (`InexSchwarzschild2.tex:488–533`) and of `:1583–1588`.

> Since $\frac{5}{8} < \frac{1}{\sqrt{2}} < \frac{5}{6}$, we can now choose $\delta >0$ such that in the chart
> $\tilde{\varphi}$ from above all vectors in $C^+_{\nicefrac{5}{6}}$ are future directed timelike, all vectors in
> $C^-_{\nicefrac{5}{6}}$ are past directed timelike, and all vectors in $C^c_{\nicefrac{5}{8}}$ are spacelike. (`:504`)

> $\big( x + C^+_{\nicefrac{5}{6}}\big) \cap (-\varepsilon, \varepsilon)^{d+1} \subseteq I^+(x, (-\varepsilon,
> \varepsilon)^{d+1}) \subseteq \big( x + C^+_{\nicefrac{5}{8}}\big) \cap (-\varepsilon, \varepsilon)^{d+1}$ (`:1587`; the second inclusion is (3.2), `:511`)

* `conePlus`, `coneMinus`, `coneSpace`: the cones `C⁺_a`, `C⁻_a`, `C^c_a`.
* Step 1.1, with the explicit `δ = coneDelta d = 7 / (32 (d + 1))`: `isFutureTimelike_of_mem_conePlus`,
  `isPastTimelike_of_mem_coneMinus`, `Metric.IsNearMinkowskiChart.val_pos_of_mem_coneSpace`; for a chart whose `∂/∂x₀` is
  future-directed (`TimeOrientation.IsFutureChart`), which holds everywhere if it holds at one point.
* Step 1.2, in `M`, for a point `p` of the domain `U` of the chart: `sub_mem_conePlus_of_lt`, `lt_of_sub_mem_conePlus`,
  and for `≤`: `eq_or_sub_mem_conePlus_of_le`.
* `TimeOrientation.cone_sandwich`: the two lines of `:1587–1588`, with `I^±` those of Definition 2.2 in the spacetime
  `(U, g|_U)`, its time orientation the one by `∂/∂x₀` (`IsChartOrientation`), which exists with no time orientation of `M`
  (`exists_isChartOrientation`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `g̃` continuous | ✓ carried |
| the chart of Lemma 2.4 with `δ` small | ✓ carried: `Metric.IsNearMinkowskiChart` with `δ = 7 / (32 (d + 1))` |
| `γ̃` future-directed | ✓ carried as: `∂/∂x₀` is future-directed |
| `σ` piecewise smooth | ⚠ weakened: piecewise C^n, `n ≠ 0`; the outer cone also for causal curves, piecewise C¹ |

## SCOPE (disclosed)

* `I⁺(x, (-ε, ε)^{d+1})` is the image by the chart of the timelike future in `U`. The box with the metric carried over by
  `φ` is not introduced as a second spacetime.
* `C^c_a` is without `0`, where the paper's quotient has no meaning.
* The outer cone is proved without the length `L` of (3.3): `z ↦ z₀ - (5/8) ⟨w, z⟩`, `w` the direction of the chord,
  increases along the curve.
* No push-up is used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Relation
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ## 1. The cones `C⁺_a`, `C⁻_a`, `C^c_a` -/

variable {d : ℕ}

variable (d) in
/-- `C⁺_a = {X | ⟨X, e₀⟩ / |X| > a}`, the forward cone. -/
def conePlus (a : ℝ) : Set (CoordSpace d) := {X | inner ℝ X (stdVec 0) / ‖X‖ > a}

variable (d) in
/-- `C⁻_a = {X | ⟨X, e₀⟩ / |X| < -a}`, the backward cone. -/
def coneMinus (a : ℝ) : Set (CoordSpace d) := {X | inner ℝ X (stdVec 0) / ‖X‖ < -a}

variable (d) in
/-- `C^c_a = {X | -a < ⟨X, e₀⟩ / |X| < a}`. The quotient has no meaning at `X = 0`, which is excluded. -/
def coneSpace (a : ℝ) : Set (CoordSpace d) :=
  {X | X ≠ 0 ∧ -a < inner ℝ X (stdVec 0) / ‖X‖ ∧ inner ℝ X (stdVec 0) / ‖X‖ < a}

theorem inner_stdVec_zero (X : CoordSpace d) : inner ℝ X (stdVec 0) = X 0 := by
  simp [EuclideanSpace.inner_single_right]

theorem mem_conePlus {a : ℝ} (ha : 0 ≤ a) {X : CoordSpace d} : X ∈ conePlus d a ↔ a * ‖X‖ < X 0 := by
  rw [conePlus, mem_setOf_eq, inner_stdVec_zero, gt_iff_lt]
  rcases eq_or_ne X 0 with rfl | h
  · simpa using ha
  · exact lt_div_iff₀ (norm_pos_iff.2 h)

theorem mem_coneMinus {a : ℝ} (ha : 0 ≤ a) {X : CoordSpace d} : X ∈ coneMinus d a ↔ X 0 < -(a * ‖X‖) := by
  rw [coneMinus, mem_setOf_eq, inner_stdVec_zero]
  rcases eq_or_ne X 0 with rfl | h
  · simpa using ha
  · rw [div_lt_iff₀ (norm_pos_iff.2 h), neg_mul]

theorem mem_coneSpace {a : ℝ} {X : CoordSpace d} : X ∈ coneSpace d a ↔ X ≠ 0 ∧ |X 0| < a * ‖X‖ := by
  rw [coneSpace, mem_setOf_eq, inner_stdVec_zero]
  refine and_congr_right fun h ↦ ?_
  rw [div_lt_iff₀ (norm_pos_iff.2 h), lt_div_iff₀ (norm_pos_iff.2 h), abs_lt, neg_mul]

theorem neg_mem_conePlus {a : ℝ} (ha : 0 ≤ a) {X : CoordSpace d} : -X ∈ conePlus d a ↔ X ∈ coneMinus d a := by
  rw [mem_conePlus ha, mem_coneMinus ha, norm_neg]
  simp only [PiLp.neg_apply]
  constructor <;> intro h <;> linarith

theorem conePlus_add {a : ℝ} (ha : 0 ≤ a) {X Y : CoordSpace d} (hX : X ∈ conePlus d a) (hY : Y ∈ conePlus d a) :
    X + Y ∈ conePlus d a := by
  rw [mem_conePlus ha] at *
  have h := mul_le_mul_of_nonneg_left (norm_add_le X Y) ha
  rw [PiLp.add_apply]
  linarith

theorem isOpen_conePlus {a : ℝ} (ha : 0 ≤ a) : IsOpen (conePlus d a) := by
  have h : conePlus d a = {X | a * ‖X‖ < X 0} := by ext X; exact mem_conePlus ha
  rw [h]
  exact isOpen_lt (by fun_prop) (by fun_prop)

/-- **A curve with derivatives in the cone stays in the cone** ((3.3), `:520–525`). -/
theorem sub_mem_conePlus_of_hasDerivWithinAt {a : ℝ} (ha : 0 ≤ a) {y Y : ℝ → CoordSpace d}
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (Y t) (Icc 0 1) t) (hY : ∀ t ∈ Icc (0 : ℝ) 1, Y t ∈ conePlus d a) :
    y 1 - y 0 ∈ conePlus d a := by
  -- `z ↦ z₀ - a ⟨w, z⟩`, `w` the direction of the chord, increases along the curve
  set Z := y 1 - y 0 with hZ
  set w : CoordSpace d := ‖Z‖⁻¹ • Z with hw
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hw, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  let l : CoordSpace d →L[ℝ] ℝ := EuclideanSpace.proj 0 - a • innerSL ℝ w
  have hl : ∀ X, l X = X 0 - a * inner ℝ w X := fun X ↦ rfl
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ l (y t)) (l (Y t)) (Icc 0 1) t := fun t ht ↦
    l.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < l (Y t) := fun t ht ↦ by
    have h1 := (mem_conePlus ha).1 (hY t ht)
    have h2 : inner ℝ w (Y t) ≤ ‖Y t‖ := (real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hw1)
    rw [hl]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha]
  have hm : StrictMonoOn (fun t ↦ l (y t)) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun t ht ↦ (hd t ht).continuousWithinAt) fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [((hd t ht').hasDerivAt (mem_interior_iff_mem_nhds.1 ht)).deriv]
    exact hpos t ht'
  have h1 : 0 < l Z := by
    have h2 : l (y 0) < l (y 1) := hm (by simp) (by simp) zero_lt_one
    rw [hZ, map_sub]; linarith
  rw [mem_conePlus ha]
  have h2 : inner ℝ w Z = ‖Z‖ := by
    rw [hw, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖Z‖ 0 with h | h
    · simp [h]
    · field_simp
  rw [hl, h2] at h1
  linarith

/-! ## 2. Vectors in a near-Minkowskian chart -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

section ChartVector

variable (φ : OpenPartialHomeomorph M (CoordSpace d)) (x : CoordSpace d)

theorem chartVector_add (X Y : CoordSpace d) :
    chartVector (E := E) φ x (X + Y) = chartVector φ x X + chartVector φ x Y := map_add _ _ _

theorem chartVector_smul (c : ℝ) (X : CoordSpace d) :
    chartVector (E := E) φ x (c • X) = c • chartVector φ x X := map_smul _ _ _

theorem chartVector_neg (X : CoordSpace d) : chartVector (E := E) φ x (-X) = -chartVector φ x X := map_neg _ _

theorem chartVector_zero : chartVector (E := E) φ x 0 = 0 := map_zero _

theorem chartVector_eq_sum (X : CoordSpace d) :
    chartVector (E := E) φ x X = ∑ μ, X μ • chartVector φ x (stdVec μ) := by
  have h : X = ∑ μ, X μ • stdVec μ := by
    ext ν
    simp [Finset.sum_apply, Pi.single_apply]
  let A : CoordSpace d →L[ℝ] E := mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) φ.symm x
  change A X = ∑ μ, X μ • A (stdVec μ)
  conv_lhs => rw [h]
  rw [map_sum]
  simp only [map_smul]

end ChartVector

variable [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable {g : Metric E M} {n : ℕ∞ω} {δ ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)} {x X : CoordSpace d}

theorem val_chartVector_self (g : Metric E M) (φ : OpenPartialHomeomorph M (CoordSpace d)) (x X : CoordSpace d) :
    g.val (φ.symm x) (chartVector φ x X) (chartVector φ x X) = ∑ μ, ∑ ν, X μ * X ν * g.components φ x μ ν := by
  conv_lhs => rw [chartVector_eq_sum]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, components]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring_nf

/-- Minkowski's form: `m(X, X) = |X|² - 2 X₀²`. -/
theorem sum_minkowskiMatrix (X : CoordSpace d) :
    ∑ μ, ∑ ν, X μ * X ν * minkowskiMatrix d μ ν = ‖X‖ ^ 2 - 2 * X 0 ^ 2 := by
  have h1 : ∀ μ, ∑ ν, X μ * X ν * minkowskiMatrix d μ ν = X μ ^ 2 * (Fin.cons (-1) (fun _ ↦ 1) : Fin (d + 1) → ℝ) μ :=
    fun μ ↦ by
      rw [Finset.sum_eq_single μ]
      · simp [minkowskiMatrix, sq]
      · intro ν _ h; simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ h.symm]
      · simp
  simp only [h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
  ring_nf

/-- **The estimate behind Step 1.1**: `|g(X, X) - m(X, X)| < δ (d + 1) |X|²` for `X ≠ 0`. -/
theorem IsNearMinkowskiChart.abs_sub_lt (h : g.IsNearMinkowskiChart n δ ε φ) (hx : x ∈ coordBox d ε) (hX : X ≠ 0) :
    |g.val (φ.symm x) (chartVector φ x X) (chartVector φ x X) - (‖X‖ ^ 2 - 2 * X 0 ^ 2)| < δ * (d + 1) * ‖X‖ ^ 2 := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt (h.near x hx 0 0)
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ, X μ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hX (by ext μ; simpa using h0 μ)
  have h1 : g.val (φ.symm x) (chartVector φ x X) (chartVector φ x X) - (‖X‖ ^ 2 - 2 * X 0 ^ 2) =
      ∑ μ, ∑ ν, X μ * X ν * (g.components φ x μ ν - minkowskiMatrix d μ ν) := by
    rw [val_chartVector_self, ← sum_minkowskiMatrix, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
  have hle : ∀ μ ν, |X μ * X ν * (g.components φ x μ ν - minkowskiMatrix d μ ν)| ≤ |X μ| * |X ν| * δ := fun μ ν ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h.near x hx μ ν).le (by positivity)
  have h2 : ∑ μ, ∑ ν, |X μ * X ν * (g.components φ x μ ν - minkowskiMatrix d μ ν)| < ∑ μ, ∑ ν, |X μ| * |X ν| * δ := by
    refine Finset.sum_lt_sum (fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ hle μ ν) ⟨μ₀, Finset.mem_univ _, ?_⟩
    refine Finset.sum_lt_sum (fun ν _ ↦ hle μ₀ ν) ⟨μ₀, Finset.mem_univ _, ?_⟩
    rw [abs_mul, abs_mul]
    have := abs_pos.2 hμ₀
    exact mul_lt_mul_of_pos_left (h.near x hx μ₀ μ₀) (by positivity)
  have h3 : ∑ μ, ∑ ν, |X μ| * |X ν| * δ = δ * (∑ μ, |X μ|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
  have h4 : (∑ μ, |X μ|) ^ 2 ≤ (d + 1) * ‖X‖ ^ 2 := by
    have h5 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun μ ↦ |X μ|)
    simpa [EuclideanSpace.norm_sq_eq] using h5
  rw [h1]
  calc _ ≤ ∑ μ, ∑ ν, |X μ * X ν * (g.components φ x μ ν - minkowskiMatrix d μ ν)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ < _ := h2
    _ = δ * (∑ μ, |X μ|) ^ 2 := h3
    _ ≤ δ * ((d + 1) * ‖X‖ ^ 2) := by gcongr
    _ = _ := by ring

end Metric

/-- The `δ` of Step 1.1: `7 / (32 (d + 1))`. -/
def coneDelta (d : ℕ) : ℝ := 7 / (32 * (d + 1))

theorem coneDelta_pos (d : ℕ) : 0 < coneDelta d := by unfold coneDelta; positivity

theorem coneDelta_mul (d : ℕ) : coneDelta d * (d + 1) = 7 / 32 := by unfold coneDelta; field_simp

namespace Metric.IsNearMinkowskiChart

variable {g : Metric E M} {n : ℕ∞ω} {δ ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)} {x X : CoordSpace d}

theorem of_le (h : g.IsNearMinkowskiChart n δ ε φ) {δ' : ℝ} (hδ : δ ≤ δ') : g.IsNearMinkowskiChart n δ' ε φ :=
  ⟨h.pos, h.target_eq, h.contMDiffOn, h.contMDiffOn_symm, fun x hx μ ν ↦ (h.near x hx μ ν).trans_le hδ⟩

theorem mem_target (h : g.IsNearMinkowskiChart n δ ε φ) : x ∈ φ.target ↔ x ∈ coordBox d ε := by
  rw [h.target_eq]; rfl

variable (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ)
include h

private theorem bound (hx : x ∈ coordBox d ε) (hX : X ≠ 0) :
    |g.val (φ.symm x) (chartVector φ x X) (chartVector φ x X) - (‖X‖ ^ 2 - 2 * X 0 ^ 2)| < 7 / 32 * ‖X‖ ^ 2 := by
  have := h.abs_sub_lt hx hX
  rwa [coneDelta_mul] at this

/-- **Step 1.1**: the vectors of the forward and backward cones `C^±_{5/6}` are timelike. -/
theorem isTimelike_of_lt (hx : x ∈ coordBox d ε) (hX : 5 / 6 * ‖X‖ < |X 0|) : g.IsTimelike (chartVector φ x X) := by
  have hX0 : X ≠ 0 := by rintro rfl; simp at hX
  have h1 := (abs_lt.1 (h.bound hx hX0)).2
  have h2 : (5 / 6 * ‖X‖) ^ 2 < X 0 ^ 2 := by rw [← sq_abs (X 0)]; gcongr
  have h3 : 0 < ‖X‖ ^ 2 := by positivity
  unfold Metric.IsTimelike
  nlinarith

/-- **Step 1.1**: outside the closed cones no vector is causal; `|X₀| ≤ 5/8 |X|`, `X ≠ 0`, gives `g(X, X) > 0`. -/
theorem val_pos_of_le (hx : x ∈ coordBox d ε) (hX0 : X ≠ 0) (hX : |X 0| ≤ 5 / 8 * ‖X‖) :
    0 < g.val (φ.symm x) (chartVector φ x X) (chartVector φ x X) := by
  have h1 := (abs_lt.1 (h.bound hx hX0)).1
  have h2 : X 0 ^ 2 ≤ (5 / 8 * ‖X‖) ^ 2 := by rw [← sq_abs (X 0)]; gcongr
  nlinarith

/-- **Step 1.1**: « all vectors in `C^c_{5/8}` are spacelike ». -/
theorem val_pos_of_mem_coneSpace (hx : x ∈ coordBox d ε) (hX : X ∈ coneSpace d (5 / 8)) :
    0 < g.val (φ.symm x) (chartVector φ x X) (chartVector φ x X) :=
  h.val_pos_of_le hx (mem_coneSpace.1 hX).1 (mem_coneSpace.1 hX).2.le

end Metric.IsNearMinkowskiChart

/-! ## 3. The time orientation -/

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} {n : ℕ∞ω} {δ ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)}
  {x X : CoordSpace d}

/-- A future causal vector plus a future timelike one is future timelike. -/
theorem IsFutureCausal.add_isFutureTimelike {q : M} {v w : TangentSpace 𝓘(ℝ, E) q} (hv : τ.IsFutureCausal v)
    (hw : τ.IsFutureTimelike w) : τ.IsFutureTimelike (v + w) := by
  have h1 : g.val q w v < 0 := g.val_neg_of_val_neg (τ.timelike q) hw.1 hw.2 hv.1 hv.2
  have h2 := hv.1.2
  have h3 : g.val q w w < 0 := hw.1
  refine ⟨?_, ?_⟩
  · have : g.val q (v + w) (v + w) = g.val q v v + 2 * g.val q w v + g.val q w w := by
      simp only [map_add, add_apply, g.symm q v w]; ring
    unfold Metric.IsTimelike
    rw [this]; linarith
  · rw [map_add]; exact add_neg hv.2 hw.2

variable (τ) in
/-- The chart `φ` is **future-directed**: `∂/∂x₀` is future-directed timelike at every point of its domain. -/
def IsFutureChart (φ : OpenPartialHomeomorph M (CoordSpace d)) : Prop :=
  ∀ x ∈ φ.target, τ.IsFutureTimelike (chartVector (E := E) φ x (stdVec 0))

theorem _root_.Lorentz.continuousOn_chartVector (hn : n ≠ 0)
    (hφ : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n φ.symm φ.target) (X : CoordSpace d) :
    ContinuousOn (fun x ↦ (⟨φ.symm x, chartVector φ x X⟩ : TangentBundle 𝓘(ℝ, E) M)) φ.target := by
  have h1 := (hφ.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).continuousOn_tangentMapWithin le_rfl
    φ.open_target.uniqueMDiffOn
  have h2 : Continuous fun x : CoordSpace d ↦ (⟨x, X⟩ : TangentBundle 𝓘(ℝ, CoordSpace d) (CoordSpace d)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, CoordSpace d)).symm.continuous.comp
      (f := fun x : CoordSpace d ↦ ((x, X) : ModelProd (CoordSpace d) (CoordSpace d)))
      (continuous_id.prodMk continuous_const)
  refine (h1.comp h2.continuousOn fun x hx ↦ hx).congr fun x hx ↦ ?_
  have h3 := tangentMapWithin_eq_tangentMap (p := (⟨x, X⟩ : TangentBundle 𝓘(ℝ, CoordSpace d) (CoordSpace d)))
    (φ.open_target.uniqueMDiffOn x hx)
    ((hφ.contMDiffAt (φ.open_target.mem_nhds hx)).mdifferentiableAt hn)
  exact h3.symm

/-- **The time orientation of the chart is constant**: future-directed at one point, future-directed everywhere. -/
theorem isFutureChart_of_mem (hn : n ≠ 0) (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) {x₀ : CoordSpace d}
    (hx₀ : x₀ ∈ coordBox d ε) (h0 : τ.IsFutureTimelike (chartVector (E := E) φ x₀ (stdVec 0))) : τ.IsFutureChart φ := by
  have ht : ∀ x ∈ coordBox d ε, g.IsTimelike (chartVector φ x (stdVec 0)) := fun x hx ↦
    h.isTimelike_of_lt hx (by simp; norm_num)
  have hc : ContinuousOn (fun x ↦ g.val (φ.symm x) (τ.field (φ.symm x)) (chartVector φ x (stdVec 0)))
      (coordBox d ε) := by
    have h1 := τ.continuous_val_field.comp_continuousOn (continuousOn_chartVector hn h.contMDiffOn_symm (stdVec 0))
    rw [h.target_eq] at h1
    exact h1
  intro x hx
  rw [h.mem_target] at hx
  refine ⟨ht x hx, ?_⟩
  by_contra h1
  obtain ⟨z, hz, hz0⟩ := (convex_coordBox d ε).isPreconnected.intermediate_value hx₀ hx hc ⟨h0.2.le, not_lt.1 h1⟩
  exact τ.val_field_ne_zero (ht z hz).isCausalVector hz0

/-- « In particular, this fixes a time orientation »: the chart is future-directed for `τ` or for the opposite
orientation. -/
theorem isFutureChart_or_reverse (τ : TimeOrientation g) (hn : n ≠ 0)
    (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) : τ.IsFutureChart φ ∨ τ.reverse.IsFutureChart φ := by
  have h0 := zero_mem_coordBox (d := d) h.pos
  have ht : g.IsTimelike (chartVector φ (0 : CoordSpace d) (stdVec 0)) := h.isTimelike_of_lt h0 (by simp; norm_num)
  exact (ht.future_or_past (τ := τ)).imp (isFutureChart_of_mem hn h h0) fun h1 ↦
    isFutureChart_of_mem hn h h0 (reverse_isFutureTimelike_iff_isPastTimelike.2 h1)

section Vectors

variable (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) (hτ : τ.IsFutureChart φ)
include h hτ

/-- A future causal vector has a positive time component. -/
theorem pos_of_isFutureCausal (hx : x ∈ coordBox d ε) (hX : τ.IsFutureCausal (chartVector (E := E) φ x X)) :
    0 < X 0 := by
  have hX0 : X ≠ 0 := by
    rintro rfl
    exact hX.1.1 (chartVector_zero φ x)
  by_contra hn
  rcases (not_lt.1 hn).eq_or_lt with h0 | h0
  · exact absurd hX.1.2 (not_le.2 (h.val_pos_of_le hx hX0 (by rw [h0, abs_zero]; positivity)))
  · -- `X - X₀ e₀` would be timelike with no time component
    have h1 := hX.add_isFutureTimelike ((hτ x (h.mem_target.2 hx)).smul (k := -X 0) (by linarith))
    rw [← chartVector_smul, ← chartVector_add] at h1
    set w := X + (-X 0) • stdVec 0 with hw
    have hw0 : w 0 = 0 := by simp [hw]
    have hwne : w ≠ 0 := by
      intro h2
      rw [h2, chartVector_zero] at h1
      exact h1.isFutureCausal.1.1 rfl
    exact lt_asymm h1.1 (h.val_pos_of_le hx hwne (by rw [hw0, abs_zero]; positivity))

/-- **Step 1.1**: « all vectors in `C⁺_{5/6}` are future directed timelike ». -/
theorem isFutureTimelike_of_mem_conePlus (hx : x ∈ coordBox d ε) (hX : X ∈ conePlus d (5 / 6)) :
    τ.IsFutureTimelike (chartVector (E := E) φ x X) := by
  rw [mem_conePlus (by norm_num)] at hX
  have h0 : 0 < X 0 := lt_of_le_of_lt (by positivity) hX
  have ht : g.IsTimelike (chartVector φ x X) := h.isTimelike_of_lt hx (hX.trans_le (le_abs_self _))
  refine (ht.future_or_past (τ := τ)).resolve_right fun h1 ↦ ?_
  have h2 : τ.IsFutureTimelike (chartVector (E := E) φ x (-X)) := by
    rw [chartVector_neg]
    exact ⟨by simpa [Metric.IsTimelike] using ht, by simpa using h1.2⟩
  have h3 := pos_of_isFutureCausal h hτ hx h2.isFutureCausal
  simp only [PiLp.neg_apply] at h3
  linarith

/-- **Step 1.1**: « all vectors in `C⁻_{5/6}` are past directed timelike ». -/
theorem isPastTimelike_of_mem_coneMinus (hx : x ∈ coordBox d ε) (hX : X ∈ coneMinus d (5 / 6)) :
    τ.IsPastTimelike (chartVector (E := E) φ x X) := by
  have h1 := isFutureTimelike_of_mem_conePlus h hτ hx ((neg_mem_conePlus (by norm_num)).2 hX)
  rw [chartVector_neg] at h1
  exact ⟨by simpa [Metric.IsTimelike] using h1.1, by simpa using h1.2⟩

/-- **Step 1.2**: « since `σ` is timelike and future directed, `σ̇ ∈ C⁺_{5/8}` »; for a causal vector too. -/
theorem mem_conePlus_of_isFutureCausal (hx : x ∈ coordBox d ε)
    (hX : τ.IsFutureCausal (chartVector (E := E) φ x X)) : X ∈ conePlus d (5 / 8) := by
  have h0 := pos_of_isFutureCausal h hτ hx hX
  rw [mem_conePlus (by norm_num)]
  by_contra h1
  have hX0 : X ≠ 0 := by rintro rfl; simp at h0
  exact absurd hX.1.2 (not_le.2 (h.val_pos_of_le hx hX0 (by rw [abs_of_pos h0]; exact not_lt.1 h1)))

end Vectors

/-! ## 4. The arcs in the chart -/

/-- The domain `U` of the chart, as an open set. -/
def _root_.Lorentz.chartDomain (φ : OpenPartialHomeomorph M (CoordSpace d)) : Opens M := ⟨φ.source, φ.open_source⟩

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] in
@[simp] theorem _root_.Lorentz.mem_chartDomain {p : M} : p ∈ chartDomain φ ↔ p ∈ φ.source := Iff.rfl

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A C¹ arc in the domain of the chart, read in the chart. -/
theorem IsArc.exists_chart {P : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop} (hn : n ≠ 0)
    (h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) n φ φ.source)
    (h2 : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n φ.symm φ.target) {U : Opens M} (hU : U ≤ chartDomain φ)
    {γ : ℝ → M} {p q : M} (hγ : IsArc P U γ p q) : ∃ Y : ℝ → CoordSpace d, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ φ (γ t)) (Y t) (Icc 0 1) t ∧ P (chartVector (E := E) φ (φ (γ t)) (Y t)) := by
  let A : ∀ t, E →L[ℝ] CoordSpace d := fun t ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) φ (γ t)
  let V : ∀ t, ℝ →L[ℝ] E := fun t ↦ mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t
  refine ⟨fun t ↦ (A t ∘L V t) 1, fun t ht ↦ ?_⟩
  have hs : γ t ∈ φ.source := hU (hγ.mem t ht)
  have h3 := ((h1.contMDiffAt (φ.open_source.mem_nhds hs)).mdifferentiableAt hn).hasMFDerivAt
  have h4 := ((h2.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hs))).mdifferentiableAt hn).hasMFDerivAt
  have h5 := ((hγ.contMDiffOn t ht).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  refine ⟨?_, ?_⟩
  · have h6 : HasFDerivWithinAt (fun t ↦ φ (γ t)) (A t ∘L V t) (Icc 0 1) t :=
      (h3.comp_hasMFDerivWithinAt t h5).hasFDerivWithinAt
    exact h6.hasDerivWithinAt
  · have h6 : (chartVector (E := E) φ (φ (γ t)) ((A t ∘L V t) 1) : E) = Lorentz.velocity (E := E) γ t := by
      have h7 := h4.comp (γ t) h3
      have h8 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ φ) (γ t) (ContinuousLinearMap.id ℝ E) :=
        (hasMFDerivAt_id (I := 𝓘(ℝ, E)) (γ t)).congr_of_eventuallyEq
          (by filter_upwards [φ.open_source.mem_nhds hs] with z hz using φ.left_inv hz)
      exact congrArg (fun L : E →L[ℝ] E ↦ L (Lorentz.velocity (E := E) γ t)) (hasMFDerivAt_unique h7 h8)
    have h7 := tangentBundle_mk_eq (E := E) (M := M) (φ.left_inv hs) h6
    exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ P p.2) h7).mpr (hγ.velocity t ht)

/-- A segment of the box is an arc of `M`, if its direction satisfies `P`. -/
theorem isArc_segment {P : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop} (hn : n ≠ 0)
    (h : g.IsNearMinkowskiChart n δ ε φ) {x y : CoordSpace d} (hx : x ∈ coordBox d ε) (hy : y ∈ coordBox d ε)
    (hP : ∀ z ∈ coordBox d ε, P (chartVector (E := E) φ z (y - x))) :
    IsArc P (chartDomain φ) (fun t ↦ φ.symm (x + t • (y - x))) (φ.symm x) (φ.symm y) := by
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ coordBox d ε := fun t ht ↦
    (convex_coordBox d ε).add_smul_sub_mem hx hy ht
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ ↦ φ.symm (x + t • (y - x))) (Icc 0 1) :=
    (h.contMDiffOn_symm.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).comp
      (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) fun t ht ↦ h.mem_target.2 (hz t ht)
  refine ⟨hc, fun t ht ↦ φ.map_target (h.mem_target.2 (hz t ht)), fun t ht ↦ ?_, by simp, by simp⟩
  have h1 := ((h.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds
    (h.mem_target.2 (hz t ht)))).mdifferentiableAt hn).hasMFDerivAt
  have h2 : HasFDerivWithinAt (fun t : ℝ ↦ x + t • (y - x)) (ContinuousLinearMap.toSpanSingleton ℝ (y - x))
      (Icc 0 1) t := by
    have : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact this.hasFDerivAt.hasFDerivWithinAt
  have h3 := (h1.comp_hasMFDerivWithinAt t h2.hasMFDerivWithinAt).mfderivWithin
    (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
  have h4 : (Lorentz.velocity (E := E) (fun t : ℝ ↦ φ.symm (x + t • (y - x))) t : E) =
      chartVector (E := E) φ (x + t • (y - x)) (y - x) := by
    unfold Lorentz.velocity
    refine (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h3).trans ?_
    change mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) φ.symm (x + t • (y - x))
      (ContinuousLinearMap.toSpanSingleton ℝ (y - x) (1 : ℝ)) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl
  exact (congrArg (fun v : E ↦ P (x := φ.symm (x + t • (y - x))) v) h4).mpr (hP _ (hz t ht))

/-! ## 5. The sandwich -/

section Sandwich

variable (hn : n ≠ 0) (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) (hτ : τ.IsFutureChart φ)
include hn h hτ

/-- **The outer cone** ((3.2), first line) for one causal arc of the domain of the chart. -/
theorem sub_mem_conePlus_of_causalStep {p q : M} (hpq : τ.CausalStep (chartDomain φ) p q) :
    φ q - φ p ∈ conePlus d (5 / 8) := by
  obtain ⟨γ, hγ⟩ := hpq
  obtain ⟨Y, hY⟩ := IsArc.exists_chart (P := fun v ↦ τ.IsFutureCausal v) hn h.contMDiffOn h.contMDiffOn_symm le_rfl hγ
  have h1 := sub_mem_conePlus_of_hasDerivWithinAt (by norm_num) (fun t ht ↦ (hY t ht).1) fun t ht ↦
    mem_conePlus_of_isFutureCausal h hτ (h.mem_target.1 (φ.map_source (hγ.mem t ht))) (hY t ht).2
  rwa [hγ.source, hγ.target] at h1

/-- **The outer cone** ((3.2), first line), for `≤`: `J⁺(p, U) ∖ {p} ⊆ p + C⁺_{5/8}`. -/
theorem eq_or_sub_mem_conePlus_of_le {p q : M} (hpq : τ.causality.le (chartDomain φ) p q) :
    p = q ∨ φ q - φ p ∈ conePlus d (5 / 8) := by
  rcases hpq with ⟨h1, -⟩ | h1
  · exact Or.inl h1
  · right
    induction h1 with
    | single h1 => exact sub_mem_conePlus_of_causalStep hn h hτ h1
    | @tail b c _ h1 ih =>
      have := conePlus_add (by norm_num) (sub_mem_conePlus_of_causalStep hn h hτ h1) ih
      rwa [sub_add_sub_cancel] at this

/-- **The outer cone** ((3.2), first line): `I⁺(p, U) ⊆ p + C⁺_{5/8}` in the chart. -/
theorem sub_mem_conePlus_of_lt {p q : M} (hpq : τ.causality.lt (chartDomain φ) p q) :
    φ q - φ p ∈ conePlus d (5 / 8) := by
  have hpq' : TransGen (τ.TimelikeStep (chartDomain φ)) p q := hpq
  clear hpq
  induction hpq' with
  | single h1 => exact sub_mem_conePlus_of_causalStep hn h hτ h1.causalStep
  | @tail b c _ h1 ih =>
    have := conePlus_add (by norm_num) (sub_mem_conePlus_of_causalStep hn h hτ h1.causalStep) ih
    rwa [sub_add_sub_cancel] at this

/-- **The inner cone** (`:1587`): `p + C⁺_{5/6} ⊆ I⁺(p, U)` in the chart, by a segment. -/
theorem lt_of_sub_mem_conePlus {p q : M} (hp : p ∈ φ.source) (hq : q ∈ φ.source) (hpq : φ q - φ p ∈ conePlus d (5 / 6)) :
    τ.causality.lt (chartDomain φ) p q := by
  have h1 := isArc_segment (P := fun v ↦ τ.IsFutureTimelike v) hn h (h.mem_target.1 (φ.map_source hp))
    (h.mem_target.1 (φ.map_source hq)) fun z hz ↦ isFutureTimelike_of_mem_conePlus h hτ hz hpq
  rw [φ.left_inv hp, φ.left_inv hq] at h1
  exact TransGen.single ⟨_, h1⟩

end Sandwich

end TimeOrientation

/-! ## 6. The domain of the chart as a spacetime of its own

`(U, g|_U)` has a time orientation, by `∂/∂x₀`, also when `M` has none. -/

section Domain

variable {φ : OpenPartialHomeomorph M (CoordSpace d)}

/-- The chart `φ`, on the manifold `U`, its domain. -/
def chartOn (φ : OpenPartialHomeomorph M (CoordSpace d)) (p : chartDomain φ) :
    OpenPartialHomeomorph (chartDomain φ) (CoordSpace d) := φ.subtypeRestr ⟨p⟩

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

theorem chartOn_apply (p q : chartDomain φ) : chartOn φ p q = φ q.1 := rfl

theorem chartOn_source (p : chartDomain φ) : (chartOn φ p).source = univ := by
  ext q; simp [chartOn, OpenPartialHomeomorph.subtypeRestr_source, mem_chartDomain.1 q.2]

theorem chartDomain_chartOn (p : chartDomain φ) : chartDomain (chartOn φ p) = ⊤ :=
  Opens.ext (chartOn_source p)

theorem chartOn_target (p : chartDomain φ) : (chartOn φ p).target = φ.target := by
  ext y
  constructor
  · intro hy
    have h1 := (chartOn φ p).right_inv hy
    rw [chartOn_apply] at h1
    rw [← h1]
    exact φ.map_source ((chartOn φ p).symm y).2
  · intro hy
    have h1 : (⟨φ.symm y, φ.map_target hy⟩ : chartDomain φ) ∈ (chartOn φ p).source := by rw [chartOn_source]; trivial
    have h2 := (chartOn φ p).map_source h1
    rwa [chartOn_apply, φ.right_inv hy] at h2

theorem chartOn_symm (p : chartDomain φ) {y : CoordSpace d} (hy : y ∈ φ.target) :
    ((chartOn φ p).symm y).1 = φ.symm y := by
  have hy' : y ∈ (chartOn φ p).target := by rwa [chartOn_target]
  have h1 := (chartOn φ p).right_inv hy'
  rw [chartOn_apply] at h1
  rw [← h1, φ.left_inv ((chartOn φ p).symm y).2, h1]

end Domain

variable {g : Metric E M} {n : ℕ∞ω} {δ ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)}

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The coordinate vectors of `φ` on the manifold `U` and on `M` are the same. -/
theorem chartVector_chartOn (hn : n ≠ 0) (hφ : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n φ.symm φ.target)
    (hφ' : ∀ p : chartDomain φ, ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n (chartOn φ p).symm φ.target)
    (p : chartDomain φ) {x : CoordSpace d} (hx : x ∈ φ.target) (X : CoordSpace d) :
    (chartVector (E := E) (chartOn φ p) x X : E) = chartVector (E := E) φ x X := by
  have h1 : MDifferentiableAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (chartOn φ p).symm x :=
    ((hφ' p).contMDiffAt (φ.open_target.mem_nhds hx)).mdifferentiableAt hn
  have h2 : MDifferentiableAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) φ.symm x :=
    (hφ.contMDiffAt (φ.open_target.mem_nhds hx)).mdifferentiableAt hn
  have h3 : (fun y ↦ ((chartOn φ p).symm y).1) =ᶠ[𝓝 x] φ.symm := by
    filter_upwards [φ.open_target.mem_nhds hx] with y hy using chartOn_symm p hy
  have h4 : MDifferentiableAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (fun y ↦ ((chartOn φ p).symm y).1) x :=
    h2.congr_of_eventuallyEq h3
  have h5 : ∀ Z : CoordSpace d, (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (chartOn φ p).symm x Z : E) =
      mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (fun y ↦ ((chartOn φ p).symm y).1) x Z := by
    intro Z
    unfold mfderiv
    rw [if_pos h1, if_pos h4]
    rfl
  refine (h5 X).trans ?_
  exact congrArg (fun L : CoordSpace d →L[ℝ] E ↦ L X) h3.mfderiv_eq

/-- **The chart is near-Minkowskian for the spacetime `(U, g|_U)`.** -/
theorem Metric.IsNearMinkowskiChart.chartOn (hn : n ≠ 0) (h : g.IsNearMinkowskiChart n δ ε φ) (p : chartDomain φ) :
    (g.restrict (chartDomain φ)).IsNearMinkowskiChart n δ ε (chartOn φ p) := by
  have hs : ∀ p : chartDomain φ, ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n (Lorentz.chartOn φ p).symm φ.target := by
    intro p x hx
    refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 ?_
    exact (h.contMDiffOn_symm x hx).congr (fun y hy ↦ chartOn_symm p hy) (chartOn_symm p hx)
  refine ⟨h.pos, by rw [chartOn_target, h.target_eq], ?_, by rw [chartOn_target]; exact hs p, fun x hx μ ν ↦ ?_⟩
  · intro q _
    exact ((h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds q.2)).comp q
      (contMDiff_subtype_val q)).contMDiffWithinAt
  · have hxt := h.mem_target.2 hx
    have h1 : (g.restrict (chartDomain φ)).components (Lorentz.chartOn φ p) x μ ν = g.components φ x μ ν := by
      change g.form ((Lorentz.chartOn φ p).symm x).1 (chartVector (E := E) (Lorentz.chartOn φ p) x (stdVec μ) : E)
        (chartVector (E := E) (Lorentz.chartOn φ p) x (stdVec ν) : E) = _
      rw [chartVector_chartOn hn h.contMDiffOn_symm hs p hxt, chartVector_chartOn hn h.contMDiffOn_symm hs p hxt,
        chartOn_symm p hxt]
      rfl
    rw [h1]
    exact h.near x hx μ ν

namespace TimeOrientation

/-- The time orientation `σ` of the spacetime `(U, g|_U)` is the one by `∂/∂x₀`: this vector is future-directed at every
point of `U`. -/
def IsChartOrientation (φ : OpenPartialHomeomorph M (CoordSpace d)) (σ : TimeOrientation (g.restrict (chartDomain φ))) :
    Prop :=
  ∀ q : chartDomain φ, σ.IsFutureTimelike (x := q) (chartVector (E := E) φ (φ q) (stdVec 0) : E)

/-- A time orientation of `M` for which `φ` is future-directed gives one of `U`. -/
theorem IsFutureChart.isChartOrientation {τ : TimeOrientation g} (hτ : τ.IsFutureChart φ) :
    IsChartOrientation φ (τ.restrict (chartDomain φ)) := by
  intro q
  have h1 := hτ (φ q) (φ.map_source q.2)
  have h2 := tangentBundle_mk_eq (E := E) (M := M) (φ.left_inv q.2)
    (rfl : (chartVector (E := E) φ (φ q) (stdVec 0) : E) = chartVector (E := E) φ (φ q) (stdVec 0))
  exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ τ.IsFutureTimelike p.2) h2).mp h1

/-- **The time orientation of `U` by `∂/∂x₀`** exists, with no time orientation of `M` (`:1583`, « this fixes a time
orientation on `Õ` »). -/
theorem exists_isChartOrientation (hn : n ≠ 0) (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) :
    ∃ σ : TimeOrientation (g.restrict (chartDomain φ)), IsChartOrientation φ σ := by
  let Z : M → E := fun q ↦ chartVector (E := E) φ (φ q) (stdVec 0)
  have ht : ∀ q ∈ φ.source, g.IsTimelike (x := q) (Z q) := by
    intro q hq
    have h1 : g.IsTimelike (chartVector φ (φ q) (stdVec 0)) :=
      h.isTimelike_of_lt (h.mem_target.1 (φ.map_source hq)) (by simp; norm_num)
    have h2 := tangentBundle_mk_eq (E := E) (M := M) (φ.left_inv hq) (rfl : Z q = Z q)
    exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ g.IsTimelike p.2) h2).mp h1
  have hc : ContinuousOn (fun q ↦ (⟨q, Z q⟩ : TangentBundle 𝓘(ℝ, E) M)) φ.source :=
    ((continuousOn_chartVector hn h.contMDiffOn_symm (stdVec 0)).comp φ.continuousOn φ.mapsTo).congr fun q hq ↦
      tangentBundle_mk_eq (E := E) (M := M) (φ.left_inv hq).symm rfl
  let σ : TimeOrientation (g.restrict (chartDomain φ)) :=
    { field := fun q ↦ Z q
      continuous_field := (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).1 fun q ↦
        (contMDiffAt_field_opens (W := chartDomain φ) Z 0 q).2 <| by
          have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0 (fun q ↦ (⟨q, Z q⟩ : TangentBundle 𝓘(ℝ, E) M)) φ.source :=
            contMDiffOn_zero_iff.2 hc
          exact h1.contMDiffAt (φ.open_source.mem_nhds q.2)
      timelike := fun q ↦ ht q q.2 }
  exact ⟨σ, fun q ↦ σ.isFutureTimelike_field q⟩

variable {σ : TimeOrientation (g.restrict (chartDomain φ))}

/-- On the manifold `U` the chart is future-directed. -/
theorem IsChartOrientation.isFutureChart (hn : n ≠ 0) (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ)
    (hσ : IsChartOrientation φ σ) (p : chartDomain φ) : σ.IsFutureChart (chartOn φ p) := by
  intro x hx
  have h' := h.chartOn hn p
  have hs : ∀ p : chartDomain φ, ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n (chartOn φ p).symm φ.target := fun p ↦ by
    have := (h.chartOn hn p).contMDiffOn_symm; rwa [chartOn_target] at this
  have hx' : x ∈ φ.target := by rwa [chartOn_target] at hx
  have h1 := hσ ((chartOn φ p).symm x)
  have h2 : φ ((chartOn φ p).symm x).1 = x := by rw [chartOn_symm p hx', φ.right_inv hx']
  rw [h2, ← chartVector_chartOn hn h.contMDiffOn_symm hs p hx'] at h1
  exact h1

/-- **`I⁺(x, (-ε, ε)^{d+1})`**: the timelike future of Definition 2.2, in the spacetime `(U, g|_U)` with the time
orientation `σ`, `U` the domain of the chart (Remark 2.3), of the point with coordinates `x`; read in the chart. The curves
are piecewise of class C^n. -/
def chartFuture (φ : OpenPartialHomeomorph M (CoordSpace d)) (σ : TimeOrientation (g.restrict (chartDomain φ))) (n : ℕ∞ω)
    (x : CoordSpace d) : Set (CoordSpace d) :=
  {y | ∃ p : chartDomain φ, φ p = x ∧ ∃ q ∈ σ.timelikeFuture n p, φ q = y}

/-- **`I⁻(x, (-ε, ε)^{d+1})`**, the timelike past. -/
def chartPast (φ : OpenPartialHomeomorph M (CoordSpace d)) (σ : TimeOrientation (g.restrict (chartDomain φ))) (n : ℕ∞ω)
    (x : CoordSpace d) : Set (CoordSpace d) :=
  {y | ∃ p : chartDomain φ, φ p = x ∧ ∃ q ∈ σ.timelikePast n p, φ q = y}

section Sandwich

variable (hn : n ≠ 0) (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) (hσ : IsChartOrientation φ σ)
include hn h hσ

/-- **Step 1.1** at the points of `U`: the vectors of `C⁺_{5/6}` are future-directed timelike, those of `C⁻_{5/6}`
past-directed timelike, those of `C^c_{5/8}` spacelike. -/
theorem IsChartOrientation.vectors (q : chartDomain φ) :
    (∀ X ∈ conePlus d (5 / 6), σ.IsFutureTimelike (x := q) (chartVector (E := E) φ (φ q) X : E)) ∧
      (∀ X ∈ coneMinus d (5 / 6), σ.IsPastTimelike (x := q) (chartVector (E := E) φ (φ q) X : E)) ∧
      ∀ X ∈ coneSpace d (5 / 8), 0 < g.form q (chartVector (E := E) φ (φ q) X) (chartVector (E := E) φ (φ q) X) := by
  have h' := h.chartOn hn q
  have hσ' := hσ.isFutureChart hn h q
  have hs : ∀ p : chartDomain φ, ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) n (chartOn φ p).symm φ.target := fun p ↦ by
    have := (h.chartOn hn p).contMDiffOn_symm; rwa [chartOn_target] at this
  have hx := φ.map_source q.2
  have hxb := h.mem_target.1 hx
  have h2 : (chartOn φ q).symm (φ q) = q := Subtype.ext (by rw [chartOn_symm q hx, φ.left_inv q.2])
  have h3 : ∀ X, (⟨(chartOn φ q).symm (φ q), chartVector (chartOn φ q) (φ q) X⟩ : TangentBundle 𝓘(ℝ, E) (chartDomain φ)) =
      ⟨q, (chartVector (E := E) φ (φ q) X : E)⟩ := fun X ↦
    tangentBundle_mk_eq (E := E) (M := chartDomain φ) h2 (chartVector_chartOn hn h.contMDiffOn_symm hs q hx X)
  refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) (chartDomain φ) ↦ σ.IsFutureTimelike p.2) (h3 X)).mp
      (isFutureTimelike_of_mem_conePlus h' hσ' hxb hX)
  · exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) (chartDomain φ) ↦ σ.IsPastTimelike p.2) (h3 X)).mp
      (isPastTimelike_of_mem_coneMinus h' hσ' hxb hX)
  · exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) (chartDomain φ) ↦
      0 < (g.restrict (chartDomain φ)).val p.1 p.2 p.2) (h3 X)).mp (h'.val_pos_of_mem_coneSpace hxb hX)

/-- The two cones on the manifold `U`. -/
theorem IsChartOrientation.cones (p q : chartDomain φ) :
    (φ q - φ p ∈ conePlus d (5 / 6) → σ.causality.lt ⊤ p q) ∧
      (σ.causality.lt ⊤ p q → φ q - φ p ∈ conePlus d (5 / 8)) ∧
      (σ.causality.le ⊤ p q → p = q ∨ φ q - φ p ∈ conePlus d (5 / 8)) := by
  have h' := h.chartOn hn p
  have hσ' := hσ.isFutureChart hn h p
  have hU := chartDomain_chartOn p
  have hs : ∀ q, q ∈ (chartOn φ p).source := fun q ↦ by rw [chartOn_source]; trivial
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · rw [← hU]; exact lt_of_sub_mem_conePlus hn h' hσ' (hs p) (hs q) h1
  · rw [← hU] at h1; exact sub_mem_conePlus_of_lt hn h' hσ' h1
  · rw [← hU] at h1; exact eq_or_sub_mem_conePlus_of_le hn h' hσ' h1

/-- **The cone sandwich**, (3.2) and `:1587–1588`: for `x ∈ (-ε, ε)^{d+1}`,
`(x + C⁺_{5/6}) ∩ (-ε, ε)^{d+1} ⊆ I⁺(x, (-ε, ε)^{d+1}) ⊆ (x + C⁺_{5/8}) ∩ (-ε, ε)^{d+1}`, and the same for the past. -/
theorem cone_sandwich [IsManifold 𝓘(ℝ, E) n M] {x : CoordSpace d} (hx : x ∈ coordBox d ε) :
    ((x + ·) '' conePlus d (5 / 6) ∩ coordBox d ε ⊆ chartFuture φ σ n x ∧
      chartFuture φ σ n x ⊆ (x + ·) '' conePlus d (5 / 8) ∩ coordBox d ε) ∧
    ((x + ·) '' coneMinus d (5 / 6) ∩ coordBox d ε ⊆ chartPast φ σ n x ∧
      chartPast φ σ n x ⊆ (x + ·) '' coneMinus d (5 / 8) ∩ coordBox d ε) := by
  have hxt := h.mem_target.2 hx
  have hmem : ∀ q : chartDomain φ, φ q ∈ coordBox d ε := fun q ↦ h.mem_target.1 (φ.map_source q.2)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨⟨X, hX, rfl⟩, hy⟩
    have hyt := h.mem_target.2 hy
    refine ⟨⟨φ.symm x, φ.map_target hxt⟩, φ.right_inv hxt, ⟨φ.symm (x + X), φ.map_target hyt⟩,
      (curveLt_iff hn).2 ((hσ.cones hn h _ _).1 ?_), φ.right_inv hyt⟩
    change φ (φ.symm (x + X)) - φ (φ.symm x) ∈ _
    rw [φ.right_inv hxt, φ.right_inv hyt, add_sub_cancel_left]
    exact hX
  · rintro _ ⟨p, rfl, q, hq, rfl⟩
    exact ⟨⟨φ q - φ p, (hσ.cones hn h p q).2.1 ((curveLt_iff hn).1 hq), by simp⟩, hmem q⟩
  · rintro _ ⟨⟨X, hX, rfl⟩, hy⟩
    have hyt := h.mem_target.2 hy
    refine ⟨⟨φ.symm x, φ.map_target hxt⟩, φ.right_inv hxt, ⟨φ.symm (x + X), φ.map_target hyt⟩,
      (curveGt_iff hn).2 ((hσ.cones hn h _ _).1 ?_), φ.right_inv hyt⟩
    change φ (φ.symm x) - φ (φ.symm (x + X)) ∈ _
    rw [φ.right_inv hxt, φ.right_inv hyt, show x - (x + X) = -X by abel]
    exact (neg_mem_conePlus (by norm_num)).2 hX
  · rintro _ ⟨p, rfl, q, hq, rfl⟩
    refine ⟨⟨φ q - φ p, (neg_mem_conePlus (by norm_num)).1 ?_, by simp⟩, hmem q⟩
    rw [neg_sub]
    exact (hσ.cones hn h q p).2.1 ((curveGt_iff hn).1 hq)

end Sandwich

end TimeOrientation

end Lorentz
