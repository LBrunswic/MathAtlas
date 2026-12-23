import Lorentz.Schwarzschild.Radial
import Lorentz.WarpedProduct
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The exterior and the interior of the Schwarzschild spacetime of dimension `d + 1 ≥ 4`

Programme target T-loc-schw-regions (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex`). **No label is marked**: § 4.1 has no
ledger row.

> `\gext = -(1 - 2m/r^{d-2}) dt² + (1 - 2m/r^{d-2})^{-1} dr² + r² \mathring{γ}_{d-1}` […] We define a time-orientation on `(\Mext, \gext)` by stipulating that `∂/∂t` is future
> directed. (`:648–654`)
> We define a time-orientation on `(\Mint, \gint)` by stipulating that `-∂/∂r` is future directed. (`:664`)

* **`Exterior d m`, `Interior d m`**: `ℝ × ]r₊, ∞[ × S^{d-1}` and `ℝ × ]0, r₊[ × S^{d-1}`, as warped products over the half-planes `extPlane`, `intPlane`; a point is `((t, r),
  θ)`, so `t = x.1.1.1`, `r = x.1.1.2`,
  `θ = x.2`. Connected.
* **`extMetric`, `intMetric`** with the printed formula (`extMetric_form`, `intMetric_form`), of class C^n for every `n`, analytic included; **`extTime`, `intTime`**, by `∂_t` and `-∂_r`.
* The future timelike and causal vectors, by their components: `extTime_isFutureTimelike_iff`, `intTime_isFutureTimelike_iff` (with (RVel), `:1450`), and the causal ones.
* `optMetric`: `h_ext = D⁻¹ g_ext = -dt² + D⁻² dr² + (r²/D) γ̊` (`:848`), with the same causality and the same timelike curves as `g_ext`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3` | ✓ carried, `[Fact (3 ≤ d)]` |
| `m > 0` | ✓ carried, `[Fact (0 < m)]` |

## SCOPE (disclosed)

* The order of the factors: `(ℝ × ]r₊, ∞[) × S^{d-1}`, the first factor an open set of `ℝ²`. The model vector space is `(ℝ × ℝ) × ℝ^{d-1}`, of dimension `d + 1` (`finrank_model`).
* That the metrics are Ricci-flat, which the paper recalls from the literature (`:652`), is not here.
* `optMetric` is a metric on `(ℝ × ]r₊, ∞[) × S^{d-1}`; the Riemannian manifold `]r₊, ∞[ × S^{d-1}` with the optical metric is not defined.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable (d : ℕ) (m : ℝ)

/-! ### The spheres -/

/-- The unit sphere `S^{d-1}` of `ℝ^d`. -/
abbrev Sph : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The model space of the regions, `ℝ² × ℝ^{d-1}`. -/
abbrev Model : Type := (ℝ × ℝ) × EuclideanSpace ℝ (Fin (d - 1))

scoped instance fact_finrank [hd : Fact (3 ≤ d)] : Fact (finrank ℝ (EuclideanSpace ℝ (Fin d)) = (d - 1) + 1) :=
  ⟨by have := hd.out; rw [finrank_euclideanSpace_fin]; omega⟩

theorem finrank_model [hd : Fact (3 ≤ d)] : finrank ℝ (Model d) = d + 1 := by
  have := hd.out
  simp only [Model, finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega

theorem isConnected_sph [hd : Fact (3 ≤ d)] : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  refine isConnected_sphere ?_ _ zero_le_one
  rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < d by have := hd.out; omega)

scoped instance connectedSpace_sph [Fact (3 ≤ d)] : ConnectedSpace (Sph d) := isConnected_iff_connectedSpace.1 (isConnected_sph d)

/-! ### The half-planes of the coordinates `(t, r)` -/

/-- `ℝ × ]r₊, ∞[`. -/
def extPlane : Opens (ℝ × ℝ) := ⟨{p | rPlus d m < p.2}, isOpen_lt continuous_const continuous_snd⟩

/-- `ℝ × ]0, r₊[`. -/
def intPlane : Opens (ℝ × ℝ) := ⟨{p | 0 < p.2 ∧ p.2 < rPlus d m}, (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)⟩

/-- **The manifold `M_ext = ℝ × ](2m)^{1/(d-2)}, ∞[ × S^{d-1}`**, its points written `((t, r), θ)`. -/
abbrev Exterior : Type := extPlane d m × Sph d

/-- **The manifold `M_int = ℝ × ]0, (2m)^{1/(d-2)}[ × S^{d-1}`**, its points written `((t, r), θ)`. -/
abbrev Interior : Type := intPlane d m × Sph d

variable {d m}

theorem mem_extPlane {p : ℝ × ℝ} : p ∈ extPlane d m ↔ rPlus d m < p.2 := Iff.rfl

theorem mem_intPlane {p : ℝ × ℝ} : p ∈ intPlane d m ↔ 0 < p.2 ∧ p.2 < rPlus d m := Iff.rfl

theorem convex_extPlane : Convex ℝ (extPlane d m : Set (ℝ × ℝ)) := convex_halfSpace_gt (LinearMap.isLinear (LinearMap.snd ℝ ℝ ℝ)) _

theorem convex_intPlane : Convex ℝ (intPlane d m : Set (ℝ × ℝ)) :=
  (convex_halfSpace_gt (LinearMap.isLinear (LinearMap.snd ℝ ℝ ℝ)) 0).inter (convex_halfSpace_lt (LinearMap.isLinear (LinearMap.snd ℝ ℝ ℝ)) _)

variable [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

omit hd hm in
scoped instance connectedSpace_extPlane : ConnectedSpace (extPlane d m) :=
  isConnected_iff_connectedSpace.1 ⟨⟨(0, rPlus d m + 1), lt_add_one (rPlus d m)⟩, convex_extPlane.isPreconnected⟩

omit hd in
scoped instance connectedSpace_intPlane : ConnectedSpace (intPlane d m) :=
  isConnected_iff_connectedSpace.1 ⟨⟨(0, rPlus d m / 2), half_pos rPlus_pos, half_lt_self rPlus_pos⟩, convex_intPlane.isPreconnected⟩

omit hd in
theorem ext_radius_pos (p : extPlane d m) : 0 < p.1.2 := rPlus_pos.trans p.2

omit hd hm in
private theorem mul_pos_iff_neg {a b : ℝ} (ha : a < 0) : 0 < a * b ↔ b < 0 :=
  ⟨fun h ↦ not_le.1 fun h' ↦ absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg ha.le h')), mul_pos_of_neg_of_neg ha⟩

/-! ### The metrics -/

omit hd hm in
/-- `-a dt² + b dr²` is Lorentzian also for `a, b < 0`: then `∂_r` is timelike. -/
theorem isLorentzForm_diagForm_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) : IsLorentzForm (diagForm a b) := by
  refine ⟨fun v w ↦ by simp only [diagForm_apply]; ring, (0, 1), by simpa using hb, ?_⟩
  rintro ⟨t, x⟩ h h0
  have hx : x = 0 := by simpa [hb.ne] using h
  subst hx
  have ht : t ≠ 0 := fun h ↦ h0 (by rw [h]; rfl)
  have := mul_pos (neg_pos.2 ha) (mul_self_pos.2 ht)
  simpa using this

variable (d m) in
/-- The field `-D(r) dt² + D(r)⁻¹ dr²`. -/
def planeForm (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := diagForm (D d m p.2) (D d m p.2)⁻¹

omit hd hm in
theorem planeForm_apply (p v w : ℝ × ℝ) : planeForm d m p v w = -(D d m p.2 * (v.1 * w.1)) + (D d m p.2)⁻¹ * (v.2 * w.2) := by
  rw [planeForm, diagForm_apply, neg_mul]

theorem contDiffOn_planeForm (n : ℕ∞ω) {U : Set (ℝ × ℝ)} (hU : ∀ p ∈ U, 0 < p.2 ∧ p.2 ≠ rPlus d m) : ContDiffOn ℝ n (planeForm d m) U := by
  have h1 : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ D d m p.2) U := (contDiffOn_D n).comp contDiffOn_snd fun p hp ↦ (hU p hp).1.ne'
  exact contDiffOn_diagForm h1 (h1.inv fun p hp ↦ (D_ne_zero_iff (hU p hp).1).2 (hU p hp).2)

variable (d m) in
/-- The metric `-D(r) dt² + D(r)⁻¹ dr²` on `ℝ × ]r₊, ∞[`. -/
def extPlaneMetric : Metric (ℝ × ℝ) (extPlane d m) :=
  Metric.ofFormOn (extPlane d m) (planeForm d m) (fun _ hp ↦ isLorentzForm_diagForm (D_pos hp) (inv_pos.2 (D_pos hp)))
    (contDiffOn_planeForm 0 fun _ hp ↦ ⟨rPlus_pos.trans hp, ne_of_gt hp⟩).continuousOn

variable (d m) in
/-- The metric `-D(r) dt² + D(r)⁻¹ dr²` on `ℝ × ]0, r₊[`. -/
def intPlaneMetric : Metric (ℝ × ℝ) (intPlane d m) :=
  Metric.ofFormOn (intPlane d m) (planeForm d m) (fun _ hp ↦ isLorentzForm_diagForm_neg (D_neg hp.1 hp.2) (inv_lt_zero.2 (D_neg hp.1 hp.2)))
    (contDiffOn_planeForm 0 fun _ hp ↦ ⟨hp.1, hp.2.ne⟩).continuousOn

variable (d m) in
/-- The time orientation of the plane `ℝ × ]r₊, ∞[` by `∂_t`. -/
def extPlaneTime : TimeOrientation (extPlaneMetric d m) :=
  TimeOrientation.ofFieldOn (fun _ ↦ (1, 0)) continuousOn_const fun x ↦ by
    change planeForm d m x.1 ((1, 0) : ℝ × ℝ) (1, 0) < 0
    simpa [planeForm_apply] using D_pos x.2

variable (d m) in
/-- The time orientation of the plane `ℝ × ]0, r₊[` by `-∂_r`. -/
def intPlaneTime : TimeOrientation (intPlaneMetric d m) :=
  TimeOrientation.ofFieldOn (fun _ ↦ (0, -1)) continuousOn_const fun x ↦ by
    change planeForm d m x.1 ((0, -1) : ℝ × ℝ) (0, -1) < 0
    simpa [planeForm_apply] using D_neg x.2.1 x.2.2

variable (d) in
/-- The round metric `γ̊` of `S^{d-1}`, as a form on `ℝ^{d-1}`. -/
def sphForm (q : Sph d) : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ :=
  formAt (WarpedProduct.roundMetric (EuclideanSpace ℝ (Fin d)) (d - 1)).inner q

variable (d m) in
/-- **The metric `g_ext = -(1 - 2m/r^{d-2}) dt² + (1 - 2m/r^{d-2})⁻¹ dr² + r² γ̊`** of the exterior, `γ̊` the round metric of `S^{d-1}` (`extMetric_form`). -/
def extMetric : Metric (Model d) (Exterior d m) :=
  WarpedProduct.warpedMetric (extPlaneMetric d m) (WarpedProduct.roundMetric (EuclideanSpace ℝ (Fin d)) (d - 1)) (fun p ↦ p.1.2)
    (continuous_snd.comp continuous_subtype_val) ext_radius_pos

variable (d m) in
/-- **The metric `g_int`** of the interior, by the same formula (`intMetric_form`). -/
def intMetric : Metric (Model d) (Interior d m) :=
  WarpedProduct.warpedMetric (intPlaneMetric d m) (WarpedProduct.roundMetric (EuclideanSpace ℝ (Fin d)) (d - 1)) (fun p ↦ p.1.2)
    (continuous_snd.comp continuous_subtype_val) fun p ↦ p.2.1

variable (d m) in
/-- **The time orientation of `M_ext`: `∂_t` is future-directed.** -/
def extTime : TimeOrientation (extMetric d m) := WarpedProduct.warpedTime _ _ _ (extPlaneTime d m)

variable (d m) in
/-- **The time orientation of `M_int`: `-∂_r` is future-directed.** -/
def intTime : TimeOrientation (intMetric d m) := WarpedProduct.warpedTime _ _ _ (intPlaneTime d m)

theorem extMetric_form (x : Exterior d m) (v w : Model d) : (extMetric d m).form x v w =
    -((1 - 2 * m / x.1.1.2 ^ (d - 2)) * (v.1.1 * w.1.1)) + (1 - 2 * m / x.1.1.2 ^ (d - 2))⁻¹ * (v.1.2 * w.1.2) + x.1.1.2 ^ 2 * sphForm d x.2 v.2 w.2 :=
  congrArg (· + x.1.1.2 ^ 2 * sphForm d x.2 v.2 w.2) (planeForm_apply (d := d) (m := m) x.1.1 v.1 w.1)

theorem intMetric_form (x : Interior d m) (v w : Model d) : (intMetric d m).form x v w =
    -((1 - 2 * m / x.1.1.2 ^ (d - 2)) * (v.1.1 * w.1.1)) + (1 - 2 * m / x.1.1.2 ^ (d - 2))⁻¹ * (v.1.2 * w.1.2) + x.1.1.2 ^ 2 * sphForm d x.2 v.2 w.2 :=
  congrArg (· + x.1.1.2 ^ 2 * sphForm d x.2 v.2 w.2) (planeForm_apply (d := d) (m := m) x.1.1 v.1 w.1)

theorem extTime_field (x : Exterior d m) : ((extTime d m).field x : Model d) = ((1, 0), 0) := rfl

theorem intTime_field (x : Interior d m) : ((intTime d m).field x : Model d) = ((0, -1), 0) := rfl

omit hm in
theorem sphForm_apply (q : Sph d) (v w : EuclideanSpace ℝ (Fin (d - 1))) : sphForm d q v w =
    inner ℝ (diffAt (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin (d - 1))) (Subtype.val : Sph d → EuclideanSpace ℝ (Fin d)) q v)
      (diffAt (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin (d - 1))) (Subtype.val : Sph d → EuclideanSpace ℝ (Fin d)) q w) := rfl

omit hm in
theorem sphForm_nonneg (q : Sph d) (v : EuclideanSpace ℝ (Fin (d - 1))) : 0 ≤ sphForm d q v v := by
  rw [sphForm_apply]; exact real_inner_self_nonneg

omit hm in
theorem sphForm_pos (q : Sph d) {v : EuclideanSpace ℝ (Fin (d - 1))} (hv : v ≠ 0) : 0 < sphForm d q v v :=
  (WarpedProduct.roundMetric (EuclideanSpace ℝ (Fin d)) (d - 1)).pos q v hv

/-! ### Regularity -/

theorem extPlaneMetric_isCkMetric (n : ℕ∞ω) : (extPlaneMetric d m).IsCkMetric n :=
  (Metric.ofFormOn_isCkMetric_iff _ _ _ n).2 (contDiffOn_planeForm n fun _ hp ↦ ⟨rPlus_pos.trans hp, ne_of_gt hp⟩)

theorem intPlaneMetric_isCkMetric (n : ℕ∞ω) : (intPlaneMetric d m).IsCkMetric n :=
  (Metric.ofFormOn_isCkMetric_iff _ _ _ n).2 (contDiffOn_planeForm n fun _ hp ↦ ⟨hp.1, hp.2.ne⟩)

/-- **`g_ext` is smooth**, analytic included. -/
theorem extMetric_isCkMetric (n : ℕ∞ω) : (extMetric d m).IsCkMetric n :=
  WarpedProduct.warpedMetric_isCkMetric _ _ (extPlaneMetric_isCkMetric n) (WarpedProduct.isCkForm_roundMetric n)
    fun p ↦ contMDiffAt_subtype_iff.2 (contDiff_snd.contMDiff.contMDiffAt (x := p.1))

/-- **`g_int` is smooth**, analytic included. -/
theorem intMetric_isCkMetric (n : ℕ∞ω) : (intMetric d m).IsCkMetric n :=
  WarpedProduct.warpedMetric_isCkMetric _ _ (intPlaneMetric_isCkMetric n) (WarpedProduct.isCkForm_roundMetric n)
    fun p ↦ contMDiffAt_subtype_iff.2 (contDiff_snd.contMDiff.contMDiffAt (x := p.1))

/-! ### The future timelike and causal vectors -/

theorem extPlaneTime_isFutureTimelike_iff {p : extPlane d m} {v : ℝ × ℝ} :
    (extPlaneTime d m).IsFutureTimelike (x := p) v ↔ 0 < v.1 ∧ (D d m p.1.2)⁻¹ * v.2 ^ 2 < D d m p.1.2 * v.1 ^ 2 := by
  have h := D_pos p.2
  change planeForm d m p.1 v v < 0 ∧ planeForm d m p.1 (1, 0) v < 0 ↔ _
  rw [planeForm_apply, planeForm_apply, and_comm]
  refine and_congr ?_ ?_
  · simp [h]
  · constructor <;> intro h <;> nlinarith

theorem extPlaneTime_isFutureCausal_iff {p : extPlane d m} {v : ℝ × ℝ} :
    (extPlaneTime d m).IsFutureCausal (x := p) v ↔ 0 < v.1 ∧ (D d m p.1.2)⁻¹ * v.2 ^ 2 ≤ D d m p.1.2 * v.1 ^ 2 := by
  have h := D_pos p.2
  change (v ≠ 0 ∧ planeForm d m p.1 v v ≤ 0) ∧ planeForm d m p.1 (1, 0) v < 0 ↔ _
  rw [planeForm_apply, planeForm_apply, and_comm]
  have h1 : -(D d m p.1.2 * (((1, 0) : ℝ × ℝ).1 * v.1)) + (D d m p.1.2)⁻¹ * (((1, 0) : ℝ × ℝ).2 * v.2) < 0 ↔ 0 < v.1 := by simp [h]
  rw [h1]
  refine and_congr_right fun h2 ↦ ⟨fun h3 ↦ by nlinarith [h3.2], fun h3 ↦ ⟨fun h4 ↦ ?_, by nlinarith⟩⟩
  rw [h4] at h2; exact lt_irrefl _ h2

theorem intPlaneTime_isFutureTimelike_iff {p : intPlane d m} {v : ℝ × ℝ} :
    (intPlaneTime d m).IsFutureTimelike (x := p) v ↔ v.2 < 0 ∧ -D d m p.1.2 * v.1 ^ 2 < -(D d m p.1.2)⁻¹ * v.2 ^ 2 := by
  have h := D_neg p.2.1 p.2.2
  change planeForm d m p.1 v v < 0 ∧ planeForm d m p.1 (0, -1) v < 0 ↔ _
  rw [planeForm_apply, planeForm_apply, and_comm]
  refine and_congr ?_ ?_
  · have h' := inv_lt_zero.2 h
    simp only [zero_mul, mul_zero, neg_zero, zero_add, neg_mul, one_mul, mul_neg]
    rw [neg_lt_zero, mul_pos_iff_neg h']
  · constructor <;> intro h <;> nlinarith

theorem intPlaneTime_isFutureCausal_iff {p : intPlane d m} {v : ℝ × ℝ} :
    (intPlaneTime d m).IsFutureCausal (x := p) v ↔ v.2 < 0 ∧ -D d m p.1.2 * v.1 ^ 2 ≤ -(D d m p.1.2)⁻¹ * v.2 ^ 2 := by
  have h := D_neg p.2.1 p.2.2
  have h' := inv_lt_zero.2 h
  change (v ≠ 0 ∧ planeForm d m p.1 v v ≤ 0) ∧ planeForm d m p.1 (0, -1) v < 0 ↔ _
  rw [planeForm_apply, planeForm_apply, and_comm]
  have h1 : -(D d m p.1.2 * (((0, -1) : ℝ × ℝ).1 * v.1)) + (D d m p.1.2)⁻¹ * (((0, -1) : ℝ × ℝ).2 * v.2) < 0 ↔ v.2 < 0 := by
    simp only [zero_mul, mul_zero, neg_zero, zero_add, neg_mul, one_mul, mul_neg]
    rw [neg_lt_zero, mul_pos_iff_neg h']
  rw [h1]
  refine and_congr_right fun h2 ↦ ⟨fun h3 ↦ by nlinarith [h3.2], fun h3 ↦ ⟨fun h4 ↦ ?_, by nlinarith⟩⟩
  rw [h4] at h2; exact lt_irrefl _ h2

/-- **The future timelike vectors `a ∂_t + b ∂_r + w` of `M_ext`**: `0 < a` and `D⁻¹ b² + r² γ̊(w, w) < D a²`. -/
theorem extTime_isFutureTimelike_iff {x : Exterior d m} {v : Model d} : (extTime d m).IsFutureTimelike (x := x) v ↔
    0 < v.1.1 ∧ (D d m x.1.1.2)⁻¹ * v.1.2 ^ 2 + x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 < D d m x.1.1.2 * v.1.1 ^ 2 := by
  have h0 : 0 ≤ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 := mul_nonneg (sq_nonneg _) (sphForm_nonneg _ _)
  refine WarpedProduct.isFutureTimelike_iff.trans ?_
  rw [extPlaneTime_isFutureTimelike_iff]
  change _ ∧ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 < -planeForm d m x.1.1 v.1 v.1 ↔ _
  rw [planeForm_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by nlinarith⟩

/-- **The future causal vectors of `M_ext`**: `0 < a` and `D⁻¹ b² + r² γ̊(w, w) ≤ D a²`. -/
theorem extTime_isFutureCausal_iff {x : Exterior d m} {v : Model d} : (extTime d m).IsFutureCausal (x := x) v ↔
    0 < v.1.1 ∧ (D d m x.1.1.2)⁻¹ * v.1.2 ^ 2 + x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 ≤ D d m x.1.1.2 * v.1.1 ^ 2 := by
  have h0 : 0 ≤ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 := mul_nonneg (sq_nonneg _) (sphForm_nonneg _ _)
  refine WarpedProduct.isFutureCausal_iff.trans ?_
  rw [extPlaneTime_isFutureCausal_iff]
  change _ ∧ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 ≤ -planeForm d m x.1.1 v.1 v.1 ↔ _
  rw [planeForm_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by nlinarith⟩

/-- **The future timelike vectors `a ∂_t + b ∂_r + w` of `M_int`**, where `D < 0`: `b < 0`, which is (RVel) `:1450`, and `|D| a² + r² γ̊(w, w) < |D|⁻¹ b²`. -/
theorem intTime_isFutureTimelike_iff {x : Interior d m} {v : Model d} : (intTime d m).IsFutureTimelike (x := x) v ↔
    v.1.2 < 0 ∧ -D d m x.1.1.2 * v.1.1 ^ 2 + x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 < -(D d m x.1.1.2)⁻¹ * v.1.2 ^ 2 := by
  have h0 : 0 ≤ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 := mul_nonneg (sq_nonneg _) (sphForm_nonneg _ _)
  refine WarpedProduct.isFutureTimelike_iff.trans ?_
  rw [intPlaneTime_isFutureTimelike_iff]
  change _ ∧ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 < -planeForm d m x.1.1 v.1 v.1 ↔ _
  rw [planeForm_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by nlinarith⟩

/-- **The future causal vectors of `M_int`**. -/
theorem intTime_isFutureCausal_iff {x : Interior d m} {v : Model d} : (intTime d m).IsFutureCausal (x := x) v ↔
    v.1.2 < 0 ∧ -D d m x.1.1.2 * v.1.1 ^ 2 + x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 ≤ -(D d m x.1.1.2)⁻¹ * v.1.2 ^ 2 := by
  have h0 : 0 ≤ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 := mul_nonneg (sq_nonneg _) (sphForm_nonneg _ _)
  refine WarpedProduct.isFutureCausal_iff.trans ?_
  rw [intPlaneTime_isFutureCausal_iff]
  change _ ∧ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 ≤ -planeForm d m x.1.1 v.1 v.1 ↔ _
  rw [planeForm_apply]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by nlinarith⟩

/-! ### The conformal metric `-dt² + D⁻² dr² + (r²/D) γ̊` of the exterior -/

variable (d m) in
/-- The metric `-dt² + D(r)⁻² dr²` on `ℝ × ]r₊, ∞[`. -/
def optPlaneMetric : Metric (ℝ × ℝ) (extPlane d m) :=
  Metric.ofFormOn (extPlane d m) (fun p ↦ diagForm 1 ((D d m p.2)⁻¹ ^ 2)) (fun _ hp ↦ isLorentzForm_diagForm one_pos (pow_pos (inv_pos.2 (D_pos hp)) 2)) (by
    refine (contDiffOn_diagForm (n := 0) contDiffOn_const ?_).continuousOn
    exact (((contDiffOn_D 0).comp contDiffOn_snd fun p hp ↦ (rPlus_pos.trans hp).ne').inv fun p hp ↦ (D_pos hp).ne').pow 2)

variable (d m) in
/-- **`h_ext = D⁻¹ g_ext = -dt² + D⁻² dr² + (r²/D) γ̊`** (`:848`). -/
def optMetric : Metric (Model d) (Exterior d m) :=
  WarpedProduct.warpedMetric (optPlaneMetric d m) (WarpedProduct.roundMetric (EuclideanSpace ℝ (Fin d)) (d - 1)) (fun p ↦ (√(D d m p.1.2))⁻¹ * p.1.2)
    (by
      refine Continuous.mul (Continuous.inv₀ (Real.continuous_sqrt.comp ?_) fun p ↦ (Real.sqrt_pos.2 (D_pos p.2)).ne') (continuous_snd.comp continuous_subtype_val)
      exact continuousOn_iff_continuous_restrict.1 ((contDiffOn_D 0).continuousOn.comp (s := (extPlane d m : Set (ℝ × ℝ))) continuousOn_snd fun p hp ↦ (rPlus_pos.trans hp).ne'))
    fun p ↦ mul_pos (inv_pos.2 (Real.sqrt_pos.2 (D_pos p.2))) (ext_radius_pos p)

theorem optMetric_form (x : Exterior d m) (v w : Model d) : (optMetric d m).form x v w =
    -(v.1.1 * w.1.1) + (D d m x.1.1.2)⁻¹ ^ 2 * (v.1.2 * w.1.2) + x.1.1.2 ^ 2 / D d m x.1.1.2 * sphForm d x.2 v.2 w.2 := by
  have h1 := diagForm_apply 1 ((D d m x.1.1.2)⁻¹ ^ 2) v.1 w.1
  have h2 := D_pos x.1.2
  have h3 : ((√(D d m x.1.1.2))⁻¹ * x.1.1.2) ^ 2 = x.1.1.2 ^ 2 / D d m x.1.1.2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt h2.le]; ring
  rw [neg_one_mul] at h1
  exact congrArg₂ (fun a b ↦ a + b * sphForm d x.2 v.2 w.2) h1 h3

/-- **`h_ext = D⁻¹ g_ext`**, so the two metrics are conformal. -/
theorem optMetric_eq (x : Exterior d m) (v w : Model d) : (optMetric d m).form x v w = (D d m x.1.1.2)⁻¹ * (extMetric d m).form x v w := by
  have h2 := (D_pos x.1.2).ne'
  rw [optMetric_form, extMetric_form]
  change _ = _ * (-(D d m x.1.1.2 * _) + (D d m x.1.1.2)⁻¹ * _ + _)
  field_simp

theorem isConformalTo_optMetric : (extMetric d m).IsConformalTo (optMetric d m) := fun x ↦
  ⟨(D d m x.1.1.2)⁻¹, inv_pos.2 (D_pos x.1.2), optMetric_eq x⟩

variable (d m) in
/-- The time orientation of `h_ext` by `∂_t`. -/
def optTime : TimeOrientation (optMetric d m) :=
  WarpedProduct.warpedTime _ _ _ (TimeOrientation.ofFieldOn (fun _ ↦ (1, 0)) continuousOn_const fun x ↦ by
    change diagForm 1 ((D d m x.1.2)⁻¹ ^ 2) ((1, 0) : ℝ × ℝ) (1, 0) < 0
    simp)

private theorem optTime_compat (x : Exterior d m) : (optMetric d m).val x ((optTime d m).field x) ((extTime d m).field x) < 0 := by
  change (optMetric d m).form x ((1, 0), 0) ((1, 0), 0) < 0
  rw [optMetric_form]
  simp

/-- **`g_ext` and `h_ext` have the same `≤` and `≪`** on every open set. -/
theorem optTime_causality : (optTime d m).causality = (extTime d m).causality := isConformalTo_optMetric.causality_eq optTime_compat

/-- **`g_ext` and `h_ext` have the same future-directed timelike curves** (Definitions 2.1, 2.2). -/
theorem optTime_isFutureDirectedCurve_iff {n : ℕ∞ω} (hn : n ≠ 0) {I : Set ℝ} {γ : ℝ → Exterior d m} :
    (optTime d m).IsFutureDirectedCurve n I γ ↔ (extTime d m).IsFutureDirectedCurve n I γ := by
  rw [TimeOrientation.isFutureDirectedCurve_iff hn, TimeOrientation.isFutureDirectedCurve_iff hn, isConformalTo_optMetric.isPiecewiseTimelike_iff optTime_compat]

end Schwarzschild
end Lorentz
