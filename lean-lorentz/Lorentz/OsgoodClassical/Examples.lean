import Lorentz.OsgoodClassical.Equation
import Lorentz.QuasilinearEquation.Examples

/-!
# In coordinates, and a log-Lipschitz metric in every dimension

Programme target `T-lor-osgood-classical` (`programme/roadmap.toml`). **No label is marked**: there is no paper and no ledger.

* **`eventually_eq_zero_of_coordinates`**: the theorem in the coordinates `x^0, …, x^n` of a basis, for instance of `ℝ^{1+n}`: `a^{ij}` symmetric, `a^{00}(p) < 0`,
  `(a^{ab}(p))` positive definite, of modulus `C ω` in all the variables near `p`, `∫₀ ds/ω = ∞`; `u` of class `C²` near `p`, `|∑ a^{ij} ∂_i ∂_j u| ≤ B (|du| + |u|)` near `p`, and `u = 0` for
  `x^0 < p^0`, near `p`. Then `u = 0` near `p`, on a neighbourhood which may depend on `u`; for one which does not, see `Uniform`.
* `logMetric X`: the metric `-dt² + (1 + ω(|t|)) |dx|²` on `ℝ × X`, `X` Euclidean of any dimension, `ω(s) = s log(1/s)` near `0`.
  **`logMetric_dominates`**: it is not locally Lipschitz, and its closed light cones dominate `∑ g^{αβ} ∂_α ∂_β u = F(x, u, du)` at every solution of class `C²`, `F` Lipschitz in `(u, du)`.
  `logMetric_isSolution`: `u = 0` and `u = t` are two solutions, for `F = 0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module WaveUniqueness
open scoped Manifold ContDiff
open Causal (zeroExt zeroExt_of_mem)
open Lorentz.WaveSystem (contract contract_eq_sum dualForm dualForm_apply jet LipschitzNear)
open Lorentz.Quasilinear (stretchForm stretchForm_apply isLorentzForm_stretchForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodClassical

universe u v

/-! ### In coordinates -/

section Coordinates

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {n : ℕ}

/-- The elementary tensor `∂_i ⊗ ∂_j`, as a map from the dual to the space: `q ↦ q(∂_j) ∂_i`. -/
def unitTensor (b : Basis (Fin (n + 1)) ℝ V) (i j : Fin (n + 1)) : (V →L[ℝ] ℝ) →L[ℝ] V := (ContinuousLinearMap.apply ℝ ℝ (b j)).smulRight (b i)

/-- The tensor with the components `a^{ij}`. -/
def tensorOf (b : Basis (Fin (n + 1)) ℝ V) (a : Fin (n + 1) → Fin (n + 1) → ℝ) : (V →L[ℝ] ℝ) →L[ℝ] V := ∑ i, ∑ j, a i j • unitTensor b i j

omit [FiniteDimensional ℝ V] in
theorem tensorOf_apply (b : Basis (Fin (n + 1)) ℝ V) (a : Fin (n + 1) → Fin (n + 1) → ℝ) (q q' : V →L[ℝ] ℝ) :
    q (tensorOf b a q') = ∑ i, ∑ j, a i j * (q (b i) * q' (b j)) := by
  simp only [tensorOf, unitTensor, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.apply_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem dualForm_basis (b : Basis (Fin (n + 1)) ℝ V) (i j : Fin (n + 1)) : dualForm b i (b j) = if j = i then 1 else 0 := by
  rw [dualForm_apply, b.repr_self, Finsupp.single_apply]

/-- **The signature, in coordinates.** -/
theorem signature_of_coordinates (b : Basis (Fin (n + 1)) ℝ V) {a : V → Fin (n + 1) → Fin (n + 1) → ℝ} {p : V} (hsymm : ∀ᶠ x in 𝓝 p, ∀ i j, a x i j = a x j i) (h00 : a p 0 0 < 0)
    (hpos : ∀ ξ : Fin n → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a p i.succ j.succ * (ξ i * ξ j)) :
    (∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (tensorOf b (a x) q') = q' (tensorOf b (a x) q)) ∧ dualForm b 0 (tensorOf b (a p) (dualForm b 0)) < 0 ∧
      ∀ q : V →L[ℝ] ℝ, q (tensorOf b (a p) (dualForm b 0)) = 0 → q ≠ 0 → 0 < q (tensorOf b (a p) q) := by
  set τ : V →L[ℝ] ℝ := dualForm b 0 with hτ
  have hs : ∀ᶠ x in 𝓝 p, ∀ q q' : V →L[ℝ] ℝ, q (tensorOf b (a x) q') = q' (tensorOf b (a x) q) := by
    filter_upwards [hsymm] with x hx q q'
    rw [tensorOf_apply, tensorOf_apply, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx j i]; ring
  have hq0 : ∀ q : V →L[ℝ] ℝ, q (tensorOf b (a p) τ) = ∑ i, a p i 0 * q (b i) := fun q ↦ by
    rw [tensorOf_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hτ, dualForm_basis]
  have h1 : τ (tensorOf b (a p) τ) = a p 0 0 := by
    rw [hq0]; simp [hτ, dualForm_basis]
  refine ⟨hs, by rw [h1]; exact h00, fun q hq hq0' ↦ ?_⟩
  -- `q ⟂ dx^0`, `q ≠ 0`: then `G(q, q) = G(q', q') - q_0² a^{00}`, `q' = q - q_0 dx^0`
  have hs' := hs.self_of_nhds
  set c := q (b 0) with hc
  set q' := q - c • τ with hq'
  have e0 : q' (b 0) = 0 := by simp [hq', hτ, dualForm_basis, hc]
  have e1 : q (tensorOf b (a p) q) = q' (tensorOf b (a p) q') - c ^ 2 * a p 0 0 := by
    have h2 : q' (tensorOf b (a p) q') = q (tensorOf b (a p) q) - c * q (tensorOf b (a p) τ) - c * τ (tensorOf b (a p) q) + c ^ 2 * τ (tensorOf b (a p) τ) := by
      simp only [hq', map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]; ring
    rw [h2, hs' τ q, hq, h1]; ring
  have e2 : q' (tensorOf b (a p) q') = ∑ i : Fin n, ∑ j : Fin n, a p i.succ j.succ * (q' (b i.succ) * q' (b j.succ)) := by
    rw [tensorOf_apply]
    simp [Fin.sum_univ_succ, e0]
  have e3 : (fun i : Fin n ↦ q' (b i.succ)) ≠ 0 := fun h ↦ by
    have h2 : q' = 0 := by
      refine ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_)
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · exact e0
      · exact congrFun h i
    have h3 : q = c • τ := sub_eq_zero.1 h2
    have h4 : c * a p 0 0 = 0 := by rw [← h1, ← smul_eq_mul, ← smul_apply, ← h3, hq]
    have h5 : c = 0 := (mul_eq_zero.1 h4).resolve_right h00.ne
    exact hq0' (by rw [h3, h5, zero_smul])
  have h3 := hpos _ e3
  rw [e1, e2]
  have h4 := mul_nonneg (sq_nonneg c) (neg_nonneg.2 h00.le)
  linarith

omit [FiniteDimensional ℝ V] in
/-- One modulus for all the components. -/
theorem osgoodAt_tensorOf (b : Basis (Fin (n + 1)) ℝ V) {a : V → Fin (n + 1) → Fin (n + 1) → ℝ} {p : V} {ϖ : ℝ → ℝ} {C : ℝ} (hϖ : IsModulus ϖ) (hO : Osgood ϖ)
    (hmod : ∃ s ∈ 𝓝 p, ∀ y ∈ s, ∀ z ∈ s, ∀ i j, |a y i j - a z i j| ≤ C * ϖ ‖y - z‖) : OsgoodAt (fun x ↦ tensorOf b (a x)) p := by
  obtain ⟨s, hs, hC⟩ := hmod
  refine ⟨ϖ, hϖ, hO, C * ∑ i, ∑ j, ‖unitTensor b i j‖, s, hs, fun y hy z hz ↦ ?_⟩
  have e : tensorOf b (a y) - tensorOf b (a z) = ∑ i, ∑ j, (a y i j - a z i j) • unitTensor b i j := by
    simp only [tensorOf, ← Finset.sum_sub_distrib, sub_smul]
  rw [e, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hC y hy z hz i j) (norm_nonneg _)).trans_eq (by ring)

/-- **Uniqueness across `{x^0 = p^0}`, in coordinates.** `b` is a basis of `V`, for instance the canonical basis of `ℝ^{1+n}`; `x^0` is the first coordinate. The coefficients `a^{ij}` are symmetric
near `p`, with `a^{00}(p) < 0` (`dx^0` is timelike) and `(a^{ab}(p))_{a,b ≥ 1}` positive definite (`∂_0` is timelike); near `p` they have the modulus `C ω` in all the variables, and `∫₀ ds/ω = ∞`.
Let `u`, with values in `Z`, be of class `C²` near `p`, with `‖∑ a^{ij} ∂_i ∂_j u‖ ≤ B (‖du‖ + ‖u‖)` near `p`, and `u = 0` at the points near `p` with `x^0 < p^0`. Then `u = 0` near `p`. -/
theorem eventually_eq_zero_of_coordinates (b : Basis (Fin (n + 1)) ℝ V) {a : V → Fin (n + 1) → Fin (n + 1) → ℝ} {p : V} {ϖ : ℝ → ℝ} {C B : ℝ} (hϖ : IsModulus ϖ) (hO : Osgood ϖ)
    (hmod : ∃ s ∈ 𝓝 p, ∀ y ∈ s, ∀ z ∈ s, ∀ i j, |a y i j - a z i j| ≤ C * ϖ ‖y - z‖) (hsymm : ∀ᶠ x in 𝓝 p, ∀ i j, a x i j = a x j i) (h00 : a p 0 0 < 0)
    (hpos : ∀ ξ : Fin n → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a p i.succ j.succ * (ξ i * ξ j)) {u : V → Z} (hu : ContDiffAt ℝ 2 u p)
    (heq : ∀ᶠ x in 𝓝 p, ‖∑ i, ∑ j, a x i j • fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i)‖ ≤ B * (‖fderiv ℝ u x‖ + ‖u x‖))
    (hdata : ∀ᶠ x in 𝓝 p, b.repr x 0 < b.repr p 0 → u x = 0) : ∀ᶠ x in 𝓝 p, u x = 0 := by
  have hdτ : fderiv ℝ (fun x ↦ dualForm b 0 x) p = dualForm b 0 := (dualForm b 0).fderiv
  obtain ⟨k1, k2, k3⟩ := signature_of_coordinates b hsymm h00 hpos
  refine eventuallyEq_zero_of_norm_contract_le (G := fun x ↦ tensorOf b (a x)) (φ := fun x ↦ dualForm b 0 x) (B := B) (osgoodAt_tensorOf b hϖ hO hmod) k1 hu
    (dualForm b 0).contDiff.contDiffAt (by rw [hdτ]; exact k2) (by rw [hdτ]; exact k3) ?_ hdata
  · filter_upwards [heq, hu.eventually (by simp)] with x hx hux
    have hd : DifferentiableAt ℝ (fderiv ℝ u) x := ((hux.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have h2 : ∀ i j, fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i) = fderiv ℝ (fderiv ℝ u) x (b i) (b j) := fun i j ↦ by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
    simp only [h2] at hx
    rw [contract_eq_sum b]
    have h3 : ∀ i j, dualForm b i (tensorOf b (a x) (dualForm b j)) = a x i j := fun i j ↦ by
      rw [tensorOf_apply]; simp [dualForm_basis]
    simpa only [h3] using hx

end Coordinates

/-! ### A metric which is not locally Lipschitz -/

section Log

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem isLorentzForm_log (x : ℝ × X) : IsLorentzForm (stretchForm X (logModulus |x.1|)) :=
  isLorentzForm_stretchForm X (isConcaveModulus_logModulus.isModulus.nonneg (abs_nonneg _))

theorem stretchForm_sub (c c' : ℝ) : stretchForm X c - stretchForm X c' = (c - c') • (stretchForm X 1 - stretchForm X 0) := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [sub_apply, smul_apply, stretchForm_apply, smul_eq_mul]
  ring

/-- **The metric `-dt² + (1 + ω(|t|)) |dx|²`** on `ℝ × X`, `ω(s) = s log(1/s)` near `0`. -/
def logMetric : Metric (ℝ × X) (⊤ : Opens (ℝ × X)) :=
  Metric.ofFormOn ⊤ (fun x ↦ stretchForm X (logModulus |x.1|)) (fun x _ ↦ isLorentzForm_log X x) (by
    have h1 : Continuous fun x : ℝ × X ↦ logModulus |x.1| := isConcaveModulus_logModulus.isModulus.continuous_abs.comp continuous_fst
    exact (continuous_const.add (h1.smul continuous_const)).continuousOn)

/-- Its time orientation, by `∂_t`. -/
def logMetricTime : TimeOrientation (logMetric X) :=
  TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × X)) continuousOn_const fun x ↦ by
    change stretchForm X (logModulus |x.1.1|) (1, 0) (1, 0) < 0
    rw [stretchForm_apply]; simp

theorem logMetric_hasLocalModulus : (logMetric X).HasLocalModulus logModulus := fun x₀ ↦ by
  refine ⟨‖stretchForm X 1 - stretchForm X 0‖, univ, univ_mem, fun y _ z _ ↦ ?_⟩
  rw [(logMetric X).coord_opens_model x₀ (Opens.mem_top y), (logMetric X).coord_opens_model x₀ (Opens.mem_top z)]
  change ‖stretchForm X (logModulus |y.1|) - stretchForm X (logModulus |z.1|)‖ ≤ _
  rw [stretchForm_sub, norm_smul, mul_comm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((isConcaveModulus_logModulus.abs_sub_le y.1 z.1).trans ?_) (norm_nonneg _)
  exact isConcaveModulus_logModulus.monotoneOn (mem_Ici.2 (abs_nonneg _)) (mem_Ici.2 (norm_nonneg _)) (norm_fst_le (y - z))

theorem logMetric_not_isLocallyLipschitz [Nontrivial X] : ¬ (logMetric X).IsLocallyLipschitz := by
  intro h
  rw [logMetric, Metric.ofFormOn_isLocallyLipschitz_iff] at h
  obtain ⟨K, t, ht, hK⟩ := h (x := (0, 0)) (Opens.mem_top _)
  rw [show ((⊤ : Opens (ℝ × X)) : Set (ℝ × X)) = univ from rfl, nhdsWithin_univ] at ht
  obtain ⟨e, he⟩ := exists_norm_eq X zero_le_one
  have hl : Tendsto (fun r : ℝ ↦ ((r, 0) : ℝ × X)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    ((by fun_prop : Continuous fun r : ℝ ↦ ((r, 0) : ℝ × X)).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨r, h1, h2, h3⟩ := ((hl.eventually ht).and ((tendsto_logModulus_div.eventually_gt_atTop ((K : ℝ) * (‖((0, e) : ℝ × X)‖ * ‖((0, e) : ℝ × X)‖))).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)))).exists
  have hr : 0 < r := h3
  have h4 := hK.dist_le_mul _ h1 _ (mem_of_mem_nhds ht)
  rw [dist_eq_norm, dist_eq_norm] at h4
  have h5 : ‖((r, 0) : ℝ × X) - (0, 0)‖ = r := by simp [Prod.norm_def, abs_of_pos hr, hr.le]
  rw [h5] at h4
  have h6 := (stretchForm X (logModulus |r|) - stretchForm X (logModulus |0|)).le_opNorm₂ (0, e) (0, e)
  have h7 : (stretchForm X (logModulus |r|) - stretchForm X (logModulus |0|)) (0, e) (0, e) = logModulus r := by
    simp [he, isConcaveModulus_logModulus.zero, abs_of_pos hr]
  rw [h7, Real.norm_eq_abs, mul_assoc] at h6
  have h8 := (le_abs_self _).trans (h6.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
  rw [lt_div_iff₀ hr] at h2
  linarith

variable {X} [FiniteDimensional ℝ X] {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **The closed light cones of `-dt² + (1 + ω(|t|)) |dx|²`, `ω(s) = s log(1/s)`, dominate its wave equation in every dimension**: at every solution of class `C²` of
`∑ g^{αβ} ∂_α ∂_β u = F(x, u, du)`, `F` Lipschitz in `(u, du)` locally uniformly in `x`. The metric is not locally Lipschitz. -/
theorem logMetric_dominates [Nontrivial X] : ¬ (logMetric X).IsLocallyLipschitz ∧
    ∀ (F : ℝ × X → Z × (ℝ × X →L[ℝ] Z) → Z) (u : (⊤ : Opens (ℝ × X)) → Z), (∀ x j, LipschitzNear F x j) → (metricWaveEquation (logMetric X) F 2).IsSolution u →
      (logMetricTime X).coneCausality.Dominates (metricWaveEquation (logMetric X) F 2) u :=
  ⟨logMetric_not_isLocallyLipschitz X, fun _ _ hF hu ↦ metricWave_dominates_of_logLipschitz le_rfl (logMetric_hasLocalModulus X) _ (fun _ ↦ hF _ _) hu⟩

/-- `0` and `t` are two solutions, for `F = 0`. -/
theorem logMetric_isSolution (c : ℝ) : (metricWaveEquation (logMetric X) (fun _ _ ↦ (0 : ℝ)) 2).IsSolution (fun x : (⊤ : Opens (ℝ × X)) ↦ c * x.1.1) := by
  refine (metricWaveEquation_isSolution_iff (f := fun x : ℝ × X ↦ c * x.1)).2 fun x ↦ ⟨(contDiff_const.mul contDiff_fst).contDiffAt, ?_⟩
  have h1 : fderiv ℝ (fun x : ℝ × X ↦ c * x.1) = fun _ ↦ c • ContinuousLinearMap.fst ℝ ℝ X := funext fun y ↦ (hasFDerivAt_fst.const_mul c).fderiv
  rw [h1, fderiv_fun_const]
  simp [contract]

end Log

end Lorentz.OsgoodClassical
