import Lorentz.RoughWaves.Mollify
import Causal.Cone.DominatingBridge
import Lorentz.Geodesic.Spray

/-!
# Dimension `1 + 1`, a metric which is only continuous: the light cones dominate among the locally Lipschitz solutions

Programme target `T-lor-waves-lipschitz` (`programme/roadmap.toml`), a part of result R13 of `programme/pde/atlas.toml`. **No label is marked**: there is no paper and no ledger.

> Dimension 1+1, metric only continuous: the closed light cones dominate d*du = 0 among the locally Lipschitz solutions, hence among those of class C¹, with no condition on the modulus of continuity.

* **`coneCausality_dominates_lipschitz`**: for a metric on a surface, only continuous, with a time orientation, the causality of the closed light cones dominates the equation `d * du = 0` of the locally
  Lipschitz functions. `coneCausality_dominates_contDiff`: of the functions of class `C^k`, `k ≥ 1`. `coneCausality_dominates_weakWaveEquation`: of each class of locally Lipschitz functions.
  `coneCausality_dominates_lipschitz_opens`: on an open set of `ℝ²`.
* `weakWaveEquation_uniqueAcross`: uniqueness across the space-like curves, in the two directions of time; the domination follows by `Causal.UniqueAcross.dominates`.
* `WeakWaveAt.eventually_eq_zero`, `eventually_eq_zero_of_star`: the local theorem in the plane.
* `le_of_transport`: a maximum principle for a transport.

## The proof

Let `u` be the difference of two solutions, zero where `φ < φ(p)`. Let `S` be the operator of `*`, and `T` timelike: `V_σ = T + σ S T`, `σ = ±1`, are continuous null fields with `σ S V_σ = V_σ`. Mollify:
`U = u * ρ_ε`, and `dw = (*du) * ρ_ε`. Then `f_σ = U - σ w` satisfies `|df_σ(V_σ)| ≤ η(ε)`, with `η(ε) → 0`, uniformly (`exists_mollified`). On the cap `{l(x - p) + κ |x - p| ≤ m, l(x - p) ≥ -k}`, `l = dφ_p`, both
`U` and `w - w(x₀)` are zero at the bottom, which is convex. By the maximum principle `|f_σ| ≤ C η(ε)` on the cap. So `2 U = f₁ + f₋₁ → 0`, and `u = 0` on the cap.

The null curves, which are not unique, are not used: no theorem of Peano, and no limit of `w`.

## Hypothesis checklist

| the target | here |
|---|---|
| dimension `1 + 1`, an open set of `ℝ²` | ⚠ weakened: a surface `M`, Hausdorff and σ-compact, of class `C^∞`, as in `Causal.UniqueAcross.dominates` |
| `g` continuous, no modulus | ✓ carried |
| `u` locally Lipschitz | ✓ carried; it cannot be omitted (`BelowOsgood`) |
| the closed light cones, `≤` by locally Lipschitz curves | ✓ `TimeOrientation.coneCausality` |

## SCOPE (disclosed)

* Nothing is said of the causality `TimeOrientation.causality`, with `≤` by piecewise `C¹` curves. It is slower than that of the closed cones, or equal to it.
* No lower order term, no density, no dimension `n ≥ 2`.
* `maxHeartbeats` is 400000 for one theorem, `eventually_eq_zero_of_star`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.RoughWaves

local notation "ℝ²" => ℝ × ℝ

/-! ### A maximum principle -/

section Maximum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The piece of a cone: `{l(x - p) + κ |x - p| ≤ m, l(x - p) ≥ -k}`. -/
def coneCap (l : E →L[ℝ] ℝ) (p : E) (κ m k : ℝ) : Set E := {x | l (x - p) + κ * ‖x - p‖ ≤ m ∧ -k ≤ l (x - p)}

theorem isCompact_coneCap [FiniteDimensional ℝ E] {l : E →L[ℝ] ℝ} {p : E} {κ m k : ℝ} (hκ : 0 < κ) : IsCompact (coneCap l p κ m k) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  refine (isCompact_closedBall p ((m + k) / κ)).of_isClosed_subset ?_ fun x hx ↦ ?_
  · have h1 : Continuous fun x ↦ l (x - p) := by fun_prop
    have h2 : Continuous fun x ↦ l (x - p) + κ * ‖x - p‖ := by fun_prop
    exact (isClosed_le h2 continuous_const).inter (isClosed_le continuous_const h1)
  · rw [mem_closedBall_iff_norm, le_div_iff₀ hκ]
    linarith [hx.1, hx.2]

/-- **A maximum principle for a transport**: if `|df(V)| < λ c` on the cap, where `V` is in the cone `l(V) ≥ c + κ |V|`, and `f ≤ 0` on the bottom `{l(x - p) = -k}`, then
`f ≤ λ (m + k)`. At a maximum of `f - λ l` which is not at the bottom one can go backwards along `V`. No integral curve of `V` is used. -/
theorem le_of_transport [FiniteDimensional ℝ E] {l : E →L[ℝ] ℝ} {p : E} {κ m k c lam : ℝ} (hκ : 0 < κ) (hlam : 0 ≤ lam) {f : E → ℝ} {f' : E → E →L[ℝ] ℝ}
    {V : E → E} (hf : ∀ x ∈ coneCap l p κ m k, HasFDerivAt f (f' x) x) (hV : ∀ x ∈ coneCap l p κ m k, c + κ * ‖V x‖ ≤ l (V x)) (hc : 0 < c)
    (hη : ∀ x ∈ coneCap l p κ m k, |f' x (V x)| < lam * c) (h0 : ∀ x ∈ coneCap l p κ m k, l (x - p) = -k → f x ≤ 0) :
    ∀ x ∈ coneCap l p κ m k, f x ≤ lam * (m + k) := by
  intro x hx
  have hfc : ContinuousOn (fun x ↦ f x - lam * l (x - p)) (coneCap l p κ m k) := fun y hy ↦
    ((hf y hy).continuousAt.sub (by fun_prop)).continuousWithinAt
  obtain ⟨y, hy, hmax⟩ := (isCompact_coneCap hκ).exists_isMaxOn ⟨x, hx⟩ hfc
  have h1 : f x - lam * l (x - p) ≤ f y - lam * l (y - p) := hmax hx
  have hlx : l (x - p) ≤ m := by
    have := mul_nonneg hκ.le (norm_nonneg (x - p)); linarith [hx.1]
  rcases hy.2.eq_or_lt with h2 | h2
  · have h3 := h0 y hy h2.symm
    rw [← h2] at h1
    have := mul_le_mul_of_nonneg_left hlx hlam
    linarith
  · exfalso
    have hVy := hV y hy
    have hlV : 0 < l (V y) := by have := mul_nonneg hκ.le (norm_nonneg (V y)); linarith
    -- the line which goes backwards
    have hd : HasDerivAt (fun s : ℝ ↦ f (y - s • V y) - lam * l (y - s • V y - p)) (-(f' y (V y)) + lam * l (V y)) 0 := by
      have e1 : HasDerivAt (fun s : ℝ ↦ y - s • V y) (-V y) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V y)).const_sub y
      have e2 : HasDerivAt (fun s : ℝ ↦ f (y - s • V y)) (f' y (-V y)) 0 :=
        HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hf y hy) e1
      have e3 : HasDerivAt (fun s : ℝ ↦ l (y - s • V y - p)) (l (-V y)) 0 := l.hasFDerivAt.comp_hasDerivAt 0 (e1.sub_const p)
      refine (e2.sub (e3.const_mul lam)).congr_deriv ?_
      rw [map_neg, map_neg]; ring
    have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), y - s • V y ∈ coneCap l p κ m k := by
      have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), -k < l (y - s • V y - p) := by
        have : ContinuousAt (fun s : ℝ ↦ l (y - s • V y - p)) 0 := by fun_prop
        exact this.eventually (lt_mem_nhds (by simpa using h2))
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with s hs hs0
      have hs0 : 0 < s := hs0
      refine ⟨?_, hs.le⟩
      have e1 : y - s • V y - p = (y - p) - s • V y := by abel
      have e2 : ‖(y - p) - s • V y‖ ≤ ‖y - p‖ + s * ‖V y‖ := (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hs0.le])
      have e3 := mul_le_mul_of_nonneg_left e2 hκ.le
      have e4 := mul_le_mul_of_nonneg_left hVy hs0.le
      have e5 := mul_pos hs0 hc
      rw [e1, map_sub, map_smul, smul_eq_mul]
      have := hy.1
      nlinarith
    have hle : -(f' y (V y)) + lam * l (V y) ≤ 0 := by
      refine le_of_tendsto (hd.tendsto_slope_zero_right) ?_
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs0
      have hs0 : 0 < s := hs0
      have h4 := hmax hs
      refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs0.le) ?_
      have h4 : f (y - s • V y) - lam * l (y - s • V y - p) ≤ f y - lam * l (y - p) := h4
      simpa using h4
    have h5 := (abs_lt.1 (hη y hy)).2
    have h6 : lam * c ≤ lam * l (V y) := mul_le_mul_of_nonneg_left (by have := mul_nonneg hκ.le (norm_nonneg (V y)); linarith) hlam
    linarith

end Maximum

/-! ### The local theorem -/

set_option maxHeartbeats 400000 in
/-- **Uniqueness across a space-like curve**, with the operator `S` in place of the metric. `u` is Lipschitz near `p`, `D` is its weak derivative, `D ∘ S` is weakly closed, `S` is
only continuous, `S² = 1`, and `l` is positive on `T + S T` and on `T - S T`. If `u = 0` where `l(x - p) < -κ |x - p|`, near `p`, for each `κ > 0`, then `u = 0` near `p`. -/
theorem eventually_eq_zero_of_star {u : ℝ² → ℝ} {D : ℝ² → ℝ² →L[ℝ] ℝ} {W : Set ℝ²} {K : ℝ≥0} {p : ℝ²} (hW : W ∈ 𝓝 p) (hu : LipschitzOnWith K u W)
    (hD : IsWeakDeriv u D W) {S : ℝ² → ℝ² →L[ℝ] ℝ²} (hS : ContinuousOn S W) (hSS : ∀ x ∈ W, ∀ z, S x (S x z) = z)
    (heq : ∀ ψ, IsTest ψ W → ∫ x, (D x (S x (0, 1)) * fderiv ℝ ψ x (1, 0) - D x (S x (1, 0)) * fderiv ℝ ψ x (0, 1)) = 0)
    {l : ℝ² →L[ℝ] ℝ} {T : ℝ²} (hl : ∀ σ : ℝ, |σ| = 1 → 0 < l (T + σ • S p T))
    (h0 : ∀ κ > 0, ∀ᶠ x in 𝓝 p, l (x - p) + κ * ‖x - p‖ < 0 → u x = 0) : ∀ᶠ x in 𝓝 p, u x = 0 := by
  set V : ℝ → ℝ² → ℝ² := fun σ x ↦ T + σ • S x T with hVdef
  have h1a : |(1 : ℝ)| = 1 := abs_one
  have h1b : |(-1 : ℝ)| = 1 := by simp
  set a := min (l (V 1 p)) (l (V (-1) p)) with ha
  have ha0 : 0 < a := lt_min (hl 1 h1a) (hl (-1) h1b)
  set N := ‖V 1 p‖ + ‖V (-1) p‖ + 1 with hN
  have hN0 : 0 < N := by positivity
  set κ := a / (2 * N) with hκdef
  have hκ : 0 < κ := by positivity
  have hκN : κ * N = a / 2 := by rw [hκdef]; field_simp
  set c := a / 4 with hc
  have hc0 : 0 < c := by positivity
  have hpW : p ∈ W := mem_of_mem_nhds hW
  have hσ2 : ∀ σ : ℝ, |σ| = 1 → σ = 1 ∨ σ = -1 := fun σ h ↦ (abs_eq zero_le_one).1 h
  have hVp : ∀ σ : ℝ, |σ| = 1 → c < l (V σ p) - κ * ‖V σ p‖ := fun σ hσ ↦ by
    have h1 := norm_nonneg (V 1 p)
    have h2 := norm_nonneg (V (-1) p)
    have h3 : κ * ‖V σ p‖ ≤ a / 2 := by
      rw [← hκN]
      refine mul_le_mul_of_nonneg_left ?_ hκ.le
      rcases hσ2 σ hσ with rfl | rfl <;> rw [hN] <;> linarith
    have h4 : a ≤ l (V σ p) := by
      rcases hσ2 σ hσ with rfl | rfl
      exacts [min_le_left _ _, min_le_right _ _]
    rw [hc]; linarith
  have hVe : ∀ σ : ℝ, |σ| = 1 → ∀ᶠ x in 𝓝 p, c < l (V σ x) - κ * ‖V σ x‖ := fun σ hσ ↦ by
    have h1 : ContinuousAt (V σ) p :=
      continuousAt_const.add (((hS.continuousAt hW).clm_apply continuousAt_const).const_smul σ)
    have h2 : ContinuousAt (fun x ↦ l (V σ x) - κ * ‖V σ x‖) p :=
      (l.continuous.continuousAt.comp h1).sub (h1.norm.const_mul κ)
    exact h2.eventually (lt_mem_nhds (hVp σ hσ))
  -- the radius
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((Filter.eventually_of_mem hW fun x hx ↦ hx).and ((hVe 1 h1a).and ((hVe (-1) h1b).and (h0 (κ / 2) (half_pos hκ)))))
  set r := R / 2 with hr
  have hr0 : 0 < r := half_pos hR
  have h2r : 2 * r = R := by rw [hr]; ring
  have hBW : Metric.closedBall p R ⊆ W := fun x hx ↦ (hball hx).1
  have hVc : ∀ σ : ℝ, |σ| = 1 → ∀ x ∈ Metric.closedBall p R, c + κ * ‖V σ x‖ ≤ l (V σ x) := fun σ hσ x hx ↦ by
    obtain ⟨-, h1, h2, -⟩ := hball hx
    rcases hσ2 σ hσ with rfl | rfl <;> linarith
  set k := κ * r / 4 with hk
  have hk0 : 0 < k := by positivity
  set m := k / 2 with hm
  have hm0 : 0 < m := half_pos hk0
  have hcap : ∀ x ∈ coneCap l p κ m k, x ∈ Metric.ball p r ∧ κ * ‖x - p‖ ≤ 3 * k / 2 := fun x hx ↦ by
    have h1 : κ * ‖x - p‖ ≤ 3 * k / 2 := by linarith [hx.1, hx.2]
    refine ⟨mem_ball_iff_norm.2 (lt_of_mul_lt_mul_left (h1.trans_lt ?_) hκ.le), h1⟩
    rw [hk]; nlinarith
  have hrR : Metric.ball p r ⊆ Metric.closedBall p R := Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  -- the Lipschitz extension
  obtain ⟨v, hv, huv⟩ := hu.extend_real
  have hBb : Metric.ball p (2 * r) ⊆ W := h2r ▸ Metric.ball_subset_closedBall.trans hBW
  have hD' : IsWeakDeriv v D (Metric.ball p (2 * r)) := (hD.congr huv).mono hBb
  have hv0 : ∀ x ∈ Metric.closedBall p R, l (x - p) + κ / 2 * ‖x - p‖ < 0 → v x = 0 := fun x hx h ↦ by
    rw [← huv (hBW hx)]; exact (hball hx).2.2.2 h
  have hScont : ContinuousOn S (Metric.closedBall p R) := hS.mono hBW
  obtain ⟨CS, hCS⟩ := (isCompact_closedBall p R).exists_bound_of_continuousOn hScont
  have hCS0 : 0 ≤ CS := (norm_nonneg _).trans (hCS p (Metric.mem_closedBall_self hR.le))
  set CV := ‖T‖ + CS * ‖T‖ with hCV
  have hCV0 : 0 ≤ CV := by positivity
  have hVb : ∀ σ : ℝ, |σ| = 1 → ∀ x ∈ Metric.closedBall p R, ‖V σ x‖ ≤ CV := fun σ hσ x hx ↦ by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]
    exact ((S x).le_opNorm T).trans (mul_le_mul_of_nonneg_right (hCS x hx) (norm_nonneg _))
  have hunif := (isCompact_closedBall p R).uniformContinuousOn_of_continuous hScont
  -- the bottom of the cap
  set F : Set ℝ² := {x | l (x - p) = -k} ∩ Metric.closedBall p (3 * k / 2 / κ) with hF
  have hFconv : Convex ℝ F := by
    refine Convex.inter (fun x hx y hy a b _ _ hab ↦ ?_) (convex_closedBall _ _)
    have h1 : a • x + b • y - p = a • (x - p) + b • (y - p) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    have hx : l (x - p) = -k := hx
    have hy : l (y - p) = -k := hy
    change l (a • x + b • y - p) = -k
    rw [h1, map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
  have hFmem : ∀ x, x ∈ F ↔ l (x - p) = -k ∧ κ * ‖x - p‖ ≤ 3 * k / 2 := fun x ↦ by
    rw [hF, mem_inter_iff, mem_closedBall_iff_norm, le_div_iff₀ hκ, mul_comm κ]; rfl
  have hFball : ∀ x ∈ F, x ∈ Metric.ball p r := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := (hFmem x).1 hx
    exact (hcap x ⟨by rw [h1, hm]; linarith, h1.ge⟩).1
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ F := by
    have h1 := hVc 1 h1a p (Metric.mem_closedBall_self hR.le)
    have h2 := mul_nonneg hκ.le (norm_nonneg (V 1 p))
    have h3 : 0 < l (V 1 p) := by linarith
    refine ⟨p - (k / l (V 1 p)) • V 1 p, (hFmem _).2 ⟨?_, ?_⟩⟩
    · rw [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul, div_mul_cancel₀ _ h3.ne']
    · rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_left_comm, div_mul_eq_mul_div, div_le_iff₀ h3]
      nlinarith
  -- the cap is a neighbourhood of `p`
  have hnhds : coneCap l p κ m k ∈ 𝓝 p := by
    have h1 : ContinuousAt (fun x ↦ l (x - p) + κ * ‖x - p‖) p := by fun_prop
    have h2 : ContinuousAt (fun x ↦ l (x - p)) p := by fun_prop
    filter_upwards [h1.eventually (gt_mem_nhds (by simpa using hm0 : (fun x ↦ l (x - p) + κ * ‖x - p‖) p < m)),
      h2.eventually (lt_mem_nhds (by simpa using hk0 : -k < (fun x ↦ l (x - p)) p))] with x h3 h4 using ⟨h3.le, h4.le⟩
  filter_upwards [hnhds] with q hq
  rw [huv (hBW (hrR (hcap q hq).1))]
  by_contra hne
  have hτ : 0 < |v q| := abs_pos.2 hne
  set τ := |v q| / 2 with hτdef
  have hτ0 : 0 < τ := half_pos hτ
  set lam := τ / (2 * (m + k)) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamv : lam * (m + k) = τ / 2 := by rw [hlam]; field_simp
  set η := lam * c / (2 * (K * CV + 1)) with hηdef
  have hη0 : 0 < η := by positivity
  have hηb : K * (η * CV) < lam * c := by
    have h1 : η * (2 * (K * CV + 1)) = lam * c := by rw [hηdef]; field_simp
    have h2 : 0 ≤ (K : ℝ) * CV := by positivity
    nlinarith
  obtain ⟨δ, hδ, hδS⟩ := Metric.uniformContinuousOn_iff.1 hunif η hη0
  set ε := min (min δ (r / 2)) (min (k / (8 * (‖l‖ + κ))) (τ / (K + 1))) with hε
  have hε0 : 0 < ε := by
    have := norm_nonneg l
    refine lt_min (lt_min hδ (half_pos hr0)) (lt_min (by positivity) (by positivity))
  have hεr : ε < r := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hεl : (‖l‖ + κ) * ε ≤ k / 8 := by
    have h1 : 0 < ‖l‖ + κ := by positivity
    have h2 : ε ≤ k / (8 * (‖l‖ + κ)) := (min_le_right _ _).trans (min_le_left _ _)
    refine (mul_le_mul_of_nonneg_left h2 h1.le).trans_eq ?_
    field_simp
  have hεK : K * ε ≤ τ := by
    have h1 : ε ≤ τ / (K + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨U, w, U', w', hUw⟩ := exists_mollified hv hD' (by rw [h2r]; exact hScont) (fun ψ hψ ↦ heq ψ (hψ.mono hBb)) hε0 hεr
  -- zero near the bottom
  have hbot : ∀ x ∈ F, U x = 0 ∧ U' x = 0 ∧ w' x = 0 := fun x hx ↦ by
    have hxb := hFball x hx
    obtain ⟨h1, h2⟩ := (hFmem x).1 hx
    refine (hUw x hxb).2.2.2.2 fun y hy ↦ ?_
    have hy' : ‖y - x‖ < ε := mem_ball_iff_norm.1 hy
    have hyR : y ∈ Metric.closedBall p R := by
      rw [mem_closedBall_iff_norm]
      have h3 : y - p = (y - x) + (x - p) := by abel
      have h4 := mem_ball_iff_norm.1 hxb
      rw [h3]
      exact (norm_add_le _ _).trans (by linarith)
    refine hv0 y hyR ?_
    have h3 : y - p = (y - x) + (x - p) := by abel
    have h4 : l (y - x) ≤ ‖l‖ * ‖y - x‖ := (le_abs_self _).trans (l.le_opNorm _)
    have h5 : ‖l‖ * ‖y - x‖ ≤ ‖l‖ * ε := mul_le_mul_of_nonneg_left hy'.le (norm_nonneg _)
    have h6 : ‖y - p‖ ≤ ε + ‖x - p‖ := by rw [h3]; exact (norm_add_le _ _).trans (by linarith)
    have h7 : κ / 2 * ‖y - p‖ ≤ κ / 2 * (ε + ‖x - p‖) := mul_le_mul_of_nonneg_left h6 (half_pos hκ).le
    have h8 : l (y - p) = l (y - x) + l (x - p) := by rw [h3, map_add]
    have h9 : 0 < κ * ε := mul_pos hκ hε0
    rw [h8, h1]
    nlinarith
  have hw0 : ∀ x ∈ F, w x = w x₀ := fun x hx ↦ by
    have h1 := hFconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := w) (f' := w') (C := 0)
      (fun y hy ↦ (hUw y (hFball y hy)).2.1.hasFDerivWithinAt) (fun y hy ↦ by rw [(hbot y hy).2.2, norm_zero]) hx₀ hx
    rw [zero_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  -- the two transports
  have key : ∀ σ : ℝ, |σ| = 1 → ∀ s : ℝ, |s| = 1 → s * (U q - σ * (w q - w x₀)) ≤ τ / 2 := fun σ hσ s hs ↦ by
    rw [← hlamv]
    refine le_of_transport (f := fun x ↦ s * (U x - σ * (w x - w x₀))) (f' := fun x ↦ s • (U' x - σ • w' x)) (V := V σ) hκ hlam0.le ?_ ?_ hc0 ?_ ?_ q hq
    · intro x hx
      have h1 := hUw x (hcap x hx).1
      exact (h1.1.sub ((h1.2.1.sub_const _).const_mul σ)).const_mul s
    · exact fun x hx ↦ hVc σ hσ x (hrR (hcap x hx).1)
    · intro x hx
      have hxb := (hcap x hx).1
      have hxR := hrR hxb
      have h1 := (hUw x hxb).2.2.2.1 σ η (V σ x) hσ ?_ ?_
      · have h2 : (s • (U' x - σ • w' x)) (V σ x) = s * (U' x (V σ x) - σ * w' x (V σ x)) := by
          simp only [smul_apply, sub_apply, smul_eq_mul]
        rw [h2, abs_mul, hs, one_mul]
        refine h1.trans_lt (lt_of_le_of_lt ?_ hηb)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hVb σ hσ x hxR) hη0.le) K.2
      · have h3 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
        simp only [hVdef]
        rw [map_add, map_smul, hSS x (hBW hxR), smul_add, smul_smul, h3, one_smul, add_comm]
      · intro y hy
        have hyR : y ∈ Metric.closedBall p R := by
          have h4 := Metric.mem_ball.1 hy
          have h5 := Metric.mem_ball.1 hxb
          rw [Metric.mem_closedBall]
          linarith [dist_triangle y x p]
        rw [← dist_eq_norm]
        exact (hδS y hyR x hxR ((Metric.mem_ball.1 hy).trans_le ((min_le_left _ _).trans (min_le_left _ _)))).le
    · intro x hx hxk
      have hxF : x ∈ F := (hFmem x).2 ⟨hxk, (hcap x hx).2⟩
      simp only [(hbot x hxF).1, hw0 x hxF, sub_self, mul_zero, le_refl]
  have hUq := (hUw q (hcap q hq).1).2.2.1
  have hU : |U q| ≤ τ / 2 := by
    have e1 := key 1 h1a 1 h1a
    have e2 := key (-1) h1b 1 h1a
    have e3 := key 1 h1a (-1) h1b
    have e4 := key (-1) h1b (-1) h1b
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h1 : |v q| ≤ |U q| + |U q - v q| := by
    have := abs_sub_abs_le_abs_sub (v q) (U q)
    rw [abs_sub_comm] at this
    linarith
  have h2 : |v q| = 2 * τ := by rw [hτdef]; ring
  linarith

/-- **Uniqueness across a space-like curve of the plane**, for a metric with continuous coefficients `G` near `p`, and a weak solution which is Lipschitz near `p`: if it is zero
where `φ < φ(p)`, near `p`, and `dφ_p = l` is positive on the causal vectors on the side of a timelike vector `T`, it is zero near `p`. -/
theorem WeakWaveAt.eventually_eq_zero {G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {O : Set ℝ²} {u : ℝ² → ℝ} {p : ℝ²} (hO : O ∈ 𝓝 p) (hG : ContinuousOn G O)
    (hL : ∀ x ∈ O, IsLorentzForm (G x)) (hu : WeakWaveAt G .lipschitz u p) {T : ℝ²} (hT : G p T T < 0) {l : ℝ² →L[ℝ] ℝ}
    (hl : ∀ z : ℝ², z ≠ 0 → G p z z ≤ 0 → G p T z < 0 → 0 < l z) {φ : ℝ² → ℝ} (hφ : HasFDerivAt φ l p) (h0 : ∀ᶠ x in 𝓝 p, φ x < φ p → u x = 0) :
    ∀ᶠ x in 𝓝 p, u x = 0 := by
  obtain ⟨⟨K, s, hs, hK⟩, W, D, hW, hpW, hw⟩ := hu
  have hpO : p ∈ O := mem_of_mem_nhds hO
  set N := (s ∩ W) ∩ O with hN
  have hNp : N ∈ 𝓝 p := inter_mem (inter_mem hs (hW.mem_nhds hpW)) hO
  have hNO : N ⊆ O := inter_subset_right
  have hw' := hw.mono (show N ⊆ W from fun x hx ↦ hx.1.2)
  refine eventually_eq_zero_of_star hNp (hK.mono fun x hx ↦ hx.1.1) hw'.2 ((continuousOn_star hG hL).mono hNO)
    (fun x hx z ↦ star_star (hL x (hNO hx)) z) (fun ψ hψ ↦ ?_) (l := l) (T := T) (fun σ hσ ↦ ?_) fun κ hκ ↦ ?_
  · refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)) (hw'.3 ψ hψ)
    by_cases hx : x ∈ N
    · exact (fluxForm_eq (hL x (hNO hx)) _ _).symm
    · simp only [hψ.fderiv_eq_zero hx, fluxForm_zero_right, zero_apply, mul_zero, sub_self]
  · have h3 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    obtain ⟨h4, h5, h6, -⟩ := null_add_star (hL p hpO) hT h3
    exact hl _ h6 h4.le (h5.trans_lt hT)
  · have h1 := (hasFDerivAt_iff_isLittleO.1 hφ).def hκ
    filter_upwards [h1, h0] with x h2 h3 h4
    refine h3 ?_
    rw [Real.norm_eq_abs] at h2
    linarith [(abs_le.1 h2).2]

/-! ### Domination -/

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ² M] [IsManifold 𝓘(ℝ, ℝ²) 1 M] {g : Metric ℝ² M} {R : GermClass} {u : M → ℝ}

open Causal (Equation UniqueAcross UniqueAcrossUp UniqueAcrossDown IncAt dAt zeroExt zeroExt_of_mem)

/-- **The local step on a surface**, for the two directions of time (`s = ±1`). -/
theorem weakWave_eventuallyEq (τ : TimeOrientation g) (hR : ∀ f p, R.mem f p → GermClass.lipschitz.mem f p) (hu : (weakWaveEquation g R).IsSolution u)
    {V : Opens M} {v : V → ℝ} (hv : v ∈ (weakWaveEquation g R).Sol V) {p : M} (hp : p ∈ V) {φ : M → ℝ} (hφ : ContMDiffOn 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) ∞ φ V)
    (hinc : IncAt τ.conePair.causal φ p) {s : ℝ} (hs : |s| = 1) (hvu : ∀ z : V, s * φ z < s * φ p → v z = u z) :
    ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z := by
  set e := chartAt ℝ² p with he
  have hea : e ∈ atlas ℝ² M := chart_mem_atlas ℝ² p
  have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ²) 1 M := IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ e.source := mem_chart_source ℝ² p
  have hpt : e p ∈ e.target := e.map_source hps
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    have := e.continuousAt_symm hpt
    rwa [ContinuousAt, e.left_inv hps] at this
  obtain ⟨r1, W, D, hW, hpW, h1⟩ := hv p hp e hea hps
  obtain ⟨r2, W', D', hW', hpW', h2⟩ := weakWaveEquation_isSolution_iff.1 hu p e hea hps
  obtain ⟨K₁, s₁, hs₁, hK₁⟩ := hR _ _ r1
  obtain ⟨K₂, s₂, hs₂, hK₂⟩ := hR _ _ r2
  have hG := g.continuousOn_coordIn hem
  have hL : ∀ y ∈ e.target, IsLorentzForm (g.coordIn e y) := fun y hy ↦ g.isLorentzForm_coordIn hem hy
  -- the difference
  have hd : WeakWaveAt (g.coordIn e) .lipschitz (fun y ↦ (zeroExt V v ∘ e.symm) y - (u ∘ e.symm) y) (e p) := by
    have hsub : (W ∩ W') ∩ e.target ⊆ W := fun x hx ↦ hx.1.1
    have hsub' : (W ∩ W') ∩ e.target ⊆ W' := fun x hx ↦ hx.1.2
    refine ⟨⟨K₁ + K₂, s₁ ∩ s₂, inter_mem hs₁ hs₂, (hK₁.mono inter_subset_left).sub (hK₂.mono inter_subset_right)⟩, _, _,
      (hW.inter hW').inter e.open_target, ⟨⟨hpW, hpW'⟩, hpt⟩,
      (h1.mono hsub).sub (hG.mono inter_subset_right) (fun x hx ↦ hL x hx.2) (h2.mono hsub')⟩
  -- the differential of `φ` in the chart
  have hφp : ContMDiffAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) 1 φ p := (hφ.contMDiffAt (V.isOpen.mem_nhds hp)).of_le (by norm_cast)
  have hφe : DifferentiableAt ℝ (φ ∘ e.symm) (e p) := by
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) 1 (φ ∘ e.symm) (e p) :=
      ContMDiffAt.comp (e p) (by rwa [e.left_inv hps]) (contMDiffAt_symm_of_mem_maximalAtlas hem hpt)
    exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt one_ne_zero
  set l := fderiv ℝ (φ ∘ e.symm) (e p) with hldef
  have hlz : ∀ z : TangentSpace 𝓘(ℝ, ℝ²) p, l (Metric.dchart e p z) = dAt φ (⟨p, z⟩ : TangentBundle 𝓘(ℝ, ℝ²) M) := fun z ↦ by
    have h3 : φ =ᶠ[𝓝 p] (φ ∘ e.symm) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hps] with x hx
      simp only [Function.comp_apply, e.left_inv hx]
    have h4 := mfderiv_comp p (hφe.mdifferentiableAt) ((Metric.mdifferentiable_of_mem_maximalAtlas hem).mdifferentiableAt hps)
    rw [← h3.mfderiv_eq, mfderiv_eq_fderiv] at h4
    exact (congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L z) h4).symm
  set T := Metric.dchart e p (s • τ.field p) with hTdef
  have hval : ∀ z z' : TangentSpace 𝓘(ℝ, ℝ²) p, g.coordIn e (e p) (Metric.dchart e p z) (Metric.dchart e p z') = g.val p z z' := fun z z' ↦
    (g.val_eq_coordIn hem hps z z').symm
  have hT : g.coordIn e (e p) T T < 0 := by
    rw [hTdef, hval]
    simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, hss, one_mul]
    exact τ.timelike p
  have key := hd.eventually_eq_zero (e.open_target.mem_nhds hpt) hG hL hT (l := s • l) (φ := fun y ↦ s * (φ ∘ e.symm) y) (fun z hz0 hz1 hz2 ↦ ?_)
    (hφe.hasFDerivAt.const_mul s) ?_
  · filter_upwards [(e.continuousAt hps).eventually key, e.open_source.mem_nhds hps] with z hz hzs hzV
    have h3 : zeroExt V v (e.symm (e z)) - u (e.symm (e z)) = 0 := hz
    rw [e.left_inv hzs, zeroExt_of_mem hzV] at h3
    exact sub_eq_zero.1 h3
  · obtain ⟨z', rfl⟩ := (Metric.isInvertible_dchart hem hps).bijective.2 z
    have hz' : z' ≠ 0 := fun h ↦ hz0 (by rw [h, map_zero])
    have hz1 : g.form p z' z' ≤ 0 := (hval z' z').symm.trans_le hz1
    have hz2 : s * g.form p (τ.field p) z' < 0 := by
      have h5 : g.form p (s • τ.field p : ℝ²) z' < 0 := (hval _ z').symm.trans_lt hz2
      have h6 : ∀ X : ℝ², g.form p (s • X) z' = s * g.form p X z' := fun X ↦ by rw [map_smul, smul_apply, smul_eq_mul]
      exact (h6 _).symm.trans_lt h5
    have h3 : τ.IsFutureCausal (x := p) (s • z' : ℝ²) := by
      refine ⟨⟨smul_ne_zero (fun h ↦ by simp [h] at hs) hz', ?_⟩, ?_⟩
      · change g.form p (s • z') (s • z') ≤ 0
        rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, hss, one_mul]
        exact hz1
      · change g.form p (τ.field p) (s • z') < 0
        exact (map_smul (g.form p (τ.field p)) s z').trans_lt hz2
    have h4 : 0 < l (Metric.dchart e p (s • z')) := (hinc _ h3).trans_eq (hlz _).symm
    rwa [map_smul, map_smul] at h4
  · filter_upwards [ht.eventually (V.isOpen.mem_nhds hp)] with y hy h3
    simp only [Function.comp_apply, e.left_inv hps] at h3 ⊢
    rw [zeroExt_of_mem hy, hvu ⟨e.symm y, hy⟩ h3, sub_self]

/-- **The weak solutions are unique across the space-like curves**, for a metric which is only continuous, in each class of locally Lipschitz functions. -/
theorem weakWaveEquation_uniqueAcross (τ : TimeOrientation g) (hR : ∀ f p, R.mem f p → GermClass.lipschitz.mem f p) (hu : (weakWaveEquation g R).IsSolution u) :
    UniqueAcross τ.conePair.causal (weakWaveEquation g R) u :=
  ⟨fun _ _ hp _ hv _ hφ hinc hvu ↦ weakWave_eventuallyEq τ hR hu hv hp hφ hinc (s := 1) abs_one fun z hz ↦ hvu z (by simpa using hz),
    fun _ _ hp _ hv _ hφ hinc hvu ↦ weakWave_eventuallyEq τ hR hu hv hp hφ hinc (s := -1) (by simp) fun z hz ↦ hvu z (by simpa using hz)⟩

variable [IsManifold 𝓘(ℝ, ℝ²) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **In dimension `1 + 1` the closed light cones dominate `d * du = 0` among the locally Lipschitz solutions**, for a metric which is only continuous; and in each smaller class. -/
theorem coneCausality_dominates_weakWaveEquation (τ : TimeOrientation g) (hR : ∀ f p, R.mem f p → GermClass.lipschitz.mem f p) :
    τ.coneCausality.DominatesEquation (weakWaveEquation g R) := fun _ hu ↦
  (weakWaveEquation_uniqueAcross τ hR hu).dominates τ.conePair_isRegularCone

/-- The same, for the locally Lipschitz solutions. -/
theorem coneCausality_dominates_lipschitz (τ : TimeOrientation g) : τ.coneCausality.DominatesEquation (weakWaveEquation g .lipschitz) :=
  coneCausality_dominates_weakWaveEquation τ fun _ _ h ↦ h

/-- The same, for the solutions of class `C^k`, `k ≥ 1`. -/
theorem coneCausality_dominates_contDiff (τ : TimeOrientation g) {k : ℕ∞ω} (hk : 1 ≤ k) :
    τ.coneCausality.DominatesEquation (weakWaveEquation g (.contDiff k)) :=
  coneCausality_dominates_weakWaveEquation τ fun _ _ h ↦ (h.of_le hk).exists_lipschitzOnWith

/-- **On an open set `Ω` of `ℝ²`**, for the metric of a function `G` which is continuous on `Ω`, with values in the Lorentzian forms: the closed light cones dominate `d * du = 0` among the
locally Lipschitz solutions. For the equation read on `Ω`, see `weakWaveEquation_opens_iff`. -/
theorem coneCausality_dominates_lipschitz_opens {Ω : Opens ℝ²} {G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {hL : ∀ x ∈ Ω, IsLorentzForm (G x)} {hG : ContinuousOn G Ω}
    (τ : TimeOrientation (Metric.ofFormOn Ω G hL hG)) : τ.coneCausality.DominatesEquation (weakWaveEquation (Metric.ofFormOn Ω G hL hG) .lipschitz) :=
  haveI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  haveI : SigmaCompactSpace Ω := sigmaCompactSpace_of_locallyCompact_secondCountable
  coneCausality_dominates_lipschitz τ

end Surface

end Lorentz.RoughWaves
