import Lorentz.RoughWaves.OsgoodTransport
import Lorentz.RoughWaves.MollifyIntegrable
import Lorentz.RoughWaves.BelowOsgood
import Lorentz.Osgood.ExpSmall

/-!
# Dimension `1 + 1`, a metric whose modulus of continuity satisfies Osgood's condition: the light cones dominate among the continuous solutions in `W^{1,1}`

Programme targets `T-lor-waves-osgood` and `T-lor-waves-log-lipschitz` (`programme/roadmap.toml`), the first half of result R13 of `programme/pde/atlas.toml`. **No label is marked**: there is no paper and no ledger.

> Dimension 1+1: for a log-Lipschitz metric the light cones dominate d*du = 0 among the continuous solutions in W^{1,1}; more generally if ω(ε) exp(T ω(ε)/ε) has the lower limit 0 at ε = 0 for some T > 0.

**More is true, and it is proved: `∫₀ ds/ω = ∞` is enough.**

* `Metric.IsLocallyOsgood`: near each point, in the preferred chart, the metric has a modulus of continuity `C ω` with `∫₀ ds/ω = ∞`; `C` and `ω` may depend on the point.
* **`coneCausality_dominates_of_osgood`**: then the causality of the closed light cones dominates the weak wave equation among the continuous solutions with a weak derivative in `L¹_loc` (`GermClass.all`), and in each class `R`, by the
  past and by the future. `coneCausality_dominates_of_osgood_opens`: on an open set of `ℝ²`.
* **`coneCausality_dominates_of_expSmall`**: the condition of the target, for a modulus which need not be concave. `coneCausality_dominates_of_logLipschitz`, `coneCausality_dominates_of_isLocallyLipschitz`. And
  `coneCausality_dominates_of_logLogModulus`: `s log(1/s) log log(1/s)`, which does not satisfy that condition.
* **`osgood_iff_dominates`, the contrast**: for a concave `ω`, the cones of every metric on `ℝ²` of modulus `C ω` dominate iff `∫₀ ds/ω = ∞`. The other half is `exists_wave_not_dominated`.
* `weakWaveEquation_uniqueAcross_of_osgood`, `WeakWaveAt.eventually_eq_zero_of_osgood`, `eventually_eq_zero_of_star_osgood`: uniqueness across the space-like curves, on a surface, in the plane, and with the operator `*` in place of the metric.

## The proof

As in `RoughWaves.Lipschitz`, `f_σ = U - σ w`, `σ = ±1`, where `U = u * ρ_ε` and `dw = (*du) * ρ_ε`, is almost constant along the null field `V_σ = T + σ S T`. In coordinates with `dφ_p = dt`, `V_σ` is a multiple of `(1, f)`, and `f` has the modulus
`C ω` in `x`. The error is not uniformly small, but small in `L¹`, and `exists_transport_small` gives `∫ χ sat(f_σ) dx → 0` at each time. There the scale at which the velocity `f` is regularised is, at each time, the size of the integral
at this time; with one scale for all the times one needs the condition `ExpSmall`.

## What is known

Uniqueness for the continuity equation `∂_t μ + div(f μ) = 0`, `μ` a signed measure and `f` of Osgood modulus, in every dimension, is a theorem of Ambrosio and Bernard (arXiv:0807.1592, Theorem 1; by Smirnov's decomposition of
currents), and of Clop, Jylhä, Mateu and Orobitg (arXiv:1701.04603, Theorem 3; by the cost of transport `∫₀^r ds/(ω(s) + δ)`). In dimension `1`, with `μ = ∂_x w`, it contains the step on the transports. The proof here is another
one, near the second: `∫ |w| dx` is a distance of transport, and `osgoodTime` is the same integral, taken of this distance and not of the displacements.

## Hypothesis checklist

| the target | here |
|---|---|
| dimension `1 + 1`, a surface as in `RoughWaves` | ✓ Hausdorff, σ-compact, `C^∞`, as in `Causal.UniqueAcross.dominates` |
| `liminf ω(ε) exp(T ω(ε)/ε) = 0` for some `T > 0` | ⚠ weakened: `∫₀ ds/ω = ∞`, in `coneCausality_dominates_of_osgood`; the modulus may depend on the point |
| all the solutions of `GermClass.all` | ✓ and each class `R` |
| by the past and by the future | ✓ |

## SCOPE (disclosed)

* **Nothing is missing for the Osgood moduli**: the theorem of Ambrosio and Bernard on signed measures is not used. It is not proved here either: the solutions `u` are continuous, and the two transports come from functions of `W^{1,1}`.
* `GermClass.all` asks `u` to be continuous. Solutions of `W^{1,1}_loc` which are not continuous are not treated.
* `osgood_iff_dominates` is about the moduli, not about one metric: a metric whose modulus does not satisfy Osgood's condition may have cones which dominate.
* `Metric.IsLocallyOsgood` is read in the preferred charts, as `Metric.HasLocalModulus` is.
* No lower order term, no density, no dimension `1 + n`, `n ≥ 2`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

local notation "ℝ²" => ℝ × ℝ

/-- **Near each point the metric has a modulus of continuity which satisfies Osgood's condition**: for its coefficients in the preferred chart, in all directions. The modulus may depend on the point. -/
def Metric.IsLocallyOsgood {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ² M] [IsManifold 𝓘(ℝ, ℝ²) 1 M] (g : Metric ℝ² M) : Prop :=
  ∀ x₀ : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ ∃ C : ℝ, ∃ s ∈ 𝓝 (chartAt ℝ² x₀ x₀), ∀ y ∈ s, ∀ z ∈ s, ‖g.coord x₀ y - g.coord x₀ z‖ ≤ C * ω ‖y - z‖

/-- One modulus for all the points. -/
theorem Metric.HasLocalModulus.isLocallyOsgood {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ² M] [IsManifold 𝓘(ℝ, ℝ²) 1 M] {g : Metric ℝ² M} {ω : ℝ → ℝ} (h : g.HasLocalModulus ω)
    (hω : IsModulus ω) (hO : Osgood ω) : g.IsLocallyOsgood := fun x₀ ↦ ⟨ω, hω, hO, h x₀⟩

/-- **The condition with an exponential**, for a modulus which need not be concave: the metric has near each point another modulus, which is concave and satisfies Osgood's condition. -/
theorem Metric.HasLocalModulus.isLocallyOsgood_of_expSmall {M : Type*} [TopologicalSpace M] [ChartedSpace ℝ² M] [IsManifold 𝓘(ℝ, ℝ²) 1 M] {g : Metric ℝ² M} {ω : ℝ → ℝ} (h : g.HasLocalModulus ω)
    (hω : IsModulus ω) (hE : ExpSmall ω) : g.IsLocallyOsgood := fun x₀ ↦ by
  obtain ⟨C, s, hs, hC⟩ := h x₀
  obtain ⟨r, hr, hrs⟩ := _root_.Metric.mem_nhds_iff.1 hs
  refine ⟨chainModulus ω, hω.isConcaveModulus_chainModulus.isModulus, hE.osgood_chainModulus hω, |C|, _, _root_.Metric.ball_mem_nhds _ hr, ?_⟩
  exact hω.norm_sub_le_chainModulus (convex_ball _ r) (abs_nonneg C) fun y hy z hz ↦
    (hC y (hrs hy) z (hrs hz)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hω.nonneg (norm_nonneg _)))

namespace RoughWaves

/-! ### Coordinates in which the covector is `dt` -/

/-- A frame `e₁, e₂` with `l(e₁) = 1`, `l(e₂) = 0`, `|e₂| ≤ 1`, as a linear isomorphism `A(t, x) = t e₁ + x e₂`. -/
theorem exists_kernel_frame {l : ℝ² →L[ℝ] ℝ} {T : ℝ²} (hT : l T ≠ 0) :
    ∃ (A : ℝ² ≃L[ℝ] ℝ²) (e₁ e₂ : ℝ²), (∀ z, A z = z.1 • e₁ + z.2 • e₂) ∧ ‖e₂‖ ≤ 1 ∧ ∀ z, l (A z) = z.1 := by
  have hl : ∀ z : ℝ², l z = z.1 * l (1, 0) + z.2 * l (0, 1) := fun z ↦ by
    conv_lhs => rw [eq_smul_add z, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  set n : ℝ² := (-l (0, 1), l (1, 0)) with hn
  have hn0 : n ≠ 0 := fun h ↦ hT (by
    have h1 : l (0, 1) = 0 := by simpa [hn] using congrArg Prod.fst h
    have h2 : l (1, 0) = 0 := by simpa [hn] using congrArg Prod.snd h
    rw [hl, h1, h2]; ring)
  have hN : 0 < ‖n‖ := norm_pos_iff.2 hn0
  set e₁ : ℝ² := (l T)⁻¹ • T with he₁
  set e₂ : ℝ² := ‖n‖⁻¹ • n with he₂
  have h1 : l e₁ = 1 := by rw [he₁, map_smul, smul_eq_mul, inv_mul_cancel₀ hT]
  have h2 : l e₂ = 0 := by rw [he₂, map_smul, hl n, hn]; simp; right; ring
  have h3 : e₂ ≠ 0 := smul_ne_zero (inv_ne_zero hN.ne') hn0
  let A₀ : ℝ² →ₗ[ℝ] ℝ² := (LinearMap.fst ℝ ℝ ℝ).smulRight e₁ + (LinearMap.snd ℝ ℝ ℝ).smulRight e₂
  have hA₀ : ∀ z, A₀ z = z.1 • e₁ + z.2 • e₂ := fun z ↦ rfl
  have hlA : ∀ z, l (A₀ z) = z.1 := fun z ↦ by rw [hA₀, map_add, map_smul l z.1 e₁, map_smul l z.2 e₂, h1, h2]; simp
  have hinj : Function.Injective A₀ := (injective_iff_map_eq_zero _).2 fun z hz ↦ by
    have e1 : z.1 = 0 := by rw [← hlA z, hz, map_zero]
    rw [hA₀, e1, zero_smul, zero_add] at hz
    exact Prod.ext e1 ((smul_eq_zero.1 hz).resolve_right h3)
  refine ⟨(LinearEquiv.ofInjectiveEndo A₀ hinj).toContinuousLinearEquiv, e₁, e₂, fun z ↦ rfl, ?_, hlA⟩
  rw [he₂, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']

/-- An affine change of variables multiplies the integrals by a constant. -/
theorem exists_integral_comp (A : ℝ² ≃L[ℝ] ℝ²) (p : ℝ²) : ∃ m : ℝ, ∀ P : ℝ² → ℝ, Integrable P → Integrable (fun z ↦ P (p + A z)) ∧ ∫ z, P (p + A z) = m * ∫ z, P z := by
  have hdet : LinearMap.det (A : ℝ² →ₗ[ℝ] ℝ²) ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have h1 : Measure.map A (volume : Measure ℝ²) = ENNReal.ofReal |(LinearMap.det (A : ℝ² →ₗ[ℝ] ℝ²))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hme : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  refine ⟨|(LinearMap.det (A : ℝ² →ₗ[ℝ] ℝ²))⁻¹|, fun P hP ↦ ?_⟩
  have hP' : Integrable fun z ↦ P (p + z) := hP.comp_add_left p
  constructor
  · have h2 : Integrable (fun z ↦ P (p + z)) (Measure.map A volume) := by rw [h1]; exact hP'.smul_measure ENNReal.ofReal_ne_top
    exact hme.integrable_map_iff.1 h2
  · have h2 := hme.integral_map (μ := volume) fun z ↦ P (p + z)
    rw [← h2, h1, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), integral_add_left_eq_self (fun z ↦ P z) p, smul_eq_mul]

/-- The slope `f` of the null vector `T + σ S T = l(T + σ S T) (e₁ + f e₂)` is a Lipschitz function of `S`. -/
theorem exists_slope_bounds (A : ℝ² ≃L[ℝ] ℝ²) {S : ℝ² → ℝ² →L[ℝ] ℝ²} {p T : ℝ²} (hS : ContinuousAt S p) {l : ℝ² →L[ℝ] ℝ} {σ : ℝ} (hl : 0 < l (T + σ • S p T)) :
    ∃ K F : ℝ, 0 ≤ K ∧ 1 ≤ F ∧ ∃ N ∈ 𝓝 p, ∀ x ∈ N, 0 < l (T + σ • S x T) ∧ |(A.symm (T + σ • S x T)).2 / l (T + σ • S x T)| ≤ F ∧
      ∀ y ∈ N, |(A.symm (T + σ • S x T)).2 / l (T + σ • S x T) - (A.symm (T + σ • S y T)).2 / l (T + σ • S y T)| ≤ K * ‖S x - S y‖ := by
  set Φ : (ℝ² →L[ℝ] ℝ²) → ℝ := fun s ↦ (A.symm (T + σ • s T)).2 / l (T + σ • s T) with hΦ
  have h1 : ContDiff ℝ 1 fun s : ℝ² →L[ℝ] ℝ² ↦ T + σ • s T := contDiff_const.add ((contDiff_id.clm_apply contDiff_const).const_smul σ)
  have h2 : ContDiffAt ℝ 1 Φ (S p) :=
    (contDiff_snd.comp (A.symm.contDiff.comp h1)).contDiffAt.div (l.contDiff.comp h1).contDiffAt hl.ne'
  obtain ⟨K, t, ht, hK⟩ := h2.exists_lipschitzOnWith
  have h3 : ∀ᶠ x in 𝓝 p, 0 < l (T + σ • S x T) :=
    (l.continuous.continuousAt.comp (h1.continuous.continuousAt.comp hS)).eventually (lt_mem_nhds hl)
  have h4 : ∀ᶠ x in 𝓝 p, |Φ (S x)| < |Φ (S p)| + 1 :=
    ((h2.continuousAt.comp hS).abs).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨K, |Φ (S p)| + 1, K.2, by linarith [abs_nonneg (Φ (S p))], _, (h3.and (h4.and (hS.eventually ht))), fun x hx ↦ ⟨hx.1, hx.2.1.le, fun y hy ↦ ?_⟩⟩
  have := hK.dist_le_mul _ hx.2.2 _ hy.2.2
  rwa [Real.dist_eq, dist_eq_norm] at this

/-! ### The local theorem -/

/-- **Uniqueness across a space-like curve**, with the operator `S` in place of the metric. `u` is continuous near `p`, `D` is its weak derivative, in `L¹`, `D ∘ S` is weakly closed, `S² = 1`, `S` has the modulus `C ω` with
`∫₀ ds/ω = ∞`, and `l` is positive on `T + S T` and on `T - S T`. If `u = 0` where `l(x - p) < -κ |x - p|`, near `p`, for each `κ > 0`, then `u = 0` near `p`. -/
theorem eventually_eq_zero_of_star_osgood {u : ℝ² → ℝ} {D : ℝ² → ℝ² →L[ℝ] ℝ} {W : Set ℝ²} {p : ℝ²} (hW : W ∈ 𝓝 p) (hu : ContinuousOn u W)
    (hD : IsWeakDeriv u D W) {S : ℝ² → ℝ² →L[ℝ] ℝ²} (hS : ContinuousOn S W) (hSS : ∀ x ∈ W, ∀ z, S x (S x z) = z)
    (heq : ∀ ψ, IsTest ψ W → ∫ x, (D x (S x (0, 1)) * fderiv ℝ ψ x (1, 0) - D x (S x (1, 0)) * fderiv ℝ ψ x (0, 1)) = 0)
    {ω : ℝ → ℝ} (hω : IsModulus ω) (hO : Osgood ω) {C : ℝ} (hSω : ∀ x ∈ W, ∀ y ∈ W, ‖S x - S y‖ ≤ C * ω ‖x - y‖)
    {l : ℝ² →L[ℝ] ℝ} {T : ℝ²} (hl : ∀ σ : ℝ, |σ| = 1 → 0 < l (T + σ • S p T))
    (h0 : ∀ κ > 0, ∀ᶠ x in 𝓝 p, l (x - p) + κ * ‖x - p‖ < 0 → u x = 0) : ∀ᶠ x in 𝓝 p, u x = 0 := by
  have hpW : p ∈ W := mem_of_mem_nhds hW
  have h1a : |(1 : ℝ)| = 1 := abs_one
  have h1b : |(-1 : ℝ)| = 1 := by simp
  have hσ2 : ∀ σ : ℝ, |σ| = 1 → σ = 1 ∨ σ = -1 := fun σ h ↦ (abs_eq zero_le_one).1 h
  have hlT : l T ≠ 0 := by
    have e1 := hl 1 h1a
    have e2 := hl (-1) h1b
    simp only [map_add, map_smul, smul_eq_mul] at e1 e2
    intro h; rw [h] at e1 e2; linarith
  obtain ⟨A, e₁, e₂, hA, he₂, hlA⟩ := exists_kernel_frame hlT
  obtain ⟨m, hm⟩ := exists_integral_comp A p
  have hSp := hS.continuousAt hW
  obtain ⟨K₁, F₁, hK₁, hF₁, N₁, hN₁, hb₁⟩ := exists_slope_bounds A hSp (hl 1 h1a)
  obtain ⟨K₂, F₂, hK₂, hF₂, N₂, hN₂, hb₂⟩ := exists_slope_bounds A hSp (hl (-1) h1b)
  set V : ℝ → ℝ² → ℝ² := fun σ x ↦ T + σ • S x T with hV
  set f₀ : ℝ → ℝ² → ℝ := fun σ x ↦ (A.symm (V σ x)).2 / l (V σ x) with hf₀
  set F := F₁ + F₂ with hF
  have hF0 : 0 < F := by rw [hF]; linarith
  set C' := (K₁ + K₂) * |C| + 1 with hC'
  have hC'0 : 0 < C' := by have := mul_nonneg (add_nonneg hK₁ hK₂) (abs_nonneg C); linarith
  have hbσ : ∀ σ : ℝ, |σ| = 1 → ∀ x ∈ (N₁ ∩ N₂) ∩ W, 0 < l (V σ x) ∧ |f₀ σ x| ≤ F ∧ ∀ y ∈ (N₁ ∩ N₂) ∩ W, |f₀ σ x - f₀ σ y| ≤ C' * ω ‖x - y‖ := fun σ hσ x hx ↦ by
    have key : ∀ K, 0 ≤ K → K ≤ K₁ + K₂ → ∀ y ∈ (N₁ ∩ N₂) ∩ W, |f₀ σ x - f₀ σ y| ≤ K * ‖S x - S y‖ → |f₀ σ x - f₀ σ y| ≤ C' * ω ‖x - y‖ := fun K hK hK' y hy h ↦ by
      have e0 := hω.nonneg (norm_nonneg (x - y))
      have e1 : ‖S x - S y‖ ≤ |C| * ω ‖x - y‖ := (hSω x hx.2 y hy.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) e0)
      have e2 : 0 ≤ |C| * ω ‖x - y‖ := mul_nonneg (abs_nonneg _) e0
      have e3 := mul_le_mul_of_nonneg_left e1 hK
      have e4 := mul_le_mul_of_nonneg_right hK' e2
      have e5 : C' * ω ‖x - y‖ = (K₁ + K₂) * (|C| * ω ‖x - y‖) + ω ‖x - y‖ := by rw [hC']; ring
      linarith
    rcases hσ2 σ hσ with rfl | rfl
    · obtain ⟨a1, a2, a3⟩ := hb₁ x hx.1.1
      exact ⟨a1, a2.trans (by rw [hF]; linarith), fun y hy ↦ key K₁ hK₁ (by linarith) y hy (a3 y hy.1.1)⟩
    · obtain ⟨a1, a2, a3⟩ := hb₂ x hx.1.2
      exact ⟨a1, a2.trans (by rw [hF]; linarith), fun y hy ↦ key K₂ hK₂ (by linarith) y hy (a3 y hy.1.2)⟩
  -- the constants
  set κ := F⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hF0
  have hκ1 : κ ≤ 1 := inv_le_one_of_one_le₀ (by rw [hF]; linarith)
  set a := ‖(A : ℝ² →L[ℝ] ℝ²)‖ + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; linarith [norm_nonneg (A : ℝ² →L[ℝ] ℝ²)]
  have ha0 : 0 < a := by linarith
  set κ₀ := κ / (8 * a) with hκ₀
  have hκ₀0 : 0 < κ₀ := by positivity
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((Filter.eventually_of_mem (inter_mem (inter_mem hN₁ hN₂) hW) fun x hx ↦ hx).and (h0 κ₀ hκ₀0))
  set r := R / 2 with hr
  have hr0 : 0 < r := half_pos hR
  have h2r : 2 * r = R := by rw [hr]; ring
  have hBW : Metric.closedBall p (2 * r) ⊆ W := fun x hx ↦ (hball (h2r ▸ hx)).1.2
  have hrR : Metric.closedBall p (r / 2) ⊆ Metric.closedBall p (2 * r) := Metric.closedBall_subset_closedBall (by linarith)
  have hgood : ∀ x ∈ Metric.closedBall p (r / 2), x ∈ (N₁ ∩ N₂) ∩ W := fun x hx ↦ (hball (h2r ▸ hrR hx)).1
  set r' := r / a with hr'
  have hr'0 : 0 < r' := by positivity
  have har : a * r' = r := by rw [hr']; field_simp
  set k := κ * r' / 8 with hk
  have hk0 : 0 < k := by positivity
  have hkr : k ≤ r' / 2 := by rw [hk]; nlinarith
  set X := r' / 2 with hX
  have hX0 : 0 < X := half_pos hr'0
  set μ := κ / r' with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμX : 2 * k ≤ μ * X ^ 2 := le_of_eq (by rw [hk, hμ, hX]; field_simp; ring)
  have hμF : 2 * μ * X * F ≤ 1 := le_of_eq (by rw [hμ, hX, hκ]; field_simp)
  set q : ℝ² → ℝ² := fun z ↦ p + A z with hq
  have hqd : ∀ z, HasFDerivAt q (A : ℝ² →L[ℝ] ℝ²) z := fun z ↦ A.hasFDerivAt.const_add p
  have hqc : Continuous q := continuous_const.add A.continuous
  have hbox0 : ∀ t ∈ Icc (-k) k, ∀ x ∈ Icc (-X) X, ‖A (t, x)‖ ≤ a * (r' / 2) := fun t ht x hx ↦ by
    refine ((A : ℝ² →L[ℝ] ℝ²).le_opNorm (t, x)).trans (mul_le_mul (by rw [ha]; linarith) ?_ (norm_nonneg _) ha0.le)
    rw [Prod.norm_def]
    exact max_le ((abs_le.2 ht).trans hkr) (abs_le.2 hx)
  have hbox : ∀ t ∈ Icc (-k) k, ∀ x ∈ Icc (-X) X, q (t, x) ∈ Metric.closedBall p (r / 2) := fun t ht x hx ↦ by
    rw [mem_closedBall_iff_norm, hq, add_sub_cancel_left]
    refine (hbox0 t ht x hx).trans_eq ?_
    rw [← har]; ring
  -- bounds on the large ball
  have huc := hu.mono hBW
  have hSc := hS.mono hBW
  obtain ⟨c, hc⟩ := (isCompact_closedBall p (2 * r)).exists_bound_of_continuousOn hSc
  have hBb : Metric.ball p (2 * r) ⊆ W := Metric.ball_subset_closedBall.trans hBW
  set I := ∫ x in Metric.ball p (2 * r), ‖D x‖ with hI
  have hunifS := (isCompact_closedBall p (2 * r)).uniformContinuousOn_of_continuous hSc
  have hunifu := (isCompact_closedBall p (2 * r)).uniformContinuousOn_of_continuous huc
  -- the estimate, for each `r₀`
  have main : ∀ r₀ > 0, ∀ t ∈ Icc (-k) k, ∫ x in -X..X, capWeight k μ (t, x) * sat (u (q (t, x))) ≤ 3 * r₀ := by
    intro r₀ hr₀ t ht
    obtain ⟨η, hη, hest⟩ := exists_transport_small hω hO hC'0 (M := m * ((1 + c) * I)) hk0 hμ0 hX0 hμX hμF hr₀
    set η₁ := η / (‖e₁‖ + F + 1) with hη₁
    have hden : 0 < ‖e₁‖ + F + 1 := by have := norm_nonneg e₁; linarith
    have hη₁0 : 0 < η₁ := by positivity
    obtain ⟨δ₁, hδ₁, hδS⟩ := Metric.uniformContinuousOn_iff.1 hunifS η₁ hη₁0
    set τ := r₀ / (2 * X) with hτ
    have hτ0 : 0 < τ := by positivity
    obtain ⟨δ₂, hδ₂, hδu⟩ := Metric.uniformContinuousOn_iff.1 hunifu τ hτ0
    have hlκ : 0 < ‖l‖ + κ₀ := by have := norm_nonneg l; linarith
    set ε := min (min δ₁ δ₂) (min (r / 2) (k / (4 * (‖l‖ + κ₀)))) with hε
    have hε0 : 0 < ε := lt_min (lt_min hδ₁ hδ₂) (lt_min (half_pos hr0) (by positivity))
    have hε1 : ε ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hε2 : ε ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hε3 : ε ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε4 : (‖l‖ + κ₀) * ε ≤ k / 4 := by
      have h1 : ε ≤ k / (4 * (‖l‖ + κ₀)) := (min_le_right _ _).trans (min_le_right _ _)
      refine (mul_le_mul_of_nonneg_left h1 hlκ.le).trans_eq ?_
      field_simp
    have hnear : ∀ x ∈ Metric.closedBall p (r / 2), ∀ y ∈ Metric.ball x ε, y ∈ Metric.closedBall p (2 * r) := fun x hx y hy ↦ by
      have h1 := Metric.mem_closedBall.1 hx
      have h2 := Metric.mem_ball.1 hy
      exact Metric.mem_closedBall.2 (by linarith [dist_triangle y x p])
    obtain ⟨U, w, P, hUC, hwC, hPc, hP0, hPi, hPI, hUw⟩ := exists_mollified_integrable huc (hD.mono hBb) hSc hc (fun ψ hψ ↦ heq ψ (hψ.mono hBb)) hε0
      (by linarith : ε < r)
    obtain ⟨hPi', hPI'⟩ := hm P hPi
    have hUd : ∀ z, HasFDerivAt U (fderiv ℝ U z) z := fun z ↦ ((hUC.differentiable one_ne_zero) z).hasFDerivAt
    have hwd : ∀ z, HasFDerivAt w (fderiv ℝ w z) z := fun z ↦ ((hwC.differentiable one_ne_zero) z).hasFDerivAt
    -- zero at the bottom
    have hbot : ∀ x ∈ Icc (-X) X, U (q (-k, x)) = 0 ∧ fderiv ℝ w (q (-k, x)) = 0 := fun x hx ↦ by
      have hkk : -k ∈ Icc (-k) k := ⟨le_rfl, by linarith⟩
      have hxb := hbox _ hkk x hx
      refine (hUw _ hxb).2.2.2 fun y hy ↦ (hball (h2r ▸ hnear _ hxb y hy)).2 ?_
      have hy' : ‖y - q (-k, x)‖ < ε := mem_ball_iff_norm.1 hy
      have e1 : y - p = (y - q (-k, x)) + A (-k, x) := by simp only [hq]; abel
      have e2 : l (y - q (-k, x)) ≤ ‖l‖ * ε := (le_abs_self _).trans ((l.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy'.le (norm_nonneg _)))
      have e3 : ‖y - p‖ ≤ ε + a * (r' / 2) := by rw [e1]; exact (norm_add_le _ _).trans (add_le_add hy'.le (hbox0 _ hkk x hx))
      have e4 : l (y - p) = l (y - q (-k, x)) + -k := by rw [e1, map_add, hlA]
      have e5 := mul_le_mul_of_nonneg_left e3 hκ₀0.le
      have e6 : κ₀ * (a * (r' / 2)) = k / 2 := by rw [hκ₀, hk]; field_simp
      rw [e4]
      linarith
    set w₀ := w (q (-k, 0)) with hw₀
    have hwbot : ∀ x ∈ Icc (-X) X, w (q (-k, x)) = w₀ := fun x hx ↦ by
      have hd : ∀ y ∈ Icc (-X) X, HasDerivWithinAt (fun x : ℝ ↦ w (q (-k, x))) 0 (Icc (-X) X) y := fun y hy ↦ by
        have h1 := ((hwd (q (-k, y))).comp (-k, y) (hqd (-k, y))).comp_hasDerivAt (f := fun x : ℝ ↦ ((-k, x) : ℝ²)) y ((hasDerivAt_const y (-k)).prodMk (hasDerivAt_id y))
        rw [(hbot y hy).2] at h1
        exact (h1.congr_deriv (by simp)).hasDerivWithinAt
      have h1 := (convex_Icc (-X) X).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (by simp) (show (0 : ℝ) ∈ Icc (-X) X from ⟨by linarith, hX0.le⟩) hx
      rw [zero_mul] at h1
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    -- the two transports
    have key : ∀ σ : ℝ, |σ| = 1 → ∫ x in -X..X, capWeight k μ (t, x) * sat (U (q (t, x)) - σ * (w (q (t, x)) - w₀)) ≤ r₀ := fun σ hσ ↦ by
      have hclamp : ∀ x, max (-X) (min X x) ∈ Icc (-X) X := fun x ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hclampd : ∀ x y, |max (-X) (min X x) - max (-X) (min X y)| ≤ |x - y| := fun x y ↦ by
        have h1 := abs_max_sub_max_le_max (-X) (min X x) (-X) (min X y)
        have h2 := abs_min_sub_min_le_max X x X y
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min X x - min X y))] at h1
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] at h2
        exact h1.trans h2
      have hWC : ContDiff ℝ 1 fun z ↦ U (q z) - σ * (w (q z) - w₀) := by
        have hqC : ContDiff ℝ 1 q := contDiff_const.add A.contDiff
        exact (hUC.comp hqC).sub (contDiff_const.mul ((hwC.comp hqC).sub contDiff_const))
      have hWd : ∀ z v, fderiv ℝ (fun z ↦ U (q z) - σ * (w (q z) - w₀)) z v = fderiv ℝ U (q z) (A v) - σ * fderiv ℝ w (q z) (A v) := fun z v ↦ by
        have h1 := (((hUd (q z)).comp z (hqd z)).sub ((((hwd (q z)).comp z (hqd z)).sub_const w₀).const_mul σ)).fderiv
        have h2 : fderiv ℝ (fun z ↦ U (q z) - σ * (w (q z) - w₀)) z = _ := h1
        rw [h2]; simp
      refine hest (fun t x ↦ f₀ σ (q (t, max (-X) (min X x)))) (fun z ↦ U (q z) - σ * (w (q z) - w₀)) (fun z ↦ P (q z)) ?_ ?_ hWC (hPc.comp hqc) (fun z ↦ hP0 _) ?_ ?_ ?_ t ht
      · intro s hs x y
        have h1 := (hbσ σ hσ _ (hgood _ (hbox s hs _ (hclamp x)))).2.2 _ (hgood _ (hbox s hs _ (hclamp y)))
        refine h1.trans (mul_le_mul_of_nonneg_left (hω.monotoneOn (mem_Ici.2 (norm_nonneg _)) (mem_Ici.2 (abs_nonneg _)) ?_) hC'0.le)
        have h2 : q (s, max (-X) (min X x)) - q (s, max (-X) (min X y)) = (max (-X) (min X x) - max (-X) (min X y)) • e₂ := by
          simp only [hq, hA]; rw [sub_smul]; abel
        rw [h2, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) he₂).trans (hclampd x y)
      · exact fun s hs x ↦ (hbσ σ hσ _ (hgood _ (hbox s hs _ (hclamp x)))).2.1
      · have hXX : -X ≤ X := by linarith
        have hkk : -k ≤ k := by linarith
        have h1 : ∫ s in -k..k, ∫ x in -X..X, P (q (s, x)) = ∫ z in Ioc (-k) k ×ˢ Ioc (-X) X, P (q z) := by
          rw [intervalIntegral.integral_of_le hkk, Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hPi'.integrableOn)]
          simp only [intervalIntegral.integral_of_le hXX]
        rw [h1]
        refine (setIntegral_le_integral hPi' (Eventually.of_forall fun z ↦ hP0 _)).trans_eq ?_
        rw [hPI', hPI]
      · intro x hx
        simp only [(hbot x hx).1, hwbot x hx, sub_self, mul_zero]
      · intro s hs x hx _
        have hxb := hbox s hs x hx
        obtain ⟨-, b1, b2, -⟩ := hUw _ hxb
        have hcx : max (-X) (min X x) = x := by rw [min_eq_right hx.2, max_eq_right hx.1]
        rw [hcx, hWd, hWd]
        have ha1 : A (0, 1) = e₂ := by rw [hA]; simp
        obtain ⟨hlV, hfF, -⟩ := hbσ σ hσ _ (hgood _ hxb)
        set f := f₀ σ (q (s, x)) with hf
        have ha2 : A (1, f) = (l (V σ (q (s, x))))⁻¹ • V σ (q (s, x)) := by
          have h1 : A (A.symm (V σ (q (s, x)))) = V σ (q (s, x)) := A.apply_symm_apply _
          have h2 : (A.symm (V σ (q (s, x)))).1 = l (V σ (q (s, x))) := by rw [← hlA, h1]
          rw [hA, h2] at h1
          have h3 := congrArg (fun z ↦ (l (V σ (q (s, x))))⁻¹ • z) h1
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hlV.ne'] at h3
          rw [hA, ← h3]
          simp only [hf, hf₀, div_eq_inv_mul]
        constructor
        · rw [ha1]
          exact (b1 σ e₂ hσ).trans (mul_le_of_le_one_left (hP0 _) he₂)
        · have hxW := (hgood _ hxb).2
          have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
          have h1 : σ • S (q (s, x)) (V σ (q (s, x))) = V σ (q (s, x)) := by
            simp only [hV]
            rw [map_add, map_smul, hSS _ hxW, smul_add, smul_smul, hσσ, one_smul, add_comm]
          have h2 : σ • S (q (s, x)) (A (1, f)) = A (1, f) := by rw [ha2, map_smul, smul_comm, h1]
          have h3 := b2 σ η₁ (A (1, f)) hσ h2 fun y hy ↦ by
            rw [← dist_eq_norm]
            exact (hδS y (hnear _ hxb y hy) _ (hrR hxb) ((Metric.mem_ball.1 hy).trans_le hε1)).le
          refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hP0 _))
          have h4 : ‖A (1, f)‖ ≤ ‖e₁‖ + F + 1 := by
            rw [hA]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, norm_one, one_mul, Real.norm_eq_abs]
            have := mul_le_of_le_one_right (abs_nonneg f) he₂
            linarith
          refine (mul_le_mul_of_nonneg_left h4 hη₁0.le).trans_eq ?_
          rw [hη₁]; field_simp
    -- the conclusion for `u`
    have hXX : -X ≤ X := by linarith
    have hqt : Continuous fun x : ℝ ↦ q (t, x) := hqc.comp (by fun_prop)
    have hχt : Continuous fun x : ℝ ↦ capWeight k μ (t, x) := contDiff_capWeight.continuous.comp (by fun_prop)
    have hint : ∀ σ : ℝ, Continuous fun x : ℝ ↦ capWeight k μ (t, x) * sat (U (q (t, x)) - σ * (w (q (t, x)) - w₀)) := fun σ ↦
      hχt.mul (contDiff_sat.continuous.comp ((hUC.continuous.comp hqt).sub (continuous_const.mul ((hwC.continuous.comp hqt).sub continuous_const))))
    have huq : ContinuousOn (fun x : ℝ ↦ u (q (t, x))) (Icc (-X) X) := huc.comp hqt.continuousOn fun x hx ↦ hrR (hbox t ht x hx)
    have hle : ∀ x ∈ Icc (-X) X, capWeight k μ (t, x) * sat (u (q (t, x))) ≤
        (capWeight k μ (t, x) * sat (U (q (t, x)) - 1 * (w (q (t, x)) - w₀)) + capWeight k μ (t, x) * sat (U (q (t, x)) - -1 * (w (q (t, x)) - w₀))) + τ := fun x hx ↦ by
      have hxb := hbox t ht x hx
      have b0 := (hUw _ hxb).1 τ fun y hy ↦ by
        rw [← Real.dist_eq]
        exact (hδu y (hnear _ hxb y hy) _ (hrR hxb) ((Metric.mem_ball.1 hy).trans_le hε2)).le
      have h1 := sat_half_add_le (U (q (t, x)) - 1 * (w (q (t, x)) - w₀)) (U (q (t, x)) - -1 * (w (q (t, x)) - w₀))
      have h2 : ((U (q (t, x)) - 1 * (w (q (t, x)) - w₀)) + (U (q (t, x)) - -1 * (w (q (t, x)) - w₀))) / 2 = U (q (t, x)) := by ring
      rw [h2] at h1
      have h3 := abs_sat_sub_le (u (q (t, x))) (U (q (t, x)))
      rw [abs_sub_comm (u _)] at h3
      have h4 := (abs_le.1 (h3.trans b0)).2
      have hχ0 := capWeight_nonneg (k := k) (μ := μ) (t, x)
      have h5 := mul_le_mul_of_nonneg_left (show sat (u (q (t, x))) ≤ (sat (U (q (t, x)) - 1 * (w (q (t, x)) - w₀)) + sat (U (q (t, x)) - -1 * (w (q (t, x)) - w₀))) + τ by linarith) hχ0
      have h6 := mul_le_of_le_one_left hτ0.le (capWeight_le_one (k := k) (μ := μ) (t, x))
      linarith
    have i1 := (hint 1).intervalIntegrable (μ := volume) (-X) X
    have i2 := (hint (-1)).intervalIntegrable (μ := volume) (-X) X
    have h1 := intervalIntegral.integral_mono_on hXX ((hχt.continuousOn.mul (contDiff_sat.continuous.comp_continuousOn huq)).intervalIntegrable_of_Icc hXX)
      ((i1.add i2).add (intervalIntegrable_const (c := τ))) hle
    refine h1.trans ?_
    have h2 : ∫ x in -X..X, ((capWeight k μ (t, x) * sat (U (q (t, x)) - 1 * (w (q (t, x)) - w₀)) + capWeight k μ (t, x) * sat (U (q (t, x)) - -1 * (w (q (t, x)) - w₀))) + τ) =
        ((∫ x in -X..X, capWeight k μ (t, x) * sat (U (q (t, x)) - 1 * (w (q (t, x)) - w₀))) + ∫ x in -X..X, capWeight k μ (t, x) * sat (U (q (t, x)) - -1 * (w (q (t, x)) - w₀))) + (X - -X) * τ := by
      rw [intervalIntegral.integral_add (i1.add i2) intervalIntegrable_const, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const, smul_eq_mul]
    refine h2.trans_le ?_
    have e1 := key 1 h1a
    have e2 := key (-1) h1b
    have e3 : (X - -X) * τ = r₀ := by rw [hτ]; field_simp; ring
    linarith
  -- `u = 0` where the weight is positive
  have hzero : ∀ t ∈ Icc (-k) k, ∀ x ∈ Icc (-X) X, t + μ * x ^ 2 < k → u (q (t, x)) = 0 := fun t ht x hx hlt ↦ by
    by_contra hne
    have hqt : Continuous fun x : ℝ ↦ q (t, x) := hqc.comp (by fun_prop)
    have hχt : Continuous fun x : ℝ ↦ capWeight k μ (t, x) := contDiff_capWeight.continuous.comp (by fun_prop)
    have huq : ContinuousOn (fun x : ℝ ↦ u (q (t, x))) (Icc (-X) X) := huc.comp hqt.continuousOn fun x hx ↦ hrR (hbox t ht x hx)
    have h1 : 0 < ∫ x in -X..X, capWeight k μ (t, x) * sat (u (q (t, x))) := by
      refine intervalIntegral.integral_pos (by linarith) (hχt.continuousOn.mul (contDiff_sat.continuous.comp_continuousOn huq))
        (fun y _ ↦ mul_nonneg (capWeight_nonneg _) (sat_nonneg _)) ⟨x, hx, mul_pos (capWeight_pos hlt) ?_⟩
      exact lt_of_le_of_ne (sat_nonneg _) fun h ↦ hne (sat_eq_zero h.symm)
    have h2 := main _ (by positivity : 0 < (∫ x in -X..X, capWeight k μ (t, x) * sat (u (q (t, x)))) / 6) t ht
    linarith
  -- a neighbourhood of `p`
  have hz : Tendsto (fun y ↦ A.symm (y - p)) (𝓝 p) (𝓝 (0 : ℝ²)) := by
    have : Continuous fun y ↦ A.symm (y - p) := A.symm.continuous.comp (continuous_id.sub continuous_const)
    simpa using this.tendsto p
  have hn1 : ∀ᶠ z : ℝ² in 𝓝 0, z.1 ∈ Ioo (-k) k := continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simpa using hk0) (by simpa using hk0))
  have hn2 : ∀ᶠ z : ℝ² in 𝓝 0, z.2 ∈ Ioo (-X) X := continuous_snd.continuousAt.eventually (Ioo_mem_nhds (by simpa using hX0) (by simpa using hX0))
  have hn3 : ∀ᶠ z : ℝ² in 𝓝 0, z.1 + μ * z.2 ^ 2 < k := by
    have : Continuous fun z : ℝ² ↦ z.1 + μ * z.2 ^ 2 := by fun_prop
    exact this.continuousAt.eventually (gt_mem_nhds (by simpa using hk0))
  filter_upwards [hz.eventually (hn1.and (hn2.and hn3))] with y hy
  have h1 := hzero _ (Ioo_subset_Icc_self hy.1) _ (Ioo_subset_Icc_self hy.2.1) hy.2.2
  have h2 : q ((A.symm (y - p)).1, (A.symm (y - p)).2) = y := by simp only [hq, Prod.mk.eta, A.apply_symm_apply]; abel
  rwa [h2] at h1

/-- The operator `*` of a Lorentzian form depends on it in a `C¹` way. -/
theorem contDiffAt_star_form {B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} (hB : IsLorentzForm B) : ContDiffAt ℝ 1 star B := by
  have h : ∀ v w : ℝ², ContDiff ℝ 1 fun B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ ↦ B v w := fun v w ↦ (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  have h1 : ContDiffAt ℝ 1 formDet B := (((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))).contDiffAt
  have h2 : ContDiffAt ℝ 1 (fun B ↦ (√|formDet B|)⁻¹) B :=
    ContDiffAt.inv (ContDiffAt.sqrt (h1.abs (formDet_neg hB).ne) (abs_pos.2 (formDet_neg hB).ne).ne') (sqrt_formDet_pos hB).ne'
  have h3 : ∀ v : ℝ², ContDiff ℝ 1 fun B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ ↦ B.flip v := fun v ↦
    (ContinuousLinearMap.flipₗᵢ ℝ ℝ² ℝ² ℝ).contDiff.clm_apply contDiff_const
  have h4 : ∀ v w : ℝ², ContDiff ℝ 1 fun B : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ ↦ (B.flip v).smulRight w := fun v w ↦
    ((ContinuousLinearMap.smulRightL ℝ ℝ² ℝ²).contDiff.comp (h3 v)).clm_apply contDiff_const
  exact h2.smul ((h4 _ _).sub (h4 _ _)).contDiffAt

/-- **Uniqueness across a space-like curve of the plane**, for a metric with coefficients `G` near `p` whose modulus satisfies Osgood's condition, and every continuous weak solution with a weak derivative in `L¹`: if it is zero
where `φ < φ(p)`, near `p`, and `dφ_p = l` is positive on the causal vectors on the side of a timelike vector `T`, it is zero near `p`. -/
theorem WeakWaveAt.eventually_eq_zero_of_osgood {G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ} {O : Set ℝ²} {u : ℝ² → ℝ} {p : ℝ²} {R : GermClass} (hO : O ∈ 𝓝 p)
    (hL : ∀ x ∈ O, IsLorentzForm (G x)) {ω : ℝ → ℝ} (hω : IsModulus ω) (hOs : Osgood ω) {C : ℝ} (hGω : ∀ x ∈ O, ∀ y ∈ O, ‖G x - G y‖ ≤ C * ω ‖x - y‖)
    (hu : WeakWaveAt G R u p) {T : ℝ²} (hT : G p T T < 0) {l : ℝ² →L[ℝ] ℝ}
    (hl : ∀ z : ℝ², z ≠ 0 → G p z z ≤ 0 → G p T z < 0 → 0 < l z) {φ : ℝ² → ℝ} (hφ : HasFDerivAt φ l p) (h0 : ∀ᶠ x in 𝓝 p, φ x < φ p → u x = 0) :
    ∀ᶠ x in 𝓝 p, u x = 0 := by
  obtain ⟨-, W, D, hW, hpW, hw⟩ := hu
  have hpO : p ∈ O := mem_of_mem_nhds hO
  have hG : ContinuousOn G O := fun x hx ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h1 : Continuous fun y ↦ C * ω |‖y - x‖| := (hω.continuous_abs.comp (continuous_id.sub continuous_const).norm).const_mul C
    have h2 : Tendsto (fun y ↦ C * ω |‖y - x‖|) (𝓝[O] x) (𝓝 0) := by
      have := (h1.tendsto x).mono_left (nhdsWithin_le_nhds (s := O))
      simpa [hω.zero] using this
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h2
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [abs_norm]; exact hGω y hy x hx
  obtain ⟨K, t, ht, hK⟩ := (contDiffAt_star_form (hL p hpO)).exists_lipschitzOnWith
  have htp : G ⁻¹' t ∈ 𝓝 p := (hG.continuousAt hO) ht
  set N := (W ∩ G ⁻¹' t) ∩ O with hN
  have hNp : N ∈ 𝓝 p := inter_mem (inter_mem (hW.mem_nhds hpW) htp) hO
  have hNO : N ⊆ O := inter_subset_right
  have hw' := hw.mono (show N ⊆ W from fun x hx ↦ hx.1.1)
  refine eventually_eq_zero_of_star_osgood hNp hw'.1 hw'.2 ((continuousOn_star hG hL).mono hNO)
    (fun x hx z ↦ star_star (hL x (hNO hx)) z) (fun ψ hψ ↦ ?_) hω hOs (C := K * C) (fun x hx y hy ↦ ?_) (l := l) (T := T) (fun σ hσ ↦ ?_) fun κ hκ ↦ ?_
  · refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)) (hw'.3 ψ hψ)
    by_cases hx : x ∈ N
    · exact (fluxForm_eq (hL x (hNO hx)) _ _).symm
    · simp only [hψ.fderiv_eq_zero hx, fluxForm_zero_right, zero_apply, mul_zero, sub_self]
  · have h1 := hK.dist_le_mul _ hx.1.2 _ hy.1.2
    rw [dist_eq_norm, dist_eq_norm] at h1
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (hGω x hx.2 y hy.2) K.2)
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
theorem weakWave_eventuallyEq_of_osgood (τ : TimeOrientation g) (hg : g.IsLocallyOsgood) (hu : (weakWaveEquation g R).IsSolution u)
    {V : Opens M} {v : V → ℝ} (hv : v ∈ (weakWaveEquation g R).Sol V) {p : M} (hp : p ∈ V) {φ : M → ℝ} (hφ : ContMDiffOn 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) φ V)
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
  obtain ⟨-, W, D, hW, hpW, h1⟩ := hv p hp e hea hps
  obtain ⟨-, W', D', hW', hpW', h2⟩ := weakWaveEquation_isSolution_iff.1 hu p e hea hps
  have hG := g.continuousOn_coordIn hem
  have hL : ∀ y ∈ e.target, IsLorentzForm (g.coordIn e y) := fun y hy ↦ g.isLorentzForm_coordIn hem hy
  -- the difference
  have hd : WeakWaveAt (g.coordIn e) .all (fun y ↦ (zeroExt V v ∘ e.symm) y - (u ∘ e.symm) y) (e p) := by
    have hsub : (W ∩ W') ∩ e.target ⊆ W := fun x hx ↦ hx.1.1
    have hsub' : (W ∩ W') ∩ e.target ⊆ W' := fun x hx ↦ hx.1.2
    refine ⟨trivial, _, _,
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
  obtain ⟨ω, hω, hOs, C, N, hN, hC⟩ := hg p
  rw [← he] at hN
  have key := hd.eventually_eq_zero_of_osgood (inter_mem hN (e.open_target.mem_nhds hpt)) (fun y hy ↦ hL y hy.2) hω hOs (C := C)
    (fun y hy z hz ↦ by rw [g.coordIn_chartAt p hy.2, g.coordIn_chartAt p hz.2]; exact hC y hy.1 z hz.1) hT (l := s • l) (φ := fun y ↦ s * (φ ∘ e.symm) y) (fun z hz0 hz1 hz2 ↦ ?_)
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

/-- **The continuous weak solutions are unique across the space-like curves**, if the modulus of continuity of the metric satisfies Osgood's condition. -/
theorem weakWaveEquation_uniqueAcross_of_osgood (τ : TimeOrientation g) (hg : g.IsLocallyOsgood) (hu : (weakWaveEquation g R).IsSolution u) :
    UniqueAcross τ.conePair.causal (weakWaveEquation g R) u :=
  ⟨fun _ _ hp _ hv _ hφ hinc hvu ↦ weakWave_eventuallyEq_of_osgood τ hg hu hv hp hφ hinc (s := 1) abs_one fun z hz ↦ hvu z (by simpa using hz),
    fun _ _ hp _ hv _ hφ hinc hvu ↦ weakWave_eventuallyEq_of_osgood τ hg hu hv hp hφ hinc (s := -1) (by simp) fun z hz ↦ hvu z (by simpa using hz)⟩

variable [IsManifold 𝓘(ℝ, ℝ²) ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]

/-- **In dimension `1 + 1` the closed light cones dominate `d * du = 0` among the continuous solutions with a weak derivative in `L¹_loc`, if near each point the modulus of continuity of the metric satisfies Osgood's
condition**; and in each smaller class `R`. By the past and by the future. -/
theorem coneCausality_dominates_of_osgood (τ : TimeOrientation g) (hg : g.IsLocallyOsgood) (R : GermClass) :
    τ.coneCausality.DominatesEquation (weakWaveEquation g R) := fun _ hu ↦
  (weakWaveEquation_uniqueAcross_of_osgood τ hg hu).dominates τ.conePair_isRegularCone

/-- **The same, if the metric has locally a modulus `C ω` with `liminf_{ε → 0} ω(ε) exp(T ω(ε)/ε) = 0` for some `T > 0`.** `ω` is not asked to be concave. -/
theorem coneCausality_dominates_of_expSmall (τ : TimeOrientation g) {ω : ℝ → ℝ} (hω : IsModulus ω) (hE : ExpSmall ω) (hg : g.HasLocalModulus ω) (R : GermClass) :
    τ.coneCausality.DominatesEquation (weakWaveEquation g R) :=
  coneCausality_dominates_of_osgood τ (hg.isLocallyOsgood_of_expSmall hω hE) R

/-- **For a log-Lipschitz metric the closed light cones dominate**, among the continuous solutions in `W^{1,1}_loc`. -/
theorem coneCausality_dominates_of_logLipschitz (τ : TimeOrientation g) (hg : g.HasLocalModulus logModulus) (R : GermClass) :
    τ.coneCausality.DominatesEquation (weakWaveEquation g R) :=
  coneCausality_dominates_of_expSmall τ isConcaveModulus_logModulus.isModulus expSmall_logModulus hg R

/-- **For a locally Lipschitz metric the closed light cones dominate**, among the continuous solutions in `W^{1,1}_loc`. -/
theorem coneCausality_dominates_of_isLocallyLipschitz [IsManifold 𝓘(ℝ, ℝ²) 2 M] (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz) (R : GermClass) :
    τ.coneCausality.DominatesEquation (weakWaveEquation g R) :=
  coneCausality_dominates_of_expSmall τ isConcaveModulus_id.isModulus expSmall_id (g.isLocallyLipschitz_iff_hasLocalModulus.1 hg) R

/-- **For a metric of modulus `s log(1/s) log log(1/s)`**, which the condition with an exponential does not reach, they dominate too. -/
theorem coneCausality_dominates_of_logLogModulus (τ : TimeOrientation g) (hg : g.HasLocalModulus logLogModulus) (R : GermClass) :
    τ.coneCausality.DominatesEquation (weakWaveEquation g R) :=
  coneCausality_dominates_of_osgood τ (hg.isLocallyOsgood isModulus_logLogModulus osgood_logLogModulus) R

end Surface

/-- On an open set `Ω` of `ℝ²`, for the metric of a function `G` with the modulus `C ω` near each point of `Ω`. For the equation read on `Ω`, see `weakWaveEquation_opens_iff`. -/
theorem coneCausality_dominates_of_osgood_opens {ω : ℝ → ℝ} (hω : IsModulus ω) (hO : Osgood ω) {Ω : Opens ℝ²} {G : ℝ² → ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ}
    {hL : ∀ x ∈ Ω, IsLorentzForm (G x)} {hG : ContinuousOn G Ω} (hGω : ∀ p ∈ Ω, ∃ C : ℝ, ∃ s ∈ 𝓝 p, ∀ y ∈ s, ∀ z ∈ s, ‖G y - G z‖ ≤ C * ω ‖y - z‖)
    (τ : TimeOrientation (Metric.ofFormOn Ω G hL hG)) (R : GermClass) : τ.coneCausality.DominatesEquation (weakWaveEquation (Metric.ofFormOn Ω G hL hG) R) := by
  haveI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  haveI : SigmaCompactSpace Ω := sigmaCompactSpace_of_locallyCompact_secondCountable
  refine coneCausality_dominates_of_osgood τ (fun x₀ ↦ ?_) R
  obtain ⟨h1, h2, h3, h4⟩ := atlas_opens (chart_mem_atlas ℝ² x₀)
  obtain ⟨C, s, hs, hC⟩ := hGω x₀ x₀.2
  have hco : ∀ y ∈ Ω, (Metric.ofFormOn Ω G hL hG).coord x₀ y = G y := fun y hy ↦ by
    refine (trivializationAt_form_opens_model x₀ _ _).trans ?_
    change G ((chartAt ℝ² x₀).symm y : Ω) = G y
    rw [h4 y hy]
  refine ⟨ω, hω, hO, C, s ∩ Ω, ?_, fun y hy z hz ↦ ?_⟩
  · rw [h2]; exact inter_mem hs (Ω.isOpen.mem_nhds x₀.2)
  · rw [hco y hy.2, hco z hz.2]; exact hC y hy.1 z hz.1

/-- **R13: on the plane, for a concave modulus `ω`, the light cones of every metric of modulus `C ω` dominate the weak wave equation iff `∫₀ ds/ω = ∞`.** -/
theorem osgood_iff_dominates {ω : ℝ → ℝ} (h : IsConcaveModulus ω) : Osgood ω ↔
    ∀ (g : Metric ℝ² ℝ²) (τ : TimeOrientation g), g.HasGlobalModulus ω → τ.coneCausality.DominatesEquation (weakWaveEquation g .all) := by
  refine ⟨fun hO g τ hg ↦ coneCausality_dominates_of_osgood τ (hg.hasLocalModulus.isLocallyOsgood h.isModulus hO) _, fun H ↦ ?_⟩
  by_contra hO
  obtain ⟨g, τ, u, hg, -, -, -, -, -, -, h0, -, hn, -⟩ := exists_wave_not_dominated h hO
  exact hn (H g τ hg _ h0).1

end RoughWaves

end Lorentz
