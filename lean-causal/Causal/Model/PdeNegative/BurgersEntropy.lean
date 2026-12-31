import Causal.Model.PdeNegative.Burgers
import Mathlib.Data.Real.Sign
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Burgers' equation: the bounded entropy solutions, in the sense of Kruzkov

Target `T-loc-pde-negative-examples` (`programme/roadmap.toml`), its item 3, for the entropy solutions; layer 3: a model. **No label is
marked**: there is no label.

* `EntropyOn f N`: on `N`, `f` is measurable and bounded modulo null sets, and `∫ |f - k| ∂ₜφ + sgn(f - k)(f²/2 - k²/2) ∂ₓφ ≥ 0` for every real `k` and
  every `φ ≥ 0` of class `C^∞` with a compact support in `N` (Kruzkov). `EntropyOn.congr_ae`: it does not see null sets.
* `entropyEquation`: near each point there is such an `N`. **`entropyEquation_isSolution_iff_global`**: on `ℝ²` this is the usual definition,
  with all the test functions of `ℝ²`; by a partition of unity (`kruzkov_nonneg_of_local`, for every set `W`).
* `DeterminedByPastAE C E μ u`: `Causality.DeterminedByPast` for classes modulo null sets.
* **`shock_isSolution_entropy`**: the shock `2a` for `x ≤ a t`, `0` for `x > a t` is a solution, for `a > 0` (`kruzkov_shock_nonneg`).
* **`rayCausality_not_determinedByPastAE_entropy`**: the vertical half-line, the characteristics of `u = 0`, does not determine `u = 0` by the past.
  **`not_determinedByPastAE_entropy_of_cone`**: nor does any closed cone field with `dt > 0` on its cone at one point.
* `slopePair_not_determinedByPast_burgers`: an instance, the cones `|dx| ≤ c dt`, for both classes of solutions.

## The integral

Fubini in `x` gives `∫_{x ≤ c + at} ∂ₓφ = I`, and in `t`, `∫_{x ≤ c + at} ∂ₜφ = -a I`, with `I = ∫ φ(t, c + a t) dt ≥ 0`. So the integral of Kruzkov is
`(Q - a A) I`, with the jumps `A` of `|v - k|` and `Q` of `sgn(v - k)(v²/2 - k²/2)`. This is `0` for `k` outside `]0, 2a[`, and `k (2a - k) I` inside.

## Hypothesis checklist

| the target | here |
|---|---|
| `u = 0` and `v = 2` for `x < t`, `0` for `x > t` are solutions | ✓ `entropyEquation_zero`, `shock_isSolution_entropy` with `a = 1`, `p = 0` |
| `u` is not determined by the past for the vertical half-line | ✓; ⚠ weakened to every closed cone field with `dt > 0` on one fibre |

## SCOPE (disclosed)

* A class of functions modulo null sets is not a map. The members of `entropyEquation` are maps, and a map equal almost everywhere to a solution is a
  solution. So `DeterminedByPast` would always fail, by a change at one point, and **the definition is restated**: in `DeterminedByPastAE`,
  « equal near `y` » is « equal almost everywhere in a neighbourhood of `y` » (`eventually_nhds_inf_ae_iff`), at `p` and at the points before `p`.
  `Burgers` has the statement with `DeterminedByPast` itself, for normalised maps.
* The solutions are locally bounded with no common bound. So the theorem on cone fields does not contradict the theorem of Kruzkov on the
  solutions with values in a fixed interval; the latter is not here.
* The future is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.PdeNegative

open Set TopologicalSpace Topology Filter Causality MeasureTheory Manifold
open scoped ContDiff

/-! ### Solutions modulo null sets -/

section Classes

universe u v

variable {M : Type u} {B : Type v} [TopologicalSpace M] [MeasurableSpace M]

/-- **`u` is determined by the past modulo null sets** for the measure `μ`: `Causality.DeterminedByPast` for the classes of maps modulo the
null sets of `μ`. « Equal near `y` » is read « equal almost everywhere in a neighbourhood of `y` », at the points before `p` and at `p`. -/
def DeterminedByPastAE (C : Causality M) (E : Equation M B) (μ : Measure M) (u : M → B) : Prop :=
  ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ v ∈ E.Sol U,
    (∀ y, C.le U y p → y ≠ p → ∀ᶠ z in 𝓝 y ⊓ ae μ, ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z) →
      ∀ᶠ z in 𝓝 p ⊓ ae μ, ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z

/-- « Near `y`, almost everywhere »: for almost every point of a neighbourhood of `y`. -/
theorem eventually_nhds_inf_ae_iff {μ : Measure M} {y : M} {P : M → Prop} :
    (∀ᶠ z in 𝓝 y ⊓ ae μ, P z) ↔ ∃ N ∈ 𝓝 y, ∀ᵐ z ∂μ, z ∈ N → P z := by
  rw [Filter.eventually_inf]
  exact ⟨fun ⟨s, hs, t, ht, h⟩ => ⟨s, hs, by filter_upwards [ht] with z hz hzs using h z ⟨hzs, hz⟩⟩,
    fun ⟨N, hN, h⟩ => ⟨N, hN, _, h, fun z hz => hz.2 hz.1⟩⟩

variable {C : Causality M} {E : Equation M B} {u : M → B} {μ : Measure M}

/-- A criterion, as `not_determinedByPast_of_nhds`. -/
theorem not_determinedByPastAE_of_nhds {v : M → B} (hv : E.IsSolution v) {p : M} (N : Opens M) (hpN : p ∈ N)
    (h : ∀ y, C.le N y p → y ≠ p → v =ᶠ[𝓝 y ⊓ ae μ] u) (hp : ¬ v =ᶠ[𝓝 p ⊓ ae μ] u) : ¬ DeterminedByPastAE C E μ u := fun hu => by
  obtain ⟨U, hpU, hUN, hU⟩ := hu p N (N.isOpen.mem_nhds hpN)
  refine hp ?_
  have h1 := hU (fun x : U => v x) (hv.restrict U) fun y hy hne =>
    (h y (C.le_mono hUN hy) hne).mono fun z hz _ => hz
  filter_upwards [h1, mem_inf_of_left (U.isOpen.mem_nhds hpU)] with z hz hzU using hz hzU

end Classes

/-! ### The inequality of Kruzkov -/

section Kruzkov

/-- The integrand of the inequality of Kruzkov, with the constant `k` and the test function `φ`: `|f - k| ∂ₜφ + sgn(f - k)(f²/2 - k²/2) ∂ₓφ`. -/
noncomputable def kruzkov (f : ℝ × ℝ → ℝ) (k : ℝ) (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  |f z - k| * fderiv ℝ φ z (1, 0) + Real.sign (f z - k) * (f z ^ 2 / 2 - k ^ 2 / 2) * fderiv ℝ φ z (0, 1)

/-- **`f` is a bounded entropy solution of Burgers' equation on `N`**: it is measurable and bounded on `N`, modulo null sets, and
`∫ |f - k| ∂ₜφ + sgn(f - k)(f²/2 - k²/2) ∂ₓφ ≥ 0` for every real `k` and every `φ ≥ 0` of class `C^∞` with a compact support in `N`. -/
def EntropyOn (f : ℝ × ℝ → ℝ) (N : Set (ℝ × ℝ)) : Prop :=
  AEStronglyMeasurable f (volume.restrict N) ∧ (∃ K : ℝ, ∀ᵐ z ∂volume.restrict N, |f z| ≤ K) ∧
    ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ N → (∀ z, 0 ≤ φ z) → 0 ≤ ∫ z, kruzkov f k φ z

variable {f g : ℝ × ℝ → ℝ} {k : ℝ} {φ : ℝ × ℝ → ℝ} {N N' : Set (ℝ × ℝ)}

theorem kruzkov_eq_zero {z : ℝ × ℝ} (hz : z ∉ tsupport φ) : kruzkov f k φ z = 0 := by
  have : fderiv ℝ φ z = 0 := by
    by_contra h
    exact hz (support_fderiv_subset ℝ h)
  simp [kruzkov, this]

theorem EntropyOn.mono (h : EntropyOn f N) (hN : N' ⊆ N) : EntropyOn f N' :=
  ⟨h.1.mono_measure (Measure.restrict_mono hN le_rfl), h.2.1.imp fun _ hK => ae_restrict_of_ae_restrict_of_subset hN hK,
    fun k φ h1 h2 h3 h4 => h.2.2 k φ h1 h2 (h3.trans hN) h4⟩

/-- It is a condition on the class of `f` modulo null sets. -/
theorem EntropyOn.congr_ae (h : EntropyOn f N) (hN : MeasurableSet N) (hfg : ∀ᵐ z, z ∈ N → f z = g z) : EntropyOn g N := by
  have h1 : f =ᵐ[volume.restrict N] g := (ae_restrict_iff' hN).2 hfg
  refine ⟨h.1.congr h1, ?_, fun k φ hφ hc hs h0 => ?_⟩
  · obtain ⟨K, hK⟩ := h.2.1
    exact ⟨K, by filter_upwards [hK, h1] with z hz hz'; rwa [← hz']⟩
  · refine (h.2.2 k φ hφ hc hs h0).trans_eq (integral_congr_ae ?_)
    filter_upwards [hfg] with z hz
    by_cases hzs : z ∈ tsupport φ
    · simp only [kruzkov, hz (hs hzs)]
    · rw [kruzkov_eq_zero hzs, kruzkov_eq_zero hzs]

/-- **Burgers' equation, for the bounded entropy solutions**: near each point, `f` is one. -/
noncomputable def entropyEquation : Equation (ℝ × ℝ) ℝ :=
  localEquation (fun f z => ∃ N ∈ 𝓝 z, EntropyOn f N) fun f g z h ⟨N, hN, hf⟩ => by
    obtain ⟨O, hO, hOo, hzO⟩ := mem_nhds_iff.1 (inter_mem hN h)
    exact ⟨O, hOo.mem_nhds hzO, (hf.mono fun y hy => (hO hy).1).congr_ae hOo.measurableSet (Eventually.of_forall fun y hy => (hO hy).2)⟩

theorem entropyEquation_isSolution_iff : entropyEquation.IsSolution f ↔ ∀ z, ∃ N ∈ 𝓝 z, EntropyOn f N := localEquation_isSolution_iff

end Kruzkov

/-! ### Two integrals -/

section Integrals

variable {φ : ℝ × ℝ → ℝ}

theorem integrable_fderiv_apply (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (w : ℝ × ℝ) : Integrable fun z => fderiv ℝ φ z w :=
  ((h.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    ((hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℝ => L w) rfl)

theorem hasDerivAt_snd (h : ContDiff ℝ 1 φ) (t x : ℝ) : HasDerivAt (fun x => φ (t, x)) (fderiv ℝ φ (t, x) (0, 1)) x :=
  HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (t, y)) x (h.differentiable (by simp) (t, x)).hasFDerivAt
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id x))

theorem hasDerivAt_fst (h : ContDiff ℝ 1 φ) (t x : ℝ) : HasDerivAt (fun t => φ (t, x)) (fderiv ℝ φ (t, x) (1, 0)) t :=
  HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t (h.differentiable (by simp) (t, x)).hasFDerivAt
    ((hasDerivAt_id t).prodMk (hasDerivAt_const _ _))

theorem hasCompactSupport_snd (hc : HasCompactSupport φ) (t : ℝ) : HasCompactSupport fun x => φ (t, x) :=
  hc.comp_isClosedEmbedding (.of_continuous_injective_isClosedMap (by fun_prop) (Prod.mk_right_injective t) (isClosedMap_prodMk_left t))

theorem hasCompactSupport_fst (hc : HasCompactSupport φ) (x : ℝ) : HasCompactSupport fun t => φ (t, x) :=
  hc.comp_isClosedEmbedding (.of_continuous_injective_isClosedMap (by fun_prop) (Prod.mk_left_injective x) (isClosedMap_prodMk_right x))

theorem integral_linear {F G : ℝ × ℝ → ℝ} (hF : Integrable F) (hG : Integrable G) (α β : ℝ) :
    Integrable (fun z => α * F z + β * G z) ∧ ∫ z, (α * F z + β * G z) = α * (∫ z, F z) + β * ∫ z, G z :=
  ⟨(hF.const_mul α).add (hG.const_mul β), by
    rw [integral_add (hF.const_mul α) (hG.const_mul β), integral_const_mul, integral_const_mul]⟩

/-- The derivative of a function of class `C¹` with compact support has the integral `0`. -/
theorem integral_deriv_eq_zero {g g' : ℝ → ℝ} (h : ContDiff ℝ 1 g) (hg : ∀ x, HasDerivAt g (g' x) x) (hc : HasCompactSupport g) :
    ∫ x, g' x = 0 := by
  have e : g' = deriv g := funext fun x => (hg x).deriv.symm
  have hi : Integrable (deriv g) := (h.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv
  rw [e, ← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn (b := 0), hc.integral_Iic_deriv_eq h, hc.integral_Ioi_deriv_eq h]
  ring

theorem integral_snd_eq_zero (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : ∫ z, fderiv ℝ φ z (0, 1) = 0 := by
  rw [Measure.volume_eq_prod, integral_prod _ (integrable_fderiv_apply h hc _)]
  simp [integral_deriv_eq_zero (h.comp (contDiff_const.prodMk contDiff_id)) (hasDerivAt_snd h _) (hasCompactSupport_snd hc _)]

theorem integral_fst_eq_zero (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) : ∫ z, fderiv ℝ φ z (1, 0) = 0 := by
  rw [Measure.volume_eq_prod, integral_prod_symm _ (integrable_fderiv_apply h hc _)]
  simp [integral_deriv_eq_zero (h.comp (contDiff_id.prodMk contDiff_const)) (fun t => hasDerivAt_fst h t _) (hasCompactSupport_fst hc _)]

variable {a c : ℝ}

/-- The half-plane `x ≤ c + a t`. -/
def leftOf (a c : ℝ) : Set (ℝ × ℝ) := {z | z.2 ≤ c + a * z.1}

theorem measurableSet_leftOf : MeasurableSet (leftOf a c) := (_root_.isClosed_le (by fun_prop) (by fun_prop)).measurableSet

/-- The integral of `∂ₓφ` on `x ≤ c + a t` is the integral of `φ` along the line. -/
theorem integral_snd_leftOf (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ z, (leftOf a c).indicator (fun z => fderiv ℝ φ z (0, 1)) z = ∫ t, φ (t, c + a * t) := by
  rw [Measure.volume_eq_prod, integral_prod _ ((integrable_fderiv_apply h hc _).indicator measurableSet_leftOf)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have e : (fun x => (leftOf a c).indicator (fun z => fderiv ℝ φ z (0, 1)) (t, x)) = (Iic (c + a * t)).indicator (deriv fun x => φ (t, x)) := by
    funext x
    simp only [indicator, leftOf, mem_setOf_eq, mem_Iic, (hasDerivAt_snd h t x).deriv]
  simp only [e]
  rw [integral_indicator measurableSet_Iic]
  exact (hasCompactSupport_snd hc t).integral_Iic_deriv_eq (h.comp (contDiff_const.prodMk contDiff_id)) _

/-- The integral of `∂ₜφ` on `x ≤ c + a t` is `-a` times the integral of `φ` along the line, for `a > 0`. -/
theorem integral_fst_leftOf (ha : 0 < a) (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ z, (leftOf a c).indicator (fun z => fderiv ℝ φ z (1, 0)) z = -(a * ∫ t, φ (t, c + a * t)) := by
  have hi := (integrable_fderiv_apply h hc (1, 0)).indicator (measurableSet_leftOf (a := a) (c := c))
  rw [Measure.volume_eq_prod, integral_prod_symm _ hi]
  have e : ∀ x, ∫ t, (leftOf a c).indicator (fun z => fderiv ℝ φ z (1, 0)) (t, x) = -φ (a⁻¹ * (x - c), x) := fun x => by
    have e1 : (fun t => (leftOf a c).indicator (fun z => fderiv ℝ φ z (1, 0)) (t, x)) =
        (Ici (a⁻¹ * (x - c))).indicator (deriv fun t => φ (t, x)) := by
      funext t
      have : x ≤ c + a * t ↔ a⁻¹ * (x - c) ≤ t := by
        rw [inv_mul_le_iff₀ ha]; constructor <;> intro h <;> linarith
      simp only [indicator, leftOf, mem_setOf_eq, mem_Ici, (hasDerivAt_fst h t x).deriv, this]
    rw [e1, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    exact (hasCompactSupport_fst hc x).integral_Ioi_deriv_eq (h.comp (contDiff_id.prodMk contDiff_const)) _
  simp only [e, integral_neg]
  have h2 := Measure.integral_comp_mul_left (fun s => φ (a⁻¹ * s, c + s)) a
  have h3 : ∫ s, φ (a⁻¹ * s, c + s) = ∫ x, φ (a⁻¹ * (x - c), x) := by
    rw [← integral_sub_right_eq_self (fun s => φ (a⁻¹ * s, c + s)) c]
    simp
  rw [h3, abs_of_pos (inv_pos.2 ha), smul_eq_mul] at h2
  have h4 : (fun t => φ (a⁻¹ * (a * t), c + a * t)) = fun t => φ (t, c + a * t) := by
    funext t; rw [inv_mul_cancel_left₀ ha.ne']
  rw [h4] at h2
  rw [h2, mul_inv_cancel_left₀ ha.ne']

end Integrals

/-! ### The definition by small open sets is the usual one -/

section Local

variable {f : ℝ × ℝ → ℝ} {k : ℝ} {φ : ℝ × ℝ → ℝ} {N : Set (ℝ × ℝ)}

theorem abs_sign_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

theorem measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

/-- The integrand is integrable. -/
theorem EntropyOn.integrable (h : EntropyOn f N) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ N) (k : ℝ) :
    Integrable (kruzkov f k φ) := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := N) fun z hz => by
    by_contra hzN
    exact hz (kruzkov_eq_zero fun h1 => hzN (hs h1))]
  obtain ⟨hm, ⟨K, hK⟩, -⟩ := h
  have m1 : AEStronglyMeasurable (fun z => |f z - k|) (volume.restrict N) := (hm.sub aestronglyMeasurable_const).norm
  have m2 : AEStronglyMeasurable (fun z => Real.sign (f z - k) * (f z ^ 2 / 2 - k ^ 2 / 2)) (volume.restrict N) := by
    have h1 : Measurable fun x : ℝ => Real.sign (x - k) * (x ^ 2 / 2 - k ^ 2 / 2) :=
      (measurable_sign.comp (measurable_id.sub_const k)).mul (by fun_prop)
    exact (h1.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  refine Integrable.add ((integrable_fderiv_apply hφ hc (1, 0)).restrict.bdd_mul (c := K + |k|) m1 ?_)
    ((integrable_fderiv_apply hφ hc (0, 1)).restrict.bdd_mul (c := K ^ 2 / 2 + k ^ 2 / 2) m2 ?_)
  · filter_upwards [hK] with z hz
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by linarith)
  · filter_upwards [hK] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : f z ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have h2 : |f z ^ 2 / 2 - k ^ 2 / 2| ≤ K ^ 2 / 2 + k ^ 2 / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f z), sq_nonneg k]
    calc _ ≤ 1 * |f z ^ 2 / 2 - k ^ 2 / 2| := mul_le_mul_of_nonneg_right (abs_sign_le _) (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h2

theorem kruzkov_sum {ι : Type*} (T : Finset ι) (ψ : ι → ℝ × ℝ → ℝ) (hψ : ∀ i, Differentiable ℝ (ψ i)) :
    kruzkov f k (fun z => ∑ i ∈ T, ψ i z) = fun z => ∑ i ∈ T, kruzkov f k (ψ i) z := by
  funext z
  simp only [kruzkov, fderiv_fun_sum fun i _ => hψ i z, _root_.sum_apply, Finset.mul_sum, Finset.sum_add_distrib]

/-- **The inequality of Kruzkov near each point of `W` gives it for every test function with support in `W`**: a partition of unity. -/
theorem kruzkov_nonneg_of_local {W : Set (ℝ × ℝ)} (h : ∀ z ∈ W, ∃ N ∈ 𝓝 z, EntropyOn f N) (k : ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ W) (h0 : ∀ z, 0 ≤ φ z) : 0 ≤ ∫ z, kruzkov f k φ z := by
  choose! N hN hE using h
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × ℝ) (isClosed_tsupport φ)
    (fun z : tsupport φ => interior (N z)) (fun _ => isOpen_interior)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.2 (hN z (hs hz))⟩
  have hfin := ρ.locallyFinite.finite_nonempty_inter_compact hc
  set T := hfin.toFinset with hT
  have hρs : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => (ρ i).contMDiff.contDiff
  have hψ : ∀ i, ContDiff ℝ ∞ fun z => ρ i z * φ z := fun i => (hρs i).mul hφ
  have hψc : ∀ i, HasCompactSupport fun z => ρ i z * φ z := fun i => hc.mul_left
  have hψs : ∀ i, tsupport (fun z => ρ i z * φ z) ⊆ N i := fun i =>
    (tsupport_mul_subset_left.trans (hρ i)).trans interior_subset
  have e : φ = fun z => ∑ i ∈ T, ρ i z * φ z := by
    funext z
    by_cases hz : z ∈ tsupport φ
    · rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset, ρ.sum_eq_one hz, one_mul]
      intro i hi
      exact hfin.mem_toFinset.2 ⟨z, hi, hz⟩
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [this]
  rw [e, kruzkov_sum T _ fun i => (hψ i).differentiable (by simp),
    integral_finsetSum T fun i _ => (hE i (hs i.2)).integrable ((hψ i).of_le (by simp)) (hψc i) (hψs i) k]
  exact Finset.sum_nonneg fun i _ => (hE i (hs i.2)).2.2 k _ (hψ i) (hψc i) (hψs i) fun z => mul_nonneg (ρ.nonneg i z) (h0 z)

/-- **The solutions on `ℝ²` are the locally bounded measurable functions, modulo null sets, which satisfy the inequality of Kruzkov** for
every real `k` and every test function `φ ≥ 0` of class `C^∞` with compact support. -/
theorem entropyEquation_isSolution_iff_global : entropyEquation.IsSolution f ↔ AEStronglyMeasurable f volume ∧
    (∀ z, ∃ N ∈ 𝓝 z, ∃ K : ℝ, ∀ᵐ y ∂volume.restrict N, |f y| ≤ K) ∧
    ∀ (k : ℝ) (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ z, 0 ≤ φ z) → 0 ≤ ∫ z, kruzkov f k φ z := by
  rw [entropyEquation_isSolution_iff]
  constructor
  · intro h
    refine ⟨?_, fun z => (h z).imp fun N hN => ⟨hN.1, hN.2.2.1⟩, fun k φ h1 h2 h3 =>
      kruzkov_nonneg_of_local (W := univ) (fun z _ => h z) k h1 h2 (subset_univ _) h3⟩
    choose N hN hE using h
    obtain ⟨s, hs, hU⟩ := TopologicalSpace.countable_cover_nhds hN
    have : Countable s := hs.to_subtype
    have h1 : AEStronglyMeasurable f (volume.restrict (⋃ i : s, N i)) := aestronglyMeasurable_iUnion_iff.2 fun i => (hE i).1
    rwa [iUnion_coe_set, hU, Measure.restrict_univ] at h1
  · rintro ⟨h1, h2, h3⟩ z
    obtain ⟨N, hN, hK⟩ := h2 z
    exact ⟨N, hN, h1.restrict, hK, fun k φ h4 h5 _ h6 => h3 k φ h4 h5 h6⟩

end Local

/-! ### The shock is an entropy solution -/

section Shock

variable {a : ℝ} {p : ℝ × ℝ}

theorem shock_eq_indicator (z : ℝ × ℝ) : shock a p z = (leftOf a (p.2 - a * p.1)).indicator (fun _ => 2 * a) z := by
  have : z.2 - p.2 ≤ a * (z.1 - p.1) ↔ z.2 ≤ p.2 - a * p.1 + a * z.1 := by constructor <;> intro h <;> linarith
  simp only [shock, indicator, leftOf, mem_setOf_eq, this]

/-- **The inequality of Kruzkov for the shock**, for every `φ ≥ 0` of class `C¹` with compact support: the integral is `0` if `k` is not
between `0` and `2a`, and `k (2a - k) ∫ φ(t, x(p) + a (t - t(p))) dt` if it is. -/
theorem kruzkov_shock_nonneg (ha : 0 < a) (k : ℝ) {φ : ℝ × ℝ → ℝ} (h : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (h0 : ∀ z, 0 ≤ φ z) :
    0 ≤ ∫ z, kruzkov (shock a p) k φ z := by
  set c := p.2 - a * p.1 with hcdef
  set A := |2 * a - k| - |0 - k| with hA
  set Q := Real.sign (2 * a - k) * ((2 * a) ^ 2 / 2 - k ^ 2 / 2) - Real.sign (0 - k) * (0 ^ 2 / 2 - k ^ 2 / 2) with hQ
  have e : kruzkov (shock a p) k φ = fun z => (|0 - k| * fderiv ℝ φ z (1, 0) + Real.sign (0 - k) * (0 ^ 2 / 2 - k ^ 2 / 2) * fderiv ℝ φ z (0, 1)) +
      (A * (leftOf a c).indicator (fun z => fderiv ℝ φ z (1, 0)) z + Q * (leftOf a c).indicator (fun z => fderiv ℝ φ z (0, 1)) z) := by
    funext z
    simp only [kruzkov, shock_eq_indicator]
    by_cases hz : z ∈ leftOf a c
    · simp only [← hcdef, indicator_of_mem hz, hA, hQ]; ring
    · simp only [← hcdef, indicator_of_notMem hz]; ring
  have i1 := integrable_fderiv_apply h hc (1, 0)
  have i2 := integrable_fderiv_apply h hc (0, 1)
  have j1 := i1.indicator (measurableSet_leftOf (a := a) (c := c))
  have j2 := i2.indicator (measurableSet_leftOf (a := a) (c := c))
  obtain ⟨m1, n1⟩ := integral_linear i1 i2 |0 - k| (Real.sign (0 - k) * (0 ^ 2 / 2 - k ^ 2 / 2))
  obtain ⟨m2, n2⟩ := integral_linear j1 j2 A Q
  have h5 := integral_add m1 m2
  rw [n1, n2, integral_fst_eq_zero h hc, integral_snd_eq_zero h hc, integral_fst_leftOf ha h hc, integral_snd_leftOf h hc] at h5
  rw [e]
  refine le_of_le_of_eq ?_ h5.symm
  have hI : 0 ≤ ∫ t, φ (t, c + a * t) := integral_nonneg fun t => h0 _
  have hAQ : 0 ≤ Q - a * A := by
    rcases le_or_gt k 0 with hk | hk
    · rcases hk.eq_or_lt with rfl | hk
      · rw [hQ, hA]
        simp only [sub_zero, Real.sign_zero, Real.sign_of_pos (by linarith : 0 < 2 * a), abs_of_pos (by linarith : 0 < 2 * a), abs_zero]
        nlinarith
      · rw [hQ, hA, Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]
        nlinarith
    · rcases lt_trichotomy k (2 * a) with hk' | rfl | hk'
      · rw [hQ, hA, Real.sign_of_pos (by linarith), Real.sign_of_neg (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith)]
        nlinarith [mul_pos hk (sub_pos.2 hk')]
      · rw [hQ, hA, Real.sign_of_neg (show 0 - 2 * a < 0 by linarith), abs_of_neg (show 0 - 2 * a < 0 by linarith)]
        simp only [sub_self, abs_zero]
        nlinarith
      · rw [hQ, hA, Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
        nlinarith
  nlinarith [mul_nonneg hAQ hI]

theorem shock_entropyOn (ha : 0 < a) (N : Set (ℝ × ℝ)) : EntropyOn (shock a p) N := by
  have hm : Measurable (shock a p) := by
    rw [show shock a p = _ from funext shock_eq_indicator]
    exact measurable_const.indicator measurableSet_leftOf
  refine ⟨hm.aestronglyMeasurable, ⟨2 * a, Eventually.of_forall fun z => ?_⟩, fun k φ h1 h2 _ h4 =>
    kruzkov_shock_nonneg ha k (h1.of_le (by simp)) h2 h4⟩
  unfold shock
  split_ifs
  · rw [abs_of_pos (by linarith)]
  · rw [abs_zero]; linarith

/-- **The shock of speed `a > 0` is a bounded entropy solution.** -/
theorem shock_isSolution_entropy (ha : 0 < a) : entropyEquation.IsSolution (shock a p) :=
  entropyEquation_isSolution_iff.2 fun _ => ⟨univ, univ_mem, shock_entropyOn ha _⟩

/-- `u = 0` is one, everywhere. -/
theorem entropyEquation_zero : entropyEquation.IsSolution fun _ => 0 :=
  entropyEquation_isSolution_iff.2 fun _ => ⟨univ, univ_mem, aestronglyMeasurable_const, ⟨0, by simp⟩, fun k φ h1 h2 _ _ => by
    have h1' : ContDiff ℝ 1 φ := h1.of_le (by simp)
    have i1 := integrable_fderiv_apply h1' h2 (1, 0)
    have i2 := integrable_fderiv_apply h1' h2 (0, 1)
    refine (?_ : (0 : ℝ) = _).le
    simp only [kruzkov]
    rw [(integral_linear i1 i2 _ _).2, integral_fst_eq_zero h1' h2, integral_snd_eq_zero h1' h2]
    simp⟩

/-- The shock is `2a` on a set of positive measure near `p`. -/
theorem shock_not_eventuallyEq (ha : 0 < a) : ¬ shock a p =ᶠ[𝓝 p ⊓ ae volume] fun _ => 0 := fun h => by
  obtain ⟨N, hN, h1⟩ := eventually_nhds_inf_ae_iff.1 h
  obtain ⟨O, hON, hO, hpO⟩ := mem_nhds_iff.1 hN
  have h2 : IsOpen {z : ℝ × ℝ | z.2 - p.2 < a * (z.1 - p.1)} := isOpen_lt (by fun_prop) (by fun_prop)
  have h3 : (O ∩ {z : ℝ × ℝ | z.2 - p.2 < a * (z.1 - p.1)}).Nonempty := by
    have h4 : Tendsto (fun s : ℝ => p + (s, 0)) (𝓝[>] 0) (𝓝 p) := by
      have : Tendsto (fun s : ℝ => p + (s, 0)) (𝓝 0) (𝓝 (p + ((0 : ℝ), (0 : ℝ)))) :=
        (by fun_prop : Continuous fun s : ℝ => p + ((s, 0) : ℝ × ℝ)).tendsto 0
      rw [show p + ((0 : ℝ), (0 : ℝ)) = p from add_zero p] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((h4.eventually (hO.mem_nhds hpO)).and self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    exact ⟨_, hs, by simpa using mul_pos ha hs0⟩
  refine ((hO.inter h2).measure_pos volume h3).ne' (measure_mono_null ?_ (mem_ae_iff.1 h1))
  intro z hz h5
  have h6 : shock a p z = 0 := h5 (hON hz.1)
  have h7 : shock a p z = 2 * a := if_pos (le_of_lt hz.2)
  linarith

/-- **`u = 0` is not determined by the past among the bounded entropy solutions, modulo null sets**, for a causality whose past of `p` in one
open set `N` is on the right of the line of speed `a > 0` which ends at `p`. -/
theorem not_determinedByPastAE_entropy (ha : 0 < a) {C : Causality (ℝ × ℝ)} (N : Opens (ℝ × ℝ)) (hpN : p ∈ N)
    (hC : ∀ y, C.le N y p → y ≠ p → a * (y.1 - p.1) < y.2 - p.2) : ¬ DeterminedByPastAE C entropyEquation volume fun _ => 0 :=
  not_determinedByPastAE_of_nhds (shock_isSolution_entropy ha) N hpN
    (fun y hy hne => mem_inf_of_left (shock_eventuallyEq_right (hC y hy hne))) (shock_not_eventuallyEq ha)

/-- **The characteristics of `u = 0` do not determine it by the past among the bounded entropy solutions.** -/
theorem rayCausality_not_determinedByPastAE_entropy :
    ¬ DeterminedByPastAE (rayCausality (1, 0) (one_zero_ne_zero ℝ)) entropyEquation volume fun _ => 0 :=
  not_determinedByPastAE_entropy (p := 0) one_pos ⊤ trivial fun _ => ray_past_right

/-- **No closed cone field along which the time increases at one point determines `u = 0` by the past among the bounded entropy solutions.** -/
theorem not_determinedByPastAE_entropy_of_cone (P : ConePair (ℝ × ℝ) (ℝ × ℝ)) (hP : ∀ v : ℝ × ℝ, v ∈ coneAt P.causal.carrier p → 0 < v.1) :
    ¬ DeterminedByPastAE P.causality entropyEquation volume fun _ => 0 := by
  obtain ⟨a, ha, N, hpN, h⟩ := exists_past_right P hP
  exact not_determinedByPastAE_entropy ha N hpN h

/-- **An instance**: the cones `|dx| ≤ c dt`, whatever the speed `c > 0`, do not determine `u = 0` by the past, with shocks or among the bounded
entropy solutions. -/
theorem slopePair_not_determinedByPast_burgers {c : ℝ} (hc : 0 < c) :
    (¬ (slopePair ℝ c c hc le_rfl).causality.DeterminedByPast shockEquation fun _ => 0) ∧
      ¬ DeterminedByPastAE (slopePair ℝ c c hc le_rfl).causality entropyEquation volume fun _ => 0 :=
  ⟨not_determinedByPast_shock_of_cone (p := 0) (slopePair ℝ c c hc le_rfl)
      fun v (hv : v ∈ slopeClosed ℝ c) => fst_pos_of_slopeClosed hc hv,
    not_determinedByPastAE_entropy_of_cone (p := 0) (slopePair ℝ c c hc le_rfl)
      fun v (hv : v ∈ slopeClosed ℝ c) => fst_pos_of_slopeClosed hc hv⟩

end Shock

end Causal.PdeNegative
