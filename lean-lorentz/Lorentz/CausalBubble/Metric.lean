import Lorentz.LipschitzPushUp
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# The Hölder metric of Chruściel and Grant, Example 1.11

Programme target `T-loc-c0-causal-bubble`. Source: Chruściel–Grant 1110.0400, (1.19):

> let `λ > 0` and consider the metric `g = -(du + (1 - |u|^λ) dx)² + dx²`
> `= -du² - 2 (1 - |u|^λ) du dx + |u|^λ (2 - |u|^λ) dx²`. We have `det g = -1`.

The plane is `ℝ × ℝ` with the point `p = (u, x)`: `p.1 = u`, `p.2 = x`. The exponent is `a`.

* `holderField a p`: the form, second printed line; `holderField_apply`: the first printed line;
  `holderField_det`.
* `holderMetric`, `holderTime`: the metric of the package for `a > 0`, time-oriented by `∂_u`
  (which is timelike everywhere, `g(∂_u, ∂_u) = -1`).
* `Metric.IsLocallyHolder`; `holderMetric_isLocallyHolder`: exponent `a` for `0 < a ≤ 1`;
  `holderMetric_not_isLocallyHolder`: no exponent `r > a`; so not locally Lipschitz for `a < 1`
  (`holderMetric_not_isLocallyLipschitz`); locally Lipschitz for `1 ≤ a`
  (`holderMetric_isLocallyLipschitz`); smooth off the axis `u = 0`
  (`holderMetric_restrict_isCkMetric`).
* `isFutureCausal_iff`, `isFutureTimelike_iff`: the future cone is `|x'| ≤ u' + (1 - |u|^a) x'`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

section Holder

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- The coordinates of the metric in the preferred charts are **Hölder of exponent `r`** near the
centre of each. For `r = 1` this is `Metric.IsLocallyLipschitz`. On a general manifold it may depend on
the charts; on a vector space the only preferred chart is the identity. -/
def Metric.IsLocallyHolder (g : Metric E M) (r : ℝ≥0) : Prop :=
  ∀ x₀ : M, ∃ K, ∃ s ∈ 𝓝 (chartAt E x₀ x₀), HolderOnWith K r (g.coord x₀) s

theorem Metric.isLocallyHolder_one_iff [IsManifold 𝓘(ℝ, E) 2 M] (g : Metric E M) :
    g.IsLocallyHolder 1 ↔ g.IsLocallyLipschitz := by
  simp only [Metric.IsLocallyHolder, Metric.IsLocallyLipschitz, holderOnWith_one]

/-- On a vector space, the coordinates are the values of the form. -/
theorem Metric.isLocallyHolder_iff_form (g : Metric E E) (r : ℝ≥0) :
    g.IsLocallyHolder r ↔ ∀ x : E, ∃ K, ∃ s ∈ 𝓝 x, HolderOnWith K r g.form s := by
  refine forall_congr' fun x₀ ↦ exists_congr fun K ↦ ?_
  rw [show g.coord x₀ = g.form from funext (g.coord_model x₀)]
  rfl

end Holder

namespace CausalBubble

open ContinuousLinearMap in
/-- The form `-du² - 2 (1 - f) du dx + f (2 - f) dx²` of the plane `(u, x)`. -/
def bubbleForm (f : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (-1 : ℝ) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (fst ℝ ℝ ℝ) +
    (-(1 - f)) • ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (snd ℝ ℝ ℝ) +
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (fst ℝ ℝ ℝ)) +
    (f * (2 - f)) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (snd ℝ ℝ ℝ)

theorem bubbleForm_apply' (f : ℝ) (v w : ℝ × ℝ) :
    bubbleForm f v w = -(v.1 * w.1) - (1 - f) * (v.1 * w.2 + v.2 * w.1) + f * (2 - f) * (v.2 * w.2) := by
  simp [bubbleForm]; ring

/-- It is `-(du + (1 - f) dx)² + dx²`. -/
theorem bubbleForm_apply (f : ℝ) (v w : ℝ × ℝ) :
    bubbleForm f v w = -((v.1 + (1 - f) * v.2) * (w.1 + (1 - f) * w.2)) + v.2 * w.2 := by
  rw [bubbleForm_apply']; ring

theorem isLorentzForm_bubbleForm (f : ℝ) : IsLorentzForm (bubbleForm f) := by
  refine ⟨fun v w ↦ by simp only [bubbleForm_apply]; ring, (1, 0), by simp [bubbleForm_apply], ?_⟩
  rintro ⟨u, x⟩ h h0
  have h1 : u + (1 - f) * x = 0 := by
    simp only [bubbleForm_apply] at h; linarith
  have hx : x ≠ 0 := fun h2 ↦ h0 (by subst h2; simpa using h1)
  have := mul_self_pos.2 hx
  simp only [bubbleForm_apply, h1]
  linarith

theorem contDiff_bubbleForm : ContDiff ℝ ∞ bubbleForm := by
  unfold bubbleForm
  fun_prop

/-- **The metric field of Chruściel and Grant, (1.19)**, `-(du + (1 - |u|^a) dx)² + dx²`. -/
def holderField (a : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := bubbleForm (|p.1| ^ a)

/-- First printed line of (1.19). -/
theorem holderField_apply (a : ℝ) (p v w : ℝ × ℝ) : holderField a p v w =
    -((v.1 + (1 - |p.1| ^ a) * v.2) * (w.1 + (1 - |p.1| ^ a) * w.2)) + v.2 * w.2 :=
  bubbleForm_apply _ v w

/-- « We have `det g_{μν} = -1` ». -/
theorem holderField_det (a : ℝ) (p : ℝ × ℝ) :
    Matrix.det !![holderField a p (1, 0) (1, 0), holderField a p (1, 0) (0, 1);
      holderField a p (0, 1) (1, 0), holderField a p (0, 1) (0, 1)] = -1 := by
  simp only [Matrix.det_fin_two_of, holderField_apply]; ring

variable {a : ℝ}

theorem continuous_profile (ha : 0 < a) : Continuous fun s : ℝ ↦ |s| ^ a :=
  continuous_abs.rpow_const fun _ ↦ Or.inr ha.le

theorem continuous_holderField (ha : 0 < a) : Continuous (holderField a) :=
  contDiff_bubbleForm.continuous.comp ((continuous_profile ha).comp continuous_fst)

/-- **The metric of Example 1.11**, continuous for every exponent `a > 0`. -/
def holderMetric (ha : 0 < a) : Metric (ℝ × ℝ) (ℝ × ℝ) :=
  Metric.ofFormSpace (holderField a) (fun _ ↦ isLorentzForm_bubbleForm _) (continuous_holderField ha)

/-- It is time-oriented by `∂_u`. -/
def holderTime (ha : 0 < a) : TimeOrientation (holderMetric ha) :=
  TimeOrientation.ofFieldSpace (fun _ ↦ ((1, 0) : ℝ × ℝ)) continuous_const fun x ↦ by
    change holderField a x (1, 0) (1, 0) < 0
    simp [holderField_apply]

/-! ### The cones -/

theorem isFutureCausal_iff (ha : 0 < a) {p : ℝ × ℝ} (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (holderTime ha).IsFutureCausal v ↔ (v : ℝ × ℝ) ≠ 0 ∧
      |(v : ℝ × ℝ).2| ≤ (v : ℝ × ℝ).1 + (1 - |p.1| ^ a) * (v : ℝ × ℝ).2 := by
  change ((v : ℝ × ℝ) ≠ 0 ∧ holderField a p (v : ℝ × ℝ) (v : ℝ × ℝ) ≤ 0) ∧
    holderField a p (1, 0) (v : ℝ × ℝ) < 0 ↔ _
  obtain ⟨u, x⟩ := (v : ℝ × ℝ)
  simp only [holderField_apply, mul_zero, add_zero, one_mul, zero_mul]
  generalize h : u + (1 - |p.1| ^ a) * x = A
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h0, abs_le_of_sq_le_sq (by nlinarith) (by linarith)⟩
  · rintro ⟨h0, h1⟩
    have h3 : 0 ≤ A := (abs_nonneg x).trans h1
    have h4 : A ≠ 0 := by
      rintro rfl
      have hx : x = 0 := abs_nonpos_iff.1 h1
      subst hx
      have hu : u = 0 := by simpa using h
      exact h0 (by rw [hu]; rfl)
    have h5 := mul_self_le_mul_self (abs_nonneg x) h1
    rw [abs_mul_abs_self] at h5
    exact ⟨⟨h0, by linarith⟩, by have := lt_of_le_of_ne h3 h4.symm; linarith⟩

theorem isFutureTimelike_iff (ha : 0 < a) {p : ℝ × ℝ} (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (holderTime ha).IsFutureTimelike v ↔
      |(v : ℝ × ℝ).2| < (v : ℝ × ℝ).1 + (1 - |p.1| ^ a) * (v : ℝ × ℝ).2 := by
  change holderField a p (v : ℝ × ℝ) (v : ℝ × ℝ) < 0 ∧
    holderField a p (1, 0) (v : ℝ × ℝ) < 0 ↔ _
  obtain ⟨u, x⟩ := (v : ℝ × ℝ)
  simp only [holderField_apply, mul_zero, add_zero, one_mul, zero_mul]
  generalize u + (1 - |p.1| ^ a) * x = A
  constructor
  · rintro ⟨h1, h2⟩
    exact abs_lt_of_sq_lt_sq (by nlinarith) (by linarith)
  · intro h1
    have h5 := mul_self_lt_mul_self (abs_nonneg x) h1
    rw [abs_mul_abs_self] at h5
    exact ⟨by linarith, by linarith [(abs_nonneg x).trans_lt h1]⟩

/-! ### Regularity -/

/-- `||s|^a - |t|^a| ≤ |s - t|^a` for `0 < a ≤ 1`. -/
theorem abs_profile_sub_le (ha : 0 < a) (ha1 : a ≤ 1) (s t : ℝ) :
    |(|s| ^ a - |t| ^ a)| ≤ |s - t| ^ a := by
  have key : ∀ s t : ℝ, |s| ^ a - |t| ^ a ≤ |s - t| ^ a := fun s t ↦ by
    have h1 : |s| ≤ |s - t| + |t| := by simpa using abs_add_le (s - t) t
    have h2 := Real.rpow_le_rpow (abs_nonneg s) h1 ha.le
    have h3 := Real.rpow_add_le_add_rpow (abs_nonneg (s - t)) (abs_nonneg t) ha.le ha1
    linarith
  exact abs_le.2 ⟨by have := key t s; rw [abs_sub_comm t s] at this; linarith, key s t⟩

theorem holderWith_profile (ha : 0 < a) (ha1 : a ≤ 1) :
    HolderWith 1 a.toNNReal fun p : ℝ × ℝ ↦ |p.1| ^ a := by
  intro p q
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.coe_toNNReal a ha.le, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ha.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq]
  refine (abs_profile_sub_le ha ha1 _ _).trans ?_
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ ha.le
  rw [← Real.dist_eq]
  exact le_max_left _ _

/-- **« `g` belongs to `C^{0,λ}` » for `λ ∈ (0, 1]`**, locally. -/
theorem holderMetric_isLocallyHolder (ha : 0 < a) (ha1 : a ≤ 1) :
    (holderMetric ha).IsLocallyHolder a.toNNReal := by
  refine ((holderMetric ha).isLocallyHolder_iff_form _).2 fun p ↦ ?_
  obtain ⟨K, t, ht, hK⟩ := (contDiff_bubbleForm.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz (|p.1| ^ a)
  have h := (holderOnWith_one.2 hK).comp ((holderWith_profile ha ha1).holderOnWith
    ((fun p : ℝ × ℝ ↦ |p.1| ^ a) ⁻¹' t)) (mapsTo_preimage _ _)
  rw [one_mul] at h
  exact ⟨_, _, ((continuous_profile ha).comp continuous_fst).continuousAt.preimage_mem_nhds ht, h⟩

/-- **The exponent is sharp**: near the axis the metric is Hölder of no exponent `r > a`. -/
theorem holderMetric_not_isLocallyHolder (ha : 0 < a) {r : ℝ≥0} (hr : a < r) :
    ¬ (holderMetric ha).IsLocallyHolder r := by
  intro h
  obtain ⟨K, s, hs, hK⟩ := ((holderMetric ha).isLocallyHolder_iff_form r).1 h 0
  -- `u^a ≤ K u^r` for small `u > 0`
  have h1 : ∀ᶠ u : ℝ in 𝓝[>] 0, u ^ a ≤ K * u ^ (r : ℝ) := by
    have hc : ContinuousAt (fun u : ℝ ↦ ((u, 0) : ℝ × ℝ)) 0 := by fun_prop
    filter_upwards [nhdsWithin_le_nhds (hc.preimage_mem_nhds hs), self_mem_nhdsWithin] with u hu hu0
    have hu0 : 0 < u := hu0
    have h2 := hK.dist_le hu (mem_of_mem_nhds hs)
    have h3 : dist ((u, 0) : ℝ × ℝ) 0 = u := by
      rw [dist_zero_right, Prod.norm_def]; simp [abs_of_pos hu0, hu0.le]
    rw [h3, dist_eq_norm] at h2
    refine le_trans ?_ h2
    set B := (holderMetric ha).form (u, 0) - (holderMetric ha).form 0 with hB
    have h4 : B (1, 0) (0, 1) = u ^ a := by
      change holderField a (u, 0) (1, 0) (0, 1) - holderField a 0 (1, 0) (0, 1) = _
      simp [holderField_apply, abs_of_pos hu0, Real.zero_rpow ha.ne']
    have h5 := B.le_opNorm₂ (1, 0) (0, 1)
    rw [h4, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] at h5
    simpa [Prod.norm_def] using h5
  have h2 : Tendsto (fun u : ℝ ↦ (K : ℝ) * u ^ ((r : ℝ) - a)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 ((r : ℝ) - a) (Or.inr (by linarith))).tendsto.const_mul
      (K : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow (by linarith), mul_zero] at this
  obtain ⟨u, ⟨h3, h4⟩, hu⟩ := ((h1.and (h2.eventually (gt_mem_nhds one_pos))).and
    self_mem_nhdsWithin).exists
  have hu : 0 < u := hu
  have h5 : 0 < u ^ a := Real.rpow_pos_of_pos hu a
  rw [Real.rpow_sub hu, ← mul_div_assoc, div_lt_one h5] at h4
  linarith

/-- **For `a < 1` the metric is not locally Lipschitz.** -/
theorem holderMetric_not_isLocallyLipschitz (ha : 0 < a) (ha1 : a < 1) :
    ¬ (holderMetric ha).IsLocallyLipschitz := fun h ↦
  holderMetric_not_isLocallyHolder ha (r := 1) (by simpa using ha1)
    ((Metric.isLocallyHolder_one_iff _).2 h)

/-- **For `1 ≤ a` it is locally Lipschitz.** -/
theorem holderMetric_isLocallyLipschitz (ha : 1 ≤ a) :
    (holderMetric (one_pos.trans_le ha)).IsLocallyLipschitz := by
  refine (Metric.ofFormSpace_isLocallyLipschitz_iff _ _ _).2 ?_
  have h1 : LocallyLipschitz fun s : ℝ ↦ |s| ^ a := by
    rcases ha.eq_or_lt with rfl | ha
    · simpa using (LipschitzWith.of_dist_le_mul (K := 1) fun s t : ℝ ↦ by
        simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub s t).locallyLipschitz
    · exact (contDiff_norm_rpow (E := ℝ) ha).locallyLipschitz
  exact (contDiff_bubbleForm.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz.comp
    (h1.comp LipschitzWith.prod_fst.locallyLipschitz)

/-- The axis removed. -/
def offAxis : Opens (ℝ × ℝ) := ⟨{p | p.1 ≠ 0}, isOpen_ne_fun continuous_fst continuous_const⟩

/-- **« `C^∞(ℝ² ∖ {u = 0})` »**, for every exponent. -/
theorem holderMetric_restrict_isCkMetric (ha : 0 < a) (n : ℕ∞) :
    ((holderMetric ha).restrict offAxis).IsCkMetric n := by
  unfold holderMetric
  rw [Metric.ofFormSpace_restrict]
  refine (Metric.ofFormOn_isCkMetric_iff _ _ _ _).2 ?_
  refine (contDiff_bubbleForm.of_le (by exact_mod_cast le_top)).comp_contDiffOn ?_
  intro p hp
  have hp : p.1 ≠ 0 := hp
  exact (((contDiffAt_abs hp).comp p contDiffAt_fst).rpow_const_of_ne (abs_ne_zero.2 hp)).contDiffWithinAt

end CausalBubble

end Lorentz
