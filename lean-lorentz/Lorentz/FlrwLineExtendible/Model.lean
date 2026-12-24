import Lorentz.FlrwExtendible.Curve

/-!
# Null coordinates on an FLRW spacetime of dimension `1 + 1`, and its past extension

Programme target T-loc-flrw-line-extendible (`programme/roadmap.toml`; layer 3, model `flrw`), part 1. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the lines of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

> (`:171–202`) in dimension d = 1 all FLRW spacetimes are past C⁰-extendible […] In (τ, v) coordinates the metric g takes the form g = a(t(τ))² dv² − [dv ⊗ dτ + dτ ⊗ dv]

* `exists_smooth_scale_line`: `a > 0` continuous, `a → 0`: a smooth `b > 0` with `b → 0`, `a²/b² → 1`, `(a² - b²)/b⁴ → 0`. The printed coordinates `τ = ∫₀^t a`, `v = x - ∫_t^1 dt'/a` are of class C³ only for `a` of class C², and an
  extension is by a smooth embedding; here they are those of `b`. This is a matter of this proof, not a gap in the print: the paper takes the manifolds smooth
  with a reference to Remark 2.2 of its [14] (`:124–125`), by which the smooth structure of an extension can be chosen so that such an embedding is smooth. That theorem is not in Lean here.
* `exists_primitive`: `T = ∫₀^t b`.
* `IsNullModel`: what is asked of the fibre `F`: coordinates `(T, v)` on an open set of a vector space of dimension two.
* **`IsNullModel.not_isPastCkInextendible`**: the metric is `a² dv² - (a/b)² (dT dv + dv dT) + ((a² - b²)/b⁴) dT²` (`nullForm`), and it extends by `-(dT dv + dv dT)` to `T ≤ 0`. The curve `T = v` reaches `T = 0`.

## Hypothesis checklist

| paper | here |
|---|---|
| `a → 0` | ✓ used, for `T = ∫₀^t b` and for the limits of the coefficients at `T = 0` |
| `a` of class C² | ⚠ weakened: continuous |

## SCOPE (disclosed)

* One of the two extensions of the paper, by `v`; the one by `u` is its image by `x ↦ -x`, and is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v

namespace WarpedProduct

/-! ### The smooth scale factor and the coordinate `∫₀^t b` -/

/-- Let `a > 0` be continuous on `]0, ∞[` with `a → 0`. There is a smooth `b > 0` with `b → 0`, `a²/b² → 1` and `(a² - b²)/b⁴ → 0`. -/
theorem exists_smooth_scale_line {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hz : Tendsto a (𝓝[>] 0) (𝓝 0)) :
    ∃ b : ℝ → ℝ, ContDiffOn ℝ ∞ b posLine ∧ (∀ t ∈ posLine, 0 < b t) ∧ Tendsto b (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun t ↦ a t ^ 2 / b t ^ 2) (𝓝[>] 0) (𝓝 1) ∧ Tendsto (fun t ↦ (a t ^ 2 - b t ^ 2) / b t ^ 4) (𝓝[>] 0) (𝓝 0) := by
  set ε : ℝ → ℝ := fun t ↦ min (a t / 2) (t * a t ^ 3) with hε
  have hεc : ContinuousOn ε posLine := continuous_min.comp_continuousOn ((ha.div_const 2).prodMk (continuousOn_id.mul (ha.pow 3)))
  have hε0 : ∀ t ∈ posLine, 0 < ε t := fun t ht ↦ lt_min (half_pos (ha0 t ht)) (mul_pos ht (pow_pos (ha0 t ht) 3))
  obtain ⟨b, hb, hbε⟩ := exists_smooth_near ha hεc hε0
  have k1 : ∀ t ∈ posLine, |b t - a t| < a t / 2 := fun t ht ↦ (hbε t ht).trans_le (min_le_left _ _)
  have k2 : ∀ t ∈ posLine, |b t - a t| < t * a t ^ 3 := fun t ht ↦ (hbε t ht).trans_le (min_le_right _ _)
  have hb2 : ∀ t ∈ posLine, a t / 2 < b t ∧ b t < 2 * a t := fun t ht ↦ by
    have h1 := abs_lt.1 (k1 t ht); have h2 := ha0 t ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hb0 : ∀ t ∈ posLine, 0 < b t := fun t ht ↦ (half_pos (ha0 t ht)).trans (hb2 t ht).1
  have hbz : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    have h1 := hz.const_mul 2
    rw [mul_zero] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [self_mem_nhdsWithin] with t ht using (hb0 t ht).le
    · filter_upwards [self_mem_nhdsWithin] with t ht using (hb2 t ht).2.le
  have h2 : Tendsto (fun t ↦ (a t ^ 2 - b t ^ 2) / b t ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (by fun_prop : Continuous fun t : ℝ ↦ 48 * t).tendsto 0
    rw [mul_zero] at h3
    refine squeeze_zero_norm' ?_ (h3.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h4 := ha0 t ht
    have h5 := hb0 t ht
    have ht : 0 < t := ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h5 4), div_le_iff₀ (pow_pos h5 4), show a t ^ 2 - b t ^ 2 = (a t - b t) * (a t + b t) by ring, abs_mul, abs_sub_comm, abs_of_pos (add_pos h4 h5)]
    have h6 : (a t / 2) ^ 4 ≤ b t ^ 4 := pow_le_pow_left₀ (half_pos h4).le (hb2 t ht).1.le 4
    calc |b t - a t| * (a t + b t) ≤ (t * a t ^ 3) * (3 * a t) := mul_le_mul (k2 t ht).le (by linarith [(hb2 t ht).2]) (add_pos h4 h5).le (by positivity)
      _ = 48 * t * (a t / 2) ^ 4 := by ring
      _ ≤ 48 * t * b t ^ 4 := mul_le_mul_of_nonneg_left h6 (by positivity)
  refine ⟨b, hb, hb0, hbz, ?_, h2⟩
  have h3 := (h2.mul (hbz.pow 2)).const_add 1
  rw [zero_mul, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := (hb0 t ht).ne'
  field_simp
  ring

/-- **The coordinate `T(t) = ∫₀^t b`**: smooth on `]0, ∞[`, `T′ = b`, `T > 0`, `T → 0` for `t → 0`. -/
theorem exists_primitive {b : ℝ → ℝ} (hb : ContDiffOn ℝ ∞ b posLine) (hb0 : ∀ t ∈ posLine, 0 < b t) (hz : Tendsto b (𝓝[>] 0) (𝓝 0)) :
    ∃ T : ℝ → ℝ, (∀ t ∈ posLine, HasDerivAt T (b t) t) ∧ ContDiffOn ℝ ∞ T posLine ∧ (∀ t ∈ posLine, 0 < T t) ∧ StrictMonoOn T posLine ∧ Tendsto T (𝓝[>] 0) (𝓝 0) := by
  classical
  let f : ℝ → ℝ := fun t ↦ if 0 < t then b t else 0
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    rcases lt_trichotomy t 0 with h | rfl | h
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [gt_mem_nhds h] with s hs using (if_neg (lt_asymm hs)).symm
    · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
      · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs ↦ if_neg (lt_asymm hs)) (if_neg (lt_irrefl _))
      · have h1 : f 0 = 0 := if_neg (lt_irrefl _)
        change Tendsto f _ (𝓝 (f 0))
        rw [h1]
        exact hz.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (if_pos hs).symm)
    · refine (hb.continuousOn.continuousAt (posLine.isOpen.mem_nhds h)).congr ?_
      filter_upwards [lt_mem_nhds h] with s hs using (if_pos hs).symm
  let T : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  have hT : ∀ t, HasDerivAt T (f t) t := fun t ↦ intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hT' : ∀ t ∈ posLine, HasDerivAt T (b t) t := fun t ht ↦ by have := hT t; rwa [show f t = b t from if_pos ht] at this
  have h0 : T 0 = 0 := intervalIntegral.integral_same
  have hc : Continuous T := continuous_iff_continuousAt.2 fun t ↦ (hT t).continuousAt
  have hm : StrictMonoOn T (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hT' t ht).deriv]; exact hb0 t ht
  refine ⟨T, hT', ?_, fun t ht ↦ ?_, hm.mono Ioi_subset_Ici_self, ?_⟩
  · refine (contDiffOn_infty_iff_deriv_of_isOpen posLine.isOpen).2 ⟨fun t ht ↦ (hT' t ht).differentiableAt.differentiableWithinAt, hb.congr fun t ht ↦ (hT' t ht).deriv⟩
  · rw [← h0]; exact hm self_mem_Ici (show (0 : ℝ) ≤ t from le_of_lt ht) ht
  · have := hc.tendsto 0; rw [h0] at this; exact this.mono_left nhdsWithin_le_nhds

/-! ### Functions of `t` as functions of `T` -/

section Profile

variable {T : ℝ → ℝ}

/-- The values of `T` that are allowed. -/
def lineSet (T : ℝ → ℝ) : Set ℝ := Iio (T 1) ∪ T '' posLine

variable (hT0 : ∀ t ∈ posLine, 0 < T t) (hTm : StrictMonoOn T posLine) (hTc : ContinuousOn T posLine) (hTz : Tendsto T (𝓝[>] 0) (𝓝 0))
include hTc hTz

theorem pos_mem_image {r : ℝ} (hr : r ∈ lineSet T) (h0 : 0 < r) : ∃ t > 0, T t = r := by
  rcases hr with h | h
  · obtain ⟨t, ht, ht'⟩ := ((hTz.eventually (gt_mem_nhds h0)).and (Ioc_mem_nhdsGT one_pos)).exists
    have h1 : Icc t 1 ⊆ (posLine : Set ℝ) := fun s hs ↦ ht'.1.trans_le hs.1
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc ht'.2 (hTc.mono h1) ⟨ht.le, le_of_lt h⟩
    exact ⟨s, h1 hs, e⟩
  · exact h

include hT0 hTm

theorem exists_line_profile (hTo : IsOpenMap fun t : posLine ↦ T t) {F : ℝ → ℝ} (hF : ContinuousOn F posLine) {L : ℝ} (hL : Tendsto F (𝓝[>] 0) (𝓝 L)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (lineSet T) ∧ (∀ t > 0, f (T t) = F t) ∧ ∀ r ≤ 0, f r = L := by
  classical
  have hl : ∀ t > 0, invFunOn T posLine (T t) = t := fun t ht ↦ hTm.injOn.leftInvOn_invFunOn (show t ∈ (posLine : Set ℝ) from ht)
  let f : ℝ → ℝ := fun r ↦ if 0 < r then F (invFunOn T posLine r) else L
  have hft : ∀ t > 0, f (T t) = F t := fun t ht ↦ by simp only [f, if_pos (hT0 t ht), hl t ht]
  have hf0 : ∀ r ≤ 0, f r = L := fun r hr ↦ if_neg (not_lt.2 hr)
  have hemb : IsOpenEmbedding fun t : posLine ↦ T t :=
    .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_restrict.1 hTc) (fun s t h ↦ Subtype.ext (hTm.injOn s.2 t.2 h)) hTo
  refine ⟨f, fun r hr ↦ ?_, hft, hf0⟩
  rcases lt_or_ge 0 r with h0 | h0
  · obtain ⟨t, ht, rfl⟩ := pos_mem_image hTc hTz hr h0
    refine (((hemb.continuousAt_iff (g := f) (x := ⟨t, ht⟩)).1 ?_)).continuousWithinAt
    exact (continuousOn_iff_continuous_restrict.1 hF).continuousAt.congr (.of_forall fun s ↦ (hft s s.2).symm)
  · refine Metric.continuousWithinAt_iff'.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (Metric.tendsto_nhds.1 hL ε hε)
    have hδ : 0 < δ := hδ
    rw [hf0 r h0]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (h0.trans_lt (hT0 δ hδ))), self_mem_nhdsWithin] with s hs hsS
    rcases lt_or_ge 0 s with hs0 | hs0
    · obtain ⟨t, ht, rfl⟩ := pos_mem_image hTc hTz hsS hs0
      rw [hft t ht]
      exact h1 ⟨ht, (hTm.lt_iff_lt ht hδ).1 hs⟩
    · rw [hf0 s hs0, dist_self]; exact hε

end Profile

/-! ### The form `A dv² - B (dT dv + dv dT) + C dT²` -/

section Form

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `A ν² - B (μν + νμ) + C μ²`, for two linear forms. -/
def nullForm (A B C : ℝ) (μ ν : E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ := A • ν.smulRight ν - B • (μ.smulRight ν + ν.smulRight μ) + C • μ.smulRight μ

theorem nullForm_apply (A B C : ℝ) (μ ν : E →L[ℝ] ℝ) (v w : E) : nullForm A B C μ ν v w = A * (ν v * ν w) - B * (μ v * ν w + ν v * μ w) + C * (μ v * μ w) := rfl

theorem isLorentzForm_nullForm {A B C : ℝ} {μ ν : E →L[ℝ] ℝ} (hinj : ∀ v, μ v = 0 → ν v = 0 → v = 0) (hsurj : ∀ x y : ℝ, ∃ v, μ v = x ∧ ν v = y)
    (h : 0 < A ∧ A * C < B ^ 2 ∨ A = 0 ∧ B = 1 ∧ C = 0) : IsLorentzForm (nullForm A B C μ ν) := by
  refine ⟨fun v w ↦ by rw [nullForm_apply, nullForm_apply]; ring, ?_⟩
  rcases h with ⟨hA, hD⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨t, h1, h2⟩ := hsurj A B
    refine ⟨t, by rw [nullForm_apply, h1, h2]; nlinarith, fun v hv hv0 ↦ ?_⟩
    rw [nullForm_apply, h1, h2] at hv
    have h3 : (A * C - B ^ 2) * μ v = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left (by linarith)
    have h5 : ν v ≠ 0 := fun h ↦ hv0 (hinj v h4 h)
    rw [nullForm_apply, h4]
    have := mul_pos hA (pow_pos (abs_pos.2 h5) 2)
    rw [sq_abs] at this
    nlinarith
  · obtain ⟨t, h1, h2⟩ := hsurj 1 1
    refine ⟨t, by rw [nullForm_apply, h1, h2]; norm_num, fun v hv hv0 ↦ ?_⟩
    rw [nullForm_apply, h1, h2] at hv
    have h3 : ν v = -μ v := by linarith
    have h4 : μ v ≠ 0 := fun h ↦ hv0 (hinj v h (by rw [h3, h, neg_zero]))
    rw [nullForm_apply, h3]
    have := pow_pos (abs_pos.2 h4) 2
    rw [sq_abs] at this
    nlinarith

end Form

/-! ### Null coordinates on `]0, ∞[ × F` -/

section Main

variable {E₁ : Type u'} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {F : Type v} [TopologicalSpace F] [ChartedSpace E₁ F] [IsManifold 𝓘(ℝ, E₁) 1 F]
  {n : ℕ∞ω} (h : ContMDiffRiemannianMetric 𝓘(ℝ, E₁) n E₁ (fun x : F ↦ TangentSpace 𝓘(ℝ, E₁) x)) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Coordinates `(T, v)` for a fibre `F` of dimension one.** `W` is an open set of a vector space `E` of dimension two, `P` the function `T`, `μ = dT` and `ν = dv`; `Ψ T σ q` is the point of `W` with first coordinate `T` over the
point `q` of `F` moved by `σ`; `θ` is a unit linear form on the tangent spaces of `F`. -/
structure IsNullModel (W : Opens E) (P : E → ℝ) (μ ν : E → E →L[ℝ] ℝ) (Ψ : ℝ → ℝ → F → E) (θ : ∀ _ : F, E₁ →L[ℝ] ℝ) : Prop where
  continuousOn_P : ContinuousOn P W
  continuousOn_μ : ContinuousOn μ W
  continuousOn_ν : ContinuousOn ν W
  inj : ∀ X ∈ W, ∀ v, μ X v = 0 → ν X v = 0 → v = 0
  surj : ∀ X ∈ W, ∀ x y : ℝ, ∃ v, μ X v = x ∧ ν X v = y
  mem : ∀ T σ q, Ψ T σ q ∈ W
  P_Ψ : ∀ T σ q, P (Ψ T σ q) = T
  injective : ∀ T σ, Injective (Ψ T σ)
  metric : ∀ (q : F) (b b' : E₁), formAt h.inner q b b' = θ q b * θ q b'
  contMDiff : ∀ T σ : ℝ → ℝ, ContDiffOn ℝ ∞ T posLine → ContDiffOn ℝ ∞ σ posLine → ContMDiff 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) ∞ fun z : posLine × F ↦ Ψ (T z.1) (σ z.1) z.2
  deriv : ∀ (T σ : ℝ → ℝ) (T' σ' : ℝ) (z : posLine × F) (v : ℝ × E₁), HasDerivAt T T' z.1 → HasDerivAt σ σ' z.1 →
    μ (Ψ (T z.1) (σ z.1) z.2) (mfderiv 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) (fun z : posLine × F ↦ Ψ (T z.1) (σ z.1) z.2) z v) = T' * v.1 ∧
      ν (Ψ (T z.1) (σ z.1) z.2) (mfderiv 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) (fun z : posLine × F ↦ Ψ (T z.1) (σ z.1) z.2) z v) = σ' * v.1 + θ z.2 v.2
  /-- The curve `T = v = -r u`. -/
  curve : ∀ r : ℝ, ∃ c c' : ℝ → E, ContDiff ℝ ∞ c ∧ (∀ u, HasDerivAt c (c' u) u) ∧ (∀ u, c u ∈ W) ∧ (∀ u, P (c u) = -r * u) ∧ (∀ u, μ (c u) (c' u) = -r ∧ ν (c u) (c' u) = -r) ∧ ∀ u σ, ∃ q, Ψ (-r * u) σ q = c u

variable {h}

/-- **In dimension `1 + 1` an FLRW metric with `a → 0` is past `C⁰`-extendible** (`:174–202`): `]0, ∞[ × F` with `-dt² + a(t)² h`, time-oriented by `∂_t`, for a fibre with null coordinates. In the coordinates `T = ∫₀^t b`,
`v = x + ∫_1^t dt'/b`, `b` smooth and near `a`, the metric is `a² dv² - (a/b)² (dT dv + dv dT) + ((a² - b²)/b⁴) dT²`, and it extends by `-(dT dv + dv dT)`. -/
theorem IsNullModel.not_isPastCkInextendible {W : Opens E} {P : E → ℝ} {μ ν : E → E →L[ℝ] ℝ} {Ψ : ℝ → ℝ → F → E} {θ : ∀ _ : F, E₁ →L[ℝ] ℝ} (H : IsNullModel h W P μ ν Ψ θ)
    (hS : IsSettingManifold (ℝ × E₁) (posLine × F)) (hE : finrank ℝ E = 2) (hE₁ : finrank ℝ E₁ = 1) {l : ℕ∞} (hh : IsCkForm h.inner l) {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t)
    (hal : ContDiffOn ℝ l a posLine) (hz : Tendsto a (𝓝[>] 0) (𝓝 0)) : ¬ TimeOrientation.IsPastCkInextendible.{_, u, _, u} (flrwTime posLine h ha ha0) l 0 := by
  classical
  haveI : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨b, hbs, hb0, hbz, hB1, hC0⟩ := exists_smooth_scale_line ha ha0 hz
  obtain ⟨T, hTd, hTs, hT0, hTm, hTz⟩ := exists_primitive hbs hb0 hbz
  have hb := hbs.continuousOn
  have hTc := hTs.continuousOn
  have hTo : IsOpenMap fun t : posLine ↦ T t := by
    refine isOpenMap_iff_nhds_le.2 fun t ↦ ?_
    have h1 : HasStrictDerivAt T (b t) t := by
      have h2 := (hTs.contDiffAt (posLine.isOpen.mem_nhds t.2)).hasStrictDerivAt (by simp)
      rwa [(hTd t t.2).deriv] at h2
    have h3 := h1.map_nhds_eq (hb0 t t.2).ne'
    change 𝓝 (T t) ≤ map (T ∘ Subtype.val) (𝓝 t)
    rw [← Filter.map_map, map_nhds_subtype_coe_eq_nhds t.2 (posLine.isOpen.mem_nhds t.2), h3]
  let σ : ℝ → ℝ := flrwConformalTime b 1
  have hσd : ∀ t ∈ posLine, HasDerivAt σ (b t)⁻¹ t := fun t ht ↦ hasDerivAt_flrwConformalTime ordConnected_posLine hb hb0 one_mem_posLine ht
  have hσs : ContDiffOn ℝ ∞ σ posLine := (contDiffOn_flrwConformalTime_succ ordConnected_posLine hb hb0 one_mem_posLine (m := ⊤) hbs).of_le le_self_add
  have hz2 := hz.pow 2
  rw [zero_pow two_ne_zero] at hz2
  obtain ⟨A, hAc, hA, hA0⟩ := exists_line_profile hT0 hTm hTc hTz hTo (F := fun t ↦ a t ^ 2) (ha.pow 2) hz2
  obtain ⟨B, hBc, hB, hB0⟩ := exists_line_profile hT0 hTm hTc hTz hTo (F := fun t ↦ a t ^ 2 / b t ^ 2) ((ha.pow 2).div (hb.pow 2) fun t ht ↦ (pow_pos (hb0 t ht) 2).ne') hB1
  obtain ⟨C, hCc, hC, hC0'⟩ := exists_line_profile hT0 hTm hTc hTz hTo (F := fun t ↦ (a t ^ 2 - b t ^ 2) / b t ^ 4) (((ha.pow 2).sub (hb.pow 2)).div (hb.pow 4) fun t ht ↦ (pow_pos (hb0 t ht) 4).ne') hC0
  have hSo : IsOpen (lineSet T) := isOpen_Iio.union (by
    have := hTo.isOpen_range
    rwa [show range (fun t : posLine ↦ T t) = T '' posLine by ext x; simp] at this)
  let U : Opens E := ⟨(W : Set E) ∩ P ⁻¹' lineSet T, H.continuousOn_P.isOpen_inter_preimage W.isOpen hSo⟩
  have hL : ∀ X ∈ U, IsLorentzForm (nullForm (A (P X)) (B (P X)) (C (P X)) (μ X) (ν X)) := fun X hX ↦ by
    refine isLorentzForm_nullForm (H.inj X hX.1) (H.surj X hX.1) ?_
    rcases lt_or_ge 0 (P X) with h0 | h0
    · obtain ⟨t, ht, hr⟩ := pos_mem_image hTc hTz hX.2 h0
      have h3 := ha0 t ht
      have h4 := hb0 t ht
      rw [← hr, hA t ht, hB t ht, hC t ht]
      refine .inl ⟨by positivity, sub_pos.1 ?_⟩
      have e : (a t ^ 2 / b t ^ 2) ^ 2 - a t ^ 2 * ((a t ^ 2 - b t ^ 2) / b t ^ 4) = a t ^ 2 / b t ^ 2 := by field_simp; ring
      rw [e]; positivity
    · exact .inr ⟨hA0 _ h0, hB0 _ h0, hC0' _ h0⟩
  have hGc : ContinuousOn (fun X ↦ nullForm (A (P X)) (B (P X)) (C (P X)) (μ X) (ν X)) U := by
    have k0 : ContinuousOn P U := H.continuousOn_P.mono inter_subset_left
    have kA : ContinuousOn (fun X ↦ A (P X)) U := hAc.comp k0 fun _ h ↦ h.2
    have kB : ContinuousOn (fun X ↦ B (P X)) U := hBc.comp k0 fun _ h ↦ h.2
    have kC : ContinuousOn (fun X ↦ C (P X)) U := hCc.comp k0 fun _ h ↦ h.2
    have kμ : ContinuousOn μ U := H.continuousOn_μ.mono inter_subset_left
    have kν : ContinuousOn ν U := H.continuousOn_ν.mono inter_subset_left
    have ks : Continuous fun p : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) ↦ p.1.smulRight p.2 := (contDiff_fst.smulRight contDiff_snd : ContDiff ℝ 0 fun p : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) ↦ p.1.smulRight p.2).continuous
    exact ((kA.smul (ks.comp_continuousOn (kν.prodMk kν))).sub (kB.smul ((ks.comp_continuousOn (kμ.prodMk kν)).add (ks.comp_continuousOn (kν.prodMk kμ))))).add (kC.smul (ks.comp_continuousOn (kμ.prodMk kμ)))
  let gM : Metric E U := Metric.ofFormOn U _ hL hGc
  let Φ : posLine × F → E := fun z ↦ Ψ (T z.1) (σ z.1) z.2
  have hΦs : ContMDiff 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) ∞ Φ := H.contMDiff T σ hTs hσs
  let ι : posLine × F → U := fun z ↦ ⟨Φ z, H.mem _ _ _, by change P (Ψ _ _ _) ∈ lineSet T; rw [H.P_Ψ]; exact .inr ⟨z.1, z.1.2, rfl⟩⟩
  have hι : ContMDiff 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) ∞ ι := fun z ↦ contMDiffAt_opens_val_comp_iff.1 (hΦs z)
  have hΦP : ∀ z, P (Φ z) = T z.1 := fun z ↦ H.P_Ψ _ _ _
  have hinj : Injective ι := fun z z' he ↦ by
    have h1 : Φ z = Φ z' := congrArg Subtype.val he
    have h2 := congrArg P h1
    rw [hΦP, hΦP] at h2
    have h3 : z.1 = z'.1 := Subtype.ext (hTm.injOn z.1.2 z'.1.2 h2)
    refine Prod.ext h3 (H.injective (T z.1) (σ z.1) ?_)
    change Ψ (T z.1) (σ z.1) z.2 = Ψ (T z'.1) (σ z'.1) z'.2 at h1
    rw [h1, h3]
  -- the curve
  obtain ⟨r, hr0, hr1, hrneg⟩ : ∃ r > 0, r ≤ T 1 ∧ ∀ s ∈ Icc 0 r, A s - 2 * B s + C s < 0 := by
    have hm : (0 : ℝ) ∈ lineSet T := .inl (hT0 1 one_mem_posLine)
    have hc : ContinuousAt (fun s ↦ A s - 2 * B s + C s) 0 := (((hAc.sub (continuousOn_const.mul hBc)).add hCc) 0 hm).continuousAt (hSo.mem_nhds hm)
    have h1 : (fun s ↦ A s - 2 * B s + C s) 0 < 0 := by simp only [hA0 0 le_rfl, hB0 0 le_rfl, hC0' 0 le_rfl]; norm_num
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_lt continuousAt_const h1)
    refine ⟨min (δ / 2) (T 1), lt_min (half_pos hδ) (hT0 1 one_mem_posLine), min_le_right _ _, fun s hs ↦ h2 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact (hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hsub : ∀ u ∈ Icc (-1 : ℝ) 0, -r * u ∈ Icc 0 r := fun u hu ↦ ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
  have hSr : ∀ s ∈ Icc 0 r, s ∈ lineSet T := fun s hs ↦ by
    rcases (hs.2.trans hr1).eq_or_lt with e | e
    · exact .inr ⟨1, one_mem_posLine, e.symm⟩
    · exact .inl e
  obtain ⟨c, c', hcs, hcd, hcW, hcP, hcv, hcq⟩ := H.curve r
  have hcU : ∀ u ∈ Icc (-1 : ℝ) 0, c u ∈ U := fun u hu ↦ ⟨hcW u, by change P (c u) ∈ lineSet T; rw [hcP]; exact hSr _ (hsub u hu)⟩
  let γ : ℝ → U := fun u ↦ if h : u ∈ Icc (-1 : ℝ) 0 then ⟨c u, hcU u h⟩ else ⟨c 0, hcU 0 (by norm_num)⟩
  have hγ : ∀ u ∈ Icc (-1 : ℝ) 0, (γ u : E) = c u := fun u hu ↦ by simp only [γ, dif_pos hu]
  have hrange : ∀ u ∈ Ico (-1 : ℝ) 0, ∃ z, ι z = γ u ∧ T z.1 = -r * u := fun u hu ↦ by
    have hu' : u ∈ Icc (-1 : ℝ) 0 := Ico_subset_Icc_self hu
    obtain ⟨t, ht, e⟩ := pos_mem_image hTc hTz (hSr _ (hsub u hu')) (by nlinarith [hu.2])
    obtain ⟨q, hq⟩ := hcq u (σ t)
    refine ⟨(⟨t, ht⟩, q), Subtype.ext ?_, e⟩
    rw [hγ u hu', ← hq, ← e]
  refine not_isPastCkInextendible_of_curve (gM := gM) (ι := ι) (c := γ) hS (flrwMetric_isCkMetric _ _ hh hal) ⟨inferInstance, inferInstance, inferInstance, hE.ge⟩ (Metric.isCkMetric_zero gM) hι hinj (fun z v w ↦ ?_)
    (by haveI : FiniteDimensional ℝ E₁ := Module.finite_of_finrank_pos (by omega)
        rw [finrank_prod, finrank_self, hE₁, hE]) ?_ (fun u hu ↦ ?_) ?_ (fun u hu ↦ ?_) fun x y hx hy hxy ↦ ?_
  · -- isometric
    have k1 : MDifferentiableAt 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) ι z := hι.mdifferentiable (by simp) z
    have k2 : ∀ v : ℝ × E₁, (mfderiv 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) ι z v : E) = mfderiv 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) Φ z v := fun v ↦ (mfderiv_opens_val_comp k1 v).symm
    have k3 := fun v : ℝ × E₁ ↦ H.deriv T σ (b z.1) (b z.1)⁻¹ z v (hTd _ z.1.2) (hσd _ z.1.2)
    change nullForm (A (P (Φ z))) (B (P (Φ z))) (C (P (Φ z))) (μ (Φ z)) (ν (Φ z)) (mfderiv 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) ι z v : E) (mfderiv 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) ι z w : E) = -(v.1 * w.1) + a z.1 ^ 2 * formAt h.inner z.2 v.2 w.2
    have hb' := (hb0 _ z.1.2).ne'
    have e1 : ∀ v : ℝ × E₁, μ (Φ z) (mfderiv 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) Φ z v) = b z.1 * v.1 := fun v ↦ (k3 v).1
    have e2 : ∀ v : ℝ × E₁, ν (Φ z) (mfderiv 𝓘(ℝ, ℝ × E₁) 𝓘(ℝ, E) Φ z v) = (b z.1)⁻¹ * v.1 + θ z.2 v.2 := fun v ↦ (k3 v).2
    rw [k2, k2, nullForm_apply, e1, e1, e2, e2, hΦP, hA _ z.1.2, hB _ z.1.2, hC _ z.1.2, H.metric]
    field_simp
    ring
  · exact contMDiffOn_curve_opens_iff.1 ((contMDiffOn_iff_contDiffOn.2 hcs.contDiffOn).congr hγ)
  · -- timelike
    have k1 : (Metric.velocityOn (E := E) γ (Icc (-1) 0) u : E) = c' u := by
      refine (Metric.velocityOn_opens (E := E) (c := γ) (J := Icc (-1) 0) (t := u)).symm.trans ((velocityOn_eq_derivWithin _ _ _).trans ?_)
      exact ((hcd u).hasDerivWithinAt.congr hγ (hγ u hu)).derivWithin (uniqueDiffOn_Icc (by norm_num) u hu)
    have k2 : gM.form (γ u) (c' u) (c' u) < 0 := by
      change nullForm (A (P (γ u : E))) (B (P (γ u : E))) (C (P (γ u : E))) (μ (γ u : E)) (ν (γ u : E)) (c' u) (c' u) < 0
      rw [hγ u hu, nullForm_apply, (hcv u).1, (hcv u).2, hcP]
      have := hrneg _ (hsub u hu)
      nlinarith [pow_pos hr0 2]
    exact (iff_of_eq (congrArg (fun v : E ↦ gM.form (γ u) v v < 0) k1)).2 k2
  · rintro ⟨z, hz⟩
    have h3 : Φ z = c 0 := (congrArg Subtype.val hz).trans (hγ 0 (by norm_num))
    have h4 := congrArg P h3
    rw [hΦP, hcP, mul_zero] at h4
    exact (hT0 _ z.1.2).ne' h4
  · obtain ⟨z, hz, -⟩ := hrange u hu
    exact ⟨z, hz⟩
  · obtain ⟨x', hx', rx⟩ := hrange (-1) (by norm_num)
    obtain ⟨y', hy', ry⟩ := hrange (-1 / 2) (by norm_num)
    obtain rfl := hinj (hx.trans hx'.symm)
    obtain rfl := hinj (hy.trans hy'.symm)
    have h3 := hTm x.1.2 y.1.2 (flrwTime_lt_of_lt hxy)
    rw [rx, ry] at h3
    linarith

end Main

end WarpedProduct

end Lorentz
