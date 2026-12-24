import Causal.Cone.Causality
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# A limit of causal curves is causal

Target `T-cone-causality`, step (e). No label of ETT is certified. Source: Bernard–Suhr, arXiv 1512.08410,
Lemma 2.12.

> Let γ_n : I → M be an equi-Lipschitz sequence of E_n-timelike curves converging to γ : I → M uniformly on
> compact subintervals of I, then γ is C-causal.

Here `E_n` is a sequence of open cone fields strictly decreasing to `C` (Lemma 2.9: `Ê_{n+1} ⊂ E_n`,
`⋂ E_n = C`). `M` is a `C¹` manifold of finite dimension, with no Riemannian metric.

* `IsLipCurve.of_tendsto`: `C`, `D n` closed cone fields, `D n` decreasing, `⋂ D n ⊆ C`; `γ_n` a `D n`-causal curve
  over `[a, b]`; `γ_n → γ` locally uniformly; `γ` locally Lipschitz. Then `γ` is `C`-causal.
* `IsLipCurve.of_tendsto_const`: the case `D n = C`.
* `IsLipCurve.of_tendsto_of_equiLipschitz`: with `γ` continuous and the `γ_n` equi-Lipschitz in the charts.
* `IsLipCurve.of_tendsto_timelike`: Lemma 2.12, with open cone fields `Ω n`, `hull (Ω (n+1)) ⊆ Ω n`,
  `⋂ Ω n ⊆ C`, for curves with velocity in `Ω n` almost everywhere.
* Tools: `monotoneOn_of_ae_deriv_nonneg`, `ae_mdifferentiableAt_of_lipAt` (Rademacher for curves of `M`),
  `exists_form_neg` (a closed cone is the intersection of the half spaces of the forms positive on it),
  `ClosedConeField.eventually_form_nonneg` (a form positive on `C(x)` is non-negative on the cones of `D n` near `x`, `n` large:
  the local Lyapounov functions of Bernard–Suhr, § 2.1).

## Hypothesis checklist

| Bernard–Suhr, Lemma 2.12 | here |
|---|---|
| complete Riemannian metric | ⚠ weakened: absent |
| `I` an interval, uniform convergence on compact subintervals | ✓ on `[a, b]`: `γ_n(s) → γ(t)` as `n → ∞`, `s → t` in `[a, b]`, for each `t` |
| equi-Lipschitz for the Riemannian distance | ✓ equi-Lipschitz near each parameter, in the chart at `γ t`; or only: `γ` locally Lipschitz |
| `E_n`-timelike curves (Clarke differential in `E_n`) | ⚠ weakened: velocity in `E_n` almost everywhere |
| `E_n` strictly decreasing to `C` | ✓; or closed fields decreasing to a subset of `C` |

## SCOPE (disclosed)

* The existence of a convergent subsequence (Arzelà–Ascoli) and the local closedness of `≤` are in `Causal.Cone.Local`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter MeasureTheory
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

/-! ### Real functions and cones -/

/-- **A locally Lipschitz function with non-negative derivative almost everywhere is monotone.** -/
theorem monotoneOn_of_ae_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hl : ∀ t ∈ Icc a b, ∃ K : ℝ≥0, ∃ N ∈ 𝓝[Icc a b] t, LipschitzOnWith K f N)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo a b → 0 ≤ deriv f t) : MonotoneOn f (Icc a b) := by
  have hl' : LocallyLipschitzOn (Icc a b) f := fun t ht ↦ hl t ht
  obtain ⟨K, hK⟩ := hl'.exists_lipschitzOnWith_of_compact isCompact_Icc
  intro x hx y hy hxy
  have hac : AbsolutelyContinuousOnInterval f x y :=
    (hK.mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx.1 hy.2)).absolutelyContinuousOnInterval
  rw [← sub_nonneg, ← hac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_nonneg_of_ae_restrict hxy ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  have h1 : ∀ᵐ t : ℝ, t ≠ x := by simp [ae_iff, measure_singleton]
  have h2 : ∀ᵐ t : ℝ, t ≠ y := by simp [ae_iff, measure_singleton]
  filter_upwards [hd, h1, h2] with t ht h1 h2 h3
  exact ht ⟨hx.1.trans_lt (h3.1.lt_of_ne' h1), (h3.2.lt_of_ne h2).trans_le hy.2⟩

section Vec

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A regular closed cone is cut out by the forms positive on it.** -/
theorem exists_form_neg {C : Set V} (hC : IsCone C) (hcl : IsClosed (C ∪ {0})) (hr : C = univ ∨ IsRegularCone C)
    {v : V} (hv : v ∉ C ∪ {0}) : ∃ p : V →L[ℝ] ℝ, (∀ w ∈ C, 0 < p w) ∧ p v < 0 := by
  rcases hr with rfl | ⟨p₀, hp₀⟩
  · exact absurd (Or.inl trivial) hv
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed hC.union_zero.convex hcl hv
  have hu : u < 0 := by simpa using h2 0 (Or.inr rfl)
  have h3 : ∀ w ∈ C, 0 ≤ f w := by
    intro w hw
    by_contra hlt
    rw [not_le] at hlt
    have := h2 ((u / f w) • w) (Or.inl (hC.smul (div_pos_of_neg_of_neg hu hlt) hw))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hlt.ne] at this
    exact lt_irrefl _ this
  have hfv : f v < 0 := h1.trans hu
  set ε := -f v / (2 * (|p₀ v| + 1)) with hε
  have hε0 : 0 < ε := div_pos (neg_pos.2 hfv) (by positivity)
  refine ⟨f + ε • p₀, fun w hw ↦ ?_, ?_⟩
  · simpa using add_pos_of_nonneg_of_pos (h3 w hw) (mul_pos hε0 (hp₀ w hw))
  · have h4 : ε * (|p₀ v| + 1) = -f v / 2 := by rw [hε]; field_simp
    have h5 : ε * p₀ v ≤ ε * (|p₀ v| + 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hε0.le
    have : (f + ε • p₀) v = f v + ε * p₀ v := by simp
    rw [this]; linarith

end Vec

/-! ### Cones in a chart -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- The derivative of the inverse chart is injective. -/
theorem injective_mfderiv_chart_symm {y : M} {q : E} (hq : q ∈ (chartAt E y).target) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm q) := by
  set e := chartAt E y
  have h1 := (contMDiffAt_chart_symm (M := M) hq).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm q) :=
    (contMDiffAt_chart (e.map_target hq)).mdifferentiableAt one_ne_zero
  have h3 := mfderiv_comp q h2 h1
  have h4 : e ∘ e.symm =ᶠ[𝓝 q] id := by
    filter_upwards [e.open_target.mem_nhds hq] with z hz using e.right_inv hz
  rw [h4.mfderiv_eq, mfderiv_id] at h3
  intro v w hvw
  have h5 : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm q)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm q v) = v :=
    fun v ↦ (congrArg (fun L : E →L[ℝ] E ↦ L v) h3).symm
  rw [← h5 v, ← h5 w]
  exact congrArg _ hvw

namespace ClosedConeField

/-- The cone of `C` in the chart at `y`, at the point of coordinate `q`. -/
def inChart (C : ClosedConeField E M) (y : M) (q : E) : Set E := {w | chartVec y (q, w) ∈ C.carrier}

theorem inChart_isCone (C : ClosedConeField E M) (y : M) (q : E) : IsCone (C.inChart y q) where
  smul k v hk hv := by
    have := (C.isCone _).smul hk hv
    rw [← map_smul] at this
    exact this
  add v w hv hw := by
    have := (C.isCone _).add hv hw
    rw [← map_add] at this
    exact this

theorem inChart_full_or_regular (C : ClosedConeField E M) (y : M) (q : E) :
    C.inChart y q = univ ∨ IsRegularCone (C.inChart y q) := by
  refine (C.full_or_regular ((chartAt E y).symm q)).imp (fun h ↦ eq_univ_of_forall fun v ↦ ?_) ?_
  · exact eq_univ_iff_forall.1 h (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm q v)
  · rintro ⟨p, hp⟩
    exact ⟨p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm q), fun v hv ↦ hp _ hv⟩

theorem mem_withZero_iff_inChart (C : ClosedConeField E M) {y : M} {q w : E} (hq : q ∈ (chartAt E y).target) :
    chartVec y (q, w) ∈ C.withZero ↔ w ∈ C.inChart y q ∪ {0} := by
  refine or_congr Iff.rfl ?_
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm q w = 0 ↔ w = 0
  have h0 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm q (0 : TangentSpace 𝓘(ℝ, E) q) = 0 := map_zero _
  exact ⟨fun h ↦ injective_mfderiv_chart_symm hq (h.trans h0.symm),
    fun h ↦ (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm q) h).trans h0⟩

theorem isClosed_inChart (C : ClosedConeField E M) {y : M} {q : E} (hq : q ∈ (chartAt E y).target) :
    IsClosed (C.inChart y q ∪ {0}) := by
  have h : C.inChart y q ∪ {0} = (fun w ↦ chartVec y (q, w)) ⁻¹' C.withZero := by
    ext w; exact (C.mem_withZero_iff_inChart hq).symm
  rw [h]
  refine C.isClosed.preimage ?_
  exact (continuousOn_chartVec y).comp_continuous (by fun_prop) fun w ↦ ⟨hq, trivial⟩

/-- **Local Lyapounov functions persist** (Bernard–Suhr, § 2.1): `D n` decreasing closed cone fields with
intersection in `C`; a form positive on the cone of `C` at `q₀`, read in a chart, is non-negative on the cones of
`D n` at the points near `q₀`, for `n` large. -/
theorem eventually_form_nonneg [FiniteDimensional ℝ E] {C : ClosedConeField E M} {D : ℕ → ClosedConeField E M}
    (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier) (hDC : ⋂ n, (D n).carrier ⊆ C.carrier)
    {y : M} {q₀ : E} (hq₀ : q₀ ∈ (chartAt E y).target) {p : E →L[ℝ] ℝ} (hp : ∀ w ∈ C.inChart y q₀, 0 < p w) :
    ∃ n₀, ∀ᶠ q in 𝓝 q₀, ∀ n ≥ n₀, ∀ w, chartVec y (q, w) ∈ (D n).withZero → 0 ≤ p w := by
  set e := chartAt E y with he
  have hopen : IsOpen (e.target ×ˢ (univ : Set E)) := e.open_target.prod isOpen_univ
  -- on the unit sphere
  have key : ∃ n₀, ∀ᶠ q in 𝓝 q₀, ∀ w ∈ Metric.sphere (0 : E) 1, ∀ n ≥ n₀,
      chartVec y (q, w) ∈ (D n).withZero → 0 ≤ p w := by
    refine (isCompact_sphere (0 : E) 1).induction_on
      (p := fun s ↦ ∃ n₀, ∀ᶠ q in 𝓝 q₀, ∀ w ∈ s, ∀ n ≥ n₀, chartVec y (q, w) ∈ (D n).withZero → 0 ≤ p w)
      ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨n₀, h⟩
      exact ⟨n₀, h.mono fun q h w hw ↦ h w (hst hw)⟩
    · rintro s t ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
      refine ⟨max n₁ n₂, (h₁.and h₂).mono fun q h w hw n hn ↦ ?_⟩
      rcases hw with hw | hw
      exacts [h.1 w hw n ((le_max_left _ _).trans hn), h.2 w hw n ((le_max_right _ _).trans hn)]
    · intro w₀ hw₀
      have hw0 : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀
      by_cases hpw : 0 < p w₀
      · exact ⟨{w | 0 < p w}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const p.continuous).mem_nhds hpw),
          0, Eventually.of_forall fun q w hw _ _ _ ↦ le_of_lt hw⟩
      · have hC : chartVec y (q₀, w₀) ∉ C.carrier := fun h ↦ hpw (hp w₀ h)
        obtain ⟨m, hm⟩ : ∃ m, chartVec y (q₀, w₀) ∉ (D m).carrier := by
          by_contra h
          push Not at h
          exact hC (hDC (mem_iInter.2 h))
        have hm' : chartVec y (q₀, w₀) ∉ (D m).withZero := by
          rw [(D m).mem_withZero_iff_inChart hq₀]
          rintro (h | h)
          exacts [hm h, hw0 h]
        have hev : ∀ᶠ z : E × E in 𝓝 (q₀, w₀), chartVec y z ∉ (D m).withZero := by
          have := ((continuousOn_chartVec y).continuousAt (hopen.mem_nhds ⟨hq₀, trivial⟩ :
            e.target ×ˢ (univ : Set E) ∈ 𝓝 (q₀, w₀))).preimage_mem_nhds
              ((D m).isClosed.isOpen_compl.mem_nhds hm')
          exact this
        obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (nhds_prod_eq (x := q₀) (y := w₀) ▸ hev)
        refine ⟨{w | Q w}, mem_nhdsWithin_of_mem_nhds hQ, m, hP.mono fun q hq w hw n hn h ↦ ?_⟩
        exact absurd (union_subset_union_left _ (hD m n hn) h) (hPQ hq hw)
  obtain ⟨n₀, h⟩ := key
  refine ⟨n₀, (h.and (e.open_target.mem_nhds hq₀)).mono fun q ⟨h, hq⟩ n hn w hw ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 := h (‖w‖⁻¹ • w) (by simp [norm_smul, hnorm.ne']) n hn (by
    rw [(D n).mem_withZero_iff_inChart hq] at hw ⊢
    exact ((D n).inChart_isCone y q).union_zero.smul (inv_pos.2 hnorm) hw)
  rw [map_smul, smul_eq_mul] at h1
  exact nonneg_of_mul_nonneg_right h1 (inv_pos.2 hnorm)

end ClosedConeField

/-! ### Rademacher for curves -/

/-- **A locally Lipschitz curve of a manifold of finite dimension is differentiable almost everywhere.** -/
theorem ae_mdifferentiableAt_of_lipAt [FiniteDimensional ℝ E] {γ : ℝ → M} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, LipAt E γ (Icc a b) t) :
    ∀ᵐ t : ℝ, t ∈ Ioo a b → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun t ht ↦ ?_
  have ht' : t ∈ Ioo a b := by by_contra h; exact ht fun h' ↦ absurd h' h
  obtain ⟨h1, K, N, hN, hK⟩ := h t (Ioo_subset_Icc_self ht')
  have hI : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
  rw [nhdsWithin_eq_nhds.2 hI] at hN
  have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt E (γ t)).source :=
    (h1.continuousAt hI) ((chartAt E (γ t)).open_source.mem_nhds (mem_chart_source E _))
  obtain ⟨O, hO, hOo, htO⟩ := mem_nhds_iff.1 (inter_mem hN (inter_mem hsrc hI))
  refine ⟨O ∩ {t | ¬(t ∈ Ioo a b → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t)},
    inter_mem (mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds htO)) self_mem_nhdsWithin, ?_⟩
  have hae := (hK.mono (hO.trans inter_subset_left)).ae_differentiableWithinAt_of_mem_real
  rw [ae_iff] at hae
  refine measure_mono_null ?_ hae
  rintro s ⟨hs1, hs2⟩ hs3
  refine hs2 fun _ ↦ ?_
  have h2 : DifferentiableAt ℝ (fun σ ↦ chartAt E (γ t) (γ σ)) s := (hs3 hs1).differentiableAt (hOo.mem_nhds hs1)
  have hs4 : γ s ∈ (chartAt E (γ t)).source := (hO hs1).2.1
  have h3 := ((contMDiffAt_chart_symm (M := M) ((chartAt E (γ t)).map_source hs4)).mdifferentiableAt one_ne_zero).comp s
    h2.mdifferentiableAt
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hOo.mem_nhds hs1] with r hr
  exact ((chartAt E (γ t)).left_inv (hO hr).2.1).symm

/-- In finite dimension the derivative need not be asked to exist: a locally Lipschitz curve whose velocity (zero
where there is no derivative) is in `S` almost everywhere is a curve of `S`. -/
theorem IsLipCurve.of_lipAt [FiniteDimensional ℝ E] {S : Set (TangentBundle 𝓘(ℝ, E) M)} {U : Set M} {γ : ℝ → M}
    {a b : ℝ} (hab : a ≤ b) (hU : ∀ t ∈ Icc a b, γ t ∈ U) (h : ∀ t ∈ Icc a b, LipAt E γ (Icc a b) t)
    (hv : ∀ᵐ t : ℝ, t ∈ Ioo a b → vel E γ t ∈ S) : IsLipCurve S U γ a b :=
  ⟨hab, hU, h, by filter_upwards [ae_mdifferentiableAt_of_lipAt h, hv] with t h1 h2 ht using ⟨h1 ht, h2 ht⟩⟩

/-! ### The limit -/

/-- Along a curve of `S`, a form non-negative on the vectors of `S` read in the chart at `y` is non-decreasing. -/
theorem IsLipCurve.monotoneOn_form {S : Set (TangentBundle 𝓘(ℝ, E) M)} {U : Set M} {γ : ℝ → M} {a b : ℝ}
    (h : IsLipCurve S U γ a b) {y : M} {p : E →L[ℝ] ℝ} (hsrc : ∀ t ∈ Icc a b, γ t ∈ (chartAt E y).source)
    (hp : ∀ t ∈ Icc a b, ∀ w, chartVec y (chartAt E y (γ t), w) ∈ S → 0 ≤ p w) :
    MonotoneOn (fun t ↦ p (chartAt E y (γ t))) (Icc a b) := by
  refine monotoneOn_of_ae_deriv_nonneg (fun t ht ↦ ?_) (h.vel_mem.mono fun t h' ht ↦ ?_)
  · exact (h.lip t ht).comp_vec (f := fun x ↦ p (chartAt E y x))
      ((contMDiffAt_iff_contDiffAt.2 p.contDiff.contDiffAt).comp _ (contMDiffAt_chart (hsrc t ht)))
  · have ht' := Ioo_subset_Icc_self ht
    obtain ⟨w, h1, h2⟩ := vel_eq_chartVec (y := y) (h' ht).1 (hsrc t ht')
    have h3 : HasDerivAt (fun t ↦ p (chartAt E y (γ t))) (p w) t := p.hasFDerivAt.comp_hasDerivAt t h1
    rw [h3.deriv]
    exact hp t ht' w (h2 ▸ (h' ht).2)

/-- **A limit of causal curves is causal** (Bernard–Suhr, Lemma 2.12). `D n` are closed cone fields decreasing to a
subset of `C`; `γ_n` is `D n`-causal over `[a, b]`; `γ_n(s) → γ(t)` as `n → ∞` and `s → t` in `[a, b]`, for each `t`
(local uniform convergence); `γ` is locally Lipschitz. Then `γ` is `C`-causal. -/
theorem IsLipCurve.of_tendsto [FiniteDimensional ℝ E] {C : ClosedConeField E M} {D : ℕ → ClosedConeField E M}
    (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier) (hDC : ⋂ n, (D n).carrier ⊆ C.carrier)
    {U V : Set M} {c : ℕ → ℝ → M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ n, IsLipCurve (D n).withZero V (c n) a b)
    (hlim : ∀ t ∈ Icc a b, Tendsto (fun z : ℕ × ℝ ↦ c z.1 z.2) (atTop ×ˢ 𝓝[Icc a b] t) (𝓝 (γ t)))
    (hγ : ∀ t ∈ Icc a b, LipAt E γ (Icc a b) t) (hU : ∀ t ∈ Icc a b, γ t ∈ U) :
    IsLipCurve C.withZero U γ a b := by
  refine ⟨hab, hU, hγ, (ae_mdifferentiableAt_of_lipAt hγ).mono fun t h ht ↦ ⟨h ht, ?_⟩⟩
  have ht' := Ioo_subset_Icc_self ht
  set y := γ t with hy
  set e := chartAt E y with he
  have hys : y ∈ e.source := mem_chart_source E y
  have hq₀ : e y ∈ e.target := e.map_source hys
  obtain ⟨w, hw1, hw2⟩ := vel_eq_chartVec (y := y) (h ht) hys
  rw [hw2]
  by_contra hcon
  have hcon' : w ∉ C.inChart y (e y) ∪ {0} := fun h ↦ hcon ((C.mem_withZero_iff_inChart hq₀).2 h)
  obtain ⟨p, hp1, hp2⟩ := exists_form_neg (C.inChart_isCone y (e y)) (C.isClosed_inChart hq₀)
    (C.inChart_full_or_regular y (e y)) hcon'
  obtain ⟨n₀, hn₀⟩ := ClosedConeField.eventually_form_nonneg hD hDC hq₀ hp1
  -- for `n` large and `s` near `t`, `γ_n s` is in the chart where `p` is non-negative on the cones
  have hO : {x : M | x ∈ e.source ∧ ∀ n ≥ n₀, ∀ w, chartVec y (e x, w) ∈ (D n).withZero → 0 ≤ p w} ∈ 𝓝 y :=
    inter_mem (e.open_source.mem_nhds hys) ((e.continuousAt hys).eventually hn₀)
  have hI : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 (hlim t ht' hO)
  rw [nhdsWithin_eq_nhds.2 hI] at hQ
  have hγs : ∀ᶠ s in 𝓝 t, γ s ∈ e.source := ((hγ t ht').1.continuousAt hI) (e.open_source.mem_nhds hys)
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hQ (inter_mem hγs hI))
  rw [Real.closedBall_eq_Icc] at hball
  have hsub : Icc (t - δ) (t + δ) ⊆ Icc a b := fun s hs ↦ (hball hs).2.2
  have hle : t - δ ≤ t + δ := by linarith
  have hab' : a ≤ t - δ ∧ t + δ ≤ b := ⟨(hsub (left_mem_Icc.2 hle)).1, (hsub (right_mem_Icc.2 hle)).2⟩
  have hmono : ∀ᶠ n in atTop, MonotoneOn (fun s ↦ p (e (c n s))) (Icc (t - δ) (t + δ)) := by
    filter_upwards [hP, eventually_ge_atTop n₀] with n hn hn'
    exact ((hc n).subarc hab'.1 hle hab'.2 fun s hs ↦ (hc n).mem s (hsub hs)).monotoneOn_form
      (fun s hs ↦ (hPQ hn (hball hs).1).1) fun s hs w hw ↦ (hPQ hn (hball hs).1).2 n hn' w hw
  have hpt : ∀ s ∈ Icc (t - δ) (t + δ), Tendsto (fun n ↦ p (e (c n s))) atTop (𝓝 (p (e (γ s)))) := by
    intro s hs
    have h1 : Tendsto (fun n ↦ c n s) atTop (𝓝 (γ s)) :=
      (hlim s (hsub hs)).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin (hsub hs)))
    exact (p.continuous.tendsto _).comp ((e.continuousAt (hball hs).2.1).tendsto.comp h1)
  have hmonoγ : MonotoneOn (fun s ↦ p (e (γ s))) (Icc (t - δ) (t + δ)) := fun s hs s' hs' hss' ↦
    le_of_tendsto_of_tendsto (hpt s hs) (hpt s' hs') (hmono.mono fun n h ↦ h hs hs' hss')
  have h3 : HasDerivAt (fun s ↦ p (e (γ s))) (p w) t := p.hasFDerivAt.comp_hasDerivAt t hw1
  have hnh : Icc (t - δ) (t + δ) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have h4 : 0 ≤ derivWithin (fun s ↦ p (e (γ s))) (Icc (t - δ) (t + δ)) t := hmonoγ.derivWithin_nonneg
  rw [derivWithin_of_mem_nhds hnh, h3.deriv] at h4
  exact absurd hp2 (not_lt.2 h4)

/-- A limit of `C`-causal curves is `C`-causal. -/
theorem IsLipCurve.of_tendsto_const [FiniteDimensional ℝ E] {C : ClosedConeField E M}
    {U V : Set M} {c : ℕ → ℝ → M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ n, IsLipCurve C.withZero V (c n) a b)
    (hlim : ∀ t ∈ Icc a b, Tendsto (fun z : ℕ × ℝ ↦ c z.1 z.2) (atTop ×ˢ 𝓝[Icc a b] t) (𝓝 (γ t)))
    (hγ : ∀ t ∈ Icc a b, LipAt E γ (Icc a b) t) (hU : ∀ t ∈ Icc a b, γ t ∈ U) :
    IsLipCurve C.withZero U γ a b :=
  .of_tendsto (D := fun _ ↦ C) (fun _ _ _ ↦ Subset.rfl) (iInter_subset _ 0) hab hc hlim hγ hU

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A limit of equi-Lipschitz curves is locally Lipschitz. -/
theorem lipAt_of_equiLipschitz {c : ℕ → ℝ → M} {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hcont : ContinuousOn γ s) (hpt : ∀ σ ∈ s, Tendsto (fun n ↦ c n σ) atTop (𝓝 (γ σ)))
    (hequi : ∃ K : ℝ≥0, ∃ N ∈ 𝓝[s] t, ∀ᶠ n in atTop, LipschitzOnWith K (fun σ ↦ chartAt E (γ t) (c n σ)) N) :
    LipAt E γ s t := by
  obtain ⟨K, N, hN, h⟩ := hequi
  set e := chartAt E (γ t)
  have hsrc : ∀ᶠ σ in 𝓝[s] t, γ σ ∈ e.source := hcont t ht (e.open_source.mem_nhds (mem_chart_source E _))
  refine ⟨hcont t ht, K, N ∩ ({σ | γ σ ∈ e.source} ∩ s), inter_mem hN (inter_mem hsrc self_mem_nhdsWithin), ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h1 : ∀ σ ∈ N ∩ ({σ | γ σ ∈ e.source} ∩ s), Tendsto (fun n ↦ e (c n σ)) atTop (𝓝 (e (γ σ))) :=
    fun σ hσ ↦ (e.continuousAt hσ.2.1).tendsto.comp (hpt σ hσ.2.2)
  exact le_of_tendsto ((h1 x hx).dist (h1 y hy)) (h.mono fun n h ↦ h.dist_le_mul x hx.1 y hy.1)

/-- **Lemma 2.12 for equi-Lipschitz curves**: the limit is continuous and the `γ_n` are Lipschitz near each `t` with
a constant independent of `n`, in the chart at `γ t`. -/
theorem IsLipCurve.of_tendsto_of_equiLipschitz [FiniteDimensional ℝ E] {C : ClosedConeField E M}
    {D : ℕ → ClosedConeField E M}
    (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier) (hDC : ⋂ n, (D n).carrier ⊆ C.carrier)
    {U V : Set M} {c : ℕ → ℝ → M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ n, IsLipCurve (D n).withZero V (c n) a b)
    (hlim : ∀ t ∈ Icc a b, Tendsto (fun z : ℕ × ℝ ↦ c z.1 z.2) (atTop ×ˢ 𝓝[Icc a b] t) (𝓝 (γ t)))
    (hcont : ContinuousOn γ (Icc a b))
    (hequi : ∀ t ∈ Icc a b, ∃ K : ℝ≥0, ∃ N ∈ 𝓝[Icc a b] t,
      ∀ᶠ n in atTop, LipschitzOnWith K (fun σ ↦ chartAt E (γ t) (c n σ)) N)
    (hU : ∀ t ∈ Icc a b, γ t ∈ U) : IsLipCurve C.withZero U γ a b :=
  .of_tendsto hD hDC hab hc hlim (fun t ht ↦ lipAt_of_equiLipschitz ht hcont
    (fun σ hσ ↦ (hlim σ hσ).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hσ))) (hequi t ht)) hU

/-- **Lemma 2.12 for open cone fields decreasing to `C`**: `hull (Ω (n+1)) ⊆ Ω n` and `⋂ Ω n ⊆ C`. The velocity of
`γ_n` is in `Ω n` almost everywhere. -/
theorem IsLipCurve.of_tendsto_timelike [FiniteDimensional ℝ E] {C : ClosedConeField E M} {Ω : ℕ → OpenConeField E M}
    (hΩ : ∀ n, (ClosedConeField.hull (Ω (n + 1)).carrier).carrier ⊆ (Ω n).carrier)
    (hΩC : ⋂ n, (Ω n).carrier ⊆ C.carrier)
    {U V : Set M} {c : ℕ → ℝ → M} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hc : ∀ n, IsLipCurve (Ω n).carrier V (c n) a b)
    (hlim : ∀ t ∈ Icc a b, Tendsto (fun z : ℕ × ℝ ↦ c z.1 z.2) (atTop ×ˢ 𝓝[Icc a b] t) (𝓝 (γ t)))
    (hcont : ContinuousOn γ (Icc a b))
    (hequi : ∀ t ∈ Icc a b, ∃ K : ℝ≥0, ∃ N ∈ 𝓝[Icc a b] t,
      ∀ᶠ n in atTop, LipschitzOnWith K (fun σ ↦ chartAt E (γ t) (c n σ)) N)
    (hU : ∀ t ∈ Icc a b, γ t ∈ U) : IsLipCurve C.withZero U γ a b := by
  refine .of_tendsto_of_equiLipschitz (D := fun n ↦ .hull (Ω n).carrier) (V := V) ?_ ?_ hab
    (fun n ↦ (hc n).mono ((ClosedConeField.subset_hull _).trans subset_union_left) Subset.rfl) hlim hcont hequi hU
  · intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ((hΩ _).trans (ClosedConeField.subset_hull _)).trans ih
  · exact fun p hp ↦ hΩC (mem_iInter.2 fun n ↦ hΩ n (mem_iInter.1 hp (n + 1)))

end Causal
