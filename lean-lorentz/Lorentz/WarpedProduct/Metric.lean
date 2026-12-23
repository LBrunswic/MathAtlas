import Lorentz.WarpedProduct.Manifold
import Lorentz.Constraints.Tensor

/-!
# The metric `g_B + r² h` on `B × F`, its regularity and its time orientation

Programme target T-lor-warped-product (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

`g_B` is a Lorentzian metric on `B`, `h` a Riemannian metric on `F` (mathlib's `Bundle.ContMDiffRiemannianMetric`, of any class C^n, `n = 0` included), `r : B → ]0, ∞[`, all continuous.

* `warpedMetric g h r hr hr0`: the `Lorentz.Metric` `g_B + r² h`. `warpedTime h hr hr0 τ`: the time orientation `(T, 0)`, `T` the field of `B`.
* **Regularity.** `warpedMetric_isCkMetric`: C^m when `g_B`, `h` and `r` are. `warpedMetric_isLocallyLipschitz`: locally Lipschitz when `g_B`, `h` and `r` are. Continuous data give a
  `Lorentz.Metric` by construction.
* `IsCkForm`, `IsLocallyLipschitzForm`, `IsLocallyLipschitzInCharts`: these classes for a field of bilinear forms and for a function. For a Lorentzian metric they are the package's
  (`IsCkForm g.val m` is `g.IsCkMetric m` by definition; `isLocallyLipschitzForm_iff`).
* `formIn_warpField`: in a product chart the coefficients are `g_{B,ij}(y) + r(y)² h_{ab}(z)`. Every regularity statement is read off this formula.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `B`, `F` | C¹ manifolds; C² for the locally Lipschitz class, as in its definition. No finite dimension, separation or countability |
| `r > 0` | ✓ carried |
| `h` positive definite | ✓ carried; `isVonNBounded` of mathlib's structure is not used |

## SCOPE (disclosed)

* The transfer of regularity is one way: that the data are as regular as `g_B + r² h` is not proved.
* C^m for `m ≥ 1` is meant on manifolds of class C^{m+1}, as `Metric.IsCkMetric`; the proof does not use it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

namespace WarpedProduct

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type v} [TopologicalSpace B] [ChartedSpace E B]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v'} [TopologicalSpace F] [ChartedSpace E' F]

/-! ### Fields of bilinear forms -/

section Fields

variable (T : ∀ x : B, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)

/-- The field of forms `T` is of class C^n. For the field of a Lorentzian metric this is `Metric.IsCkMetric n`. -/
def IsCkForm [IsManifold 𝓘(ℝ, E) 1 B] (n : ℕ∞ω) : Prop :=
  ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : B ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x (T x))

/-- The field of forms `T` is **locally Lipschitz**: so are its coefficients near the centre of each preferred chart. Meant on a C² manifold, as
`Metric.IsLocallyLipschitz`. -/
def IsLocallyLipschitzForm : Prop :=
  ∀ x₀ : B, ∃ K, ∃ s ∈ 𝓝 (chartAt E x₀ x₀), LipschitzOnWith K (formIn T (chartAt E x₀)) s

variable (E) in
/-- The function `r` is **locally Lipschitz in the charts**: so is `r ∘ e⁻¹` near the centre of each preferred chart `e`. Meant on a C¹ manifold. -/
def IsLocallyLipschitzInCharts (r : B → ℝ) : Prop :=
  ∀ x₀ : B, ∃ K, ∃ s ∈ 𝓝 (chartAt E x₀ x₀), LipschitzOnWith K (fun y ↦ r ((chartAt E x₀).symm y)) s

variable {T} [IsManifold 𝓘(ℝ, E) 1 B]

/-- A field is C^n near `x₀` when its coefficients in the preferred chart at `x₀` are, as functions on the manifold. -/
theorem contMDiffAt_form_iff {n : ℕ∞ω} (x₀ : B) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : B ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x (T x)) x₀ ↔
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n (fun x ↦ formIn T (chartAt E x₀) (chartAt E x₀ x)) x₀ := by
  rw [contMDiffAt_section]
  refine Filter.EventuallyEq.contMDiffAt_iff ?_
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  rw [formIn_chartAt x₀ ((chartAt E x₀).map_source hx), (chartAt E x₀).left_inv hx]

end Fields

/-! ### The form `b + c` on `E × E'` -/

/-- The orthogonal sum `b + c` on `E × E'`. -/
def sumForm (b : E →L[ℝ] E →L[ℝ] ℝ) (c : E' →L[ℝ] E' →L[ℝ] ℝ) : (E × E') →L[ℝ] (E × E') →L[ℝ] ℝ :=
  b.bilinearComp (ContinuousLinearMap.fst ℝ E E') (ContinuousLinearMap.fst ℝ E E') +
    c.bilinearComp (ContinuousLinearMap.snd ℝ E E') (ContinuousLinearMap.snd ℝ E E')

@[simp] theorem sumForm_apply (b : E →L[ℝ] E →L[ℝ] ℝ) (c : E' →L[ℝ] E' →L[ℝ] ℝ) (v w : E × E') :
    sumForm b c v w = b v.1 w.1 + c v.2 w.2 := rfl

theorem contDiff_sumForm {n : ℕ∞ω} :
    ContDiff ℝ n fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E' →L[ℝ] E' →L[ℝ] ℝ) ↦ sumForm p.1 p.2 := by
  have h1 : ContDiff ℝ n fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E' →L[ℝ] E' →L[ℝ] ℝ) ↦ p.1 ∘L ContinuousLinearMap.fst ℝ E E' :=
    contDiff_fst.clm_comp contDiff_const
  have h2 : ContDiff ℝ n fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E' →L[ℝ] E' →L[ℝ] ℝ) ↦ p.2 ∘L ContinuousLinearMap.snd ℝ E E' :=
    contDiff_snd.clm_comp contDiff_const
  exact ((contDiff_const (c := (ContinuousLinearMap.compL ℝ (E × E') E ℝ).flip (ContinuousLinearMap.fst ℝ E E'))).clm_comp h1).add
    ((contDiff_const (c := (ContinuousLinearMap.compL ℝ (E × E') E' ℝ).flip (ContinuousLinearMap.snd ℝ E E'))).clm_comp h2)

/-- `b + ρ² c`, for `b` Lorentzian, `c` positive and `ρ ≠ 0`, is Lorentzian. -/
theorem isLorentzForm_sumForm {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzForm b) {c : E' →L[ℝ] E' →L[ℝ] ℝ} (hs : ∀ v w, c v w = c w v)
    (hc : ∀ v, v ≠ 0 → 0 < c v v) {ρ : ℝ} (hρ : ρ ≠ 0) : IsLorentzForm (sumForm b (ρ ^ 2 • c)) := by
  obtain ⟨t, h1, h2⟩ := hb.signature
  have h0 : ∀ v, 0 ≤ c v v := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hc v hv).le
  have hρ2 : 0 < ρ ^ 2 := by positivity
  refine ⟨fun v w ↦ ?_, (t, 0), by simpa using h1, fun v hv hv0 ↦ ?_⟩
  · simp [hb.symm v.1 w.1, hs v.2 w.2]
  have hv : b t v.1 = 0 := by simpa using hv
  change 0 < b v.1 v.1 + ρ ^ 2 * c v.2 v.2
  by_cases h : v.1 = 0
  · have h3 : v.2 ≠ 0 := fun h' ↦ hv0 (Prod.ext h h')
    rw [h, map_zero, zero_add]
    exact mul_pos hρ2 (hc _ h3)
  · exact add_pos_of_pos_of_nonneg (h2 _ hv h) (mul_nonneg hρ2.le (h0 _))

/-! ### The field `T + r² h` in a product chart -/

section Warp

variable (T : ∀ x : B, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
  (h : ∀ x : F, TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x →L[ℝ] ℝ) (r : B → ℝ)

/-- The field `T + r² h` on `B × F`. -/
def warpField (x : B × F) : TangentSpace 𝓘(ℝ, E × E') x →L[ℝ] TangentSpace 𝓘(ℝ, E × E') x →L[ℝ] ℝ :=
  sumForm (formAt T x.1) (r x.1 ^ 2 • formAt h x.2)

variable [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F]

omit [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] in
theorem dsymm_prod {e : OpenPartialHomeomorph B E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 B)
    {e' : OpenPartialHomeomorph F E'} (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 F) {y : E × E'} (hy : y.1 ∈ e.target) (hy' : y.2 ∈ e'.target)
    (v : E × E') : Metric.dsymm (M := B × F) (e.prod e') y v = (Metric.dsymm e y.1 v.1, Metric.dsymm e' y.2 v.2) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y.1 (Metric.dsymm (E := E) e y.1) :=
    MDifferentiableAt.hasMFDerivAt ((contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt one_ne_zero)
  have h2 : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E') e'.symm y.2 (Metric.dsymm (E := E') e' y.2) :=
    MDifferentiableAt.hasMFDerivAt ((contMDiffAt_symm_of_mem_maximalAtlas he' hy').mdifferentiableAt one_ne_zero)
  have h3 : HasMFDerivAt 𝓘(ℝ, E × E') 𝓘(ℝ, E) (Prod.fst : E × E' → E) y (ContinuousLinearMap.fst ℝ E E') := HasFDerivAt.hasMFDerivAt (f := (Prod.fst : E × E' → E)) hasFDerivAt_fst
  have h4 : HasMFDerivAt 𝓘(ℝ, E × E') 𝓘(ℝ, E') (Prod.snd : E × E' → E') y (ContinuousLinearMap.snd ℝ E E') := HasFDerivAt.hasMFDerivAt (f := (Prod.snd : E × E' → E')) hasFDerivAt_snd
  have h5 := hasMFDerivAt_prodMk (h1.comp y h3) (h2.comp y h4)
  exact congrArg (fun L : (E × E') →L[ℝ] (E × E') ↦ L v) h5.mfderiv

omit [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] in
/-- **The coefficients of `T + r² h` in a product chart.** -/
theorem formIn_warpField {e : OpenPartialHomeomorph B E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 B)
    {e' : OpenPartialHomeomorph F E'} (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 F) {y : E × E'} (hy : y.1 ∈ e.target) (hy' : y.2 ∈ e'.target) :
    formIn (warpField T h r) (e.prod e') y = sumForm (formIn T e y.1) (r (e.symm y.1) ^ 2 • formIn h e' y.2) := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [formIn_apply, dsymm_prod he he' hy hy', dsymm_prod he he' hy hy']
  rfl

theorem formIn_warpField_chartAt (x₀ : B × F) {y : E × E'} (hy : y ∈ (chartAt (E × E') x₀).target) :
    formIn (warpField T h r) (chartAt (E × E') x₀) y =
      sumForm (formIn T (chartAt E x₀.1) y.1) (r ((chartAt E x₀.1).symm y.1) ^ 2 • formIn h (chartAt E' x₀.2) y.2) := by
  rw [chartAt_prod] at hy ⊢
  rw [OpenPartialHomeomorph.prod_target] at hy
  exact formIn_warpField T h r (IsManifold.chart_mem_maximalAtlas x₀.1) (IsManifold.chart_mem_maximalAtlas x₀.2) hy.1 hy.2

/-- `(b, ρ, c) ↦ b + ρ² c`. -/
def warpMap (p : ((E →L[ℝ] E →L[ℝ] ℝ) × ℝ) × (E' →L[ℝ] E' →L[ℝ] ℝ)) : (E × E') →L[ℝ] (E × E') →L[ℝ] ℝ := sumForm p.1.1 (p.1.2 ^ 2 • p.2)

theorem contDiff_warpMap {n : ℕ∞ω} : ContDiff ℝ n (warpMap (E := E) (E' := E')) := by
  have h1 : ContDiff ℝ n fun p : ((E →L[ℝ] E →L[ℝ] ℝ) × ℝ) × (E' →L[ℝ] E' →L[ℝ] ℝ) ↦ p.1.1 := contDiff_fst.fst
  have h2 : ContDiff ℝ n fun p : ((E →L[ℝ] E →L[ℝ] ℝ) × ℝ) × (E' →L[ℝ] E' →L[ℝ] ℝ) ↦ p.1.2 ^ 2 := contDiff_fst.snd.pow 2
  have h3 : ContDiff ℝ n fun p : ((E →L[ℝ] E →L[ℝ] ℝ) × ℝ) × (E' →L[ℝ] E' →L[ℝ] ℝ) ↦ p.1.2 ^ 2 • p.2 := h2.smul contDiff_snd
  have h4 := (contDiff_sumForm (E := E) (E' := E') (n := n)).comp (h1.prodMk h3)
  exact h4

variable {T h r}

/-- **`T + r² h` is C^n when `T`, `h` and `r` are.** No regularity of `B` and `F` beyond C¹ is asked. -/
theorem IsCkForm.warpField {n : ℕ∞ω} (hT : IsCkForm T n) (hh : IsCkForm h n) (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n r) :
    IsCkForm (warpField T h r) n := fun x₀ ↦ by
  refine (contMDiffAt_form_iff x₀).2 ?_
  have h1 := ((contMDiffAt_form_iff x₀.1).1 (hT x₀.1)).comp_of_eq (contMDiff_fst (E := E) (E' := E') (B := B) (F := F) x₀) rfl
  have h2 := ((contMDiffAt_form_iff x₀.2).1 (hh x₀.2)).comp_of_eq (contMDiff_snd (E := E) (E' := E') (B := B) (F := F) x₀) rfl
  have h3 := (hr x₀.1).comp_of_eq (contMDiff_fst (E := E) (E' := E') (B := B) (F := F) x₀) rfl
  have h4 : ContMDiffAt 𝓘(ℝ, E × E') 𝓘(ℝ, (E × E') →L[ℝ] (E × E') →L[ℝ] ℝ) n
      (fun x : B × F ↦ warpMap ((formIn T (chartAt E x₀.1) (chartAt E x₀.1 x.1), r x.1), formIn h (chartAt E' x₀.2) (chartAt E' x₀.2 x.2))) x₀ :=
    ((contDiff_warpMap (E := E) (E' := E') (n := n)).contMDiff.contMDiffAt).comp x₀ ((h1.prodMk_space h3).prodMk_space h2)
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E × E') x₀).open_source.mem_nhds (mem_chart_source (E × E') x₀)] with x hx
  rw [formIn_warpField_chartAt T h r x₀ ((chartAt (E × E') x₀).map_source hx)]
  have hx' : x.1 ∈ (chartAt E x₀.1).source := hx.1
  have h5 : (chartAt E x₀.1).symm (chartAt (E × E') x₀ x).1 = x.1 := (chartAt E x₀.1).left_inv hx'
  rw [h5]
  rfl

private theorem lip_prod {X X' Y Y' : Type*} [PseudoMetricSpace X] [PseudoMetricSpace X'] [PseudoMetricSpace Y] [PseudoMetricSpace Y'] {f : X → Y} {f' : X' → Y'}
    {x : X × X'} (hf : ∃ K, ∃ s ∈ 𝓝 x.1, LipschitzOnWith K f s) (hf' : ∃ K, ∃ s ∈ 𝓝 x.2, LipschitzOnWith K f' s) :
    ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K (fun z : X × X' ↦ (f z.1, f' z.2)) s := by
  obtain ⟨K, s, hs, hK⟩ := hf
  obtain ⟨L, t, ht, hL⟩ := hf'
  refine ⟨max (K * 1) (L * 1), s ×ˢ t, prod_mem_nhds hs ht, ?_⟩
  exact (hK.comp LipschitzWith.prod_fst.lipschitzOnWith fun z hz ↦ hz.1).prodMk (hL.comp LipschitzWith.prod_snd.lipschitzOnWith fun z hz ↦ hz.2)

private theorem lip_comp' {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] {f : X → Y} {φ : Y → Z} {x : X}
    (hf : ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s) (hφ : ∃ K, ∃ s ∈ 𝓝 (f x), LipschitzOnWith K φ s) :
    ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K (φ ∘ f) s := by
  obtain ⟨K, s, hs, hK⟩ := hf
  obtain ⟨L, t, ht, hL⟩ := hφ
  have hc := (hK.continuousOn x (mem_of_mem_nhds hs)).continuousAt hs
  exact ⟨L * K, s ∩ f ⁻¹' t, inter_mem hs (hc ht), hL.comp (hK.mono inter_subset_left) fun z hz ↦ hz.2⟩

/-- **`T + r² h` is locally Lipschitz when `T`, `h` and `r` are.** -/
theorem IsLocallyLipschitzForm.warpField (hT : IsLocallyLipschitzForm T) (hh : IsLocallyLipschitzForm h) (hr : IsLocallyLipschitzInCharts E r) :
    IsLocallyLipschitzForm (warpField T h r) := fun x₀ ↦ by
  have h1 : ∃ K, ∃ s ∈ 𝓝 (chartAt E x₀.1 x₀.1), LipschitzOnWith K
      (fun y ↦ (formIn T (chartAt E x₀.1) y, r ((chartAt E x₀.1).symm y))) s := by
    obtain ⟨K, s, hs, hK⟩ := hT x₀.1
    obtain ⟨L, t, ht, hL⟩ := hr x₀.1
    exact ⟨max K L, s ∩ t, inter_mem hs ht, (hK.mono inter_subset_left).prodMk (hL.mono inter_subset_right)⟩
  obtain ⟨K, s, hs', hK⟩ := lip_comp' (lip_prod (x := chartAt (E × E') x₀ x₀) h1 (hh x₀.2)) (contDiff_warpMap (E := E) (E' := E') (n := 1)).contDiffAt.exists_lipschitzOnWith
  refine ⟨K, s ∩ (chartAt (E × E') x₀).target, inter_mem hs' ((chartAt (E × E') x₀).open_target.mem_nhds (mem_chart_target _ x₀)),
    fun y hy z hz ↦ ?_⟩
  rw [formIn_warpField_chartAt T h r x₀ hy.2, formIn_warpField_chartAt T h r x₀ hz.2]
  exact hK hy.1 hz.1

end Warp

/-! ### The metric and its time orientation -/

section Metric

variable [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F]

/-- `IsLocallyLipschitzForm` is `Metric.IsLocallyLipschitz` for the field of a Lorentzian metric. -/
theorem isLocallyLipschitzForm_iff [IsManifold 𝓘(ℝ, E) 2 B] (g : Metric E B) : IsLocallyLipschitzForm g.val ↔ g.IsLocallyLipschitz := by
  refine forall_congr' fun x₀ ↦ exists_congr fun K ↦ ?_
  have h : ∀ y ∈ (chartAt E x₀).target, formIn g.val (chartAt E x₀) y = g.coord x₀ y := fun y hy ↦ g.coordIn_chartAt x₀ hy
  have ht := (chartAt E x₀).open_target.mem_nhds (mem_chart_target E x₀)
  constructor
  · rintro ⟨s, hs, hK⟩
    refine ⟨s ∩ (chartAt E x₀).target, inter_mem hs ht, fun y hy z hz ↦ ?_⟩
    rw [← h y hy.2, ← h z hz.2]
    exact hK hy.1 hz.1
  · rintro ⟨s, hs, hK⟩
    refine ⟨s ∩ (chartAt E x₀).target, inter_mem hs ht, fun y hy z hz ↦ ?_⟩
    rw [h y hy.2, h z hz.2]
    exact hK hy.1 hz.1

/-- A C¹ field on a C¹ manifold is locally Lipschitz. -/
theorem IsCkForm.isLocallyLipschitzForm {T : ∀ x : B, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hT : IsCkForm T 1) :
    IsLocallyLipschitzForm T := fun x₀ ↦ by
  have h1 := (contMDiffAt_form_iff x₀).1 (hT x₀)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (chartAt E x₀).symm (chartAt E x₀ x₀) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) (mem_chart_target E x₀)
  have h3 := contMDiffAt_iff_contDiffAt.1 (h1.comp_of_eq h2 ((chartAt E x₀).left_inv (mem_chart_source E x₀)))
  refine (h3.congr_of_eventuallyEq ?_).exists_lipschitzOnWith
  filter_upwards [(chartAt E x₀).open_target.mem_nhds (mem_chart_target E x₀)] with y hy
  simp only [Function.comp_apply, (chartAt E x₀).right_inv hy]

/-- A C¹ function on a C¹ manifold is locally Lipschitz in the charts. -/
theorem isLocallyLipschitzInCharts_of_contMDiff {r : B → ℝ} (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 r) : IsLocallyLipschitzInCharts E r := fun x₀ ↦ by
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (chartAt E x₀).symm (chartAt E x₀ x₀) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) (mem_chart_target E x₀)
  exact (contMDiffAt_iff_contDiffAt.1 ((hr _).comp _ h2)).exists_lipschitzOnWith

omit [NormedSpace ℝ E] in
/-- On an open set of a vector space, a function that is locally Lipschitz there is so in the charts. -/
theorem isLocallyLipschitzInCharts_opens {U : Opens E} {r : E → ℝ} (hr : LocallyLipschitzOn (U : Set E) r) :
    IsLocallyLipschitzInCharts E (fun x : U ↦ r x) := fun x₀ ↦ by
  obtain ⟨K, s, hs, hK⟩ := (locallyLipschitzOn_iff_of_isOpen U.isOpen).1 hr x₀.1 x₀.2
  refine ⟨K, s ∩ (chartAt E x₀).target, inter_mem hs ((chartAt E x₀).open_target.mem_nhds (mem_chart_target E x₀)), fun y hy z hz ↦ ?_⟩
  have h : ∀ y ∈ (chartAt E x₀).target, ((chartAt E x₀).symm y).1 = y := fun y hy ↦ (chartAt E x₀).right_inv hy
  change edist (r ((chartAt E x₀).symm y).1) (r ((chartAt E x₀).symm z).1) ≤ _
  rw [h y hy.2, h z hz.2]
  exact hK hy.1 hz.1

omit [NormedSpace ℝ E] in
/-- The same for a function on the vector space itself. -/
theorem isLocallyLipschitzInCharts_space {r : E → ℝ} (hr : LocallyLipschitz r) : IsLocallyLipschitzInCharts E r := hr

variable {n : ℕ∞ω} (g : Metric E B) (h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)) (r : B → ℝ)
  (hr : Continuous r) (hr0 : ∀ b, 0 < r b)

omit hr hr0 in
theorem isLorentzForm_warpField {r : B → ℝ} {x : B × F} (hx : r x.1 ≠ 0) :
    IsLorentzForm (sumForm (formAt g.val x.1) (r x.1 ^ 2 • formAt h.inner x.2)) :=
  isLorentzForm_sumForm (E := E) (E' := E') (g.isLorentzForm_form x.1) (c := formAt h.inner x.2) (h.symm x.2) (h.pos x.2) hx

/-- **The warped product `g_B + r² h`** on `B × F`: `g_B` a Lorentzian metric on `B`, `h` a Riemannian metric on `F` (mathlib's type, of any class C^n,
`n = 0` included), `r : B → ]0, ∞[`, all continuous. -/
def warpedMetric : Metric (E × E') (B × F) where
  val := warpField g.val h.inner r
  symm x := (isLorentzForm_warpField g h (hr0 x.1).ne').symm
  signature x := (isLorentzForm_warpField g h (hr0 x.1).ne').signature
  contMDiff_zero := IsCkForm.warpField (n := 0) g.contMDiff_zero (h.contMDiff.of_le (by simp)) (contMDiff_zero_iff.2 hr)

theorem warpedMetric_val (x : B × F) (v w : E × E') : (warpedMetric g h r hr hr0).val x v w =
    g.val x.1 (v.1 : E) (w.1 : E) + r x.1 ^ 2 * h.inner x.2 (v.2 : E') (w.2 : E') := rfl

variable {g h r}

/-- **`g_B + r² h` is of class C^m when `g_B`, `h` and `r` are.** -/
theorem warpedMetric_isCkMetric {m : ℕ∞ω} (hg : g.IsCkMetric m) (hh : IsCkForm h.inner m) (hrm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m r) :
    (warpedMetric g h r hr hr0).IsCkMetric m :=
  IsCkForm.warpField hg hh hrm

/-- **`g_B + r² h` is locally Lipschitz when `g_B`, `h` and `r` are.** -/
theorem warpedMetric_isLocallyLipschitz [IsManifold 𝓘(ℝ, E) 2 B] [IsManifold 𝓘(ℝ, E') 2 F] (hg : g.IsLocallyLipschitz)
    (hh : IsLocallyLipschitzForm h.inner) (hrL : IsLocallyLipschitzInCharts E r) : (warpedMetric g h r hr hr0).IsLocallyLipschitz :=
  (isLocallyLipschitzForm_iff _).1 (((isLocallyLipschitzForm_iff g).2 hg).warpField hh hrL)

omit [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] in
theorem mfderiv_chart_prod [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] (x₀ : B × F) {x : B × F} (hx : x ∈ (chartAt (E × E') x₀).source) (v : E × E') :
    (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E') (chartAt (E × E') x₀) x v : E × E') =
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀.1) x.1 v.1 : E), (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (chartAt E' x₀.2) x.2 v.2 : E')) := by
  have hx1 : x.1 ∈ (chartAt E x₀.1).source := hx.1
  have hx2 : x.2 ∈ (chartAt E' x₀.2).source := hx.2
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀.1) x.1 _ :=
    MDifferentiableAt.hasMFDerivAt ((contMDiffAt_of_mem_maximalAtlas (n := 1) (IsManifold.chart_mem_maximalAtlas x₀.1) hx1).mdifferentiableAt one_ne_zero)
  have h2 : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E') (chartAt E' x₀.2) x.2 _ :=
    MDifferentiableAt.hasMFDerivAt ((contMDiffAt_of_mem_maximalAtlas (n := 1) (IsManifold.chart_mem_maximalAtlas x₀.2) hx2).mdifferentiableAt one_ne_zero)
  have h5 := hasMFDerivAt_prodMk_space (h1.comp x (hasMFDerivAt_fst (E := E) (E' := E') x)) (h2.comp x (hasMFDerivAt_snd (E := E) (E' := E') x))
  exact congrArg (fun L : (E × E') →L[ℝ] (E × E') ↦ L v) h5.mfderiv

set_option backward.isDefEq.respectTransparency false in
/-- A vector field is continuous when its coordinates in the preferred charts are, at the centres. -/
theorem continuous_field_iff (X : ∀ x : B, TangentSpace 𝓘(ℝ, E) x) : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) B)) ↔
    ∀ x₀, ContinuousAt (fun x ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x (X x) : E)) x₀ := by
  rw [continuous_iff_continuousAt]
  refine forall_congr' fun x₀ ↦ ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine (and_iff_right continuousAt_id).trans (continuousAt_congr ?_)
  filter_upwards [(chartAt E x₀).open_source.mem_nhds (mem_chart_source E x₀)] with x hx
  have h2 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) hx
  have h3 := congrArg (fun L ↦ L (X x)) h2
  have hb : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by simpa using hx
  simp only [Trivialization.continuousLinearMapAt_apply] at h3
  rw [Trivialization.linearMapAt_apply, if_pos hb] at h3
  exact h3

variable (h) in
/-- **The time orientation of `B` on the warped product**: the field `(T, 0)`. -/
def warpedTime (τ : TimeOrientation g) : TimeOrientation (warpedMetric g h r hr hr0) where
  field x := ((τ.field x.1 : E), (0 : E'))
  continuous_field := by
    refine (continuous_field_iff _).2 fun x₀ ↦ ?_
    have h1 := ((continuous_field_iff _).1 τ.continuous_field x₀.1).comp_of_eq (f := (Prod.fst : B × F → B)) continuous_fst.continuousAt rfl
    refine (h1.prodMk (continuousAt_const (y := (0 : E')))).congr ?_
    filter_upwards [(chartAt (E × E') x₀).open_source.mem_nhds (mem_chart_source (E × E') x₀)] with x hx
    rw [mfderiv_chart_prod x₀ hx]
    exact Prod.ext rfl (map_zero (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (chartAt E' x₀.2) x.2)).symm
  timelike x := by
    change g.val x.1 (τ.field x.1) (τ.field x.1) + r x.1 ^ 2 * formAt h.inner x.2 (0 : E') (0 : E') < 0
    rw [map_zero, mul_zero, add_zero]
    exact τ.timelike x.1

theorem warpedTime_field (τ : TimeOrientation g) (x : B × F) : ((warpedTime h hr hr0 τ).field x : E × E') = (τ.field x.1, 0) := rfl

end Metric

end WarpedProduct
end Lorentz
