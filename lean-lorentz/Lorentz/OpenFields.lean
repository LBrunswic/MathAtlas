import Lorentz.MetricRegularity
import Causal.GluingCausality
import Causal.NestedCausalities
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Metrics on open sets of a vector space, restriction to an open subset, nested cones

No paper label. Target T-lor-open-fields (`docs/DESIGN.md`, § 5): the metric field `g(u, du)` of a
quasilinear equation is a function on an open `U ⊆ E` with values in bilinear forms, and
`U : Opens E` is a manifold by mathlib's charted space on an open subset.

1. **Functions are metrics.** `Metric.ofForm U G` (`G : U → …`), `Metric.ofFormOn U G`
   (`G : E → …`, read on `U`), `Metric.ofFormSpace G` (on the manifold `E` itself), for a continuous
   `G` with values in Lorentzian forms (`IsLorentzForm`). Every metric on `U` is one
   (`Metric.eq_ofForm`). It is C^n, or locally Lipschitz, if and only if the function is:
   `Metric.ofFormOn_isCkMetric_iff` (`ContDiffOn ℝ n G U`),
   `Metric.ofFormOn_isLocallyLipschitz_iff` (`LocallyLipschitzOn U G`), and the variants for the
   other two. Continuous timelike functions are the time orientations: `TimeOrientation.ofField`,
   `ofFieldOn`, `ofFieldSpace`, `eq_ofField`.
2. **Restriction to `W : Opens M`.** `Metric.restrict`, `TimeOrientation.restrict`; C^n and locally
   Lipschitz metrics restrict to such (`Metric.IsCkMetric.restrict`,
   `Metric.IsLocallyLipschitz.restrict`; exact forms `Metric.restrict_isCkMetric_iff`,
   `Metric.restrict_isLocallyLipschitz_iff`). The relations of the manifold `W` are those of `M`:
   `TimeOrientation.restrict_precausality_le_iff`, `restrict_precausality_lt_iff`. In lean-causal's
   terms the causality of `W` is `(C.restrict W).toSubtype` (`TimeOrientation.restrict_causality`)
   and `Causal.GluedCausality.onOpen` (`TimeOrientation.restrict_gluedCausality`).
3. **Nested cones.** If at the points of `W` every future causal vector of `g₁` is one of `g₂`, then
   `≤_U` and `≪_U` are nested for `U ⊆ W` (`TimeOrientation.precausality_le_of_cones`,
   `precausality_lt_of_cones`), and `Causal.Causality.CurveNestedOn` holds on `W`
   (`curveNestedOn_of_cones`). `precausality_eq_or_lt_of_cones` is the strict case,
   `isFutureCausal_of_isCausalVector` a criterion for the hypothesis, and
   `precausality_of_cones_opens` compares a metric given on `W` alone with one of `M`.

Instances: the `(t, r)` plane of the Schwarzschild exterior, `-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr²` on
`r > 2m` (`schw_instance`), whose relations are inside Minkowski's (`schwTime_nested`); and
`-(1 + |x|) dt² + dx²`, locally Lipschitz and not C¹
(`kinkMetric_isLocallyLipschitz_not_isCkMetric`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `E` finite-dimensional | ⚠ weakened: not used |
| the metric is C¹ or Lipschitz, for the restriction and the comparison | ⚠ weakened: continuous |
| the manifold is C², for `IsLocallyLipschitz` | ✓ carried (part of its definition) |
| nested timelike cones, for `≪` | ⚠ weakened: follows from nested causal cones |

## SCOPE (disclosed)

* The comparison is of future cones: it asks for compatible time orientations. Nesting of the
  *inextensible* curves (`Causal.Causality.InextensibleNestedOn`) is not proved here.
* `schwMetric` is the two-dimensional metric of the plane `(t, r)`, not the spacetime of dimension
  `d + 1`; that its relations are those of the spacetime restricted to that plane is not claimed.
* A causality of the manifold `W` is not extended to a causality of `M` here. lean-causal's
  `Causal.LocalCausality.extend` does it from a `LocalCausality W`, but the bridge from a
  `Causal.Causality` of the manifold `W` to a `LocalCausality W` is **missing**, here and in the
  pin. It is being added to lean-causal, as `Causal.LocalCausality.ofOpens`. A comparison on `W` of
  two metrics given on different open sets needs it (T-loc-quasilinear-nesting).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Relation Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ## The tangent bundle of an open subset -/

section Bundle

omit [NormedSpace ℝ E] in
/-- Near a point of `W` the inverse chart of `W` is that of `M`. -/
theorem chartAt_opens_symm_eventuallyEq {W : Opens M} (x z : W)
    (hz : z.1 ∈ (chartAt E x.1).source) :
    (fun y ↦ ((chartAt E x).symm y).1) =ᶠ[𝓝 (chartAt E x.1 z.1)] (chartAt E x.1).symm := by
  have hx : (chartAt E x) = (chartAt E x.1).subtypeRestr ⟨x⟩ := rfl
  have ht : (chartAt E x).target ∈ 𝓝 (chartAt E x.1 z.1) :=
    (chartAt E x).open_target.mem_nhds ((chartAt E x.1).map_subtype_source ⟨x⟩ hz)
  filter_upwards [ht] with y hy
  exact ((chartAt E x.1).subtypeRestr_symm_eqOn ⟨x⟩ hy).symm

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- The changes of coordinates of the tangent bundle of `W` are those of `M`. -/
theorem coordChange_opens {W : Opens M} (x y z : W) (hz : z.1 ∈ (chartAt E x.1).source) :
    (tangentBundleCore 𝓘(ℝ, E) W).coordChange (achart E x) (achart E y) z =
      (tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E x.1) (achart E y.1) z.1 := by
  rw [tangentBundleCore_coordChange_achart, tangentBundleCore_coordChange_achart]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  refine Filter.EventuallyEq.fderiv_eq (f₁ := _) (f := _) (x := chartAt E x.1 z.1) ?_
  filter_upwards [chartAt_opens_symm_eventuallyEq x z hz] with y' hy'
  change chartAt E y.1 ((chartAt E x).symm y').1 = chartAt E y.1 ((chartAt E x.1).symm y')
  rw [hy']

set_option backward.isDefEq.respectTransparency false in
theorem trivializationAt_form_apply (x₀ x : M) (hx : x ∈ (chartAt E x₀).source)
    (B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (v w : E) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀ ⟨x, B⟩).2 v w =
      B ((tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E x₀) (achart E x) x v)
        ((tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E x₀) (achart E x) x w) := by
  have h := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, E)) hx
  have hb : x ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀).baseSet := by simpa using hx
  have hD : ∀ u : E, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm x u =
      (tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E x₀) (achart E x) x u :=
    fun u ↦ congrArg (fun L ↦ L u) h
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
  simp
  rw [Trivialization.linearMapAt_apply, if_pos hb, hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivialization.symmL_apply]
  rw [hD, hD]
  simp

/-- A field of bilinear forms. -/
abbrev formSection (B : M → E →L[ℝ] E →L[ℝ] ℝ) (x : M) :
    TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :=
  TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x (B x)

/-- The coordinates of a form at a point of `W` are its coordinates in `M`. -/
theorem trivializationAt_form_opens {W : Opens M} (x₀ x : W) (hx : x.1 ∈ (chartAt E x₀.1).source)
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : W ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀ ⟨x, B⟩).2 =
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀.1
        ⟨x.1, B⟩).2 := by
  have hx' : x ∈ (chartAt E x₀).source := by
    rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]; exact hx
  ext v w
  refine (trivializationAt_form_apply x₀ x hx' B v w).trans
    (Eq.trans ?_ (trivializationAt_form_apply x₀.1 x.1 hx B v w).symm)
  rw [coordChange_opens x₀ x x hx]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem trivializationAt_form_model (x₀ x : E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀
        ⟨x, B⟩).2 = B := by
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

theorem trivializationAt_form_opens_model {U : Opens E} (x₀ x : U) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : U ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀
        ⟨x, B⟩).2 = B :=
  (trivializationAt_form_opens x₀ x (mem_univ _) B).trans (trivializationAt_form_model x₀.1 x.1 B)

/-- A field of bilinear forms is C^n at a point of `W` as a section over `W` exactly when it is
over `M`. -/
theorem contMDiffAt_formSection_opens {W : Opens M} (B : M → E →L[ℝ] E →L[ℝ] ℝ) (n : ℕ∞ω)
    (x₀ : W) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
        (formSection fun x : W ↦ B x) x₀ ↔
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (formSection B) x₀.1 := by
  rw [contMDiffAt_section, contMDiffAt_section, ← contMDiffAt_subtype_iff (U := W)]
  refine Filter.EventuallyEq.contMDiffAt_iff ?_
  have h : ∀ᶠ x : W in 𝓝 x₀, x.1 ∈ (chartAt E x₀.1).source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((chartAt E x₀.1).open_source.mem_nhds (mem_chart_source E x₀.1))
  filter_upwards [h] with x hx
  exact trivializationAt_form_opens x₀ x hx (B x)

theorem contMDiffAt_formSection_model (B : E → E →L[ℝ] E →L[ℝ] ℝ) (n : ℕ∞ω) (x₀ : E) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (formSection B) x₀ ↔
      ContDiffAt ℝ n B x₀ := by
  rw [contMDiffAt_section, ← contMDiffAt_iff_contDiffAt]
  exact Filter.EventuallyEq.contMDiffAt_iff
    (Eventually.of_forall fun x ↦ trivializationAt_form_model x₀ x (B x))

/-- Over an open subset `U` of a vector space, a function with values in bilinear forms is a C^n
section exactly when it is a C^n function. -/
theorem contMDiffAt_formSection_opens_model {U : Opens E} (B : U → E →L[ℝ] E →L[ℝ] ℝ) (n : ℕ∞ω)
    (x₀ : U) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (formSection B) x₀ ↔
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n B x₀ := by
  rw [contMDiffAt_section]
  exact Filter.EventuallyEq.contMDiffAt_iff
    (Eventually.of_forall fun x ↦ trivializationAt_form_opens_model x₀ x (B x))

/-- A vector field is C^n at a point of `W` as a section over `W` exactly when it is over `M`. -/
theorem contMDiffAt_field_opens {W : Opens M} (X : M → E) (n : ℕ∞ω) (x₀ : W) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
        (fun x : W ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) W)) x₀ ↔
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
        (fun x : M ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) x₀.1 := by
  refine (contMDiffAt_section (E := TangentSpace 𝓘(ℝ, E)) x₀).trans
    (Iff.trans ?_ (contMDiffAt_section (E := TangentSpace 𝓘(ℝ, E)) x₀.1).symm)
  rw [← contMDiffAt_subtype_iff (U := W)]
  refine Filter.EventuallyEq.contMDiffAt_iff (Eventually.of_forall fun x ↦ ?_)
  exact congrArg (fun L ↦ L (X x)) (coordChange_opens x x₀ x (mem_chart_source E x.1))

/-- Over an open subset of `E` a vector field is a C^n section exactly when it is a C^n function. -/
theorem contMDiffAt_field_opens_model {U : Opens E} (X : U → E) (n : ℕ∞ω) (x₀ : U) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
        (fun x : U ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) U)) x₀ ↔
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n X x₀ := by
  refine (contMDiffAt_section (E := TangentSpace 𝓘(ℝ, E)) x₀).trans ?_
  refine Filter.EventuallyEq.contMDiffAt_iff (Eventually.of_forall fun x ↦ ?_)
  refine (congrArg (fun L ↦ L (X x))
    (coordChange_opens x x₀ x (mem_chart_source E x.1))).trans ?_
  rw [tangentBundleCore_coordChange_model_space]
  rfl

end Bundle

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-! ## 1. Metrics given by functions -/

/-- `B` is a **Lorentzian form** on `E`: symmetric, of signature `(-, +, …, +)` as in
`Lorentz.Metric`. -/
structure IsLorentzForm (B : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  symm : ∀ v w, B v w = B w v
  signature : ∃ t, B t t < 0 ∧ ∀ v, B t v = 0 → v ≠ 0 → 0 < B v v

namespace Metric

theorem isLorentzForm_form (g : Metric E M) (x : M) : IsLorentzForm (g.form x) :=
  ⟨g.symm x, g.signature x⟩

@[ext] theorem ext_form {g h : Metric E M} (H : ∀ x, g.form x = h.form x) : g = h := by
  cases g; cases h
  congr
  exact funext H

/-- **The metric of a function on an open set** `U` of `E` with values in Lorentzian forms. -/
def ofForm (U : Opens E) (G : U → E →L[ℝ] E →L[ℝ] ℝ) (hL : ∀ x, IsLorentzForm (G x))
    (hG : Continuous G) : Metric E U where
  val x := G x
  symm x := (hL x).symm
  signature x := (hL x).signature
  contMDiff_zero x := (contMDiffAt_formSection_opens_model G 0 x).2
    (contMDiff_zero_iff.2 hG x)

/-- The same for a function on `E`, of which only the values on `U` are read. -/
def ofFormOn (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hL : ∀ x ∈ U, IsLorentzForm (G x))
    (hG : ContinuousOn G U) : Metric E U :=
  ofForm U (fun x ↦ G x) (fun x ↦ hL x x.2) (continuousOn_iff_continuous_restrict.1 hG)

/-- The metric of a function on the whole of `E`, on the manifold `E` itself. -/
def ofFormSpace (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hL : ∀ x, IsLorentzForm (G x))
    (hG : Continuous G) : Metric E E where
  val x := G x
  symm x := (hL x).symm
  signature x := (hL x).signature
  contMDiff_zero x := (contMDiffAt_formSection_model G 0 x).2 (contDiff_zero.2 hG).contDiffAt

section OfForm

variable {U : Opens E}

@[simp] theorem form_ofForm (G : U → E →L[ℝ] E →L[ℝ] ℝ) (hL) (hG) (x : U) :
    (ofForm U G hL hG).form x = G x := rfl

@[simp] theorem form_ofFormOn (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hL) (hG) (x : U) :
    (ofFormOn U G hL hG).form x = G x := rfl

@[simp] theorem form_ofFormSpace (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hL) (hG) (x : E) :
    (ofFormSpace G hL hG).form x = G x := rfl

/-- **A metric on an open set of `E` is of class C^n if and only if its function is.** -/
theorem isCkMetric_iff_contMDiff_form (g : Metric E U) (n : ℕ∞ω) :
    g.IsCkMetric n ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n g.form :=
  forall_congr' fun x ↦ contMDiffAt_formSection_opens_model g.form n x

/-- The same for a metric on `E` itself. -/
theorem isCkMetric_iff_contDiff_form (g : Metric E E) (n : ℕ∞ω) :
    g.IsCkMetric n ↔ ContDiff ℝ n g.form :=
  (forall_congr' fun x ↦ contMDiffAt_formSection_model g.form n x).trans
    contDiff_iff_contDiffAt.symm

/-- The function of a metric on an open set of `E` is continuous. -/
theorem continuous_form (g : Metric E U) : Continuous g.form :=
  contMDiff_zero_iff.1 ((g.isCkMetric_iff_contMDiff_form 0).1 g.isCkMetric_zero)

/-- **Every metric on an open set of `E` is the metric of a function.** -/
theorem eq_ofForm (g : Metric E U) :
    g = ofForm U g.form g.isLorentzForm_form g.continuous_form := rfl

theorem ofForm_isCkMetric_iff (G : U → E →L[ℝ] E →L[ℝ] ℝ) (hL) (hG) (n : ℕ∞ω) :
    (ofForm U G hL hG).IsCkMetric n ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n G :=
  isCkMetric_iff_contMDiff_form _ n

/-- **The metric of `G` on `U` is of class C^n if and only if `G` is C^n on `U`.** -/
theorem ofFormOn_isCkMetric_iff (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hL) (hG) (n : ℕ∞ω) :
    (ofFormOn U G hL hG).IsCkMetric n ↔ ContDiffOn ℝ n G U := by
  rw [isCkMetric_iff_contMDiff_form, U.isOpen.contDiffOn_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · exact contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U)).1 (h ⟨x, hx⟩))
  · exact contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2 (h x.2))

theorem ofFormSpace_isCkMetric_iff (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hL) (hG) (n : ℕ∞ω) :
    (ofFormSpace G hL hG).IsCkMetric n ↔ ContDiff ℝ n G :=
  isCkMetric_iff_contDiff_form _ n

/-- The coordinates of a metric on `U` in the preferred charts are the values of its function. -/
theorem coord_opens_model (g : Metric E U) (x₀ : U) {y : E} (hy : y ∈ U) :
    g.coord x₀ y = g.form ⟨y, hy⟩ := by
  have h : (chartAt E x₀).symm y = ⟨y, hy⟩ := by
    have hs : (⟨y, hy⟩ : U) ∈ (chartAt E x₀).source := by
      rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]; trivial
    exact (chartAt E x₀).left_inv hs
  unfold coord
  rw [h]
  exact trivializationAt_form_opens_model x₀ ⟨y, hy⟩ (g.form ⟨y, hy⟩)

/-- The same for a metric on `E` itself. -/
theorem coord_model (g : Metric E E) (x₀ y : E) : g.coord x₀ y = g.form y :=
  trivializationAt_form_model x₀ y (g.form y)

/-- **A metric on an open set of `E` is locally Lipschitz if and only if its function is.** -/
theorem isLocallyLipschitz_iff_form (g : Metric E U) :
    g.IsLocallyLipschitz ↔ LocallyLipschitz g.form := by
  refine forall_congr' fun x₀ ↦ exists_congr fun K ↦ ?_
  change (∃ s ∈ 𝓝 x₀.1, _) ↔ _
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨Subtype.val ⁻¹' s, continuous_subtype_val.continuousAt.preimage_mem_nhds hs, ?_⟩
    intro a ha b hb
    have := h ha hb
    rwa [g.coord_opens_model x₀ a.2, g.coord_opens_model x₀ b.2] at this
  · rintro ⟨t, ht, h⟩
    refine ⟨Subtype.val '' t, U.isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds.2 ht, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [g.coord_opens_model x₀ a.2, g.coord_opens_model x₀ b.2]
    exact h ha hb

/-- The same for a metric on `E` itself. -/
theorem isLocallyLipschitz_iff_form_space (g : Metric E E) :
    g.IsLocallyLipschitz ↔ LocallyLipschitz g.form := by
  refine forall_congr' fun x₀ ↦ exists_congr fun K ↦ ?_
  rw [show g.coord x₀ = g.form from funext (g.coord_model x₀)]
  rfl

theorem ofForm_isLocallyLipschitz_iff (G : U → E →L[ℝ] E →L[ℝ] ℝ) (hL) (hG) :
    (ofForm U G hL hG).IsLocallyLipschitz ↔ LocallyLipschitz G :=
  isLocallyLipschitz_iff_form _

/-- **The metric of `G` on `U` is locally Lipschitz if and only if `G` is on `U`.** -/
theorem ofFormOn_isLocallyLipschitz_iff (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hL) (hG) :
    (ofFormOn U G hL hG).IsLocallyLipschitz ↔ LocallyLipschitzOn (U : Set E) G :=
  (isLocallyLipschitz_iff_form _).trans locallyLipschitzOn_iff_restrict.symm

theorem ofFormSpace_isLocallyLipschitz_iff (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hL) (hG) :
    (ofFormSpace G hL hG).IsLocallyLipschitz ↔ LocallyLipschitz G :=
  isLocallyLipschitz_iff_form_space _

end OfForm

end Metric

namespace TimeOrientation

/-- **The time orientation of a continuous timelike function on an open set of `E`.** -/
def ofField {U : Opens E} {g : Metric E U} (X : U → E) (hX : Continuous X)
    (ht : ∀ x, g.form x (X x) (X x) < 0) : TimeOrientation g where
  field x := X x
  continuous_field := (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).1 fun x ↦
    (contMDiffAt_field_opens_model X 0 x).2 (contMDiff_zero_iff.2 hX x)
  timelike := ht

/-- The same for a function on `E`, of which only the values on `U` are read. -/
def ofFieldOn {U : Opens E} {g : Metric E U} (X : E → E) (hX : ContinuousOn X U)
    (ht : ∀ x : U, g.form x (X x) (X x) < 0) : TimeOrientation g :=
  ofField (fun x ↦ X x) (continuousOn_iff_continuous_restrict.1 hX) ht

/-- The time orientation of a continuous timelike function on the manifold `E` itself. -/
def ofFieldSpace {g : Metric E E} (X : E → E) (hX : Continuous X)
    (ht : ∀ x, g.form x (X x) (X x) < 0) : TimeOrientation g where
  field x := X x
  continuous_field :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      (f := fun x : E ↦ ((x, X x) : ModelProd E E)) (continuous_id.prodMk hX)
  timelike := ht

/-- The orienting field of a metric on an open set of `E` is a continuous function: every time
orientation there is an `ofField`. -/
theorem continuous_field_opens_model {U : Opens E} {g : Metric E U} (τ : TimeOrientation g) :
    Continuous (Y := E) τ.field :=
  (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))).1 fun x ↦
    (contMDiffAt_field_opens_model (U := U) τ.field 0 x).1
      ((contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).2 τ.continuous_field x)

theorem eq_ofField {U : Opens E} {g : Metric E U} (τ : TimeOrientation g) :
    τ = ofField τ.field τ.continuous_field_opens_model τ.timelike := rfl

end TimeOrientation

/-! ## 2. The restriction to an open subset -/

namespace Metric

variable (g : Metric E M) (W : Opens M)

/-- **The restriction of a metric to an open subset.** -/
def restrict : Metric E W where
  val x := g.val x.1
  symm x := g.symm x.1
  signature x := g.signature x.1
  contMDiff_zero x := (contMDiffAt_formSection_opens g.form 0 x).2 (g.contMDiff_zero x.1)

@[simp] theorem form_restrict (x : W) : (g.restrict W).form x = g.form x.1 := rfl

/-- The restriction is C^n exactly when the metric is C^n at the points of `W`. -/
theorem restrict_isCkMetric_iff (n : ℕ∞ω) : (g.restrict W).IsCkMetric n ↔
    ∀ x ∈ W, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (formSection g.form) x :=
  ⟨fun h x hx ↦ (contMDiffAt_formSection_opens g.form n ⟨x, hx⟩).1 (h ⟨x, hx⟩),
    fun h x ↦ (contMDiffAt_formSection_opens g.form n x).2 (h x.1 x.2)⟩

variable {g} in
/-- **The restriction of a C^n metric is C^n.** -/
theorem IsCkMetric.restrict {n : ℕ∞ω} (h : g.IsCkMetric n) : (g.restrict W).IsCkMetric n :=
  (g.restrict_isCkMetric_iff W n).2 fun x _ ↦ h x

/-- In the preferred charts the restriction has the coordinates of the metric. -/
theorem coord_restrict (x₀ : W) {y : E} (hy : y ∈ (chartAt E x₀).target) :
    (g.restrict W).coord x₀ y = g.coord x₀.1 y := by
  have h1 : ((chartAt E x₀).symm y).1 = (chartAt E x₀.1).symm y :=
    ((chartAt E x₀.1).subtypeRestr_symm_eqOn ⟨x₀⟩ hy).symm
  have h2 : (chartAt E x₀).symm y ∈ (chartAt E x₀).source := (chartAt E x₀).map_target hy
  have h3 : ((chartAt E x₀).symm y).1 ∈ (chartAt E x₀.1).source := by
    rwa [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at h2
  unfold coord
  rw [← h1]
  exact trivializationAt_form_opens x₀ _ h3 (g.form _)

/-- The restriction is locally Lipschitz exactly when the metric is near the points of `W`. -/
theorem restrict_isLocallyLipschitz_iff [IsManifold 𝓘(ℝ, E) 2 M] :
    (g.restrict W).IsLocallyLipschitz ↔
      ∀ x ∈ W, ∃ K, ∃ s ∈ 𝓝 (chartAt E x x), LipschitzOnWith K (g.coord x) s := by
  rw [IsLocallyLipschitz, Subtype.forall]
  refine forall₂_congr fun x hx ↦ exists_congr fun K ↦ ?_
  have ht : (chartAt E (⟨x, hx⟩ : W)).target ∈ 𝓝 (chartAt E x x) :=
    (chartAt E (⟨x, hx⟩ : W)).open_target.mem_nhds (mem_chart_target E (⟨x, hx⟩ : W))
  change (∃ s ∈ 𝓝 (chartAt E x x), _) ↔ _
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨_, inter_mem hs ht, fun a ha b hb ↦ ?_⟩
    have := h ha.1 hb.1
    rwa [g.coord_restrict W _ ha.2, g.coord_restrict W _ hb.2] at this
  · rintro ⟨s, hs, h⟩
    refine ⟨_, inter_mem hs ht, fun a ha b hb ↦ ?_⟩
    rw [g.coord_restrict W _ ha.2, g.coord_restrict W _ hb.2]
    exact h ha.1 hb.1

variable {g} in
/-- **The restriction of a locally Lipschitz metric is locally Lipschitz.** -/
theorem IsLocallyLipschitz.restrict [IsManifold 𝓘(ℝ, E) 2 M] (h : g.IsLocallyLipschitz) :
    (g.restrict W).IsLocallyLipschitz :=
  (g.restrict_isLocallyLipschitz_iff W).2 fun x _ ↦ h x

/-- The metric on `E` of a function, restricted to `U`, is the metric on `U` of that function. -/
theorem ofFormSpace_restrict (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hL) (hG) :
    (ofFormSpace G hL hG).restrict U = ofFormOn U G (fun x _ ↦ hL x) hG.continuousOn := rfl

end Metric

/-! ### Curves of an open subset -/

section Curves

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem contMDiffOn_opens_iff {W : Opens M} {γ : ℝ → W} :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1) ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t ↦ (γ t).1) (Icc 0 1) :=
  forall₂_congr fun _ _ ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).symm

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The velocity of a curve of `W` is its velocity in `M`. -/
theorem velocity_opens {W : Opens M} {γ : ℝ → W}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (velocity (E := E) (fun t ↦ (γ t).1) t : E) = velocity (E := E) γ t := by
  have h1 := (hγ t ht).mdifferentiableWithinAt one_ne_zero
  have h2 := (contMDiffOn_opens_iff.1 hγ t ht).mdifferentiableWithinAt one_ne_zero
  unfold velocity mfderivWithin
  rw [if_pos h1, if_pos h2]
  rfl

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem tangentBundle_mk_eq {a b : M} {v w : E} (h : a = b) (h' : v = w) :
    (⟨a, v⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨b, w⟩ := by
  subst h; subst h'; rfl

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- Chains of a relation of `M` between points of `W` are chains in `W`. -/
theorem transGen_opens_iff {W : Opens M} {r : W → W → Prop} {s : M → M → Prop}
    (hs : ∀ a b, s a b → a ∈ W) (h : ∀ a b : W, r a b ↔ s a.1 b.1) {x y : W} :
    TransGen r x y ↔ TransGen s x.1 y.1 := by
  refine ⟨fun H ↦ TransGen.lift Subtype.val (fun a b ↦ (h a b).1) H, fun H ↦ ?_⟩
  obtain ⟨y, hy⟩ := y
  change TransGen s x.1 y at H
  induction H with
  | single H => exact TransGen.single ((h _ _).2 H)
  | tail _ H ih => exact (ih (hs _ _ H)).tail ((h _ _).2 H)

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] in
theorem imageOpens_preimageOpens (W U : Opens M) :
    Causal.imageOpens (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) = U ⊓ W :=
  Causal.imageOpens_eq_inf rfl

namespace TimeOrientation

variable {P : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop}

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- Only the values on `[0, 1]` of an arc matter. -/
theorem IsArc.congr {U : Opens M} {γ γ' : ℝ → M} {x y : M} (h : IsArc P U γ x y)
    (he : EqOn γ' γ (Icc 0 1)) : IsArc P U γ' x y where
  contMDiffOn := h.contMDiffOn.congr he
  mem t ht := by rw [he ht]; exact h.mem t ht
  velocity t ht := by
    have h0 := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) he (he ht)
    have h1 : (Lorentz.velocity (E := E) γ' t : E) = Lorentz.velocity (E := E) γ t := by
      unfold Lorentz.velocity
      erw [h0]
      rfl
    have h2 := tangentBundle_mk_eq (E := E) (M := M) (he ht) h1
    exact (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ P p.2) h2).mpr (h.velocity t ht)
  source := by rw [he (by simp)]; exact h.source
  target := by rw [he (by simp)]; exact h.target

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- **An arc of `V ⊆ W` in the manifold `W` is an arc of `V` in `M`.** -/
theorem isArc_opens_iff {W : Opens M} {V : Opens W} {γ : ℝ → W} {x y : W} :
    IsArc (M := W) (fun {z} v ↦ P (x := z.1) v) V γ x y ↔
      IsArc P (Causal.imageOpens V) (fun t ↦ (γ t).1) x.1 y.1 := by
  constructor
  · intro h
    refine ⟨contMDiffOn_opens_iff.1 h.contMDiffOn,
      fun t ht ↦ Causal.val_mem_imageOpens.2 (h.mem t ht), fun t ht ↦ ?_,
      congrArg Subtype.val h.source, congrArg Subtype.val h.target⟩
    have := h.velocity t ht
    rw [← velocity_opens h.contMDiffOn ht] at this
    exact this
  · intro h
    have hc := contMDiffOn_opens_iff.2 h.contMDiffOn
    refine ⟨hc, fun t ht ↦ Causal.val_mem_imageOpens.1 (h.mem t ht), fun t ht ↦ ?_,
      Subtype.ext h.source, Subtype.ext h.target⟩
    have := h.velocity t ht
    rw [velocity_opens hc ht] at this
    exact this

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- An arc of `M` in `V ⊆ W` comes from an arc of the manifold `W`. -/
theorem exists_isArc_opens {W : Opens M} {V : Opens W} {γ : ℝ → M} {x y : W}
    (h : IsArc P (Causal.imageOpens V) γ x.1 y.1) :
    ∃ δ : ℝ → W, IsArc (M := W) (fun {z} v ↦ P (x := z.1) v) V δ x y := by
  classical
  refine ⟨fun t ↦ if ht : γ t ∈ W then ⟨γ t, ht⟩ else x, isArc_opens_iff.2 (h.congr ?_)⟩
  intro t ht
  have : γ t ∈ W := Causal.imageOpens_le V (h.mem t ht)
  simp [this]

variable {g : Metric E M} (τ : TimeOrientation g) (W : Opens M)

/-- **The restriction of a time orientation to an open subset.** -/
def restrict : TimeOrientation (g.restrict W) where
  field x := τ.field x.1
  continuous_field := (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).1 fun x ↦
    (contMDiffAt_field_opens (W := W) τ.field 0 x).2
      ((contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).2 τ.continuous_field x.1)
  timelike x := τ.timelike x.1

variable {W}

theorem restrict_isFutureCausal_iff {x : W} {v : TangentSpace 𝓘(ℝ, E) x} :
    (τ.restrict W).IsFutureCausal v ↔ τ.IsFutureCausal (x := x.1) v := Iff.rfl

theorem restrict_isFutureTimelike_iff {x : W} {v : TangentSpace 𝓘(ℝ, E) x} :
    (τ.restrict W).IsFutureTimelike v ↔ τ.IsFutureTimelike (x := x.1) v := Iff.rfl

/-- One causal arc of the manifold `W` is one of `M`. -/
theorem restrict_causalStep_iff {V : Opens W} {x y : W} :
    (τ.restrict W).CausalStep V x y ↔ τ.CausalStep (Causal.imageOpens V) x.1 y.1 :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, (isArc_opens_iff (P := fun v ↦ τ.IsFutureCausal v)).1 h⟩,
    fun ⟨_, h⟩ ↦ exists_isArc_opens (P := fun v ↦ τ.IsFutureCausal v) h⟩

/-- One timelike arc of the manifold `W` is one of `M`. -/
theorem restrict_timelikeStep_iff {V : Opens W} {x y : W} :
    (τ.restrict W).TimelikeStep V x y ↔ τ.TimelikeStep (Causal.imageOpens V) x.1 y.1 :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, (isArc_opens_iff (P := fun v ↦ τ.IsFutureTimelike v)).1 h⟩,
    fun ⟨_, h⟩ ↦ exists_isArc_opens (P := fun v ↦ τ.IsFutureTimelike v) h⟩

/-- **The causality of the restriction is the restriction, `≤`**: for `V` open in `W`, `x ≤_V y` in
the manifold `W` if and only if `x ≤_V y` in `M`. -/
theorem restrict_precausality_le_iff (V : Opens W) (x y : W) :
    (τ.restrict W).precausality.le V x y ↔ τ.precausality.le (Causal.imageOpens V) x y := by
  refine or_congr (and_congr Subtype.ext_iff Causal.val_mem_imageOpens.symm) ?_
  exact transGen_opens_iff (fun _ _ h ↦ Causal.imageOpens_le V h.mem_left)
    fun _ _ ↦ τ.restrict_causalStep_iff

/-- **The causality of the restriction is the restriction, `≪`.** -/
theorem restrict_precausality_lt_iff (V : Opens W) (x y : W) :
    (τ.restrict W).precausality.lt V x y ↔ τ.precausality.lt (Causal.imageOpens V) x y :=
  transGen_opens_iff (fun _ _ h ↦ Causal.imageOpens_le V h.causalStep.mem_left)
    fun _ _ ↦ τ.restrict_timelikeStep_iff

variable (W)

/-- **The causality of the manifold `W` is lean-causal's restriction to `W`.** -/
theorem restrict_causality :
    (τ.restrict W).causality = (τ.causality.restrict W).toSubtype := by
  refine Causal.causality_eq_of_toPrecausality ?_
  ext V x y
  exacts [τ.restrict_precausality_le_iff V x y, τ.restrict_precausality_lt_iff V x y]

/-- The same for glued causalities: `Causal.GluedCausality.onOpen`. -/
theorem restrict_gluedCausality :
    (⟨(τ.restrict W).causality, (τ.restrict W).precausality_glues⟩ : Causal.GluedCausality W) =
      Causal.GluedCausality.onOpen ⟨τ.causality, τ.precausality_glues⟩ W :=
  Causal.GluedCausality.ext (τ.restrict_causality W)

/-- For `U` open in `M`, contained in `W`: `≤_U` of `M` is that of the manifold `W`. -/
theorem precausality_le_iff_restrict {U : Opens M} (hU : U ≤ W) (x y : W) :
    τ.precausality.le U x y ↔ (τ.restrict W).precausality.le
      (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) x y := by
  rw [restrict_precausality_le_iff, imageOpens_preimageOpens, inf_eq_left.2 hU]

theorem precausality_lt_iff_restrict {U : Opens M} (hU : U ≤ W) (x y : W) :
    τ.precausality.lt U x y ↔ (τ.restrict W).precausality.lt
      (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) x y := by
  rw [restrict_precausality_lt_iff, imageOpens_preimageOpens, inf_eq_left.2 hU]

end TimeOrientation

end Curves

/-! ## 3. Comparison of two metrics -/

namespace TimeOrientation

section Comparison

variable {g₁ g₂ : Metric E M} {τ₁ : TimeOrientation g₁} {τ₂ : TimeOrientation g₂}

/-- If the future causal cone of `g₁` at `x` lies in that of `g₂`, so do the timelike ones: a vector
null for `g₂` has vectors that are not `g₂`-causal arbitrarily near. -/
theorem isFutureTimelike_of_forall_isFutureCausal {x : M}
    (h : ∀ v : TangentSpace 𝓘(ℝ, E) x, τ₁.IsFutureCausal v → τ₂.IsFutureCausal v)
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : τ₁.IsFutureTimelike v) : τ₂.IsFutureTimelike v := by
  have h2 := h v hv.isFutureCausal
  refine ⟨lt_of_le_of_ne h2.1.2 fun h0 ↦ ?_, h2.2⟩
  set T := τ₂.field x with hT
  have hexp : ∀ (g : Metric E M) (ε : ℝ), g.val x (v - ε • T) (v - ε • T) =
      g.val x v v - 2 * ε * g.val x T v + ε ^ 2 * g.val x T T := by
    intro g ε
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, g.symm x v T]
    ring
  have hexp' : ∀ ε : ℝ, g₁.val x (τ₁.field x) (v - ε • T) =
      g₁.val x (τ₁.field x) v - ε * g₁.val x (τ₁.field x) T := by
    intro ε; simp only [map_sub, map_smul, smul_eq_mul]
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, g₁.val x v v - 2 * ε * g₁.val x T v + ε ^ 2 * g₁.val x T T < 0 := by
    refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    simpa [Metric.IsTimelike] using hv.1
  have e2 : ∀ᶠ ε : ℝ in 𝓝 0,
      g₁.val x (τ₁.field x) v - ε * g₁.val x (τ₁.field x) T < 0 := by
    refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    simpa using hv.2
  have e3 : ∀ᶠ ε : ℝ in 𝓝 0, 2 * g₂.val x T v - ε * g₂.val x T T < 0 := by
    refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    have h9 : g₂.val x T v < 0 := h2.2
    simp only [zero_mul, sub_zero]
    linarith
  obtain ⟨ε, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := ((((e1.and e2).and e3).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h6 : 0 < ε := h6
  have h7 : τ₁.IsFutureTimelike (v - ε • T) := ⟨(hexp g₁ ε).trans_lt h3, (hexp' ε).trans_lt h4⟩
  have h8 := (h _ h7.isFutureCausal).1.2
  rw [hexp, h0] at h8
  nlinarith [mul_pos_of_neg_of_neg h5 (neg_lt_zero.2 h6)]

variable (τ₁ τ₂) in
/-- **A criterion for nested future cones at `x`**: every `g₁`-causal vector is `g₂`-causal, and the
field of `τ₁` is in the future cone of `τ₂`. -/
theorem isFutureCausal_of_isCausalVector {x : M}
    (h : ∀ v : TangentSpace 𝓘(ℝ, E) x, g₁.IsCausalVector v → g₂.IsCausalVector v)
    (hT : g₂.val x (τ₂.field x) (τ₁.field x) < 0)
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : τ₁.IsFutureCausal v) : τ₂.IsFutureCausal v := by
  refine ⟨h v hv.1, ?_⟩
  by_contra hn
  set a := g₂.val x (τ₂.field x) v with ha
  set b := -g₂.val x (τ₂.field x) (τ₁.field x) with hb
  have ha0 : 0 ≤ a := not_lt.1 hn
  have hb0 : 0 < b := neg_pos.2 hT
  have hT1 : g₁.val x (τ₁.field x) (τ₁.field x) < 0 := τ₁.timelike x
  set w := a • τ₁.field x + b • v with hw
  have h1 : g₁.val x (τ₁.field x) w < 0 := by
    simp only [hw, map_add, map_smul, smul_eq_mul]
    nlinarith [mul_neg_of_pos_of_neg hb0 hv.2, mul_nonpos_of_nonneg_of_nonpos ha0 hT1.le]
  have h2 : g₁.val x w w ≤ 0 := by
    have : g₁.val x w w = a ^ 2 * g₁.val x (τ₁.field x) (τ₁.field x) +
        2 * (a * b) * g₁.val x (τ₁.field x) v + b ^ 2 * g₁.val x v v := by
      simp only [hw, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        g₁.symm x v (τ₁.field x)]
      ring
    rw [this]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hT1.le,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0 hb0.le) hv.2.le,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hv.1.2]
  have h3 : w ≠ 0 := by rintro h0; rw [h0] at h1; simp at h1
  refine τ₂.val_field_ne_zero (h w ⟨h3, h2⟩) ?_
  simp only [hw, map_add, map_smul, smul_eq_mul, ← ha]
  rw [hb]; ring

variable {W U : Opens M} {x y : M}

theorem CausalStep.of_cones (hW : ∀ x ∈ W, ∀ v : TangentSpace 𝓘(ℝ, E) x,
    τ₁.IsFutureCausal v → τ₂.IsFutureCausal v) (hU : U ≤ W) (h : τ₁.CausalStep U x y) :
    τ₂.CausalStep U x y := by
  obtain ⟨γ, h⟩ := h
  exact ⟨γ, h.contMDiffOn, h.mem, fun t ht ↦ hW _ (hU (h.mem t ht)) _ (h.velocity t ht), h.source,
    h.target⟩

theorem TimelikeStep.of_cones (hW : ∀ x ∈ W, ∀ v : TangentSpace 𝓘(ℝ, E) x,
    τ₁.IsFutureCausal v → τ₂.IsFutureCausal v) (hU : U ≤ W) (h : τ₁.TimelikeStep U x y) :
    τ₂.TimelikeStep U x y := by
  obtain ⟨γ, h⟩ := h
  exact ⟨γ, h.contMDiffOn, h.mem, fun t ht ↦ isFutureTimelike_of_forall_isFutureCausal
    (hW _ (hU (h.mem t ht))) (h.velocity t ht), h.source, h.target⟩

/-- **Nested cones give nested relations, `≤`**: if at the points of `W` every future causal vector
of `g₁` is one of `g₂`, then `≤_U` of `g₁` implies `≤_U` of `g₂` for `U ⊆ W`. -/
theorem precausality_le_of_cones (hW : ∀ x ∈ W, ∀ v : TangentSpace 𝓘(ℝ, E) x,
    τ₁.IsFutureCausal v → τ₂.IsFutureCausal v) (hU : U ≤ W) (h : τ₁.precausality.le U x y) :
    τ₂.precausality.le U x y :=
  h.imp id (TransGen.mono fun _ _ ↦ CausalStep.of_cones hW hU)

/-- **Nested cones give nested relations, `≪`.** -/
theorem precausality_lt_of_cones (hW : ∀ x ∈ W, ∀ v : TangentSpace 𝓘(ℝ, E) x,
    τ₁.IsFutureCausal v → τ₂.IsFutureCausal v) (hU : U ≤ W) (h : τ₁.precausality.lt U x y) :
    τ₂.precausality.lt U x y :=
  TransGen.mono (fun _ _ ↦ TimelikeStep.of_cones hW hU) h

/-- **Strictly nested cones**: if at the points of `W` every future causal vector of `g₁` is future
timelike for `g₂`, then `x ≤_U y` for `g₁` gives `x = y` or `x ≪_U y` for `g₂`. -/
theorem precausality_eq_or_lt_of_cones (hW : ∀ x ∈ W, ∀ v : TangentSpace 𝓘(ℝ, E) x,
    τ₁.IsFutureCausal v → τ₂.IsFutureTimelike v) (hU : U ≤ W) (h : τ₁.precausality.le U x y) :
    x = y ∨ τ₂.precausality.lt U x y := by
  refine h.imp And.left (TransGen.mono fun a b ⟨γ, h⟩ ↦ ?_)
  exact ⟨γ, h.contMDiffOn, h.mem, fun t ht ↦ hW _ (hU (h.mem t ht)) _ (h.velocity t ht), h.source,
    h.target⟩

/-- **Curve nesting on `W`** in lean-causal's sense (`Causal.Causality.CurveNestedOn`, the ladder's
`curve_nested`), from nested cones at the points of `W`. -/
theorem curveNestedOn_of_cones (hW : ∀ x ∈ W, ∀ v : TangentSpace 𝓘(ℝ, E) x,
    τ₁.IsFutureCausal v → τ₂.IsFutureCausal v) :
    Causal.Causality.CurveNestedOn τ₁.causality τ₂.causality W := by
  intro c a b hc
  refine ⟨hc.mem, fun t ht N hN htN ↦ ?_⟩
  obtain ⟨l, u, hl, hu, h⟩ := hc.rel t ht N hN htN
  exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 ↦
    precausality_le_of_cones hW hN (h s hs s' hs' h1 h2 h3)⟩

/-- Nested cones everywhere: `Causal.Causality.LeNested` and `LtNested`. -/
theorem nested_of_cones (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
    τ₁.IsFutureCausal v → τ₂.IsFutureCausal v) :
    Causal.Causality.LeNested τ₁.causality τ₂.causality ∧
      Causal.Causality.LtNested τ₁.causality τ₂.causality :=
  ⟨fun _ _ _ H ↦ precausality_le_of_cones (W := ⊤) (fun x _ ↦ h x) le_top H,
    fun _ _ _ H ↦ precausality_lt_of_cones (W := ⊤) (fun x _ ↦ h x) le_top H⟩

end Comparison

/-- **A metric given on `W` alone, compared with a metric of `M`**: if the future cones of `σ` lie
in those of `τ` at the points of `W`, the relations of the manifold `W` lie in those of `M`. -/
theorem precausality_of_cones_opens {W : Opens M} {k : Metric E W} {σ : TimeOrientation k}
    {g : Metric E M} {τ : TimeOrientation g}
    (h : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x),
      σ.IsFutureCausal v → τ.IsFutureCausal (x := x.1) v) (V : Opens W) (x y : W) :
    (σ.precausality.le V x y → τ.precausality.le (Causal.imageOpens V) x y) ∧
      (σ.precausality.lt V x y → τ.precausality.lt (Causal.imageOpens V) x y) := by
  have H := nested_of_cones (τ₁ := σ) (τ₂ := τ.restrict W) h
  exact ⟨fun hxy ↦ (τ.restrict_precausality_le_iff V x y).1 (H.1 hxy),
    fun hxy ↦ (τ.restrict_precausality_lt_iff V x y).1 (H.2 hxy)⟩

end TimeOrientation

/-! ## Instances -/

/-! ### The `(t, r)` plane of the Schwarzschild exterior -/

section Schwarzschild

open ContinuousLinearMap

/-- The form `-a dt² + b dr²` on `ℝ × ℝ`. -/
def diagForm (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (-a) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (fst ℝ ℝ ℝ) +
    b • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (snd ℝ ℝ ℝ)

@[simp] theorem diagForm_apply (a b : ℝ) (v w : ℝ × ℝ) :
    diagForm a b v w = -a * (v.1 * w.1) + b * (v.2 * w.2) := by
  simp [diagForm]

theorem isLorentzForm_diagForm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsLorentzForm (diagForm a b) := by
  refine ⟨fun v w ↦ by simp only [diagForm_apply]; ring, (1, 0), by simpa using ha, ?_⟩
  rintro ⟨t, x⟩ h h0
  have ht : t = 0 := by simpa [ha.ne'] using h
  subst ht
  have hx : x ≠ 0 := fun h ↦ h0 (by rw [h]; rfl)
  have := mul_pos hb (mul_self_pos.2 hx)
  simpa using this

set_option maxSynthPendingDepth 3 in
theorem contDiffOn_diagForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : X → ℝ}
    {s : Set X} {n : ℕ∞ω} (ha : ContDiffOn ℝ n a s) (hb : ContDiffOn ℝ n b s) :
    ContDiffOn ℝ n (fun x ↦ diagForm (a x) (b x)) s :=
  (ha.neg.smul contDiffOn_const).add (hb.smul contDiffOn_const)

/-- The exterior `r > 2m`, `r > 0`, a proper open subset of the plane `(t, r)`. -/
def schwExterior (m : ℝ) : Opens (ℝ × ℝ) :=
  ⟨{p | 0 < p.2 ∧ 2 * m < p.2}, (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_const continuous_snd)⟩

/-- The function `1 - 2m/r`. -/
def schwF (m r : ℝ) : ℝ := 1 - 2 * m / r

theorem schwF_pos {m : ℝ} {p : ℝ × ℝ} (hp : p ∈ schwExterior m) : 0 < schwF m p.2 := by
  have h := (div_lt_one hp.1).2 hp.2
  unfold schwF; linarith

theorem contDiffOn_schwF (m : ℝ) (n : ℕ∞ω) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ schwF m p.2) (schwExterior m) :=
  contDiffOn_const.sub (contDiffOn_const.div contDiffOn_snd fun _ hp ↦ hp.1.ne')

/-- The field `-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr²`. -/
def schwField (m : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  diagForm (schwF m p.2) (schwF m p.2)⁻¹

theorem contDiffOn_schwField (m : ℝ) (n : ℕ∞ω) :
    ContDiffOn ℝ n (schwField m) (schwExterior m) :=
  contDiffOn_diagForm (contDiffOn_schwF m n)
    ((contDiffOn_schwF m n).inv fun _ hp ↦ (schwF_pos hp).ne')

/-- **The Schwarzschild metric in the plane `(t, r)`**, `r > 2m`. -/
def schwMetric (m : ℝ) : Metric (ℝ × ℝ) (schwExterior m) :=
  Metric.ofFormOn (schwExterior m) (schwField m)
    (fun _ hp ↦ isLorentzForm_diagForm (schwF_pos hp) (inv_pos.2 (schwF_pos hp)))
    (contDiffOn_schwField m 0).continuousOn

/-- It is of class C^n for every `n`, analytic included. -/
theorem schwMetric_isCkMetric (m : ℝ) (n : ℕ∞ω) : (schwMetric m).IsCkMetric n :=
  (Metric.ofFormOn_isCkMetric_iff _ _ _ n).2 (contDiffOn_schwField m n)

theorem schwMetric_isLocallyLipschitz (m : ℝ) : (schwMetric m).IsLocallyLipschitz :=
  (schwMetric_isCkMetric m 1).isLocallyLipschitz

/-- Its time orientation by `∂_t`. -/
def schwTime (m : ℝ) : TimeOrientation (schwMetric m) :=
  TimeOrientation.ofFieldOn (fun _ ↦ (1, 0)) continuousOn_const fun x ↦ by
    change diagForm _ _ ((1, 0) : ℝ × ℝ) (1, 0) < 0
    simpa using schwF_pos x.2

/-- For `m ≥ 0` the future cones lie in Minkowski's. -/
theorem schwTime_isFutureCausal {m : ℝ} (hm : 0 ≤ m) (x : schwExterior m)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) (hv : (schwTime m).IsFutureCausal v) :
    (minkowskiTime ℝ).IsFutureCausal (x := x.1) v := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hv
  change diagForm (schwF m x.1.2) (schwF m x.1.2)⁻¹ (v : ℝ × ℝ) (v : ℝ × ℝ) ≤ 0 at h1
  change diagForm (schwF m x.1.2) (schwF m x.1.2)⁻¹ ((1, 0) : ℝ × ℝ) (v : ℝ × ℝ) < 0 at h2
  refine ⟨⟨h0, ?_⟩, ?_⟩
  · change minkowskiForm ℝ (v : ℝ × ℝ) (v : ℝ × ℝ) ≤ 0
    have hf := schwF_pos x.2
    have hf1 : schwF m x.1.2 ≤ 1 := by
      have := div_nonneg (mul_nonneg zero_le_two hm) x.2.1.le
      unfold schwF; linarith
    generalize schwF m x.1.2 = f at *
    obtain ⟨a, b⟩ := (v : ℝ × ℝ)
    simp only [diagForm_apply, minkowskiForm_apply] at h1 ⊢
    rw [show inner ℝ b b = b * b from rfl]
    have h3 : b * b ≤ f⁻¹ * (b * b) :=
      le_mul_of_one_le_left (mul_self_nonneg b) ((one_le_inv₀ hf).2 hf1)
    have h4 : f * (a * a) ≤ a * a := mul_le_of_le_one_left (mul_self_nonneg a) hf1
    linarith
  · change minkowskiForm ℝ ((1, 0) : ℝ × ℝ) (v : ℝ × ℝ) < 0
    have hf := schwF_pos x.2
    simp only [diagForm_apply, minkowskiForm_apply] at h2 ⊢
    simp only [one_mul, zero_mul, mul_zero, add_zero, neg_mul, neg_lt_zero, inner_zero_left]
      at h2 ⊢
    exact (pos_iff_pos_of_mul_pos h2).1 hf

/-- **A related pair**: a static observer, `(t, r) ≪ (t', r)` for `t < t'`. -/
theorem schwTime_lt {m r t t' : ℝ} (hr : 0 < r ∧ 2 * m < r) (htt : t < t') :
    (schwTime m).causality.lt ⊤ ⟨(t, r), hr⟩ ⟨(t', r), hr⟩ := by
  set γ : ℝ → schwExterior m := fun s ↦ ⟨(t + s * (t' - t), r), hr⟩ with hγ
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 γ (Icc 0 1) :=
    contMDiffOn_opens_iff.2 (contMDiffOn_iff_contDiffOn.2
      (by change ContDiffOn ℝ 1 (fun s : ℝ ↦ (t + s * (t' - t), r)) _; fun_prop))
  refine TransGen.single ⟨γ, hc, fun _ _ ↦ trivial, fun s hs ↦ ?_, by simp [hγ], by simp [hγ]⟩
  have hd : (velocity (E := ℝ × ℝ) γ s : ℝ × ℝ) = (t' - t, 0) := by
    rw [← velocity_opens hc hs]
    unfold velocity
    rw [mfderivWithin_eq_fderivWithin]
    have h1 : HasDerivAt (fun s : ℝ ↦ t + s * (t' - t)) (t' - t) s := by
      simpa using ((hasDerivAt_id s).mul_const (t' - t)).const_add t
    exact (h1.prodMk (hasDerivAt_const s r)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one s hs)
  have hf : 0 < schwF m r := schwF_pos (p := (0, r)) hr
  have h0 : 0 < t' - t := sub_pos.2 htt
  constructor
  · change diagForm (schwF m r) (schwF m r)⁻¹ (velocity (E := ℝ × ℝ) γ s : ℝ × ℝ)
      (velocity (E := ℝ × ℝ) γ s : ℝ × ℝ) < 0
    rw [hd]
    simpa using mul_pos hf (mul_pos h0 h0)
  · change diagForm (schwF m r) (schwF m r)⁻¹ ((1, 0) : ℝ × ℝ)
      (velocity (E := ℝ × ℝ) γ s : ℝ × ℝ) < 0
    rw [hd]
    simpa using mul_pos hf h0

/-- **The relations of the exterior are inside Minkowski's**, on every open set, for `m ≥ 0`. -/
theorem schwTime_nested {m : ℝ} (hm : 0 ≤ m) (V : Opens (schwExterior m)) (x y : schwExterior m) :
    ((schwTime m).causality.le V x y →
        (minkowskiTime ℝ).causality.le (Causal.imageOpens V) x y) ∧
      ((schwTime m).causality.lt V x y →
        (minkowskiTime ℝ).causality.lt (Causal.imageOpens V) x y) :=
  TimeOrientation.precausality_of_cones_opens (schwTime_isFutureCausal hm) V x y

/-- **Unrelated pairs**: `x ≤ y` implies `|r - r'| ≤ t' - t`. -/
theorem schwTime_abs_le {m : ℝ} (hm : 0 ≤ m) {V : Opens (schwExterior m)} {x y : schwExterior m}
    (h : (schwTime m).causality.le V x y) : |y.1.2 - x.1.2| ≤ y.1.1 - x.1.1 :=
  minkowskiTime_norm_le_of_le ((schwTime_nested hm V x y).1 h)

/-- **The instance**, for `m = 1`: the exterior is a proper open subset of the plane; the metric is
smooth and not constant; `(0, 3) ≪ (1, 3)`; `(0, 3)` and `(1, 5)` are not causally related. -/
theorem schw_instance :
    schwExterior 1 ≠ ⊤ ∧ (∀ n, (schwMetric 1).IsCkMetric n) ∧
      (∃ x y, (schwMetric 1).form x ≠ (schwMetric 1).form y) ∧
      (schwTime 1).causality.lt ⊤ ⟨(0, 3), by norm_num, by norm_num⟩
        ⟨(1, 3), by norm_num, by norm_num⟩ ∧
      ¬ (schwTime 1).causality.le ⊤ ⟨(0, 3), by norm_num, by norm_num⟩
        ⟨(1, 5), by norm_num, by norm_num⟩ ∧
      ¬ (schwTime 1).causality.le ⊤ ⟨(1, 5), by norm_num, by norm_num⟩
        ⟨(0, 3), by norm_num, by norm_num⟩ := by
  refine ⟨fun h ↦ ?_, schwMetric_isCkMetric 1, ⟨⟨(0, 3), by norm_num, by norm_num⟩,
    ⟨(0, 4), by norm_num, by norm_num⟩, fun h ↦ ?_⟩, schwTime_lt _ zero_lt_one, fun h ↦ ?_,
    fun h ↦ ?_⟩
  · have : ((0, 0) : ℝ × ℝ) ∈ schwExterior 1 := h ▸ trivial
    exact lt_irrefl _ this.1
  · have := congrArg (fun B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ ↦ B (1, 0) (1, 0)) h
    change diagForm (schwF 1 3) _ (1, 0) (1, 0) = diagForm (schwF 1 4) _ (1, 0) (1, 0) at this
    norm_num [schwF] at this
  · have := schwTime_abs_le zero_le_one h
    norm_num at this
  · have := schwTime_abs_le zero_le_one h
    norm_num at this

end Schwarzschild

/-! ### A metric of the plane that is locally Lipschitz and not C¹ -/

section Kink

/-- The field `-(1 + |x|) dt² + dx²`. -/
def kinkField (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := diagForm (1 + |p.2|) 1

set_option maxSynthPendingDepth 3 in
theorem lipschitzWith_kinkField : ∃ K, LipschitzWith K kinkField := by
  refine ⟨‖diagForm 1 0‖₊, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  have h : kinkField p - kinkField q = (|p.2| - |q.2|) • diagForm 1 0 := by
    ext
    all_goals simp [kinkField]
    ring
  rw [dist_eq_norm, h, norm_smul, mul_comm, coe_nnnorm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← Real.dist_eq]
  exact le_max_right _ _

/-- The metric `-(1 + |x|) dt² + dx²` of the plane. -/
def kinkMetric : Metric (ℝ × ℝ) (ℝ × ℝ) :=
  Metric.ofFormSpace kinkField (fun _ ↦ isLorentzForm_diagForm (by positivity) one_pos)
    lipschitzWith_kinkField.choose_spec.continuous

/-- **It is locally Lipschitz and not C¹**: the two regularity statements separate the classes. -/
theorem kinkMetric_isLocallyLipschitz_not_isCkMetric :
    kinkMetric.IsLocallyLipschitz ∧ ¬ kinkMetric.IsCkMetric 1 := by
  refine ⟨(Metric.ofFormSpace_isLocallyLipschitz_iff _ _ _).2
    lipschitzWith_kinkField.choose_spec.locallyLipschitz, fun h ↦ ?_⟩
  have h1 : ContDiff ℝ 1 kinkField := (Metric.ofFormSpace_isCkMetric_iff _ _ _ 1).1 h
  have h2 : ContDiff ℝ 1 fun x : ℝ ↦ -1 - kinkField (0, x) (1, 0) (1, 0) :=
    contDiff_const.sub (((h1.comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const).clm_apply contDiff_const)
  have h3 : (fun x : ℝ ↦ -1 - kinkField (0, x) (1, 0) (1, 0)) = abs := by
    funext x; simp [kinkField]
  rw [h3] at h2
  exact not_differentiableAt_abs_zero (h2.differentiable one_ne_zero 0)

end Kink

end Lorentz
