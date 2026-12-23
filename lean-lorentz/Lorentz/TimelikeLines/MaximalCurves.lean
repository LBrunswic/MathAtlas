import Lorentz.TimelikeLines.IntegralCurves
import Lorentz.Hypersurface.Linear

/-!
# Maximal integral curves of a timelike field, in open sets and through a hypersurface

Target T-loc-quasilinear-timelike-lines (`programme/roadmap.toml`; layer 3). No label.

`T` is a vector field on the whole of a Banach space `E`, `k` a metric on an open `W ⊆ E`.

* `IsMaximalIntegralCurve T I γ`; `isMaximalIntegralCurve_flow`: through each point, for a C¹ field.
* `not_isFutureEnd_flow`, `not_isPastEnd_flow`: the maximal integral curve inside an open `U` has no end point
  in `U` where `T ≠ 0`. This is the local existence theorem.
* `TimeOrientation.MeetsTimelikeCurvesOn`: `Lorentz.TimeOrientation.MeetsTimelikeCurves` on any normed space.
* `TimeOrientation.exists_flow_mem`: **the maximal integral curve of a timelike field in `W` meets every `S`
  met by the inextendible timelike curves**, for any time orientation.
* `isConnected_inter_of_timelike`: **the direct proof of ERS Lemma 4.70**, for two metrics.
* `exists_pos_of_isLorentzForm`, `fieldLines_isCausal`: a field timelike for one constant
  Lorentzian form has no closed orbit.

## Hypothesis checklist

| ERS Lemma 4.70, its proof | `isConnected_inter_of_timelike` |
|---|---|
| `T` timelike for `g(uᵢ, duᵢ)` | ✓ for two metrics `kᵢ` on `Uᵢ`; ⚠ weakened: only on `Uᵢ` |
| `T` a vector field | class C^n, `n ≥ 1` or `n = ∞`, the class of the timelike curves too |
| `S` a Cauchy hypersurface of `Uᵢ` | ⚠ weakened: `S ⊆ Uᵢ` is met by the inextendible timelike curves that are C^n without corners |
| `S` connected | ✓ carried |
| every maximal integral curve meets `S` at most once | ✓ read by times; the reading by points is in `TimelikeLines.Lemma470`, with (4.62) |

## SCOPE (disclosed)

* The form for `g(u, du)`, and the mark, are in `TimelikeLines.Lemma470`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E} {U : Set E} {x y : E}

/-! ## 1. Maximal integral curves -/

/-- `γ` over the interval `I` is a **maximal integral curve** of `T`: no integral curve over a larger interval
extends it. -/
structure IsMaximalIntegralCurve (T : E → E) (I : Set ℝ) (γ : ℝ → E) : Prop where
  nonempty : I.Nonempty
  ordConnected : I.OrdConnected
  isIntegralCurveOn : IsIntegralCurveOn γ (fun _ ↦ T) I
  maximal : ∀ (J : Set ℝ) (γ' : ℝ → E), I ⊆ J → J.OrdConnected → IsIntegralCurveOn γ' (fun _ ↦ T) J →
    EqOn γ' γ I → J ⊆ I

section Flow

variable [CompleteSpace E]

/-- The maximal flow line through `x` is a maximal integral curve. -/
theorem isMaximalIntegralCurve_flow (hT : ContDiff ℝ 1 T) (x : E) :
    IsMaximalIntegralCurve T {s | (s, x) ∈ ODE.flowDomain T univ} (fun s ↦ ODE.flow T univ (s, x)) where
  nonempty := ⟨0, ODE.zero_mem_flowDomain.2 (mem_univ x)⟩
  ordConnected := ODE.ordConnected_flowDomain x
  isIntegralCurveOn := ODE.isIntegralCurveOn_flow isOpen_univ hT.contDiffOn x
  maximal J γ' hIJ hJ hγ' heq t ht := by
    have h0 := ODE.zero_mem_flowDomain (f := T) |>.2 (mem_univ x)
    exact (ODE.mem_flowDomain_iff isOpen_univ hT.contDiffOn).2
      ⟨J, γ', hJ, hIJ h0, ht, (heq h0).trans (ODE.flow_zero x), hγ', fun _ _ ↦ mem_univ _⟩

/-- The flow inside `U` is the flow. -/
theorem flow_univ_eq (hU : IsOpen U) (hT : ContDiff ℝ 1 T) {t : ℝ} (h : (t, x) ∈ ODE.flowDomain T U) :
    (t, x) ∈ ODE.flowDomain T univ ∧ ODE.flow T univ (t, x) = ODE.flow T U (t, x) := by
  have h1 := ODE.flow_eq_of_isIntegralCurveOn isOpen_univ hT.contDiffOn (ODE.ordConnected_flowDomain x)
    (ODE.zero_mem_flowDomain.2 (ODE.mem_of_mem_flowDomain h)) (ODE.isIntegralCurveOn_flow hU hT.contDiffOn x)
    (fun _ _ ↦ mem_univ _) h
  simpa using h1

/-- The other half of the group law: the domain contains `t + s` when the flow can be composed. -/
theorem add_mem_flowDomain (hU : IsOpen U) (hT : ContDiffOn ℝ 1 T U) {t s : ℝ}
    (ht : (t, x) ∈ ODE.flowDomain T U) (hs : (s, ODE.flow T U (t, x)) ∈ ODE.flowDomain T U) :
    (t + s, x) ∈ ODE.flowDomain T U := by
  have h0 : ((0 : ℝ), x) ∈ ODE.flowDomain T U := ODE.zero_mem_flowDomain.2 (ODE.mem_of_mem_flowDomain ht)
  obtain ⟨h1, h2⟩ := ODE.flow_flow hU hT (s := -t) ht (by simpa using h0)
  rw [add_neg_cancel, ODE.flow_zero] at h2
  set z := ODE.flow T U (t, x)
  refine (ODE.mem_flowDomain_iff hU hT).2 ⟨(fun r ↦ -t + r) ⁻¹' {r | (r, z) ∈ ODE.flowDomain T U},
    fun r ↦ ODE.flow T U (-t + r, z), (ODE.ordConnected_flowDomain z).preimage_mono fun _ _ h ↦ by gcongr,
    by simpa using h1, by simpa using hs, by simpa using h2, fun r hr ↦ ?_, fun r hr ↦ ODE.flow_mem hU hT hr⟩
  exact ((ODE.hasDerivAt_flow hU hT hr).comp_const_add (-t) r).hasDerivWithinAt

/-- **The maximal integral curve in `U` has no future end point in `U`.** -/
theorem not_isFutureEnd_flow (hU : IsOpen U) (hT : ContDiffOn ℝ 1 T U) (hy : y ∈ U) (h0 : T y ≠ 0) :
    ¬ IsFutureEnd {s | (s, x) ∈ ODE.flowDomain T U} (fun s ↦ ODE.flow T U (s, x)) y := by
  intro hend
  obtain ⟨S, hS, V, hV, hSV⟩ := mem_nhds_prod_iff.1
    ((ODE.isOpen_flowDomain hU hT).mem_nhds (ODE.zero_mem_flowDomain.2 hy))
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨N, hNo, hyN, -, hshort⟩ := exists_short_nhds hU hT.continuousOn hy h0 (d := ε / 4) (by linarith)
  obtain ⟨t, ht, h1⟩ := hend _ (Filter.inter_mem (hNo.mem_nhds hyN) hV)
  have h2 : (t + ε / 2, x) ∈ ODE.flowDomain T U := add_mem_flowDomain hU hT ht
    (hSV ⟨hεS (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos] <;> linarith),
      (h1 t ht le_rfl).2⟩)
  have hsub := (ODE.ordConnected_flowDomain (f := T) (U := U) x).out ht h2
  have := hshort t (t + ε / 2) _ ((ODE.isIntegralCurveOn_flow hU hT x).mono hsub)
    fun s hs ↦ (h1 s (hsub hs) hs.1).1
  linarith

omit [CompleteSpace E] in
theorem mem_flowDomain_neg {t : ℝ} : (t, x) ∈ ODE.flowDomain (-T) U ↔ (-t, x) ∈ ODE.flowDomain T U := by
  have := ODE.mem_flowDomain_smul (f := T) (U := U) (c := -1) (t := t) (x := x)
  simpa [Pi.neg_def] using this

omit [CompleteSpace E] in
theorem flow_neg (hU : IsOpen U) (hT : ContDiffOn ℝ 1 T U) (t : ℝ) (x : E) :
    ODE.flow (-T) U (t, x) = ODE.flow T U (-t, x) := by
  have := ODE.flow_smul hU hT (-1) t x
  simpa [Pi.neg_def] using this

theorem not_isPastEnd_flow (hU : IsOpen U) (hT : ContDiffOn ℝ 1 T U) (hy : y ∈ U) (h0 : T y ≠ 0) :
    ¬ IsPastEnd {s | (s, x) ∈ ODE.flowDomain T U} (fun s ↦ ODE.flow T U (s, x)) y := by
  rw [← isFutureEnd_neg]
  have h := not_isFutureEnd_flow (x := x) hU (T := -T) hT.neg hy (neg_ne_zero.2 h0)
  simp only [mem_flowDomain_neg, flow_neg hU hT] at h
  exact h

end Flow

/-! ## 2. The curves of a timelike field and a set met by the timelike curves -/

namespace TimeOrientation

variable {W : Opens E} {k : Metric E W}

/-- `S` meets every inextendible timelike curve of `W` that is C^n on its whole interval, corners excluded:
`TimeOrientation.MeetsTimelikeCurves` on any normed space. A Cauchy hypersurface does, in every reading by a class of curves that contains these. -/
def MeetsTimelikeCurvesOn (σ : TimeOrientation k) (n : ℕ∞ω) (S : Set E) : Prop :=
  ∀ (I : Set ℝ) (c : ℝ → W), σ.IsInextendibleTimelike n ⊤ I c →
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c I → ∃ t ∈ I, (c t).1 ∈ S

theorem IsTimelikeCauchyOn.meetsTimelikeCurvesOn {σ : TimeOrientation k} {n : ℕ∞ω} {S : Set E}
    (h : σ.IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' S)) : σ.MeetsTimelikeCurvesOn n S := fun I c hc _ ↦ by
  obtain ⟨_, ⟨⟨t, ht, rfl⟩, hx⟩, -⟩ := h I c hc
  exact ⟨t, ht, hx⟩

/-- A curve of `W` with a known derivative, future timelike, is a timelike segment of the manifold `W`. -/
theorem isTimelikeSegment_of_hasDerivWithinAt {σ : TimeOrientation k} {n : ℕ∞ω} (hn : n ≠ 0) {γ : ℝ → W}
    {f : ℝ → E} {w : ℝ → E} {a b : ℝ} (hab : a < b) (hγ : ∀ t ∈ Icc a b, (γ t).1 = f t)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (w t) (Icc a b) t)
    (hw : ∀ t ∈ Icc a b, σ.IsFutureTimelike (x := γ t) (w t)) : σ.IsTimelikeSegment n γ a b := by
  have h0 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n (fun t ↦ (γ t).1) (Icc a b) :=
    (contMDiffOn_iff_contDiffOn.2 hf).congr hγ
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n γ (Icc a b) :=
    (forall₂_congr fun _ _ ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).symm).2 h0
  refine ⟨h1, fun t ht ↦ ?_⟩
  have h2 := (h1 t ht).mdifferentiableWithinAt hn
  have h3 := (h0 t ht).mdifferentiableWithinAt hn
  have h4 : (Metric.velocityOn (E := E) (fun t ↦ (γ t).1) (Icc a b) t : E) =
      Metric.velocityOn (E := E) γ (Icc a b) t := by
    unfold Metric.velocityOn mfderivWithin
    rw [if_pos h2, if_pos h3]; rfl
  have h5 : (Metric.velocityOn (E := E) (fun t ↦ (γ t).1) (Icc a b) t : E) = w t :=
    Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc hab t ht)
      ((hd t ht).congr hγ (hγ t ht)).hasFDerivWithinAt.hasMFDerivWithinAt
  exact (congrArg (fun v : E ↦ σ.IsFutureTimelike (x := γ t) v) (h4.symm.trans h5)).mpr (hw t ht)

variable [CompleteSpace E] {σ : TimeOrientation k} {n : ℕ∞} {S : Set E}

private theorem exists_flow_mem_of_future (hn : n ≠ 0) (hT : ContDiffOn ℝ n T W)
    (hS : σ.MeetsTimelikeCurvesOn n S) (hx : x ∈ W) (h0 : ∀ y ∈ W, T y ≠ 0)
    (hF : ∀ s (hs : (s, x) ∈ ODE.flowDomain T W), σ.IsFutureTimelike
      (x := ⟨ODE.flow T W (s, x), ODE.flow_mem W.isOpen (hT.of_le (by
        exact_mod_cast Order.one_le_iff_ne_zero.2 hn)) hs⟩) (T (ODE.flow T W (s, x)) : E)) :
    ∃ s, (s, x) ∈ ODE.flowDomain T W ∧ ODE.flow T W (s, x) ∈ S := by
  classical
  have hT1 : ContDiffOn ℝ 1 T W := hT.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  set J : Set ℝ := {s | (s, x) ∈ ODE.flowDomain T W} with hJ
  have hJo : J.OrdConnected := ODE.ordConnected_flowDomain x
  have hU : ∀ s ∈ J, ODE.flow T W (s, x) ∈ W := fun s hs ↦ ODE.flow_mem W.isOpen hT1 hs
  set γ : ℝ → W := fun s ↦ if hs : s ∈ J then ⟨_, hU s hs⟩ else ⟨x, hx⟩ with hγdef
  have hγ : ∀ s (hs : s ∈ J), γ s = ⟨ODE.flow T W (s, x), hU s hs⟩ := fun s hs ↦ by simp [hγdef, hs]
  have hsm : ContDiffOn ℝ n (fun s ↦ ODE.flow T W (s, x)) J :=
    (ODE.contDiffOn_flow hn W.isOpen hT).comp (by fun_prop : ContDiffOn ℝ n (fun s : ℝ ↦ (s, x)) J)
      fun s hs ↦ hs
  have hseg : ∀ a ∈ J, ∀ b ∈ J, a < b → σ.IsTimelikeSegment n γ a b := fun a ha b hb hab ↦ by
    have hsub := hJo.out ha hb
    refine isTimelikeSegment_of_hasDerivWithinAt hn' (f := fun s ↦ ODE.flow T W (s, x))
      (w := fun s ↦ T (ODE.flow T W (s, x))) hab (fun t h ↦ congrArg Subtype.val (hγ t (hsub h)))
      (hsm.mono hsub) (fun t h ↦ (ODE.hasDerivAt_flow W.isOpen hT1 (hsub h)).hasDerivWithinAt) fun t h ↦ ?_
    rw [hγ t (hsub h)]; exact hF t (hsub h)
  have hsmγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n γ J :=
    (forall₂_congr fun _ _ ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).symm).2
      ((contMDiffOn_iff_contDiffOn.2 hsm).congr fun s hs ↦ congrArg Subtype.val (hγ s hs))
  obtain ⟨s, hs, hsS⟩ := hS J γ
    { ordConnected := hJo
      left := fun t htJ r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r hr t htJ hrt⟩
      right := fun t htJ r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t htJ r hr hrt⟩
      nonempty := ⟨0, ODE.zero_mem_flowDomain.2 hx⟩
      mapsTo := fun _ _ ↦ trivial
      not_isFutureEnd := fun y _ h ↦ by
        refine not_isFutureEnd_flow (x := x) W.isOpen hT1 y.2 (h0 y y.2) fun O hO ↦ ?_
        obtain ⟨t, htJ, h1⟩ := h _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        exact ⟨t, htJ, fun s hs hts ↦ by have := h1 s hs hts; rwa [hγ s hs] at this⟩
      not_isPastEnd := fun y _ h ↦ by
        refine not_isPastEnd_flow (x := x) W.isOpen hT1 y.2 (h0 y y.2) fun O hO ↦ ?_
        obtain ⟨t, htJ, h1⟩ := h _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        exact ⟨t, htJ, fun s hs hts ↦ by have := h1 s hs hts; rwa [hγ s hs] at this⟩ } hsmγ
  exact ⟨s, hs, by rwa [hγ s hs] at hsS⟩

/-- **The maximal integral curve inside `W` of a timelike field `T` meets `S`**, if `S` meets the inextendible
timelike curves of the metric. The time orientation is any one: `T` is future-directed all along the curve, or
past-directed all along it. -/
theorem exists_flow_mem (hn : n ≠ 0) (hT : ContDiffOn ℝ n T W)
    (ht : ∀ y : W, k.form y (T y) (T y) < 0) (hS : σ.MeetsTimelikeCurvesOn n S) (hx : x ∈ W) :
    ∃ s, (s, x) ∈ ODE.flowDomain T W ∧ ODE.flow T W (s, x) ∈ S := by
  have hT1 : ContDiffOn ℝ 1 T W := hT.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  have hord := ODE.ordConnected_flowDomain (f := T) (U := (W : Set E)) x
  have hU : ∀ s, (s, x) ∈ ODE.flowDomain T W → ODE.flow T W (s, x) ∈ W := fun s hs ↦
    ODE.flow_mem W.isOpen hT1 hs
  have h0 : ∀ y ∈ W, T y ≠ 0 := fun y hy h ↦ by
    have := ht ⟨y, hy⟩; simp [h] at this
  let J : Set ℝ := {s | (s, x) ∈ ODE.flowDomain T W}
  haveI : PreconnectedSpace J := Subtype.preconnectedSpace hord.isPreconnected
  let G : J → ℝ := fun s ↦ k.form ⟨_, hU s.1 s.2⟩ (σ.field ⟨_, hU s.1 s.2⟩ : E) (T (ODE.flow T W (s.1, x)))
  have hGc : Continuous G := by
    have h1 : Continuous fun s : J ↦ ODE.flow T W (s.1, x) :=
      continuousOn_iff_continuous_restrict.1 (ODE.isIntegralCurveOn_flow W.isOpen hT1 x).continuousOn
    have h2 : Continuous fun s : J ↦ (⟨_, hU s.1 s.2⟩ : W) := h1.subtype_mk _
    exact ((k.continuous_form.comp h2).clm_apply (σ.continuous_field_opens_model.comp h2)).clm_apply
      ((continuousOn_iff_continuous_restrict.1 hT1.continuousOn).comp h2)
  have hG0 : ∀ s, G s ≠ 0 := fun s ↦ σ.val_field_ne_zero (Metric.IsTimelike.isCausalVector (ht _))
  by_cases hsgn : ∀ s, G s < 0
  · exact exists_flow_mem_of_future hn hT hS hx h0 fun s hs ↦ ⟨ht _, hsgn ⟨s, hs⟩⟩
  · push Not at hsgn
    obtain ⟨a, ha⟩ := hsgn
    have hpos : ∀ s, 0 < G s := fun s ↦ by
      by_contra hs
      obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hGc ⟨s, not_lt.1 hs⟩ ⟨a, ha⟩
      exact hG0 c hc
    have key : ∀ s (hs : (s, x) ∈ ODE.flowDomain T W) (y : W), y.1 = ODE.flow T W (s, x) →
        σ.IsFutureTimelike (x := y) ((-T) y : E) := by
      rintro s hs ⟨y, hy⟩ rfl
      constructor
      · change k.form _ (-T _) (-T _) < 0
        have h2 : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (w : E), B (-w) (-w) = B w w := fun B w ↦ by simp
        rw [h2]; exact ht ⟨_, hy⟩
      · change k.form _ (σ.field _ : E) (-T _) < 0
        rw [map_neg]; exact neg_lt_zero.2 (hpos ⟨s, hs⟩)
    obtain ⟨s, hs, hsS⟩ := exists_flow_mem_of_future (T := -T) hn hT.neg hS hx
      (fun y hy ↦ neg_ne_zero.2 (h0 y hy)) fun s hs ↦
        key (-s) (mem_flowDomain_neg.1 hs) _ (flow_neg W.isOpen hT1 s x)
    exact ⟨-s, mem_flowDomain_neg.1 hs, by rwa [flow_neg W.isOpen hT1] at hsS⟩

end TimeOrientation

/-! ## 3. The direct proof of ERS Lemma 4.70 -/

/-- **ERS Lemma 4.70 for two metrics** `k₁` on `U₁`, `k₂` on `U₂`, of which `T` is a timelike field: if `S`
is connected, in `U₁` and in `U₂`, met by the inextendible timelike curves of both, and every maximal integral
curve of `T` is in `S` for at most one **time**, then `U₁ ∩ U₂` is connected. This is the paper's proof; no
causality enters. « At most one time » and « at most one point » agree when `T` has no closed orbit. -/
theorem isConnected_inter_of_timelike [CompleteSpace E] {n : ℕ∞} (hn : n ≠ 0) (hT : ContDiff ℝ n T)
    {U₁ U₂ : Opens E} {k₁ : Metric E U₁} {k₂ : Metric E U₂} {σ₁ : TimeOrientation k₁}
    {σ₂ : TimeOrientation k₂} (ht₁ : ∀ y : U₁, k₁.form y (T y) (T y) < 0)
    (ht₂ : ∀ y : U₂, k₂.form y (T y) (T y) < 0) {S : Set E} (hS : IsConnected S) (hS₁ : S ⊆ U₁)
    (hS₂ : S ⊆ U₂) (hC₁ : σ₁.MeetsTimelikeCurvesOn n S) (hC₂ : σ₂.MeetsTimelikeCurvesOn n S)
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → ∀ s ∈ I, ∀ t ∈ I, γ s ∈ S → γ t ∈ S → s = t) :
    IsConnected ((U₁ : Set E) ∩ U₂) := by
  have hT1 : ContDiff ℝ 1 T := hT.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  obtain ⟨p, hp⟩ := hS.nonempty
  refine ⟨⟨p, hS₁ hp, hS₂ hp⟩, Causal.Causality.isPreconnected_of_segments hS.isPreconnected
    (fun s hs ↦ ⟨hS₁ hs, hS₂ hs⟩) fun x hx ↦ ?_⟩
  obtain ⟨s₁, hs₁, h1⟩ := TimeOrientation.exists_flow_mem hn hT.contDiffOn ht₁ hC₁ hx.1
  obtain ⟨s₂, hs₂, h2⟩ := TimeOrientation.exists_flow_mem hn hT.contDiffOn ht₂ hC₂ hx.2
  obtain ⟨hd₁, he₁⟩ := flow_univ_eq U₁.isOpen hT1 hs₁
  obtain ⟨hd₂, he₂⟩ := flow_univ_eq U₂.isOpen hT1 hs₂
  have hs : s₁ = s₂ := honce _ _ (isMaximalIntegralCurve_flow hT1 x) s₁ hd₁ s₂ hd₂ (by rwa [he₁])
    (by rwa [he₂])
  subst hs
  refine ⟨fun s ↦ ODE.flow T univ (s, x), 0, s₁, ?_, ODE.flow_zero x, by simpa only [he₁] using h1, ?_⟩
  · exact (ODE.isIntegralCurveOn_flow isOpen_univ hT1.contDiffOn x).continuousOn.mono
      ((ODE.ordConnected_flowDomain x).uIcc_subset (ODE.zero_mem_flowDomain.2 (mem_univ x)) hd₁)
  · rintro _ ⟨s, hs, rfl⟩
    have hm₁ := (ODE.ordConnected_flowDomain x).uIcc_subset (ODE.zero_mem_flowDomain.2 hx.1) hs₁ hs
    have hm₂ := (ODE.ordConnected_flowDomain x).uIcc_subset (ODE.zero_mem_flowDomain.2 hx.2) hs₂ hs
    refine ⟨?_, ?_⟩
    · change ODE.flow T univ (s, x) ∈ (U₁ : Set E)
      rw [(flow_univ_eq U₁.isOpen hT1 hm₁).2]; exact ODE.flow_mem U₁.isOpen hT1.contDiffOn hm₁
    · change ODE.flow T univ (s, x) ∈ (U₂ : Set E)
      rw [(flow_univ_eq U₂.isOpen hT1 hm₂).2]; exact ODE.flow_mem U₂.isOpen hT1.contDiffOn hm₂

/-! ## 4. A field timelike for one constant form has no closed orbit -/

/-- **A field timelike for a constant Lorentzian form stays in one cone**: some linear form is positive on it. -/
theorem exists_pos_of_isLorentzForm {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) (hT : Continuous T)
    (ht : ∀ x, B (T x) (T x) < 0) : ∃ L : E →L[ℝ] ℝ, ∀ x, 0 < L (T x) := by
  refine ⟨-B (T 0), fun x ↦ ?_⟩
  have h0 : ∀ x, B (T 0) (T x) ≠ 0 := fun x h ↦ by
    refine absurd (hB.pos_of_orthogonal (ht 0) h fun h' ↦ ?_) (not_lt.2 (ht x).le)
    have := ht x; simp [h'] at this
  by_contra hx
  have hx : 0 ≤ B (T 0) (T x) := by simpa using hx
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge ((B (T 0)).continuous.comp hT) ⟨0, (ht 0).le⟩ ⟨x, hx⟩
  exact h0 c hc

/-- A linear form positive on `T` increases along the integral curves. -/
theorem strictMonoOn_of_isIntegralCurveOn {L : E →L[ℝ] ℝ} {I : Set ℝ} {γ : ℝ → E}
    (hI : I.OrdConnected) (h : IsIntegralCurveOn γ (fun _ ↦ T) I) (hL : ∀ t ∈ I, 0 < L (T (γ t))) :
    StrictMonoOn (fun t ↦ L (γ t)) I := by
  have hder : ∀ s ∈ interior I, HasDerivAt (fun s ↦ L (γ s)) (L (T (γ s))) s := fun s hs ↦
    L.hasFDerivAt.comp_hasDerivAt s ((h s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.1 hs))
  refine strictMonoOn_of_deriv_pos hI.convex (L.continuous.comp_continuousOn h.continuousOn) fun s hs ↦ ?_
  rw [(hder s hs).deriv]; exact hL s (interior_subset hs)

/-- **`fieldLines T` is causal** when a linear form is positive on `T`. -/
theorem fieldLines_isCausal {L : E →L[ℝ] ℝ} (hL : ∀ x, 0 < L (T x)) : (fieldLines T).IsCausal := by
  have key : ∀ {x y : E}, FlowsTo T (⊤ : Opens E) x y → x = y ∨ L x < L y := by
    rintro x y ⟨t, ht, γ, hγ, -, rfl, rfl⟩
    rcases ht.eq_or_lt with rfl | ht
    · exact .inl rfl
    · exact .inr (strictMonoOn_of_isIntegralCurveOn ordConnected_Icc hγ (fun _ _ ↦ hL _) ⟨le_rfl, ht.le⟩
        ⟨ht.le, le_rfl⟩ ht)
  intro x y h h'
  rcases key h with h1 | h1
  · exact h1
  · rcases key h' with h2 | h2
    exacts [h2.symm, absurd h1 (lt_asymm h2)]

end Lorentz
