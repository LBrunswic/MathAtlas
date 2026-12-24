import Causal.Remarks.SingularFlow

/-!
# The radius about the singular lines, and a causal flow which keeps it

Programme target T-loc-singular-cauchy-causal (`programme/roadmap.toml`; layer 3, model `E_{≥0}`).
**No label is marked.** Cited: `lem:vecteur` — `ETT.tex:1751`.

At a singular point of an `E_{≥0}`-manifold two charts into the models differ by a screw motion
`(t, z) ↦ (t + s, ζz)`, `|ζ| = 1` (`SingularSmooth.exists_screw_modelChart`). So `|z|²` is the same in all of
them near that point, and the vertical field too.

* **`exists_radius`**: a smooth function `R` on `M` which is `|z|²` near every singular point, in every
  chart into a model.
* **`exists_flow_radius`**: a complete causal flow of `M` which keeps `Sing(M)`, and keeps `R` as long
  as the orbit is in some fixed neighbourhood `O` of `Sing(M)`; in `O`, `R` vanishes exactly on
  `Sing(M)`. No causality is asked of `M`. It is the flow of `Causal.Remarks.SingularFlow`, for a field
  which is moreover vertical near the singular lines.

## SCOPE (disclosed)

* `R` is `|z|²` near the singular points only. Nothing is claimed of it elsewhere, not even its sign, and the
  flow keeps it only while the orbit stays in `O`.
* `exists_flow_radius` repeats the construction of the flow in `SingularSmooth.exists_vecteur_isCausalFlow`,
  for a field with one more condition.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Complex Manifold Bundle
open scoped ContDiff

universe u

namespace SingularCauchyCausal

open SingularSmooth MassAModelsInstance

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- `|z|²`, on `ℝ × ℂ`. -/
noncomputable def sqNorm (p : ℝ × ℂ) : ℝ := ‖p.2‖ ^ 2

theorem contDiff_sqNorm : ContDiff ℝ ∞ sqNorm := contDiff_snd.norm_sq ℝ

/-- `R` is `|z|²` near the singular point `q`, in every chart into a model. -/
def IsRadiusAt (R : M → ℝ) (q : M) : Prop :=
  ∀ (o : Option {κ : ℝ // 0 < κ}) (f : OpenPartialHomeomorph M (MassAModel o)),
    IsAEChart (Flat.isom 2) (Minkowski 2) f → q ∈ f.source →
      ∀ᶠ y in 𝓝 q, R y = sqNorm (modelChart AxisChange.refl f y)

/-- At a singular point `|z|²` does not depend on the chart. -/
theorem isRadiusAt_of_chart {R : M → ℝ} {q : M} (hq : q ∈ Sing (Flat.isom 2) (Minkowski 2) M)
    {o : Option {κ : ℝ // 0 < κ}} {f : OpenPartialHomeomorph M (MassAModel o)}
    (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f) (hqf : q ∈ f.source)
    (hR : ∀ᶠ y in 𝓝 q, R y = sqNorm (modelChart AxisChange.refl f y)) : IsRadiusAt R q := by
  intro o' f' hf' hqf'
  obtain ⟨s, ζ, hζ, hev⟩ := exists_screw_modelChart (h := AxisChange.refl) hf hf' hqf hqf' hq
  filter_upwards [hR, hev] with y h1 h2
  rw [h1, h2, sqNorm, sqNorm, norm_mul, hζ, one_mul]

variable [T2Space M] [SecondCountableTopology M]

/-- **The radius**: a smooth function which is `|z|²` near every singular point. -/
theorem exists_radius (hcov : SFALocal.MassACovered M) :
    letI := smoothStructure hcov AxisChange.refl
    ∃ R : M → ℝ, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ R ∧
      ∀ q ∈ Sing (Flat.isom 2) (Minkowski 2) M, IsRadiusAt R q := by
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ℝ × ℂ) M
  -- local radii
  have hloc : ∀ p : M, ∃ (U : Set M) (g : M → ℝ), IsOpen U ∧ p ∈ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ g U ∧
      ∀ q ∈ Sing (Flat.isom 2) (Minkowski 2) M, q ∈ U → IsRadiusAt g q := by
    intro p
    by_cases hp : p ∈ Sing (Flat.isom 2) (Minkowski 2) M
    · obtain ⟨o, f, ho, hf, hpf⟩ := exists_modelChart_of_mem_sing hcov hp
      have ha : modelChart AxisChange.refl f ∈ atlas (ℝ × ℂ) M := Or.inr ⟨o, f, ho, hf, rfl⟩
      refine ⟨f.source, fun y => sqNorm (modelChart AxisChange.refl f y), f.open_source, hpf, ?_,
        fun q hq hqf => isRadiusAt_of_chart hq hf hqf (Eventually.of_forall fun _ => rfl)⟩
      have h1 := contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, ℝ × ℂ)) (n := ∞)
        (IsManifold.subset_maximalAtlas ha)
      rw [modelChart_source] at h1
      exact contDiff_sqNorm.contMDiff.comp_contMDiffOn h1
    · exact ⟨Reg (Flat.isom 2) (Minkowski 2) M, fun _ => 0, isOpen_reg _ _ _, not_not.1 hp,
        contMDiffOn_const, fun q hq hqU => absurd hqU hq⟩
  choose U g hU hpU hg hgR using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × ℂ) (M := M) isClosed_univ U
    hU fun x _ => mem_iUnion.2 ⟨x, hpU x⟩
  refine ⟨fun x => ∑ᶠ i, ρ i x • g i x, hρ.contMDiff_finsum_smul hU hg, fun q hq o f hf hqf => ?_⟩
  have h1 : ∀ᶠ y in 𝓝 q, ∀ i ∈ ρ.fintsupport q,
      g i y = sqNorm (modelChart AxisChange.refl f y) := by
    rw [eventually_all_finset]
    intro i hi
    exact hgR i q hq (hρ i ((ρ.mem_fintsupport_iff q i).1 hi)) o f hf hqf
  filter_upwards [h1, ρ.eventually_finsupport_subset q] with y h2 h3
  rw [← ρ.sum_finsupport_smul_eq_finsum (x₀ := y) g,
    Finset.sum_congr rfl fun i hi => by rw [h2 i (h3 hi)], ← Finset.sum_smul,
    ρ.sum_finsupport y (mem_univ y), one_smul]

/-- **A causal flow which keeps the radius near the singular lines.** -/
theorem exists_flow_radius {C : Causality M}
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    ∃ (φ : Flow ℝ M) (R : M → ℝ) (O : Set M), C.IsCausalFlow φ ∧
      (∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) M, ∀ t,
        φ t x ∈ Sing (Flat.isom 2) (Minkowski 2) M) ∧ Continuous R ∧
      IsOpen O ∧ Sing (Flat.isom 2) (Minkowski 2) M ⊆ O ∧
      (∀ y ∈ O, 0 ≤ R y ∧ (R y = 0 ↔ y ∈ Sing (Flat.isom 2) (Minkowski 2) M)) ∧
      ∀ (x : M) (a b : ℝ), a ≤ b → (∀ t ∈ Icc a b, φ t x ∈ O) → R (φ b x) = R (φ a x) := by
  have hcov := SFALocal.massACovered_of_isoChartsCover hC
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ℝ × ℂ) M
  obtain ⟨R, hRs, hR⟩ := exists_radius hcov
  -- the neighbourhoods on which a chart at a singular point computes `R`
  let W : M → Set M := fun p => (chartAt (ℝ × ℂ) p).source ∩
    interior {y | R y = sqNorm (chartAt (ℝ × ℂ) p y)}
  have hchart : ∀ p ∈ Sing (Flat.isom 2) (Minkowski 2) M, ∃ (o : Option {κ : ℝ // 0 < κ})
      (f : OpenPartialHomeomorph M (MassAModel o)), o ≠ some twoPi ∧
        IsAEChart (Flat.isom 2) (Minkowski 2) f ∧ chartAt (ℝ × ℂ) p = modelChart AxisChange.refl f := by
    intro p hp
    have hc : chartAt (ℝ × ℂ) p ∈ smoothAtlas M AxisChange.refl := chart_mem_atlas _ p
    rcases hc with ⟨e, he, hce⟩ | h1
    · have hpe := mem_chart_source (ℝ × ℂ) p
      rw [hce, flatChart_source] at hpe
      exact absurd (mem_support.2 ⟨e, he, hpe⟩) hp
    · exact h1
  have hWo : ∀ p, IsOpen (W p) := fun p => (chartAt (ℝ × ℂ) p).open_source.inter isOpen_interior
  have hpW : ∀ p ∈ Sing (Flat.isom 2) (Minkowski 2) M, p ∈ W p := by
    intro p hp
    refine ⟨mem_chart_source _ p, mem_interior_iff_mem_nhds.2 ?_⟩
    obtain ⟨o, f, -, hf, hcf⟩ := hchart p hp
    have hpf := mem_chart_source (ℝ × ℂ) p
    rw [hcf, modelChart_source] at hpf
    have := hR p hp o f hf hpf
    rw [← hcf] at this
    exact this
  set O₁ : Set M := ⋃ p ∈ Sing (Flat.isom 2) (Minkowski 2) M, W p with hO₁
  have hO₁o : IsOpen O₁ := isOpen_biUnion fun p _ => hWo p
  have hSO₁ : Sing (Flat.isom 2) (Minkowski 2) M ⊆ O₁ := fun p hp =>
    mem_biUnion hp (hpW p hp)
  obtain ⟨O, hO, hSO, hOO₁⟩ := normal_exists_closure_subset
    (isOpen_reg (Flat.isom 2) (Minkowski 2) M).isClosed_compl hO₁o hSO₁
  -- the field
  obtain ⟨X, hX⟩ : ∃ X : Cₛ^∞⟮𝓘(ℝ, ℝ × ℂ); ℝ × ℂ, (TangentSpace 𝓘(ℝ, ℝ × ℂ) : M → Type _)⟯,
      ∀ x : M, IsFutureParallel AxisChange.refl x (X x) ∧
        (x ∈ closure O → (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) R x (X x) : ℝ) = 0) := by
    refine exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, ℝ × ℂ) (n := ⊤)
      (F_fiber := ℝ × ℂ) (TangentSpace 𝓘(ℝ, ℝ × ℂ) : M → Type _)
      (fun x => {v | IsFutureParallel AxisChange.refl x v ∧
        (x ∈ closure O → (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) R x v : ℝ) = 0)}) (fun x => ?_) fun x₀ => ?_
    · intro v hv w hw a b ha hb hab
      refine ⟨convex_isFutureParallel AxisChange.refl x hv.1 hw.1 ha hb hab, fun hx => ?_⟩
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
      have h1 := congrArg (fun r : ℝ => a • r) (hv.2 hx)
      have h2 := congrArg (fun r : ℝ => b • r) (hw.2 hx)
      exact (congrArg₂ (· + ·) h1 h2).trans
        (show a * (0 : ℝ) + b * (0 : ℝ) = 0 by ring)
    · by_cases hx₀ : x₀ ∈ O₁
      · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx₀
        obtain ⟨V, hV, hV1⟩ := exists_vertical_section p
        refine ⟨W p, (hWo p).mem_nhds hxp, V, hV.mono inter_subset_left, fun y hy =>
          ⟨isFutureParallel_of_mfderiv rfl (chart_mem_atlas _ p) hy.1 (hV1 y hy.1), fun _ => ?_⟩⟩
        have hev : R =ᶠ[𝓝 y] (sqNorm ∘ chartAt (ℝ × ℂ) p) := mem_interior_iff_mem_nhds.1 hy.2
        have hd := (contDiff_sqNorm.differentiable (by simp)).differentiableAt
          (x := chartAt (ℝ × ℂ) p y)
        have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (chartAt (ℝ × ℂ) p) y :=
          mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ × ℂ)) (chart_mem_atlas _ p) hy.1
        rw [((hd.hasFDerivAt.hasMFDerivAt.comp y hc.hasMFDerivAt).congr_of_eventuallyEq hev).mfderiv]
        show fderiv ℝ sqNorm (chartAt (ℝ × ℂ) p y)
          (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (chartAt (ℝ × ℂ) p) y (V y)) = 0
        rw [hV1 y hy.1]
        -- `|z|²` does not vary along `(1, 0)`
        have h1 : HasDerivAt (fun s : ℝ => chartAt (ℝ × ℂ) p y + s • ((1, 0) : ℝ × ℂ))
            ((1, 0) : ℝ × ℂ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1, 0) : ℝ × ℂ)).const_add
            (chartAt (ℝ × ℂ) p y)
        have h2 : HasDerivAt (fun s : ℝ => sqNorm (chartAt (ℝ × ℂ) p y + s • ((1, 0) : ℝ × ℂ)))
            (fderiv ℝ sqNorm (chartAt (ℝ × ℂ) p y) (1, 0)) 0 := by
          have h0 : HasFDerivAt sqNorm (fderiv ℝ sqNorm (chartAt (ℝ × ℂ) p y))
              (chartAt (ℝ × ℂ) p y + (0 : ℝ) • ((1, 0) : ℝ × ℂ)) := by
            rw [zero_smul, add_zero]; exact hd.hasFDerivAt
          exact h0.comp_hasDerivAt (0 : ℝ) h1
        refine h2.unique ?_
        have h3 : (fun s : ℝ => sqNorm (chartAt (ℝ × ℂ) p y + s • ((1, 0) : ℝ × ℂ))) =
            fun _ => sqNorm (chartAt (ℝ × ℂ) p y) := by
          funext s; simp [sqNorm]
        rw [h3]
        exact hasDerivAt_const _ _
      · obtain ⟨V, hV, hV1⟩ := exists_vertical_section x₀
        refine ⟨(chartAt (ℝ × ℂ) x₀).source ∩ (closure O)ᶜ,
          ((chartAt (ℝ × ℂ) x₀).open_source.inter isClosed_closure.isOpen_compl).mem_nhds
            ⟨mem_chart_source _ x₀, fun h => hx₀ (hOO₁ h)⟩, V, hV.mono inter_subset_left,
          fun y hy => ⟨isFutureParallel_of_mfderiv rfl (chart_mem_atlas _ x₀) hy.1 (hV1 y hy.1),
            fun h => absurd h hy.2⟩⟩
  -- its flow
  obtain ⟨f, hf, Φ, h0, hΦ, hcont⟩ := exists_complete_rescaling_continuous X
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent 1
      (fun x => (⟨x, f x • X x⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) M)) :=
    (f.contMDiff.smul_section X.contMDiff).of_le (by norm_cast)
  obtain ⟨φ, hφ⟩ := exists_flow_of_isMIntegralCurve hw h0 hΦ hcont
  have hint : ∀ x, IsMIntegralCurve (fun t => φ t x) fun y => f y • X y := fun x => by
    have : (fun t => φ t x) = fun t => Φ t x := funext fun t => hφ t x
    rw [this]; exact hΦ x
  have hv : ∀ x, IsFutureParallel AxisChange.refl x (f x • X x) := fun x => (hX x).1.smul (hf x)
  have hatlas := isAtlasCausality_of_isoChartsCover hC
  have hcurve : ∀ x, C.CausalCurveIn ⊤ univ (fun t => φ t x) := fun x =>
    ⟨⟨0, trivial⟩, ordConnected_univ, fun a _ b _ =>
      causalCurveOn_of_isMIntegralCurve (h := AxisChange.refl) rfl hcov hatlas hw hv (hint x) a b⟩
  have hns : ∀ x, ∃ t, φ t x ≠ x := fun x => by
    obtain ⟨t, ht⟩ := exists_ne_of_isMIntegralCurve (h := AxisChange.refl) rfl hcov hv (hint x) 0
    exact ⟨t, by simpa [Flow.map_zero_apply] using ht⟩
  refine ⟨φ, R, O, Causality.IsCausalFlow.of_causalCurveIn hcurve hns, fun x hx t => ?_,
    hRs.continuous, hO, hSO, fun y hy => ?_, fun x a b hab hx => ?_⟩
  · exact forall_mem_sing (h := AxisChange.refl) rfl hw hv (hint x) (t₀ := 0)
      (by simpa [Flow.map_zero_apply] using hx) t
  · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hOO₁ (subset_closure hy))
    obtain ⟨o, g, ho, hg, hcg⟩ := hchart p hp
    have h1 : R y = sqNorm (chartAt (ℝ × ℂ) p y) :=
      (interior_subset hyp.2 : y ∈ {y | R y = sqNorm (chartAt (ℝ × ℂ) p y)})
    have hyg := hyp.1
    rw [hcg, modelChart_source] at hyg
    rw [h1, hcg, mem_sing_iff_modelChart AxisChange.refl ho hg hyg, sqNorm]
    exact ⟨by positivity, by simp⟩
  · have hd : ∀ t ∈ Icc a b, HasDerivAt (fun t => R (φ t x)) 0 t := by
      intro t ht
      have h1 := hasDerivAt_comp_of_hasMFDerivAt (hint x t)
        ((hRs.contMDiffAt (x := φ t x)).mdifferentiableAt (by simp))
      have h2 : (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) R (φ t x) (f (φ t x) • X (φ t x)) : ℝ) = 0 := by
        rw [ContinuousLinearMap.map_smul]
        exact (congrArg (fun r : ℝ => f (φ t x) • r) ((hX _).2 (subset_closure (hx t ht)))).trans
          (mul_zero _)
      exact h2 ▸ h1
    exact constant_of_has_deriv_right_zero
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩

end Manifold

end SingularCauchyCausal

end Causal
