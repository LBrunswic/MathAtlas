import Causal.Cone.Time.Transfer
import Causal.Cone.Time.Slice
import Causal.Remarks.SingularConeHyperbolic

/-!
# A globally hyperbolic singular flat spacetime has a smooth Cauchy time function

Target `T-loc-singular-smooth-cauchy-time` (layer 3, `E_{≥0}`). No label of ETT is certified; cited: `theo:geroch_sing` — `ETT.tex:1771–1779`:

> Let $M$ be a singular flat spacetime. The following are equivalent: (i) $M$ is globally hyperbolic; (ii) $M$ admits a Cauchy time function; (iii) $M$ admits a Cauchy hypersurface.
> Moreover, if $\Sigma$ is a Cauchy surface of $M$, then $M$ is homeomorphic to $\Sigma\times \RR$.

ETT's time functions are continuous, and (i) ⇒ (ii), (iii) with a continuous function is `Causal.Remarks.SingularRowsGeroch`. Here (i) gives a function of class `C^∞`, and Cauchy surfaces of class `C^∞`.

`M` is an `E_{≥0}`-manifold, Hausdorff, second countable, globally hyperbolic, with its causality of record `C` and the smooth structure of `Causal.Remarks.SingularSmooth` (charts `(t, r e^{2πiθ/κ})` and
`(τ, r e^{iθ})` at the singular points).

* **`exists_smooth_cauchyTimeFunction`**: there is `T` of class `C^∞` on `M`, singular lines and BTZ lines included, with `dT > 0` on the closed hull of the causal cones, strictly increasing along `≤`, without critical point; it is
  a Cauchy time function for the causality of ETT, with its own `≪`, and every level is a Cauchy surface.
* `globallyHyperbolic_iff_exists_isSteep`: conversely such a `T`, steep for a proper function, makes `M` globally hyperbolic.
* **`exists_chart_fst_eq_time`**: near every point there is a chart of class `C^∞` whose first coordinate is `T`, and which reads the singular line as an axis `{(t, 0)}`, if the point is on one. So
  **`isClosedSurface_level`**: every level `T⁻¹(s)` is a closed surface of class `C^∞`, transverse to the singular lines.
* `deriv_line_pos`: `T` has a positive derivative along each singular line, in the coordinates of the model.

## Hypothesis checklist

| `theo:geroch_sing` | here |
|---|---|
| a singular flat spacetime | ✓ as ruled (DEC-25, DEC-150, DEC-151, DEC-152, DEC-167): `[SingularGXStructure (Flat.isom 2) (Minkowski 2) M]`, `C` with `IsoChartsCoverDEC25`; ⚠ weakened: connected not used |
| Hausdorff, second countable | ✓ carried |
| strongly causal (DEC-18) | ⚠ weakened: not asked, it follows from (i) |
| (ii), a Cauchy time function | ✓ `Causality.IsCauchyTimeFunction`, strictly increasing along `≤` (DEC-15); more than the paper: `C^∞`, `dT > 0` on the cones |
| (iii), a Cauchy hypersurface | ✓ `Causality.IsCauchySurface` (DEC-14); more than the paper: a surface of class `C^∞`, transverse to the lines |

## SCOPE (disclosed)

* **The smooth structure is a choice** (`AxisChange.refl`, cylindrical coordinates): the regular part does not determine it (`SingularSmooth.exists_two_smooth_structures`), and `T` is smooth for this one.
  « Smooth at the singular lines » has no other meaning. By hand, in the coordinates `(t + |z|, z)` of `AxisChange.shear` the same `T` is not differentiable at any singular point, since `∂T/∂t > 0` there. That `T` is a Cauchy time function, that its
  levels are Cauchy surfaces, and the smoothness off the lines, do not depend on the choice.
* `T` is of class `C^∞`, not analytic, though the structure is analytic.
* (ii) ⇒ (i) and (iii) ⇒ (i) for a continuous function or any Cauchy surface are not here, nor « Moreover ». `M` is not split by a diffeomorphism: `T-cone-smooth-splitting`.
* `T` is not asked to be adapted to a given Cauchy surface.
* « Transverse » is said by charts: the level is `{first coordinate = 0}` and the line `{second coordinate = 0}` in one chart. mathlib has no embedded submanifold at the pin, and the levels are not made into manifolds.
* That a BTZ line carries no `≪` of open cones (OQ-217) plays no part: `≤` is that of the hull, and `≪` is inside `≤`.
* The existence of `T` and the hull nowhere empty were first compiled by the audit of `T-cone-hyperbolic-stable`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u

namespace SingularSmoothTime

open SingularSmooth SingularCone MassAModelsInstance

/-! ### Cones and functions in a chart -/

section Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {a : OpenPartialHomeomorph M F}
  {S : Set (TangentBundle 𝓘(ℝ, F) F)}

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A chart that matches two sets of vectors, the second one not empty over `a x`: the first is not empty over `x`. -/
theorem coneAt_nonempty_of_matches {S' : Set (TangentBundle 𝓘(ℝ, E) M)} (ha : IsC1Chart E F a) (h : Matches a S' S) {x : M} (hx : x ∈ a.source)
    {w : F} (hw : (⟨a x, w⟩ : TangentBundle 𝓘(ℝ, F) F) ∈ S) : (coneAt S' x).Nonempty := by
  have h1 := (h.symm ha ⟨a x, w⟩ (a.map_source hx)).1 hw
  have h2 : ∀ p ∈ S', p.1 = x → (coneAt S' x).Nonempty := by rintro ⟨y, v⟩ hp rfl; exact ⟨v, hp⟩
  exact h2 _ h1 (a.left_inv hx)

/-- A function that increases on the cones has a positive derivative, read in a chart, on the vectors that the chart matches with the cones. -/
theorem fderiv_pos_of_matches {C : ClosedConeField E M} (ha : IsC1Chart E F a) (h : Matches a C.carrier S) {T : M → ℝ}
    (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T) (hinc : ∀ x, IncAt C T x) {x : M} (hx : x ∈ a.source) {w : F}
    (hw : (⟨a x, w⟩ : TangentBundle 𝓘(ℝ, F) F) ∈ S) : 0 < fderiv ℝ (T ∘ a.symm) (a x) w := by
  have hx' := a.map_source hx
  have h1 := hinc _ _ ((h.symm ha ⟨a x, w⟩ hx').1 hw)
  have h2 := mfderiv_comp (a x) ((hT _).mdifferentiableAt one_ne_zero) ((ha.contMDiffAt_symm _ hx').mdifferentiableAt one_ne_zero)
  rw [mfderiv_eq_fderiv] at h2
  exact h1.trans_eq (congrArg (fun L : F →L[ℝ] ℝ ↦ L w) h2).symm

end Chart

/-- `(1, 0)` is causal for the closed cones of every model. -/
theorem one_zero_mem_modelCone (o : Option {κ : ℝ // 0 < κ}) (z : ℂ) : ((1, 0) : V) ∈ modelCone o z := by
  refine ⟨by simp, by simp [(slopeOf_pos o).le], ?_⟩
  have h0 : ∀ l, stretch l 0 = 0 := fun l ↦ Complex.ext (by simp [stretch]) (by simp [stretch])
  rcases o with _ | κ <;> simp [coneForm, h0]

/-! ### The theorem -/

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- **The first axis is causal in the charts of the smooth atlas**: `T` increasing on the hull has `∂T/∂t > 0` there, on the singular lines as off them. -/
theorem fderiv_pos_of_mem_smoothAtlas (hcov : SFALocal.MassACovered M) :
    letI := smoothStructure hcov AxisChange.refl
    haveI := isManifold_infty hcov AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 1 T → (∀ x, IncAt (singularField M) T x) →
      ∀ a ∈ smoothAtlas M AxisChange.refl, ∀ x ∈ a.source, 0 < fderiv ℝ (T ∘ a.symm) (a x) ((1, 0) : V) := by
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  rintro T hT hinc a (⟨e, he, rfl⟩ | ⟨o, f, ho, hf, rfl⟩) x hx
  · rw [flatChart_source] at hx
    have h1 : (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) : Minkowski 2) ∈ slopeClosed (EuclideanSpace ℝ (Fin 2)) 1 := ⟨by simp, by simp⟩
    have hC1 := isC1Chart_flat (M := M) rfl he
    have h2 := fderiv_pos_of_matches hC1 (matches_hull_flat (M := M) rfl he) hT hinc hx (w := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) h1
    have h3 : DifferentiableAt ℝ (T ∘ e.symm) (e x) := mdifferentiableAt_iff_differentiableAt.1
      (((hT _).mdifferentiableAt one_ne_zero).comp _ ((hC1.contMDiffAt_symm _ (e.map_source hx)).mdifferentiableAt one_ne_zero))
    have h4 : T ∘ (flatChart e).symm = (T ∘ e.symm) ∘ planeCoord.symm := rfl
    have h5 : flatChart e x = planeCoord (e x) := rfl
    have h6 : planeCoord.symm ((1, 0) : V) = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, planeCoord_apply]; simp
    have h7 : HasFDerivAt ((T ∘ e.symm) ∘ planeCoord.symm) ((fderiv ℝ (T ∘ e.symm) (e x)).comp (planeCoord.symm : V →L[ℝ] Minkowski 2)) (planeCoord (e x)) := by
      refine HasFDerivAt.comp _ ?_ planeCoord.symm.hasFDerivAt
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact h3.hasFDerivAt
    rw [h4, h5, h7.fderiv, ContinuousLinearMap.comp_apply]
    exact h2.trans_eq (congrArg _ h6.symm)
  · exact fderiv_pos_of_matches (isC1Chart_of_mem_atlas (M := M) (Or.inr ⟨o, f, ho, hf, rfl⟩ : modelChart AxisChange.refl f ∈ smoothAtlas M AxisChange.refl))
      (matches_hull_modelChart (M := M) rfl ho hf) hT hinc hx (one_zero_mem_modelCone o _)

/-- **The hull of the causal cones is nowhere empty.** -/
theorem singularField_nonempty (hcov : SFALocal.MassACovered M) :
    letI := smoothStructure hcov AxisChange.refl
    haveI := isManifold_infty hcov AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ x : M, (coneAt (singularField M).carrier x).Nonempty := by
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  intro x
  by_cases hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    have h1 : (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) : Minkowski 2) ∈ slopeClosed (EuclideanSpace ℝ (Fin 2)) 1 := ⟨by simp, by simp⟩
    exact coneAt_nonempty_of_matches (isC1Chart_flat rfl he) (matches_hull_flat rfl he) hxe h1
  · obtain ⟨o, f, ho, hf, hxf⟩ := exists_modelChart_of_mem_sing hcov hx
    exact coneAt_nonempty_of_matches (isC1Chart_of_mem_atlas (Or.inr ⟨o, f, ho, hf, rfl⟩ : modelChart AxisChange.refl f ∈ atlas V M))
      (matches_hull_modelChart rfl ho hf) (by rwa [modelChart_source]) (one_zero_mem_modelCone o _)

variable {C : Causality M}

/-- **A globally hyperbolic `E_{≥0}`-manifold has a Cauchy time function of class `C^∞`**, for the cylindrical coordinates at the singular lines, BTZ lines included. `T` increases on the closed hull of the causal cones, and strictly along `≤`; it
has no critical point; it is a Cauchy time function of ETT's causality; every level is a Cauchy surface. For every proper `ρ` of class `C¹`, `T` can be taken with `dT ≥ |dρ|` on the cones. -/
theorem exists_smooth_cauchyTimeFunction_steep [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hG : C.GloballyHyperbolic) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI := isManifold_infty (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ ρ : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 1 ρ → IsProperMap ρ →
      ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ T ∧ IsSteep (singularField M) ρ T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
        (∀ x, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) T x ≠ 0) ∧ C.IsCauchyTimeFunction T ∧ ∀ s, C.IsCauchySurface (T ⁻¹' {s}) := by
  have hcov := SFALocal.massACovered_of_isoChartsCover hC
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  intro ρ hρ hprop
  exact ((singularField_isHyperbolic_iff hC).2 hG).exists_smooth_cauchyTimeFunction (n := ∞) (by norm_cast) le_rfl (singularField_nonempty hcov)
    (hull_le_iff hC) (SFALocal.causallyArcConnected C.absolutelyMinimal hC) hρ hprop

/-- **A globally hyperbolic `E_{≥0}`-manifold has a Cauchy time function of class `C^∞`**: `exists_smooth_cauchyTimeFunction_steep` without the proper function. -/
theorem exists_smooth_cauchyTimeFunction [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hG : C.GloballyHyperbolic) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI := isManifold_infty (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ T ∧ (∀ x, IncAt (singularField M) T x) ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
      (∀ x, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) T x ≠ 0) ∧ C.IsCauchyTimeFunction T ∧ ∀ s, C.IsCauchySurface (T ⁻¹' {s}) := by
  have hcov := SFALocal.massACovered_of_isoChartsCover hC
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  obtain ⟨ρ, hρ, -, hprop⟩ := exists_contMDiff_isProperMap V M (n := 1) le_rfl (by exact_mod_cast le_top)
  obtain ⟨T, h1, h2, h3⟩ := exists_smooth_cauchyTimeFunction_steep hC hG ρ hρ hprop
  exact ⟨T, h1, h2.incAt, h3⟩

/-- **Globally hyperbolic is « there are a proper `ρ` and a `T` steep for it »**, both of class `C^∞`. -/
theorem globallyHyperbolic_iff_exists_isSteep [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI := isManifold_infty (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    C.GloballyHyperbolic ↔ ∃ ρ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ ρ ∧ IsProperMap ρ ∧ ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ T ∧
      IsSteep (singularField M) ρ T := by
  have hcov := SFALocal.massACovered_of_isoChartsCover hC
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  exact (singularField_isHyperbolic_iff hC).symm.trans (ClosedConeField.isHyperbolic_iff_exists_isSteep (n := ∞) (by norm_cast) le_rfl)

/-! ### The levels -/

/-- **`S` is a closed surface of class `C^n`** of the structure `cs`: near each of its points a chart reads it as `{first coordinate = 0}` (compare `IsClosedLineSubmanifold`). -/
def IsClosedSurface {N : Type*} [TopologicalSpace N] (cs : ChartedSpace (ℝ × ℂ) N) (n : ℕ∞ω) (S : Set N) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, ∃ a ∈ maxAtlas cs n, x ∈ a.source ∧ ∀ y ∈ a.source, y ∈ S ↔ (a y).1 = 0

/-- **`T` is the first coordinate of a chart, near every point**, and at a singular point the chart reads the singular line as `{second coordinate = 0}`. -/
theorem exists_chart_fst_eq_time (hcov : SFALocal.MassACovered M) :
    letI := smoothStructure hcov AxisChange.refl
    haveI := isManifold_infty hcov AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ T → (∀ x, IncAt (singularField M) T x) →
      ∀ (s : ℝ) (x : M), ∃ b ∈ maxAtlas (smoothStructure hcov AxisChange.refl) ∞, x ∈ b.source ∧ (∀ y ∈ b.source, (b y).1 = T y - s) ∧
        (x ∈ Sing (Flat.isom 2) (Minkowski 2) M → ∀ y ∈ b.source, y ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔ (b y).2 = 0) := by
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  intro T hT hinc s x
  -- the chart to start from
  obtain ⟨a, ha, hxa, haS⟩ : ∃ a ∈ smoothAtlas M AxisChange.refl, x ∈ a.source ∧
      (x ∈ Sing (Flat.isom 2) (Minkowski 2) M → ∀ y ∈ a.source, y ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔ (a y).2 = 0) := by
    by_cases hx : x ∈ Sing (Flat.isom 2) (Minkowski 2) M
    · obtain ⟨o, f, ho, hf, hxf⟩ := exists_modelChart_of_mem_sing hcov hx
      refine ⟨_, Or.inr ⟨o, f, ho, hf, rfl⟩, by rwa [modelChart_source], fun _ y hy ↦ ?_⟩
      rw [modelChart_source] at hy
      exact mem_sing_iff_modelChart AxisChange.refl ho hf hy
    · obtain ⟨a, ha, hxa⟩ := exists_mem_smoothAtlas hcov AxisChange.refl x
      exact ⟨a, ha, hxa, fun h ↦ absurd h hx⟩
  have hpos := fderiv_pos_of_mem_smoothAtlas hcov T (hT.of_le (by norm_cast)) hinc a ha x hxa
  have hamax : a ∈ maxAtlas (smoothStructure hcov AxisChange.refl) ∞ := smoothAtlas_subset_maxAtlas hcov AxisChange.refl ∞ ha
  have hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ fun y ↦ T y - s := hT.sub contMDiff_const
  have hfa : ContDiffOn ℝ ∞ ((fun y ↦ T y - s) ∘ a.symm) a.target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hamax))
  have hd : fderiv ℝ ((fun y ↦ T y - s) ∘ a.symm) (a x) ((1, 0) : V) = fderiv ℝ (T ∘ a.symm) (a x) (1, 0) :=
    congrArg (fun L : V →L[ℝ] ℝ ↦ L (1, 0)) (fderiv_sub_const (f := T ∘ a.symm) s)
  obtain ⟨b, hb, hxb, hba, hbe⟩ := exists_chart_fst_eq (n := ∞) (by norm_cast) hamax hfa hxa (by rw [hd]; exact hpos.ne')
  exact ⟨b, hb, hxb, fun y hy ↦ by rw [hbe y hy], fun hx y hy ↦ by rw [hbe y hy]; exact haS hx y (hba hy)⟩

/-- **The levels are closed surfaces of class `C^∞`, transverse to the singular lines**: near a singular point of the level one chart reads the level as `{(0, z)}` and the line as `{(t, 0)}`. -/
theorem isClosedSurface_level (hcov : SFALocal.MassACovered M) :
    letI := smoothStructure hcov AxisChange.refl
    haveI := isManifold_infty hcov AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ T → (∀ x, IncAt (singularField M) T x) → ∀ s : ℝ,
      IsClosedSurface (smoothStructure hcov AxisChange.refl) ∞ (T ⁻¹' {s}) ∧
        ∀ x ∈ T ⁻¹' {s} ∩ Sing (Flat.isom 2) (Minkowski 2) M, ∃ b ∈ maxAtlas (smoothStructure hcov AxisChange.refl) ∞, x ∈ b.source ∧
          ∀ y ∈ b.source, (y ∈ T ⁻¹' {s} ↔ (b y).1 = 0) ∧ (y ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔ (b y).2 = 0) := by
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  intro T hT hinc s
  have key : ∀ {b : OpenPartialHomeomorph M (ℝ × ℂ)}, (∀ y ∈ b.source, (b y).1 = T y - s) → ∀ y ∈ b.source, y ∈ T ⁻¹' {s} ↔ (b y).1 = 0 :=
    fun h y hy ↦ by rw [h y hy, sub_eq_zero]; rfl
  refine ⟨⟨isClosed_singleton.preimage hT.continuous, fun x _ ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨b, hb, hxb, h1, -⟩ := exists_chart_fst_eq_time hcov T hT hinc s x
    exact ⟨b, hb, hxb, key h1⟩
  · obtain ⟨b, hb, hxb, h1, h2⟩ := exists_chart_fst_eq_time hcov T hT hinc s x
    exact ⟨b, hb, hxb, fun y hy ↦ ⟨key h1 y hy, h2 hx.2 y hy⟩⟩

/-- **`T` increases along the singular lines with a positive derivative**: in a chart into a model, `t ↦ T(t, 0)` has a positive derivative at each point of the line. -/
theorem deriv_line_pos (hcov : SFALocal.MassACovered M) :
    letI := smoothStructure hcov AxisChange.refl
    haveI := isManifold_infty hcov AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 1 T → (∀ x, IncAt (singularField M) T x) →
      ∀ (o : Option {κ : ℝ // 0 < κ}) (f : OpenPartialHomeomorph M (MassAModel o)), o ≠ some twoPi → IsAEChart (Flat.isom 2) (Minkowski 2) f →
        ∀ x ∈ f.source, x ∈ Sing (Flat.isom 2) (Minkowski 2) M →
          0 < deriv (fun t : ℝ ↦ T ((modelChart AxisChange.refl f).symm (t, 0))) (modelChart AxisChange.refl f x).1 := by
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  intro T hT hinc o f ho hf x hx hxS
  set a := modelChart AxisChange.refl f with ha
  have hamem : a ∈ smoothAtlas M AxisChange.refl := Or.inr ⟨o, f, ho, hf, rfl⟩
  have hxa : x ∈ a.source := by rwa [ha, modelChart_source]
  have h1 := fderiv_pos_of_mem_smoothAtlas hcov T hT hinc a hamem x hxa
  have h2 : a x = ((a x).1, (0 : ℂ)) := Prod.ext rfl ((mem_sing_iff_modelChart AxisChange.refl ho hf hx).1 hxS)
  have h3 : DifferentiableAt ℝ (T ∘ a.symm) (a x) := mdifferentiableAt_iff_differentiableAt.1 (((hT _).mdifferentiableAt one_ne_zero).comp _
    (((isC1Chart_of_mem_atlas (M := M) hamem).contMDiffAt_symm _ (a.map_source hxa)).mdifferentiableAt one_ne_zero))
  have h4 : HasDerivAt (fun t : ℝ ↦ ((t, 0) : V)) (1, 0) (a x).1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have h6 : HasFDerivAt (T ∘ a.symm) (fderiv ℝ (T ∘ a.symm) (a x)) (((a x).1, 0) : V) := by
    have := h3.hasFDerivAt
    rwa [← h2]
  have h5 : HasDerivAt (fun t : ℝ ↦ T (a.symm (t, 0))) (fderiv ℝ (T ∘ a.symm) (a x) (1, 0)) (a x).1 :=
    HasFDerivAt.comp_hasDerivAt (l := T ∘ a.symm) (f := fun t : ℝ ↦ ((t, 0) : V)) (a x).1 h6 h4
  rw [h5.deriv]
  exact h1

end Manifold

end SingularSmoothTime

end Causal
