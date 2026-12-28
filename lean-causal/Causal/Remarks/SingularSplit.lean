import Causal.SmoothSplit.Level
import Causal.Remarks.SingularFlow
import Causal.Remarks.SingularSmoothTime

/-!
# A globally hyperbolic singular flat spacetime is diffeomorphic to `Σ × ℝ`

Target `T-loc-singular-smooth-splitting` (layer 3, `E_{≥0}`). No label of ETT is certified; cited: `theo:geroch_sing`, « Moreover » — `ETT.tex:1778`, proof l.1787–1795:

> Let $X$ be a vector field given by Lemma \ref{lem:vecteur}; up to multiplying it by a positive scalar field we may assume its flow to be complete. Let $\Phi : M\times \RR \rightarrow M$ be the flow of $X$
> and consider the map $\psi : \Sigma\times\RR \to M$, $(x,t)\mapsto\Phi(x,t)$. Since $X$ is non-singular, $\psi$ is a local diffeomorphism. Moreover $X$ is causal, so the curves
> $c_x:t\mapsto \psi(x,t)$, $x\in \Sigma$, are inextensible causal curves. They therefore meet $\Sigma$ exactly once. Hence $\psi$ is bijective, and so it is a diffeomorphism.

**A precision on this proof.** « Local diffeomorphism » uses that `Σ` is a smooth surface to which `X` is nowhere tangent, as a level of a smooth Cauchy time function is (`X` is in the cones, and `dT > 0` on them). For an arbitrary
Cauchy surface `ψ` is still a homeomorphism, as the theorem says: `Causal.SingularSmooth.exists_splitting`.

## The argument

ETT's, with one choice: the positive factor is `1 / dT(X)`. The field `Y = X / dT(X)` is of class `C^∞`, and `T` grows at unit speed along it.

* **Its flow is complete**: a multiple `f • X` has a complete flow whose orbits are inextensible causal curves (`exists_vecteur_isCausalFlow`), so `T` goes from `-∞` to `+∞` along each. A change of time gives the integral curves of
  `Y`, for all times. Global hyperbolicity enters through `T` only.
* Its flow is of class `C^∞` in the time and the point (`SmoothSplit.contMDiff_uncurry_of_isMIntegralCurve`).
* The inverse of `ψ` is explicit, `y ↦ (Φ (s - T y) y, T y - s)`: neither « local diffeomorphism » nor the bijectivity by the Cauchy property is needed.

## What is proved (no `sorry` in this file)

* **`exists_smooth_splitting`**: `M` globally hyperbolic, Hausdorff, second countable. There are a Cauchy time function `T` of class `C^∞`, a field `Y` of class `C^∞`, future causal and tangent to the singular lines, `dT(Y) = 1`, with a complete flow `φ` of
  class `C^∞`, such that for each level `Σ = T⁻¹(s)`, a Cauchy surface, a manifold of class `C^∞` for the induced structure, `ψ (x, t) = φ t x` is a diffeomorphism `Σ × ℝ → M` with `T (ψ (x, t)) = s + t`. The lines `{x} × ℝ` are
  inextensible causal curves. `ψ (x, t)` is singular if and only if `x` is: the singular locus is `ψ ((Σ ∩ Sing M) × ℝ)`. And `J^±(Σ) = ψ (Σ × ℝ_±)`.
* `exists_smooth_splitting_along`: the same for a given `T`.

## Hypothesis checklist

| « Moreover » of `theo:geroch_sing` | here |
|---|---|
| a singular flat spacetime | ✓ as ruled (DEC-25, DEC-150, DEC-151, DEC-152, DEC-167); ⚠ weakened: connected not used |
| Hausdorff, second countable | ✓ carried |
| `Σ` a Cauchy surface | ⚠ strengthened: a level of a `C^∞` Cauchy time function, increasing on the closed hull of the causal cones. `M` globally hyperbolic has some |
| homeomorphic | ✓; more than the paper: diffeomorphic, `C^∞` |

## SCOPE (disclosed)

* **The structure of `Σ`** is the induced one: its charts are the second coordinates of the charts `(T - s, z)` of `M` (`SmoothSplit.levelStructure`), and a map to `Σ` is `C^∞` if and only if it is so in `M` (`contMDiff_val`, `contMDiffAt_of_val`).
  Its topology is that of a subset of `M`, so `Σ` is Hausdorff and second countable. In a chart `(T - s, z)` the inclusion is `z ↦ (0, z)`: it is an immersion, not stated in mathlib's terms.
* The smooth structure of `M` is that of the cylindrical coordinates (`AxisChange.refl`), a choice: the regular part does not determine it.
  « Diffeomorphism » at the singular lines is for it, as the smoothness of `T` is (`Causal.Remarks.SingularSmoothTime`, SCOPE); that `ψ` is a homeomorphism, with causal lines and the equalities on `J^±(Σ)`, does not depend on it.
* The lines are causal, not timelike: with a BTZ line no flow is chronal (`SingularFlatAxioms.not_isChronalFlow`).
* For another smooth Cauchy surface transverse to `Y` nothing is stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u

namespace SingularSplit

open SingularSmooth SingularCone SingularSmoothTime SmoothSplit MassAModelsInstance

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- **A vector which is future causal and parallel to the singular line is in the hull of the causal cones.** -/
theorem mem_singularField_of_isFutureParallel (hcov : SFALocal.MassACovered M) :
    letI := smoothStructure hcov AxisChange.refl
    haveI := isManifold_infty hcov AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ (x : M) (v : TangentSpace 𝓘(ℝ, V) x), IsFutureParallel AxisChange.refl x v → v ∈ coneAt (singularField M).carrier x := by
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  intro x v hv
  by_cases hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    exact (matches_hull_flat (M := M) rfl he ⟨x, v⟩ hxe).2 (mem_slopeClosed_one_iff.2 (hv.1 e he hxe))
  · obtain ⟨o, f, ho, hf, hxf⟩ := exists_modelChart_of_mem_sing hcov hx
    obtain ⟨h1, h2⟩ := hv.2 hx o f hf hxf
    refine (matches_hull_modelChart (M := M) rfl ho hf ⟨x, v⟩ (by rwa [modelChart_source])).2 ?_
    set u : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (modelChart AxisChange.refl f) x v with hu
    have h3 : u = u.1 • ((1, 0) : V) := Prod.ext (by simp) (by simp [h2])
    change u ∈ modelCone o (modelChart AxisChange.refl f x).2
    rw [h3]
    exact (modelCone_isCone o _).smul h1 (one_zero_mem_modelCone o _)

variable {C : Causality M}

/-- **The smooth splitting along a given smooth Cauchy time function.** -/
theorem exists_smooth_splitting_along [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hc : C.IsCausal) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI := isManifold_infty (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ T → (∀ x, IncAt (singularField M) T x) → C.IsCauchyTimeFunction T →
      (∀ s, C.IsCauchySurface (T ⁻¹' {s})) →
      ∃ (Y : Cₛ^∞⟮𝓘(ℝ, V); V, (TangentSpace 𝓘(ℝ, V) : M → Type _)⟯) (φ : Flow ℝ M),
        (∀ x, IsFutureParallel AxisChange.refl x (Y x)) ∧ (∀ x, dAt T (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, V) M) = 1) ∧
        (∀ x, IsMIntegralCurve (fun t ↦ φ t x) Y) ∧ ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
        C.IsCausalFlow φ ∧ (∀ x t, φ t x ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔ x ∈ Sing (Flat.isom 2) (Minkowski 2) M) ∧
        ∀ s, ∃ hS : HasSlices ℂ T s, letI := levelStructure hS
          ∃ ψ : Diffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ((T ⁻¹' {s} : Set M) × ℝ) M ∞,
            (∀ (x : (T ⁻¹' {s} : Set M)) (t : ℝ), ψ (x, t) = φ t x) ∧ (∀ (x : (T ⁻¹' {s} : Set M)) (t : ℝ), T (ψ (x, t)) = s + t) ∧
            C.Jplus ⊤ (T ⁻¹' {s}) = ψ '' (univ ×ˢ Ici 0) ∧ C.Jminus ⊤ (T ⁻¹' {s}) = ψ '' (univ ×ˢ Iic 0) := by
  have hcov := SFALocal.massACovered_of_isoChartsCover hC
  letI := smoothStructure hcov AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  intro T hT hinc hTC hlev
  obtain ⟨X, f, φ₀, hX, hf, hint, hφ₀, -⟩ := exists_vecteur_isCausalFlow hC AxisChange.refl
  have hTd : ∀ x, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) T x := fun x ↦ (hT x).mdifferentiableAt (by simp)
  have hpos : ∀ x, 0 < dAt T (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, V) M) := fun x ↦
    hinc x (X x) (mem_singularField_of_isFutureParallel hcov x _ (hX x).2)
  -- the field of unit speed
  let Y : Cₛ^∞⟮𝓘(ℝ, V); V, (TangentSpace 𝓘(ℝ, V) : M → Type _)⟯ :=
    ⟨fun x ↦ (dAt T (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, V) M))⁻¹ • X x, ((contMDiff_dT hT X.contMDiff).inv₀ fun x ↦ (hpos x).ne').smul_section X.contMDiff⟩
  have hYX : ∀ x, Y x = (dAt T (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, V) M))⁻¹ • X x := fun _ ↦ rfl
  have hYp : ∀ x, IsFutureParallel AxisChange.refl x (Y x) := fun x ↦ (hX x).2.smul (inv_pos.2 (hpos x))
  have hunit : ∀ x, dAt T (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, V) M) = 1 := fun x ↦ by
    rw [hYX, dAt_smul', inv_mul_cancel₀ (hpos x).ne']
  -- its integral curves, for all times
  have hex : ∀ x : M, ∃ β : ℝ → M, β 0 = x ∧ IsMIntegralCurve β Y := fun x ↦ by
    obtain ⟨h1, h2⟩ := hTC.2 _ (hφ₀.inextensible x)
    obtain ⟨β, h3, h4⟩ := exists_isMIntegralCurve_reparam hTd hpos hf (hint x) h1 h2
    exact ⟨β, h3.trans (φ₀.map_zero_apply x), h4⟩
  choose β hβ0 hβ using hex
  have hY1 : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent 1 (fun x ↦ (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, V) M)) := Y.contMDiff.of_le (by norm_cast)
  have hsm := contMDiff_uncurry_of_isMIntegralCurve (Φ := fun t x ↦ β x t) Y.contMDiff hβ0 hβ
  obtain ⟨φ, hφ⟩ := exists_flow_of_isMIntegralCurve (Φ := fun t x ↦ β x t) hY1 hβ0 hβ hsm.continuous
  have hφ' : ∀ x, (fun t ↦ φ t x) = β x := fun x ↦ funext fun t ↦ hφ t x
  have hφi : ∀ x, IsMIntegralCurve (fun t ↦ φ t x) Y := fun x ↦ by rw [hφ']; exact hβ x
  have hφs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun p : ℝ × M ↦ φ p.1 p.2) := by
    have : (fun p : ℝ × M ↦ φ p.1 p.2) = fun p : ℝ × M ↦ β p.2 p.1 := funext fun p ↦ hφ p.1 p.2
    rw [this]; exact hsm
  have hφc : C.IsCausalFlow φ := Causality.IsCausalFlow.of_causalCurveIn
    (fun x ↦ ⟨⟨0, trivial⟩, ordConnected_univ, fun a _ b _ ↦
      causalCurveOn_of_isMIntegralCurve (h := AxisChange.refl) rfl hcov (isAtlasCausality_of_isoChartsCover hC) hY1 hYp (hφi x) a b⟩)
    fun x ↦ by
      obtain ⟨t, ht⟩ := exists_ne_of_isMIntegralCurve (h := AxisChange.refl) rfl hcov hYp (hφi x) 0
      exact ⟨t, by simpa [Flow.map_zero_apply] using ht⟩
  refine ⟨Y, φ, hYp, hunit, hφi, hφs, hφc, fun x t ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun s ↦ ?_⟩
  · have := forall_mem_sing (h := AxisChange.refl) rfl hY1 hYp (hφi x) (t₀ := t) h 0
    simpa [Flow.map_zero_apply] using this
  · exact forall_mem_sing (h := AxisChange.refl) rfl hY1 hYp (hφi x) (t₀ := 0) (by simpa [Flow.map_zero_apply] using h) t
  · have hS : HasSlices ℂ T s := fun x _ ↦ by
      obtain ⟨b, hb, hxb, h1, -⟩ := exists_chart_fst_eq_time hcov T hT hinc s x
      exact ⟨b, ⟨hb, h1⟩, hxb⟩
    letI := levelStructure hS
    obtain ⟨ψ, h1, h2⟩ := exists_diffeomorph hS hT Y.contMDiff hunit (Φ := fun t x ↦ φ t x) (fun x ↦ φ.map_zero_apply x) hφi
    exact ⟨hS, ψ, h1, h2, sigma_separe_of_flow hC hc (hlev s) φ hφc ψ.toHomeomorph h1⟩

/-- **A globally hyperbolic `E_{≥0}`-manifold is diffeomorphic to `Σ × ℝ`**, `Σ` any level of a Cauchy time function `T` of class `C^∞`, by the flow of a field `Y` of class `C^∞`, future causal and tangent to the singular lines, along which `T` grows at
unit speed. Every level is a Cauchy surface; the lines `{x} × ℝ` are inextensible causal curves; the singular locus is made of such lines. Massive and BTZ lines included. -/
theorem exists_smooth_splitting [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hG : C.GloballyHyperbolic) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI := isManifold_infty (SFALocal.massACovered_of_isoChartsCover hC) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, V) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ T ∧ (∀ x, IncAt (singularField M) T x) ∧ C.IsCauchyTimeFunction T ∧ (∀ s, C.IsCauchySurface (T ⁻¹' {s})) ∧
      ∃ (Y : Cₛ^∞⟮𝓘(ℝ, V); V, (TangentSpace 𝓘(ℝ, V) : M → Type _)⟯) (φ : Flow ℝ M),
        (∀ x, IsFutureParallel AxisChange.refl x (Y x)) ∧ (∀ x, dAt T (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, V) M) = 1) ∧
        (∀ x, IsMIntegralCurve (fun t ↦ φ t x) Y) ∧ ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
        C.IsCausalFlow φ ∧ (∀ x t, φ t x ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔ x ∈ Sing (Flat.isom 2) (Minkowski 2) M) ∧
        ∀ s, ∃ hS : HasSlices ℂ T s, letI := levelStructure hS
          ∃ ψ : Diffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V) ((T ⁻¹' {s} : Set M) × ℝ) M ∞,
            (∀ (x : (T ⁻¹' {s} : Set M)) (t : ℝ), ψ (x, t) = φ t x) ∧ (∀ (x : (T ⁻¹' {s} : Set M)) (t : ℝ), T (ψ (x, t)) = s + t) ∧
            C.Jplus ⊤ (T ⁻¹' {s}) = ψ '' (univ ×ˢ Ici 0) ∧ C.Jminus ⊤ (T ⁻¹' {s}) = ψ '' (univ ×ˢ Iic 0) := by
  obtain ⟨T, h1, h2, -, -, h3, h4⟩ := SingularSmoothTime.exists_smooth_cauchyTimeFunction hC hG
  exact ⟨T, h1, h2, h3, h4, exists_smooth_splitting_along hC hG.1 T h1 h2 h3 h4⟩

end SingularSplit

end Causal
