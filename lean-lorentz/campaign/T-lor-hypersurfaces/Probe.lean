import Lorentz.Hypersurface
import Causal.CBG.InitialData

/-! Probe of T-lor-hypersurfaces, not part of the library: `Causal.CBG.DataDev.SurfaceRigid`, in the
form of the pin, for the structures « smooth time-oriented Lorentzian metric modelled on `E` » of
`campaign/T-loc-vacuum-rigid/Probe.lean`, for every development of every datum. -/

open Set TopologicalSpace Function
open scoped Manifold ContDiff

universe u v
namespace Probe

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Str (M : Type u) [TopologicalSpace M] where
  [cs : ChartedSpace E M]
  [man : IsManifold 𝓘(ℝ, E) ∞ M]
  [man1 : IsManifold 𝓘(ℝ, E) 1 M]
  g : Lorentz.Metric E M
  smooth : g.IsCkMetric ∞
  τ : Lorentz.TimeOrientation g

noncomputable def pre : Causal.CBG.PreGeometry.{u} where
  Str M _ := Str E M
  causality s := letI := s.cs; haveI := s.man1; s.τ.causality
  IsMor s t W f := letI := s.cs; haveI := s.man1; letI := t.cs; haveI := t.man1
    s.τ.IsMorOn t.τ ∞ W f

variable {E} [FiniteDimensional ℝ E] {Sig : Type v} [TopologicalSpace Sig]

/-- Every development is rigid along its Cauchy surface: no hypothesis on `Sig` but `Nonempty`. -/
theorem surfaceRigid [Nonempty Sig] (N₀ : Causal.CBG.DataDev (pre E) Sig) : N₀.SurfaceRigid := by
  intro N' W hW h₁ h₂ m₁ m₂ e₁ e₂
  obtain ⟨N, s, ι, hι, hGH, hS⟩ := N₀
  obtain ⟨N', t, ι', hι', hGH', hS'⟩ := N'
  obtain ⟨g, hg, τ⟩ := s
  obtain ⟨g', hg', τ'⟩ := t
  have h3 : (3 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤)
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le h3
  haveI : IsManifold 𝓘(ℝ, E) 3 N' := .of_le h3
  refine Lorentz.TimeOrientation.exists_eqOn_of_eqOn_isCauchySurface (τN := τ) (τM := τ') rfl
    (hg.of_le h2) (hg'.of_le h2) h2 hGH.1 hS (range_nonempty ι) hW m₁ m₂ ?_
  rintro _ ⟨a, rfl⟩
  exact (congrFun e₁ a).trans (congrFun e₂ a).symm

end Probe

#print axioms Probe.surfaceRigid
#print axioms Lorentz.IsLorentzForm.existsUnique_isFutureUnitNormal
#print axioms Lorentz.IsLorentzForm.eq_of_eqOn_spacelike
#print axioms Lorentz.IsLorentzForm.eq_of_forall_dual
#print axioms Lorentz.Metric.IsSpacelikeHypersurface.inducedMetric
#print axioms Lorentz.Metric.IsSpacelikeHypersurface.contMDiff_unitNormal
#print axioms Lorentz.RegularLevel.isSpacelikeHypersurface
#print axioms Lorentz.RegularLevel.isManifold
#print axioms Lorentz.Metric.IsSpacelikeHypersurface.eqOn_of_eventuallyEq
#print axioms Lorentz.TimeOrientation.eqOn_inf_of_eqOn_isCauchySurface
#print axioms Lorentz.TimeOrientation.eq_of_eqOn_isCauchySurface_opens
#print axioms Lorentz.Metric.IsSpacelikeHypersurface.exists_isAcausalOn
#print axioms Lorentz.minkowski_eq_of_eqOn_slice
#print axioms Lorentz.hyperboloidLevel_unitNormal
#print axioms Lorentz.timeReflection_isometry_eqOn_ne
#print axioms Lorentz.TimeOrientation.eqOn_inf_of_eqOn_isTimelikeCauchyOn
#print axioms Lorentz.TimeOrientation.eq_of_eqOn_isTimelikeCauchyOn_opens
#print axioms Lorentz.tauLevel_unitNormal
#print axioms Lorentz.minkowski_eq_of_eqOn_kink
#print axioms Lorentz.Metric.IsSpacelikeHypersurface.exists_isAcausalOn_range

/-- The smooth case, `m = n = k = ∞`, is an instance. -/
example {E E' N M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace N] [T2Space N]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E N] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E) 1 N]
    [IsManifold 𝓘(ℝ, E') 1 M] [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, E') ∞ M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') {g : Lorentz.Metric E N} {g' : Lorentz.Metric E' M}
    (hg : g.IsCkMetric ∞) (hg' : g'.IsCkMetric ∞) (τ : Lorentz.TimeOrientation g)
    (τ' : Lorentz.TimeOrientation g') (hGH : τ.causality.GloballyHyperbolic) {S : Set N}
    (hS : τ.IsTimelikeCauchyOn ((⊤ : ℕ∞) : ℕ∞ω) ⊤ S) {U₁ U₂ : Opens N}
    (hS₁ : τ.IsTimelikeCauchyOn ((⊤ : ℕ∞) : ℕ∞ω) U₁ S) (hS₂ : τ.IsTimelikeCauchyOn ((⊤ : ℕ∞) : ℕ∞ω) U₂ S)
    {ψ₁ ψ₂ : N → M} (h₁ : τ.IsMorOn τ' ∞ U₁ ψ₁) (h₂ : τ.IsMorOn τ' ∞ U₂ ψ₂) (h : EqOn ψ₁ ψ₂ S) :
    EqOn ψ₁ ψ₂ (U₁ ⊓ U₂ : Opens N) := by
  have h3 : (3 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤)
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  haveI : IsManifold 𝓘(ℝ, E') 3 M := .of_le h3
  exact Lorentz.TimeOrientation.eqOn_inf_of_eqOn_isTimelikeCauchyOn hdim (m := ⊤) (by simp) (n := ∞) le_rfl
    (k := ∞) le_rfl hg (hg'.of_le h2) h2 hGH.1 hS hS₁ hS₂ h₁ h₂ h
