import Lorentz.Ricci
import Lorentz.VacuumRestart

/-! Probe of T-lor-ricci: the class in the shapes of its consumers, and the axioms. -/

open Lorentz Set Topology TopologicalSpace
open scoped Manifold ContDiff

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The class has the shape of `LocalUniqueness`. This is a statement (Choquet-Bruhat, cited), not a proof. -/
def Probe.VacuumLocalUniqueness (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Type w) [NormedAddCommGroup K] [NormedSpace ℝ K] : Prop :=
  LocalUniqueness.{u, v, w} E K (fun M _ _ _ g ↦ IsRicciFlat M g)

/-- Smooth, C^3 atlas with C^2 metric, analytic. -/
example : IsLocalClass.{u, v} (E := E) ∞ ∞ (fun M _ _ _ g ↦ IsRicciFlat M g) :=
  isLocalClass_isRicciFlat (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
    (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
example : IsLocalClass.{u, v} (E := E) 3 2 (fun M _ _ _ g ↦ IsRicciFlat M g) := isLocalClass_isRicciFlat le_rfl le_rfl
example : IsLocalClass.{u, v} (E := E) ω ω (fun M _ _ _ g ↦ IsRicciFlat M g) := isLocalClass_isRicciFlat le_top le_top

/-- Gluing of Ricci-flat structures: the consumer `InClass.glue` applies. -/
theorem Probe.ricciFlat_glue {Z : Type v} [TopologicalSpace Z] [T2Space Z] [PreconnectedSpace Z] {ι : Type w}
    (M : ι → Type v) [∀ i, TopologicalSpace (M i)] (s : ∀ i, LorentzStructure E 3 2 (M i))
    (hs : ∀ i, (s i).InClass fun M _ _ _ g ↦ IsRicciFlat M g)
    (e : ∀ i, M i → Z) (he : ∀ i, IsOpenEmbedding (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    (htrans : ∀ i j, ∃ φ : M i → M j, (s i).IsMor (s j)
      ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩ φ ∧
        ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x) :
    ∃ t : LorentzStructure E 3 2 Z, (t.InClass fun M _ _ _ g ↦ IsRicciFlat M g) ∧ ∀ i, (s i).IsMor t ⊤ (e i) :=
  LorentzStructure.InClass.glue (isLocalClass_isRicciFlat le_rfl le_rfl) le_rfl (by norm_num) M s hs e he hcov htrans

/-- « Passes to open subsets », unfolded, for all k ≥ 3, n ≥ 2. -/
theorem Probe.passesToOpens {k n : ℕ∞ω} (hk : 3 ≤ k) {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) k M] (g : Metric E M) (_ : g.IsCkMetric n) (h : IsRicciFlat M g)
    (W : Opens M) : IsRicciFlat W (g.restrict W) :=
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le hk
  h.restrict W

#print axioms curvature_eq_commutator
#print axioms contDiffAt_three_of_christoffel
#print axioms curvature_pullback
#print axioms Metric.dchart_riemann
#print axioms Metric.ricci_eq_curvatureIn
#print axioms Metric.IsIsometricOn.mfderiv_riemann
#print axioms Metric.IsIsometricOn.ricci_mfderiv
#print axioms Metric.IsIsometricOn.ricci_mfderiv_of_finrank_eq
#print axioms Metric.riemann_bianchi
#print axioms Metric.riemann_skew
#print axioms Metric.ricci_symm
#print axioms isRicciFlat_iff_forall_restrict
#print axioms IsRicciFlat.restrict
#print axioms isRicciFlat_iff_of_diffeomorph
#print axioms isLocalClass_isRicciFlat
#print axioms isRicciFlat_of_isLocallyIsometricTo
#print axioms isRicciFlat_minkowski
#print axioms IsFlatMetric.isRicciFlat
#print axioms conformalMinkowski_snd_riemann
#print axioms curvedPlane_ricci
#print axioms not_isRicciFlat_curvedPlane_restrict
#print axioms exists_not_isRicciFlat
#print axioms Probe.ricciFlat_glue
#print axioms Probe.passesToOpens
