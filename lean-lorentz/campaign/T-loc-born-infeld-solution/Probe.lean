import Lorentz.BornInfeld

/-! Axioms of the declarations of the target; output in `probe.log`. -/

open Lorentz Lorentz.Quasilinear Lorentz.Quasilinear.BornInfeld

#print axioms IsProfile.ers_lemma_3_23
#print axioms ers_lemma_3_23_not_sufficient
#print axioms IsProfile.det_fderiv_hodograph
#print axioms IsProfile.ers_lemma_3_32
#print axioms IsProfile.ers_theorem_3_35
#print axioms IsProfile.exists_diffeomorph
#print axioms IsProfile.of_integrable
#print axioms integrableOn_Iic_iff_tendsto
#print axioms integrableOn_Ioi_iff_tendsto
#print axioms IsProfile.ers_theorem_3_22
#print axioms IsProfile.isSolution_of_isHodographSolution
#print axioms IsProfile.partial_solution
#print axioms IsProfile.tendsto_gradient
#print axioms IsProfile.ers_lemma_3_25
#print axioms IsProfile.ers_lemma_3_27
#print axioms isSolution_biForm_iff
#print axioms isSolution_biForm_iff_expanded
#print axioms biForm_isLorentzForm_iff
#print axioms biForm_isSubluminal
#print axioms biForm_isSuperluminal
#print axioms instance_ers_theorem_3_35
#print axioms instance_ers_lemma_3_32
#print axioms instance_ers_lemma_3_25
#print axioms instance_ers_lemma_3_27
#print axioms instance_ers_lemma_3_23_gt

/-- The solutions are hyperbolic functions in the package's sense. -/
example {Φ₁ Φ₂ : ℝ → ℝ} (h : IsProfile Φ₁ Φ₂) {V U : TopologicalSpace.Opens (ℝ × ℝ)}
    (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) {c : ℝ} (hc : c ≠ 0) :
    IsHyperbolicOn (biForm c) (hodographSolution Φ₁ Φ₂ V) (inMink U) :=
  (h.ers_theorem_3_22 hd hc).isHyperbolicOn (contDiff_biForm c 0).continuous
