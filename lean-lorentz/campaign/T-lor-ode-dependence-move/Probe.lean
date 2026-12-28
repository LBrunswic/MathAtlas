import Lorentz.OdeDependence

/-! Every public name of the three moved modules still resolves, by the aliases of `Lorentz.OdeDependence.Names`. -/

#check @ContDiffOn.exists_localFlow
#check @ContinuousMap.applyCLM
#check @ContinuousMap.applyCLM_apply
#check @ContinuousMap.contDiffOn_nemytskii
#check @ContinuousMap.contDiffOn_nemytskii_nat
#check @ContinuousMap.continuousOn_nemytskii
#check @ContinuousMap.exists_forall_dist_comp_lt
#check @ContinuousMap.hasFDerivAt_nemytskii
#check @ContinuousMap.isOpen_setOf_forall_mem
#check @ContinuousMap.nemytskii
#check @ContinuousMap.nemytskii_apply
#check @ODE.IsUnitCurve
#check @ODE.IsUnitCurve.continuousOn
#check @ODE.IsUnitCurve.deriv
#check @ODE.IsUnitCurve.eqOn
#check @ODE.IsUnitCurve.exists_family
#check @ODE.IsUnitCurve.flowResidual_eq_zero
#check @ODE.IsUnitCurve.flow_eq
#check @ODE.IsUnitCurve.flow_mul_eq
#check @ODE.IsUnitCurve.init
#check @ODE.IsUnitCurve.mem
#check @ODE.IsUnitCurve.mk
#check @ODE.IsUnitCurve.rescale
#check @ODE.IsUnitCurve.toContinuousMap
#check @ODE.contDiffAt_flowResidual
#check @ODE.contDiffOn_flow
#check @ODE.contDiffOn_of_isLocalFlow
#check @ODE.continuous_iccExt
#check @ODE.flow
#check @ODE.flowDomain
#check @ODE.flowResidual
#check @ODE.flowResidual_apply
#check @ODE.flow_eq_of_isIntegralCurveOn
#check @ODE.flow_flow
#check @ODE.flow_map
#check @ODE.flow_mem
#check @ODE.flow_smul
#check @ODE.flow_zero
#check @ODE.hasDerivAt_flow
#check @ODE.hasDerivAt_of_forall_rescale
#check @ODE.hasFDerivAt_flowResidual_right
#check @ODE.iccExt
#check @ODE.iccExt_coe
#check @ODE.iccExt_of_mem
#check @ODE.isIntegralCurveOn_flow
#check @ODE.isInvertible_fderiv_flowResidual
#check @ODE.isOpen_flowDomain
#check @ODE.isUnitCurve_flow
#check @ODE.isUnitCurve_of_flowResidual
#check @ODE.isUnitCurve_of_isIntegralCurveOn
#check @ODE.isUnitCurve_zero
#check @ODE.isUnit_one_sub_primitive_comp
#check @ODE.mem_flowDomain_iff
#check @ODE.mem_flowDomain_smul
#check @ODE.mem_of_mem_flowDomain
#check @ODE.mul_mem_flowDomain
#check @ODE.norm_iccExt_le
#check @ODE.norm_primitive_comp_pow_le
#check @ODE.ordConnected_flowDomain
#check @ODE.primitiveCLM
#check @ODE.primitiveCLM_apply
#check @ODE.zero_mem_flowDomain

open scoped ContDiff in
/-- `hf.exists_localFlow` still resolves. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {U : Set E} {n : ℕ∞} (hf : ContDiffOn ℝ n f U) (hn : n ≠ 0) (hU : IsOpen U) {x₀ : E} (hx₀ : x₀ ∈ U) :=
  hf.exists_localFlow hn hU hx₀

#print axioms ODE.contDiffOn_flow
#print axioms ContDiffOn.exists_localFlow
