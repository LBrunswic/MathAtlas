import Causal.OdeDependence.Flow

/-!
# The names `ODE.*` of the smooth dependence of a flow on the initial point

The modules `Lorentz.OdeDependence.Nemytskii`, `.Volterra` and `.Flow` are now `Causal.OdeDependence.*` in lean-causal, the same text inside the namespace `Causal`
(target T-lor-ode-dependence-move of `programme/roadmap.toml`). This module proves nothing: it keeps the names without the prefix, `ODE.flow` for `Causal.ODE.flow`, and
`hf.exists_localFlow` for `hf : ContDiffOn …`. All the public declarations of the three modules are listed, but the two
automatic `congr_simp`.

The names are aliases: the constants are `Causal.ODE.*`, and it is these that `#print axioms` shows. Dot notation on a term of type `ODE.IsUnitCurve` looks in `Causal.ODE.IsUnitCurve`: a new lemma `foo` for `h.foo` must be
declared as `Causal.ODE.IsUnitCurve.foo`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace ContinuousMap
export Causal.ContinuousMap (applyCLM applyCLM_apply contDiffOn_nemytskii contDiffOn_nemytskii_nat
  continuousOn_nemytskii exists_forall_dist_comp_lt hasFDerivAt_nemytskii isOpen_setOf_forall_mem nemytskii
  nemytskii_apply)
end ContinuousMap

namespace ODE
export Causal.ODE (IsUnitCurve contDiffAt_flowResidual contDiffOn_flow contDiffOn_of_isLocalFlow
  continuous_iccExt flow flowDomain flowResidual flowResidual_apply flow_eq_of_isIntegralCurveOn flow_flow
  flow_map flow_mem flow_smul flow_zero hasDerivAt_flow hasDerivAt_of_forall_rescale
  hasFDerivAt_flowResidual_right iccExt iccExt_coe iccExt_of_mem isIntegralCurveOn_flow
  isInvertible_fderiv_flowResidual isOpen_flowDomain isUnitCurve_flow isUnitCurve_of_flowResidual
  isUnitCurve_of_isIntegralCurveOn isUnitCurve_zero isUnit_one_sub_primitive_comp mem_flowDomain_iff
  mem_flowDomain_smul mem_of_mem_flowDomain mul_mem_flowDomain norm_iccExt_le norm_primitive_comp_pow_le
  ordConnected_flowDomain primitiveCLM primitiveCLM_apply zero_mem_flowDomain)
end ODE

namespace ODE.IsUnitCurve
export Causal.ODE.IsUnitCurve (continuousOn deriv eqOn exists_family flowResidual_eq_zero flow_eq flow_mul_eq
  init mem mk rescale toContinuousMap casesOn rec recOn)
end ODE.IsUnitCurve

namespace ContDiffOn
export Causal.ContDiffOn (exists_localFlow)
end ContDiffOn
