import Lorentz
import Lorentz.FlrwHyperbolicNull

/-! Probe of T-loc-flrw-hyperbolic-null: axioms of every declaration of the modules, with the whole strict library imported; `hnull` in the exact form that `Causal.ChartReentry` takes; the main types. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  for (c, _) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    unless (`Lorentz.FlrwHyperbolicNull).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    n := n + 1
    for a in ← liftCoreM (collectAxioms c) do
      unless ok.contains a do logError m!"{c} uses {a}"
  logInfo m!"{n} declarations, axioms among propext, Classical.choice, Quot.sound"

open Lorentz Lorentz.WarpedProduct TopologicalSpace in
/-- `hnull` of `Causal.image_Jminus_inter_subset_of_pastBoundaryChartData` for `flrwHyp`, `d` any natural number, any `ι` and any open `W` of the extension. -/
example {d : ℕ} {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) {M : Type*} [TopologicalSpace M] {ι : posLine × EuclideanSpace ℝ (Fin d) → M} (hι : Continuous ι)
    (W : Opens M) (s : posLine × EuclideanSpace ℝ (Fin d)) : ∀ x, (flrwHyp _ ha ha0).causality.le (Causal.preimageOpens hι W) x s → (flrwHyp _ ha ha0).causality.lt ⊤ x s →
      (flrwHyp _ ha ha0).causality.lt (Causal.preimageOpens hι W) x s := fun x ↦ flrw_hyp_hasLocalNullCones ordConnected_posLine _ x s

#print axioms Lorentz.minkowskiTime_hasLocalNullCones
#print axioms Lorentz.WarpedProduct.flrw_hyp_hasLocalNullCones
#print axioms Lorentz.WarpedProduct.flrw_hyp_reentry
#print axioms Lorentz.WarpedProduct.flrw_hyp_prop_3_11
#print axioms Lorentz.WarpedProduct.milne_null_instance
#check @Lorentz.WarpedProduct.flrw_hyp_hasLocalNullCones
#check @Lorentz.WarpedProduct.flrw_hyp_prop_3_11
