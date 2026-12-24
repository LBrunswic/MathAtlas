import Lorentz.FlrwInextendible
import Lorentz.FlrwHyperbolicInextendible
import Lorentz.FlrwFutureDivergence

/-! Probe of T-loc-flrw-future-divergence: axioms of every declaration of the modules; the future boundary is empty for `K = 1, 0, -1`, for the types of Theorems 1.5 and 1.6. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  for (c, _) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    unless (`Lorentz.FlrwFutureDivergence).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    n := n + 1
    for a in ← liftCoreM (collectAxioms c) do
      unless ok.contains a do logError m!"{c} uses {a}"
  logInfo m!"{n} declarations, axioms among propext, Classical.choice, Quot.sound"

section
open Set Module Lorentz Lorentz.WarpedProduct
open scoped Manifold ContDiff
set_option maxSynthPendingDepth 3
variable {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hD : FutureComplete a) {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {M : Type*} [TopologicalSpace M] [ChartedSpace E₂ M]
  [IsManifold 𝓘(ℝ, E₂) 1 M] {gM : Metric E₂ M}
include hD

example {d : ℕ} (hd : 2 ≤ d) : haveI := fact_finrank_succ d; ∀ ι, (flrwSphere (EuclideanSpace ℝ (Fin (d + 1))) d ha ha0).IsExtensionOfClass gM 2 0 ι → (flrwSphere (EuclideanSpace ℝ (Fin (d + 1))) d ha ha0).futureBoundary gM ι = ∅ :=
  haveI := fact_finrank_succ d
  fun _ X ↦ flrw_futureBoundary_eq_empty isBoundedEmbedding_sphere hD (flrw_sphere_isFutureOneConnected ha ha0 (k := ⊤) (by simp) hd _) X

example {d : ℕ} : ∀ ι, (flrwTime posLine (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))) ha ha0).IsExtensionOfClass gM 2 0 ι →
    (flrwTime posLine (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))) ha ha0).futureBoundary gM ι = ∅ :=
  fun _ X ↦ flrw_futureBoundary_eq_empty (isBoundedEmbedding_flat _) hD (flrw_flat_isFutureOneConnected ha ha0 (k := ⊤) (by simp) _) X

example {d : ℕ} : ∀ ι, (flrwHyp (EuclideanSpace ℝ (Fin d)) ha ha0).IsExtensionOfClass gM 2 0 ι → (flrwHyp (EuclideanSpace ℝ (Fin d)) ha ha0).futureBoundary gM ι = ∅ :=
  haveI : CompleteSpace (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := FiniteDimensional.complete ℝ _
  fun _ X ↦ flrw_futureBoundary_eq_empty isBoundedEmbedding_hyp hD (flrw_hyp_isFutureOneConnected ha ha0 (k := ⊤) (by simp) _) X
end

#print axioms Lorentz.WarpedProduct.flrw_tendsto_lorentzDist
#print axioms Lorentz.WarpedProduct.flrw_futureBoundary_eq_empty
#print axioms Lorentz.WarpedProduct.future_divergence_instances
#check @Lorentz.WarpedProduct.flrwHyp_tendsto_lorentzDist
