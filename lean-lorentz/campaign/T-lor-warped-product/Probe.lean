import Lorentz.WarpedProduct
open Lorentz
#print axioms WarpedProduct.isManifoldProd
#print axioms WarpedProduct.warpedMetric
#print axioms WarpedProduct.warpedTime
#print axioms WarpedProduct.warpedMetric_isCkMetric
#print axioms WarpedProduct.warpedMetric_isLocallyLipschitz
#print axioms WarpedProduct.isLocallyLipschitzForm_iff
#print axioms TimeOrientation.IsProductWith.isWarpedProductWith
#print axioms TimeOrientation.IsWarpedProductWith.isFutureCausal_iff
#print axioms TimeOrientation.IsWarpedProductWith.isFutureTimelike_iff
#print axioms TimeOrientation.IsWarpedProductWith.le_fst
#print axioms TimeOrientation.IsWarpedProductWith.lt_fst
#print axioms TimeOrientation.IsWarpedProductWith.isCausal
#print axioms WarpedProduct.warpedTime_isWarpedProductWith
#print axioms WarpedProduct.le_fst
#print axioms WarpedProduct.lt_fst
#print axioms WarpedProduct.isFutureDirectedCurve_fst
#print axioms WarpedProduct.isIsometricMap_slice
#print axioms WarpedProduct.isArc_causal_slice_iff
#print axioms WarpedProduct.isArc_timelike_slice_iff
#print axioms WarpedProduct.isPiecewiseTimelike_slice_iff
#print axioms WarpedProduct.isFutureDirectedCurve_slice_iff
#print axioms WarpedProduct.le_slice_iff
#print axioms WarpedProduct.lt_slice_iff
#print axioms WarpedProduct.isIsometricMap_prodMap
#print axioms WarpedProduct.isConformalTo_warpedMetric
#print axioms WarpedProduct.roundMetric
#print axioms WarpedProduct.roundMetric_sphereMap
#print axioms WarpedProduct.staticTime_isArc_timelike
#print axioms WarpedProduct.staticTime_isArc_causal
#print axioms WarpedProduct.schwSphereMetric_rotation
#print axioms WarpedProduct.schwSphere_instance
#print axioms WarpedProduct.dustTime_instance
#print axioms WarpedProduct.kinkScale_instance

open scoped Lorentz.WarpedProduct Manifold
-- the instances are not found without the scope, and the vector space keeps its own charts with it
example : (inferInstance : ChartedSpace (ℝ × ℝ) (ℝ × ℝ)) = chartedSpaceSelf (ℝ × ℝ) := rfl
-- the product with a Euclidean space, IsCkForm g.val m is IsCkMetric by definition
example {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] (g : Lorentz.Metric E M) (m) :
    WarpedProduct.IsCkForm g.val m ↔ g.IsCkMetric m := Iff.rfl
