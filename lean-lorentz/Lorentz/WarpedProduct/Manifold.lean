import Lorentz.OpenFields
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The product manifold `B × F`, modelled on `E × E'`

Programme target T-lor-warped-product (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

The package takes manifolds `ChartedSpace E M` with the model `𝓘(ℝ, E)`. mathlib gives `B × F` charts in `ModelProd E E'` and the model `𝓘(ℝ, E).prod 𝓘(ℝ, E')`, equal to
`𝓘(ℝ, E × E')` by a theorem and not by definition. This file puts the product in the form of the package:

* `WarpedProduct.chartedSpaceProd`, `isManifoldProd`: the charts are the products of the preferred charts, and `B × F` is of class C^n when `B` and `F` are;
* the projections and the pairs of maps are C^n, with their differentials.

## SCOPE (disclosed)

* The instances are **scoped** in `Lorentz.WarpedProduct`: `open scoped Lorentz.WarpedProduct` to use them. For two vector spaces `E × E'` has its own charts, those of a vector space;
  the two atlases are the same (`chartedSpaceSelf_prod`) but not by definition. The low priority makes Lean choose the vector space there. For `B` or `F` an open set or a sphere there is
  one instance only.
* So `warpedMetric` and what is built on it, stated for a general `F` and applied to a vector space `F`, `B` a vector space too, carry the product charts, and are not of the type `Metric (E × E') (E × E')`
  that Lean finds there. For such a fibre use `TimeOrientation.IsWarpedProductWith`, where `N` has any charts.
* Open the scope only (`open scoped`), not the namespace: `contMDiff_fst`, `mfderiv_fst`, … have the names of mathlib's.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type v} [TopologicalSpace B] [ChartedSpace E B]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v'} [TopologicalSpace F] [ChartedSpace E' F]

namespace WarpedProduct

/-- **The product manifold `B × F`, modelled on the vector space `E × E'`.** -/
scoped instance (priority := 50) chartedSpaceProd : ChartedSpace (E × E') (B × F) :=
  prodChartedSpace E B E' F

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
theorem chartAt_prod (x : B × F) : chartAt (E × E') x = (chartAt E x.1).prod (chartAt E' x.2) := rfl

scoped instance isManifoldProd (n : ℕ∞ω) [IsManifold 𝓘(ℝ, E) n B] [IsManifold 𝓘(ℝ, E') n F] :
    IsManifold 𝓘(ℝ, E × E') n (B × F) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod B F

theorem hasMFDerivAt_fst (x : B × F) :
    HasMFDerivAt 𝓘(ℝ, E × E') 𝓘(ℝ, E) (Prod.fst : B × F → B) x (ContinuousLinearMap.fst ℝ E E') := by
  rw [modelWithCornersSelf_prod]
  exact _root_.hasMFDerivAt_fst x

theorem hasMFDerivAt_snd (x : B × F) :
    HasMFDerivAt 𝓘(ℝ, E × E') 𝓘(ℝ, E') (Prod.snd : B × F → F) x (ContinuousLinearMap.snd ℝ E E') := by
  rw [modelWithCornersSelf_prod]
  exact _root_.hasMFDerivAt_snd x

theorem contMDiff_fst {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, E × E') 𝓘(ℝ, E) n (Prod.fst : B × F → B) := by
  rw [modelWithCornersSelf_prod]
  exact _root_.contMDiff_fst

theorem contMDiff_snd {n : ℕ∞ω} : ContMDiff 𝓘(ℝ, E × E') 𝓘(ℝ, E') n (Prod.snd : B × F → F) := by
  rw [modelWithCornersSelf_prod]
  exact _root_.contMDiff_snd

section Maps

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {f : N → B} {k : N → F} {x : N} {n : ℕ∞ω} {s : Set N}

theorem contMDiffOn_prodMk (hf : ContMDiffOn 𝓘(ℝ, G) 𝓘(ℝ, E) n f s) (hk : ContMDiffOn 𝓘(ℝ, G) 𝓘(ℝ, E') n k s) :
    ContMDiffOn 𝓘(ℝ, G) 𝓘(ℝ, E × E') n (fun x ↦ (f x, k x)) s := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hk

theorem contMDiff_prodMk (hf : ContMDiff 𝓘(ℝ, G) 𝓘(ℝ, E) n f) (hk : ContMDiff 𝓘(ℝ, G) 𝓘(ℝ, E') n k) :
    ContMDiff 𝓘(ℝ, G) 𝓘(ℝ, E × E') n (fun x ↦ (f x, k x)) := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hk

theorem hasMFDerivAt_prodMk {f' : G →L[ℝ] E} {k' : G →L[ℝ] E'} (hf : HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, E) f x f')
    (hk : HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, E') k x k') :
    HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, E × E') (fun x ↦ (f x, k x)) x (f'.prod k') := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hk

/-- The same with values in the vector space `G₁ × G₂`, whose charts are those of a vector space. -/
theorem hasMFDerivAt_prodMk_space {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    {f : N → G₁} {k : N → G₂} {f' : G →L[ℝ] G₁} {k' : G →L[ℝ] G₂} (hf : HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, G₁) f x f')
    (hk : HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, G₂) k x k') : HasMFDerivAt 𝓘(ℝ, G) 𝓘(ℝ, G₁ × G₂) (fun x ↦ (f x, k x)) x (f'.prod k') :=
  ⟨hf.1.prodMk hk.1, hf.2.prodMk hk.2⟩

end Maps

end WarpedProduct
end Lorentz
