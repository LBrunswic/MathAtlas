import Lorentz.WarpedProduct
import Lorentz.MinkowskiInextendible.Curves

/-!
# Maps between open sets of vector spaces, and isometries of warped products over two bases

Programme target T-loc-schwarzschild-plane (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 2: general lemmas. **No label is marked.**

* `contMDiff_opensMap`, `mfderiv_opensMap`: a map between open sets `W ⊆ E`, `H ⊆ E'` given by a function `F : E → E'`: it is as smooth as `F` on `W`, and its differential is that of `F`.
* `isIsometricMap_opensMap`: it is isometric if `F′` carries one form to the other.
* `TimeOrientation.PreservesTimeOrientation.comp`: isometric maps that preserve the time orientations compose.
* **`WarpedProduct.isIsometricMap_prodMap_of_base`**: if `ψ : B → B'` is isometric with `r' ∘ ψ = r`, and `φ : F → F'` is isometric for the metrics of the fibres, `ψ × φ` is isometric from
  `g_B + r² h` to `g_{B'} + r'² h'`. Any two bases and any two fibres. `WarpedProduct.preserves_prodMap_of_base`: it preserves the time orientations if `ψ` does. (`WarpedProduct.isIsometricMap_prodMap`
  is the case of one base and one fibre.)

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metrics continuous, `r`, `r'` continuous and positive | ✓ carried |
| the manifolds of class C¹ | ✓ carried; no dimension, separation or countability |

## SCOPE (disclosed)

* One direction: that an isometry of the products comes from isometries of the factors is not claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

/-! ### Maps between open sets of vector spaces -/

section OpensMap

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {W : Opens E} {H : Opens E'} {ψ : W → H} {F : E → E'} (hF : ∀ p : W, (ψ p : E') = F p)
include hF

theorem contMDiff_opensMap {n : ℕ∞ω} (h : ContDiffOn ℝ n F W) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') n ψ := fun p ↦ by
  refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 ?_
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') n (fun p : W ↦ F p) p :=
    (contMDiffAt_iff_contDiffAt.2 (h.contDiffAt (W.isOpen.mem_nhds p.2))).comp p (contMDiff_subtype_val p)
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hF)

theorem mfderiv_opensMap (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 ψ) {p : W} {L : E →L[ℝ] E'} (h : HasFDerivAt F L p) (v : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ p v : E') = L v := by
  have h2 := (contMDiff_subtype_val (I := 𝓘(ℝ, E')) (n := 1) (U := H)).mdifferentiable one_ne_zero (ψ p)
  have h3 := h2.hasMFDerivAt.comp p (hψ.mdifferentiable one_ne_zero p).hasMFDerivAt
  have h4 := h.hasMFDerivAt.comp p ((contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := 1) (U := W)).mdifferentiable one_ne_zero p).hasMFDerivAt
  have e : (Subtype.val : H → E') ∘ ψ = F ∘ (Subtype.val : W → E) := funext hF
  rw [e] at h3
  have h5 := congrArg (fun A : E →L[ℝ] E' ↦ A v) (hasMFDerivAt_unique h3 h4)
  refine (mfderiv_opens_val (E' := E') H (ψ p) (show E' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ p v)).symm.trans (h5.trans ?_)
  exact congrArg L (mfderiv_opens_val W p v)

/-- A map between open sets is isometric if the derivative of the function that gives it carries one form to the other. -/
theorem isIsometricMap_opensMap (h1 : ContDiffOn ℝ 1 F W) {F' : E → E →L[ℝ] E'} (hF' : ∀ p : W, HasFDerivAt F (F' p) p) {gW : Metric E W} {gH : Metric E' H}
    (h : ∀ (p : W) (v w : E), gH.form (ψ p) (F' p v) (F' p w) = gW.form p v w) : gW.IsIsometricMap gH ψ := by
  have hψ := contMDiff_opensMap hF h1
  refine ⟨hψ, fun p v w ↦ ?_⟩
  change gH.form (ψ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ p v : E') (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ p w : E') = _
  rw [mfderiv_opensMap hF hψ (hF' p), mfderiv_opensMap hF hψ (hF' p)]
  exact h p v w

end OpensMap

/-- Isometric maps that preserve the time orientations compose. -/
theorem TimeOrientation.PreservesTimeOrientation.comp {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {M₁ M₂ M₃ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) 1 M₁] [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    [IsManifold 𝓘(ℝ, E₂) 1 M₂] [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold 𝓘(ℝ, E₃) 1 M₃] {g₁ : Metric E₁ M₁} {g₂ : Metric E₂ M₂} {g₃ : Metric E₃ M₃}
    {τ₁ : TimeOrientation g₁} {τ₂ : TimeOrientation g₂} {τ₃ : TimeOrientation g₃} {ι : M₁ → M₂} {κ : M₂ → M₃} (h2 : τ₂.PreservesTimeOrientation τ₃ κ)
    (h1 : τ₁.PreservesTimeOrientation τ₂ ι) (hκ : g₂.IsIsometricMap g₃ κ) (hι : g₁.IsIsometricMap g₂ ι) : τ₁.PreservesTimeOrientation τ₃ (κ ∘ ι) := by
  refine (Metric.IsIsometricMap.comp hκ hι).preservesTimeOrientation_iff.2 fun x v hv ↦ ?_
  rw [mfderiv_comp x (hκ.contMDiff.mdifferentiable one_ne_zero _) (hι.contMDiff.mdifferentiable one_ne_zero _)]
  exact (hκ.isFutureCausal_iff h2).2 ((hι.isFutureCausal_iff h1).2 hv)

/-! ### Warped products over two bases -/

namespace WarpedProduct

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type v} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) 1 B]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v'} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {B₁ : Type*} [TopologicalSpace B₁] [ChartedSpace E₁ B₁] [IsManifold 𝓘(ℝ, E₁) 1 B₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {F₂ : Type*} [TopologicalSpace F₂] [ChartedSpace E₂ F₂] [IsManifold 𝓘(ℝ, E₂) 1 F₂]
  {n n' : ℕ∞ω} {g : Metric E B} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)} {r : B → ℝ} {hr : Continuous r} {hr0 : ∀ b, 0 < r b}
  {g₁ : Metric E₁ B₁} {h₂ : ContMDiffRiemannianMetric 𝓘(ℝ, E₂) n' E₂ (fun x : F₂ ↦ TangentSpace 𝓘(ℝ, E₂) x)} {r₁ : B₁ → ℝ} {hr₁ : Continuous r₁} {hr₁0 : ∀ b, 0 < r₁ b}
  {τ : TimeOrientation g} {τ₁ : TimeOrientation g₁} {ψ : B → B₁} {φ : F → F₂}

omit [IsManifold 𝓘(ℝ, E) 1 B] [IsManifold 𝓘(ℝ, E') 1 F] [IsManifold 𝓘(ℝ, E₁) 1 B₁] [IsManifold 𝓘(ℝ, E₂) 1 F₂] in
theorem mfderiv_prodMap (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) 1 ψ) (hφ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E₂) 1 φ) (x : B × F) (v : E × E') :
    (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E₁ × E₂) (Prod.map ψ φ) x v : E₁ × E₂) = ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ x.1 v.1 : E₁), (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E₂) φ x.2 v.2 : E₂)) := by
  have a1 := (MDifferentiableAt.hasMFDerivAt (hψ.mdifferentiable one_ne_zero x.1)).comp x (hasMFDerivAt_fst (E := E) (E' := E') x)
  have a2 := (MDifferentiableAt.hasMFDerivAt (hφ.mdifferentiable one_ne_zero x.2)).comp x (hasMFDerivAt_snd (E := E) (E' := E') x)
  exact congrArg (fun L : (E × E') →L[ℝ] (E₁ × E₂) ↦ L v) (hasMFDerivAt_prodMk a1 a2).mfderiv

/-- **Isometries of warped products over two bases**: `ψ : B → B₁` isometric with `r₁ ∘ ψ = r`, and `φ : F → F₂` isometric, give `ψ × φ` isometric from `g + r² h` to `g₁ + r₁² h₂`. -/
theorem isIsometricMap_prodMap_of_base (hψ : g.IsIsometricMap g₁ ψ) (hrψ : ∀ b, r₁ (ψ b) = r b) (hφ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E₂) 1 φ)
    (hhφ : ∀ (q : F) (v w : TangentSpace 𝓘(ℝ, E') q), h₂.inner (φ q) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E₂) φ q v) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E₂) φ q w) = h.inner q v w) :
    (warpedMetric g h r hr hr0).IsIsometricMap (warpedMetric g₁ h₂ r₁ hr₁ hr₁0) (Prod.map ψ φ) := by
  refine ⟨contMDiff_prodMk (hψ.contMDiff.comp contMDiff_fst) (hφ.comp contMDiff_snd), fun x v w ↦ ?_⟩
  change sumForm (g₁.form (ψ x.1)) (r₁ (ψ x.1) ^ 2 • formAt h₂.inner (φ x.2)) (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E₁ × E₂) (Prod.map ψ φ) x v : E₁ × E₂)
    (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E₁ × E₂) (Prod.map ψ φ) x w : E₁ × E₂) = _
  rw [mfderiv_prodMap hψ.contMDiff hφ, mfderiv_prodMap hψ.contMDiff hφ, hrψ]
  exact congrArg₂ (fun a b ↦ a + r x.1 ^ 2 * b) (hψ.val_mfderiv x.1 _ _) (hhφ x.2 _ _)

/-- `ψ × φ` preserves the time orientations given by those of the bases if `ψ` does. -/
theorem preserves_prodMap_of_base (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) 1 ψ) (hφ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E₂) 1 φ)
    (ho : τ.PreservesTimeOrientation τ₁ ψ) :
    (warpedTime h hr hr0 τ).PreservesTimeOrientation (warpedTime h₂ hr₁ hr₁0 τ₁) (Prod.map ψ φ) := fun x ↦ by
  change sumForm (g₁.form (ψ x.1)) (r₁ (ψ x.1) ^ 2 • formAt h₂.inner (φ x.2)) ((τ₁.field (ψ x.1) : E₁), (0 : E₂))
    (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E₁ × E₂) (Prod.map ψ φ) x (((τ.field x.1 : E), (0 : E')) : E × E') : E₁ × E₂) < 0
  rw [mfderiv_prodMap hψ hφ, sumForm_apply, map_zero, zero_apply, add_zero]
  exact ho x.1

/-- The time orientation of a warped product, reversed on the base. -/
theorem warpedTime_reverse_preserves {N : Type*} [TopologicalSpace N] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [ChartedSpace E₀ N] [IsManifold 𝓘(ℝ, E₀) 1 N]
    {gN : Metric E₀ N} {τN : TimeOrientation gN} {ι : N → B × F} (hι : τN.PreservesTimeOrientation (warpedTime h hr hr0 τ.reverse) ι) :
    τN.PreservesTimeOrientation (warpedTime h hr hr0 τ).reverse ι := fun x ↦ by
  have h1 := hι x
  have e : ((warpedTime h hr hr0 τ.reverse).field (ι x) : E × E') = ((warpedTime h hr hr0 τ).reverse.field (ι x) : E × E') := Prod.ext rfl neg_zero.symm
  change (warpedMetric g h r hr hr0).form (ι x) _ _ < 0 at h1 ⊢
  rwa [e] at h1

end WarpedProduct

end Lorentz
