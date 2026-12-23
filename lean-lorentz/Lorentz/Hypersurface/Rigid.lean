import Lorentz.Hypersurface.Basic
import Lorentz.IsometryRigid.Rigid

/-!
# Morphisms that agree on a spacelike hypersurface

Target T-lor-hypersurfaces (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 3: the
first-order step of Sbierski's Cor 3.2, with a smooth spacelike hypersurface. No label is marked here;
the corollary itself is in `Hypersurface/TimelikeCauchy.lean`.

> Since $\psi_1$ and $\psi_2$ agree on $\Sigma$, their differentials agree on $\Sigma$ if evaluated on
> vectors tangent to $\Sigma$. Moreover, since the isometric immersion preserve the time orientation,
> they both map the future normal of $\Sigma$ onto the future normal of
> $\psi_1(\Sigma) = \psi_2(\Sigma)$. Thus, the differentials of $\psi_1$ and $\psi_2$ agree on $\Sigma$.
> (`Maximal_GHD2.tex:460`)

* `Metric.IsSpacelikeHypersurface.firstOrderEqAt`: **the step.** Two morphisms (`TimeOrientation.IsMorOn`,
  of class C¹) that agree on `ι(S)` near `ι x` have the same differential at `ι x`.
* `Metric.IsSpacelikeHypersurface.eqOn_of_eventuallyEq`: with C² morphisms, metrics C², they are equal on
  every connected open set containing `ι x` where both are morphisms.
* `Metric.IsSpacelikeHypersurface.surfaceRigid`: the statement of `Causal.CBG.DataDev.SurfaceRigid`, for
  a Cauchy surface that is the image of a spacelike hypersurface.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| the same dimension (l.343) | ✓ carried: `finrank E = finrank E'` |
| the maps preserve the time orientation | ✓ carried (`IsMorOn`); needed, `timeReflection_isometry_eqOn_ne` |
| `Σ` a spacelike hypersurface (implicit in « the future normal ») | ✓ carried; dropped for a Cauchy surface in `Hypersurface/TimelikeCauchy.lean` |
| the maps smooth | ⚠ weakened: C¹ for the step, C² for the propagation |
| agreement on `Σ` | ⚠ weakened: near one point of `Σ` |

## SCOPE (disclosed)

* Nothing is asked of `ι(S)` as a subset of `M`: `ι` need not be an embedding.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v' w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type w'} [TopologicalSpace S] [ChartedSpace F S]
  {gN : Metric E N} {gM : Metric E' M} {τN : TimeOrientation gN} {τM : TimeOrientation gM}
  {ι : S → N} {n : ℕ∞ω} {W W' : Opens N} {ψ₁ ψ₂ : N → M}

section Step

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **The first-order step of Sbierski's Cor 3.2.** Two morphisms between Lorentzian manifolds of the
same finite dimension, of class C¹ at least, that agree on a spacelike hypersurface near one of its
points `ι x`, have the same differential at `ι x`. -/
theorem Metric.IsSpacelikeHypersurface.firstOrderEqAt (h : gN.IsSpacelikeHypersurface F ι)
    (hdim : finrank ℝ E = finrank ℝ E') (hn : n ≠ 0) (h₁ : τN.IsMorOn τM n W ψ₁)
    (h₂ : τN.IsMorOn τM n W' ψ₂) {x : S} (hx : ι x ∈ W) (hx' : ι x ∈ W')
    (heq : ∀ᶠ y in 𝓝 x, ψ₁ (ι y) = ψ₂ (ι y)) : FirstOrderEqAt E E' ψ₁ ψ₂ (ι x) := by
  have h0 : ψ₁ (ι x) = ψ₂ (ι x) := heq.self_of_nhds
  let L₁ : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₁ (ι x)
  let L₂ : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₂ (ι x)
  have hι := h.contMDiff.mdifferentiable one_ne_zero x
  -- the differentials agree on the tangent hyperplane
  have h3 : ∀ v : F, L₁ (diffAt E F ι x v) = L₂ (diffAt E F ι x v) := fun v ↦ by
    have h4 := mfderiv_comp x (h₁.mdifferentiableAt hn hx) hι
    have h5 := mfderiv_comp x (h₂.mdifferentiableAt hn hx') hι
    have h6 : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') (ψ₁ ∘ ι) x : F →L[ℝ] E') =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E') (ψ₂ ∘ ι) x := Filter.EventuallyEq.mfderiv_eq heq
    exact (congrArg (fun L : F →L[ℝ] E' ↦ L v) h4).symm.trans
      ((congrArg (fun L : F →L[ℝ] E' ↦ L v) h6).trans (congrArg (fun L : F →L[ℝ] E' ↦ L v) h5))
  have hf₂ : gM.form (ψ₁ (ι x)) (τM.field (ψ₁ (ι x))) (L₂ (τN.field (ι x))) < 0 := by
    have key : ∀ (y z : M) (a : E'), y = z →
      gM.form y (τM.field y) a = gM.form z (τM.field z) a := by rintro y _ a rfl; rfl
    rw [key _ _ _ h0]
    exact h₂.val_field_neg (ι x) hx'
  have hL₂ : ∀ v w, gM.form (ψ₁ (ι x)) (L₂ v) (L₂ w) = gN.form (ι x) v w := fun v w ↦ by
    rw [h0]
    exact h₂.val_mfderiv (ι x) hx' v w
  have h4 : L₁ = L₂ := (gN.isLorentzForm_form (ι x)).eq_of_eqOn_spacelike
    (gM.isLorentzForm_form (ψ₁ (ι x))) hdim (τN.timelike (ι x)) (τM.timelike (ψ₁ (ι x)))
    (h.finrank_tangentHyperplane x) (h.pos_of_mem x) (h₁.val_mfderiv (ι x) hx) hL₂
    (h₁.val_field_neg (ι x) hx) hf₂ (by rintro _ ⟨v, rfl⟩; exact h3 v)
  exact firstOrderEqAt_iff.2 ⟨h0, fun v ↦ congrArg (fun L : E →L[ℝ] E' ↦ L v) h4⟩

variable [IsManifold 𝓘(ℝ, E) 3 N] [IsManifold 𝓘(ℝ, E') 3 M] [T2Space M]

/-- **Morphisms are determined by their values on a piece of a spacelike hypersurface**: on a connected
open set `V` where both are morphisms of class C², two maps that agree on `ι(S)` near one point `ι x ∈ V`
are equal. -/
theorem Metric.IsSpacelikeHypersurface.eqOn_of_eventuallyEq (h : gN.IsSpacelikeHypersurface F ι)
    (hdim : finrank ℝ E = finrank ℝ E') (hgN : gN.IsCkMetric 2) (hgM : gM.IsCkMetric 2) (hn : 2 ≤ n)
    {V : Opens N} (hV : IsPreconnected (V : Set N)) (h₁ : τN.IsMorOn τM n V ψ₁)
    (h₂ : τN.IsMorOn τM n V ψ₂) {x : S} (hx : ι x ∈ V)
    (heq : ∀ᶠ y in 𝓝 x, ψ₁ (ι y) = ψ₂ (ι y)) : EqOn ψ₁ ψ₂ V :=
  Metric.IsIsometricOn.eqOn_of_firstOrderEqAt hdim hgN hgM hn hV h₁.1 h₂.1 hx
    (h.firstOrderEqAt hdim (lt_of_lt_of_le (by norm_num) hn).ne' h₁ h₂ hx hx heq)

/-- **`Causal.CBG.DataDev.SurfaceRigid`, in the terms of this package, for a smooth `Sig`**: two
morphisms defined on a neighbourhood `W` of `ι(S)`, with the same values on `ι(S)`, agree on some
non-empty open subset of `W`. The target `N'` of the pinned definition is `M`; nothing is asked of the
common value `ψᵢ ∘ ι`. -/
theorem Metric.IsSpacelikeHypersurface.surfaceRigid [Nonempty S] (h : gN.IsSpacelikeHypersurface F ι)
    (hdim : finrank ℝ E = finrank ℝ E') (hgN : gN.IsCkMetric 2) (hgM : gM.IsCkMetric 2) (hn : 2 ≤ n)
    (hW : range ι ⊆ W) (h₁ : τN.IsMorOn τM n W ψ₁) (h₂ : τN.IsMorOn τM n W ψ₂)
    (heq : ψ₁ ∘ ι = ψ₂ ∘ ι) :
    ∃ O : Opens N, O ≤ W ∧ (O : Set N).Nonempty ∧ EqOn ψ₁ ψ₂ O := by
  haveI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace E N
  let x : S := Classical.arbitrary S
  have hx : ι x ∈ (W : Set N) := hW (mem_range_self x)
  have hO : IsOpen (connectedComponentIn (W : Set N) (ι x)) := W.isOpen.connectedComponentIn
  have hsub : (⟨_, hO⟩ : Opens N) ≤ W := connectedComponentIn_subset _ _
  exact ⟨⟨_, hO⟩, hsub, ⟨ι x, mem_connectedComponentIn hx⟩,
    h.eqOn_of_eventuallyEq hdim hgN hgM hn isPreconnected_connectedComponentIn (h₁.mono hsub)
      (h₂.mono hsub) (mem_connectedComponentIn hx) (Eventually.of_forall (congrFun heq))⟩

end Step

end Lorentz
