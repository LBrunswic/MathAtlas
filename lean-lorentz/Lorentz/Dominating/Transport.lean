import Lorentz.Dominating.Normed
import Causal.Model.Ray
import Causal.TransportContinuous

/-!
# The energy current is causal: transport

Target `T-loc-dominating-energy` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. Lecture notes:
`lectures/ett/16-dominating.tex`; their labels are given between brackets.

> For $\partial_tu+g\cdot\nabla_xu=0$, with $g:\R\times\R^n\to\R^n$ of class $C^1$ and $W=\R$, we have $E(w)=w^2(1,g)$. The cone is the half-line of $(1,g)$: this is the
> causality of the ordinary differential equation. (`ex:energy-cones` (a))

* `transportSystem X f`: `D u(X(x, u)) = f(x, u)`, `X` a vector field which may depend on the solution; `transportSystemOn`: on an open set.
* `transportSystem_energyCurrent`: `E(w) = |w|² X`.
* `rayFieldPair Y`: the half-lines of a continuous vector field without zero, a closed cone field, with the empty open field.
* **`transport_dominates`**, `transport_dominatesEquation`: the half-lines of `X` along the solution dominate the equation.
* `transport_mem_iff`: a closed cone field contains the energy currents if and only if it contains these half-lines: the criterion finds the exact cone.
* `flowSystem g`, `flowSystem_isSolution_iff`, **`flow_dominates`** [`ex:energy-cones` (a)].
* **`flowOn_dominates_ode`** [`ex:energy-cones` (a), the last clause]: on the domain of a field `g` of class `C¹`, the causality `Causal.Ode.causality` of the equation
  `x' = g(t, x)` dominates `∂ₜ u + g · ∇ₓ u = 0`. It is that of the half-lines of `(1, g)`, by `Causal.halfLinePair_causality_eq`.

## Hypothesis checklist

| `ex:energy-cones` (a) | here |
|---|---|
| `g : ℝ × ℝⁿ → ℝⁿ` of class `C¹` | ✓ on `ℝ × F`, `F` a normed space of finite dimension |
| `W = ℝ`, no right side | ✓ in `flowSystem`; ⚠ weakened in `transportSystem`: any `W`, any `f` of class `C¹`, `X` may depend on `u` |

## SCOPE (disclosed)

* `rayFieldPair`, on a whole normed space, for any vector field without zero, and `Causal.halfLinePair`, on an open set of `ℝ × F`, for a field `(1, g)`, repeat each other
  where both apply.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace
open Causal (rayCone ClosedConeField OpenConeField ConePair IsRegularCone IsCone coneAt zeroVec slopeClosed slopePair)

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

universe u w

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-! ### The transport by a vector field, which may depend on the solution -/

/-- The symbol `σ ↦ σ(X(x, z)) · id`. -/
def transportSymbol (X : V → W → V) : NormedSymbol V W := fun x z ↦
  (ContinuousLinearMap.apply ℝ ℝ (X x z)).smulRight (ContinuousLinearMap.id ℝ W)

theorem transportSymbol_apply (X : V → W → V) (x : V) (z w : W) (σ : V →L[ℝ] ℝ) : transportSymbol X x z σ w = σ (X x z) • w := rfl

theorem transportSymbol_isSymmetric (X : V → W → V) (x : V) (z : W) (σ : V →L[ℝ] ℝ) :
    (transportSymbol X x z σ : W →ₗ[ℝ] W).IsSymmetric := fun w w' ↦ by
  change ⟪σ (X x z) • w, w'⟫ = ⟪w, σ (X x z) • w'⟫
  rw [real_inner_smul_left, real_inner_smul_right]

theorem contDiffOn_transportSymbol {X : V → W → V} {O : Set (V × W)} (hX : ContDiffOn ℝ 1 (fun p : V × W ↦ X p.1 p.2) O) :
    ContDiffOn ℝ 1 (fun p : V × W ↦ transportSymbol X p.1 p.2) O := by
  have h1 : ContDiffOn ℝ 1 (fun p : V × W ↦ ContinuousLinearMap.apply ℝ ℝ (X p.1 p.2)) O :=
    (ContinuousLinearMap.apply ℝ ℝ : V →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hX
  exact ((ContinuousLinearMap.smulRightL ℝ (V →L[ℝ] ℝ) (W →L[ℝ] W)).flip (ContinuousLinearMap.id ℝ W)).contDiff.comp_contDiffOn h1

variable [FiniteDimensional ℝ V]

/-- The principal part is the derivative along `X`. -/
theorem sum_transportSymbol (X : V → W → V) (x : V) (z : W) (D : V →L[ℝ] W) :
    ∑ i, transportSymbol X x z (coordForm V i) (D (finBasis ℝ V i)) = D (X x z) := by
  conv_rhs => rw [← (finBasis ℝ V).sum_repr (X x z)]
  simp only [map_sum, map_smul, transportSymbol_apply]
  rfl

/-- **The transport `D u(X(x, u)) = f(x, u)` on a normed space**: `ex:energy-cones` (a) is `X = (1, g)`, `W = ℝ`, `f = 0`. -/
def transportSystem (X : V → W → V) (f : V → W → W) (hX : ContDiff ℝ 1 fun p : V × W ↦ X p.1 p.2)
    (hf : ContDiff ℝ 1 fun p : V × W ↦ f p.1 p.2) : SymmetricSystem V V W :=
  .ofNormed (transportSymbol X) f (transportSymbol_isSymmetric X) (contDiffOn_univ.1 (contDiffOn_transportSymbol hX.contDiffOn)) hf

/-- The same on an open set. -/
def transportSystemOn (O : Opens V) (X : V → W → V) (f : V → W → W) (hX : ContDiffOn ℝ 1 (fun p : V × W ↦ X p.1 p.2) ((O : Set V) ×ˢ univ))
    (hf : ContDiffOn ℝ 1 (fun p : V × W ↦ f p.1 p.2) ((O : Set V) ×ˢ univ)) : SymmetricSystem V O W :=
  .ofOpens O (transportSymbol X) f (fun x _ ↦ transportSymbol_isSymmetric X x) (contDiffOn_transportSymbol hX) hf

variable {X : V → W → V} {f : V → W → W}

theorem transportSystem_isSolution_iff {hX hf} {u : V → W} : (transportSystem X f hX hf).equation.IsSolution u ↔
    ContDiff ℝ 1 u ∧ ∀ x, fderiv ℝ u x (X x (u x)) = f x (u x) := by
  rw [transportSystem, SymmetricSystem.ofNormed_isSolution_iff]
  simp only [sum_transportSymbol]

theorem transportSystemOn_isSolution {O : Opens V} {hX hf} {u : V → W} (hu : ContDiffOn ℝ 1 u O)
    (h : ∀ x ∈ O, fderiv ℝ u x (X x (u x)) = f x (u x)) : (transportSystemOn O X f hX hf).equation.IsSolution fun x : O ↦ u x :=
  SymmetricSystem.ofOpens_isSolution hu fun x hx ↦ by rw [sum_transportSymbol]; exact h x hx

/-- **The energy current of a transport** is `E(w) = |w|² X` (`ex:energy-cones` (a)). -/
theorem transportSystem_energyCurrent {hX hf} (x : V) (z w : W) :
    ((transportSystem X f hX hf).energyCurrent x z w : V) = ‖w‖ ^ 2 • X x z := by
  refine Eq.symm (((transportSystem X f hX hf).eq_energyCurrent_iff x z w _).2 fun σ ↦ ?_)
  refine (map_smul (σ : V →L[ℝ] ℝ) (‖w‖ ^ 2) (X x z)).trans ?_
  change _ = ⟪(σ : V →L[ℝ] ℝ) (X x z) • w, w⟫
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, smul_eq_mul]
  exact mul_comm (‖w‖ ^ 2) _

theorem transportSystemOn_energyCurrent {O : Opens V} {hX hf} (x : O) (z w : W) :
    ((transportSystemOn O X f hX hf).energyCurrent x z w : V) = ‖w‖ ^ 2 • X x z := by
  refine Eq.symm (((transportSystemOn O X f hX hf).eq_energyCurrent_iff x z w _).2 fun σ ↦ ?_)
  refine (map_smul (σ : V →L[ℝ] ℝ) (‖w‖ ^ 2) (X x z)).trans ?_
  change _ = ⟪(σ : V →L[ℝ] ℝ) (X x z) • w, w⟫
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, smul_eq_mul]
  exact mul_comm (‖w‖ ^ 2) _

/-! ### The half-lines of a vector field -/

/-- **The half-lines of a continuous vector field without zero**, a closed cone field, with the empty open cone field. For the field `(1, g)` on `ℝ × F` it repeats
`Causal.halfLinePair`, which is on an open set. -/
def rayFieldPair (Y : V → V) (hY : Continuous Y) (h0 : ∀ x, Y x ≠ 0) : ConePair V V where
  timelike := .empty V V
  causal :=
    { carrier := {p | (p.2 : V) ∈ rayCone (Y p.1)}
      isCone := fun x ↦ Causal.rayCone_isCone (Y x)
      full_or_regular := fun x ↦ Or.inr (Causal.rayCone_isRegular (h0 x))
      isClosed := by
        have hv := Causal.continuous_snd_tangent (V := V)
        have hY' : Continuous fun p : TangentBundle 𝓘(ℝ, V) V ↦ Y p.1 := hY.comp (FiberBundle.continuous_proj V _)
        have : {p : TangentBundle 𝓘(ℝ, V) V | (p.2 : V) ∈ rayCone (Y p.1)} ∪ zeroVec V V =
            {p | ‖Y p.1‖ • (p.2 : V) = @norm V _ p.2 • Y p.1} := by
          ext p
          have key : ∀ x v : V, v ∈ rayCone (Y x) ∪ {0} ↔ ‖Y x‖ • v = ‖v‖ • Y x := fun x v ↦ by
            have hn : ‖Y x‖ ≠ 0 := norm_ne_zero_iff.2 (h0 x)
            rw [Causal.mem_rayCone_union_zero]
            constructor
            · rintro ⟨k, hk, rfl⟩
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, smul_smul, mul_comm]
            · intro h
              exact ⟨‖Y x‖⁻¹ * ‖v‖, by positivity, by rw [mul_smul, ← h, inv_smul_smul₀ hn]⟩
          exact key p.1 p.2
        rw [this]
        exact isClosed_eq (hY'.norm.smul hv) (hv.norm.smul hY') }
  subset := empty_subset _

omit [FiniteDimensional ℝ V] in
theorem mem_rayFieldPair {Y : V → V} {hY : Continuous Y} {h0 : ∀ x, Y x ≠ 0} {x v : V} :
    (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ (rayFieldPair Y hY h0).causal.carrier ↔ ∃ k : ℝ, 0 < k ∧ v = k • Y x := Iff.rfl

omit [FiniteDimensional ℝ V] in
theorem rayFieldPair_regular {Y : V → V} {hY : Continuous Y} {h0 : ∀ x, Y x ≠ 0} (x : V) :
    IsRegularCone (coneAt (rayFieldPair Y hY h0).causal.carrier x) := Causal.rayCone_isRegular (h0 x)

variable [FiniteDimensional ℝ W]

/-- **The half-lines of `X` along the solution dominate the transport** (`ex:energy-cones` (a)): the closed cone field is `{k X(x, u(x)) : k > 0}`. For `X` which does not
depend on `u` it is the same at all solutions (`transport_dominatesEquation`). -/
theorem transport_dominates {hX hf} {u : V → W} (hu : (transportSystem X f hX hf).equation.IsSolution u) (hc : Continuous fun x ↦ X x (u x))
    (h0 : ∀ x, X x (u x) ≠ 0) : (rayFieldPair (fun x ↦ X x (u x)) hc h0).causality.Dominates (transportSystem X f hX hf).equation u := by
  refine SymmetricSystem.dominates rayFieldPair_regular hu fun x w hw ↦ mem_rayFieldPair.2 ⟨‖w‖ ^ 2, ?_, transportSystem_energyCurrent x (u x) w⟩
  have := norm_pos_iff.2 hw
  positivity

/-- **The equation `D u(Y) = f(x, u)`**, `Y` a vector field without zero, of class `C¹`: the half-lines of `Y` dominate it, at every solution. -/
theorem transport_dominatesEquation {Y : V → V} (hY : ContDiff ℝ 1 Y) (h0 : ∀ x, Y x ≠ 0) (hf : ContDiff ℝ 1 fun p : V × W ↦ f p.1 p.2) :
    (rayFieldPair Y hY.continuous h0).causality.DominatesEquation
      (transportSystem (W := W) (fun x _ ↦ Y x) f (hY.comp contDiff_fst) hf).equation :=
  fun _ hu ↦ transport_dominates hu hY.continuous h0

omit [FiniteDimensional ℝ W] in
/-- **The criterion finds the exact cone**: a closed cone field contains the energy currents of the transport by `Y` if and only if it contains the half-lines of
`Y`. -/
theorem transport_mem_iff [Nontrivial W] {Y : V → V} (hY : ContDiff ℝ 1 Y) (h0 : ∀ x, Y x ≠ 0) (hf : ContDiff ℝ 1 fun p : V × W ↦ f p.1 p.2) (u : V → W)
    (C : ClosedConeField V V) :
    (∀ x w, w ≠ 0 → (⟨x, (transportSystem (W := W) (fun x _ ↦ Y x) f (hY.comp contDiff_fst) hf).energyCurrent x (u x) w⟩ :
      TangentBundle 𝓘(ℝ, V) V) ∈ C.carrier) ↔ (rayFieldPair Y hY.continuous h0).causal.carrier ⊆ C.carrier := by
  constructor
  · rintro h ⟨x, v⟩ hv
    obtain ⟨k, hk, hv⟩ := mem_rayFieldPair.1 hv
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h1 := (C.isCone x).smul (k := k / ‖w‖ ^ 2) (by positivity) (h x w hw)
    have h2 : k • Y x = (k / ‖w‖ ^ 2) • ‖w‖ ^ 2 • Y x := by rw [smul_smul, div_mul_cancel₀ _ (by positivity)]
    have h3 := congrArg (fun y : V ↦ (k / ‖w‖ ^ 2) • y) (transportSystem_energyCurrent (X := fun x _ ↦ Y x) (f := f) (hX := hY.comp contDiff_fst)
      (hf := hf) x (u x) w)
    have h2 := (hv.trans h2).trans h3.symm
    subst h2
    exact h1
  · intro h x w hw
    refine h (mem_rayFieldPair.2 ⟨‖w‖ ^ 2, ?_, transportSystem_energyCurrent x (u x) w⟩)
    have := norm_pos_iff.2 hw
    positivity

/-! ### The transport `∂ₜ u + g · ∇ₓ u = 0` on `ℝ × F` -/

section TimeSpace

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The vector field `(1, g)`. -/
def flowField (g : ℝ × F → F) (p : ℝ × F) : ℝ × F := (1, g p)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem flowField_ne_zero (g : ℝ × F → F) (p : ℝ × F) : flowField g p ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)

omit [FiniteDimensional ℝ F] in
theorem contDiff_flowField {g : ℝ × F → F} (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (flowField g) := contDiff_const.prodMk hg

/-- **The transport `∂ₜ u + g · ∇ₓ u = 0`** on `ℝ × F` (`ex:energy-cones` (a)). -/
def flowSystem (g : ℝ × F → F) (hg : ContDiff ℝ 1 g) : SymmetricSystem (ℝ × F) (ℝ × F) ℝ :=
  transportSystem (fun x _ ↦ flowField g x) (fun _ _ ↦ 0) ((contDiff_flowField hg).comp contDiff_fst) contDiff_const

theorem flowSystem_isSolution_iff {g : ℝ × F → F} {hg : ContDiff ℝ 1 g} {u : ℝ × F → ℝ} : (flowSystem g hg).equation.IsSolution u ↔
    ContDiff ℝ 1 u ∧ ∀ p, fderiv ℝ u p (1, 0) + fderiv ℝ u p (0, g p) = 0 := by
  rw [flowSystem, transportSystem_isSolution_iff]
  refine and_congr Iff.rfl (forall_congr' fun p ↦ ?_)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-- **The half-lines of `(1, g)` dominate `∂ₜ u + g · ∇ₓ u = 0`** (`ex:energy-cones` (a)). -/
theorem flow_dominates {g : ℝ × F → F} (hg : ContDiff ℝ 1 g) :
    (rayFieldPair (flowField g) (contDiff_flowField hg).continuous (flowField_ne_zero g)).causality.DominatesEquation
      (flowSystem g hg).equation := transport_dominatesEquation (contDiff_flowField hg) (flowField_ne_zero g) contDiff_const

omit [FiniteDimensional ℝ F] in
/-- The field `(1, g)`, on the open set where `g` is of class `C¹`. -/
theorem contDiffOn_flowField {O : Set (ℝ × F)} {g : ℝ × F → F} (hg : ContDiffOn ℝ 1 g O) :
    ContDiffOn ℝ 1 (fun p : (ℝ × F) × ℝ ↦ flowField g p.1) (O ×ˢ univ) :=
  contDiffOn_const.prodMk (hg.comp contDiffOn_fst fun _ hp ↦ hp.1)

/-- **The causality of the ordinary differential equation dominates the transport** (`ex:energy-cones` (a)): `g` is a field of class `C¹` on an open set of `ℝ × F`, and the
causality is that of `x' = g(t, x)`, where `p ≤_U q` if a solution goes from `p` to `q` in `U`. -/
theorem flowOn_dominates_ode (g : Causal.Ode.Field F) (hg : ContDiffOn ℝ 1 (g : ℝ × F → F) g.dom) :
    (Causal.Ode.causality g).DominatesEquation
      (transportSystemOn (W := ℝ) g.dom (fun p _ ↦ flowField g p) (fun _ _ ↦ 0) (contDiffOn_flowField hg) contDiffOn_const).equation := by
  rw [← Causal.halfLinePair_causality_eq g]
  haveI : LocallyCompactSpace g.dom := g.dom.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  haveI : SigmaCompactSpace g.dom := sigmaCompactSpace_of_locallyCompact_secondCountable
  refine SymmetricSystem.dominatesEquation (fun p ↦ Causal.halfLineField_regular (hf := g.continuousOn) p) fun p z w hw ↦ ?_
  refine (Causal.mem_halfLineField_iff (hf := g.continuousOn)).2 ⟨‖w‖ ^ 2, ?_, transportSystemOn_energyCurrent p z w⟩
  have := norm_pos_iff.2 hw
  positivity

end TimeSpace

end SymmetricHyperbolic
