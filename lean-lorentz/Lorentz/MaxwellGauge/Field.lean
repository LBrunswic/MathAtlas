import Lorentz.MaxwellGauge.System

/-!
# The light cones determine the field of Maxwell

Target `T-lor-maxwell-gauge` (`programme/roadmap.toml`; `programme/pde/QUESTIONS.md`, Q7, « first step »). **No label is marked**: there is no label.

* `SolvesAt b G J z`: Maxwell's equations at a point for a field of two-forms given by its values `G y v w`: class `C¹`, `dG = 0`, `div G = J`. `divergence b` is
  `Causal.PdeNegative.fieldDivergence` in the basis `b`.
* `state b G`, **`SolvesAt.systemAt`**: the unknown `(E, C)` of `MaxwellGauge.System` satisfies the symmetric system. The equations of constraint are not used.
* `maxwellFieldEquation b J k`: `dβ = 0`, `d*β = J`, for a differential form `β` of degree two and of class `C^k`, `d` being `extDeriv`.
  **`lightPair_dominates_field`**: the light cones dominate it, for every dimension and every `J`.
* `maxwellPotentialEquation b J`: `d*dA = J`, for `A` of class `C^∞`; `maxwellEquation_eq`: `Causal.PdeNegative.maxwellEquation n` is the case of `ℝⁿ`, `J = 0`.
  **`fieldDeterminedByPast`**: `Causal.PotentialGauge.FieldDeterminedByPast`, for the past and for the future, for every causality faster than the light cones.
* `fieldForm A`, `fieldForm_apply`, `fieldForm_isSolution`, **`lightPair_dominates_fieldForm`**: for `A` of class `C^{k+1}`, `k ≥ 1`, `dA` is a solution of class `C^k`.

## Hypothesis checklist

| the target | here |
|---|---|
| `F = dA`, `d*dA = 0` | ⚠ weakened: `d*dA = J`, `J : V → V → ℝ` any function, with no regularity; for two fields with the same `J` the difference has no source |
| the field is dominated by the light cones | ✓ among the forms `β` with `dβ = 0`, `d*β = J`, and not only among those which have a potential |
| the class of `A` | ✓ `A` of class `C²` and `dA` of class `C¹` are enough for the field; in `maxwellPotentialEquation` `A` is of class `C^∞`, as in lean-causal |

## SCOPE (disclosed)

* `J z w` is not asked to be linear in `w`; if it is not, the equation has no solution, for `k ≥ 1` and for the potentials. `maxwellFieldEquation b J 0` has no meaning: `fderiv` is `0` where `β` is not differentiable. Every theorem asks `1 ≤ k`.
* Uniqueness across a slice, for the components `E`, `B` of class `C¹`, is `SymmetricHyperbolic.maxwell_eventuallyEq` (`Lorentz.HyperbolicSystem.Maxwell`), by the same system; here the domination is for the light cones.
* `d*` is written with coordinates, `div β (w) = -∂ₜ β(∂ₜ, w) + ∑ⱼ ∂ⱼ β(e_j, w)`: it is `d*β` up to the sign.
* Only uniqueness: no solution is constructed from data.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace
open Causal (Causality Equation ConePair localEquation mem_localEquation_iff localEquation_isSolution_iff zeroExt zeroExt_of_mem slopePair)
open Causal.PdeNegative (curvature potentialEquation maxwellEquation fieldDivergence potentialEquation_isSolution_iff)
open Causal.PotentialGauge (FieldDeterminedByPast)

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic.Maxwell

universe u v

/-! ### Two-forms, by their values -/

section TwoForm

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `f` is a two-form: bilinear and antisymmetric. -/
structure IsTwoForm (f : V → V → ℝ) : Prop where
  add_left : ∀ v v' w, f (v + v') w = f v w + f v' w
  smul_left : ∀ (c : ℝ) v w, f (c • v) w = c * f v w
  antisymm : ∀ v w, f w v = -f v w

theorem IsTwoForm.sub {f g : V → V → ℝ} (hf : IsTwoForm f) (hg : IsTwoForm g) : IsTwoForm (f - g) where
  add_left v v' w := by simp only [Pi.sub_apply, hf.add_left, hg.add_left]; ring
  smul_left c v w := by simp only [Pi.sub_apply, hf.smul_left, hg.smul_left]; ring
  antisymm v w := by simp only [Pi.sub_apply, hf.antisymm v w, hg.antisymm v w]; ring

/-- The value `f(·, w)`, as a linear form. -/
def IsTwoForm.left {f : V → V → ℝ} (hf : IsTwoForm f) (w : V) : V →ₗ[ℝ] ℝ where
  toFun v := f v w
  map_add' v v' := hf.add_left v v' w
  map_smul' c v := hf.smul_left c v w

theorem isTwoForm_curvature (A : V → V →L[ℝ] ℝ) (z : V) : IsTwoForm (curvature A z) where
  add_left v v' w := by simp only [curvature, map_add, _root_.add_apply]; ring
  smul_left c v w := by simp only [curvature, map_smul, _root_.smul_apply, smul_eq_mul]; ring
  antisymm v w := by simp only [curvature]; ring

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem update_zero_pair (v w x : V) : Function.update ![v, w] 0 x = ![x, w] := by funext i; fin_cases i <;> simp

theorem isTwoForm_alternating (β : V [⋀^Fin 2]→L[ℝ] ℝ) : IsTwoForm fun v w ↦ β ![v, w] where
  add_left v v' w := by simpa only [update_zero_pair] using β.map_update_add ![v, w] 0 v v'
  smul_left c v w := by simpa only [update_zero_pair, smul_eq_mul] using β.map_update_smul ![v, w] 0 c v
  antisymm v w := by
    have h := β.toAlternatingMap.map_swap ![v, w] (i := 0) (j := 1) (by decide)
    have e : ![v, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, v] := by ext i; fin_cases i <;> simp
    rw [e] at h
    exact h

end TwoForm

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type v} [Fintype ι] (b : Basis ι ℝ F)

theorem eq_zero_of_left {f : ℝ × F → ℝ × F → ℝ} (hf : IsTwoForm f) {w : ℝ × F} (h0 : f (1, 0) w = 0) (h : ∀ i, f (0, b i) w = 0) (v : ℝ × F) : f v w = 0 := by
  have h1 : v = v.1 • ((1 : ℝ), (0 : F)) + ∑ i, b.repr v.2 i • ((0 : ℝ), b i) := by
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum, b.sum_repr]
  change hf.left w v = 0
  rw [h1, map_add, map_smul, map_sum]
  simp only [map_smul]
  change v.1 • f (1, 0) w + ∑ i, b.repr v.2 i • f (0, b i) w = 0
  simp [h0, h]

/-- **A two-form is given by its components** `f(∂ₜ, e_j)` and `f(e_i, e_j)`. -/
theorem IsTwoForm.eq_zero {f : ℝ × F → ℝ × F → ℝ} (hf : IsTwoForm f) (h0 : ∀ j, f (1, 0) (0, b j) = 0) (h : ∀ i j, f (0, b i) (0, b j) = 0) : f = 0 := by
  have h1 : ∀ v j, f v (0, b j) = 0 := fun v j ↦ eq_zero_of_left b hf (h0 j) (fun i ↦ h i j) v
  have h2 : f (1, 0) (1, 0) = 0 := by linarith [hf.antisymm (1, 0) (1, 0)]
  funext v w
  refine eq_zero_of_left b hf ?_ (fun i ↦ ?_) v
  · rw [hf.antisymm w]; exact neg_eq_zero.2 (eq_zero_of_left b hf h2 (fun i ↦ by rw [hf.antisymm (1, 0)]; exact neg_eq_zero.2 (h1 _ i)) w)
  · rw [hf.antisymm w]; exact neg_eq_zero.2 (h1 w i)

/-! ### Maxwell's equations for a two-form -/

/-- **The divergence of a two-form** in `ℝ × F`, for the metric `-dt² + ∑ (dxʲ)²` of the basis `b`: `-∂ₜ G(∂ₜ, w) + ∑ⱼ ∂ⱼ G(e_j, w)`. For
`F = ℝⁿ` with its basis it is `Causal.PdeNegative.fieldDivergence`. -/
def divergence (G : ℝ × F → ℝ × F → ℝ × F → ℝ) (z w : ℝ × F) : ℝ :=
  -fderiv ℝ (fun y ↦ G y (1, 0) w) z (1, 0) + ∑ j, fderiv ℝ (fun y ↦ G y (0, b j) w) z (0, b j)

theorem divergence_congr {G G' : ℝ × F → ℝ × F → ℝ × F → ℝ} {z : ℝ × F} (h : G =ᶠ[𝓝 z] G') (w : ℝ × F) : divergence b G z w = divergence b G' z w := by
  have h1 : ∀ v, (fun y ↦ G y v w) =ᶠ[𝓝 z] fun y ↦ G' y v w := fun v ↦ h.mono fun y hy ↦ by simp only [hy]
  simp only [divergence, (h1 _).fderiv_eq]

/-- **Maxwell's equations at the point `z`**, for a field of two-forms `G` given by its values: the components are of class `C¹` at `z`, `dG = 0` and `div G = J` at `z`. -/
structure SolvesAt (G : ℝ × F → ℝ × F → ℝ × F → ℝ) (J : ℝ × F → ℝ × F → ℝ) (z : ℝ × F) : Prop where
  contDiffAt : ∀ v w, ContDiffAt ℝ 1 (fun y ↦ G y v w) z
  closed : ∀ u v w, fderiv ℝ (fun y ↦ G y v w) z u + fderiv ℝ (fun y ↦ G y w u) z v + fderiv ℝ (fun y ↦ G y u v) z w = 0
  div : ∀ w, divergence b G z w = J z w

variable {b} {G G' : ℝ × F → ℝ × F → ℝ × F → ℝ} {J : ℝ × F → ℝ × F → ℝ} {z : ℝ × F}

/-- The difference of two solutions with the same source has no source. -/
theorem SolvesAt.sub (h : SolvesAt b G J z) (h' : SolvesAt b G' J z) : SolvesAt b (G - G') 0 z := by
  have h1 : ∀ v w u, fderiv ℝ (fun y ↦ (G - G') y v w) z u = fderiv ℝ (fun y ↦ G y v w) z u - fderiv ℝ (fun y ↦ G' y v w) z u := fun v w u ↦ by
    change fderiv ℝ (fun y ↦ G y v w - G' y v w) z u = _
    rw [fderiv_fun_sub ((h.contDiffAt v w).differentiableAt one_ne_zero) ((h'.contDiffAt v w).differentiableAt one_ne_zero)]; rfl
  refine ⟨fun v w ↦ (h.contDiffAt v w).sub (h'.contDiffAt v w), fun u v w ↦ ?_, fun w ↦ ?_⟩
  · rw [h1, h1, h1]; linear_combination h.closed u v w - h'.closed u v w
  · have h2 := h.div w
    have h3 := h'.div w
    simp only [divergence] at h2 h3
    simp only [divergence, h1, Finset.sum_sub_distrib, Pi.zero_apply]
    linear_combination h2 - h3

variable (b) in
/-- **The unknown of the symmetric system**: `E j = G(∂ₜ, e_j)` and `C (i, j) = G(e_i, e_j)/√2`. -/
def state (G : ℝ × F → ℝ × F → ℝ × F → ℝ) (y : ℝ × F) : State ι :=
  WithLp.toLp 2 (Sum.elim (fun j ↦ G y (1, 0) (0, b j)) fun q ↦ (√2)⁻¹ * G y (0, b q.1) (0, b q.2))

variable [FiniteDimensional ℝ F]

/-- **Maxwell's equations contain the symmetric system**: `dG = 0` gives `∂ₜ G(e_i, e_j)`, and `div G = 0` gives `∂ₜ G(∂ₜ, e_j)`. The equations of constraint, `div G(·, ∂ₜ) = 0` and
`dG(e_i, e_j, e_k) = 0`, are not used. -/
theorem SolvesAt.systemAt (hG : ∀ y, IsTwoForm (G y)) (h : SolvesAt b G 0 z) : SystemAt (system b).symbol (system b).source (state b G) z := by
  have hd : ContDiffAt ℝ 1 (state b G) z := by
    refine contDiffAt_euclidean.2 ?_
    rintro (j | ⟨i, j⟩)
    · exact h.contDiffAt _ _
    · exact contDiffAt_const.mul (h.contDiffAt _ _)
  have h0 : ∀ c v, fderiv ℝ (state b G) z v c = fderiv ℝ (fun y ↦ state b G y c) z v := fun c v ↦ by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) c : State ι →L[ℝ] ℝ).hasFDerivAt.comp z (hd.differentiableAt one_ne_zero).hasFDerivAt
    exact (congrArg (fun L : ℝ × F →L[ℝ] ℝ ↦ L v) h1.fderiv).symm
  have h1 : ∀ j v, fderiv ℝ (state b G) z v (.inl j) = fderiv ℝ (fun y ↦ G y (1, 0) (0, b j)) z v := fun j v ↦ h0 _ v
  have h2 : ∀ i j v, fderiv ℝ (state b G) z v (.inr (i, j)) = (√2)⁻¹ * fderiv ℝ (fun y ↦ G y (0, b i) (0, b j)) z v := fun i j v ↦ by
    rw [h0]
    change fderiv ℝ (fun y ↦ (√2)⁻¹ * G y (0, b i) (0, b j)) z v = _
    rw [fderiv_const_mul ((h.contDiffAt _ _).differentiableAt one_ne_zero)]; rfl
  have h3 : ∀ v w u, fderiv ℝ (fun y ↦ G y w v) z u = -fderiv ℝ (fun y ↦ G y v w) z u := fun v w u ↦ by
    rw [show (fun y ↦ G y w v) = fun y ↦ -G y v w from funext fun y ↦ (hG y).antisymm v w, fderiv_fun_neg]; rfl
  have hr : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine (systemAt_iff b).2 ⟨hd, fun j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [h1, h2, h3 (0, b _) (0, b j)]
    have h4 := h.div (0, b j)
    simp only [divergence, Pi.zero_apply] at h4
    have h5 : ∑ i, ((√2)⁻¹ * fderiv ℝ (fun y ↦ G y (0, b i) (0, b j)) z (0, b i) - (√2)⁻¹ * -fderiv ℝ (fun y ↦ G y (0, b i) (0, b j)) z (0, b i)) =
        2 * (√2)⁻¹ * ∑ i, fderiv ℝ (fun y ↦ G y (0, b i) (0, b j)) z (0, b i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h5]
    linear_combination -h4 - 2 * (∑ i, fderiv ℝ (fun y ↦ G y (0, b i) (0, b j)) z (0, b i)) * hr
  · rw [h1, h1, h2]
    have h4 := h.closed (1, 0) (0, b i) (0, b j)
    rw [h3 (1, 0) (0, b j)] at h4
    linear_combination (√2)⁻¹ * h4

omit [FiniteDimensional ℝ F] in
theorem state_eq_zero {y : ℝ × F} (hG : IsTwoForm (G y)) (h : state b G y = 0) : G y = 0 := by
  refine hG.eq_zero b (fun j ↦ congrArg (fun w : State ι ↦ w (.inl j)) h) fun i j ↦ ?_
  have h1 : (√2)⁻¹ * G y (0, b i) (0, b j) = 0 := congrArg (fun w : State ι ↦ w (.inr (i, j))) h
  exact (mul_eq_zero.1 h1).resolve_left (by positivity)

omit [FiniteDimensional ℝ F] in
theorem state_of_eq_zero {y : ℝ × F} (h : G y = 0) : state b G y = 0 := by
  ext (j | ⟨i, j⟩) <;> simp [state, h]

variable (b) in
theorem zero_isSolution_system : (system b).equation.IsSolution fun _ ↦ 0 :=
  (localEquation_isSolution_iff (hP := SystemAt.congr (system b).symbol (system b).source)).2 fun _ ↦ (systemAt_iff b).2 ⟨contDiffAt_const, by simp, by simp⟩

/-- **A field of two-forms without source which vanishes before `p` vanishes near `p`**, for a causality `C` which determines the symmetric system by the past at `0`. -/
theorem exists_opens_eventuallyEq_zero {C : Causality (ℝ × F)} (hC : C.DeterminedByPast (system b).equation fun _ ↦ 0) (p : ℝ × F) {N : Set (ℝ × F)} (hN : N ∈ 𝓝 p) :
    ∃ U : Opens (ℝ × F), p ∈ U ∧ (U : Set (ℝ × F)) ⊆ N ∧ ∀ D : ℝ × F → ℝ × F → ℝ × F → ℝ, (∀ y, IsTwoForm (D y)) → (∀ z ∈ U, SolvesAt b D 0 z) →
      (∀ y, C.le U y p → y ≠ p → D =ᶠ[𝓝 y] 0) → D =ᶠ[𝓝 p] 0 := by
  obtain ⟨U, hpU, hUN, hU⟩ := hC p N hN
  refine ⟨U, hpU, hUN, fun D hD hs h ↦ ?_⟩
  have h1 := hU (fun x ↦ state b D x) ((mem_localEquation_iff (hP := SystemAt.congr (system b).symbol (system b).source)).2 fun z hz ↦ (hs z hz).systemAt hD) fun y hy hne ↦
    (h y hy hne).mono fun z hz _ ↦ state_of_eq_zero hz
  filter_upwards [h1, U.isOpen.mem_nhds hpU] with z hz hzU using state_eq_zero (hD z) (hz hzU)

variable (b) in
/-- Every causality which is faster than the light cones determines the symmetric system, by the past and by the future. -/
theorem dominates_system_zero {C : Causality (ℝ × F)} (hC : (lightPair b).causality.LeNested C) : C.Dominates (system b).equation fun _ ↦ 0 :=
  (lightPair_dominates_system b _ (zero_isSolution_system b)).of_faster hC

/-! ### The field as unknown -/

section FieldEquation

variable (b) (J) (k : ℕ∞ω)

/-- **Maxwell's equations at a point**, for a differential form `β` of degree two: `β` is of class `C^k` at `z`, `dβ = 0`, and `div β = J`, that is `d*β = J` up to the sign. -/
def FieldAt (β : ℝ × F → (ℝ × F) [⋀^Fin 2]→L[ℝ] ℝ) (z : ℝ × F) : Prop :=
  ContDiffAt ℝ k β z ∧ extDeriv β z = 0 ∧ ∀ w, divergence b (fun y v w ↦ β y ![v, w]) z w = J z w

omit [FiniteDimensional ℝ F] in
theorem FieldAt.congr (β β' : ℝ × F → (ℝ × F) [⋀^Fin 2]→L[ℝ] ℝ) (z : ℝ × F) (h : β =ᶠ[𝓝 z] β') (hβ : FieldAt b J k β z) : FieldAt b J k β' z := by
  refine ⟨hβ.1.congr_of_eventuallyEq h.symm, ?_, fun w ↦ ?_⟩
  · rw [extDeriv, ← h.fderiv_eq]; exact hβ.2.1
  · rw [← hβ.2.2 w]
    exact (divergence_congr b (h.mono fun y hy ↦ by simp only [hy]) w).symm

/-- **The equations of Maxwell** `dβ = 0`, `d*β = J`, for the field `β`, a form of degree two and of class `C^k` on `ℝ × F`. The source `J` is any function. -/
def maxwellFieldEquation : Equation (ℝ × F) ((ℝ × F) [⋀^Fin 2]→L[ℝ] ℝ) := localEquation (FieldAt b J k) (FieldAt.congr b J k)

variable {b J k}

omit [FiniteDimensional ℝ F] in
theorem maxwellFieldEquation_isSolution_iff {β : ℝ × F → (ℝ × F) [⋀^Fin 2]→L[ℝ] ℝ} : (maxwellFieldEquation b J k).IsSolution β ↔
    ContDiff ℝ k β ∧ (∀ z, extDeriv β z = 0) ∧ ∀ z w, divergence b (fun y v w ↦ β y ![v, w]) z w = J z w :=
  localEquation_isSolution_iff.trans ⟨fun h ↦ ⟨contDiff_iff_contDiffAt.2 fun z ↦ (h z).1, fun z ↦ (h z).2.1, fun z ↦ (h z).2.2⟩,
    fun h z ↦ ⟨h.1.contDiffAt, h.2.1 z, h.2.2 z⟩⟩

omit [FiniteDimensional ℝ F] in
theorem FieldAt.solvesAt (hk : 1 ≤ k) {β : ℝ × F → (ℝ × F) [⋀^Fin 2]→L[ℝ] ℝ} (h : FieldAt b J k β z) : SolvesAt b (fun y v w ↦ β y ![v, w]) J z := by
  have h1 := h.1.of_le hk
  refine ⟨fun v w ↦ (ContinuousAlternatingMap.apply ℝ (ℝ × F) ℝ ![v, w]).contDiff.contDiffAt.comp z h1, fun u v w ↦ ?_, h.2.2⟩
  have h2 := (extDeriv_apply (n := 2) (h1.differentiableAt one_ne_zero) ![u, v, w]).symm.trans (by rw [h.2.1]; rfl : _ = (0 : ℝ))
  rw [Fin.sum_univ_three] at h2
  have e0 : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by funext i; fin_cases i <;> rfl
  have e1 : Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] := by funext i; fin_cases i <;> rfl
  have e2 : Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by funext i; fin_cases i <;> rfl
  have e3 : (fun y ↦ β y ![w, u]) = fun y ↦ -β y ![u, w] := funext fun y ↦ (isTwoForm_alternating (β y)).antisymm u w
  rw [e0, e1, e2] at h2
  rw [e3, fderiv_fun_neg]
  simp at h2 ⊢
  linarith

/-- **The light cones dominate the equations of Maxwell** `dβ = 0`, `d*β = J`, in `ℝ × F`, for every dimension and every source: a field of class `C^k`, `k ≥ 1`, is determined by the past
and by the future. -/
theorem lightPair_dominates_field (hk : 1 ≤ k) : (lightPair b).causality.DominatesEquation (maxwellFieldEquation b J k) := by
  have key : ∀ C : Causality (ℝ × F), C.DeterminedByPast (system b).equation (fun _ ↦ 0) → ∀ β, (maxwellFieldEquation b J k).IsSolution β →
      C.DeterminedByPast (maxwellFieldEquation b J k) β := fun C hC β hβ p N hN ↦ by
    obtain ⟨U, hpU, hUN, hU⟩ := exists_opens_eventuallyEq_zero hC p hN
    refine ⟨U, hpU, hUN, fun v hv h ↦ ?_⟩
    have h1 := hU (fun y v' w ↦ zeroExt U v y ![v', w] - β y ![v', w]) (fun y ↦ (isTwoForm_alternating _).sub (isTwoForm_alternating _))
      (fun z hz ↦ ((hv z hz).solvesAt hk).sub ((localEquation_isSolution_iff.1 hβ z).solvesAt hk)) fun y hy hne ↦ by
        filter_upwards [h y hy hne, U.isOpen.mem_nhds (C.le_mem_left hy)] with z hz hzU
        funext v' w
        rw [zeroExt_of_mem hzU, hz hzU]; exact sub_self _
    filter_upwards [h1] with z hz hzU
    ext m
    have h2 := congrFun (congrFun hz (m 0)) (m 1)
    have h3 : ![m 0, m 1] = m := by funext i; fin_cases i <;> rfl
    rw [zeroExt_of_mem hzU, h3] at h2
    exact sub_eq_zero.1 h2
  exact fun β hβ ↦ ⟨key _ (dominates_system_zero b fun _ _ _ h ↦ h).1 β hβ, key _ (dominates_system_zero b fun _ _ _ h ↦ h).2 β hβ⟩

end FieldEquation

/-! ### The field of a potential -/

section Potential

variable (b) (J) in
/-- **Maxwell's equation for a potential** `A`, with the source `J`: `d*dA = J` on `ℝ × F`, `A` of class `C^∞`. It contains `Causal.PdeNegative.maxwellEquation`
(`maxwellEquation_eq`). -/
def maxwellPotentialEquation : Equation (ℝ × F) ((ℝ × F) →L[ℝ] ℝ) :=
  potentialEquation (fun G z ↦ ∀ w, divergence b G z w = J z w) fun _ _ _ h hG w ↦ (divergence_congr b h w).symm.trans (hG w)

/-- Maxwell's equation of `Causal.Model.PdeNegative.Potential` is the case of `F = ℝⁿ`, with its basis, and without source. -/
theorem maxwellEquation_eq (n : ℕ) : maxwellEquation n = maxwellPotentialEquation (Pi.basisFun ℝ (Fin n)) 0 := by
  have h : ∀ G z w, divergence (Pi.basisFun ℝ (Fin n)) G z w = fieldDivergence G z w := fun G z w ↦ by
    simp only [divergence, fieldDivergence, Pi.basisFun_apply]
  simp only [maxwellEquation, maxwellPotentialEquation, h, Pi.zero_apply]

omit [FiniteDimensional ℝ F] in
/-- **The field of a potential of class `C²`** satisfies `d(dA) = 0`; so if `d*dA = J` it solves Maxwell's equations, and it is of class `C¹`. -/
theorem solvesAt_curvature {A : ℝ × F → (ℝ × F) →L[ℝ] ℝ} (hA : ContDiffAt ℝ 2 A z) (h : ∀ w, divergence b (curvature A) z w = J z w) :
    SolvesAt b (curvature A) J z := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ A) z := hA.fderiv_right (m := 1) (by norm_num)
  have h2 : ∀ v w, ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ A y v w) z := fun v w ↦ (h1.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have h3 : ∀ u v w, fderiv ℝ (fun y ↦ fderiv ℝ A y v w) z u = fderiv ℝ (fderiv ℝ A) z u v w := fun u v w ↦ by
    have h4 := h1.differentiableAt one_ne_zero
    rw [fderiv_clm_apply (h4.clm_apply (differentiableAt_const v)) (differentiableAt_const w), fderiv_clm_apply h4 (differentiableAt_const v)]
    simp
  have h5 : ∀ u v w, fderiv ℝ (fun y ↦ curvature A y v w) z u = fderiv ℝ (fderiv ℝ A) z u v w - fderiv ℝ (fderiv ℝ A) z u w v := fun u v w ↦ by
    rw [← h3, ← h3]
    change fderiv ℝ (fun y ↦ fderiv ℝ A y v w - fderiv ℝ A y w v) z u = _
    rw [fderiv_fun_sub ((h2 _ _).differentiableAt one_ne_zero) ((h2 _ _).differentiableAt one_ne_zero)]; rfl
  have h6 := hA.isSymmSndFDerivAt (by simp)
  refine ⟨fun v w ↦ (h2 v w).sub (h2 w v), fun u v w ↦ ?_, h⟩
  rw [h5, h5, h5, h6 u v, h6 w u, h6 v w]
  ring

/-- **The field of a solution of `d*dA = J` is determined by the past**, for every causality which determines the symmetric system. -/
theorem fieldDeterminedByPast_of_system {C : Causality (ℝ × F)} (hC : C.DeterminedByPast (system b).equation fun _ ↦ 0) {A : ℝ × F → (ℝ × F) →L[ℝ] ℝ}
    (hA : (maxwellPotentialEquation b J).IsSolution A) : FieldDeterminedByPast C (maxwellPotentialEquation b J) A := by
  intro p N hN
  obtain ⟨U, hpU, hUN, hU⟩ := exists_opens_eventuallyEq_zero hC p hN
  have hA' := potentialEquation_isSolution_iff.1 hA
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by norm_cast
  refine ⟨U, hpU, hUN, fun v hv h ↦ ?_⟩
  have h1 := hU (curvature (zeroExt U v) - curvature A) (fun y ↦ (isTwoForm_curvature _ y).sub (isTwoForm_curvature _ y))
    (fun z hz ↦ (solvesAt_curvature ((hv z hz).1.of_le h2) (hv z hz).2).sub (solvesAt_curvature (hA'.1.contDiffAt.of_le h2) (hA'.2 z)))
    fun y hy hne ↦ (h y hy hne).mono fun z hz ↦ by rw [Pi.sub_apply, hz, sub_self]; rfl
  exact h1.mono fun z hz ↦ sub_eq_zero.1 hz

/-- **The light cones determine the field of a solution of Maxwell's equation `d*dA = J`**, by the past and by the future, in every dimension, and so does every causality faster
than the light cones. It is the hypothesis of `Causal.PotentialGauge.maxwell_exists_gauge`. -/
theorem fieldDeterminedByPast {C : Causality (ℝ × F)} (hC : (lightPair b).causality.LeNested C) {A : ℝ × F → (ℝ × F) →L[ℝ] ℝ}
    (hA : (maxwellPotentialEquation b J).IsSolution A) : FieldDeterminedByPast C (maxwellPotentialEquation b J) A ∧
      FieldDeterminedByPast C.dual (maxwellPotentialEquation b J) A :=
  ⟨fieldDeterminedByPast_of_system (dominates_system_zero b hC).1 hA, fieldDeterminedByPast_of_system (C := C.dual) (dominates_system_zero b hC).2 hA⟩

/-! ### The field `dA` as a differential form -/

/-- The field `dA`, as a differential form of degree two: the exterior derivative of `A`. -/
def fieldForm (A : ℝ × F → (ℝ × F) →L[ℝ] ℝ) : ℝ × F → (ℝ × F) [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × F) (F := ℝ) (0 : Fin 1) (A y)

omit [FiniteDimensional ℝ F] in
/-- Its values are those of `curvature`. -/
theorem fieldForm_apply {A : ℝ × F → (ℝ × F) →L[ℝ] ℝ} (hA : DifferentiableAt ℝ A z) (v w : ℝ × F) : fieldForm A z ![v, w] = curvature A z v w :=
  Causal.PdeNegative.extDeriv_eq_curvature (fun _ _ ↦ rfl)
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × F) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp z hA) hA v w

omit [FiniteDimensional ℝ F] in
/-- **The field of a potential of class `C^{k+1}`, `k ≥ 1`, with `d*dA = J`, is a solution of Maxwell's equations of class `C^k`**: one derivative is lost. -/
theorem fieldForm_isSolution {k : ℕ∞ω} (hk : 1 ≤ k) {A : ℝ × F → (ℝ × F) →L[ℝ] ℝ} (hA : ContDiff ℝ (k + 1) A) (h : ∀ z w, divergence b (curvature A) z w = J z w) :
    (maxwellFieldEquation b J k).IsSolution (fieldForm A) := by
  have hα : ContDiff ℝ (k + 1) fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × F) (F := ℝ) (0 : Fin 1) (A y) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × F) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp hA
  have h1 : (fun y v w ↦ fieldForm A y ![v, w]) = curvature A := by
    funext y v w
    exact fieldForm_apply (hA.differentiable (by simp) y) v w
  have h2 : (2 : ℕ∞ω) ≤ k + 1 := by
    have := add_le_add_left hk 1
    rwa [one_add_one_eq_two] at this
  refine maxwellFieldEquation_isSolution_iff.2 ⟨?_, fun z ↦ ?_, fun z w ↦ by rw [h1]; exact h z w⟩
  · exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℝ × F) ℝ).contDiff.comp (hα.fderiv_right le_rfl)
  · exact extDeriv_extDeriv_apply hα.contDiffAt (by simpa using h2)

/-- **The field of a potential is dominated by the light cones**: `dA` is determined, by the past and by the future, among all the fields of class `C^k` with `dβ = 0` and `d*β = J`, and not
only among those which have a potential. Here `A` is of class `C^{k+1}`, `k ≥ 1`. -/
theorem lightPair_dominates_fieldForm {k : ℕ∞ω} (hk : 1 ≤ k) {A : ℝ × F → (ℝ × F) →L[ℝ] ℝ} (hA : ContDiff ℝ (k + 1) A)
    (h : ∀ z w, divergence b (curvature A) z w = J z w) : (lightPair b).causality.Dominates (maxwellFieldEquation b J k) (fieldForm A) :=
  lightPair_dominates_field hk _ (fieldForm_isSolution hk hA h)

end Potential

end SymmetricHyperbolic.Maxwell
