import Lorentz.Dominating.Examples
import Causal.Model.DeterminationGauge
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The symmetric hyperbolic system in the equations of Maxwell, and its energy current

Target `T-lor-maxwell-gauge` (`programme/roadmap.toml`; `programme/pde/QUESTIONS.md`, Q7, « first step »). **No label is marked**: there is no label.

In `ℝ × F`, `F` a normed space of finite dimension with a basis `b`, which is taken as orthonormal: for a two-form `G` let `E_j = G(∂ₜ, e_j)` and
`G_ij = G(e_i, e_j)`. The equations `dG = 0`, `d*G = 0` contain

> `∂ₜ G_ij = ∂_i E_j - ∂_j E_i`, `∂ₜ E_j = ∑ i, ∂_i G_ij`.

With `C_ij = G_ij/√2` for all the pairs `(i, j)`, this is a symmetric system for `(E, C)`, `S(dt) = 1`, and its energy current is
`(|E|² + |C|², -2 ∑ j, G_ij E_j)`. It is in the light cone because `G_ij` is antisymmetric (`sum_mul_flux_le`): for `|s| ≤ 1`, the square
`∑ (C_ij + (s_i E_j - s_j E_i)/√2)²` is not negative. For `F = ℝ³` the `G_ij` are the components of `B`, and the current is twice that of Poynting.

* `lightPair b`, `mem_lightPair`: the light cones `∑ xᵢ² ≤ t²`, `t > 0`, `xᵢ` the coordinates in `b`.
* `system b`, **`systemAt_iff`**, `symbol_fst`: the system, in components.
* `energyCurrent_eq`, **`energyCurrent_mem`**: the energy current, in the light cones.
* **`lightPair_dominates_system`**: the light cones dominate the system, by `SymmetricSystem.dominatesEquation`.

## Hypothesis checklist

| the target | here |
|---|---|
| `ℝ × ℝⁿ`, `n ≥ 1` | ⚠ weakened: every `n`; `F` any normed space of finite dimension, with a basis |

## SCOPE (disclosed)

* All the pairs `(i, j)` are unknowns, `(j, i)` too: the system is also for `C` which is not antisymmetric, and only the antisymmetric part of `C` acts on `E`.
* Not stated: whether each vector of the light cone is an energy current (by hand, it is so for `n ≥ 2`; for `n = 1` they are the multiples of `∂ₜ`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace
open Causal (ConePair IsRegularCone IsCone coneAt slopeClosed slopeOpen slopePair constPair)

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic.Maxwell

universe u v

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type v} [Fintype ι] (b : Basis ι ℝ F)

/-! ### The light cones of a basis -/

/-- The coordinates in the basis `b`, with values in the Euclidean space: the isometry for the scalar product for which `b` is orthonormal. -/
def toEuclid : F ≃L[ℝ] EuclideanSpace ℝ ι := haveI := b.finiteDimensional_of_finite; b.equivFunL.trans (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm

theorem toEuclid_apply (x : F) (i : ι) : toEuclid b x i = b.repr x i := rfl

/-- The linear equivalence `ℝ × F → ℝ × ℝ^ι` of the coordinates. -/
def toMinkowski : (ℝ × F) ≃L[ℝ] ℝ × EuclideanSpace ℝ ι := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (toEuclid b)

theorem toMinkowski_apply (v : ℝ × F) : toMinkowski b v = (v.1, toEuclid b v.2) := rfl

/-- **The light cones of `ℝ × F` for the scalar product for which the basis `b` is orthonormal**: `|x| < t` and `|x| ≤ t`, `(t, x) ≠ 0`,
where `|x|² = ∑ xᵢ²`, `xᵢ` the coordinates in `b`. The norm of `F` only gives the topology. -/
def lightPair : ConePair (ℝ × F) (ℝ × F) :=
  constPair (toMinkowski b ⁻¹' slopeOpen (EuclideanSpace ℝ ι) 1) (toMinkowski b ⁻¹' slopeClosed (EuclideanSpace ℝ ι) 1)
    ⟨fun k v hk hv ↦ by
        have := (Causal.slopeOpen_isCone (F := EuclideanSpace ℝ ι) 1).smul hk hv
        rwa [mem_preimage, map_smul], fun v w hv hw ↦ by
        have := (Causal.slopeOpen_isCone (F := EuclideanSpace ℝ ι) 1).add hv hw
        rwa [mem_preimage, map_add]⟩
    ((Causal.isOpen_slopeOpen 1).preimage (toMinkowski b).continuous)
    ⟨fun k v hk hv ↦ by
        have := (Causal.slopeClosed_isCone (F := EuclideanSpace ℝ ι) one_pos).smul hk hv
        rwa [mem_preimage, map_smul], fun v w hv hw ↦ by
        have := (Causal.slopeClosed_isCone (F := EuclideanSpace ℝ ι) one_pos).add hv hw
        rwa [mem_preimage, map_add]⟩
    (Or.inr ⟨ContinuousLinearMap.fst ℝ ℝ F, fun _ hv ↦ Causal.fst_pos_of_slopeClosed (F := EuclideanSpace ℝ ι) one_pos hv⟩)
    (by
      have h := (Causal.isClosed_slopeClosed (F := EuclideanSpace ℝ ι) 1).preimage (toMinkowski b).continuous
      have e : toMinkowski b ⁻¹' slopeClosed (EuclideanSpace ℝ ι) 1 ∪ {0} = toMinkowski b ⁻¹' (slopeClosed (EuclideanSpace ℝ ι) 1 ∪ {0}) := by
        ext v; simp
      rwa [e])
    (preimage_mono (Causal.slopeOpen_subset one_pos le_rfl))

theorem mem_lightPair {p v : ℝ × F} :
    (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) ∈ (lightPair b).causal.carrier ↔ v ≠ 0 ∧ ‖toEuclid b v.2‖ ≤ v.1 := by
  have h : (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) ∈ (lightPair b).causal.carrier ↔
    toMinkowski b v ≠ 0 ∧ ‖toEuclid b v.2‖ ≤ 1 * v.1 := Iff.rfl
  rw [h, one_mul, Ne, EmbeddingLike.map_eq_zero_iff]

theorem isRegularCone_light : IsRegularCone (toMinkowski b ⁻¹' slopeClosed (EuclideanSpace ℝ ι) 1) :=
  ⟨ContinuousLinearMap.fst ℝ ℝ F, fun _ hv ↦ Causal.fst_pos_of_slopeClosed (F := EuclideanSpace ℝ ι) one_pos hv⟩

theorem lightPair_regular (p : ℝ × F) : IsRegularCone (coneAt (lightPair b).causal.carrier p) := isRegularCone_light b

/-! ### The symmetric system -/

/-- **The unknown of the system**: `(E, C)`, `E j` for `j : ι` and `C (i, j)` for `i, j : ι`. For a two-form `G` it is `E j = G(∂ₜ, e_j)`,
`C (i, j) = G(e_i, e_j)/√2`: see `state`. -/
abbrev State (ι : Type v) [Fintype ι] := EuclideanSpace ℝ (ι ⊕ ι × ι)

/-- The symbol, by its components: `(S(σ) w)_j = σ(∂ₜ) E_j - ∑ i, σ(e_i) (C_ij - C_ji)/√2` and `(S(σ) w)_ij = σ(∂ₜ) C_ij - (σ(e_i) E_j - σ(e_j) E_i)/√2`. -/
def symbolFun (σ : ℝ × F →L[ℝ] ℝ) (w : State ι) : State ι := WithLp.toLp 2 (Sum.elim
  (fun j ↦ σ (1, 0) * w (.inl j) - (√2)⁻¹ * ∑ i, σ (0, b i) * (w (.inr (i, j)) - w (.inr (j, i))))
  (fun q ↦ σ (1, 0) * w (.inr q) - (√2)⁻¹ * (σ (0, b q.1) * w (.inl q.2) - σ (0, b q.2) * w (.inl q.1))))

theorem symbolFun_inl (σ : ℝ × F →L[ℝ] ℝ) (w : State ι) (j : ι) : symbolFun b σ w (.inl j) =
    σ (1, 0) * w (.inl j) - (√2)⁻¹ * ∑ i, σ (0, b i) * (w (.inr (i, j)) - w (.inr (j, i))) := rfl

theorem symbolFun_inr (σ : ℝ × F →L[ℝ] ℝ) (w : State ι) (i j : ι) : symbolFun b σ w (.inr (i, j)) =
    σ (1, 0) * w (.inr (i, j)) - (√2)⁻¹ * (σ (0, b i) * w (.inl j) - σ (0, b j) * w (.inl i)) := rfl

variable [FiniteDimensional ℝ F]

/-- **The principal symbol**, linear in the covector `σ`; it is constant. -/
def symbol : (ℝ × F →L[ℝ] ℝ) →L[ℝ] State ι →L[ℝ] State ι := LinearMap.toContinuousBilinearMap <|
  LinearMap.mk₂ ℝ (symbolFun b)
    (fun σ σ' w ↦ by
      ext (j | ⟨i, j⟩)
      · simp only [PiLp.add_apply, symbolFun_inl, _root_.add_apply, add_mul, Finset.sum_add_distrib]; ring
      · simp only [PiLp.add_apply, symbolFun_inr, _root_.add_apply]; ring)
    (fun c σ w ↦ by
      ext (j | ⟨i, j⟩)
      · simp only [PiLp.smul_apply, symbolFun_inl, _root_.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
      · simp only [PiLp.smul_apply, symbolFun_inr, _root_.smul_apply, smul_eq_mul]; ring)
    (fun σ w w' ↦ by
      ext (j | ⟨i, j⟩)
      · simp only [PiLp.add_apply, symbolFun_inl, add_sub_add_comm, mul_add, Finset.sum_add_distrib]
      · simp only [PiLp.add_apply, symbolFun_inr]; ring)
    (fun c σ w ↦ by
      ext (j | ⟨i, j⟩)
      · simp only [PiLp.smul_apply, symbolFun_inl, smul_eq_mul, ← mul_sub, mul_left_comm _ c, ← Finset.mul_sum]
      · simp only [PiLp.smul_apply, symbolFun_inr, smul_eq_mul]; ring)

theorem symbol_apply (σ : ℝ × F →L[ℝ] ℝ) (w : State ι) : symbol b σ w = symbolFun b σ w := rfl

/-- **`S(dt)` is the identity**: the system is hyperbolic in the direction of `t`. -/
theorem symbol_fst (w : State ι) : symbol b (ContinuousLinearMap.fst ℝ ℝ F) w = w := by
  ext (j | ⟨i, j⟩) <;> simp [symbol_apply, symbolFun_inl, symbolFun_inr]

/-- The scalar product `⟨S(σ) w, w'⟩`, which is symmetric in `(w, w')`. -/
theorem inner_symbol (σ : ℝ × F →L[ℝ] ℝ) (w w' : State ι) : ⟪symbol b σ w, w'⟫ = σ (1, 0) * ⟪w, w'⟫ -
    (√2)⁻¹ * ∑ i, σ (0, b i) * ∑ j, ((w (.inr (i, j)) - w (.inr (j, i))) * w' (.inl j) + w (.inl j) * (w' (.inr (i, j)) - w' (.inr (j, i)))) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Fintype.sum_prod_type, symbol_apply, symbolFun_inl, symbolFun_inr]
  have e1 : ∑ j, w' (.inl j) * (σ (1, 0) * w (.inl j) - (√2)⁻¹ * ∑ i, σ (0, b i) * (w (.inr (i, j)) - w (.inr (j, i)))) =
      σ (1, 0) * ∑ j, w' (.inl j) * w (.inl j) - (√2)⁻¹ * ∑ i, ∑ j, σ (0, b i) * ((w (.inr (i, j)) - w (.inr (j, i))) * w' (.inl j)) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub, mul_left_comm _ (√2)⁻¹, Finset.mul_sum]
    congr 1
    · ring
    · exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  have e2 : ∑ i, ∑ j, w' (.inr (i, j)) * (σ (1, 0) * w (.inr (i, j)) - (√2)⁻¹ * (σ (0, b i) * w (.inl j) - σ (0, b j) * w (.inl i))) =
      σ (1, 0) * ∑ i, ∑ j, w' (.inr (i, j)) * w (.inr (i, j)) - (√2)⁻¹ * ∑ i, ∑ j, σ (0, b i) * (w (.inl j) * (w' (.inr (i, j)) - w' (.inr (j, i)))) := by
    have e3 : ∑ i, ∑ j, σ (0, b j) * w (.inl i) * w' (.inr (i, j)) = ∑ i, ∑ j, σ (0, b i) * w (.inl j) * w' (.inr (j, i)) := Finset.sum_comm
    have e4 : ∑ i, ∑ j, σ (0, b i) * (w (.inl j) * (w' (.inr (i, j)) - w' (.inr (j, i)))) =
        ∑ i, ∑ j, σ (0, b i) * w (.inl j) * w' (.inr (i, j)) - ∑ i, ∑ j, σ (0, b i) * w (.inl j) * w' (.inr (j, i)) := by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e4, ← e3]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e1, e2]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  ring

/-- **The symmetric system of Maxwell** on `ℝ × F`, for the unknown `(E, C)`:
`∂ₜ E_j = ∑ i, ∂_i (C_ij - C_ji)/√2`, `∂ₜ C_ij = (∂_i E_j - ∂_j E_i)/√2` (`systemAt_iff`). -/
def system : SymmetricSystem (ℝ × F) (ℝ × F) (State ι) := .ofNormed (fun _ _ ↦ symbol b) (fun _ _ ↦ 0) (fun _ _ σ w w' ↦ by
    change ⟪symbol b σ w, w'⟫ = ⟪w, symbol b σ w'⟫
    rw [real_inner_comm (symbol b σ w') w, inner_symbol, inner_symbol, real_inner_comm w' w]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)) contDiff_const contDiff_const

omit [FiniteDimensional ℝ F] in
theorem sum_state {κ : Type*} (s : Finset κ) (f : κ → State ι) (c : ι ⊕ ι × ι) : (∑ k ∈ s, f k) c = ∑ k ∈ s, f k c :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) c : State ι →L[ℝ] ℝ) f s

/-- **The system at a point, in components.** -/
theorem systemAt_iff {U : ℝ × F → State ι} {z : ℝ × F} : SystemAt (system b).symbol (system b).source U z ↔ ContDiffAt ℝ 1 U z ∧
    (∀ j, fderiv ℝ U z (1, 0) (.inl j) = (√2)⁻¹ * ∑ i, (fderiv ℝ U z (0, b i) (.inr (i, j)) - fderiv ℝ U z (0, b i) (.inr (j, i)))) ∧
    ∀ i j, fderiv ℝ U z (1, 0) (.inr (i, j)) = (√2)⁻¹ * (fderiv ℝ U z (0, b i) (.inl j) - fderiv ℝ U z (0, b j) (.inl i)) := by
  have h0 : SystemAt (system b).symbol (system b).source U z ↔ ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, State ι) 1 U z ∧
      ∑ k, symbol b (coordForm (ℝ × F) k) (dMap (E := ℝ × F) U z (finBasis ℝ (ℝ × F) k)) = 0 := Iff.rfl
  rw [h0, contMDiffAt_iff_contDiffAt, dMap_eq_fderiv]
  refine and_congr Iff.rfl ?_
  set D : ℝ × F →L[ℝ] State ι := fderiv ℝ U z
  have key : ∀ (v : ℝ × F) (c : ι ⊕ ι × ι), ∑ k, coordForm (ℝ × F) k v * D (finBasis ℝ (ℝ × F) k) c = D v c := fun v c ↦ by
    conv_rhs => rw [← (finBasis ℝ (ℝ × F)).sum_repr v]
    simp only [map_sum, map_smul, sum_state, PiLp.smul_apply, smul_eq_mul]
    rfl
  have h1 : ∀ j, (∑ k, symbol b (coordForm (ℝ × F) k) (D (finBasis ℝ (ℝ × F) k))) (.inl j) =
      D (1, 0) (.inl j) - (√2)⁻¹ * ∑ i, (D (0, b i) (.inr (i, j)) - D (0, b i) (.inr (j, i))) := fun j ↦ by
    simp only [sum_state, symbol_apply, symbolFun_inl, Finset.sum_sub_distrib, key, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_sub, Finset.sum_sub_distrib, key]
  have h2 : ∀ i j, (∑ k, symbol b (coordForm (ℝ × F) k) (D (finBasis ℝ (ℝ × F) k))) (.inr (i, j)) =
      D (1, 0) (.inr (i, j)) - (√2)⁻¹ * (D (0, b i) (.inl j) - D (0, b j) (.inl i)) := fun i j ↦ by
    simp only [sum_state, symbol_apply, symbolFun_inr, Finset.sum_sub_distrib, key, ← Finset.mul_sum]
  constructor
  · intro h
    exact ⟨fun j ↦ by rw [← sub_eq_zero, ← h1, h]; rfl, fun i j ↦ by rw [← sub_eq_zero, ← h2, h]; rfl⟩
  · rintro ⟨h3, h4⟩
    ext (j | ⟨i, j⟩)
    · rw [h1, h3, sub_self]; rfl
    · rw [h2, h4, sub_self]; rfl

/-! ### The energy current -/

/-- The flux of the energy in the direction `e_i`: `-√2 ∑ j, (C_ij - C_ji) E_j`, for a two-form `-2 ∑ j, G(e_i, e_j) G(∂ₜ, e_j)`, twice Poynting's vector. -/
def flux (w : State ι) (i : ι) : ℝ := -(√2 * ∑ j, (w (.inr (i, j)) - w (.inr (j, i))) * w (.inl j))

omit [FiniteDimensional ℝ F] in
theorem two_mul_inv_sqrt_two : 2 * (√2)⁻¹ = √2 := by
  have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  field_simp
  nlinarith

/-- **The energy current**: `E(w) = (‖w‖², flux)`. -/
theorem energyCurrent_eq (p : ℝ × F) (z w : State ι) : ((system b).energyCurrent p z w : ℝ × F) = (‖w‖ ^ 2, ∑ i, flux w i • b i) := by
  refine Eq.symm (((system b).eq_energyCurrent_iff p z w _).2 fun σ ↦ ?_)
  change (ℝ × F →L[ℝ] ℝ) at σ
  change σ _ = ⟪symbol b σ w, w⟫
  have h1 : ((‖w‖ ^ 2, ∑ i, flux w i • b i) : ℝ × F) = ‖w‖ ^ 2 • ((1 : ℝ), (0 : F)) + ∑ i, flux w i • ((0 : ℝ), b i) := by
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [h1, map_add, map_smul, map_sum, inner_symbol, real_inner_self_eq_norm_sq, smul_eq_mul, mul_comm, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 : ∑ j, ((w (.inr (i, j)) - w (.inr (j, i))) * w (.inl j) + w (.inl j) * (w (.inr (i, j)) - w (.inr (j, i)))) =
      2 * ∑ j, (w (.inr (i, j)) - w (.inr (j, i))) * w (.inl j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [map_smul, smul_eq_mul, flux, h2]
  linear_combination (σ (0, b i) * ∑ j, (w (.inr (i, j)) - w (.inr (j, i))) * w (.inl j)) * two_mul_inv_sqrt_two

/-- **The inequality of Cauchy–Schwarz for an antisymmetric form**: `∑ sᵢ fluxᵢ ≤ ‖w‖²` if `|s| ≤ 1`. -/
theorem sum_mul_flux_le (w : State ι) {s : ι → ℝ} (hs : ∑ i, s i ^ 2 ≤ 1) : ∑ i, s i * flux w i ≤ ‖w‖ ^ 2 := by
  set r : ℝ := (√2)⁻¹
  have hr : r ^ 2 = 1 / 2 := by simp [r]
  have hr2 : √2 = 2 * r := two_mul_inv_sqrt_two.symm
  have h1 : ‖w‖ ^ 2 = ∑ j, w (.inl j) ^ 2 + ∑ i, ∑ j, w (.inr (i, j)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]; simp
  -- the flux, against `C`
  have h2 : ∑ i, s i * flux w i = -(2 * r) * ∑ i, ∑ j, w (.inr (i, j)) * (s i * w (.inl j) - s j * w (.inl i)) := by
    have e1 : ∑ i, ∑ j, w (.inr (i, j)) * (s j * w (.inl i)) = ∑ i, ∑ j, w (.inr (j, i)) * (s i * w (.inl j)) := Finset.sum_comm
    have e2 : ∑ i, ∑ j, w (.inr (i, j)) * (s i * w (.inl j) - s j * w (.inl i)) =
        ∑ i, ∑ j, w (.inr (i, j)) * (s i * w (.inl j)) - ∑ i, ∑ j, w (.inr (i, j)) * (s j * w (.inl i)) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [e2, e1]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, flux, hr2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ i, ∑ j, (s i * w (.inl j) - s j * w (.inl i)) ^ 2 = 2 * (∑ i, s i ^ 2) * ∑ j, w (.inl j) ^ 2 - 2 * (∑ i, s i * w (.inl i)) ^ 2 := by
    have e1 : ∑ i, ∑ j, s j ^ 2 * w (.inl i) ^ 2 = ∑ i, ∑ j, s i ^ 2 * w (.inl j) ^ 2 := Finset.sum_comm
    have e2 : (∑ i, s i ^ 2) * ∑ j, w (.inl j) ^ 2 = ∑ i, ∑ j, s i ^ 2 * w (.inl j) ^ 2 := Finset.sum_mul_sum _ _ _ _
    have e3 : (∑ i, s i * w (.inl i)) ^ 2 = ∑ i, ∑ j, s i * w (.inl i) * (s j * w (.inl j)) := by rw [sq]; exact Finset.sum_mul_sum _ _ _ _
    have e4 : ∑ i, ∑ j, (s i * w (.inl j) - s j * w (.inl i)) ^ 2 = ∑ i, ∑ j, s i ^ 2 * w (.inl j) ^ 2 + ∑ i, ∑ j, s j ^ 2 * w (.inl i) ^ 2 -
        2 * ∑ i, ∑ j, s i * w (.inl i) * (s j * w (.inl j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e4, e1, mul_assoc, e2, e3]; ring
  have h4 : 0 ≤ ∑ i, ∑ j, (w (.inr (i, j)) + r * (s i * w (.inl j) - s j * w (.inl i))) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h5 : ∑ i, ∑ j, (w (.inr (i, j)) + r * (s i * w (.inl j) - s j * w (.inl i))) ^ 2 = ∑ i, ∑ j, w (.inr (i, j)) ^ 2 +
      2 * r * ∑ i, ∑ j, w (.inr (i, j)) * (s i * w (.inl j) - s j * w (.inl i)) + r ^ 2 * ∑ i, ∑ j, (s i * w (.inl j) - s j * w (.inl i)) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h5, h3, hr] at h4
  have h6 : 0 ≤ ∑ j, w (.inl j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h7 := mul_le_mul_of_nonneg_right hs h6
  rw [h1, h2]
  nlinarith [sq_nonneg (∑ i, s i * w (.inl i))]

/-- **The energy current is in the light cone.** -/
theorem energyCurrent_mem (p : ℝ × F) (z : State ι) {w : State ι} (hw : w ≠ 0) :
    (⟨p, (system b).energyCurrent p z w⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) ∈ (lightPair b).causal.carrier := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine (mem_lightPair b).2 ?_
  have h1 := energyCurrent_eq b p z w
  rw [h1]
  refine ⟨fun h ↦ (pow_pos h0 2).ne' (congrArg Prod.fst h), ?_⟩
  set X : EuclideanSpace ℝ ι := WithLp.toLp 2 (flux w)
  have h2 : toEuclid b (∑ i, flux w i • b i) = X := by
    ext i
    rw [toEuclid_apply]
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, X]
    classical simp [Finsupp.single_apply]
  show ‖toEuclid b (∑ i, flux w i • b i)‖ ≤ ‖w‖ ^ 2
  rw [h2]
  rcases eq_or_ne X 0 with hX | hX
  · rw [hX, norm_zero]; positivity
  have hX0 : 0 < ‖X‖ := norm_pos_iff.2 hX
  have hsq : ‖X‖ ^ 2 = ∑ i, flux w i ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [X]
  have h3 := sum_mul_flux_le w (s := fun i ↦ ‖X‖⁻¹ * flux w i) (by
    simp only [mul_pow, ← Finset.mul_sum, ← hsq]
    rw [← mul_pow, inv_mul_cancel₀ hX0.ne', one_pow])
  have h4 : ∑ i, ‖X‖⁻¹ * flux w i * flux w i = ‖X‖ := by
    simp only [mul_assoc, ← Finset.mul_sum, ← sq, ← hsq]
    field_simp
  rwa [h4] at h3

/-- **The light cones dominate the symmetric system of Maxwell**, in every dimension, at every solution. -/
theorem lightPair_dominates_system : (lightPair b).causality.DominatesEquation (system b).equation :=
  SymmetricSystem.dominatesEquation (lightPair_regular b) fun p z _ hw ↦ energyCurrent_mem b p z hw

end SymmetricHyperbolic.Maxwell
