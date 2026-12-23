import Lorentz.HyperbolicSystem.System
import Mathlib.Analysis.Matrix.Order

/-!
# Uniqueness for Maxwell-like systems coupled with transport equations

Programme target T-lor-hyperbolic-system-uniqueness (`programme/roadmap.toml`). **No label is marked.** An instance of
`HyperbolicSystem.System`, in the shape of the reduced system of the vacuum equations (target T-loc-vacuum-reduced-system): `Y`, `X i` are vector
fields on `V`, `H i j` a symmetric positive definite matrix of functions, `F j`, `G i j = -G j i` have values in a normed space `Z`, and

> `∂_Y F_j = ∑ i k, H i k ∂_{X i} G_kj + O(|v| + |F| + |G|)`, `∂_Y G_ij = ∂_{X i} F_j - ∂_{X j} F_i + O(|v| + |F| + |G|)`,
> `∂_Y v = O(|v| + |F| + |G|)`.

* **`exists_nhds_forall_eq_zero_maxwell`**, `eventuallyEq_zero_maxwell`: `Y`, `X i`, `H` C¹, `dφ(Y) > 0` and `dφ(X i) = 0` at `x₀`, and
  `v = 0`, `F = 0`, `G = 0` on `{φ = 0}`: all vanish near `x₀`, on both sides. No divergence equation is used.
* `maxwell_eventuallyEq`: two solutions of Maxwell's equations in `ℝ × ℝ^ι`, `Z = ℝ`, with a current, equal on `{t = t₀}`.

The energy is `∑ H^{jl} ⟨F_j, F_l⟩ + ½ ∑ H^{ik} H^{jl} ⟨G_ij, G_kl⟩`. The system is symmetric on all `(F, G)` once `G_kj` in the first equation is
replaced by its antisymmetric part.

## Hypothesis checklist (`exists_nhds_forall_eq_zero_maxwell`)

| Maxwell-like system | here |
|---|---|
| `Y`, `X i` a frame, `X i` tangent to `{φ = 0}` | ⚠ weakened: `dφ(X i) = 0` at `x₀` only; the `X i` need not be independent |
| `H` symmetric positive definite, C¹ | ⚠ weakened: positive definite at `x₀` |
| the signs of the two equations | ✓ carried; `(F, -G)` gives the system with both signs changed |

## SCOPE (disclosed)

* `X i` tangent to `{φ = 0}` at `x₀` is the only case stated. By hand, `dφ` timelike suffices, for the metric with
  inverse `-Y ⊗ Y + ∑ H i k X i ⊗ X k`; that is not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module WaveUniqueness
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

variable {ι : Type*} [Fintype ι] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-! ### The energy -/

open scoped MatrixOrder in
/-- A positive definite matrix is positive definite on vectors with values in `Z`. -/
theorem exists_factor {H : ι → ι → ℝ} (hs : ∀ i j, H i j = H j i) (hH : ∀ ξ : ι → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, H i j * ξ i * ξ j) :
    ∃ B : ι → ι → ℝ, (∀ i j, H i j = ∑ m, B m i * B m j) ∧
      ∀ f : ι → Z, (∀ m, ∑ j, B m j • f j = 0) → f = 0 := by
  classical
  have hP : (Matrix.of H).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ by simp [hs i j]) fun ξ ↦ ?_
    have e : star ξ ⬝ᵥ (Matrix.of H).mulVec ξ = ∑ i, ∑ j, H i j * ξ i * ξ j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_trivial, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
    by_cases h : ξ = 0
    · simp [h]
    · exact (hH ξ h).le
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hP.nonneg
  have e1 : ∀ i j, H i j = ∑ m, B m i * B m j := fun i j ↦ by
    have := congrFun (congrFun hB i) j
    simpa [Matrix.mul_apply, Matrix.star_apply] using this
  refine ⟨B, e1, fun f hf ↦ ?_⟩
  funext k
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) (f k)).2 fun l ↦ ?_
  by_contra hne
  have h1 := hH (fun j ↦ l (f j)) fun h ↦ hne (congrFun h k)
  have h2 : ∑ i, ∑ j, H i j * l (f i) * l (f j) = ∑ m, (l (∑ j, B m j • f j)) ^ 2 := by
    simp only [e1, map_sum, map_smul, smul_eq_mul, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2] at h1
  simp [hf] at h1

/-- The space of the fields `(F, G)`. -/
abbrev MaxwellSpace (ι Z : Type*) : Type _ := (ι → Z) × (ι → ι → Z)

/-- The component `F_j`. -/
def fst₁ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (j : ι) : MaxwellSpace ι Z →L[ℝ] Z :=
  ContinuousLinearMap.proj j ∘L ContinuousLinearMap.fst ℝ (ι → Z) (ι → ι → Z)

/-- The component `G_ij`. -/
def snd₂ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (i j : ι) : MaxwellSpace ι Z →L[ℝ] Z :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ Z) j) ∘L (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ι → Z) i) ∘L
    ContinuousLinearMap.snd ℝ (ι → Z) (ι → ι → Z)

omit [Fintype ι] in
@[simp] theorem fst₁_apply (j : ι) (w : MaxwellSpace ι Z) : fst₁ Z j w = w.1 j := rfl
omit [Fintype ι] in
@[simp] theorem snd₂_apply (i j : ι) (w : MaxwellSpace ι Z) : snd₂ Z i j w = w.2 i j := rfl

/-- **The energy** `∑ H^{jl} q(F_j, F'_l) + ½ ∑ H^{ik} H^{jl} q(G_ij, G'_kl)`. -/
def energy (q : Z →L[ℝ] Z →L[ℝ] ℝ) (H : ι → ι → ℝ) : MaxwellSpace ι Z →L[ℝ] MaxwellSpace ι Z →L[ℝ] ℝ :=
  ∑ j, ∑ l, H j l • q.bilinearComp (fst₁ Z j) (fst₁ Z l) +
    (1 / 2 : ℝ) • ∑ i, ∑ k, ∑ j, ∑ l, (H i k * H j l) • q.bilinearComp (snd₂ Z i j) (snd₂ Z k l)

theorem energy_apply (q : Z →L[ℝ] Z →L[ℝ] ℝ) (H : ι → ι → ℝ) (w w' : MaxwellSpace ι Z) :
    energy q H w w' = ∑ j, ∑ l, H j l * q (w.1 j) (w'.1 l) +
      1 / 2 * ∑ i, ∑ k, ∑ j, ∑ l, H i k * H j l * q (w.2 i j) (w'.2 k l) := by
  simp [energy, sum_apply]

theorem energy_symm {q : Z →L[ℝ] Z →L[ℝ] ℝ} (hq : ∀ a b, q a b = q b a) {H : ι → ι → ℝ} (hs : ∀ i j, H i j = H j i)
    (w w' : MaxwellSpace ι Z) : energy q H w w' = energy q H w' w := by
  rw [energy_apply, energy_apply]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hs, hq]
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hs k i, hs l j, hq]

/-- A quadratic form in vectors with values in `Z`, diagonalized. -/
theorem sum_factor (q : Z →L[ℝ] Z →L[ℝ] ℝ) {H B : ι → ι → ℝ} (hB : ∀ i j, H i j = ∑ m, B m i * B m j) (f g : ι → Z) :
    ∑ j, ∑ l, H j l * q (f j) (g l) = ∑ m, q (∑ j, B m j • f j) (∑ j, B m j • g j) := by
  simp only [hB, map_sum, map_smul, smul_apply, sum_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem energy_pos {q : Z →L[ℝ] Z →L[ℝ] ℝ} (hq0 : ∀ a ≠ 0, 0 < q a a) {H : ι → ι → ℝ} (hs : ∀ i j, H i j = H j i)
    (hH : ∀ ξ : ι → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, H i j * ξ i * ξ j) {w : MaxwellSpace ι Z} (hw : w ≠ 0) : 0 < energy q H w w := by
  obtain ⟨B, hB, hinj⟩ := exists_factor (Z := Z) hs hH
  have hq1 : ∀ a, 0 ≤ q a a := fun a ↦ by
    by_cases h : a = 0
    · simp [h]
    · exact (hq0 a h).le
  have hq2 : ∀ a, q a a = 0 → a = 0 := fun a h ↦ by
    by_contra h'
    exact (hq0 a h').ne' h
  let g : ι → ι → Z := fun n i ↦ ∑ j, B n j • w.2 i j
  have e2 : ∑ i, ∑ k, ∑ j, ∑ l, H i k * H j l * q (w.2 i j) (w.2 k l) =
      ∑ n, ∑ m, q (∑ i, B m i • g n i) (∑ i, B m i • g n i) := by
    have a1 : ∀ i k, ∑ j, ∑ l, H i k * H j l * q (w.2 i j) (w.2 k l) = ∑ n, H i k * q (g n i) (g n k) := fun i k ↦ by
      have a2 : ∑ j, ∑ l, H j l * q (w.2 i j) (w.2 k l) = ∑ n, q (g n i) (g n k) := sum_factor q hB (w.2 i) (w.2 k)
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [a2]
    have a3 : ∀ i, ∑ k, ∑ n, H i k * q (g n i) (g n k) = ∑ n, ∑ k, H i k * q (g n i) (g n k) := fun i ↦ Finset.sum_comm
    simp only [a1, a3]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ sum_factor q hB (g n) (g n)
  rw [energy_apply, sum_factor q hB, e2]
  have p1 : 0 ≤ ∑ m, q (∑ j, B m j • w.1 j) (∑ j, B m j • w.1 j) := Finset.sum_nonneg fun m _ ↦ hq1 _
  have p2 : 0 ≤ ∑ n, ∑ m, q (∑ i, B m i • g n i) (∑ i, B m i • g n i) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ hq1 _
  refine lt_of_le_of_ne (add_nonneg p1 (mul_nonneg (by norm_num) p2)) fun h ↦ hw ?_
  have z1 : ∑ m, q (∑ j, B m j • w.1 j) (∑ j, B m j • w.1 j) = 0 := by linarith
  have z2 : ∑ n, ∑ m, q (∑ i, B m i • g n i) (∑ i, B m i • g n i) = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hq1 _] at z1
  rw [Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ hq1 _] at z2
  refine Prod.ext (hinj _ fun m ↦ hq2 _ (z1 m (Finset.mem_univ m))) (funext fun i ↦ ?_)
  refine hinj _ fun n ↦ ?_
  have z3 := z2 n (Finset.mem_univ n)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hq1 _] at z3
  exact congrFun (hinj (g n) fun m ↦ hq2 _ (z3 m (Finset.mem_univ m))) i

/-! ### The coefficients -/

variable [FiniteDimensional ℝ Z]

/-- `(F, G) ↦ (-½ (G_k · - G_· k), 0)`. -/
def coeffF (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (k : ι) :
    MaxwellSpace ι Z →L[ℝ] MaxwellSpace ι Z :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (fun j ↦ (-(1 / 2) : ℝ) • (w.2 k j - w.2 j k), 0)
      map_add' := fun w w' ↦ by ext <;> simp; module
      map_smul' := fun c w ↦ by ext <;> simp; module }

open Classical in
/-- `(F, G) ↦ (0, -(δ_ia F_b - δ_ib F_a))`. -/
def coeffG (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (i : ι) :
    MaxwellSpace ι Z →L[ℝ] MaxwellSpace ι Z :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (0, fun a b ↦ (if i = b then w.1 a else 0) - (if i = a then w.1 b else 0))
      map_add' := fun w w' ↦ by
        ext a b
        · simp
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
          split_ifs <;> abel
      map_smul' := fun c w ↦ by
        ext a b
        · simp
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
          split_ifs <;> simp [smul_sub] }

/-- **The coefficient of `∂_{X i}`** in the Maxwell-like system. -/
def coeff (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (H : ι → ι → ℝ) (i : ι) :
    MaxwellSpace ι Z →L[ℝ] MaxwellSpace ι Z :=
  ∑ k, H i k • coeffF Z k + coeffG Z i

theorem coeff_fst (H : ι → ι → ℝ) (i j : ι) (w : MaxwellSpace ι Z) :
    (coeff Z H i w).1 j = ∑ k, H i k • (-(1 / 2) : ℝ) • (w.2 k j - w.2 j k) := by
  simp [coeff, coeffF, coeffG, sum_apply, Prod.fst_sum, Finset.sum_apply]

open Classical in
theorem coeff_snd (H : ι → ι → ℝ) (i a b : ι) (w : MaxwellSpace ι Z) :
    (coeff Z H i w).2 a b = (if i = b then w.1 a else 0) - (if i = a then w.1 b else 0) := by
  simp [coeff, coeffF, coeffG, sum_apply, Prod.snd_sum]

theorem energy_coeff {q : Z →L[ℝ] Z →L[ℝ] ℝ} {H : ι → ι → ℝ} (hs : ∀ i j, H i j = H j i) (i : ι)
    (w w' : MaxwellSpace ι Z) : energy q H (coeff Z H i w) w' =
      -(1 / 2) * ∑ k, ∑ j, ∑ l, H i k * H j l * (q (w.2 k l - w.2 l k) (w'.1 j) + q (w.1 j) (w'.2 k l - w'.2 l k)) := by
  classical
  have t1 : ∑ j, ∑ l, H j l * q ((coeff Z H i w).1 j) (w'.1 l) =
      -(1 / 2) * ∑ k, ∑ j, ∑ l, H i k * H j l * q (w.2 k l - w.2 l k) (w'.1 j) := by
    have a1 : ∀ j l, H j l * q ((coeff Z H i w).1 j) (w'.1 l) =
        ∑ k, -(1 / 2) * (H i k * H l j * q (w.2 k j - w.2 j k) (w'.1 l)) := fun j l ↦ by
      rw [coeff_fst, hs l j]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [a1]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have t2 : ∑ a, ∑ k, ∑ j, ∑ l, H a k * H j l * q ((coeff Z H i w).2 a j) (w'.2 k l) =
      -∑ k, ∑ j, ∑ l, H i k * H j l * q (w.1 j) (w'.2 k l - w'.2 l k) := by
    have a1 : ∀ a k j l, H a k * H j l * q ((coeff Z H i w).2 a j) (w'.2 k l) =
        (if i = j then H a k * H j l * q (w.1 a) (w'.2 k l) else 0) - (if i = a then H a k * H j l * q (w.1 j) (w'.2 k l) else 0) :=
      fun a k j l ↦ by
        rw [coeff_snd]
        split_ifs <;> simp [mul_sub]
    simp only [a1, Finset.sum_sub_distrib]
    have b1 : ∑ a, ∑ k, ∑ j, ∑ l, (if i = j then H a k * H j l * q (w.1 a) (w'.2 k l) else 0) =
        ∑ k, ∑ j, ∑ l, H i k * H j l * q (w.1 j) (w'.2 l k) := by
      calc _ = ∑ a, ∑ k, ∑ l, H a k * H i l * q (w.1 a) (w'.2 k l) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            simp
        _ = ∑ a, ∑ l, ∑ k, H a k * H i l * q (w.1 a) (w'.2 k l) := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have b2 : ∑ a, ∑ k, ∑ j, ∑ l, (if i = a then H a k * H j l * q (w.1 j) (w'.2 k l) else 0) =
        ∑ k, ∑ j, ∑ l, H i k * H j l * q (w.1 j) (w'.2 k l) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      simp
    rw [b1, b2]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [energy_apply, t1, t2]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-! ### Uniqueness -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  {H : V → ι → ι → ℝ} {X : ι → V → V} {Y : V → V} {φ : V → ℝ} {x₀ : V}

/-- **Uniqueness for a Maxwell-like system coupled with transport equations.** `Y`, `X i` are C¹ vector fields with `dφ(Y) > 0` and
`dφ(X i) = 0` at `x₀`; `H` is C¹ and symmetric near `x₀`, positive definite at `x₀`; `G i j = -G j i`. If, on `O`,
`|∂_Y v|`, `|∂_Y F_j - ∑ i k, H i k ∂_{X i} G_kj|` and `|∂_Y G_ij - (∂_{X i} F_j - ∂_{X j} F_i)|` are bounded by `C (|v| + |F| + |G|)`, and `v`, `F`, `G`
vanish on `O ∩ {φ = 0}`, then they vanish on a neighbourhood `N` of `x₀`, the same for all `(v, F, G)` and `C` with these properties on `O`, on both
sides of `{φ = 0}`. -/
theorem exists_nhds_forall_eq_zero_maxwell (hY : ContDiffAt ℝ 1 Y x₀) (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀)
    (hH : ContDiffAt ℝ 1 H x₀) (hs : ∀ᶠ x in 𝓝 x₀, ∀ i j, H x i j = H x j i)
    (hHpos : ∀ ξ : ι → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, H x₀ i j * ξ i * ξ j) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (hYpos : 0 < fderiv ℝ φ x₀ (Y x₀)) (hXtan : ∀ i, fderiv ℝ φ x₀ (X i x₀) = 0) {O : Set V} (hO : O ∈ 𝓝 x₀) :
    ∃ N ∈ 𝓝 x₀, ∀ (v : V → W₁) (F : V → ι → Z) (G : V → ι → ι → Z) (C : ℝ),
      (∀ x ∈ O, ContDiffAt ℝ 1 v x) → (∀ x ∈ O, ContDiffAt ℝ 1 F x) → (∀ x ∈ O, ContDiffAt ℝ 1 G x) →
      (∀ x ∈ O, ∀ i j, G x i j = -G x j i) →
      (∀ x ∈ O, ‖fderiv ℝ v x (Y x)‖ ≤ C * (‖v x‖ + ‖F x‖ + ‖G x‖)) →
      (∀ x ∈ O, ∀ j, ‖fderiv ℝ F x (Y x) j - ∑ i, ∑ k, H x i k • fderiv ℝ G x (X i x) k j‖ ≤ C * (‖v x‖ + ‖F x‖ + ‖G x‖)) →
      (∀ x ∈ O, ∀ i j, ‖fderiv ℝ G x (Y x) i j - (fderiv ℝ F x (X i x) j - fderiv ℝ F x (X j x) i)‖ ≤
        C * (‖v x‖ + ‖F x‖ + ‖G x‖)) →
      (∀ x ∈ O, φ x = 0 → v x = 0 ∧ F x = 0 ∧ G x = 0) → ∀ x ∈ N, v x = 0 ∧ F x = 0 ∧ G x = 0 := by
  classical
  obtain ⟨q, hq, hq0⟩ := exists_symm_posDef Z
  let h : V → MaxwellSpace ι Z →L[ℝ] MaxwellSpace ι Z →L[ℝ] ℝ := fun x ↦ energy q (H x)
  let S : Option ι → V → MaxwellSpace ι Z →L[ℝ] MaxwellSpace ι Z := fun o x ↦
    o.elim (ContinuousLinearMap.id ℝ _) fun i ↦ coeff Z (H x) i
  let X' : Option ι → V → V := fun o ↦ o.elim Y X
  have hHij : ∀ i j, ContDiffAt ℝ 1 (fun x ↦ H x i j) x₀ := fun i j ↦ contDiffAt_pi.1 (contDiffAt_pi.1 hH i) j
  have hh : ContDiffAt ℝ 1 h x₀ := by
    refine ContDiffAt.add (ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun l _ ↦ (hHij j l).smul contDiffAt_const)
      (ContDiffAt.const_smul (1 / 2 : ℝ) (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun l _ ↦
        ((hHij i k).mul (hHij j l)).smul contDiffAt_const))
  have hS : ∀ o, ContDiffAt ℝ 1 (S o) x₀ := fun o ↦ by
    cases o with
    | none => exact contDiffAt_const
    | some i => exact (ContDiffAt.sum fun k _ ↦ (hHij i k).smul contDiffAt_const).add contDiffAt_const
  have hX' : ∀ o, ContDiffAt ℝ 1 (X' o) x₀ := fun o ↦ by
    cases o with
    | none => exact hY
    | some i => exact hX i
  have hsymm : ∀ᶠ x in 𝓝 x₀, ∀ (p : V →L[ℝ] ℝ) (w w' : MaxwellSpace ι Z),
      ∑ o, p (X' o x) * h x (S o x w) w' = ∑ o, p (X' o x) * h x (S o x w') w := by
    filter_upwards [hs] with x hx p w w'
    refine Finset.sum_congr rfl fun o _ ↦ congrArg _ ?_
    cases o with
    | none => exact energy_symm hq hx w w'
    | some i =>
      change energy q (H x) (coeff Z (H x) i w) w' = energy q (H x) (coeff Z (H x) i w') w
      rw [energy_coeff hx, energy_coeff hx]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hq (w.1 j), hq (w'.1 j), add_comm]
  have hpos : ∀ w ≠ 0, 0 < ∑ o, fderiv ℝ φ x₀ (X' o x₀) * h x₀ (S o x₀ w) w := fun w hw ↦ by
    rw [Fintype.sum_option]
    have : ∀ i, fderiv ℝ φ x₀ (X' (some i) x₀) = 0 := hXtan
    simp only [this, zero_mul, Finset.sum_const_zero, add_zero]
    exact mul_pos hYpos (energy_pos hq0 hs.self_of_nhds hHpos hw)
  obtain ⟨N, hN, key⟩ := exists_nhds_forall_eq_zero_transport (W₁ := W₁) hY hYpos hX' hh.continuousAt
    (fun o ↦ hh.clm_comp (hS o)) hsymm hφ h0 hpos (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hO))
  refine ⟨N, hN, fun v F G C hv hF hG hanti e₁ e₂ e₃ hd x hx ↦ ?_⟩
  have hsub : ∀ x ∈ interior O, x ∈ O := fun x hx ↦ interior_subset hx
  have hn : ∀ x, ‖v x‖ + ‖F x‖ + ‖G x‖ ≤ 2 * (‖v x‖ + ‖(F x, G x)‖) := fun x ↦ by
    have h1 : ‖F x‖ ≤ ‖(F x, G x)‖ := norm_fst_le (F x, G x)
    have h2 : ‖G x‖ ≤ ‖(F x, G x)‖ := norm_snd_le (F x, G x)
    have h3 := norm_nonneg (v x)
    linarith
  have hC : ∀ x, C * (‖v x‖ + ‖F x‖ + ‖G x‖) ≤ |C| * 2 * (‖v x‖ + ‖(F x, G x)‖) := fun x ↦ by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self C) (hn x) (by positivity) (abs_nonneg C)
  have := key v (fun x ↦ (F x, G x)) (|C| * 2) (fun x hx ↦ hv x (hsub x hx))
    (fun x hx ↦ (hF x (hsub x hx)).prodMk (hG x (hsub x hx))) (fun x hx ↦ (e₁ x (hsub x hx)).trans (hC x)) (fun x hx ↦ ?_)
    (fun x hx h ↦ ⟨(hd x (hsub x hx) h).1, Prod.mk_eq_zero.2 (hd x (hsub x hx) h).2⟩) x hx
  · exact ⟨this.1, Prod.mk_eq_zero.1 this.2⟩
  -- the system in components
  have hxO := hsub x hx
  have d1 := (hF x hxO).differentiableAt one_ne_zero
  have d2 := (hG x hxO).differentiableAt one_ne_zero
  have e : fderiv ℝ (fun x ↦ (F x, G x)) x = (fderiv ℝ F x).prod (fderiv ℝ G x) := (d1.hasFDerivAt.prodMk d2.hasFDerivAt).fderiv
  have hanti' : ∀ u i j, fderiv ℝ G x u i j = -fderiv ℝ G x u j i := fun u i j ↦ by
    have a1 : ∀ i j, HasFDerivAt (fun y ↦ G y i j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ Z) j) ∘L (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ι → Z) i) ∘L
          fderiv ℝ G x) x := fun i j ↦
      hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 d2.hasFDerivAt i) j
    have a2 := (a1 i j).unique ((a1 j i).neg.congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_interior.mem_nhds hx) fun y hy ↦ hanti y (hsub y hy) i j))
    exact congrArg (fun L : V →L[ℝ] Z ↦ L u) a2
  have hC0 : 0 ≤ |C| * 2 * (‖v x‖ + ‖(F x, G x)‖) := by positivity
  rw [Fintype.sum_option]
  change ‖fderiv ℝ (fun x ↦ (F x, G x)) x (Y x) + ∑ i, coeff Z (H x) i (fderiv ℝ (fun x ↦ (F x, G x)) x (X i x))‖ ≤ _
  rw [e]
  refine max_le ((pi_norm_le_iff_of_nonneg hC0).2 fun j ↦ ?_) ((pi_norm_le_iff_of_nonneg hC0).2 fun a ↦
    (pi_norm_le_iff_of_nonneg hC0).2 fun b ↦ ?_)
  · refine (le_of_eq ?_).trans ((e₂ x hxO j).trans (hC x))
    congr 1
    simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, coeff_fst, ContinuousLinearMap.prod_apply]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hanti' _ j k]
    module
  · refine (le_of_eq ?_).trans ((e₃ x hxO a b).trans (hC x))
    congr 1
    simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, coeff_snd, ContinuousLinearMap.prod_apply,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel

/-- **Uniqueness for a Maxwell-like system coupled with transport equations**, for one `(v, F, G)`, with hypotheses near `x₀`. -/
theorem eventuallyEq_zero_maxwell {v : V → W₁} {F : V → ι → Z} {G : V → ι → ι → Z} {C : ℝ} (hY : ContDiffAt ℝ 1 Y x₀)
    (hX : ∀ i, ContDiffAt ℝ 1 (X i) x₀) (hH : ContDiffAt ℝ 1 H x₀) (hs : ∀ᶠ x in 𝓝 x₀, ∀ i j, H x i j = H x j i)
    (hHpos : ∀ ξ : ι → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, H x₀ i j * ξ i * ξ j) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (hYpos : 0 < fderiv ℝ φ x₀ (Y x₀)) (hXtan : ∀ i, fderiv ℝ φ x₀ (X i x₀) = 0)
    (hv : ContDiffAt ℝ 1 v x₀) (hF : ContDiffAt ℝ 1 F x₀) (hG : ContDiffAt ℝ 1 G x₀)
    (hanti : ∀ᶠ x in 𝓝 x₀, ∀ i j, G x i j = -G x j i)
    (e₁ : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ v x (Y x)‖ ≤ C * (‖v x‖ + ‖F x‖ + ‖G x‖))
    (e₂ : ∀ᶠ x in 𝓝 x₀, ∀ j,
      ‖fderiv ℝ F x (Y x) j - ∑ i, ∑ k, H x i k • fderiv ℝ G x (X i x) k j‖ ≤ C * (‖v x‖ + ‖F x‖ + ‖G x‖))
    (e₃ : ∀ᶠ x in 𝓝 x₀, ∀ i j, ‖fderiv ℝ G x (Y x) i j - (fderiv ℝ F x (X i x) j - fderiv ℝ F x (X j x) i)‖ ≤
        C * (‖v x‖ + ‖F x‖ + ‖G x‖))
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → v x = 0 ∧ F x = 0 ∧ G x = 0) :
    v =ᶠ[𝓝 x₀] 0 ∧ F =ᶠ[𝓝 x₀] 0 ∧ G =ᶠ[𝓝 x₀] 0 := by
  obtain ⟨N, hN, key⟩ := exists_nhds_forall_eq_zero_maxwell (W₁ := W₁) (Z := Z) hY hX hH hs hHpos hφ h0 hYpos hXtan
    ((hv.eventually (by simp)).and ((hF.eventually (by simp)).and ((hG.eventually (by simp)).and
      (hanti.and (e₁.and (e₂.and (e₃.and hdata)))))))
  have := key v F G C (fun x hx ↦ hx.1) (fun x hx ↦ hx.2.1) (fun x hx ↦ hx.2.2.1) (fun x hx ↦ hx.2.2.2.1)
    (fun x hx ↦ hx.2.2.2.2.1) (fun x hx ↦ hx.2.2.2.2.2.1) (fun x hx ↦ hx.2.2.2.2.2.2.1) fun x hx ↦ hx.2.2.2.2.2.2.2
  exact ⟨eventually_of_mem hN fun x hx ↦ (this x hx).1, eventually_of_mem hN fun x hx ↦ (this x hx).2.1,
    eventually_of_mem hN fun x hx ↦ (this x hx).2.2⟩

/-- **Maxwell's equations in `ℝ × ℝ^ι`**, with a current `J`: `∂_t E_j = ∑ i, ∂_i B_ij + J_j` and `∂_t B_ij = ∂_i E_j - ∂_j E_i`, `B i j = -B j i`. Two C¹
solutions near `x₀` that are equal on the slice of `x₀` are equal near `x₀`. The divergence equations are not used. -/
theorem maxwell_eventuallyEq [DecidableEq ι] {E₁ E₂ : ℝ × (ι → ℝ) → ι → ℝ} {B₁ B₂ : ℝ × (ι → ℝ) → ι → ι → ℝ}
    {J : ℝ × (ι → ℝ) → ι → ℝ} {x₀ : ℝ × (ι → ℝ)}
    (hE₁ : ContDiffAt ℝ 1 E₁ x₀) (hE₂ : ContDiffAt ℝ 1 E₂ x₀) (hB₁ : ContDiffAt ℝ 1 B₁ x₀) (hB₂ : ContDiffAt ℝ 1 B₂ x₀)
    (ha₁ : ∀ᶠ x in 𝓝 x₀, ∀ i j, B₁ x i j = -B₁ x j i) (ha₂ : ∀ᶠ x in 𝓝 x₀, ∀ i j, B₂ x i j = -B₂ x j i)
    (e₁ : ∀ᶠ x in 𝓝 x₀, ∀ j, fderiv ℝ E₁ x (1, 0) j = ∑ i, fderiv ℝ B₁ x (0, Pi.single i 1) i j + J x j)
    (e₂ : ∀ᶠ x in 𝓝 x₀, ∀ j, fderiv ℝ E₂ x (1, 0) j = ∑ i, fderiv ℝ B₂ x (0, Pi.single i 1) i j + J x j)
    (b₁ : ∀ᶠ x in 𝓝 x₀, ∀ i j,
      fderiv ℝ B₁ x (1, 0) i j = fderiv ℝ E₁ x (0, Pi.single i 1) j - fderiv ℝ E₁ x (0, Pi.single j 1) i)
    (b₂ : ∀ᶠ x in 𝓝 x₀, ∀ i j,
      fderiv ℝ B₂ x (1, 0) i j = fderiv ℝ E₂ x (0, Pi.single i 1) j - fderiv ℝ E₂ x (0, Pi.single j 1) i)
    (hdata : ∀ᶠ x in 𝓝 x₀, x.1 = x₀.1 → E₁ x = E₂ x ∧ B₁ x = B₂ x) : E₁ =ᶠ[𝓝 x₀] E₂ ∧ B₁ =ᶠ[𝓝 x₀] B₂ := by
  have hd : fderiv ℝ (fun x : ℝ × (ι → ℝ) ↦ x.1 - x₀.1) x₀ = ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) :=
    (hasFDerivAt_fst.sub_const x₀.1).fderiv
  have dE : ∀ᶠ x in 𝓝 x₀, fderiv ℝ (fun x ↦ E₁ x - E₂ x) x = fderiv ℝ E₁ x - fderiv ℝ E₂ x := by
    filter_upwards [hE₁.eventually (by simp), hE₂.eventually (by simp)] with x a b using
      fderiv_fun_sub (a.differentiableAt one_ne_zero) (b.differentiableAt one_ne_zero)
  have dB : ∀ᶠ x in 𝓝 x₀, fderiv ℝ (fun x ↦ B₁ x - B₂ x) x = fderiv ℝ B₁ x - fderiv ℝ B₂ x := by
    filter_upwards [hB₁.eventually (by simp), hB₂.eventually (by simp)] with x a b using
      fderiv_fun_sub (a.differentiableAt one_ne_zero) (b.differentiableAt one_ne_zero)
  have key := eventuallyEq_zero_maxwell (W₁ := ℝ) (Z := ℝ) (v := fun _ ↦ 0) (F := fun x ↦ E₁ x - E₂ x) (G := fun x ↦ B₁ x - B₂ x)
    (C := 0) (H := fun _ i j ↦ if i = j then 1 else 0) (X := fun i _ ↦ (0, Pi.single i 1)) (Y := fun _ ↦ (1, 0))
    (φ := fun x ↦ x.1 - x₀.1) (x₀ := x₀) contDiffAt_const (fun _ ↦ contDiffAt_const) contDiffAt_const
    (Eventually.of_forall fun x i j ↦ by simp [eq_comm]) (fun ξ hξ ↦ ?_) (by fun_prop) (sub_self _) (by simp [hd]) (by simp [hd])
    contDiffAt_const (hE₁.sub hE₂) (hB₁.sub hB₂) ?_ (by simp) ?_ ?_ ?_
  · exact ⟨key.2.1.mono fun x hx ↦ sub_eq_zero.1 hx, key.2.2.mono fun x hx ↦ sub_eq_zero.1 hx⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  · filter_upwards [ha₁, ha₂] with x a b i j
    simp only [Pi.sub_apply, a i j, b i j]
    ring
  · filter_upwards [e₁, e₂, dE, dB] with x a b c d j
    simp only [c, d, sub_apply, Pi.sub_apply, a j, b j, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_sub_distrib]
    simp
  · filter_upwards [b₁, b₂, dE, dB] with x a b c d i j
    simp only [c, d, sub_apply, Pi.sub_apply, a i j, b i j]
    rw [zero_mul, norm_le_zero_iff]
    ring
  · filter_upwards [hdata] with x hx h
    have := hx (sub_eq_zero.1 h)
    exact ⟨rfl, sub_eq_zero.2 this.1, sub_eq_zero.2 this.2⟩

end SymmetricHyperbolic
