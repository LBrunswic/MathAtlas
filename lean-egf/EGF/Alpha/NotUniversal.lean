import EGF.Alpha.Liouville
import EGF.Alpha.Kozlov
import EGF.DefEGF
import Mathlib.Topology.Instances.ENat
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Weights bounded below do not give universality: a tower of five λ-preserving homeomorphisms

`theo:universality_true` — `main.tex:775` (statement `main.tex:775–776`). Not marked: the label is
marked in `EGF/Universality.lean` (`EGF.main_universality`); this file bounds what its conclusion
can be derived from, see SCOPE.

> Assume that $\ForwardPolicyStar$ is ergodic on $(\Statespace,\lambda)$ with summable
> $L^2$-mixing coefficients, then for any probability distributions $\Finit,\Fterm \ll \lambda$ with density in
> $L^2(\lambda)$ and any $\varepsilon>0$, there exists $\foutstar\in L^2(\lambda)$ such that the
> generative flow $(\ForwardPolicyStar,\foutstar)$ from $\Finit$ to $\Fterm$ is such that
> $\delta\Finit(\Statespace)+\delta\Fterm(\Statespace)<\varepsilon$. (`main.tex:775–776`)

v2 (l.904 at `dd23fb9`, C-29) assumes « a finite invariant measure $\widehat\lambda$ equivalent to
$\lambda$ for which it is ergodic ». Moves preserving `λ`, a group ergodic for `λ` and weights
`αᵢ(s) ≥ a > 0` make the policy ergodic for `λ`; they do not give this `λ̂`, nor universality.

**The example** (`q ∈ (1/3, 1)`, `ρ = (1 − q)/(2q) < 1`). `𝒮 = Fin 3 × ℕ∞ × ℤ₂`: levels `n ≤ ∞` in
three thirds, each a copy of `ℤ₂`; `λ` has mass `2^{−n−1}/3` on a third of level `n`, `0` at `∞`.
`Φⱼ` (`j = 0, 1, 2`) is an involution exchanging the third `j` of level `n` with the two other
thirds of level `n + 1`, by `(k, y) ↦ k + 2y`, and fixing the thirds `≠ j` of level `0`; `Ψ^{±1}` is
`x ↦ x ± 1` in each third. In the third `i`, the weight is `q` on `Φᵢ` (one level up) and `(1 − q)/4` on each of the
four others. The policy goes up with probability `q` and down with probability `(1 − q)/2 < q`:
`g = ρⁿ` is superharmonic.

## What is proved (no `sorry`)

| | |
|---|---|
| **`weights_bounded_below_not_universal`** | every `q ∈ (1/3, 1)`: `𝒮` compact metrizable, `λ` a probability charging the open sets, the five `λ`-preserving homeomorphisms stable under inverse, their group ergodic for `λ`, continuous weights `q` and `(1 − q)/4`; the policy ergodic for `λ`; every flow with the policy is an EGF of record (`IsEGFErgodic`); `g` continuous, superharmonic, not a.e. constant; the policy and the family `{π} × L²₊(λ)` are not universal; for every `N` a pair with bounded densities and errors `≥ 2(1 − ρᴺ)` for every finite `F_out`; no finite invariant `ν ≪ λ`, `ν ≠ 0`; an equivalent σ-finite one; constant positive weights: universal |
| `weights_half_eighth_not_universal` | the planned numbers, `q = 1/2`: weights `1/2` and `1/8`, `g = 2^{−n}` |
| `UniversalityOfWeightsBoundedBelow`, **`not_universalityOfWeightsBoundedBelow`** | the positive form (`𝒮` compact metrizable, `λ` a probability charging the open sets, finitely many `λ`-preserving homeomorphisms stable under inverse, their group ergodic for `λ`, continuous weights `≥ a`), false for every `a < 1/6` |
| `Tower.*` | the construction, the superharmonic `g`, the failure of universality and the invariant measures for any probability space `(X, μ)`, `R : X ≃ᵐ X` ergodic for `μ` and `D : Fin 2 × X ≃ᵐ X` with `D(0,·)₊μ + D(1,·)₊μ = 2μ`, in place of `(ℤ₂, Haar)`, `x ↦ 1 + x`, `k + 2y`; for the continuity of the moves, `D`, `R` homeomorphisms; for `λ` charging the open sets, `μ` charging them |
| `Tower.two_mul_le_errors` | `q ∈ (1/3, 1)`: probabilities `F_init` carried by the levels `≥ N`, `F_term` by the level `0`, any finite `F_out`: errors `≥ 2(1 − ρᴺ)` |

## Hypothesis checklist

| hypothesis of the positive results | in the example (`1/3 < q < 1`) |
|---|---|
| `λ` finite | ✓ a probability, charging every non-empty open set |
| moves preserving `λ`, stable under inverse, group ergodic for `λ` (`IsEGFErgodic`) | ✓ |
| weights measurable, `> 0`, sum `1`; policy ergodic for `λ` | ✓ continuous, `≥ (1 − q)/4 > 0` |
| `λπ = λ`, or a finite invariant `λ̂ ≪ λ`, `λ̂ ≠ 0` (Theorem B.1 of v2; `IsEGFPolicy.isUniversalPolicy_of_invariant`) | ✗ **this one fails**: `λ` is preserved by each move, not by the policy; the invariant `h λ` found, `h = (4q/(1 − q))ⁿ`, is infinite |
| two moves `T, T⁻¹`, `T` ergodic (`isUniversalPolicy_of_stepMoves`) | ✗ five moves |
| `αᵢ` within `δᵢ` of constants `wᵢ` of sum `1`, `ρ + ∑ᵢδᵢ < 1`, `ρ` a norm gap of the weights `w` (`IsEGFPolicy.nearConst_universal`) | ✗ for every such `w`, `δ`, `ρ` (contrapositive) |
| edge-symmetric conductances `0 < a ≤ cᵢ ≤ A`, a norm gap of the uniform weights (`mixing_universal_condKernel`) | ✗ no bound `A`: the weights are of this form with `cᵢ = h αᵢ`, `h` as above unbounded (by hand, not proved here) |
| bounded superharmonic functions constant (`universal_iff_superharmonic_const`, necessary) | ✗ `g = ρⁿ` |

## SCOPE (disclosed)

The label is not marked. No statement of the paper or of v2 is refuted: in v2 an ergodic policy, no
measure named, is one ergodic for a finite invariant measure equivalent to `λ` (l.240). Read with
« ergodic for `λ` », v2 l.292 would be false. `𝒮` is compact, metrizable and totally disconnected:
it is not a manifold, the `Φⱼ` are homeomorphisms and not diffeomorphisms.
For diffeomorphisms of a connected manifold, in particular affine moves of `𝕋ᵈ` or rotations of
`𝕊ᵈ` with three moves or more, whether continuous weights bounded below suffice stays open here.
Measurable ones do not suffice for the minimal four moves of `𝕋²` at translations with a common
fixed point, for every floor `< 1/11` (`EGF.torus_weights_bounded_below_not_universal`,
`EGF/Alpha/TorusSink.lean`). The value `1/6` is the supremum of the lower bounds `(1 − q)/4` this
example reaches; nothing is claimed
for `1/6 ≤ a`, nor for this policy when `q ≤ 1/3`. The errors are bounded below for every
finite outflow, `≪ λ` or not; those of `IsUniversalPolicy` have bounded densities.

Deviations from the plan: `ℤ₂` replaces the circle and `Ψ` is ergodic on each third rather than on
each level (the `Φⱼ` link the thirds), and the level `∞` is added; in return the moves and the
weights are continuous and `𝒮` is compact, where the plan had piecewise moves and measurable
weights.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-alpha-not-universal` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ## The levels -/

namespace Tower

/-- The two indices of `Fin 3` other than `j`: `j + 1` for `k = 0`, `j + 2` for `k = 1`. -/
def other (j : Fin 3) (k : Fin 2) : Fin 3 := if k = 0 then j + 1 else j + 2

/-- The inverse of `other j` on `{i | i ≠ j}`. -/
def side (j i : Fin 3) : Fin 2 := if i = j + 1 then 0 else 1

theorem other_ne (j : Fin 3) (k : Fin 2) : other j k ≠ j := by revert j k; decide

theorem side_other (j : Fin 3) (k : Fin 2) : side j (other j k) = k := by revert j k; decide

theorem other_side {j i : Fin 3} (h : i ≠ j) : other j (side j i) = i := by revert j i; decide

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

/-- A sum over the thirds, split into `j` and the two others. -/
theorem sum_fin3 {M : Type*} [AddCommMonoid M] (j : Fin 3) (f : Fin 3 → M) :
    ∑ i, f i = f j + (f (other j 0) + f (other j 1)) := by
  rw [Fin.sum_univ_three]
  rcases fin3_cases j with rfl | rfl | rfl
  · exact add_assoc _ _ _
  · change _ = f 1 + (f 2 + f 0)
    rw [← add_assoc, add_comm _ (f 0), ← add_assoc]
  · change _ = f 2 + (f 0 + f 1)
    rw [add_comm (f 2)]

section Moves

variable {X : Type*}

/-- The move `Φⱼ` on `Fin 3 × ℕ∞ × X`, `D : Fin 2 × X ≃ X`: the third `j` of level `n` is sent onto
the two other thirds of level `n + 1` by `D⁻¹`; the thirds `i ≠ j` of level `n + 1` are sent back
by `D`; the thirds `i ≠ j` of level `0` are fixed. The level `∞` is mapped to itself. -/
def upDown (D : Fin 2 × X ≃ X) (j : Fin 3) (s : Fin 3 × ℕ∞ × X) : Fin 3 × ℕ∞ × X :=
  if s.1 = j then (other j (D.symm s.2.2).1, s.2.1 + 1, (D.symm s.2.2).2)
  else if s.2.1 = 0 then s
  else (j, s.2.1 - 1, D (side j s.1, s.2.2))

variable (D : Fin 2 × X ≃ X)

/-- `(n + 1) − 1 = n` in `ℕ∞`, `n = ∞` included. -/
theorem level_add_sub (n : ℕ∞) : n + 1 - 1 = n := by
  induction n with
  | top => rfl
  | coe n => norm_cast

theorem upDown_same (j : Fin 3) (n : ℕ∞) (x : X) :
    upDown D j (j, n, x) = (other j (D.symm x).1, n + 1, (D.symm x).2) := if_pos rfl

theorem upDown_zero {j i : Fin 3} (h : i ≠ j) (x : X) :
    upDown D j (i, 0, x) = (i, 0, x) := by simp [upDown, h]

theorem upDown_succ {j i : Fin 3} (h : i ≠ j) (n : ℕ∞) (x : X) :
    upDown D j (i, n + 1, x) = (j, n, D (side j i, x)) := by
  simp [upDown, h, level_add_sub]

/-- Every level is `0` or a successor (`∞ = ∞ + 1`). -/
theorem level_cases (n : ℕ∞) : n = 0 ∨ ∃ m, n = m + 1 := by
  rcases eq_or_ne n 0 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨n - 1, (tsub_add_cancel_of_le (Order.one_le_iff_ne_zero.2 h)).symm⟩

/-- `Φⱼ` is an involution. -/
theorem upDown_involutive (j : Fin 3) : Function.Involutive (upDown D j) := by
  rintro ⟨i, n, x⟩
  rcases eq_or_ne i j with rfl | h
  · rw [upDown_same, upDown_succ D (other_ne _ _), side_other]
    simp
  · rcases level_cases n with rfl | ⟨m, rfl⟩
    · rw [upDown_zero D h, upDown_zero D h]
    · rw [upDown_succ D h, upDown_same]
      simp [other_side h]

/-- The function `cⁿ` of the level, with value `0` at the level `∞`. -/
noncomputable def lev (c : ℝ) (n : ℕ∞) : ℝ := ENat.recTopCoe 0 (fun m => c ^ m) n

@[simp] theorem lev_top (c : ℝ) : lev c ⊤ = 0 := rfl

@[simp] theorem lev_coe (c : ℝ) (n : ℕ) : lev c n = c ^ n := rfl

theorem lev_zero (c : ℝ) : lev c 0 = 1 := by simpa using lev_coe c 0

theorem lev_succ (c : ℝ) (n : ℕ∞) : lev c (n + 1) = c * lev c n := by
  induction n with
  | top => simp
  | coe n => rw [← Nat.cast_one, ← Nat.cast_add, lev_coe, lev_coe, pow_succ, mul_comm]

theorem lev_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ∞) : 0 ≤ lev c n := by
  induction n with
  | top => simp
  | coe n => simpa using pow_nonneg hc n

theorem lev_le_one {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ∞) : lev c n ≤ 1 := by
  induction n with
  | top => simp
  | coe n => simpa using pow_le_one₀ hc hc1

theorem lev_le_of_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) {N : ℕ} {n : ℕ∞} (h : (N : ℕ∞) ≤ n) :
    lev c n ≤ c ^ N := by
  induction n with
  | top => simpa using pow_nonneg hc N
  | coe n => simpa using pow_le_pow_of_le_one hc hc1 (by exact_mod_cast h)

/-- `n ↦ cⁿ` is continuous on `ℕ∞` for `0 ≤ c < 1`. -/
theorem continuous_lev {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) : Continuous (lev c) := by
  rw [continuous_iff_continuousAt]
  intro n
  induction n with
  | top =>
    rw [ContinuousAt, lev_top, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
    filter_upwards [lt_mem_nhds (ENat.coe_lt_top N)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lev_nonneg hc n)]
    exact (lev_le_of_le hc hc1.le hn.le).trans_lt hN
  | coe n => rw [ContinuousAt, ENat.nhds_natCast]; exact tendsto_pure_nhds _ _

end Moves

/-! ## The measure -/

section Measure

variable {X : Type*} [MeasurableSpace X]

/-- The mass `2^{−n−1}/3` of one third of the level `n`. -/
noncomputable def mass (n : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (n + 1) * 3⁻¹

theorem mass_ne_zero (n : ℕ) : mass n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by simp)) (by simp)

theorem mass_succ (n : ℕ) : mass (n + 1) * 2 = mass n := by
  rw [mass, mass, pow_succ (2⁻¹ : ℝ≥0∞) (n + 1)]
  calc (2⁻¹ : ℝ≥0∞) ^ (n + 1) * 2⁻¹ * 3⁻¹ * 2 = 2⁻¹ ^ (n + 1) * 3⁻¹ * (2⁻¹ * 2) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-- The embedding of `X` as the third `i` of the level `n`. -/
def cell (i : Fin 3) (n : ℕ) (x : X) : Fin 3 × ℕ∞ × X := (i, (n : ℕ∞), x)

theorem measurableEmbedding_cell (i : Fin 3) (n : ℕ) :
    MeasurableEmbedding (cell i n : X → Fin 3 × ℕ∞ × X) :=
  (measurableEmbedding_prodMk_left i).comp (measurableEmbedding_prodMk_left (n : ℕ∞))

/-- **The measure `λ` of the tower**: `μ` on each third of each finite level, with mass
`2^{−n−1}/3`; the level `∞` is null. -/
noncomputable def lam (μ : Measure X) : Measure (Fin 3 × ℕ∞ × X) :=
  Measure.sum fun c : Fin 3 × ℕ => mass c.2 • μ.map (cell c.1 c.2)

theorem lam_apply (μ : Measure X) {A : Set (Fin 3 × ℕ∞ × X)} (hA : MeasurableSet A) :
    lam μ A = ∑ i, ∑' n, mass n * μ (cell i n ⁻¹' A) := by
  rw [lam, Measure.sum_apply _ hA, ENNReal.tsum_prod',
    tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun n => ?_
  rw [Measure.smul_apply, (measurableEmbedding_cell i n).map_apply, smul_eq_mul]

theorem ae_lam_iff (μ : Measure X) {P : Fin 3 × ℕ∞ × X → Prop} :
    (∀ᵐ s ∂lam μ, P s) ↔ ∀ i n, ∀ᵐ x ∂μ, P (cell i n x) := by
  rw [lam, Measure.ae_sum_iff, Prod.forall]
  refine forall_congr' fun i => forall_congr' fun n => ?_
  rw [Measure.ae_ennreal_smul_measure_iff (mass_ne_zero n), (measurableEmbedding_cell i n).ae_map_iff]

theorem tsum_mass : ∑' n, mass n = 3⁻¹ := by
  simp only [mass]
  rw [ENNReal.tsum_mul_right]
  have : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  rw [this, one_mul]

/-- `λ` is a probability when `μ` is. -/
theorem isProbabilityMeasure_lam (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (lam μ) := by
  refine ⟨?_⟩
  rw [lam_apply μ MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, mul_one, tsum_mass, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

variable (D : Fin 2 × X ≃ᵐ X)

theorem measurable_upDown (j : Fin 3) : Measurable (upDown D.toEquiv j) := by
  refine measurable_from_prod_countable_right fun i => measurable_from_prod_countable_right fun n => ?_
  rcases eq_or_ne i j with rfl | h
  · simp only [upDown_same]
    have h1 : Measurable fun x => D.symm x := D.symm.measurable
    exact ((measurable_of_countable (other i)).comp h1.fst).prodMk
      (measurable_const.prodMk h1.snd)
  · rcases level_cases n with rfl | ⟨m, rfl⟩
    · simp only [upDown_zero _ h]
      exact measurable_const.prodMk (measurable_const.prodMk measurable_id)
    · simp only [upDown_succ _ h]
      exact measurable_const.prodMk (measurable_const.prodMk
        (D.measurable.comp (measurable_const.prodMk measurable_id)))

/-- `Φⱼ` as a measurable equivalence. -/
def upDownEquiv (j : Fin 3) : (Fin 3 × ℕ∞ × X) ≃ᵐ (Fin 3 × ℕ∞ × X) where
  toEquiv := (upDown_involutive D.toEquiv j).toPerm
  measurable_toFun := measurable_upDown D j
  measurable_invFun := measurable_upDown D j

theorem coe_upDownEquiv (j : Fin 3) : ⇑(upDownEquiv D j) = upDown D.toEquiv j := rfl

theorem coe_upDownEquiv_symm (j : Fin 3) : ⇑(upDownEquiv D j).symm = upDown D.toEquiv j := rfl

/-- `Ψ`: the map `R` in every third of every level. -/
def fibre (R : X ≃ᵐ X) : (Fin 3 × ℕ∞ × X) ≃ᵐ (Fin 3 × ℕ∞ × X) :=
  (MeasurableEquiv.refl _).prodCongr ((MeasurableEquiv.refl _).prodCongr R)

theorem fibre_apply (R : X ≃ᵐ X) (s : Fin 3 × ℕ∞ × X) : fibre R s = (s.1, s.2.1, R s.2.2) := rfl

theorem fibre_symm_apply (R : X ≃ᵐ X) (s : Fin 3 × ℕ∞ × X) :
    (fibre R).symm s = (s.1, s.2.1, R.symm s.2.2) := rfl

/-- **The five moves** `Φ₀, Φ₁, Φ₂, Ψ, Ψ⁻¹`. -/
def moves (R : X ≃ᵐ X) : Fin 5 → (Fin 3 × ℕ∞ × X) ≃ᵐ (Fin 3 × ℕ∞ × X) :=
  ![upDownEquiv D 0, upDownEquiv D 1, upDownEquiv D 2, fibre R, (fibre R).symm]

/-- The hypothesis on `D` in set form: `D` doubles `μ`. -/
theorem doubling_apply {μ : Measure X}
    (hD : (μ.map fun x => D (0, x)) + (μ.map fun x => D (1, x)) = (2 : ℝ≥0∞) • μ)
    {B : Set X} (hB : MeasurableSet B) :
    μ ((fun x => D (0, x)) ⁻¹' B) + μ ((fun x => D (1, x)) ⁻¹' B) = 2 * μ B := by
  have h := congrArg (fun ν : Measure X => ν B) hD
  have hm : ∀ k, Measurable fun x => D (k, x) := fun k =>
    D.measurable.comp (measurable_const.prodMk measurable_id)
  simpa [Measure.map_apply (hm _) hB] using h

/-- The balance of the masses of `A` (`a, b, c`) and of `Φⱼ⁻¹(A)` (`a', b', c'`) in the third `j`
and in the two others. -/
theorem mass_balance {a b c a' b' c' : ℕ → ℝ≥0∞} (hup : ∀ n, 2 * a' n = b (n + 1) + c (n + 1))
    (hdown : ∀ n, b' (n + 1) + c' (n + 1) = 2 * a n) (hb : b' 0 = b 0) (hc : c' 0 = c 0) :
    ∑' n, mass n * a' n + (∑' n, mass n * b' n + ∑' n, mass n * c' n) =
      ∑' n, mass n * a n + (∑' n, mass n * b n + ∑' n, mass n * c n) := by
  have key : ∀ f g : ℕ → ℝ≥0∞, ∑' n, mass n * f n + ∑' n, mass n * g n =
      mass 0 * (f 0 + g 0) + ∑' n, mass (n + 1) * (f (n + 1) + g (n + 1)) := fun f g => by
    have h : ∑' n, mass n * (f n + g n) =
        mass 0 * (f 0 + g 0) + ∑' n, mass (n + 1) * (f (n + 1) + g (n + 1)) :=
      tsum_eq_zero_add' (f := fun n => mass n * (f n + g n)) ENNReal.summable
    rw [← h, ← ENNReal.tsum_add]
    exact tsum_congr fun n => (mul_add _ _ _).symm
  have h1 : ∑' n, mass (n + 1) * (b (n + 1) + c (n + 1)) = ∑' n, mass n * a' n :=
    tsum_congr fun n => by rw [← hup, ← mul_assoc, mass_succ]
  have h2 : ∑' n, mass (n + 1) * (b' (n + 1) + c' (n + 1)) = ∑' n, mass n * a n :=
    tsum_congr fun n => by rw [hdown, ← mul_assoc, mass_succ]
  rw [key, key, h1, h2, hb, hc, add_left_comm, add_comm (∑' n, mass n * a' n), add_left_comm]

theorem cell_up (j : Fin 3) (k : Fin 2) (n : ℕ) (A : Set (Fin 3 × ℕ∞ × X)) :
    (fun x => D (k, x)) ⁻¹' (cell j n ⁻¹' (upDownEquiv D j ⁻¹' A)) =
      cell (other j k) (n + 1) ⁻¹' A := by
  ext x
  have h : upDown D.toEquiv j (j, (n : ℕ∞), D.toEquiv (k, x)) = cell (other j k) (n + 1) x := by
    rw [upDown_same, Equiv.symm_apply_apply, cell, Nat.cast_add, Nat.cast_one]
  exact Iff.of_eq (congrArg (· ∈ A) h)

theorem cell_down (j : Fin 3) (k : Fin 2) (n : ℕ) (A : Set (Fin 3 × ℕ∞ × X)) :
    cell (other j k) (n + 1) ⁻¹' (upDownEquiv D j ⁻¹' A) =
      (fun x => D (k, x)) ⁻¹' (cell j n ⁻¹' A) := by
  ext x
  have h : upDown D.toEquiv j (cell (other j k) (n + 1) x) = cell j n (D (k, x)) := by
    rw [cell, Nat.cast_add, Nat.cast_one, upDown_succ _ (other_ne j k), side_other]
    rfl
  exact Iff.of_eq (congrArg (· ∈ A) h)

theorem cell_zero (j : Fin 3) (k : Fin 2) (A : Set (Fin 3 × ℕ∞ × X)) :
    cell (other j k) 0 ⁻¹' (upDownEquiv D j ⁻¹' A) = (cell (other j k) 0 ⁻¹' A : Set X) := by
  ext x
  have h : upDown D.toEquiv j (cell (other j k) 0 x) = cell (other j k) 0 x := by
    rw [cell, Nat.cast_zero, upDown_zero _ (other_ne j k)]
  exact Iff.of_eq (congrArg (· ∈ A) h)

theorem measurePreserving_upDown {μ : Measure X}
    (hD : (μ.map fun x => D (0, x)) + (μ.map fun x => D (1, x)) = (2 : ℝ≥0∞) • μ) (j : Fin 3) :
    MeasurePreserving (upDownEquiv D j) (lam μ) (lam μ) := by
  refine ⟨(upDownEquiv D j).measurable, Measure.ext fun A hA => ?_⟩
  have hB := (upDownEquiv D j).measurable hA
  rw [Measure.map_apply (upDownEquiv D j).measurable hA, lam_apply μ hB, lam_apply μ hA,
    sum_fin3 j, sum_fin3 j]
  have hup : ∀ n, 2 * μ (cell j n ⁻¹' (upDownEquiv D j ⁻¹' A)) =
      μ (cell (other j 0) (n + 1) ⁻¹' A) + μ (cell (other j 1) (n + 1) ⁻¹' A) := fun n => by
    rw [← doubling_apply D hD ((measurableEmbedding_cell j n).measurable hB), cell_up, cell_up]
  have hdown : ∀ n, μ (cell (other j 0) (n + 1) ⁻¹' (upDownEquiv D j ⁻¹' A)) +
      μ (cell (other j 1) (n + 1) ⁻¹' (upDownEquiv D j ⁻¹' A)) = 2 * μ (cell j n ⁻¹' A) :=
    fun n => by
    rw [← doubling_apply D hD ((measurableEmbedding_cell j n).measurable hA), cell_down, cell_down]
  exact mass_balance hup hdown (congrArg μ (cell_zero D j 0 A)) (congrArg μ (cell_zero D j 1 A))

theorem measurePreserving_fibre {μ : Measure X} {R : X ≃ᵐ X} (hR : MeasurePreserving R μ μ) :
    MeasurePreserving (fibre R) (lam μ) (lam μ) := by
  refine ⟨(fibre R).measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply (fibre R).measurable hA, lam_apply μ ((fibre R).measurable hA),
    lam_apply μ hA]
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun n => ?_
  congr 1
  exact hR.measure_preimage ((measurableEmbedding_cell i n).measurable hA).nullMeasurableSet

/-- **The five moves preserve `λ`.** -/
theorem measurePreserving_moves {μ : Measure X} {R : X ≃ᵐ X} (hR : MeasurePreserving R μ μ)
    (hD : (μ.map fun x => D (0, x)) + (μ.map fun x => D (1, x)) = (2 : ℝ≥0∞) • μ) (k : Fin 5) :
    MeasurePreserving (moves D R k) (lam μ) (lam μ) := by
  fin_cases k
  · exact measurePreserving_upDown D hD 0
  · exact measurePreserving_upDown D hD 1
  · exact measurePreserving_upDown D hD 2
  · exact measurePreserving_fibre hR
  · exact (measurePreserving_fibre hR).symm

/-- **The family is stable under inverse.** -/
theorem moves_symm_mem (R : X ≃ᵐ X) (k : Fin 5) : ∃ l, moves D R l = (moves D R k).symm := by
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨3, rfl⟩

/-! ## Ergodicity of the group -/

/-- **The moves have no common non-trivial `λ`-a.e. invariant set**: `Ψ` makes an invariant set
null or conull in each third of each finite level, and the `Φⱼ` link all the thirds. -/
theorem ergodic_moves {μ : Measure X} [IsProbabilityMeasure μ] {R : X ≃ᵐ X} (hR : Ergodic R μ)
    (hD : (μ.map fun x => D (0, x)) + (μ.map fun x => D (1, x)) = (2 : ℝ≥0∞) • μ)
    {A : Set (Fin 3 × ℕ∞ × X)} (hA : MeasurableSet A)
    (hinv : ∀ k, moves D R k ⁻¹' A =ᵐ[lam μ] A) : lam μ A = 0 ∨ lam μ Aᶜ = 0 := by
  have hD' : ∀ k, Measure.QuasiMeasurePreserving (fun x => D (k, x)) μ μ := fun k => by
    refine ⟨D.measurable.comp (measurable_const.prodMk measurable_id), ?_⟩
    refine Measure.AbsolutelyContinuous.trans (μ₂ := (2 : ℝ≥0∞) • μ) ?_
      Measure.smul_absolutelyContinuous
    rw [← hD]
    refine Measure.absolutelyContinuous_of_le ?_
    fin_cases k
    · exact Measure.le_add_right le_rfl
    · exact Measure.le_add_left le_rfl
  -- null or conull in each cell
  have hcell : ∀ i n, (∀ᵐ x ∂μ, cell i n x ∉ A) ∨ ∀ᵐ x ∂μ, cell i n x ∈ A := fun i n => by
    have h3 : ∀ᵐ x ∂μ, (cell i n (R x) ∈ A ↔ cell i n x ∈ A) := by
      have := (ae_lam_iff μ (P := fun s => fibre R s ∈ A ↔ s ∈ A)).1
        ((hinv 3).mono fun s hs => Iff.of_eq hs) i n
      exact this
    rcases hR.quasiErgodic.ae_empty_or_univ₀
      (((measurableEmbedding_cell i n).measurable hA).nullMeasurableSet)
      (h3.mono fun x hx => propext hx) with h | h
    · exact Or.inl (h.mono fun x hx => (Iff.of_eq hx).1)
    · exact Or.inr (h.mono fun x hx => (Iff.of_eq hx).2 trivial)
  -- the link between consecutive levels
  have hlink : ∀ (i j : Fin 3) (n : ℕ), i ≠ j →
      ∀ᵐ x ∂μ, (cell j n (D (side j i, x)) ∈ A ↔ cell i (n + 1) x ∈ A) := fun i j n hij => by
    have hall : ∀ j, upDown D.toEquiv j ⁻¹' A =ᵐ[lam μ] A := fun j => by
      fin_cases j
      · exact hinv 0
      · exact hinv 1
      · exact hinv 2
    have := (ae_lam_iff μ (P := fun s => upDown D.toEquiv j s ∈ A ↔ s ∈ A)).1
      ((hall j).mono fun s hs => Iff.of_eq hs) i (n + 1)
    filter_upwards [this] with x hx
    rw [← hx, cell, cell, Nat.cast_add, Nat.cast_one, upDown_succ _ hij]
    rfl
  have hin : ∀ (i j : Fin 3) (n : ℕ), i ≠ j → (∀ᵐ x ∂μ, cell j n x ∈ A) →
      ∀ᵐ x ∂μ, cell i (n + 1) x ∈ A := fun i j n hij h => by
    filter_upwards [hlink i j n hij, (hD' (side j i)).ae h] with x h1 h2 using h1.1 h2
  have hout : ∀ (i j : Fin 3) (n : ℕ), i ≠ j → (∀ᵐ x ∂μ, cell j n x ∉ A) →
      ∀ᵐ x ∂μ, cell i (n + 1) x ∉ A := fun i j n hij h => by
    filter_upwards [hlink i j n hij, (hD' (side j i)).ae h] with x h1 h2 using fun h3 => h2 (h1.2 h3)
  have hne : ∀ i : Fin 3, i ≠ i + 1 := by decide
  by_cases h0 : ∀ i, ∀ᵐ x ∂μ, cell i 0 x ∈ A
  · right
    have hall : ∀ n i, ∀ᵐ x ∂μ, cell i n x ∈ A := fun n => by
      induction n with
      | zero => exact h0
      | succ n ih => exact fun i => hin i (i + 1) n (hne i) (ih _)
    exact (ae_lam_iff μ).2 fun i n => hall n i
  · left
    obtain ⟨j, hj⟩ := not_forall.1 h0
    have hj' : ∀ᵐ x ∂μ, cell j 0 x ∉ A := (hcell j 0).resolve_right hj
    have h0' : ∀ i, ∀ᵐ x ∂μ, cell i 0 x ∉ A := fun i => by
      refine (hcell i 0).resolve_right fun hi => ?_
      obtain ⟨l, hl1, hl2⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ j :=
        (by decide : ∀ i j : Fin 3, ∃ l, l ≠ i ∧ l ≠ j) i j
      obtain ⟨x, hx1, hx2⟩ := ((hin l i 0 hl1 hi).and (hout l j 0 hl2 hj')).exists
      exact hx2 hx1
    have hall : ∀ n i, ∀ᵐ x ∂μ, cell i n x ∉ A := fun n => by
      induction n with
      | zero => exact h0'
      | succ n ih => exact fun i => hout i (i + 1) n (hne i) (ih _)
    have := (ae_lam_iff μ (P := fun s => s ∉ A)).2 fun i n => hall n i
    simpa [ae_iff] using this

end Measure

/-! ## The weights and the superharmonic function -/

section Weights

variable {X : Type*} [MeasurableSpace X]

/-- **The weights**: `q` on the move `Φᵢ` at the points of the third `i` (one level up), and
`(1 − q)/4` on each of the four other moves. -/
noncomputable def weights (q : ℝ) (k : Fin 5) (s : Fin 3 × ℕ∞ × X) : ℝ :=
  if k.val = s.1.val then q else (1 - q) / 4

theorem measurable_weights (q : ℝ) (k : Fin 5) :
    Measurable (weights q k : Fin 3 × ℕ∞ × X → ℝ) :=
  (measurable_of_countable fun i : Fin 3 => if k.val = i.val then q else (1 - q) / 4).comp
    measurable_fst

omit [MeasurableSpace X] in
theorem sum_weights (q : ℝ) (s : Fin 3 × ℕ∞ × X) : ∑ k, weights q k s = 1 := by
  obtain ⟨i, n, x⟩ := s
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [weights, Fin.sum_univ_five] <;> ring

omit [MeasurableSpace X] in
theorem le_weights {q : ℝ} (hq : 1 / 5 ≤ q) (k : Fin 5) (s : Fin 3 × ℕ∞ × X) :
    (1 - q) / 4 ≤ weights q k s := by
  unfold weights; split_ifs <;> linarith

omit [MeasurableSpace X] in
theorem weights_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (k : Fin 5) (s : Fin 3 × ℕ∞ × X) :
    0 < weights q k s := by
  unfold weights; split_ifs <;> linarith

variable (D : Fin 2 × X ≃ᵐ X) (R : X ≃ᵐ X)

/-- **The policy** `π(s) = ∑ₖ αᵏ(s) δ_{Φₖ(s)}` of the five moves with the weights `weights q`. -/
noncomputable def policy (q : ℝ) : Kernel (Fin 3 × ℕ∞ × X) (Fin 3 × ℕ∞ × X) :=
  egfKernel (fun k => moves D R k) (weights q) (fun k => (moves D R k).measurable)
    (measurable_weights q)

theorem isEGFPolicy_policy {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    IsEGFPolicy (policy D R q) (fun k => moves D R k) (weights q) :=
  isEGFPolicy_egfKernel _ _ _ _ (fun k s => (weights_pos hq hq1 k s).le) (sum_weights q)

/-- The ratio `ρ = (1 − q)/(2q)` of the superharmonic function; `ρ < 1` iff `q > 1/3`. -/
noncomputable def ratio (q : ℝ) : ℝ := (1 - q) / (2 * q)

theorem ratio_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : 0 < ratio q :=
  div_pos (by linarith) (by linarith)

theorem ratio_lt_one {q : ℝ} (hq : 1 / 3 < q) : ratio q < 1 := by
  rw [ratio, div_lt_one (by linarith)]; linarith

/-- **`g(s) = ρⁿ` at the level `n`** (`0` at the level `∞`). -/
noncomputable def superharm (q : ℝ) (s : Fin 3 × ℕ∞ × X) : ℝ := lev (ratio q) s.2.1

theorem measurable_superharm (q : ℝ) : Measurable (superharm q : Fin 3 × ℕ∞ × X → ℝ) :=
  (measurable_of_countable (lev (ratio q))).comp (measurable_fst.comp measurable_snd)

/-- The three moves `Φⱼ` seen from the third `i`: one up, two down. -/
theorem sum_upDown (q : ℝ) (f : ℕ∞ → ℝ) (s : Fin 3 × ℕ∞ × X) :
    ∑ k, weights q k s * f (moves D R k s).2.1 =
      q * f (s.2.1 + 1) + (1 - q) / 2 * f (s.2.1 - 1) + (1 - q) / 2 * f s.2.1 := by
  obtain ⟨i, n, x⟩ := s
  have hd : ∀ j, i ≠ j → (upDown D.toEquiv j (i, n, x)).2.1 = n - 1 := fun j h => by
    rcases level_cases n with rfl | ⟨m, rfl⟩
    · rw [upDown_zero _ h]; simp
    · rw [upDown_succ _ h]; exact (level_add_sub m).symm
  have hu : (upDown D.toEquiv i (i, n, x)).2.1 = n + 1 := by rw [upDown_same]
  have h0 : (moves D R 0 (i, n, x)).2.1 = (upDown D.toEquiv 0 (i, n, x)).2.1 := rfl
  have h1 : (moves D R 1 (i, n, x)).2.1 = (upDown D.toEquiv 1 (i, n, x)).2.1 := rfl
  have h2 : (moves D R 2 (i, n, x)).2.1 = (upDown D.toEquiv 2 (i, n, x)).2.1 := rfl
  have h3 : (moves D R 3 (i, n, x)).2.1 = n := rfl
  have h4 : (moves D R 4 (i, n, x)).2.1 = n := rfl
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [hu, hd 1 (by decide), hd 2 (by decide)]; simp [weights]; ring
  · rw [hu, hd 0 (by decide), hd 2 (by decide)]; simp [weights]; ring
  · rw [hu, hd 0 (by decide), hd 1 (by decide)]; simp [weights]; ring

/-- `∫ g dπ(s) = q ρ^{n+1} + ((1−q)/2) ρ^{n−1} + ((1−q)/2) ρⁿ` at the level `n` (`0 − 1 = 0`). -/
theorem integral_superharm {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (s : Fin 3 × ℕ∞ × X) :
    ∫ y, superharm q y ∂(policy D R q s) = q * lev (ratio q) (s.2.1 + 1) +
      (1 - q) / 2 * lev (ratio q) (s.2.1 - 1) + (1 - q) / 2 * lev (ratio q) s.2.1 := by
  rw [(isEGFPolicy_policy D R hq hq1).integral_eq_sum_of_measurable (measurable_superharm q)]
  exact sum_upDown D R q _ s

/-- **`g` is harmonic off the level `0`**: `∫ g dπ(s) = g(s)` when `s` is of level `≠ 0`. -/
theorem harmonic_superharm {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {s : Fin 3 × ℕ∞ × X}
    (hs : s.2.1 ≠ 0) : ∫ y, superharm q y ∂(policy D R q s) = superharm q s := by
  rw [integral_superharm D R hq hq1, superharm]
  obtain ⟨m, hm⟩ := (level_cases s.2.1).resolve_left hs
  rw [hm, level_add_sub m, lev_succ, lev_succ, ratio]
  field_simp
  ring

/-- **At the level `0`**: `g(s) = 1` and `∫ g dπ(s) = 1 − (3q − 1)/2`. -/
theorem integral_superharm_zero {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {s : Fin 3 × ℕ∞ × X}
    (hs : s.2.1 = 0) : superharm q s = 1 ∧
      ∫ y, superharm q y ∂(policy D R q s) = 1 - (3 * q - 1) / 2 := by
  refine ⟨by rw [superharm, hs, lev_zero], ?_⟩
  rw [integral_superharm D R hq hq1, hs, lev_succ, zero_tsub, lev_zero, ratio]
  field_simp
  ring

omit [MeasurableSpace X] in
theorem superharm_mem {q : ℝ} (hq : 1 / 3 < q) (hq1 : q < 1) (s : Fin 3 × ℕ∞ × X) :
    0 ≤ superharm q s ∧ superharm q s ≤ 1 :=
  ⟨lev_nonneg (ratio_pos (by linarith) hq1).le _,
    lev_le_one (ratio_pos (by linarith) hq1).le (ratio_lt_one hq).le _⟩

/-- `∫ g dπ(s) ≤ g(s)` at every point, for `q > 1/3`. -/
theorem integral_superharm_le {q : ℝ} (hq : 1 / 3 < q) (hq1 : q < 1) (s : Fin 3 × ℕ∞ × X) :
    ∫ y, superharm q y ∂(policy D R q s) ≤ superharm q s := by
  have hq0 : 0 < q := by linarith
  by_cases hs : s.2.1 = 0
  · obtain ⟨h1, h2⟩ := integral_superharm_zero D R hq0 hq1 hs
    rw [h1, h2]; linarith
  · exact (harmonic_superharm D R hq0 hq1 hs).le

/-- **`g` is a bounded superharmonic function of the policy**, for `q > 1/3`. -/
theorem isSuperharmonic_superharm (μ : Measure X) {q : ℝ} (hq : 1 / 3 < q) (hq1 : q < 1) :
    IsSuperharmonic (lam μ) (policy D R q) (superharm q) :=
  ⟨measurable_superharm q, ⟨1, fun s => by
    rw [abs_of_nonneg (superharm_mem hq hq1 s).1]; exact (superharm_mem hq hq1 s).2⟩,
    ae_of_all _ (integral_superharm_le D R hq hq1)⟩

/-- `g` is not `λ`-a.e. constant. -/
theorem superharm_not_const (μ : Measure X) [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 / 3 < q) :
    ¬ ∃ c : ℝ, ∀ᵐ s ∂lam μ, superharm q s = c := by
  rintro ⟨c, hc⟩
  rw [ae_lam_iff] at hc
  obtain ⟨x, h1⟩ := (hc 0 0).exists
  obtain ⟨y, h2⟩ := (hc 0 1).exists
  have h3 : superharm q (cell 0 0 x) = 1 := by simp [superharm, cell, lev_zero]
  have h4 : superharm q (cell 0 1 y) = ratio q := by
    have := lev_coe (ratio q) 1
    simpa [superharm, cell] using this
  have := ratio_lt_one hq
  linarith

/-! ## Failure of universality -/

/-- **The policy is not universal**, for every `q ∈ (1/3, 1)`. -/
theorem not_isUniversalPolicy (μ : Measure X) [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 / 3 < q)
    (hq1 : q < 1) : ¬ IsUniversalPolicy (lam μ) (policy D R q) := fun h => by
  haveI := isProbabilityMeasure_lam μ
  haveI := (isEGFPolicy_policy D R (by linarith) hq1).isMarkovKernel
  exact superharm_not_const μ hq
    ((universal_iff_superharmonic_const _ _).1 h _ (isSuperharmonic_superharm D R μ hq hq1))

/-- **The explicit obstruction**: from any probability `F_init` carried by the levels `≥ N` to any
probability `F_term` carried by the level `0`, every finite outflow `F_out`, `≪ λ` or not, has
errors of total mass at least `2 (1 − ρᴺ)`. -/
theorem two_mul_le_errors {q : ℝ} (hq : 1 / 3 < q) (hq1 : q < 1) (N : ℕ)
    (Finit Fterm Fout : Measure (Fin 3 × ℕ∞ × X)) [IsProbabilityMeasure Finit]
    [IsProbabilityMeasure Fterm] [IsFiniteMeasure Fout] (hinit : ∀ᵐ s ∂Finit, (N : ℕ∞) ≤ s.2.1)
    (hterm : ∀ᵐ s ∂Fterm, s.2.1 = 0) :
    2 * (1 - ratio q ^ N) ≤ (initialError (policy D R q) Fout Finit Fterm Set.univ
        + terminalError (policy D R q) Fout Finit Fterm Set.univ).toReal := by
  haveI := (isEGFPolicy_policy D R (by linarith) hq1).isMarkovKernel
  have hr := ratio_pos (by linarith) hq1
  have hb : ∀ s : Fin 3 × ℕ∞ × X, |superharm q s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (superharm_mem hq hq1 s).1]; exact (superharm_mem hq hq1 s).2
  have h := two_mul_integral_sub_le_errors Fout (policy D R q) (measurable_superharm q)
    (fun s => (superharm_mem hq hq1 s).1) (fun s => (superharm_mem hq hq1 s).2)
    (ae_of_all _ (integral_superharm_le D R hq hq1)) Finit Fterm Fout
    Measure.AbsolutelyContinuous.rfl
  have h1 : ∫ s, superharm q s ∂Fterm = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ))
      (hterm.mono fun s hs => (integral_superharm_zero D R (by linarith) hq1 hs).1)]
    simp
  have h2 : ∫ s, superharm q s ∂Finit ≤ ratio q ^ N := by
    calc ∫ s, superharm q s ∂Finit ≤ ∫ _, ratio q ^ N ∂Finit :=
          integral_mono_ae (integrable_of_measurable_of_abs_le (measurable_superharm q) hb)
            (integrable_const _) (hinit.mono fun s hs =>
              lev_le_of_le hr.le (ratio_lt_one hq).le hs)
      _ = _ := by simp
  rw [h1] at h
  linarith

/-! ## The invariant measures -/

variable {D R}

/-- **No finite non-zero invariant measure `≪ λ`**; in particular `λπ ≠ λ`. -/
theorem no_invariant {μ : Measure X} [IsProbabilityMeasure μ] (hR : Ergodic R μ)
    (hD : (μ.map fun x => D (0, x)) + (μ.map fun x => D (1, x)) = (2 : ℝ≥0∞) • μ) {q : ℝ}
    (hq : 1 / 3 < q) (hq1 : q < 1) (ν : Measure (Fin 3 × ℕ∞ × X)) [IsFiniteMeasure ν]
    (hac : ν ≪ lam μ) (hinv : ν.bind (policy D R q) = ν) : ν = 0 := by
  haveI := isProbabilityMeasure_lam μ
  by_contra hne
  exact not_isUniversalPolicy D R μ hq hq1
    ((isEGFPolicy_policy D R (by linarith) hq1).isUniversalPolicy_of_invariant
      (measurePreserving_moves D hR.toMeasurePreserving hD)
      (fun k => ae_of_all _ (weights_pos (by linarith) hq1 k))
      (fun A hA h => ergodic_moves D hR hD hA h) hinv hac hne)

/-- The function `(4q/(1 − q))ⁿ` of the level, with value `1` at the level `∞`. -/
noncomputable def sigmaLev (q : ℝ) (n : ℕ∞) : ℝ :=
  ENat.recTopCoe 1 (fun m => (4 * q / (1 - q)) ^ m) n

/-- The density `(4q/(1 − q))ⁿ` at the level `n` (`1` at the null level `∞`). -/
noncomputable def sigmaDensity (q : ℝ) (s : Fin 3 × ℕ∞ × X) : ℝ := sigmaLev q s.2.1

omit [MeasurableSpace X] in
theorem sigmaDensity_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (s : Fin 3 × ℕ∞ × X) :
    0 < sigmaDensity q s := by
  unfold sigmaDensity sigmaLev
  generalize s.2.1 = n
  induction n with
  | top => simp
  | coe n => exact pow_pos (div_pos (by linarith) (by linarith)) n

theorem measurable_sigmaDensity (q : ℝ) : Measurable (sigmaDensity q : Fin 3 × ℕ∞ × X → ℝ) :=
  (measurable_of_countable (sigmaLev q)).comp (measurable_fst.comp measurable_snd)

/-- **The σ-finite invariant measure `hλ`**, `h = (4q/(1 − q))ⁿ` at the level `n`. -/
theorem bind_sigmaDensity {μ : Measure X} [IsProbabilityMeasure μ] (hR : MeasurePreserving R μ μ)
    (hD : (μ.map fun x => D (0, x)) + (μ.map fun x => D (1, x)) = (2 : ℝ≥0∞) • μ) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    ((lam μ).withDensity fun s => ENNReal.ofReal (sigmaDensity q s)).bind (policy D R q) =
      (lam μ).withDensity fun s => ENNReal.ofReal (sigmaDensity q s) := by
  haveI := isProbabilityMeasure_lam μ
  rw [(isEGFPolicy_policy D R hq hq1).bind_withDensity_ofReal_eq_self_iff
    (measurePreserving_moves D hR hD) (measurable_sigmaDensity q)
    (fun s => (sigmaDensity_pos hq hq1 s).le)]
  refine (ae_lam_iff μ (P := fun s => transferFun (moves D R) (weights q) (sigmaDensity q) s =
    sigmaDensity q s)).2 fun i n => ae_of_all _ fun x => ?_
  have h1q : (1 - q) ≠ 0 := by linarith
  set r := 4 * q / (1 - q) with hr
  have hval : ∀ (l : Fin 3) (m : ℕ) (y : X), sigmaDensity q (l, (m : ℕ∞), y) = r ^ m :=
    fun _ _ _ => rfl
  -- the term of the move `Φⱼ`, `j = i`
  have hu : ∀ k : Fin 5, k.val = i.val → weights q k (upDown D.toEquiv i (cell i n x)) *
      sigmaDensity q (upDown D.toEquiv i (cell i n x)) = (1 - q) / 4 * r ^ (n + 1) := by
    intro k hk
    rw [cell, upDown_same]
    have : ((n : ℕ∞) + 1) = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    rw [this, hval, weights, if_neg]
    rw [hk]
    exact fun h => other_ne i _ (Fin.ext h).symm
  -- the terms of the moves `Φⱼ`, `j ≠ i`
  have hd : ∀ (j : Fin 3) (k : Fin 5), k.val = j.val → i ≠ j →
      weights q k (upDown D.toEquiv j (cell i n x)) *
      sigmaDensity q (upDown D.toEquiv j (cell i n x)) = (1 - q) / 4 * r ^ n := by
    intro j k hk hij
    rw [cell]
    cases n with
    | zero =>
      rw [Nat.cast_zero, upDown_zero _ hij, ← Nat.cast_zero, hval, weights, if_neg]
      rw [hk]; exact fun h => hij (Fin.ext h).symm
    | succ m =>
      rw [Nat.cast_add, Nat.cast_one, upDown_succ _ hij, hval, weights, if_pos hk, pow_succ, hr]
      field_simp
  have hf : ∀ (k : Fin 5) (y : X), 3 ≤ k.val →
      weights q k (i, (n : ℕ∞), y) * sigmaDensity q (i, (n : ℕ∞), y) = (1 - q) / 4 * r ^ n := by
    intro k y hk
    rw [hval, weights, if_neg]
    have := i.isLt
    change ¬ k.val = i.val
    omega
  have hfin : (1 - q) / 4 * r ^ (n + 1) + 4 * ((1 - q) / 4 * r ^ n) = r ^ n := by
    rw [pow_succ, hr]; field_simp; ring
  change ∑ k, weights q k ((moves D R k).symm (cell i n x)) *
    sigmaDensity q ((moves D R k).symm (cell i n x)) = r ^ n
  rw [Fin.sum_univ_five]
  have e3 := hf 3 (R.symm x) le_rfl
  have e4 := hf 4 (R x) (by decide)
  change weights q 0 (upDown D.toEquiv 0 (cell i n x)) * sigmaDensity q (upDown D.toEquiv 0 _) +
    weights q 1 (upDown D.toEquiv 1 (cell i n x)) * sigmaDensity q (upDown D.toEquiv 1 _) +
    weights q 2 (upDown D.toEquiv 2 (cell i n x)) * sigmaDensity q (upDown D.toEquiv 2 _) +
    weights q 3 (i, (n : ℕ∞), R.symm x) * sigmaDensity q (i, (n : ℕ∞), R.symm x) +
    weights q 4 (i, (n : ℕ∞), R x) * sigmaDensity q (i, (n : ℕ∞), R x) = r ^ n
  rw [e3, e4]
  rcases fin3_cases i with rfl | rfl | rfl
  · have := hu 0 rfl
    have h1 := hd 1 1 rfl (by decide)
    have h2 := hd 2 2 rfl (by decide)
    rw [this, h1, h2]; linarith
  · have := hu 1 rfl
    have h1 := hd 0 0 rfl (by decide)
    have h2 := hd 2 2 rfl (by decide)
    rw [this, h1, h2]; linarith
  · have := hu 2 rfl
    have h1 := hd 0 0 rfl (by decide)
    have h2 := hd 1 1 rfl (by decide)
    rw [this, h1, h2]; linarith

/-- **The same moves with constant positive weights are universal.** -/
theorem isUniversalPolicy_const {μ : Measure X} [IsProbabilityMeasure μ] (hR : Ergodic R μ)
    (hD : (μ.map fun x => D (0, x)) + (μ.map fun x => D (1, x)) = (2 : ℝ≥0∞) • μ) {c : Fin 5 → ℝ}
    (hc : ∀ k, 0 < c k) {π : Kernel (Fin 3 × ℕ∞ × X) (Fin 3 × ℕ∞ × X)}
    (hπ : IsEGFPolicy π (fun k => moves D R k) fun k _ => c k) : IsUniversalPolicy (lam μ) π := by
  haveI := isProbabilityMeasure_lam μ
  have hmp := measurePreserving_moves D hR.toMeasurePreserving hD
  refine hπ.isUniversalPolicy_of_invariant hmp (fun k => ae_of_all _ fun _ => hc k)
    (fun A hA h => ergodic_moves D hR hD hA h) (lamHat := lam μ) ?_
    Measure.AbsolutelyContinuous.rfl (IsProbabilityMeasure.ne_zero _)
  refine hπ.invariant_of_isLambdaPreserving hmp (ae_of_all _ fun s => ?_)
  exact hπ.weight_sum s

end Weights

/-! ## The obstruction pairs, the EGF of record, the family -/

section Consequences

variable {X : Type*} [MeasurableSpace X] {D : Fin 2 × X ≃ᵐ X} {R : X ≃ᵐ X} {μ : Measure X}
  [IsProbabilityMeasure μ]

/-- **The blocking pairs**: for every `N` there are probabilities `F_init`, `F_term ≪ λ` with
bounded densities, carried by the levels `≥ N` and by the level `0`, such that every finite outflow
`F_out` has errors of total mass at least `2 (1 − ρᴺ)`. -/
theorem exists_pair_two_mul_le_errors (D : Fin 2 × X ≃ᵐ X) (R : X ≃ᵐ X) (μ : Measure X)
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 / 3 < q) (hq1 : q < 1) (N : ℕ) :
    ∃ Finit Fterm : Measure (Fin 3 × ℕ∞ × X), IsProbabilityMeasure Finit ∧
      IsProbabilityMeasure Fterm ∧ Finit ≪ lam μ ∧ Fterm ≪ lam μ ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam μ, Finit.rnDeriv (lam μ) s ≤ C) ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam μ, Fterm.rnDeriv (lam μ) s ≤ C) ∧
      (∀ᵐ s ∂Finit, (N : ℕ∞) ≤ s.2.1) ∧ (∀ᵐ s ∂Fterm, s.2.1 = 0) ∧
      ∀ Fout : Measure (Fin 3 × ℕ∞ × X), IsFiniteMeasure Fout →
        2 * (1 - ratio q ^ N) ≤ (initialError (policy D R q) Fout Finit Fterm Set.univ
          + terminalError (policy D R q) Fout Finit Fterm Set.univ).toReal := by
  haveI := isProbabilityMeasure_lam μ
  have hlev : Measurable fun s : Fin 3 × ℕ∞ × X => s.2.1 := measurable_fst.comp measurable_snd
  have hne : ∀ (P : ℕ∞ → Prop) (n : ℕ), P n → lam μ {s | P s.2.1} ≠ 0 := fun P n hP h0 => by
    have h : ∀ᵐ s ∂lam μ, ¬ P s.2.1 := by
      rw [ae_iff]; simpa using h0
    obtain ⟨x, hx⟩ := ((ae_lam_iff μ).1 h 0 n).exists
    exact hx hP
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := exists_probability_on (lam μ)
    (hlev (Set.to_countable {n : ℕ∞ | (N : ℕ∞) ≤ n}).measurableSet) (hne (fun n => (N : ℕ∞) ≤ n) N le_rfl)
  obtain ⟨Q, hQ1, hQ2, hQ3, hQ4⟩ := exists_probability_on (lam μ)
    (hlev (Set.to_countable {n : ℕ∞ | n = 0}).measurableSet) (hne (fun n => n = 0) 0 rfl)
  exact ⟨P, Q, hP1, hQ1, hP2, hQ2, hP3, hQ3, hP4, hQ4, fun Fout h1 =>
    two_mul_le_errors D R hq hq1 N P Q Fout hP4 hQ4⟩

/-- **The group generated by the five moves is ergodic for `λ`.** -/
theorem isGroupErgodic_moves (hR : Ergodic R μ)
    (hD : (μ.map fun x => D (0, x)) + (μ.map fun x => D (1, x)) = (2 : ℝ≥0∞) • μ) :
    IsGroupErgodic (lam μ) (egfGroup (moves D R)) :=
  isGroupErgodic_egfGroup_of_forall fun _ hA h => ergodic_moves D hR hD hA h

/-- **Every flow with this policy is an EGF of record** (`IsEGFErgodic`, DEC-146). -/
theorem isEGFErgodic_of_policy (hR : Ergodic R μ)
    (hD : (μ.map fun x => D (0, x)) + (μ.map fun x => D (1, x)) = (2 : ℝ≥0∞) • μ) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) {F : GenerativeFlow (Fin 3 × ℕ∞ × X)}
    (hF : F.policy = policy D R q) : IsEGFErgodic (lam μ) F (moves D R) (weights q) :=
  ⟨hF ▸ isEGFPolicy_policy D R hq hq1, fun k =>
    nonsingular_of_measurePreserving (measurePreserving_moves D hR.toMeasurePreserving hD k),
    isGroupErgodic_moves hR hD⟩

/-- **The family `{π} × L²₊(λ)` is not ε-universal.** -/
theorem not_isUniversalFamilyEps (D : Fin 2 × X ≃ᵐ X) (R : X ≃ᵐ X) (μ : Measure X)
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 / 3 < q) (hq1 : q < 1) :
    ¬ IsUniversalFamilyEps (lam μ) (fixedPolicyFamily (lam μ) (policy D R q)) := fun h => by
  haveI := isProbabilityMeasure_lam μ
  haveI := (isEGFPolicy_policy D R (by linarith) hq1).isMarkovKernel
  exact superharm_not_const μ hq ((isUniversalFamilyEps_fixedPolicyFamily_iff_superharmonic _ _).1
    h _ (isSuperharmonic_superharm D R μ hq hq1))

end Consequences

/-! ## Topology -/

section Topology

variable {X : Type*} [TopologicalSpace X]

theorem continuous_upDown (D : Fin 2 × X ≃ₜ X) (j : Fin 3) :
    Continuous (upDown D.toEquiv j) := by
  refine continuous_prod_of_discrete_left.2 fun (i : Fin 3) => ?_
  rcases eq_or_ne i j with rfl | h
  · have h1 : Continuous fun a : ℕ∞ × X => D.symm a.2 := D.symm.continuous.comp continuous_snd
    have : (fun a : ℕ∞ × X => upDown D.toEquiv i (i, a)) =
        fun a => (other i (D.symm a.2).1, a.1 + 1, (D.symm a.2).2) :=
      funext fun a => upDown_same _ _ _ _
    rw [this]
    exact ((continuous_of_discreteTopology (f := other i)).comp h1.fst).prodMk
      ((continuous_fst.add continuous_const).prodMk h1.snd)
  · have : (fun a : ℕ∞ × X => upDown D.toEquiv j (i, a)) =
        fun a => if a.1 = 0 then (i, a) else (j, a.1 - 1, D (side j i, a.2)) := by
      funext a
      simp only [upDown, h, if_false]
      rfl
    rw [this]
    have hcl : IsClopen {a : ℕ∞ × X | a.1 = 0} :=
      ⟨isClosed_singleton.preimage continuous_fst,
        (ENat.isOpen_singleton (by simp : (0 : ℕ∞) ≠ ⊤)).preimage continuous_fst⟩
    refine Continuous.if (fun a ha => ?_) (continuous_const.prodMk continuous_id)
      (continuous_const.prodMk ((continuous_fst.enatSub continuous_const (fun _ => Or.inr (by simp))).prodMk
        (D.continuous.comp (continuous_const.prodMk continuous_snd))))
    rw [hcl.frontier_eq] at ha
    exact ha.elim

/-- `Φⱼ` as a homeomorphism. -/
def upDownHomeo (D : Fin 2 × X ≃ₜ X) (j : Fin 3) : (Fin 3 × ℕ∞ × X) ≃ₜ (Fin 3 × ℕ∞ × X) where
  toEquiv := (upDown_involutive D.toEquiv j).toPerm
  continuous_toFun := continuous_upDown D j
  continuous_invFun := continuous_upDown D j

/-- The five moves as homeomorphisms, for `D` and `R` homeomorphisms. -/
def homeoMoves (D : Fin 2 × X ≃ₜ X) (R : X ≃ₜ X) :
    Fin 5 → (Fin 3 × ℕ∞ × X) ≃ₜ (Fin 3 × ℕ∞ × X) :=
  let Ψ := (Homeomorph.refl (Fin 3)).prodCongr ((Homeomorph.refl ℕ∞).prodCongr R)
  ![upDownHomeo D 0, upDownHomeo D 1, upDownHomeo D 2, Ψ, Ψ.symm]

theorem continuous_weights (q : ℝ) (k : Fin 5) :
    Continuous (weights q k : Fin 3 × ℕ∞ × X → ℝ) :=
  (continuous_of_discreteTopology (f := fun i : Fin 3 => if k.val = i.val then q else
    (1 - q) / 4)).comp continuous_fst

theorem continuous_superharm {q : ℝ} (hq : 1 / 3 < q) (hq1 : q < 1) :
    Continuous (superharm q : Fin 3 × ℕ∞ × X → ℝ) :=
  (continuous_lev (ratio_pos (by linarith) hq1).le (ratio_lt_one hq)).comp
    (continuous_fst.comp continuous_snd)

instance : BorelSpace ℕ∞ := ⟨by rw [borel_eq_top_of_countable]; rfl⟩

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem coe_homeoMoves (D : Fin 2 × X ≃ₜ X) (R : X ≃ₜ X) (k : Fin 5) :
    (homeoMoves D R k).toMeasurableEquiv =
      moves D.toMeasurableEquiv R.toMeasurableEquiv k := by
  fin_cases k <;> rfl

omit [BorelSpace X] [SecondCountableTopology X] in
/-- `λ` charges every non-empty open set when `μ` does. -/
theorem isOpenPosMeasure_lam (μ : Measure X) [μ.IsOpenPosMeasure] :
    (lam μ).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨⟨i, n, x⟩, hx⟩ h0 => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (i, (m : ℕ∞), x) ∈ U := by
    have hV : IsOpen {n : ℕ∞ | (i, n, x) ∈ U} :=
      hU.preimage (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    induction n with
    | top =>
      obtain ⟨m, hm⟩ := (ENat.tendsto_natCast_nhds_top.eventually (hV.mem_nhds hx)).exists
      exact ⟨m, hm⟩
    | coe n => exact ⟨n, hx⟩
  have h1 : ∀ᵐ s ∂lam μ, s ∉ U := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 : μ (cell i m ⁻¹' U) = 0 := measure_eq_zero_iff_ae_notMem.2 ((ae_lam_iff μ).1 h1 i m)
  have hc : Continuous (cell i m : X → Fin 3 × ℕ∞ × X) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact (hU.preimage hc).measure_ne_zero μ ⟨x, hm⟩ h2

end Topology

end Tower

/-! ## The dyadic tower -/

namespace DyadicTower

open Tower

/-- The Borel σ-algebra of `ℤ₂`. -/
noncomputable scoped instance : MeasurableSpace ℤ_[2] := borel _

scoped instance : BorelSpace ℤ_[2] := ⟨rfl⟩

/-- `(k, y) ↦ k + 2y`. -/
noncomputable def dbl (a : Fin 2 × ℤ_[2]) : ℤ_[2] := (a.1.val : ℤ_[2]) + 2 * a.2

theorem two_ne_zero' : (2 : ℤ_[2]) ≠ 0 := by
  exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0)

theorem one_ne_two_mul (z : ℤ_[2]) : (1 : ℤ_[2]) ≠ 2 * z := fun h => by
  have h1 : ((2 : ℕ) : ℤ_[2]) ∣ 1 := ⟨z, by exact_mod_cast h⟩
  rw [← PadicInt.norm_lt_one_iff_dvd] at h1
  simp at h1

theorem bijective_dbl : Function.Bijective dbl := by
  constructor
  · rintro ⟨k, y⟩ ⟨l, z⟩ h
    have key : ∀ {u v : ℤ_[2]}, 2 * u = 2 * v → u = v := fun h => mul_left_cancel₀ two_ne_zero' h
    simp only [dbl] at h
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one,
      Nat.cast_zero, Nat.cast_one, zero_add] at h ⊢
    · rw [key h]
    · exact (one_ne_two_mul (y - z) (by linear_combination -h)).elim
    · exact (one_ne_two_mul (z - y) (by linear_combination h)).elim
    · rw [key (add_left_cancel h)]
  · intro x
    have h1 : ((2 : ℕ) : ℤ_[2]) ∣ x - x.zmodRepr :=
      (PadicInt.norm_lt_one_iff_dvd _).1 x.norm_sub_zmodRepr_lt_one
    obtain ⟨y, hy⟩ := h1
    refine ⟨(⟨x.zmodRepr, x.zmodRepr_lt_p⟩, y), ?_⟩
    have : ((2 : ℕ) : ℤ_[2]) = 2 := by norm_cast
    rw [this] at hy
    simp only [dbl]
    linear_combination -hy

theorem continuous_dbl : Continuous dbl :=
  ((continuous_of_discreteTopology (f := fun k : Fin 2 => (k.val : ℤ_[2]))).comp
    continuous_fst).add (continuous_const.mul continuous_snd)

/-- **The homeomorphism `Fin 2 × ℤ₂ ≃ₜ ℤ₂`, `(k, y) ↦ k + 2y`.** -/
noncomputable def dblHomeo : Fin 2 × ℤ_[2] ≃ₜ ℤ_[2] :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective dbl bijective_dbl) continuous_dbl

theorem dblHomeo_apply (a : Fin 2 × ℤ_[2]) : dblHomeo a = (a.1.val : ℤ_[2]) + 2 * a.2 := rfl

theorem dblHomeo_zero (x : ℤ_[2]) : dblHomeo (0, x) = 2 * x := by simp [dblHomeo_apply]

theorem dblHomeo_one (x : ℤ_[2]) : dblHomeo (1, x) = 1 + 2 * x := by simp [dblHomeo_apply]

/-- The Haar probability of `ℤ₂`. -/
noncomputable def haar : Measure ℤ_[2] := Measure.addHaarMeasure ⊤

instance : haar.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

instance : IsProbabilityMeasure haar :=
  ⟨by simpa [haar] using Measure.addHaarMeasure_self (G := ℤ_[2]) (K₀ := ⊤)⟩

/-- `(k, y) ↦ k + 2y` doubles the Haar measure. -/
theorem doubling_haar : (haar.map fun x => dblHomeo (0, x)) + (haar.map fun x => dblHomeo (1, x)) =
    (2 : ℝ≥0∞) • haar := by
  set ν := (haar.map fun x => dblHomeo (0, x)) + (haar.map fun x => dblHomeo (1, x)) with hν
  have hm : ∀ k, Measurable fun x => dblHomeo (k, x) := fun k =>
    (dblHomeo.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  haveI : ν.IsAddLeftInvariant := by
    refine ⟨fun a => ?_⟩
    obtain ⟨⟨k, b⟩, rfl⟩ := dblHomeo.surjective a
    have ha : Measurable (dblHomeo (k, b) + ·) := (continuous_const_add _).measurable
    -- translations of the fibres
    have hc : ∀ (l m : Fin 2) (c : ℤ_[2]),
        (∀ x, dblHomeo (k, b) + dblHomeo (l, x) = dblHomeo (m, c + x)) →
        (haar.map fun x => dblHomeo (l, x)).map (dblHomeo (k, b) + ·) =
          haar.map fun x => dblHomeo (m, x) := fun l m c h => by
      rw [Measure.map_map ha (hm l)]
      have : (dblHomeo (k, b) + ·) ∘ (fun x => dblHomeo (l, x)) =
          (fun x => dblHomeo (m, x)) ∘ (c + ·) := funext h
      rw [this, ← Measure.map_map (hm m) (continuous_const_add _).measurable, map_add_left_eq_self]
    rw [hν, Measure.map_add _ _ ha]
    obtain rfl | rfl : k = 0 ∨ k = 1 := Fin.exists_fin_two.1 ⟨k, rfl⟩
    · rw [hc 0 0 b fun x => by simp only [dblHomeo_zero]; ring,
        hc 1 1 b fun x => by simp only [dblHomeo_zero, dblHomeo_one]; ring]
    · rw [hc 0 1 b fun x => by simp only [dblHomeo_zero, dblHomeo_one]; ring,
        hc 1 0 (1 + b) fun x => by simp only [dblHomeo_zero, dblHomeo_one]; ring, add_comm]
  haveI : IsFiniteMeasure ν := by
    haveI := Measure.isFiniteMeasure_map haar fun x => dblHomeo (0, x)
    haveI := Measure.isFiniteMeasure_map haar fun x => dblHomeo (1, x)
    rw [hν]; infer_instance
  have h := Measure.isAddInvariant_eq_smul_of_compactSpace ν haar
  have hu : ν Set.univ = 2 := by
    rw [hν, Measure.add_apply, Measure.map_apply (hm 0) .univ, Measure.map_apply (hm 1) .univ,
      preimage_univ, preimage_univ, measure_univ, one_add_one_eq_two]
  have h2 : (Measure.addHaarScalarFactor ν haar : ℝ≥0∞) = 2 := by
    rw [h] at hu
    simpa [Measure.smul_apply] using hu
  rw [h, ← h2]
  rfl

/-- The translation `x ↦ 1 + x` of `ℤ₂` (the odometer). -/
noncomputable def odometer : ℤ_[2] ≃ₜ ℤ_[2] := Homeomorph.addLeft 1

/-- The odometer is ergodic for the Haar measure. -/
theorem ergodic_odometer : Ergodic odometer haar := by
  refine ergodic_add_left_of_denseRange_zsmul ?_ haar
  simpa using PadicInt.denseRange_intCast (p := 2)

/-- **The space** `𝒮 = Fin 3 × ℕ∞ × ℤ₂`: the levels `n ∈ ℕ ∪ {∞}`, each in three thirds, each a copy
of `ℤ₂`. -/
abbrev Space : Type := Fin 3 × ℕ∞ × ℤ_[2]

/-- The probability `λ` on `𝒮`: `2^{−n−1}/3` times the Haar measure on each third of the level `n`. -/
noncomputable def lam : Measure Space := Tower.lam haar

/-- The five homeomorphisms `Φ₀, Φ₁, Φ₂, Ψ, Ψ⁻¹` of `𝒮`. -/
noncomputable def moves : Fin 5 → Space ≃ₜ Space := homeoMoves dblHomeo odometer

/-- The policy of the five moves with the weights `Tower.weights q`. -/
noncomputable def policy (q : ℝ) : Kernel Space Space :=
  Tower.policy dblHomeo.toMeasurableEquiv odometer.toMeasurableEquiv q

theorem moves_toMeasurableEquiv : (fun k => (moves k).toMeasurableEquiv) =
    Tower.moves dblHomeo.toMeasurableEquiv odometer.toMeasurableEquiv :=
  funext fun k => coe_homeoMoves _ _ k

instance : IsProbabilityMeasure lam := isProbabilityMeasure_lam haar

instance : lam.IsOpenPosMeasure := isOpenPosMeasure_lam haar

theorem measurePreserving_moves (k : Fin 5) : MeasurePreserving (moves k) lam lam := by
  have h := Tower.measurePreserving_moves dblHomeo.toMeasurableEquiv
    (R := odometer.toMeasurableEquiv) ergodic_odometer.toMeasurePreserving doubling_haar k
  rw [← coe_homeoMoves] at h
  exact h

theorem moves_symm_mem (k : Fin 5) : ∃ l, moves l = (moves k).symm := by
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨3, rfl⟩

theorem isGroupErgodic : IsGroupErgodic lam (egfGroup fun k => (moves k).toMeasurableEquiv) := by
  rw [moves_toMeasurableEquiv]
  exact isGroupErgodic_moves (R := odometer.toMeasurableEquiv) ergodic_odometer doubling_haar

theorem isEGFPolicy_policy {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    IsEGFPolicy (policy q) (fun k => moves k) (weights q) := by
  have h := Tower.isEGFPolicy_policy dblHomeo.toMeasurableEquiv odometer.toMeasurableEquiv hq hq1
  simp only [← coe_homeoMoves] at h
  exact h

/-- An equivalent σ-finite invariant measure. -/
theorem exists_sigmaFinite_invariant {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ ν : Measure Space, SigmaFinite ν ∧ ν ≪ lam ∧ lam ≪ ν ∧ ν.bind (policy q) = ν := by
  refine ⟨lam.withDensity fun s => ENNReal.ofReal (sigmaDensity q s), ?_,
    withDensity_absolutelyContinuous _ _, ?_, ?_⟩
  · exact SigmaFinite.withDensity_ofReal _
  · exact withDensity_absolutelyContinuous' (measurable_sigmaDensity q).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun s => (ENNReal.ofReal_pos.2 (sigmaDensity_pos hq hq1 s)).ne')
  · exact Tower.bind_sigmaDensity (R := odometer.toMeasurableEquiv)
      ergodic_odometer.toMeasurePreserving doubling_haar hq hq1

/-- The five moves with constant positive weights are universal. -/
theorem isUniversalPolicy_const {c : Fin 5 → ℝ} {π : Kernel Space Space} (hc : ∀ k, 0 < c k)
    (hπ : IsEGFPolicy π (fun k => moves k) fun k _ => c k) : IsUniversalPolicy lam π := by
  refine Tower.isUniversalPolicy_const (D := dblHomeo.toMeasurableEquiv)
    (R := odometer.toMeasurableEquiv) ergodic_odometer doubling_haar hc ?_
  simp only [← coe_homeoMoves]
  exact hπ

end DyadicTower

/-! ## The planned universality statement, and its refutation -/

/-- **The statement that fails**, for a lower bound `a` on the weights: on every compact metrizable
space with a Borel probability `λ` charging the non-empty open sets, a policy
`π(s) = ∑ᵢ αᵢ(s) δ_{Φᵢ(s)}` whose moves are finitely many `λ`-preserving homeomorphisms, stable under
inverse and generating a group ergodic for `λ`, with continuous weights `αᵢ ≥ a`, is universal. -/
def UniversalityOfWeightsBoundedBelow (a : ℝ) : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [TopologicalSpace.MetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S] (lam : Measure S) [IsProbabilityMeasure lam]
    [lam.IsOpenPosMeasure] (p : ℕ) (Φ : Fin p → S ≃ₜ S) (α : Fin p → S → ℝ) (π : Kernel S S),
    (∀ i, MeasurePreserving (Φ i) lam lam) → (∀ i, ∃ j, Φ j = (Φ i).symm) →
    IsGroupErgodic lam (egfGroup fun i => (Φ i).toMeasurableEquiv) →
    (∀ i, Continuous (α i)) → (∀ i s, a ≤ α i s) → IsEGFPolicy π (fun i => Φ i) α →
    IsUniversalPolicy lam π

open DyadicTower in
/-- **Weights bounded below do not give universality**: `UniversalityOfWeightsBoundedBelow a` is
false for every `a < 1/6`. -/
theorem not_universalityOfWeightsBoundedBelow {a : ℝ} (ha : a < 1 / 6) :
    ¬ UniversalityOfWeightsBoundedBelow a := fun H => by
  set q := min (1 - 4 * a) (1 / 2) with hq
  have h1 : 1 / 3 < q := lt_min (by linarith) (by norm_num)
  have h2 : q < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h3 : a ≤ (1 - q) / 4 := by linarith [min_le_left (1 - 4 * a) (1 / 2)]
  have h4 : a ≤ q := by linarith
  refine Tower.not_isUniversalPolicy _ _ haar h1 h2 (H Space lam 5 moves (Tower.weights q)
    (policy q) measurePreserving_moves DyadicTower.moves_symm_mem DyadicTower.isGroupErgodic
    (Tower.continuous_weights q) (fun i s => ?_)
    (DyadicTower.isEGFPolicy_policy (by linarith) h2))
  unfold Tower.weights
  split_ifs
  · exact h4
  · exact h3

open DyadicTower in
/-- **The example.** On the compact metrizable `𝒮 = Fin 3 × ℕ∞ × ℤ₂` with the probability `λ`,
which charges every non-empty open set, for every `q ∈ (1/3, 1)`, with `ρ = (1 − q)/(2q) < 1`: the
five moves are `λ`-preserving homeomorphisms, stable under inverse, with a group ergodic for `λ`;
the weights are continuous, sum to `1`, and take the values `q` and `(1 − q)/4`, so are at least
`(1 − q)/4 > 0`; every flow with this policy is an EGF of record and the policy is ergodic for `λ`;
the continuous `g = ρⁿ` has `∫ g dπ(s) ≤ g(s)` everywhere, with equality off the level `0`, and is not `λ`-a.e. constant. The policy is not universal, nor is the family
`{π} × L²₊(λ)`; for every `N` there is a pair with bounded densities whose errors are at least
`2 (1 − ρᴺ)` for every finite outflow. No finite non-zero measure `≪ λ` is invariant (in particular
`λπ ≠ λ`), while `λ` has an equivalent σ-finite invariant measure. The same moves with constant
positive weights are universal. -/
theorem weights_bounded_below_not_universal {q : ℝ} (hq : 1 / 3 < q) (hq1 : q < 1) :
    CompactSpace Space ∧ TopologicalSpace.MetrizableSpace Space ∧ IsProbabilityMeasure lam ∧
    lam.IsOpenPosMeasure ∧
    (∀ k, MeasurePreserving (moves k) lam lam) ∧ (∀ k, ∃ l, moves l = (moves k).symm) ∧
    IsGroupErgodic lam (egfGroup fun k => (moves k).toMeasurableEquiv) ∧
    IsEGFPolicy (policy q) (fun k => moves k) (Tower.weights q) ∧
    (∀ k, Continuous (Tower.weights q k : Space → ℝ)) ∧
    (∀ k (s : Space), Tower.weights q k s = if k.val = s.1.val then q else (1 - q) / 4) ∧
    (0 < (1 - q) / 4 ∧ ∀ k (s : Space), (1 - q) / 4 ≤ Tower.weights q k s) ∧
    (∀ F : GenerativeFlow Space, F.policy = policy q →
      IsEGFErgodic lam F (fun k => (moves k).toMeasurableEquiv) (Tower.weights q)) ∧
    IsKernelErgodic (policy q) lam ∧
    (Continuous (Tower.superharm q : Space → ℝ) ∧
      (∀ (i : Fin 3) (n : ℕ) (x : ℤ_[2]),
        Tower.superharm q (i, (n : ℕ∞), x) = ((1 - q) / (2 * q)) ^ n) ∧
      (∀ s : Space, ∫ y, Tower.superharm q y ∂(policy q s) ≤ Tower.superharm q s) ∧
      (∀ s : Space, s.2.1 ≠ 0 → ∫ y, Tower.superharm q y ∂(policy q s) = Tower.superharm q s) ∧
      ¬ ∃ c : ℝ, ∀ᵐ s ∂lam, Tower.superharm q s = c) ∧
    ¬ IsUniversalPolicy lam (policy q) ∧
    ¬ IsUniversalFamilyEps lam (fixedPolicyFamily lam (policy q)) ∧
    (∀ N : ℕ, ∃ Finit Fterm : Measure Space, IsProbabilityMeasure Finit ∧
      IsProbabilityMeasure Fterm ∧ Finit ≪ lam ∧ Fterm ≪ lam ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam, Finit.rnDeriv lam s ≤ C) ∧
      (∃ C : ℝ≥0, ∀ᵐ s ∂lam, Fterm.rnDeriv lam s ≤ C) ∧
      ∀ Fout : Measure Space, IsFiniteMeasure Fout →
        2 * (1 - ((1 - q) / (2 * q)) ^ N) ≤ (initialError (policy q) Fout Finit Fterm Set.univ
          + terminalError (policy q) Fout Finit Fterm Set.univ).toReal) ∧
    (∀ ν : Measure Space, IsFiniteMeasure ν → ν ≪ lam → ν.bind (policy q) = ν → ν = 0) ∧
    lam.bind (policy q) ≠ lam ∧
    (∃ ν : Measure Space, SigmaFinite ν ∧ ν ≪ lam ∧ lam ≪ ν ∧ ν.bind (policy q) = ν) ∧
    (∀ (c : Fin 5 → ℝ) (π : Kernel Space Space), (∀ k, 0 < c k) →
      IsEGFPolicy π (fun k => moves k) (fun k _ => c k) → IsUniversalPolicy lam π) := by
  have hq0 : 0 < q := by linarith
  have hR : Ergodic odometer.toMeasurableEquiv haar := ergodic_odometer
  have hno : ∀ ν : Measure Space, IsFiniteMeasure ν → ν ≪ lam → ν.bind (policy q) = ν → ν = 0 :=
    fun ν _ h1 h2 => Tower.no_invariant hR doubling_haar hq hq1 ν h1 h2
  have hF : ∀ F : GenerativeFlow Space, F.policy = policy q →
      IsEGFErgodic lam F (fun k => (moves k).toMeasurableEquiv) (Tower.weights q) := fun F h => by
    rw [moves_toMeasurableEquiv]
    exact Tower.isEGFErgodic_of_policy hR doubling_haar hq0 hq1 h
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    measurePreserving_moves, DyadicTower.moves_symm_mem, isGroupErgodic,
    DyadicTower.isEGFPolicy_policy hq0 hq1, Tower.continuous_weights q, fun _ _ => rfl,
    ⟨by linarith, Tower.le_weights (by linarith)⟩, hF, ?_,
    ⟨Tower.continuous_superharm hq hq1, fun _ _ _ => rfl, Tower.integral_superharm_le _ _ hq hq1,
      fun s hs => Tower.harmonic_superharm _ _ hq0 hq1 hs, Tower.superharm_not_const haar hq⟩,
    Tower.not_isUniversalPolicy _ _ haar hq hq1, Tower.not_isUniversalFamilyEps _ _ haar hq hq1,
    fun N => ?_, hno, fun h => IsProbabilityMeasure.ne_zero lam
      (hno lam inferInstance Measure.AbsolutelyContinuous.rfl h), ?_, fun c π hc hπ => ?_⟩
  · exact (DyadicTower.isEGFPolicy_policy hq0 hq1).isKernelErgodic (Tower.weights_pos hq0 hq1)
      ((isGroupErgodic_egfGroup_iff fun k => nonsingular_of_measurePreserving
        (Φ := (moves k).toMeasurableEquiv) (measurePreserving_moves k)).1 isGroupErgodic)
  · obtain ⟨P, Q, h1, h2, h3, h4, h5, h6, -, -, h7⟩ := Tower.exists_pair_two_mul_le_errors
      dblHomeo.toMeasurableEquiv odometer.toMeasurableEquiv haar hq hq1 N
    exact ⟨P, Q, h1, h2, h3, h4, h5, h6, h7⟩
  · exact exists_sigmaFinite_invariant hq0 hq1
  · exact DyadicTower.isUniversalPolicy_const hc hπ

open DyadicTower in
/-- **The planned numbers** (`q = 1/2`): weights `1/2` on one move and `1/8` on each of the four
others, `g = 2^{−n}` at the level `n`; the policy is not universal. -/
theorem weights_half_eighth_not_universal :
    (∀ k (s : Space), Tower.weights (1 / 2) k s = if k.val = s.1.val then 1 / 2 else 1 / 8) ∧
    (∀ (i : Fin 3) (n : ℕ) (x : ℤ_[2]), Tower.superharm (1 / 2) (i, (n : ℕ∞), x) = (1 / 2) ^ n) ∧
    ¬ IsUniversalPolicy lam (policy (1 / 2)) := by
  refine ⟨fun k s => ?_, fun i n x => ?_,
    Tower.not_isUniversalPolicy _ _ haar (by norm_num) (by norm_num)⟩
  · rw [Tower.weights]; norm_num
  · change Tower.ratio (1 / 2) ^ n = _
    rw [Tower.ratio]; norm_num

end EGF
