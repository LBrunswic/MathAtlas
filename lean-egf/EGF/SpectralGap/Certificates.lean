import EGF.SpectralGap.Operators
import EGF.SpectralGap.Relations
import EGF.SpectralGap.TorusFourier
import EGF.SpectralGap.SphereMoments
import Mathlib.Analysis.Matrix.Order

/-!
# Certificate soundness (B10, B12, B13): the Schur test and Gabber–Galil, exact LDLᵀ block certificates with a kernel-decidable checker, test functions and residuals, and the side of the gap each certifies

`def:summably_mixing` — `main.tex:262` (with the remark `main.tex:273`). Not marked here: the label
is marked in `EGF/Defs.lean` (`EGF.IsSummablyL2Mixing`). This file (target
`T-egf-sg-certificates`, DEC-298 (3), DEC-299; `references/egf-spectral-gap/SYNTHESIS.md`, "For the
Lean plan" B10, B12, B13, Q3's methods M1–M3, E's `checkTestFn`, `checkBlock`, `checkPotential`)
proves the soundness theorems that the executable estimators (`T-egf-sg-estimator-torus`,
`T-egf-sg-estimator-sphere`) call. It proves no printed statement of the paper.

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ and such that the $L^2$-mixing
> coefficients given by, […] with $H = \{\varphi \in L^2(\lambda)~|~\|\varphi\|_2 = 1 \text{ and }
> \int_{s\in \Statespace} \varphi(s)=0\}$ are summable: $\sum_{n\geq 0} \gamma_n < +\infty$.
> (`main.tex:262–268`)

> This property is in particular satisfied if the policy $\pi$ induces a Koopman operator
> $\phi \mapsto \frac{d (\phi\lambda)\pi}{d\lambda}$ on $L^2(\Statespace)$, which has a so-called
> {\it spectral gap} \cite{conze2013ergodicity}. (`main.tex:273`)

## What is proved (no `sorry`), and the side of each bound

| | |
|---|---|
| `tsum_sq_le_of_schur`, `schur_test_dominated`, `schurOp`, `norm_schurOp_apply_le`, `norm_schurOp_le`, `norm_le_of_schur_domination`, `normGap_of_schur_domination`, `schur_test_quadratic` | (1) B10, M3, **upper bound on `‖T‖`** (`NormGap T ρ`, a lower bound `1 − ρ` on the two-sided gap): `K ≥ 0` symmetric, `φ > 0`, `Kφ ≤ ρφ` ⇒ the kernel operator, and every operator it dominates entrywise, has norm `≤ ρ` |
| `tsum_tsum_le_of_gabberGalil`, `gabberGalil_quadratic` | (1) Gabber–Galil: `L(x,y)L(y,x) = 1`, `∑_y K(x,y)L(x,y) ≤ ρ` ⇒ `∑∑ K‖g_x‖‖g_y‖ ≤ ρ‖g‖²` (upper bound on the quadratic form of `|g|`) |
| `posSemidef_map_of_LDLt`, `ldltCheckWith(_sound)`, `ldltCheck(_sound)`, `posSemidef_ratCast_of_LDLt`, `ldltCheck_example(_wrong)` | (2) B12, M2: `M = L·diag(d)·Lᵀ`, `d ≥ 0` over any commutative ring mapped to `ℝ` ⇒ `M` PSD over `ℝ`; the checker is a `Bool`, decided by `decide +kernel` |
| `blockBound(With)`, `blockBound_abs`, `blockBound_one`, `re_inner_le_of_blockBound(With)`, `blockBound_example` | (2) **upper bound on the block's quadratic form** `vᵀBv ≤ c·vᵀGv`: a lower bound on the one-sided gap **of that block only**; `Re⟪Tf, f⟫ ≤ c‖f‖²` on the real span of the block |
| `abs_dotProduct_mulVec_le_frobenius`, `dotProduct_mulVec_le_of_frobenius(_gram)` | (2) perturbation `λ_max(B) ≤ λ_max(B̃) + ‖B − B̃‖_F`, as quadratic forms (`[D]`, proved) |
| `rayleigh_le_norm`, `le_norm_of_re_inner_ge`, `not_oneSidedGap_of_lt`, `not_normGap_of_lt`, `norm_pow_apply_div_le`, `le_norm_pow_of_norm_pow_apply_ge`, `not_powContraction_of_lt`, `sub_le_norm_of_residual(')` | (3) B13, M1, **lower bound on `‖T‖`, `‖Tᵐ‖`**: a Rayleigh value `v` refutes N1 and N2 below `v`; `‖Tᵐx‖ ≥ v‖x‖` refutes N3 at that `m`; a residual `‖(T − z)g‖ ≤ τ‖g‖` gives `‖z‖ − τ ≤ ‖T‖` and refutes N2 only |
| `not_spectralRadiusLt_of_rayleigh_of_isSelfAdjoint`, `…_of_residual_of_isSelfAdjoint`, `nilpotentWitness_spectralRadiusLt`, `rayleigh_nilpotentWitness`, `residual_nilpotentWitness` | (3) for self-adjoint `T` both bound the spectral radius from below; **for a non-normal `T` neither does**: a nilpotent `T` (radius `0`), Rayleigh value `2/5`, residual bound `1/2 − 1/4` |
| `re_inner_torusTestFn`, `torusTestFn_le_norm`, `not_oneSidedGap_torusTestFn`, `not_normGap_torusTestFn` | (3) `𝕋^d`, zero translations: a rational test polynomial gives `‖P₀‖ ≥ v = form/normSq`, refuting N1 and N2 below `v` (`T-egf-sg-estimator-torus` (5)) |
| `norm_markovOp₀_minimalMoves_ge(_seven_eighths)`, `not_normGap_minimalMoves`, `not_oneSidedGap_minimalMoves`, `not_spectralRadiusLt_minimalMoves(_seven_eighths)` | EGF's minimal four moves, `b = 0`, weights `1/4`: `‖P₀‖ ≥ 3/4` (unit cross) and `≥ 7/8` (the eight neighbours of `0`); the family is symmetric, so the spectral radius too |

## Hypothesis checklist

| roadmap / SYNTHESIS (the paper states none of these) | here |
|---|---|
| (1) "a countable `ι`" | ⚠ weakened: any index type |
| (1) `0 ≤ K`, `K` symmetric, `0 < φ`, `∑' y, K x y φ y ≤ ρ φ x` (summable) | ✓ carried; ⚠ strengthened for `‖schurOp‖ ≤ ρ` only: `[Nonempty ι]`, needed (`not_norm_schurOp_le_of_isEmpty`) |
| (2) "an ordered field `K`", `ι : K →+* ℝ` order-preserving | ⚠ weakened: any commutative ring, a `Bool` sign test sound for `ι` |
| (3) `x ≠ 0` (Rayleigh) | ⚠ weakened: `rayleigh_le_norm` holds for every `x`; `x ≠ 0` is used only to turn a test value into a bound (`le_norm_of_re_inner_ge`) |
| (3) `‖g‖ = 1` (residual) | ✓ carried; also the unnormalized form `g ≠ 0` (`sub_le_norm_of_residual'`) |
| weights | constant real weights wherever `markovOp₀` appears |

## SCOPE (disclosed)

No `sorry`. `def:summably_mixing` is not marked. **Sides** (Q3): (1) a lower bound on the two-sided
gap; (2) a lower bound on the one-sided gap of a finite block only (no tail theorem is formalized);
(3) a lower bound on `‖T‖`, which by itself refutes only N2. Per method: a Rayleigh (test) value
refutes N1 and N2; a test of `‖Tᵐx‖` refutes N3 at that `m`; a residual refutes N2 only; the
spectral radius only for self-adjoint `T`. The other implications fail in general:
`EGF.oneSidedGap_neg_one` (`‖−1‖ = 1`, residual `0` at `z = −1`, yet `OneSidedGap (−1) (−1)`) and
`nilpotentWitness` (Rayleigh value `2/5`, residual bound `1/4`, yet `T² = 0`: N3 at `m = 2` and a
Gelfand radius `< r` for every `r > 0`). The roadmap's example: for `{S, T}`, `‖P₀‖ = 1` (`EGF.norm_markovOp₀_twoMoves_eq_one`) while
`r(P₀) < 1` (`EGF.spectralRadiusLt_twoMoves`, `EGF/SpectralGap/CitedConzeGuivarch.lean`); the
nilpotent witness is a finite-dimensional instance of the phenomenon.
Translation-uniform bounds on `𝕋^d` need the domination lemma
(`T-egf-sg-torus-domination`), not used: the torus bounds are at `b = 0`. Nothing ported from
GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-sg-certificates` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory Filter Matrix
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

noncomputable section

/-! ## (1) B10: the Schur test and the Gabber–Galil lemma

Every statement holds for any nonnegative symmetric kernel `K` on any index set. The intended use
(not formalized here): on `𝕋^d` in Fourier coordinates, `K(m, k) = ∑_{i : Aᵢ⁻ᵀm = k} αᵢ` for
constant weights `αᵢ ≥ 0`, symmetric when the family is closed under inverses with equal weights,
and it dominates the Markov operator with any translations (`T-egf-sg-torus-domination`). -/

section Schur

variable {ι : Type*}

/-- **AM–GM with a pair of reciprocal weights** in `ℝ≥0`: `s r = 1` gives
`2uv ≤ s u² + r v²`. -/
theorem two_mul_le_add_of_mul_eq_one_nnreal {s r : ℝ≥0} (h : s * r = 1) (u v : ℝ≥0) :
    2 * u * v ≤ s * u ^ 2 + r * v ^ 2 := by
  have hsr : (s : ℝ) * r = 1 := by exact_mod_cast h
  have key : (r : ℝ) * ((s : ℝ) * u - v) ^ 2 =
      s * u ^ 2 * ((s : ℝ) * r) - 2 * u * v * ((s : ℝ) * r) + r * v ^ 2 := by ring
  rw [hsr] at key
  have : 0 ≤ (r : ℝ) * ((s : ℝ) * u - v) ^ 2 := mul_nonneg r.2 (sq_nonneg _)
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith

/-- **Cauchy–Schwarz for sums in `ℝ≥0∞`** of finite terms: `r² ≤ fg` termwise gives
`(∑ r)² ≤ (∑ f)(∑ g)`, with no summability condition. -/
theorem tsum_coe_sq_le_mul {r f g : ι → ℝ≥0} (h : ∀ i, r i ^ 2 ≤ f i * g i) :
    (∑' i, (r i : ℝ≥0∞)) ^ 2 ≤ (∑' i, (f i : ℝ≥0∞)) * ∑' i, (g i : ℝ≥0∞) := by
  classical
  have hr : ∑' i, (r i : ℝ≥0∞) = ⨆ s : Finset ι, ∑ i ∈ s, (r i : ℝ≥0∞) :=
    ENNReal.tsum_eq_iSup_sum
  rw [sq, hr, ENNReal.iSup_mul]
  refine iSup_le fun s => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  have h1 : (∑ i ∈ s, (r i : ℝ≥0∞)) * ∑ i ∈ t, (r i : ℝ≥0∞) ≤
      (∑ i ∈ s ∪ t, (r i : ℝ≥0∞)) ^ 2 := by
    rw [sq]
    gcongr
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have h2 : (∑ i ∈ s ∪ t, (r i : ℝ≥0∞)) ^ 2 ≤
      (∑ i ∈ s ∪ t, (f i : ℝ≥0∞)) * ∑ i ∈ s ∪ t, (g i : ℝ≥0∞) := by
    have := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s ∪ t) (r := r) (f := f) (g := g)
      (fun i _ => zero_le) (fun i _ => zero_le) (fun i _ => h i)
    exact_mod_cast this
  exact h1.trans (h2.trans (mul_le_mul' (ENNReal.sum_le_tsum _) (ENNReal.sum_le_tsum _)))

/-- **The Gabber–Galil lemma, in `ℝ≥0∞`** (`pardo2018cone` Lemma 4.1; `hoory2006expander` §8):
for a symmetric kernel `K ≥ 0` and a pair function `L` with `L(x,y) L(y,x) = 1` and
`∑_y K(x,y) L(x,y) ≤ ρ` for every `x`, every `a ≥ 0` has `∑∑ K(x,y) a_x a_y ≤ ρ ∑ a_x²`.
**Upper bound** on the quadratic form of `K` on nonnegative vectors. (For a self-adjoint kernel
operator this would bound `‖K‖` through `norm_eq_iSup_rayleighQuotient`; not formalized here: the
operator bound proved here is the Schur form, `norm_schurOp_le`.) -/
theorem tsum_tsum_le_of_gabberGalil {K L : ι → ι → ℝ≥0} (hK : ∀ x y, K x y = K y x)
    (hL : ∀ x y, L x y * L y x = 1) {ρ : ℝ≥0∞}
    (hKL : ∀ x, ∑' y, (K x y : ℝ≥0∞) * L x y ≤ ρ) (a : ι → ℝ≥0) :
    ∑' x, ∑' y, (K x y : ℝ≥0∞) * a x * a y ≤ ρ * ∑' x, (a x : ℝ≥0∞) ^ 2 := by
  have hpt : ∀ x y, 2 * ((K x y : ℝ≥0∞) * a x * a y) ≤
      (K x y : ℝ≥0∞) * L x y * (a x : ℝ≥0∞) ^ 2 + (K x y : ℝ≥0∞) * L y x * (a y : ℝ≥0∞) ^ 2 := by
    intro x y
    have h := mul_le_mul_right (two_mul_le_add_of_mul_eq_one_nnreal (hL x y) (a x) (a y)) (K x y)
    have h' : (((K x y * (2 * a x * a y) : ℝ≥0)) : ℝ≥0∞) ≤
        ((K x y * (L x y * a x ^ 2 + L y x * a y ^ 2) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast h
    push_cast at h'
    calc 2 * ((K x y : ℝ≥0∞) * a x * a y) = (K x y : ℝ≥0∞) * (2 * a x * a y) := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  have h1 : ∑' x, ∑' y, (K x y : ℝ≥0∞) * L x y * (a x : ℝ≥0∞) ^ 2 ≤
      ρ * ∑' x, (a x : ℝ≥0∞) ^ 2 := by
    calc ∑' x, ∑' y, (K x y : ℝ≥0∞) * L x y * (a x : ℝ≥0∞) ^ 2
        = ∑' x, (∑' y, (K x y : ℝ≥0∞) * L x y) * (a x : ℝ≥0∞) ^ 2 := by
          congr 1; funext x; rw [ENNReal.tsum_mul_right]
      _ ≤ ∑' x, ρ * (a x : ℝ≥0∞) ^ 2 :=
          ENNReal.tsum_le_tsum fun x => mul_le_mul_left (hKL x) _
      _ = _ := ENNReal.tsum_mul_left
  have h2 : ∑' x, ∑' y, (K x y : ℝ≥0∞) * L y x * (a y : ℝ≥0∞) ^ 2 ≤
      ρ * ∑' x, (a x : ℝ≥0∞) ^ 2 := by
    rw [ENNReal.tsum_comm]
    calc ∑' y, ∑' x, (K x y : ℝ≥0∞) * L y x * (a y : ℝ≥0∞) ^ 2
        = ∑' y, (∑' x, (K y x : ℝ≥0∞) * L y x) * (a y : ℝ≥0∞) ^ 2 := by
          congr 1; funext y; rw [← ENNReal.tsum_mul_right]; congr 1; funext x; rw [hK]
      _ ≤ ∑' y, ρ * (a y : ℝ≥0∞) ^ 2 :=
          ENNReal.tsum_le_tsum fun y => mul_le_mul_left (hKL y) _
      _ = _ := ENNReal.tsum_mul_left
  have h3 : 2 * ∑' x, ∑' y, (K x y : ℝ≥0∞) * a x * a y ≤ 2 * (ρ * ∑' x, (a x : ℝ≥0∞) ^ 2) := by
    calc 2 * ∑' x, ∑' y, (K x y : ℝ≥0∞) * a x * a y
        = ∑' x, ∑' y, 2 * ((K x y : ℝ≥0∞) * a x * a y) := by
          rw [← ENNReal.tsum_mul_left]; congr 1; funext x; rw [← ENNReal.tsum_mul_left]
      _ ≤ ∑' x, ∑' y, ((K x y : ℝ≥0∞) * L x y * (a x : ℝ≥0∞) ^ 2 +
            (K x y : ℝ≥0∞) * L y x * (a y : ℝ≥0∞) ^ 2) :=
          ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => hpt x y
      _ = ∑' x, ∑' y, (K x y : ℝ≥0∞) * L x y * (a x : ℝ≥0∞) ^ 2 +
            ∑' x, ∑' y, (K x y : ℝ≥0∞) * L y x * (a y : ℝ≥0∞) ^ 2 := by
          rw [← ENNReal.tsum_add]; congr 1; funext x; rw [ENNReal.tsum_add]
      _ ≤ ρ * ∑' x, (a x : ℝ≥0∞) ^ 2 + ρ * ∑' x, (a x : ℝ≥0∞) ^ 2 := add_le_add h1 h2
      _ = 2 * (ρ * ∑' x, (a x : ℝ≥0∞) ^ 2) := by rw [two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h3

/-- **The Schur test, in `ℝ≥0∞`**: for a symmetric kernel `K ≥ 0` and a positive potential `φ` with
`∑_y K(x,y) φ_y ≤ ρ φ_x` for every `x`, the kernel operator maps `a ≥ 0` to `Ka` with
`∑_x (Ka)_x² ≤ ρ² ∑ a²`. **Upper bound** `ρ` on the norm of the kernel operator. -/
theorem tsum_sq_le_of_schur {K : ι → ι → ℝ≥0} (hK : ∀ x y, K x y = K y x) {φ : ι → ℝ≥0}
    (hφ : ∀ x, φ x ≠ 0) {ρ : ℝ≥0∞} (hKφ : ∀ x, ∑' y, (K x y : ℝ≥0∞) * φ y ≤ ρ * φ x)
    (a : ι → ℝ≥0) :
    ∑' x, (∑' y, (K x y : ℝ≥0∞) * a y) ^ 2 ≤ ρ ^ 2 * ∑' y, (a y : ℝ≥0∞) ^ 2 := by
  set C : ι → ℝ≥0∞ := fun x => ∑' y, (K x y : ℝ≥0∞) * ((a y ^ 2 / φ y : ℝ≥0) : ℝ≥0∞) with hC
  have hCS : ∀ x, (∑' y, (K x y : ℝ≥0∞) * a y) ^ 2 ≤ ρ * φ x * C x := by
    intro x
    have := tsum_coe_sq_le_mul (r := fun y => K x y * a y) (f := fun y => K x y * φ y)
      (g := fun y => K x y * (a y ^ 2 / φ y)) (fun y => le_of_eq (by
        field_simp [hφ y]))
    push_cast at this
    exact this.trans (mul_le_mul_left (hKφ x) _)
  have hsum : ∑' x, (φ x : ℝ≥0∞) * C x ≤ ρ * ∑' y, (a y : ℝ≥0∞) ^ 2 := by
    calc ∑' x, (φ x : ℝ≥0∞) * C x
        = ∑' x, ∑' y, (φ x : ℝ≥0∞) * ((K x y : ℝ≥0∞) * ((a y ^ 2 / φ y : ℝ≥0) : ℝ≥0∞)) := by
          congr 1; funext x; rw [hC, ENNReal.tsum_mul_left]
      _ = ∑' y, (∑' x, (K y x : ℝ≥0∞) * φ x) * ((a y ^ 2 / φ y : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.tsum_comm]; congr 1; funext y; rw [← ENNReal.tsum_mul_right]
          congr 1; funext x; rw [hK]; ring
      _ ≤ ∑' y, ρ * φ y * ((a y ^ 2 / φ y : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.tsum_le_tsum fun y => mul_le_mul_left (hKφ y) _
      _ = ∑' y, ρ * (a y : ℝ≥0∞) ^ 2 := by
          congr 1; funext y
          rw [mul_assoc, ← ENNReal.coe_mul, mul_div_cancel₀ _ (hφ y)]
          push_cast; ring
      _ = _ := ENNReal.tsum_mul_left
  calc ∑' x, (∑' y, (K x y : ℝ≥0∞) * a y) ^ 2 ≤ ∑' x, ρ * ((φ x : ℝ≥0∞) * C x) :=
        ENNReal.tsum_le_tsum fun x => (hCS x).trans_eq (mul_assoc _ _ _)
    _ = ρ * ∑' x, (φ x : ℝ≥0∞) * C x := ENNReal.tsum_mul_left
    _ ≤ ρ * (ρ * ∑' y, (a y : ℝ≥0∞) ^ 2) := mul_le_mul_right hsum _
    _ = _ := by ring

/-- `ofReal (∑' f) ≤ ∑' ofReal f` for nonnegative real `f`, summable or not. -/
theorem ofReal_tsum_le_tsum_ofReal {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (∑' i, f i) ≤ ∑' i, ENNReal.ofReal (f i) := by
  by_cases hs : Summable f
  · rw [ENNReal.ofReal_tsum_of_nonneg hf hs]
  · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
    exact zero_le

/-- A nonnegative real family whose `ℝ≥0∞` sum is finite is summable. -/
theorem summable_of_tsum_ofReal_ne_top {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∑' i, ENNReal.ofReal (f i) ≠ ⊤) : Summable f := by
  have hs : Summable fun i => (f i).toNNReal := ENNReal.tsum_coe_ne_top_iff_summable.1 h
  have := NNReal.summable_coe.2 hs
  simpa only [Real.coe_toNNReal _ (hf _)] using this

/-- From an `ℝ≥0∞` bound to a real one: `∑' ofReal f ≤ ofReal C` gives `f` summable and
`∑' f ≤ C`. -/
theorem tsum_le_of_tsum_ofReal_le {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal C) : Summable f ∧ ∑' i, f i ≤ C := by
  have hs := summable_of_tsum_ofReal_ne_top hf (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs] at h
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 h

/-- From an `ℝ≥0∞` bound on a double sum to the real double sum (inner and outer sums
summable). -/
theorem tsum_tsum_le_of_tsum_tsum_ofReal_le {F : ι → ι → ℝ} (hF : ∀ x y, 0 ≤ F x y) {C : ℝ}
    (hC : 0 ≤ C) (h : ∑' x, ∑' y, ENNReal.ofReal (F x y) ≤ ENNReal.ofReal C) :
    ∑' x, ∑' y, F x y ≤ C := by
  have hin : ∀ x, Summable (F x) := fun x => summable_of_tsum_ofReal_ne_top (hF x)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum x).trans h))
  have h' : ∑' x, ENNReal.ofReal (∑' y, F x y) ≤ ENNReal.ofReal C := by
    refine le_trans (le_of_eq ?_) h
    congr 1; funext x; exact ENNReal.ofReal_tsum_of_nonneg (hF x) (hin x)
  exact (tsum_le_of_tsum_ofReal_le (fun x => tsum_nonneg (hF x)) hC h').2

end Schur

section SchurLp

variable {ι : Type*} {𝕜 : Type*} [RCLike 𝕜]

/-- `∑' ofReal ‖g_y‖² = ofReal ‖g‖²` on `ℓ²`. -/
theorem tsum_ofReal_norm_sq_lp (g : lp (fun _ : ι => 𝕜) 2) :
    ∑' y, ENNReal.ofReal ‖g y‖ ^ 2 = ENNReal.ofReal (‖g‖ ^ 2) := by
  have hs := lp.hasSum_norm (p := 2) (by norm_num) g
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]
  congr 1; funext y; rw [ENNReal.ofReal_pow (norm_nonneg _)]

variable {K : ι → ι → ℝ} {φ : ι → ℝ} {ρ : ℝ}

/-- **The Schur test in `ℝ≥0∞` with real data**: under the real Schur hypotheses,
`∑_x (∑_y K(x,y) a_y)² ≤ ρ² ∑ a_y²` for every real `a` (read through `ofReal`). **Upper bound**. -/
theorem schur_ennreal (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) (a : ι → ℝ) :
    ∑' x, (∑' y, ENNReal.ofReal (K x y) * ENNReal.ofReal (a y)) ^ 2 ≤
      ENNReal.ofReal ρ ^ 2 * ∑' y, ENNReal.ofReal (a y) ^ 2 := by
  refine tsum_sq_le_of_schur (K := fun x y => (K x y).toNNReal) (φ := fun x => (φ x).toNNReal)
    (fun x y => by rw [hKs]) (fun x => by simpa using hφ x) (fun x => ?_) (fun y => (a y).toNNReal)
  have hρ : 0 ≤ ρ := by
    have h0 : 0 ≤ ∑' y, K x y * φ y := tsum_nonneg fun y => mul_nonneg (hK0 x y) (hφ y).le
    exact le_of_mul_le_mul_right (by simpa using h0.trans (hKφ x)) (hφ x)
  calc ∑' y, ((K x y).toNNReal : ℝ≥0∞) * ((φ y).toNNReal : ℝ≥0∞)
      = ∑' y, ENNReal.ofReal (K x y * φ y) := by
        congr 1; funext y; rw [ENNReal.ofReal_mul (hK0 x y)]; rfl
    _ = ENNReal.ofReal (∑' y, K x y * φ y) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hK0 x y) (hφ y).le) (hs x)).symm
    _ ≤ ENNReal.ofReal (ρ * φ x) := ENNReal.ofReal_le_ofReal (hKφ x)
    _ = _ := by rw [ENNReal.ofReal_mul hρ]; rfl

/-- **The Schur test on `ℓ²`** (B10), pointwise form: under the Schur hypotheses every function
`h` dominated by `K|g|` (`‖h x‖ ≤ ∑' y, K x y ‖g y‖`) is in `ℓ²` with `∑' ‖h x‖² ≤ ρ² ‖g‖²`. -/
theorem schur_test_dominated (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) (g : lp (fun _ : ι => 𝕜) 2) {h : ι → 𝕜}
    (hh : ∀ x, ‖h x‖ ≤ ∑' y, K x y * ‖g y‖) :
    Memℓp h 2 ∧ ∑' x, ‖h x‖ ^ 2 ≤ ρ ^ 2 * ‖g‖ ^ 2 := by
  have hE : ∑' x, ENNReal.ofReal (‖h x‖ ^ 2) ≤ ENNReal.ofReal (ρ ^ 2 * ‖g‖ ^ 2) := by
    calc ∑' x, ENNReal.ofReal (‖h x‖ ^ 2)
        ≤ ∑' x, (∑' y, ENNReal.ofReal (K x y) * ENNReal.ofReal ‖g y‖) ^ 2 := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _)]
          gcongr
          refine (ENNReal.ofReal_le_ofReal (hh x)).trans ?_
          refine (ofReal_tsum_le_tsum_ofReal fun y => mul_nonneg (hK0 x y) (norm_nonneg _)).trans
            (le_of_eq ?_)
          congr 1; funext y; exact ENNReal.ofReal_mul (hK0 x y)
      _ ≤ ENNReal.ofReal ρ ^ 2 * ∑' y, ENNReal.ofReal ‖g y‖ ^ 2 :=
          schur_ennreal hK0 hKs hφ hs hKφ fun y => ‖g y‖
      _ ≤ ENNReal.ofReal (ρ ^ 2 * ‖g‖ ^ 2) := by
          rw [tsum_ofReal_norm_sq_lp, ENNReal.ofReal_mul (sq_nonneg _)]
          gcongr
          rcases le_or_gt 0 ρ with hρ | hρ
          · rw [ENNReal.ofReal_pow hρ]
          · rw [ENNReal.ofReal_of_nonpos hρ.le]; simp
  have := tsum_le_of_tsum_ofReal_le (fun x => sq_nonneg ‖h x‖) (by positivity) hE
  refine ⟨memℓp_gen ?_, this.2⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this.1

/-- Under the Schur hypotheses, `y ↦ K(x,y)‖g_y‖` is summable for every `x`. -/
theorem schur_summable_norm (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) (g : lp (fun _ : ι => 𝕜) 2) (x : ι) :
    Summable fun y => K x y * ‖g y‖ := by
  have hb := schur_ennreal hK0 hKs hφ hs hKφ fun y => ‖g y‖
  have hfin : ENNReal.ofReal ρ ^ 2 * ∑' y, ENNReal.ofReal ‖g y‖ ^ 2 ≠ ⊤ := by
    rw [tsum_ofReal_norm_sq_lp]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hx : (∑' y, ENNReal.ofReal (K x y) * ENNReal.ofReal ‖g y‖) ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top hfin ((ENNReal.le_tsum x).trans hb)
  have hx' : ∑' y, ENNReal.ofReal (K x y) * ENNReal.ofReal ‖g y‖ ≠ ⊤ := fun h =>
    hx (by rw [h]; simp)
  refine summable_of_tsum_ofReal_ne_top (fun y => mul_nonneg (hK0 x y) (norm_nonneg _)) ?_
  rwa [tsum_congr fun y => ENNReal.ofReal_mul (hK0 x y)]

/-- On a nonempty index set the Schur constant is nonnegative. -/
theorem schur_rho_nonneg [Nonempty ι] (hK0 : ∀ x y, 0 ≤ K x y) (hφ : ∀ x, 0 < φ x)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) : 0 ≤ ρ := by
  obtain ⟨x⟩ := ‹Nonempty ι›
  have h0 : 0 ≤ ∑' y, K x y * φ y := tsum_nonneg fun y => mul_nonneg (hK0 x y) (hφ y).le
  exact le_of_mul_le_mul_right (by simpa using h0.trans (hKφ x)) (hφ x)

/-- **The Schur bound for one vector**: an `h ∈ ℓ²` dominated by `K|g|` has `‖h‖ ≤ ρ‖g‖`
(`0 ≤ ρ`). **Upper bound**. -/
theorem norm_le_of_schur_dominated (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) (hρ : 0 ≤ ρ) (g h : lp (fun _ : ι => 𝕜) 2)
    (hh : ∀ x, ‖h x‖ ≤ ∑' y, K x y * ‖g y‖) : ‖h‖ ≤ ρ * ‖g‖ := by
  have := (schur_test_dominated hK0 hKs hφ hs hKφ g hh).2
  refine lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg hρ (norm_nonneg _)) ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [mul_pow]
  exact this

/-- The kernel applied to a function: `x ↦ ∑' y, K(x,y) g_y`. -/
def schurApply (K : ι → ι → ℝ) (g : ι → 𝕜) (x : ι) : 𝕜 := ∑' y, (K x y : 𝕜) * g y

/-- Under the Schur hypotheses the kernel sums of an `ℓ²` vector converge absolutely. -/
theorem summable_schurApply (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) (g : lp (fun _ : ι => 𝕜) 2) (x : ι) :
    Summable fun y => (K x y : 𝕜) * g y := by
  refine Summable.of_norm_bounded (schur_summable_norm hK0 hKs hφ hs hKφ g x) fun y => ?_
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hK0 x y)]

/-- `‖(Kg)_x‖ ≤ ∑' y, K(x,y)‖g_y‖`. -/
theorem norm_schurApply_le (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) (g : lp (fun _ : ι => 𝕜) 2) (x : ι) :
    ‖schurApply K (g : ι → 𝕜) x‖ ≤ ∑' y, K x y * ‖g y‖ := by
  have hn : ∀ y, ‖(K x y : 𝕜) * g y‖ = K x y * ‖g y‖ := fun y => by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hK0 x y)]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr hn)
  simpa only [hn] using schur_summable_norm hK0 hKs hφ hs hKφ g x

/-- **The kernel operator** `g ↦ (x ↦ ∑' y, K(x,y) g_y)` on `ℓ²(ι; 𝕜)`, under the Schur
hypotheses (B10). Its norm is at most `ρ` (`norm_schurOp_le`). -/
def schurOp (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) :
    lp (fun _ : ι => 𝕜) 2 →L[𝕜] lp (fun _ : ι => 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨schurApply K (g : ι → 𝕜),
        (schur_test_dominated hK0 hKs hφ hs hKφ g (norm_schurApply_le hK0 hKs hφ hs hKφ g)).1⟩
      map_add' := fun g h => by
        refine lp.ext (funext fun x => ?_)
        change schurApply K (⇑(g + h)) x = schurApply K g x + schurApply K h x
        simp only [schurApply, lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_schurApply hK0 hKs hφ hs hKφ g x).tsum_add
          (summable_schurApply hK0 hKs hφ hs hKφ h x)
      map_smul' := fun c g => by
        refine lp.ext (funext fun x => ?_)
        change schurApply K (⇑(c • g)) x = c * schurApply K g x
        simp only [schurApply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [← tsum_mul_left]
        exact tsum_congr fun y => by ring }
    (max ρ 0) fun g => norm_le_of_schur_dominated hK0 hKs hφ hs
      (fun x => (hKφ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hφ x).le))
      (le_max_right _ _) g _ (norm_schurApply_le hK0 hKs hφ hs hKφ g)

/-- `(Kg)_x = ∑' y, K(x,y) g_y`. -/
theorem schurOp_apply (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) (g : lp (fun _ : ι => 𝕜) 2) (x : ι) :
    schurOp hK0 hKs hφ hs hKφ g x = ∑' y, (K x y : 𝕜) * g y := rfl

/-- **The Schur test, operator form** (B10): the kernel operator has norm `≤ ρ`. **Upper bound**
on the norm. -/
theorem norm_schurOp_le [Nonempty ι] (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) :
    ‖(schurOp (𝕜 := 𝕜) hK0 hKs hφ hs hKφ)‖ ≤ ρ := by
  refine (LinearMap.mkContinuous_norm_le _ (le_max_right _ _) _).trans (le_of_eq ?_)
  exact max_eq_left (schur_rho_nonneg hK0 hφ hKφ)

/-- On an empty index set every vector of `ℓ²` has norm `0`. -/
theorem norm_lp_eq_zero_of_isEmpty [IsEmpty ι] (g : lp (fun _ : ι => 𝕜) 2) : ‖g‖ = 0 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) g
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_empty] at h
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h

/-- **The kernel operator is bounded by `ρ`, vector by vector** (B10, the roadmap's "bounded by
`ρ`" read as `‖Kg‖ ≤ ρ‖g‖`): no hypothesis on `ι`. **Upper bound**. -/
theorem norm_schurOp_apply_le (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) (g : lp (fun _ : ι => 𝕜) 2) :
    ‖schurOp hK0 hKs hφ hs hKφ g‖ ≤ ρ * ‖g‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [norm_lp_eq_zero_of_isEmpty, norm_lp_eq_zero_of_isEmpty, mul_zero]
  · exact norm_le_of_schur_dominated hK0 hKs hφ hs hKφ (schur_rho_nonneg hK0 hφ hKφ) g _
      (norm_schurApply_le hK0 hKs hφ hs hKφ g)

/-- **`[Nonempty ι]` cannot be dropped from `norm_schurOp_le`**: on an empty index set every
hypothesis holds for every `ρ`, and `‖schurOp‖ ≤ ρ` fails for `ρ < 0` (the operator-norm reading
of the roadmap's "bounded by `ρ`" needs `ι` nonempty, or `0 ≤ ρ`). -/
theorem not_norm_schurOp_le_of_isEmpty [IsEmpty ι] (hK0 : ∀ x y, 0 ≤ K x y)
    (hKs : ∀ x y, K x y = K y x) (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) (hρ : ρ < 0) :
    ¬ ‖(schurOp (𝕜 := 𝕜) hK0 hKs hφ hs hKφ)‖ ≤ ρ := fun h =>
  absurd ((norm_nonneg _).trans h) (not_le.2 hρ)

/-- **Every operator of `ℓ²(ι)` dominated entrywise by a Schur kernel has norm `≤ ρ`** (B10, M3):
`‖(Tg)_x‖ ≤ ∑' y, K(x,y)‖g_y‖` for all `g`, `x`. **Upper bound** on `‖T‖`, i.e. `NormGap T ρ`, a
lower bound `1 − ρ` on the two-sided gap. This is the form meant for the torus estimator (in
Fourier coordinates an affine Markov operator with any translations is dominated by the kernel of
its linear parts: `T-egf-sg-torus-domination`, not proved here). `[Nonempty ι]` makes `ρ ≥ 0`. -/
theorem norm_le_of_schur_domination [Nonempty ι] (hK0 : ∀ x y, 0 ≤ K x y)
    (hKs : ∀ x y, K x y = K y x) (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x)
    (T : lp (fun _ : ι => 𝕜) 2 →L[𝕜] lp (fun _ : ι => 𝕜) 2)
    (hT : ∀ g x, ‖T g x‖ ≤ ∑' y, K x y * ‖g y‖) : ‖T‖ ≤ ρ := by
  have hρ := schur_rho_nonneg hK0 hφ hKφ
  exact T.opNorm_le_bound hρ fun g =>
    norm_le_of_schur_dominated hK0 hKs hφ hs hKφ hρ g (T g) (hT g)

/-- **`NormGap` from a Schur certificate through an isometry onto `ℓ²`** (B10, M3): if
`F : E ≃ₗᵢ ℓ²(ι)` (for instance `EGF.torusFourierEquiv₀`, `L²₀(𝕋^d) ≅ ℓ²(ℤ^d ∖ 0)`) carries `T`
to an operator dominated by a Schur kernel, then `NormGap T ρ`: **upper bound** `ρ` on `‖T‖`. -/
theorem normGap_of_schur_domination [Nonempty ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (F : E ≃ₗᵢ[𝕜] lp (fun _ : ι => 𝕜) 2) (T : E →L[𝕜] E)
    (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x) (hφ : ∀ x, 0 < φ x)
    (hs : ∀ x, Summable fun y => K x y * φ y) (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x)
    (hT : ∀ f x, ‖F (T f) x‖ ≤ ∑' y, K x y * ‖F f y‖) : NormGap T ρ := by
  have hρ := schur_rho_nonneg hK0 hφ hKφ
  refine T.opNorm_le_bound hρ fun f => ?_
  have := norm_le_of_schur_dominated hK0 hKs hφ hs hKφ hρ (F f) (F (T f)) (hT f)
  simpa only [LinearIsometryEquiv.norm_map] using this

/-- **The Gabber–Galil lemma on `ℓ²`** (`pardo2018cone` Lemma 4.1 with the reader's remark `[P]`
that `|g|` may replace `g`): `K ≥ 0` symmetric, `L > 0` with `L(x,y)L(y,x) = 1`, and
`∑' y, K(x,y)L(x,y) ≤ ρ` (summable) for every `x` give `∑∑ K(x,y)‖g_x‖‖g_y‖ ≤ ρ‖g‖²`.
**Upper bound** on the quadratic form of `|g|`. The Schur test is the case
`L(x,y) = φ_y/φ_x`. -/
theorem gabberGalil_quadratic (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    {L : ι → ι → ℝ} (hL0 : ∀ x y, 0 < L x y) (hL : ∀ x y, L x y * L y x = 1)
    (hs : ∀ x, Summable fun y => K x y * L x y) (hKL : ∀ x, ∑' y, K x y * L x y ≤ ρ)
    (g : lp (fun _ : ι => 𝕜) 2) :
    ∑' x, ∑' y, K x y * ‖g x‖ * ‖g y‖ ≤ ρ * ‖g‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨x₀⟩⟩
  · have hg : ‖g‖ ^ 2 = 0 := by
      have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) g
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_empty] at this
      exact this
    rw [hg, mul_zero, tsum_empty]
  have hρ : 0 ≤ ρ :=
    (tsum_nonneg fun y => mul_nonneg (hK0 x₀ y) (hL0 x₀ y).le).trans (hKL x₀)
  refine tsum_tsum_le_of_tsum_tsum_ofReal_le
    (fun x y => mul_nonneg (mul_nonneg (hK0 x y) (norm_nonneg _)) (norm_nonneg _)) (by positivity) ?_
  have hE := tsum_tsum_le_of_gabberGalil (K := fun x y => (K x y).toNNReal)
    (L := fun x y => (L x y).toNNReal) (ρ := ENNReal.ofReal ρ) (fun x y => by rw [hKs])
    (fun x y => by rw [← Real.toNNReal_mul (hL0 x y).le, hL x y, Real.toNNReal_one])
    (fun x => ?_) (fun y => (‖g y‖).toNNReal)
  · calc ∑' x, ∑' y, ENNReal.ofReal (K x y * ‖g x‖ * ‖g y‖)
        = ∑' x, ∑' y, ((K x y).toNNReal : ℝ≥0∞) * ((‖g x‖).toNNReal : ℝ≥0∞) *
            ((‖g y‖).toNNReal : ℝ≥0∞) := by
          refine tsum_congr fun x => tsum_congr fun y => ?_
          rw [ENNReal.ofReal_mul (mul_nonneg (hK0 x y) (norm_nonneg _)),
            ENNReal.ofReal_mul (hK0 x y)]
          rfl
      _ ≤ ENNReal.ofReal ρ * ∑' x, ((‖g x‖).toNNReal : ℝ≥0∞) ^ 2 := hE
      _ = ENNReal.ofReal ρ * ENNReal.ofReal (‖g‖ ^ 2) := by rw [← tsum_ofReal_norm_sq_lp]; rfl
      _ = ENNReal.ofReal (ρ * ‖g‖ ^ 2) := (ENNReal.ofReal_mul hρ).symm
  · calc ∑' y, ((K x y).toNNReal : ℝ≥0∞) * ((L x y).toNNReal : ℝ≥0∞)
        = ∑' y, ENNReal.ofReal (K x y * L x y) := tsum_congr fun y => by
          rw [ENNReal.ofReal_mul (hK0 x y)]; rfl
      _ = ENNReal.ofReal (∑' y, K x y * L x y) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hK0 x y) (hL0 x y).le) (hs x)).symm
      _ ≤ ENNReal.ofReal ρ := ENNReal.ofReal_le_ofReal (hKL x)

/-- **The Schur test, quadratic form on `ℓ²`** (B10): `K ≥ 0` symmetric, `φ > 0`,
`∑' y, K x y φ y ≤ ρ φ x` (summable) for every `x`. Then every `g ∈ ℓ²(ι)` has
`∑∑ K(x,y)‖g_x‖‖g_y‖ ≤ ρ‖g‖²`. **Upper bound** on the quadratic form. -/
theorem schur_test_quadratic (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x)
    (hφ : ∀ x, 0 < φ x) (hs : ∀ x, Summable fun y => K x y * φ y)
    (hKφ : ∀ x, ∑' y, K x y * φ y ≤ ρ * φ x) (g : lp (fun _ : ι => 𝕜) 2) :
    ∑' x, ∑' y, K x y * ‖g x‖ * ‖g y‖ ≤ ρ * ‖g‖ ^ 2 := by
  refine gabberGalil_quadratic hK0 hKs (L := fun x y => φ y / φ x)
    (fun x y => div_pos (hφ y) (hφ x)) (fun x y => ?_) (fun x => ?_) (fun x => ?_) g
  · field_simp [(hφ x).ne', (hφ y).ne']
  · simpa only [mul_div_assoc] using (hs x).div_const (φ x)
  · simp only [← mul_div_assoc]
    rw [tsum_div_const, div_le_iff₀ (hφ x)]
    exact hKφ x

end SchurLp

/-! ## (2) B12: exact LDLᵀ block certificates -/

section LDL

variable {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]

/-- **LDLᵀ soundness** (B12, M2; the shape of `jeong2026formalizing`'s `posSemidef_real_of_LDLt`,
generalized from `ℚ` to any commutative ring with a ring hom to `ℝ`): `M = L·diag(d)·Lᵀ` with
`ι(dᵢ) ≥ 0` gives `M` positive semidefinite over `ℝ`. -/
theorem posSemidef_map_of_LDLt (ι : K →+* ℝ) {M L : Matrix m m K} {d : m → K}
    (hd : ∀ i, 0 ≤ ι (d i)) (hM : M = L * diagonal d * Lᵀ) : (M.map ι).PosSemidef := by
  subst hM
  have hmap : (L * diagonal d * Lᵀ).map ι =
      L.map ι * diagonal (fun i => ι (d i)) * (L.map ι)ᴴ := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero ι), Matrix.transpose_map,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hmap]
  exact (Matrix.PosSemidef.diagonal (fun i => hd i)).mul_mul_conjTranspose_same _

/-- **The LDLᵀ checker with a nonnegativity test** (computable, `Bool`): every `dᵢ` passes `nonneg`
and `M = L·diag(d)·Lᵀ` holds exactly. Decided by `decide +kernel` (no `native_decide`, no extra
axiom). Use it with the sign test of an exact field (`ℚ(√2)`, `T-egf-sg-sphere-tests`). -/
def ldltCheckWith [DecidableEq K] (nonneg : K → Bool) (M L : Matrix m m K) (d : m → K) : Bool :=
  decide (∀ i, nonneg (d i) = true) && decide (M = L * diagonal d * Lᵀ)

/-- **Soundness of the checker**: if `nonneg` is sound for `ι` and the check passes, `M` is
positive semidefinite over `ℝ`. -/
theorem ldltCheckWith_sound [DecidableEq K] (ι : K →+* ℝ) {nonneg : K → Bool}
    (hnn : ∀ x, nonneg x = true → 0 ≤ ι x) {M L : Matrix m m K} {d : m → K}
    (h : ldltCheckWith nonneg M L d = true) : (M.map ι).PosSemidef := by
  simp only [ldltCheckWith, Bool.and_eq_true, decide_eq_true_eq] at h
  exact posSemidef_map_of_LDLt ι (fun i => hnn _ (h.1 i)) h.2

/-- **The LDLᵀ checker over an ordered ring** (the roadmap's `ldltCheck`): `0 ≤ dᵢ` for every `i`
and `M = L·diag(d)·Lᵀ`. -/
def ldltCheck [LinearOrder K] (M L : Matrix m m K) (d : m → K) : Bool :=
  ldltCheckWith (fun x => decide (0 ≤ x)) M L d

/-- **Soundness of `ldltCheck`** for a ring hom `ι` that maps nonnegatives to nonnegatives. -/
theorem ldltCheck_sound [LinearOrder K] (ι : K →+* ℝ) (hι : ∀ x, 0 ≤ x → 0 ≤ ι x)
    {M L : Matrix m m K} {d : m → K} (h : ldltCheck M L d = true) : (M.map ι).PosSemidef := by
  exact ldltCheckWith_sound ι (fun x hx => hι x (by simpa using hx)) h

/-- **`jeong2026formalizing`'s lemma, at `ℚ`**: a rational `M = L·diag(d)·Lᵀ` with `d ≥ 0` is
positive semidefinite as a real matrix. -/
theorem posSemidef_ratCast_of_LDLt {M L : Matrix m m ℚ} {d : m → ℚ} (hd : ∀ i, 0 ≤ d i)
    (hM : M = L * diagonal d * Lᵀ) : (M.map ((↑) : ℚ → ℝ)).PosSemidef := by
  exact posSemidef_map_of_LDLt (Rat.castHom ℝ) (fun i => by simpa using hd i) hM

/-- **The block bound with a sign test** (B12, M2): a passing `ldltCheckWith` of `c·G − B`, with
`nonneg` sound for `ι`, gives `vᵀBv ≤ ι(c)·vᵀGv` for every real `v`. **Upper bound** on the
quadratic form of the block relative to the Gram matrix `G`: a lower bound `1 − c` on the one-sided
gap **of the block only** (the span of the block's vectors; a bound on all of `L²₀` needs a tail
theorem, SYNTHESIS "What the literature does not settle" 1). The form for an exact field without a
`LinearOrder` instance (`ℚ(√2)`, `T-egf-sg-sphere-tests`). -/
theorem blockBoundWith [DecidableEq K] (ι : K →+* ℝ) {nonneg : K → Bool}
    (hnn : ∀ x, nonneg x = true → 0 ≤ ι x) {G B L : Matrix m m K} {d : m → K} {c : K}
    (h : ldltCheckWith nonneg (c • G - B) L d = true) (v : m → ℝ) :
    v ⬝ᵥ (B.map ι *ᵥ v) ≤ ι c * (v ⬝ᵥ (G.map ι *ᵥ v)) := by
  have h0 := (ldltCheckWith_sound ι hnn h).dotProduct_mulVec_nonneg v
  have hmap : (c • G - B).map ι = ι c • G.map ι - B.map ι := by
    ext i j
    simp
  have hv : star v = v := funext fun i => by simp
  rw [hmap, hv, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at h0
  linarith

/-- **The block bound** (B12, M2; the roadmap's `blockBound`): a passing `ldltCheck` of `c·G − B`
gives `vᵀBv ≤ ι(c)·vᵀGv` for every real `v`. **Upper bound** on the block's quadratic form (a
lower bound on the one-sided gap of the block only). -/
theorem blockBound [LinearOrder K] (ι : K →+* ℝ) (hι : ∀ x, 0 ≤ x → 0 ≤ ι x)
    {G B L : Matrix m m K} {d : m → K} {c : K} (h : ldltCheck (c • G - B) L d = true)
    (v : m → ℝ) : v ⬝ᵥ (B.map ι *ᵥ v) ≤ ι c * (v ⬝ᵥ (G.map ι *ᵥ v)) :=
  blockBoundWith ι (fun x hx => hι x (by simpa using hx)) h v

/-- **The two-sided block bound**: checks of `c·G − B` and `c·G + B` give
`|vᵀBv| ≤ c·vᵀGv`. **Upper bound** on the absolute quadratic form of the block (a block norm
bound when `G` is the identity). -/
theorem blockBound_abs [LinearOrder K] (ι : K →+* ℝ) (hι : ∀ x, 0 ≤ x → 0 ≤ ι x)
    {G B L L' : Matrix m m K} {d d' : m → K} {c : K} (h : ldltCheck (c • G - B) L d = true)
    (h' : ldltCheck (c • G + B) L' d' = true) (v : m → ℝ) :
    |v ⬝ᵥ (B.map ι *ᵥ v)| ≤ ι c * (v ⬝ᵥ (G.map ι *ᵥ v)) := by
  have h1 := blockBound ι hι h v
  have h2 := blockBound ι hι (B := -B) (by rwa [sub_neg_eq_add]) v
  have hneg : (-B).map ι = -(B.map ι) := by ext i j; simp
  rw [hneg, Matrix.neg_mulVec, dotProduct_neg] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

open scoped MatrixOrder in
/-- **`B ≤ c·I` in the Loewner order** from a passing check of `c·I − B` (B12 as SYNTHESIS
states it). **Upper bound** on the block. -/
theorem blockBound_one [LinearOrder K] (ι : K →+* ℝ) (hι : ∀ x, 0 ≤ x → 0 ≤ ι x)
    {B L : Matrix m m K} {d : m → K} {c : K} (h : ldltCheck (c • 1 - B) L d = true) :
    B.map ι ≤ ι c • (1 : Matrix m m ℝ) := by
  rw [Matrix.le_iff]
  have hP := ldltCheck_sound ι hι h
  have hmap : (c • 1 - B).map ι = ι c • (1 : Matrix m m ℝ) - B.map ι := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rwa [hmap] at hP

omit [DecidableEq m] in
/-- **The quadratic form of a real combination is the block's quadratic form**: if
`ι(M i j) = Re⟪S eᵢ, eⱼ⟫`, then `Re⟪S f, f⟫ = vᵀ M v` for `f = ∑ vᵢ eᵢ`, `v` real. -/
theorem re_inner_sum_eq_dotProduct {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (ι : K →+* ℝ) (S : E →L[𝕜] E) (e : m → E)
    {M : Matrix m m K} (hM : ∀ i j, ι (M i j) = RCLike.re ⟪S (e i), e j⟫_𝕜) (v : m → ℝ) :
    RCLike.re ⟪S (∑ i, (v i : 𝕜) • e i), ∑ i, (v i : 𝕜) • e i⟫_𝕜 = v ⬝ᵥ (M.map ι *ᵥ v) := by
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, dotProduct, mulVec, Matrix.map_apply, hM, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
  ring

/-- **The block bound on an inner product space, with a sign test** (B12): `e : m → E` spans the
block, `G` and `B` are exact matrices with `ι(G i j) = Re⟪e_i, e_j⟫` and `ι(B i j) = Re⟪T e_i, e_j⟫`;
a passing check of `c·G − B` gives `Re⟪Tf, f⟫ ≤ ι(c)‖f‖²` for every real combination
`f = ∑ vᵢ eᵢ`. **Upper bound** on the quadratic form of `T` on the real span of the block: a lower
bound on the one-sided gap of the block only. -/
theorem re_inner_le_of_blockBoundWith [DecidableEq K] {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (ι : K →+* ℝ) {nonneg : K → Bool}
    (hnn : ∀ x, nonneg x = true → 0 ≤ ι x) (T : E →L[𝕜] E) (e : m → E) {G B L : Matrix m m K}
    {d : m → K} {c : K} (hG : ∀ i j, ι (G i j) = RCLike.re ⟪e i, e j⟫_𝕜)
    (hB : ∀ i j, ι (B i j) = RCLike.re ⟪T (e i), e j⟫_𝕜)
    (h : ldltCheckWith nonneg (c • G - B) L d = true) (v : m → ℝ) :
    RCLike.re ⟪T (∑ i, (v i : 𝕜) • e i), ∑ i, (v i : 𝕜) • e i⟫_𝕜 ≤
      ι c * ‖∑ i, (v i : 𝕜) • e i‖ ^ 2 := by
  have hn : ‖∑ i, (v i : 𝕜) • e i‖ ^ 2 = v ⬝ᵥ (G.map ι *ᵥ v) := by
    rw [← re_inner_sum_eq_dotProduct ι (1 : E →L[𝕜] E) e (M := G) (fun i j => hG i j) v]
    exact (inner_self_eq_norm_sq _).symm
  rw [re_inner_sum_eq_dotProduct ι T e hB v, hn]
  exact blockBoundWith ι hnn h v

/-- **The block bound on an inner product space** (B12), with `ldltCheck`: `Re⟪Tf, f⟫ ≤ ι(c)‖f‖²`
on the real span of the block. **Upper bound** on the quadratic form of `T` there: a lower bound
on the one-sided gap of the block only. -/
theorem re_inner_le_of_blockBound [LinearOrder K] {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (ι : K →+* ℝ) (hι : ∀ x, 0 ≤ x → 0 ≤ ι x)
    (T : E →L[𝕜] E) (e : m → E) {G B L : Matrix m m K} {d : m → K} {c : K}
    (hG : ∀ i j, ι (G i j) = RCLike.re ⟪e i, e j⟫_𝕜)
    (hB : ∀ i j, ι (B i j) = RCLike.re ⟪T (e i), e j⟫_𝕜)
    (h : ldltCheck (c • G - B) L d = true) (v : m → ℝ) :
    RCLike.re ⟪T (∑ i, (v i : 𝕜) • e i), ∑ i, (v i : 𝕜) • e i⟫_𝕜 ≤
      ι c * ‖∑ i, (v i : 𝕜) • e i‖ ^ 2 :=
  re_inner_le_of_blockBoundWith ι (fun x hx => hι x (by simpa using hx)) T e hG hB h v

/-! ### Instances, checked in the kernel -/

/-- **An accepted certificate**: `[[4,2,1],[2,5,3],[1,3,6]] = L·diag(4, 4, 67/16)·Lᵀ` over `ℚ`, decided
by `decide +kernel`. -/
theorem ldltCheck_example :
    ldltCheck (!![4, 2, 1; 2, 5, 3; 1, 3, 6] : Matrix (Fin 3) (Fin 3) ℚ)
      !![1, 0, 0; 1/2, 1, 0; 1/4, 5/8, 1] ![4, 4, 67/16] = true := by
  decide +kernel

/-- **A rejected certificate**: the same matrix with a wrong `L₃₂ = 1/2` fails the check. -/
theorem ldltCheck_example_wrong :
    ldltCheck (!![4, 2, 1; 2, 5, 3; 1, 3, 6] : Matrix (Fin 3) (Fin 3) ℚ)
      !![1, 0, 0; 1/2, 1, 0; 1/4, 1/2, 1] ![4, 4, 19/4] = false := by
  decide +kernel

/-- The accepted certificate's matrix is positive semidefinite over `ℝ`. -/
theorem posSemidef_example :
    ((!![4, 2, 1; 2, 5, 3; 1, 3, 6] : Matrix (Fin 3) (Fin 3) ℚ).map (Rat.castHom ℝ)).PosSemidef :=
  ldltCheck_sound (Rat.castHom ℝ) (fun x hx => by simpa using hx) ldltCheck_example

/-- **A block bound from a kernel-checked certificate**: `B = [[0,1],[1,0]]` has
`vᵀBv ≤ vᵀv` because `1·I − B = L·diag(1, 0)·Lᵀ` with `L = [[1,0],[−1,1]]` (**upper bound** `1`
on the quadratic form, attained). -/
theorem blockBound_example (v : Fin 2 → ℝ) :
    v ⬝ᵥ ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.castHom ℝ) *ᵥ v) ≤
      Rat.castHom ℝ 1 * (v ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.castHom ℝ) *ᵥ v)) :=
  blockBound (Rat.castHom ℝ) (fun x hx => by simpa using hx)
    (L := !![1, 0; -1, 1]) (d := ![1, 0]) (by decide +kernel) v

end LDL

section Perturbation

variable {m : Type*} [Fintype m]

/-- **The Frobenius bound on a quadratic form**: `|vᵀEv| ≤ ‖E‖_F · vᵀv`, with
`‖E‖_F = √(∑ E_ij²)`. -/
theorem abs_dotProduct_mulVec_le_frobenius (E : Matrix m m ℝ) (v : m → ℝ) :
    |v ⬝ᵥ (E *ᵥ v)| ≤ √(∑ i, ∑ j, E i j ^ 2) * (v ⬝ᵥ v) := by
  set S := ∑ i, ∑ j, E i j ^ 2 with hSdef
  have hvv : v ⬝ᵥ v = ∑ i, v i ^ 2 := by simp only [dotProduct, sq]
  have hw : ∑ i, (E *ᵥ v) i ^ 2 ≤ S * ∑ i, v i ^ 2 := by
    calc ∑ i, (E *ᵥ v) i ^ 2 ≤ ∑ i, (∑ j, E i j ^ 2) * ∑ j, v j ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            simpa only [mulVec, dotProduct] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) v
      _ = S * ∑ i, v i ^ 2 := by rw [hSdef, Finset.sum_mul]
  have hcs : (v ⬝ᵥ (E *ᵥ v)) ^ 2 ≤ (∑ i, v i ^ 2) * ∑ i, (E *ᵥ v) i ^ 2 := by
    simpa only [dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (E *ᵥ v)
  have hS : 0 ≤ S := by positivity
  have hV : 0 ≤ ∑ i, v i ^ 2 := by positivity
  rw [hvv]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> fun h => abs_le.2 h
  rw [mul_pow, Real.sq_sqrt hS]
  calc (v ⬝ᵥ (E *ᵥ v)) ^ 2 ≤ (∑ i, v i ^ 2) * (S * ∑ i, v i ^ 2) :=
        hcs.trans (mul_le_mul_of_nonneg_left hw hV)
    _ = S * (∑ i, v i ^ 2) ^ 2 := by ring

/-- **The perturbation lemma** (B12, `[D]`; SYNTHESIS: `λ_max(B) ≤ λ_max(B̃) + ‖B − B̃‖_F`, read as
quadratic forms): if `vᵀB̃v ≤ c vᵀv` for all `v` and `∑ (B − B̃)_ij² ≤ ε²` (a rational check), then
`vᵀBv ≤ (c + ε) vᵀv`. **Upper bound** on the quadratic form of a real block from an exact
enclosure. -/
theorem dotProduct_mulVec_le_of_frobenius {B B' : Matrix m m ℝ} {c ε : ℝ}
    (h : ∀ v, v ⬝ᵥ (B' *ᵥ v) ≤ c * (v ⬝ᵥ v)) (hε : 0 ≤ ε)
    (hBε : ∑ i, ∑ j, (B i j - B' i j) ^ 2 ≤ ε ^ 2) (v : m → ℝ) :
    v ⬝ᵥ (B *ᵥ v) ≤ (c + ε) * (v ⬝ᵥ v) := by
  have hvv : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hF := abs_dotProduct_mulVec_le_frobenius (B - B') v
  have hsq : √(∑ i, ∑ j, (B - B') i j ^ 2) ≤ ε := by
    rw [show ε = √(ε ^ 2) from (Real.sqrt_sq hε).symm]
    exact Real.sqrt_le_sqrt (by simpa only [Matrix.sub_apply] using hBε)
  have hsplit : v ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (B' *ᵥ v) + v ⬝ᵥ ((B - B') *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  rw [hsplit]
  have h1 := h v
  have h2 := (le_abs_self _).trans (hF.trans (mul_le_mul_of_nonneg_right hsq hvv))
  nlinarith

/-- **The perturbation lemma relative to a Gram matrix**: if `vᵀB̃v ≤ c·vᵀGv`,
`∑ (B − B̃)_ij² ≤ ε²` and `vᵀv ≤ κ·vᵀGv` for all `v` (`κ ≥ 0`; certified by an LDLᵀ check of
`κG − I`), then `vᵀBv ≤ (c + εκ)·vᵀGv`. **Upper bound** on the quadratic form of a real block
relative to `G` from an exact enclosure. -/
theorem dotProduct_mulVec_le_of_frobenius_gram {B B' G : Matrix m m ℝ} {c ε κ : ℝ}
    (h : ∀ v, v ⬝ᵥ (B' *ᵥ v) ≤ c * (v ⬝ᵥ (G *ᵥ v))) (hε : 0 ≤ ε)
    (hBε : ∑ i, ∑ j, (B i j - B' i j) ^ 2 ≤ ε ^ 2)
    (hκ : ∀ v, v ⬝ᵥ v ≤ κ * (v ⬝ᵥ (G *ᵥ v))) (v : m → ℝ) :
    v ⬝ᵥ (B *ᵥ v) ≤ (c + ε * κ) * (v ⬝ᵥ (G *ᵥ v)) := by
  have hF := abs_dotProduct_mulVec_le_frobenius (B - B') v
  have hsq : √(∑ i, ∑ j, (B - B') i j ^ 2) ≤ ε := by
    rw [show ε = √(ε ^ 2) from (Real.sqrt_sq hε).symm]
    exact Real.sqrt_le_sqrt (by simpa only [Matrix.sub_apply] using hBε)
  have hvv : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hsplit : v ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (B' *ᵥ v) + v ⬝ᵥ ((B - B') *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  have h2 : v ⬝ᵥ ((B - B') *ᵥ v) ≤ ε * (κ * (v ⬝ᵥ (G *ᵥ v))) :=
    (le_abs_self _).trans ((hF.trans (mul_le_mul_of_nonneg_right hsq hvv)).trans
      (mul_le_mul_of_nonneg_left (hκ v) hε))
  rw [hsplit]
  nlinarith [h v]

end Perturbation

/-! ## (3) B13: test functions and residuals -/

section TestFunctions

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The Rayleigh bound** (B13, M1; `ContinuousLinearMap.rayleighQuotient_le_norm`):
`Re⟪Tx, x⟫/‖x‖² ≤ ‖T‖`. **Lower bound** on `‖T‖`: an upper bound on N2; the Rayleigh value also
bounds N1 (`not_oneSidedGap_of_lt`); N3 needs the `Tᵐ` test (`not_powContraction_of_lt`); the
spectral radius only for self-adjoint `T` (`not_spectralRadiusLt_of_rayleigh_of_isSelfAdjoint`).
Holds for every `x` (at `x = 0` both sides read `0 ≤ ‖T‖`). -/
theorem rayleigh_le_norm (T : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪T x, x⟫_𝕜 / ‖x‖ ^ 2 ≤ ‖T‖ := by
  exact (le_abs_self _).trans (T.rayleighQuotient_le_norm x)

/-- **A test function bounds `‖T‖` from below** (B13): `x ≠ 0` and `Re⟪Tx, x⟫ ≥ v‖x‖²` give
`v ≤ ‖T‖`. The form the estimators call, with `v` the exact value of the test function. -/
theorem le_norm_of_re_inner_ge (T : E →L[𝕜] E) {x : E} (hx : x ≠ 0) {v : ℝ}
    (h : v * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜) : v ≤ ‖T‖ := by
  have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  calc v = v * ‖x‖ ^ 2 / ‖x‖ ^ 2 := by field_simp
    _ ≤ RCLike.re ⟪T x, x⟫_𝕜 / ‖x‖ ^ 2 := (div_le_div_iff_of_pos_right hx2).2 h
    _ ≤ ‖T‖ := rayleigh_le_norm T x

/-- **No one-sided gap below a test value** (B13): `Re⟪Tx, x⟫ ≥ v‖x‖²`, `x ≠ 0`, `c < v` give
`¬ OneSidedGap T c`. **Upper bound** `1 − v` on the one-sided gap. -/
theorem not_oneSidedGap_of_lt {T : E →L[𝕜] E} {x : E} (hx : x ≠ 0) {v c : ℝ}
    (h : v * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜) (hc : c < v) : ¬ OneSidedGap T c := by
  intro hT
  have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  exact absurd (le_of_mul_le_mul_right (h.trans (hT x)) hx2) (not_le.2 hc)

/-- **No norm gap below a test value** (B13): `¬ NormGap T c` for `c < v`. **Upper bound** `1 − v`
on the two-sided gap. -/
theorem not_normGap_of_lt {T : E →L[𝕜] E} {x : E} (hx : x ≠ 0) {v c : ℝ}
    (h : v * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜) (hc : c < v) : ¬ NormGap T c := by
  intro hT
  exact absurd ((le_norm_of_re_inner_ge T hx h).trans hT) (not_le.2 hc)

/-- **`‖Tᵐx‖/‖x‖ ≤ ‖Tᵐ‖`** (B13, the roadmap's form; `ContinuousLinearMap.ratio_le_opNorm`).
**Lower bound** on `‖Tᵐ‖`, hence on `PowContraction`'s constant. -/
theorem norm_pow_apply_div_le (T : E →L[𝕜] E) (m : ℕ) (x : E) : ‖(T ^ m) x‖ / ‖x‖ ≤ ‖T ^ m‖ :=
  (T ^ m).ratio_le_opNorm x

/-- **A test vector bounds `‖Tᵐ‖` from below** (B13): `‖Tᵐx‖ ≥ v‖x‖`, `x ≠ 0` give `v ≤ ‖Tᵐ‖`.
**Lower bound** on `‖Tᵐ‖`, hence on `PowContraction`'s constant. -/
theorem le_norm_pow_of_norm_pow_apply_ge (T : E →L[𝕜] E) (m : ℕ) {x : E} (hx : x ≠ 0) {v : ℝ}
    (h : v * ‖x‖ ≤ ‖(T ^ m) x‖) : v ≤ ‖T ^ m‖ := by
  exact le_of_mul_le_mul_right (h.trans ((T ^ m).le_opNorm x)) (norm_pos_iff.2 hx)

/-- **No power contraction below a test value** (B13): `‖Tᵐx‖ ≥ v‖x‖`, `x ≠ 0`, `c < v` give
`¬ PowContraction T m c`. **Upper bound** on N3. -/
theorem not_powContraction_of_lt {T : E →L[𝕜] E} {m : ℕ} {x : E} (hx : x ≠ 0) {v c : ℝ}
    (h : v * ‖x‖ ≤ ‖(T ^ m) x‖) (hc : c < v) : ¬ PowContraction T m c := by
  intro hT
  exact absurd ((le_norm_pow_of_norm_pow_apply_ge T m hx h).trans hT) (not_le.2 hc)

/-- **For a self-adjoint `T` a test value also bounds the spectral radius from below**:
`¬ SpectralRadiusLt T r` for `r ≤ v` (`spectralRadiusLt_iff_of_isSelfAdjoint`). False for a
non-normal `T` (`rayleigh_nilpotentWitness`). -/
theorem not_spectralRadiusLt_of_rayleigh_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) {x : E} (hx : x ≠ 0) {v r : ℝ}
    (h : v * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜) (hr : r ≤ v) : ¬ SpectralRadiusLt T r := by
  intro hs
  have h1 := ((spectralRadiusLt_iff_of_isSelfAdjoint hT r).1 hs).2
  have h2 := le_norm_of_re_inner_ge T hx h
  linarith

end TestFunctions

section Residual

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- **The residual lemma, unnormalized**: `g ≠ 0` and `‖(T − z)g‖ ≤ τ‖g‖` give `‖z‖ − τ ≤ ‖T‖`.
**Lower bound** on `‖T‖`: an upper bound on N2 only (as `sub_le_norm_of_residual`). -/
theorem sub_le_norm_of_residual' (T : E →L[𝕜] E) {g : E} (hg : g ≠ 0) {z : 𝕜} {τ : ℝ}
    (h : ‖(T - z • (1 : E →L[𝕜] E)) g‖ ≤ τ * ‖g‖) : ‖z‖ - τ ≤ ‖T‖ := by
  have hg' : 0 < ‖g‖ := norm_pos_iff.2 hg
  have h1 : (T - z • (1 : E →L[𝕜] E)) g = T g - z • g := by simp
  have h2 : ‖z‖ * ‖g‖ ≤ (‖T‖ + τ) * ‖g‖ := by
    calc ‖z‖ * ‖g‖ = ‖z • g‖ := (norm_smul z g).symm
      _ = ‖T g - (T g - z • g)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖T g‖ + ‖T g - z • g‖ := norm_sub_le _ _
      _ ≤ ‖T‖ * ‖g‖ + τ * ‖g‖ := add_le_add (T.le_opNorm g) (h1 ▸ h)
      _ = (‖T‖ + τ) * ‖g‖ := by ring
  linarith [le_of_mul_le_mul_right h2 hg']

/-- **The residual lemma** (B13, M1; `colbrook2021rigorous` Lemma B.1 and the reader's residual
side `[P]`): `‖g‖ = 1` and `‖(T − z)g‖ ≤ τ` give `‖z‖ − τ ≤ ‖T‖`. **Lower bound** on `‖T‖`: an
upper bound on N2 only; on the spectral radius only for self-adjoint `T`
(`not_spectralRadiusLt_of_residual_of_isSelfAdjoint`). No bound on N1: `−1` has residual `0` at
`z = −1` and `OneSidedGap (−1) (−1)` (`EGF.oneSidedGap_neg_one`). -/
theorem sub_le_norm_of_residual (T : E →L[𝕜] E) {g : E} (hg : ‖g‖ = 1) {z : 𝕜} {τ : ℝ}
    (h : ‖(T - z • (1 : E →L[𝕜] E)) g‖ ≤ τ) : ‖z‖ - τ ≤ ‖T‖ := by
  have hg0 : g ≠ 0 := fun h0 => by simp [h0] at hg
  exact sub_le_norm_of_residual' T hg0 (by rw [hg, mul_one]; exact h)

end Residual

/-- **For a self-adjoint `T` a residual also bounds the spectral radius from below**:
`¬ SpectralRadiusLt T r` for `r ≤ ‖z‖ − τ`. False for a non-normal `T`
(`residual_nilpotentWitness`). -/
theorem not_spectralRadiusLt_of_residual_of_isSelfAdjoint {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) {g : E} (hg : g ≠ 0) {z : 𝕜} {τ r : ℝ}
    (h : ‖(T - z • (1 : E →L[𝕜] E)) g‖ ≤ τ * ‖g‖) (hr : r ≤ ‖z‖ - τ) :
    ¬ SpectralRadiusLt T r := by
  intro hs
  have h1 := ((spectralRadiusLt_iff_of_isSelfAdjoint hT r).1 hs).2
  have h2 := sub_le_norm_of_residual' T hg h
  linarith

/-! ### Neither bounds the spectral radius of a non-normal operator -/

section Nilpotent

/-- **The nilpotent witness**: on `ℂ` as a real Hilbert space, `T(a + bi) = b`, so `T² = 0`. -/
def nilpotentWitness : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM

/-- The nilpotent witness at a point: `T z = Im z`. -/
theorem nilpotentWitness_apply (z : ℂ) : nilpotentWitness z = (z.im : ℂ) := rfl

/-- The nilpotent witness squares to `0`. -/
theorem nilpotentWitness_sq : nilpotentWitness ^ 2 = 0 := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [pow_two]
  change nilpotentWitness (nilpotentWitness z) = 0
  simp [nilpotentWitness_apply]

/-- `T² = 0`, so the Gelfand radius of the nilpotent witness is `0`: `SpectralRadiusLt T r` for
every `r > 0`. -/
theorem nilpotentWitness_spectralRadiusLt {r : ℝ} (hr : 0 < r) :
    SpectralRadiusLt nilpotentWitness r := by
  refine ⟨hr, 2, two_pos, ?_⟩
  rw [nilpotentWitness_sq, norm_zero]
  positivity

/-- **A test function does not bound the spectral radius of a non-normal operator**: at
`g = 2 + i` the nilpotent witness has `⟪Tg, g⟫ = (2/5)‖g‖²`, while its Gelfand radius is `0`. -/
theorem rayleigh_nilpotentWitness :
    (2 / 5 : ℝ) * ‖(2 + Complex.I : ℂ)‖ ^ 2 ≤
      RCLike.re ⟪nilpotentWitness (2 + Complex.I), (2 + Complex.I : ℂ)⟫_ℝ := by
  have h2 : ‖(2 + Complex.I : ℂ)‖ ^ 2 = 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num
  rw [h2, nilpotentWitness_apply, Complex.inner]
  norm_num

/-- **A residual does not bound the spectral radius of a non-normal operator**: at `g = 2 + i`,
`‖(T − 1/2)g‖ ≤ (1/4)‖g‖` (so `‖T‖ ≥ 1/2 − 1/4`), while the Gelfand radius is `0`. -/
theorem residual_nilpotentWitness :
    ‖(nilpotentWitness - (1 / 2 : ℝ) • (1 : ℂ →L[ℝ] ℂ)) (2 + Complex.I)‖ ≤
      (1 / 4 : ℝ) * ‖(2 + Complex.I : ℂ)‖ := by
  have h : (nilpotentWitness - (1 / 2 : ℝ) • (1 : ℂ →L[ℝ] ℂ)) (2 + Complex.I) =
      -(Complex.I / 2) := by
    apply Complex.ext <;> simp [nilpotentWitness_apply]
  have h2 : (2 : ℝ) ≤ ‖(2 + Complex.I : ℂ)‖ := by
    have := Complex.abs_re_le_norm (2 + Complex.I)
    simpa using this
  rw [h, norm_neg, norm_div, Complex.norm_I]
  norm_num
  linarith

end Nilpotent

/-! ### Test polynomials on `𝕋^d` at zero translations -/

section Torus

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- A rational test polynomial with `∑ c_k² > 0` is a non-zero vector of `L²₀`. -/
theorem torusRatTrigPoly₀_ne_zero (c : (Fin d → ℤ) →₀ ℚ) (hc : c 0 = 0)
    (hpos : 0 < torusRatNormSq c) : torusRatTrigPoly₀ c hc ≠ 0 := by
  intro h0
  have hn := norm_sq_torusRatTrigPoly₀ c hc
  have hpos' : (0 : ℝ) < torusRatNormSq c := by exact_mod_cast hpos
  rw [h0, norm_zero, zero_pow two_ne_zero] at hn
  linarith

/-- **The torus test value is the Rayleigh quotient of the test polynomial** (exact, at zero
translations, constant rational weights of any sign): `v‖g‖² = Re⟪P₀g, g⟫` with
`v = torusRatForm A w c / torusRatNormSq c`. -/
theorem re_inner_torusTestFn (w : ι → ℚ) {A : ι → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsUnit (A i).det) {b : ι → UnitAddTorus (Fin d)} (hb : ∀ i, b i = 0)
    (c : (Fin d → ℤ) →₀ ℚ) (hc : c 0 = 0) (hpos : 0 < torusRatNormSq c) :
    ((torusRatForm A w c / torusRatNormSq c : ℚ) : ℝ) * ‖torusRatTrigPoly₀ c hc‖ ^ 2 =
      RCLike.re ⟪markovOp₀ ℂ (fun i => (w i : ℝ))
        (fun i => measurePreserving_torusAffine (hA i) (b i)) (torusRatTrigPoly₀ c hc),
        torusRatTrigPoly₀ c hc⟫_ℂ := by
  rw [inner_markovOp₀_torusRatTrigPoly₀ w hA hb c hc, norm_sq_torusRatTrigPoly₀ c hc]
  have hpos' : (0 : ℝ) < torusRatNormSq c := by exact_mod_cast hpos
  rw [Rat.cast_div, div_mul_cancel₀ _ hpos'.ne']
  exact (Complex.ratCast_re _).symm

/-- **The torus test-function certificate** (B13 with `T-egf-sg-torus-fourier` (5); it is the
soundness theorem of `T-egf-sg-estimator-torus` (5)): for integer matrices `Aᵢ` with `det Aᵢ = ±1`,
constant rational weights `wᵢ` (any sign), zero translations, and a rational trigonometric
polynomial `g = ∑ c_k e_k` with `c₀ = 0` and `∑ c_k² > 0`,
`torusRatForm A w c / torusRatNormSq c ≤ ‖P₀‖`. **Lower bound** on `‖P₀‖` at `b = 0`: an upper
bound `1 − v` on N1 and N2 there (`not_oneSidedGap_torusTestFn`, `not_normGap_torusTestFn`); on the
spectral radius only for a self-adjoint `P₀` (a symmetric family, as `not_spectralRadiusLt_minimalMoves`);
not on N3 for a non-symmetric family. -/
theorem torusTestFn_le_norm (w : ι → ℚ) {A : ι → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsUnit (A i).det) {b : ι → UnitAddTorus (Fin d)} (hb : ∀ i, b i = 0)
    (c : (Fin d → ℤ) →₀ ℚ) (hc : c 0 = 0) (hpos : 0 < torusRatNormSq c) :
    ((torusRatForm A w c / torusRatNormSq c : ℚ) : ℝ) ≤
      ‖markovOp₀ ℂ (fun i => (w i : ℝ)) (fun i => measurePreserving_torusAffine (hA i) (b i))‖ := by
  exact le_norm_of_re_inner_ge _ (torusRatTrigPoly₀_ne_zero c hc hpos)
    (re_inner_torusTestFn w hA hb c hc hpos).le

/-- No one-sided gap below the torus test value (**upper bound** on N1 at `b = 0`). -/
theorem not_oneSidedGap_torusTestFn (w : ι → ℚ) {A : ι → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsUnit (A i).det) {b : ι → UnitAddTorus (Fin d)} (hb : ∀ i, b i = 0)
    (c : (Fin d → ℤ) →₀ ℚ) (hc : c 0 = 0) (hpos : 0 < torusRatNormSq c) {c' : ℝ}
    (hc' : c' < ((torusRatForm A w c / torusRatNormSq c : ℚ) : ℝ)) :
    ¬ OneSidedGap
      (markovOp₀ ℂ (fun i => (w i : ℝ)) (fun i => measurePreserving_torusAffine (hA i) (b i)))
      c' := by
  exact not_oneSidedGap_of_lt (torusRatTrigPoly₀_ne_zero c hc hpos)
    (re_inner_torusTestFn w hA hb c hc hpos).le hc'

/-- No norm gap below the torus test value (**upper bound** on N2 at `b = 0`). -/
theorem not_normGap_torusTestFn (w : ι → ℚ) {A : ι → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsUnit (A i).det) {b : ι → UnitAddTorus (Fin d)} (hb : ∀ i, b i = 0)
    (c : (Fin d → ℤ) →₀ ℚ) (hc : c 0 = 0) (hpos : 0 < torusRatNormSq c) {c' : ℝ}
    (hc' : c' < ((torusRatForm A w c / torusRatNormSq c : ℚ) : ℝ)) :
    ¬ NormGap
      (markovOp₀ ℂ (fun i => (w i : ℝ)) (fun i => measurePreserving_torusAffine (hA i) (b i)))
      c' := by
  exact not_normGap_of_lt (torusRatTrigPoly₀_ne_zero c hc hpos)
    (re_inner_torusTestFn w hA hb c hc hpos).le hc'

/-- The unit-cross test polynomial has no constant term (checked in the kernel). -/
theorem torusUnitCrossCoeffs_zero : torusUnitCrossCoeffs 0 = 0 := by decide +kernel

/-- `∑ c_k² = 4 > 0` for the unit cross. -/
theorem torusRatNormSq_unitCross_pos : 0 < torusRatNormSq torusUnitCrossCoeffs := by
  rw [torusRatForm_minimalMoves_unitCross.2]
  norm_num

/-- **The example's Rayleigh quotient**: for EGF's minimal four moves at zero translations, weights
`1/4`, the unit cross `g` has `Re⟪P₀g, g⟫ = (3/4)‖g‖²` (`⟪P₀g, g⟫ = 3`, `‖g‖² = 4`). -/
theorem re_inner_minimalMoves_unitCross :
    (3 / 4 : ℝ) * ‖torusRatTrigPoly₀ torusUnitCrossCoeffs torusUnitCrossCoeffs_zero‖ ^ 2 =
      RCLike.re ⟪markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
        (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i)
          (0 : UnitAddTorus (Fin 2)))
        (torusRatTrigPoly₀ torusUnitCrossCoeffs torusUnitCrossCoeffs_zero),
        torusRatTrigPoly₀ torusUnitCrossCoeffs torusUnitCrossCoeffs_zero⟫_ℂ := by
  have hform : torusRatForm minimalMoves (fun _ => (1 / 4 : ℚ)) torusUnitCrossCoeffs = 3 := by
    rw [← minimalMovesExplicit_eq]
    exact torusRatForm_minimalMoves_unitCross.1
  have h := re_inner_torusTestFn (fun _ : Fin 4 => (1 / 4 : ℚ)) isUnit_det_minimalMoves
    (b := fun _ => 0) (fun _ => rfl) torusUnitCrossCoeffs torusUnitCrossCoeffs_zero
    torusRatNormSq_unitCross_pos
  rw [hform, torusRatForm_minimalMoves_unitCross.2] at h
  norm_num at h
  exact h

/-- **The worked example** (`T-egf-sg-torus-fourier`'s `inner_markovOp_minimalMoves_unitCross`
turned into a bound): EGF's minimal four moves `{S, S⁻¹, T, T⁻¹}` at zero translations with
uniform weights `1/4` have `‖P₀‖ ≥ 3/4` on `L²₀(𝕋²; ℂ)`. **Lower bound** on `‖P₀‖`: the gap at
`b = 0` is at most `1/4` in N1 and N2 (and, the family being symmetric, in the spectral radius:
`not_spectralRadiusLt_minimalMoves`). -/
theorem norm_markovOp₀_minimalMoves_ge :
    (3 / 4 : ℝ) ≤ ‖markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
      (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i)
        (0 : UnitAddTorus (Fin 2)))‖ := by
  exact le_norm_of_re_inner_ge _ (torusRatTrigPoly₀_ne_zero _ _ torusRatNormSq_unitCross_pos)
    re_inner_minimalMoves_unitCross.le

/-- The minimal four moves at `b = 0` have no norm gap `c < 3/4`. -/
theorem not_normGap_minimalMoves {c : ℝ} (hc : c < 3 / 4) :
    ¬ NormGap (markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
      (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i)
        (0 : UnitAddTorus (Fin 2)))) c := by
  exact not_normGap_of_lt (torusRatTrigPoly₀_ne_zero _ _ torusRatNormSq_unitCross_pos)
    re_inner_minimalMoves_unitCross.le hc

/-- The minimal four moves at `b = 0` have no one-sided gap `c < 3/4`. -/
theorem not_oneSidedGap_minimalMoves {c : ℝ} (hc : c < 3 / 4) :
    ¬ OneSidedGap (markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
      (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i)
        (0 : UnitAddTorus (Fin 2)))) c := by
  exact not_oneSidedGap_of_lt (torusRatTrigPoly₀_ne_zero _ _ torusRatNormSq_unitCross_pos)
    re_inner_minimalMoves_unitCross.le hc

/-- The pairing `S ↔ S⁻¹`, `T ↔ T⁻¹` of the minimal four moves. -/
def minimalMovesSwap : Fin 4 → Fin 4 := ![1, 0, 3, 2]

theorem minimalMovesSwap_involutive : Function.Involutive minimalMovesSwap := by
  intro i
  fin_cases i <;> rfl

/-- The minimal four moves are closed under inverses: `A_{σ i} = Aᵢ⁻¹`. -/
theorem minimalMoves_swap (i : Fin 4) :
    minimalMoves (minimalMovesSwap i) = (minimalMoves i)⁻¹ := by
  fin_cases i
  · rfl
  · exact (Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_minimalMoves 0)).symm
  · rfl
  · exact (Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_minimalMoves 2)).symm

/-- **At zero translations the minimal four moves give a self-adjoint `P₀`** (a symmetric family:
`isSelfAdjoint_markovOp₀_of_involutive`). -/
theorem isSelfAdjoint_markovOp₀_minimalMoves :
    IsSelfAdjoint (markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
      (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i)
        (0 : UnitAddTorus (Fin 2)))) := by
  refine isSelfAdjoint_markovOp₀_of_involutive (𝕜 := ℂ) (fun _ : Fin 4 => (1 / 4 : ℝ))
    (fun i => torusAffineMEquiv (minimalMoves i) 0 (isUnit_det_minimalMoves i))
    (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i) 0)
    minimalMovesSwap_involutive (fun i x => ?_) (fun i => rfl)
  change torusAffine (minimalMoves (minimalMovesSwap i)) 0 x =
    torusAffine (minimalMoves i)⁻¹ (-torusLin (minimalMoves i)⁻¹ 0) x
  rw [map_zero, neg_zero, minimalMoves_swap]

/-- **For the symmetric minimal four moves the test function also bounds the spectral radius**: at
zero translations, weights `1/4`, `¬ SpectralRadiusLt P₀ r` for every `r ≤ 3/4`. **Lower bound**
`3/4` on the (Gelfand) spectral radius at `b = 0`. -/
theorem not_spectralRadiusLt_minimalMoves {r : ℝ} (hr : r ≤ 3 / 4) :
    ¬ SpectralRadiusLt (markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
      (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i)
        (0 : UnitAddTorus (Fin 2)))) r :=
  not_spectralRadiusLt_of_rayleigh_of_isSelfAdjoint isSelfAdjoint_markovOp₀_minimalMoves
    (torusRatTrigPoly₀_ne_zero _ _ torusRatNormSq_unitCross_pos)
    re_inner_minimalMoves_unitCross.le hr

/-- The eight neighbours of `0` in `ℤ²` (axes and diagonals), coefficient `1`: a second test
polynomial (found by the audit of this target). -/
def torusKingCoeffs : (Fin 2 → ℤ) →₀ ℚ :=
  torusCoeffsOfList [(![1, 0], 1), (![-1, 0], 1), (![0, 1], 1), (![0, -1], 1),
    (![1, 1], 1), (![-1, -1], 1), (![1, -1], 1), (![-1, 1], 1)]

/-- **The eight-neighbour values, computed in the kernel**: for the minimal four moves at zero
translations with weights `1/4`, `⟪P₀g, g⟫ = 7` (`Sᵀ`, `S⁻ᵀ` permute the eight frequencies,
`Tᵀ`, `T⁻ᵀ` keep six) and `‖g‖² = 8`. -/
theorem torusRatForm_minimalMoves_king :
    torusRatForm minimalMovesExplicit (fun _ => 1 / 4) torusKingCoeffs = 7 ∧
      torusRatNormSq torusKingCoeffs = 8 := by
  constructor <;> decide +kernel

/-- The eight-neighbour test polynomial has no constant term (checked in the kernel). -/
theorem torusKingCoeffs_zero : torusKingCoeffs 0 = 0 := by decide +kernel

/-- **The eight-neighbour Rayleigh quotient**: `Re⟪P₀g, g⟫ = (7/8)‖g‖²` for the minimal four moves at
zero translations, weights `1/4`. -/
theorem re_inner_minimalMoves_king :
    (7 / 8 : ℝ) * ‖torusRatTrigPoly₀ torusKingCoeffs torusKingCoeffs_zero‖ ^ 2 =
      RCLike.re ⟪markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
        (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i)
          (0 : UnitAddTorus (Fin 2)))
        (torusRatTrigPoly₀ torusKingCoeffs torusKingCoeffs_zero),
        torusRatTrigPoly₀ torusKingCoeffs torusKingCoeffs_zero⟫_ℂ := by
  have hform : torusRatForm minimalMoves (fun _ => (1 / 4 : ℚ)) torusKingCoeffs = 7 := by
    rw [← minimalMovesExplicit_eq]
    exact torusRatForm_minimalMoves_king.1
  have hpos : 0 < torusRatNormSq torusKingCoeffs := by
    rw [torusRatForm_minimalMoves_king.2]
    norm_num
  have h := re_inner_torusTestFn (fun _ : Fin 4 => (1 / 4 : ℚ)) isUnit_det_minimalMoves
    (b := fun _ => 0) (fun _ => rfl) torusKingCoeffs torusKingCoeffs_zero hpos
  rw [hform, torusRatForm_minimalMoves_king.2] at h
  norm_num at h
  exact h

/-- The eight-neighbour test polynomial is a non-zero vector of `L²₀`. -/
theorem torusRatTrigPoly₀_king_ne_zero :
    torusRatTrigPoly₀ torusKingCoeffs torusKingCoeffs_zero ≠ 0 :=
  torusRatTrigPoly₀_ne_zero _ _ (by rw [torusRatForm_minimalMoves_king.2]; norm_num)

/-- **`‖P₀‖ ≥ 7/8`** for EGF's minimal four moves at zero translations, weights `1/4`, on
`L²₀(𝕋²; ℂ)` (the eight neighbours of `0` as test polynomial; better than the unit cross's `3/4`).
**Lower bound** on `‖P₀‖`: an upper bound `1/8` on N1 and N2 at `b = 0`. -/
theorem norm_markovOp₀_minimalMoves_ge_seven_eighths :
    (7 / 8 : ℝ) ≤ ‖markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
      (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i)
        (0 : UnitAddTorus (Fin 2)))‖ :=
  le_norm_of_re_inner_ge _ torusRatTrigPoly₀_king_ne_zero re_inner_minimalMoves_king.le

/-- The minimal four moves at `b = 0` have no one-sided gap `c < 7/8`. -/
theorem not_oneSidedGap_minimalMoves_seven_eighths {c : ℝ} (hc : c < 7 / 8) :
    ¬ OneSidedGap (markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
      (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i)
        (0 : UnitAddTorus (Fin 2)))) c :=
  not_oneSidedGap_of_lt torusRatTrigPoly₀_king_ne_zero re_inner_minimalMoves_king.le hc

/-- **For the symmetric minimal four moves the spectral radius is `≥ 7/8` at `b = 0`**:
`¬ SpectralRadiusLt P₀ r` for `r ≤ 7/8` (self-adjoint through the pairing `S ↔ S⁻¹`, `T ↔ T⁻¹`). -/
theorem not_spectralRadiusLt_minimalMoves_seven_eighths {r : ℝ} (hr : r ≤ 7 / 8) :
    ¬ SpectralRadiusLt (markovOp₀ ℂ (fun _ : Fin 4 => (1 / 4 : ℝ))
      (fun i => measurePreserving_torusAffine (isUnit_det_minimalMoves i)
        (0 : UnitAddTorus (Fin 2)))) r :=
  not_spectralRadiusLt_of_rayleigh_of_isSelfAdjoint isSelfAdjoint_markovOp₀_minimalMoves
    torusRatTrigPoly₀_king_ne_zero re_inner_minimalMoves_king.le hr

end Torus

end

end EGF
