import EGF.SpectralGap.Bridges

/-!
# Spectral gaps, the relations: the self-adjoint case, the difference and word families, the Cesàro rate under a one-sided gap, the lazy chain

`def:summably_mixing` — `main.tex:262` (with the sentence `main.tex:271` and the remark
`main.tex:273–274`). Not marked here: the label is marked in `EGF/Defs.lean`
(`EGF.IsSummablyL2Mixing`). This file (target `T-egf-sg-relations`, DEC-298 (3), DEC-299;
SYNTHESIS "For the Lean plan" B4, B5, B7) relates the gap notions N1–N4 of
`EGF.SpectralGap.Operators` and `EGF.SpectralGap.Bridges`. It proves no printed statement of the
paper.

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ and such that the $L^2$-mixing
> coefficients given by, […] with $H = \{\varphi \in L^2(\lambda)~|~\|\varphi\|_2 = 1 \text{ and }
> \int_{s\in \Statespace} \varphi(s)=0\}$ are summable: $\sum_{n\geq 0} \gamma_n < +\infty$.
> (`main.tex:262–268`)

> The technical summably $L^2$-mixing property informally means that iterating the Markov kernel
> $\pi$ is averaging out functions fast enough to ensure that the sum of errors is finite. In
> contrast, ergodicity alone ensures the convergence of $\varphi \pi^n$ in the much weaker Cesaro
> sense. (`main.tex:271`)

> This property is in particular satisfied if the policy $\pi$ induces a Koopman operator
> $\phi \mapsto \frac{d (\phi\lambda)\pi}{d\lambda}$ on $L^2(\Statespace)$, which has a so-called
> {\it spectral gap} \cite{conze2013ergodicity}. Informally the spectrum of the Koopman operator
> is bounded away from 1 on the subspace $\{\phi~|~\int \phi d\lambda =0\}$.
> In this case, the convergence of iterates by $\pi$ is exponential. (`main.tex:273–274`)

## What is proved (no `sorry`)

| | |
|---|---|
| `normGap_iff_of_isSelfAdjoint`, `norm_pow_of_isSelfAdjoint`, `hasPowContraction_iff_hasNormGap_of_isSelfAdjoint`, `hasNormGap_iff_of_isSelfAdjoint`, `…_markovOp₀_…_of_symm` | (1) B4, self-adjoint `T` over `ℝ` or `ℂ`: N2 ⇔ N1 plus a bottom bound, `‖Tⁿ‖ = ‖T‖ⁿ`, N2 ⇔ N3 ⇔ Gelfand radius `< 1`; symmetric families |
| `adjoint_markovOp_comp_self`, `normGap_markovOp₀_iff`, `norm_markovOp₀_sq`, `gap_markovOp₀_difference_bounds`, `normGap_markovOp₀_iff_differences` | (2) B5: `P*P` is the Markov operator of `{Φᵢ ∘ Φⱼ⁻¹}` with weights `αᵢαⱼ`; `‖P₀‖ ≤ c` ⇔ its one-sided gap `c²`; `g ≤ g' ≤ 2g` |
| `markovOp_wordWeights`, `powContraction_markovOp₀_iff`, `isSummablyL2Mixing_of_oneSidedGap_differenceWord` | (2) B5: `Pᵐ` is the Markov operator of the words; N3 ⇔ N1 of their difference family, a certificate of summable mixing |
| `OneSidedGap.singularValueGap`, `SingularValueGap.oneSidedGap`, `singularValueGap_of_additiveReversibilization` | (4) N1 ⇒ N4 with `γ ≥ 1 − c`; N4 ⇒ N1 for contractions; `γ ≥ γ_A`, sharpening Chatterjee's `γ ≥ γ_A/2` |
| `norm_cesaro_le`, `norm_cesaro_markovOp₀_le`, `norm_cesaro_markovOp_sub_const_le`, `OneSidedGap.exists_inverse_one_sub`, `OneSidedGap.existsUnique_poisson`, `isCoercive_one_sub` | (3) B7: N1 ⇒ `‖(1/n)∑_{k<n} Pᵏ‖ ≤ 2/(n(1 − c))`; `I − P` invertible, `‖(I − P)⁻¹‖ ≤ 1/(1 − c)` |
| `integral_cesaro_transfer_sq_le`, `hasOneSidedSpectralGap_iff_hasNoAlmostInvariantVectors` | any Markov `π`, `λ` finite, `λπ = λ`: under a one-sided gap `γ`, `:271` with the rate `2/(nγ)` for `φπᵏ`; the two one-sided forms of `:273` agree |
| `OneSidedGap.normGap_lazyOp`, `lazyOp_markovOp₀_fin`, `isSummablyL2Mixing_lazy_of_oneSidedGap`, `…_of_hasBGSpectralGap` | (3) under N1 with constant `c < 1`, the lazy chain `(I + P)/2` has N2 `√((1 + c)/2)`; it is the EGF kernel with the identity added, summably mixing |

## Hypothesis checklist

| paper | here |
|---|---|
| `π` a Markov kernel on `(S, λ)` (`:262`), "induces a Koopman operator" on `L²` (`:273`) | ⚠ strengthened: `λ` finite (`L²₀`); for `markovOp₀`, constant weights and `μ`-preserving moves (`:219` has `αⁱ(s)`); the transfer statements take any Markov `π` with `λπ = λ` |
| `{φ ∣ ∫ φ dλ = 0}` (`:273`) | ✓ carried: `L2Zero 𝕜 μ`, `𝕜 = ℝ` or `ℂ` |
| "spectral gap", "bounded away from 1" (`:273`) | ✓ carried, one notion per statement, named: N1 `OneSidedGap`, N2 `NormGap`, N3 `PowContraction`, N4 `SingularValueGap` |
| "the convergence of iterates … is exponential" (`:274`) | a conclusion, not a hypothesis: under N1 only the lazy chain converges exponentially (`isSummablyL2Mixing_lazy_of_oneSidedGap`); `π` itself in the Cesàro sense, at rate `O(1/n)` (`norm_cesaro_le`) |
| "ergodicity alone … the Cesaro sense" (`:271`) | ⚠ strengthened (N1, not ergodicity) to a rate: `integral_cesaro_transfer_sq_le` |
| — | ⚠ strengthened, named where used: `0 ≤ c` (`not_normGap_iff_zero_space`), `n ≠ 0`, `‖T‖ ≤ 1` (`αᵢ ≥ 0`, `∑ αᵢ = 1`), invertible moves `X ≃ᵐ X` (difference family; Bridges' `isSummablyL2Mixing_of_powContraction`) |

## SCOPE (disclosed)

No `sorry`. `def:summably_mixing` is not marked. **Weights.** Every statement on `markovOp` or
`markovOp₀` covers constant weights only (a Koopman average); position-dependent weights `αⁱ(s)`
are covered only by the statements on Bridges' `transferOp₀` (any Markov kernel leaving the
finite `λ` invariant): `norm_transferOp₀_le_one`, `integral_cesaro_transfer_sq_le`, `…exists_cesaro_rate`,
`hasOneSidedSpectralGap_iff_hasNoAlmostInvariantVectors`, `…hasNormGap_lazyOp_transferOp₀`,
`exists_poisson_transferOp₀`. The abstract statements hold for any operator `T` meeting the hypotheses each one names. The
difference family needs invertible moves (`P*` is a Markov operator of maps only then); the word
family does not. The roadmap's B4 iff omits `0 ≤ c` and is false on the zero space
(`RoadmapNormGapIff`, `not_roadmapNormGapIff`); both corrected forms are proved. The lazy kernel `(δ + π)/2` of a
kernel with position-dependent weights is not built; its transfer `(I + T)/2` is. The Cesàro rate
holds over `ℝ` and `ℂ` directly (no complexification). The word-length transfer is Operators'
`IsKazhdanPair.of_words`. Reuses Bridges' `SingularValueGap`, `HasSingularValueGap`; nothing
ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-sg-relations` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

noncomputable section

/-! ## (1) B4: the self-adjoint case -/

section SelfAdjoint

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- N1 is monotone in its constant: `Re⟨Tx, x⟩ ≤ c‖x‖²` and `c ≤ d` give `Re⟨Tx, x⟩ ≤ d‖x‖²`. Any
operator. -/
theorem OneSidedGap.mono {T : E →L[𝕜] E} {c d : ℝ} (h : OneSidedGap T c) (hcd : c ≤ d) :
    OneSidedGap T d := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hcd (sq_nonneg _))

/-- `|Re⟨Tx, x⟩| ≤ ‖T‖‖x‖²` (Cauchy–Schwarz). Any operator. -/
theorem abs_re_inner_le_norm_mul_sq (T : E →L[𝕜] E) (x : E) :
    |RCLike.re ⟪T x, x⟫_𝕜| ≤ ‖T‖ * ‖x‖ ^ 2 :=
  calc |RCLike.re ⟪T x, x⟫_𝕜| ≤ ‖⟪T x, x⟫_𝕜‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := by gcongr; exact T.le_opNorm x
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

/-- **N2 bounds the quadratic form from below**: `‖T‖ ≤ c` gives `−c‖x‖² ≤ Re⟨Tx, x⟩`. Any operator;
with `NormGap.oneSidedGap` (Operators) N2 is a two-sided quadratic bound. -/
theorem NormGap.neg_le_re_inner {T : E →L[𝕜] E} {c : ℝ} (h : NormGap T c) (x : E) :
    -c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  have h1 := abs_re_inner_le_norm_mul_sq T x
  have h2 : ‖T‖ * ‖x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have h3 := neg_abs_le (RCLike.re ⟪T x, x⟫_𝕜)
  linarith

/-- **B4, the norm of a self-adjoint operator is its numerical radius**: for `T` self-adjoint on a
Hilbert space over `𝕜 = ℝ` or `ℂ` and `c ≥ 0`, `‖T‖ ≤ c ↔ ∀ x, |Re⟨Tx, x⟩| ≤ c‖x‖²`
(`ContinuousLinearMap.norm_eq_iSup_rayleighQuotient`, Mathlib `Rayleigh.lean`;
`roberts1997geometric`, Remark to Theorem 2, `[V]`). The `𝕜`-version of Bridges' real
`norm_le_iff_abs_inner_le_of_isSelfAdjoint`. -/
theorem normGap_iff_abs_re_inner_le_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 ≤ c) :
    NormGap T c ↔ ∀ x, |RCLike.re ⟪T x, x⟫_𝕜| ≤ c * ‖x‖ ^ 2 := by
  constructor
  · intro h x
    exact (abs_re_inner_le_norm_mul_sq T x).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  · intro h
    change ‖T‖ ≤ c
    rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
    refine ciSup_le fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hc]
    have hxn : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      abs_div, abs_of_pos hxn, div_le_iff₀ hxn]
    exact h x

/-- **B4, N2 is N1 plus a bottom bound** (self-adjoint `T`, `c ≥ 0`):
`‖T‖ ≤ c ↔ Re⟨Tx, x⟩ ≤ c‖x‖² ∧ −c‖x‖² ≤ Re⟨Tx, x⟩` for every `x`. The hypothesis `0 ≤ c` is needed
on the zero space (`not_normGap_iff_zero_space`); `normGap_iff_of_isSelfAdjoint_of_nontrivial` drops
it on a nontrivial space. -/
theorem normGap_iff_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E} (hT : IsSelfAdjoint T)
    {c : ℝ} (hc : 0 ≤ c) :
    NormGap T c ↔ OneSidedGap T c ∧ ∀ x, -c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  rw [normGap_iff_abs_re_inner_le_of_isSelfAdjoint hT hc]
  simp only [abs_le, OneSidedGap, neg_mul]
  exact ⟨fun h => ⟨fun x => (h x).2, fun x => (h x).1⟩, fun h x => ⟨h.2 x, h.1 x⟩⟩

/-- **B4 on a nontrivial space, for every real `c`**:
`NormGap T c ↔ OneSidedGap T c ∧ ∀ x, −c‖x‖² ≤ Re⟨Tx, x⟩` for `T` self-adjoint (for `c < 0` both
sides are false). -/
theorem normGap_iff_of_isSelfAdjoint_of_nontrivial [CompleteSpace E] [Nontrivial E]
    {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) (c : ℝ) :
    NormGap T c ↔ OneSidedGap T c ∧ ∀ x, -c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  rcases le_or_gt 0 c with hc | hc
  · exact normGap_iff_of_isSelfAdjoint hT hc
  · constructor
    · intro h
      exact absurd ((norm_nonneg T).trans h) (not_le.2 hc)
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx⟩ := exists_ne (0 : E)
      have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
      have h3 := h1 x
      have h4 := h2 x
      have h5 := mul_neg_of_neg_of_pos hc hx2
      linarith

/-- `‖T^{2m}‖ = ‖T^m‖²` for self-adjoint `T`: `T^m` is self-adjoint and `‖A*A‖ = ‖A‖²`
(`ContinuousLinearMap.norm_adjoint_comp_self`). Over `ℝ` as over `ℂ`. -/
theorem norm_pow_two_mul_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) (m : ℕ) : ‖T ^ (2 * m)‖ = ‖T ^ m‖ ^ 2 := by
  have h1 : ContinuousLinearMap.adjoint (T ^ m) = T ^ m := by
    rw [← adjoint_pow, hT.adjoint_eq]
  rw [two_mul, pow_add, sq, ← ContinuousLinearMap.norm_adjoint_comp_self, h1]
  rfl

/-- `‖T^{2^k}‖ = ‖T‖^{2^k}` for self-adjoint `T` (Mathlib's `IsSelfAdjoint.norm_pow_two_pow` does
not apply to `E →L[𝕜] E` through its `Star` instance; proved by hand). -/
theorem norm_pow_two_pow_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) (k : ℕ) : ‖T ^ 2 ^ k‖ = ‖T‖ ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', norm_pow_two_mul_of_isSelfAdjoint hT, ih, ← pow_mul, mul_comm]

/-- **B4, `‖Tⁿ‖ = ‖T‖ⁿ` for a self-adjoint `T`, `n ≠ 0`**, over `ℝ` and `ℂ` alike, from the
C*-identity: `‖T‖^{2^n} = ‖T^{2^n}‖ ≤ ‖Tⁿ‖‖T‖^{2^n − n}`. On the zero space `‖T⁰‖ = 0 ≠ 1`, hence
`n ≠ 0` (dropped in `norm_pow_of_isSelfAdjoint_of_nontrivial`). -/
theorem norm_pow_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E} (hT : IsSelfAdjoint T)
    {n : ℕ} (hn : n ≠ 0) : ‖T ^ n‖ = ‖T‖ ^ n := by
  refine le_antisymm (norm_opPow_le T n) ?_
  rcases eq_or_lt_of_le (norm_nonneg T) with h0 | hpos
  · rw [← h0, zero_pow hn]; exact norm_nonneg (T ^ n)
  have hk : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h2 := norm_pow_two_pow_of_isSelfAdjoint hT n
  have hsplit : T ^ 2 ^ n = T ^ n * T ^ (2 ^ n - n) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have h3 : ‖T‖ ^ 2 ^ n ≤ ‖T ^ n‖ * ‖T‖ ^ (2 ^ n - n) := by
    rw [← h2, hsplit]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_opPow_le T _) (norm_nonneg (T ^ n)))
  have h4 : ‖T‖ ^ 2 ^ n = ‖T‖ ^ n * ‖T‖ ^ (2 ^ n - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [h4] at h3
  exact le_of_mul_le_mul_right h3 (pow_pos hpos _)

/-- `‖Tⁿ‖ = ‖T‖ⁿ` for every `n` on a nontrivial space (`T` self-adjoint). -/
theorem norm_pow_of_isSelfAdjoint_of_nontrivial [CompleteSpace E] [Nontrivial E]
    {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) (n : ℕ) : ‖T ^ n‖ = ‖T‖ ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id
  · exact norm_pow_of_isSelfAdjoint hT hn

/-- **B4, N3 is a norm bound for self-adjoint `T`**: `‖Tᵐ‖ ≤ c ↔ ‖T‖ᵐ ≤ c` (`m ≠ 0`). -/
theorem powContraction_iff_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    PowContraction T m c ↔ ‖T‖ ^ m ≤ c := by
  rw [PowContraction, norm_pow_of_isSelfAdjoint hT hm]

/-- **B4, N2 ⇔ N3 for a self-adjoint operator**: some power is a strict contraction iff `‖T‖ < 1`.
-/
theorem hasPowContraction_iff_hasNormGap_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) : HasPowContraction T ↔ HasNormGap T := by
  refine ⟨?_, HasNormGap.hasPowContraction⟩
  rintro ⟨m, c, hm, hc, h⟩
  rw [powContraction_iff_of_isSelfAdjoint hT hm.ne' c] at h
  refine ⟨‖T‖, ?_, le_rfl⟩
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg T) hm.ne').1 (h.trans_lt hc)

/-- **B4, N2 ⇔ Gelfand radius `< 1` for a self-adjoint operator**, over `ℝ` and `ℂ` (through
`spectralRadiusLt_iff_of_isSelfAdjoint` of Operators; `roberts1997geometric` Remark to Theorem 2,
`kontoyiannis2011geometric` Lemma 2.2, both `[V]`, for reversible chains). -/
theorem hasNormGap_iff_spectralRadiusLt_one_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) : HasNormGap T ↔ SpectralRadiusLt T 1 := by
  rw [spectralRadiusLt_iff_of_isSelfAdjoint hT 1]
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨one_pos, lt_of_le_of_lt h hc⟩
  · rintro ⟨-, h⟩
    exact ⟨‖T‖, h, le_rfl⟩

/-- **B4, N1 gives N2 once the bottom of the spectrum is bounded**: for `T` self-adjoint,
`Re⟨Tx, x⟩ ≤ c‖x‖²` and `−b‖x‖² ≤ Re⟨Tx, x⟩` give `‖T‖ ≤ max(c, b, 0)` (on a nontrivial space
`max(c, b) ≥ 0` already). -/
theorem OneSidedGap.normGap_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) {c b : ℝ} (h : OneSidedGap T c)
    (hb : ∀ x, -b * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜) : NormGap T (max (max c b) 0) := by
  have hcd : c ≤ max (max c b) 0 := (le_max_left c b).trans (le_max_left _ _)
  have hbd : b ≤ max (max c b) 0 := (le_max_right c b).trans (le_max_left _ _)
  refine (normGap_iff_of_isSelfAdjoint hT (le_max_right _ _)).2 ⟨h.mono hcd, fun x => ?_⟩
  have h1 := hb x
  have h2 : -(max (max c b) 0) * ‖x‖ ^ 2 ≤ -b * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_le_neg hbd) (sq_nonneg _)
  linarith

/-- **B4, qualitatively**: a self-adjoint `T` has a norm gap iff it has a one-sided gap and its
numerical range stays above some `−b > −1`. -/
theorem hasNormGap_iff_of_isSelfAdjoint [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) :
    HasNormGap T ↔ HasOneSidedGap T ∧ ∃ b < 1, ∀ x, -b * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨⟨c, hc, h.oneSidedGap⟩, c, hc, h.neg_le_re_inner⟩
  · rintro ⟨⟨c, hc, h⟩, b, hb, hb'⟩
    exact ⟨_, max_lt (max_lt hc hb) one_pos, h.normGap_of_isSelfAdjoint hT hb'⟩

end SelfAdjoint

/-- **The roadmap's form of B4 without `0 ≤ c` is false**: on the zero space
`EuclideanSpace ℝ (Fin 0)` the zero operator is self-adjoint, satisfies `OneSidedGap 0 (−1)` and the
bottom bound with `c = −1`, and `‖0‖ ≤ −1` fails. Hence the hypothesis `0 ≤ c` of
`normGap_iff_of_isSelfAdjoint` (or `[Nontrivial E]`). -/
theorem not_normGap_iff_zero_space :
    ¬ (NormGap (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)) (-1) ↔
      OneSidedGap (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)) (-1) ∧
        ∀ x : EuclideanSpace ℝ (Fin 0), -(-1) * ‖x‖ ^ 2 ≤
          RCLike.re ⟪(0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)) x, x⟫_ℝ) := by
  intro h
  have hx : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 := fun x => Subsingleton.elim x 0
  have h2 := h.2 ⟨fun x => by simp [hx x], fun x => by simp [hx x]⟩
  have h3 : (0 : ℝ) ≤ -1 :=
    (norm_nonneg (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0))).trans h2
  norm_num at h3

/-- **The roadmap's form of B4, as a `Prop`**: for every self-adjoint `T` of a real Hilbert space
and every real `c`, `NormGap T c ↔ OneSidedGap T c ∧ ∀ x, −c‖x‖² ≤ ⟪Tx, x⟫`
(`papers/egf/programme/roadmap.toml`, `T-egf-sg-relations` (1)). False on the zero space:
`not_roadmapNormGapIff`; true with `0 ≤ c` (`normGap_iff_of_isSelfAdjoint`) or on a nontrivial space
(`normGap_iff_of_isSelfAdjoint_of_nontrivial`). -/
def RoadmapNormGapIff : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (T : E →L[ℝ] E),
    IsSelfAdjoint T → ∀ c : ℝ,
      (NormGap T c ↔ OneSidedGap T c ∧ ∀ x, -c * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_ℝ)

/-- **The roadmap's form of B4 refuted**: the zero operator of `EuclideanSpace ℝ (Fin 0)` with
`c = −1` (`not_normGap_iff_zero_space`). -/
theorem not_roadmapNormGapIff : ¬ RoadmapNormGapIff := fun h =>
  not_normGap_iff_zero_space (h (EuclideanSpace ℝ (Fin 0)) 0 (IsSelfAdjoint.zero _) (-1))

section SymmetricFamily

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]

/-- **A symmetric family: `‖P₀ⁿ‖ = ‖P₀‖ⁿ`** (`n ≠ 0`). Constant weights `αᵢ` (any sign), invertible
`μ`-preserving moves paired with their inverses by `σ` as in `isSelfAdjoint_markovOp₀`;
position-dependent weights not covered. -/
theorem norm_markovOp₀_pow_of_symm (α : ι → ℝ) (e : ι → X ≃ᵐ X)
    (he : ∀ i, MeasurePreserving (e i) μ μ) (σ : Equiv.Perm ι)
    (hσe : ∀ i x, e (σ i) x = (e i).symm x) (hσα : ∀ i, α (σ i) = α i) {n : ℕ} (hn : n ≠ 0) :
    ‖markovOp₀ 𝕜 α he ^ n‖ = ‖markovOp₀ 𝕜 α he‖ ^ n := by
  exact norm_pow_of_isSelfAdjoint (isSelfAdjoint_markovOp₀ α e he σ hσe hσα) hn

/-- **For a symmetric family, N2 ⇔ N3 for `P₀`** (constant weights, any sign; invertible moves
paired by `σ`). -/
theorem hasPowContraction_markovOp₀_iff_of_symm (α : ι → ℝ) (e : ι → X ≃ᵐ X)
    (he : ∀ i, MeasurePreserving (e i) μ μ) (σ : Equiv.Perm ι)
    (hσe : ∀ i x, e (σ i) x = (e i).symm x) (hσα : ∀ i, α (σ i) = α i) :
    HasPowContraction (markovOp₀ 𝕜 α he) ↔ HasNormGap (markovOp₀ 𝕜 α he) := by
  exact hasPowContraction_iff_hasNormGap_of_isSelfAdjoint (isSelfAdjoint_markovOp₀ α e he σ hσe hσα)

/-- **For a symmetric family, N2 ⇔ N1 plus a bottom bound for `P₀`** (constant weights, any sign;
invertible moves paired by `σ`). With N2 ⇔ N3 ⇔ Gelfand radius `< 1` this is the self-adjoint case
of C-30's criterion. -/
theorem hasNormGap_markovOp₀_iff_of_symm (α : ι → ℝ) (e : ι → X ≃ᵐ X)
    (he : ∀ i, MeasurePreserving (e i) μ μ) (σ : Equiv.Perm ι)
    (hσe : ∀ i x, e (σ i) x = (e i).symm x) (hσα : ∀ i, α (σ i) = α i) :
    HasNormGap (markovOp₀ 𝕜 α he) ↔ HasOneSidedGap (markovOp₀ 𝕜 α he) ∧
      ∃ b < 1, ∀ x, -b * ‖x‖ ^ 2 ≤ RCLike.re ⟪markovOp₀ 𝕜 α he x, x⟫_𝕜 := by
  exact hasNormGap_iff_of_isSelfAdjoint (isSelfAdjoint_markovOp₀ α e he σ hσe hσα)

end SymmetricFamily

/-! ## (2) B5: `‖P₀‖²` is the one-sided bound of `P₀*P₀`; the difference and word families -/

section NormSquare

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- `Re⟨T*T x, x⟩ = ‖Tx‖²`. Any operator on a Hilbert space. -/
theorem re_inner_adjoint_comp_self_apply [CompleteSpace E] (T : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪(ContinuousLinearMap.adjoint T ∘L T) x, x⟫_𝕜 = ‖T x‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq]

/-- **B5, `‖T‖² ` is the one-sided bound of `T*T`**: for `c ≥ 0`, `‖T‖ ≤ c ↔ Re⟨T*T x, x⟩ ≤ c²‖x‖²`
(`oszmaniec2020epsilon` Lemma 4, `varju2013random` §2.1, `[V]`: the C*-identity). Any operator;
`c ≥ 0` is needed (`T = 0`, `c = −1`). -/
theorem normGap_iff_oneSidedGap_adjoint_comp_self [CompleteSpace E] (T : E →L[𝕜] E) {c : ℝ}
    (hc : 0 ≤ c) : NormGap T c ↔ OneSidedGap (ContinuousLinearMap.adjoint T ∘L T) (c ^ 2) := by
  simp only [OneSidedGap, re_inner_adjoint_comp_self_apply]
  change ‖T‖ ≤ c ↔ _
  constructor
  · intro h x
    calc ‖T x‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2
      _ ≤ (c * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h (norm_nonneg _)) 2
      _ = c ^ 2 * ‖x‖ ^ 2 := by ring
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
    have h1 : ‖T x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by rw [mul_pow]; exact h x
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-- **The gaps of `T` and `T*T` are comparable** (`varju2013random` §2.1, `sowik2023calculable`
(51)): for `‖T‖ ≤ 1`, `1 − ‖T‖ ≤ 1 − ‖T*T‖ ≤ 2(1 − ‖T‖)`. -/
theorem gap_adjoint_comp_self_bounds [CompleteSpace E] (T : E →L[𝕜] E) (hT : ‖T‖ ≤ 1) :
    1 - ‖T‖ ≤ 1 - ‖ContinuousLinearMap.adjoint T ∘L T‖ ∧
      1 - ‖ContinuousLinearMap.adjoint T ∘L T‖ ≤ 2 * (1 - ‖T‖) := by
  rw [ContinuousLinearMap.norm_adjoint_comp_self]
  have h0 := norm_nonneg T
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (1 - ‖T‖)]

/-- **The pairwise-difference identity**: for weights summing to `1` (any sign) and `Uᵢ` isometric
at `x`, `‖∑ αᵢUᵢx‖² = ‖x‖² − ½ ∑ᵢⱼ αᵢαⱼ‖Uᵢx − Uⱼx‖²`. No invertibility. -/
theorem norm_avgOp_apply_sq {ι : Type*} [Fintype ι] {α : ι → ℝ} (U : ι → E →L[𝕜] E) (x : E)
    (hα1 : ∑ i, α i = 1) (hU : ∀ i, ‖U i x‖ = ‖x‖) :
    ‖avgOp 𝕜 α U x‖ ^ 2 =
      ‖x‖ ^ 2 - (1 / 2) * ∑ i, ∑ j, α i * α j * ‖U i x - U j x‖ ^ 2 := by
  have hre : ∀ i j, RCLike.re ⟪U i x, U j x⟫_𝕜 = ‖x‖ ^ 2 - (1 / 2) * ‖U i x - U j x‖ ^ 2 :=
    fun i j => by rw [@norm_sub_sq 𝕜, hU i, hU j]; ring
  rw [← @inner_self_eq_norm_sq 𝕜, avgOp_apply, sum_inner, map_sum]
  simp_rw [inner_sum, map_sum, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, hre]
  have hS : ∑ i, ∑ j, α i * α j * ‖x‖ ^ 2 = ‖x‖ ^ 2 := by
    calc ∑ i, ∑ j, α i * α j * ‖x‖ ^ 2 = ∑ i, α i * ((∑ j, α j) * ‖x‖ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ‖x‖ ^ 2 := by rw [hα1, ← Finset.sum_mul, hα1, one_mul, one_mul]
  calc ∑ i, ∑ j, α i * (α j * (‖x‖ ^ 2 - 1 / 2 * ‖U i x - U j x‖ ^ 2))
      = ∑ i, ∑ j, (α i * α j * ‖x‖ ^ 2 - 1 / 2 * (α i * α j * ‖U i x - U j x‖ ^ 2)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ j, α i * α j * ‖x‖ ^ 2 - 1 / 2 * ∑ i, ∑ j, α i * α j * ‖U i x - U j x‖ ^ 2 := by
        simp_rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [hS]

/-- **N2 of an average of isometries as a Kazhdan-type bound on pairwise differences**: for weights
summing to `1` and `c ≥ 0`, `‖∑ αᵢUᵢ‖ ≤ c ↔ (1 − c²)‖x‖² ≤ ½ ∑ᵢⱼ αᵢαⱼ‖Uᵢx − Uⱼx‖²` for every `x`. -/
theorem normGap_avgOp_iff {ι : Type*} [Fintype ι] {α : ι → ℝ} {U : ι → E →L[𝕜] E}
    (hα1 : ∑ i, α i = 1) (hU : ∀ i x, ‖U i x‖ = ‖x‖) {c : ℝ} (hc : 0 ≤ c) :
    NormGap (avgOp 𝕜 α U) c ↔
      ∀ x, (1 - c ^ 2) * ‖x‖ ^ 2 ≤ (1 / 2) * ∑ i, ∑ j, α i * α j * ‖U i x - U j x‖ ^ 2 := by
  change ‖avgOp 𝕜 α U‖ ≤ c ↔ _
  rw [ContinuousLinearMap.opNorm_le_iff hc]
  refine forall_congr' fun x => ?_
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity : 0 ≤ c * ‖x‖) two_ne_zero,
    norm_avgOp_apply_sq U x hα1 (fun i => hU i x), mul_pow]
  constructor <;> intro h <;> linarith

end NormSquare

section Difference

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {𝕜 : Type*} [RCLike 𝕜]
variable {ι : Type*}

/-- **The weights of the difference family**: `α_{(i, j)} = αᵢαⱼ` on `ι × ι`. -/
def differenceWeights (α : ι → ℝ) (ij : ι × ι) : ℝ := α ij.1 * α ij.2

/-- **The moves of the difference family**: `x ↦ Φᵢ(Φⱼ⁻¹ x)` on `ι × ι`, whose Koopman operator is
`U_{Φⱼ}* U_{Φᵢ}` (`koopman_differenceMoves`, with the convention `U_Φ U_Ψ = U_{Ψ ∘ Φ}` of
`koopman_comp`). -/
def differenceMoves (e : ι → X ≃ᵐ X) (ij : ι × ι) : X ≃ᵐ X := (e ij.2).symm.trans (e ij.1)

/-- `differenceMoves e (i, j) x = eᵢ(eⱼ⁻¹ x)`. -/
theorem differenceMoves_apply (e : ι → X ≃ᵐ X) (i j : ι) (x : X) :
    differenceMoves e (i, j) x = e i ((e j).symm x) := rfl

/-- The moves of the difference family preserve `μ`. -/
theorem measurePreserving_differenceMoves {e : ι → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) (ij : ι × ι) :
    MeasurePreserving (differenceMoves e ij) μ μ :=
  (he ij.1).comp (MeasurePreserving.symm (e ij.2) (he ij.2))

/-- **The check of the roadmap's convention**: `U_{Φᵢ ∘ Φⱼ⁻¹} = U_{Φⱼ}* U_{Φᵢ}` (`adjoint_koopman`,
`koopman_comp`). -/
theorem koopman_differenceMoves {e : ι → X ≃ᵐ X} (he : ∀ i, MeasurePreserving (e i) μ μ)
    (i j : ι) :
    koopman 𝕜 (measurePreserving_differenceMoves he (i, j)) =
      ContinuousLinearMap.adjoint (koopman 𝕜 (he j)) ∘L koopman 𝕜 (he i) := by
  rw [adjoint_koopman (e j) (he j), ← koopman_comp]
  exact koopman_congr _ _ fun x => rfl

/-- **The diagonal of the difference family is the identity**: `Φᵢ ∘ Φᵢ⁻¹ = id`. -/
theorem differenceMoves_self (e : ι → X ≃ᵐ X) (i : ι) (x : X) : differenceMoves e (i, i) x = x := by
  exact (e i).apply_symm_apply x

/-- The difference family is symmetric: the move at `(j, i)` is the inverse of the move at `(i, j)`.
-/
theorem differenceMoves_swap (e : ι → X ≃ᵐ X) (i j : ι) (x : X) :
    differenceMoves e (j, i) x = (differenceMoves e (i, j)).symm x := by
  rfl

variable [Fintype ι]

/-- **B5, `P*P` is the Markov operator of the difference family** on `L²`:
`(∑ αᵢU_{Φᵢ})* (∑ αᵢU_{Φᵢ}) = ∑ᵢⱼ αᵢαⱼ U_{Φᵢ ∘ Φⱼ⁻¹}` (the identity behind `‖π(μ̌ * μ)‖ = ‖π(μ)‖²`
of `bekka2016spectral` Proposition 3.4, `[V]`). Constant weights (any sign), invertible
`μ`-preserving moves. -/
theorem adjoint_markovOp_comp_self (α : ι → ℝ) {e : ι → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) :
    ContinuousLinearMap.adjoint (markovOp 𝕜 α he) ∘L markovOp 𝕜 α he =
      markovOp 𝕜 (differenceWeights α) (measurePreserving_differenceMoves he) := by
  rw [adjoint_markovOp α e he, markovOp, markovOp, markovOp, avgOp, avgOp, avgOp,
    ContinuousLinearMap.finsetSum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_finsetSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.comp_smul, smul_smul, koopman_differenceMoves, adjoint_koopman,
    differenceWeights, RCLike.ofReal_mul, mul_comm]

variable [IsFiniteMeasure μ]

/-- **B5 on `L²₀`**: `P₀*P₀` is the Markov operator on `L²₀` of the difference family. Constant
weights (any sign), invertible moves. -/
theorem adjoint_markovOp₀_comp_self (α : ι → ℝ) {e : ι → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) :
    ContinuousLinearMap.adjoint (markovOp₀ 𝕜 α he) ∘L markovOp₀ 𝕜 α he =
      markovOp₀ 𝕜 (differenceWeights α) (measurePreserving_differenceMoves he) := by
  rw [adjoint_markovOp₀ α e he]
  ext1 f
  apply Subtype.ext
  rw [ContinuousLinearMap.comp_apply, coe_markovOp₀_apply, coe_markovOp₀_apply,
    coe_markovOp₀_apply, ← ContinuousLinearMap.comp_apply, ← adjoint_markovOp α e he,
    adjoint_markovOp_comp_self]

/-- **B5, `‖P₀‖² = ‖P₀*P₀‖`** with `P₀*P₀` the difference family's operator. Constant weights,
invertible moves. -/
theorem norm_markovOp₀_sq (α : ι → ℝ) {e : ι → X ≃ᵐ X} (he : ∀ i, MeasurePreserving (e i) μ μ) :
    ‖markovOp₀ 𝕜 α he‖ ^ 2 =
      ‖markovOp₀ 𝕜 (differenceWeights α) (measurePreserving_differenceMoves he)‖ := by
  rw [← adjoint_markovOp₀_comp_self, ContinuousLinearMap.norm_adjoint_comp_self, sq]

/-- **The gap of `P₀` and that of the difference family are comparable**: `g ≤ g' ≤ 2g` with
`g = 1 − ‖P₀‖`, `g'` the same for the difference family (`varju2013random` §2.1,
`sowik2023calculable` (51)). Constant weights `αᵢ ≥ 0`, `∑ αᵢ = 1`; invertible moves. -/
theorem gap_markovOp₀_difference_bounds {α : ι → ℝ} {e : ι → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) :
    1 - ‖markovOp₀ 𝕜 α he‖ ≤
        1 - ‖markovOp₀ 𝕜 (differenceWeights α) (measurePreserving_differenceMoves he)‖ ∧
      1 - ‖markovOp₀ 𝕜 (differenceWeights α) (measurePreserving_differenceMoves he)‖ ≤
        2 * (1 - ‖markovOp₀ 𝕜 α he‖) := by
  rw [← adjoint_markovOp₀_comp_self]
  exact gap_adjoint_comp_self_bounds _ (norm_markovOp₀_le_one he hα0 hα1)

/-- **B5, the roadmap's `norm_sq_markovOp₀`**: for `c ≥ 0`, `‖P₀‖ ≤ c` iff the difference family's
Markov operator on `L²₀` has the one-sided gap `c²`. Constant weights (any sign), invertible moves.
-/
theorem normGap_markovOp₀_iff (α : ι → ℝ) {e : ι → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) {c : ℝ} (hc : 0 ≤ c) :
    NormGap (markovOp₀ 𝕜 α he) c ↔
      OneSidedGap (markovOp₀ 𝕜 (differenceWeights α) (measurePreserving_differenceMoves he))
        (c ^ 2) := by
  rw [normGap_iff_oneSidedGap_adjoint_comp_self _ hc, adjoint_markovOp₀_comp_self]

/-- The difference weights sum to `(∑ αᵢ)²`. -/
theorem sum_differenceWeights (α : ι → ℝ) : ∑ ij, differenceWeights α ij = (∑ i, α i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  rfl

/-- **The difference family is a symmetric family** (`σ = Prod.swap`), so its Markov operator on
`L²₀` is self-adjoint, as `P₀*P₀` must be. -/
theorem isSelfAdjoint_markovOp₀_differenceWeights (α : ι → ℝ) {e : ι → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) :
    IsSelfAdjoint (markovOp₀ 𝕜 (differenceWeights α) (measurePreserving_differenceMoves he)) := by
  refine isSelfAdjoint_markovOp₀ _ _ _ (Equiv.prodComm ι ι) (fun ij x => ?_) (fun ij => ?_)
  · exact differenceMoves_swap e ij.1 ij.2 x
  · simp [differenceWeights, mul_comm]

omit [IsFiniteMeasure μ] in
/-- **The difference family is lazy**: its Markov operator is `(∑ αᵢ²)·1` plus the Markov operator
of the off-diagonal pairs (the identity carries the weight `∑ αᵢ²`). Constant weights, invertible
moves. -/
theorem markovOp_differenceWeights_eq_lazy [DecidableEq ι] (α : ι → ℝ) {e : ι → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) :
    markovOp 𝕜 (differenceWeights α) (measurePreserving_differenceMoves he) =
      ((∑ i, α i ^ 2 : ℝ) : 𝕜) • 1 +
        markovOp 𝕜 (fun ij => if ij.1 = ij.2 then 0 else differenceWeights α ij)
          (measurePreserving_differenceMoves he) := by
  have hdiag : ∀ i, koopman 𝕜 (measurePreserving_differenceMoves he (i, i)) = 1 :=
    fun i => koopman_eq_one _ fun x => differenceMoves_self e i x
  have hsplit : ∀ ij : ι × ι, differenceWeights α ij =
      (if ij.1 = ij.2 then differenceWeights α ij else 0) +
        (if ij.1 = ij.2 then 0 else differenceWeights α ij) := fun ij => by
    split_ifs <;> simp
  rw [markovOp, avgOp, markovOp, avgOp]
  conv_lhs => arg 2; ext ij; rw [hsplit ij, RCLike.ofReal_add, add_smul]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type, RCLike.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [differenceWeights, hdiag, sq]
  · intro j _ hji
    simp [Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **N2 of `P₀` on pairwise differences, with no invertibility**: for weights summing to `1` (any
sign) and `c ≥ 0`, `‖P₀‖ ≤ c ↔ (1 − c²)‖f‖² ≤ ½ ∑ᵢⱼ αᵢαⱼ‖f ∘ Φᵢ − f ∘ Φⱼ‖²` on `L²₀`. Constant
weights; `μ`-preserving moves. -/
theorem normGap_markovOp₀_iff_differences {α : ι → ℝ} {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hα1 : ∑ i, α i = 1) {c : ℝ} (hc : 0 ≤ c) :
    NormGap (markovOp₀ 𝕜 α hΦ) c ↔ ∀ f : L2Zero 𝕜 μ, (1 - c ^ 2) * ‖f‖ ^ 2 ≤
      (1 / 2) * ∑ i, ∑ j, α i * α j * ‖koopman₀ 𝕜 (hΦ i) f - koopman₀ 𝕜 (hΦ j) f‖ ^ 2 := by
  exact normGap_avgOp_iff (𝕜 := 𝕜) (E := L2Zero 𝕜 μ) (U := fun i => koopman₀ 𝕜 (hΦ i)) hα1
    (fun i x => norm_koopman₀_apply (hΦ i) x) hc

end Difference

section Word

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}

/-- **The weights of the word family**: `α_w = ∏ₖ α_{w k}` for `w : Fin m → ι`. -/
def wordWeights (α : ι → ℝ) (m : ℕ) (w : Fin m → ι) : ℝ := ∏ k, α (w k)

/-- **The moves of the word family**: `w ↦ Φ_{w(m−1)} ∘ ⋯ ∘ Φ_{w 0}`, the letter `w 0` applied first
(the right action `x Φ_{i₁} ⋯ Φ_{iₜ}` of `main.tex:221`). -/
def wordMap (Φ : ι → X → X) : (m : ℕ) → (Fin m → ι) → X → X
  | 0, _ => id
  | m + 1, w => wordMap Φ m (Fin.tail w) ∘ Φ (w 0)

/-- `wordMap` for invertible moves, as a measurable equivalence. -/
def wordEquiv (e : ι → X ≃ᵐ X) : (m : ℕ) → (Fin m → ι) → X ≃ᵐ X
  | 0, _ => MeasurableEquiv.refl X
  | m + 1, w => (e (w 0)).trans (wordEquiv e m (Fin.tail w))

omit [MeasurableSpace X] in
/-- **The order check**: `wordMap Φ 2 ![i, j] x = Φⱼ(Φᵢ x)`. -/
theorem wordMap_two (Φ : ι → X → X) (i j : ι) (x : X) : wordMap Φ 2 ![i, j] x = Φ j (Φ i x) := by
  rfl

/-- `wordEquiv` is `wordMap` of the underlying maps. -/
theorem coe_wordEquiv (e : ι → X ≃ᵐ X) (m : ℕ) (w : Fin m → ι) :
    ⇑(wordEquiv e m w) = wordMap (fun i => ⇑(e i)) m w := by
  induction m with
  | zero => rfl
  | succ m ih => rw [wordEquiv, MeasurableEquiv.coe_trans, ih]; rfl

/-- The words of `μ`-preserving maps preserve `μ`. -/
theorem measurePreserving_wordMap {Φ : ι → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ)
    (m : ℕ) (w : Fin m → ι) : MeasurePreserving (wordMap Φ m w) μ μ := by
  induction m with
  | zero => exact MeasurePreserving.id μ
  | succ m ih => exact (ih (Fin.tail w)).comp (hΦ (w 0))

/-- The words of invertible `μ`-preserving maps preserve `μ`. -/
theorem measurePreserving_wordEquiv {e : ι → X ≃ᵐ X} (he : ∀ i, MeasurePreserving (e i) μ μ)
    (m : ℕ) (w : Fin m → ι) : MeasurePreserving (wordEquiv e m w) μ μ := by
  rw [coe_wordEquiv]
  exact measurePreserving_wordMap (Φ := fun i => ⇑(e i)) he m w

/-- The word weights sum to `(∑ αᵢ)ᵐ` (`Fintype.sum_pow`). -/
theorem sum_wordWeights [Fintype ι] (α : ι → ℝ) (m : ℕ) :
    ∑ w, wordWeights α m w = (∑ i, α i) ^ m := by
  rw [Fintype.sum_pow]
  rfl

variable [Fintype ι]

/-- **B5, `Pᵐ` is the Markov operator of the word family**: `(∑ αᵢU_{Φᵢ})ᵐ = ∑_w α_w U_{Φ_w}` on
`L²`. Constant weights (any sign), `μ`-preserving moves (no invertibility). -/
theorem markovOp_wordWeights (α : ι → ℝ) {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (m : ℕ) :
    markovOp 𝕜 (wordWeights α m) (measurePreserving_wordMap hΦ m) = markovOp 𝕜 α hΦ ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, markovOp, avgOp, Fintype.sum_unique]
    simp only [wordWeights, Finset.univ_eq_empty, Finset.prod_empty, RCLike.ofReal_one, one_smul]
    exact koopman_eq_one _ fun x => rfl
  | succ m ih =>
    rw [pow_succ', ← ih, ContinuousLinearMap.mul_def, markovOp, avgOp, markovOp, avgOp,
      markovOp, avgOp, ContinuousLinearMap.finsetSum_comp]
    conv_lhs => rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_finsetSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ContinuousLinearMap.comp_smul, smul_smul, ← koopman_comp, ← RCLike.ofReal_mul]
    congr 1
    simp [wordWeights, Fin.prod_univ_succ, Fin.consEquiv]

variable [IsFiniteMeasure μ]

/-- `P₀ᵐ` is the Markov operator on `L²₀` of the word family (constant weights, `μ`-preserving
moves). -/
theorem markovOp₀_wordWeights (α : ι → ℝ) {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (m : ℕ) :
    markovOp₀ 𝕜 (wordWeights α m) (measurePreserving_wordMap hΦ m) = markovOp₀ 𝕜 α hΦ ^ m := by
  ext1 f
  apply Subtype.ext
  rw [coe_markovOp₀_apply, coe_markovOp₀_pow_apply, markovOp_wordWeights]

omit [Fintype ι] [IsFiniteMeasure μ] in
/-- The Markov operator depends on the maps only, pointwise. -/
theorem markovOp_congr [Fintype ι] (α : ι → ℝ) {Φ Ψ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hΨ : ∀ i, MeasurePreserving (Ψ i) μ μ)
    (h : ∀ i x, Φ i x = Ψ i x) : markovOp 𝕜 α hΦ = markovOp 𝕜 α hΨ := by
  obtain rfl : Φ = Ψ := funext fun i => funext (h i)
  rfl

omit [Fintype ι] in
/-- The Markov operator on `L²₀` depends on the maps only, pointwise. -/
theorem markovOp₀_congr [Fintype ι] (α : ι → ℝ) {Φ Ψ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hΨ : ∀ i, MeasurePreserving (Ψ i) μ μ)
    (h : ∀ i x, Φ i x = Ψ i x) : markovOp₀ 𝕜 α hΦ = markovOp₀ 𝕜 α hΨ := by
  obtain rfl : Φ = Ψ := funext fun i => funext (h i)
  rfl

/-- `P₀ᵐ` is the Markov operator on `L²₀` of the words of invertible moves. -/
theorem markovOp₀_wordEquiv (α : ι → ℝ) {e : ι → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) (m : ℕ) :
    markovOp₀ 𝕜 (wordWeights α m) (measurePreserving_wordEquiv he m) = markovOp₀ 𝕜 α he ^ m := by
  rw [← markovOp₀_wordWeights α he m]
  exact markovOp₀_congr _ _ _ fun w x => by rw [coe_wordEquiv]

/-- **B5, the certificate format of C-30's notion for non-symmetric families**: for `c ≥ 0`,
`‖P₀ᵐ‖ ≤ c` iff the difference family of the words of length `m` has the one-sided gap `c²` on `L²₀`
(`lubetzky2017random`, `[P]` in the note: a radius bound alone gives no finite-`n` rate, hence N3 as the
certificate). Constant weights (any sign), invertible moves. -/
theorem powContraction_markovOp₀_iff (α : ι → ℝ) {e : ι → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    PowContraction (markovOp₀ 𝕜 α he) m c ↔
      OneSidedGap (markovOp₀ 𝕜 (differenceWeights (wordWeights α m))
        (measurePreserving_differenceMoves (measurePreserving_wordEquiv he m))) (c ^ 2) := by
  rw [PowContraction, ← markovOp₀_wordEquiv α he m]
  exact normGap_markovOp₀_iff (wordWeights α m) (measurePreserving_wordEquiv he m) hc

end Word

section Certificate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p : ℕ}

/-- **A one-sided certificate of summable mixing for non-symmetric families**: if the difference
family of the words of length `m` has a one-sided gap `d < 1` on the real `L²₀`, the EGF kernel
`π(x) = ∑ αᵢ δ_{Φᵢ x}` is summably `L²`-mixing (with `λ̂ = λ`) and its iterates decay exponentially
(through `powContraction_markovOp₀_iff` and Bridges' `isSummablyL2Mixing_of_powContraction`).
Constant weights `αᵢ ≥ 0`, `∑ αᵢ = 1`; invertible moves. -/
theorem isSummablyL2Mixing_of_oneSidedGap_differenceWord {α : Fin p → ℝ} {e : Fin p → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) {m : ℕ}
    {d : ℝ} (h : OneSidedGap (markovOp₀ ℝ (differenceWeights (wordWeights α m))
        (measurePreserving_differenceMoves (measurePreserving_wordEquiv he m))) d) (hd : d < 1) :
    IsSummablyL2Mixing (egfKernelConst α he) μ ∧ HasExponentialL2Decay (egfKernelConst α he) μ := by
  have hd' : 0 ≤ max d 0 := le_max_right _ _
  have hd'1 : max d 0 < 1 := max_lt hd one_pos
  have hsq : Real.sqrt (max d 0) ^ 2 = max d 0 := Real.sq_sqrt hd'
  have hpow : PowContraction (markovOp₀ ℝ α he) m (Real.sqrt (max d 0)) := by
    rw [powContraction_markovOp₀_iff α he m (Real.sqrt_nonneg _), hsq]
    exact h.mono (le_max_left _ _)
  refine isSummablyL2Mixing_of_powContraction he hα0 hα1 hpow ?_
  rw [Real.sqrt_lt' one_pos, one_pow]
  exact hd'1

end Certificate

/-! ## (3) B7: N4, the Cesàro rate, the Poisson equation, the lazy chain -/

section Cesaro

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **(4) N1 ⇒ N4**: `Re⟨Tx, x⟩ ≤ c‖x‖²` gives `‖Tx − x‖ ≥ (1 − c)‖x‖` (`γ ≥ 1 − c` for Chatterjee's gap `γ`).
Any operator; no contraction needed. -/
theorem OneSidedGap.singularValueGap {T : E →L[𝕜] E} {c : ℝ} (h : OneSidedGap T c) :
    SingularValueGap T (1 - c) := by
  intro x
  have h1 : RCLike.re ⟪x - T x, x⟫_𝕜 = ‖x‖ ^ 2 - RCLike.re ⟪T x, x⟫_𝕜 := by
    rw [inner_sub_left, map_sub, inner_self_eq_norm_sq]
  have h2 : RCLike.re ⟪x - T x, x⟫_𝕜 ≤ ‖T x - x‖ * ‖x‖ := by
    rw [← norm_neg (T x - x), neg_sub]; exact re_inner_le_norm _ _
  have h3 := h x
  rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
  · rw [← hx, mul_zero]; exact norm_nonneg _
  · have h4 : (1 - c) * ‖x‖ * ‖x‖ ≤ ‖T x - x‖ * ‖x‖ := by
      have : (1 - c) * ‖x‖ * ‖x‖ = ‖x‖ ^ 2 - c * ‖x‖ ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_right h4 hx

/-- **N4 ⇒ N1 for a contraction**: `‖Tx − x‖ ≥ γ‖x‖`, `γ ≥ 0`, `‖T‖ ≤ 1` give
`Re⟨Tx, x⟩ ≤ (1 − γ²/2)‖x‖²` (`chatterjee2025spectral` Theorem 1.3, `γ ≤ √(2γ_A)`, `[V]`). -/
theorem SingularValueGap.oneSidedGap {T : E →L[𝕜] E} {γ : ℝ} (h : SingularValueGap T γ)
    (hγ : 0 ≤ γ) (hT : ‖T‖ ≤ 1) : OneSidedGap T (1 - γ ^ 2 / 2) := by
  intro x
  have h1 := @norm_sub_sq 𝕜 _ _ _ _ (T x) x
  have h2 : ‖T x‖ ≤ ‖x‖ :=
    (T.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg x))
  have h3 : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : (γ * ‖x‖) ^ 2 ≤ ‖T x - x‖ ^ 2 := pow_le_pow_left₀ (by positivity) (h x) 2
  rw [mul_pow] at h4
  linarith

/-- **N1 ⇔ N4 for a contraction**, with `γ²/2 ≤ 1 − c ≤ γ`. -/
theorem hasOneSidedGap_iff_hasSingularValueGap {T : E →L[𝕜] E} (hT : ‖T‖ ≤ 1) :
    HasOneSidedGap T ↔ HasSingularValueGap T := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨1 - c, by linarith, h.singularValueGap⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨1 - γ ^ 2 / 2, by have := pow_pos hγ 2; linarith, h.oneSidedGap hγ.le hT⟩

/-- **N1 sees only the additive reversibilization** `A = (T + T*)/2`:
`OneSidedGap A c ↔ OneSidedGap T c`. -/
theorem oneSidedGap_additiveReversibilization_iff [CompleteSpace E] {T : E →L[𝕜] E} {c : ℝ} :
    OneSidedGap ((((2 : ℝ)⁻¹ : ℝ) : 𝕜) • (T + ContinuousLinearMap.adjoint T)) c ↔
      OneSidedGap T c := by
  have hadj : ∀ x, RCLike.re ⟪ContinuousLinearMap.adjoint T x, x⟫_𝕜 = RCLike.re ⟪T x, x⟫_𝕜 :=
    fun x => by rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, RCLike.conj_re]
  have h : ∀ x, RCLike.re ⟪((((2 : ℝ)⁻¹ : ℝ) : 𝕜) • (T + ContinuousLinearMap.adjoint T)) x, x⟫_𝕜 =
      RCLike.re ⟪T x, x⟫_𝕜 := fun x => by
    rw [_root_.smul_apply, _root_.add_apply, inner_smul_left, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, inner_add_left, map_add, hadj]
    ring
  simp only [OneSidedGap, h]

/-- **The reader's sharpening of `chatterjee2025spectral` Theorem 1.3** (`[P]` in the note, proved
here): `γ ≥ γ_A`, i.e. a one-sided gap `c` of `(T + T*)/2` gives `‖Tx − x‖ ≥ (1 − c)‖x‖`
(Chatterjee's printed constant is `½`). -/
theorem singularValueGap_of_additiveReversibilization [CompleteSpace E] {T : E →L[𝕜] E}
    {c : ℝ} (h : OneSidedGap ((((2 : ℝ)⁻¹ : ℝ) : 𝕜) • (T + ContinuousLinearMap.adjoint T)) c) :
    SingularValueGap T (1 - c) :=
  (oneSidedGap_additiveReversibilization_iff.1 h).singularValueGap

/-- **B7, the Cesàro sums are bounded under N1**: for a contraction `T` with `Re⟨Tx, x⟩ ≤ c‖x‖²`,
`c < 1`, `‖∑_{k<n} Tᵏ‖ ≤ 2/(1 − c)` for every `n`. Proof without inverting `I − T`:
`(I − T)∑_{k<n} Tᵏ = I − Tⁿ` and `‖(I − T)y‖ ≥ (1 − c)‖y‖`. -/
theorem norm_sum_pow_le {T : E →L[𝕜] E} {c : ℝ} (h : OneSidedGap T c) (hc : c < 1)
    (hT : ‖T‖ ≤ 1) (n : ℕ) : ‖∑ k ∈ Finset.range n, T ^ k‖ ≤ 2 / (1 - c) := by
  have hc0 : 0 < 1 - c := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  set S := ∑ k ∈ Finset.range n, T ^ k with hS
  have hAS : (1 - T) * S = 1 - T ^ n := mul_neg_geom_sum T n
  have h1 : ‖T (S y) - S y‖ = ‖(1 - T ^ n) y‖ := by
    rw [← hAS, mul_apply_eq_comp, ← norm_neg]
    congr 1
    simp
  have h2 : ‖(1 - T ^ n) y‖ ≤ 2 * ‖y‖ := by
    have hn1 : ‖T ^ n‖ ≤ 1 := (norm_opPow_le T n).trans (pow_le_one₀ (norm_nonneg _) hT)
    calc ‖(1 - T ^ n) y‖ ≤ ‖1 - T ^ n‖ * ‖y‖ := (1 - T ^ n).le_opNorm y
      _ ≤ (‖(1 : E →L[𝕜] E)‖ + ‖T ^ n‖) * ‖y‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (1 + 1) * ‖y‖ := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = 2 * ‖y‖ := by ring
  have h3 := h.singularValueGap (S y)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
  linarith

/-- **B7, the Cesàro rate under N1** (`chatterjee2025spectral` Lemma 3.1, `[V]`, in the EGF
normalisation): `‖(1/n)∑_{k<n} Tᵏ‖ ≤ 2/(n(1 − c))` for a contraction with a one-sided gap `c < 1`
(`n = 0` included, both sides `0`). No self-adjointness. -/
theorem norm_cesaro_le {T : E →L[𝕜] E} {c : ℝ} (h : OneSidedGap T c) (hc : c < 1)
    (hT : ‖T‖ ≤ 1) (n : ℕ) :
    ‖(n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, T ^ k‖ ≤ 2 / (n * (1 - c)) := by
  rw [norm_smul, norm_inv, RCLike.norm_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hS := norm_sum_pow_le h hc hT n
    have hc0 : 0 < 1 - c := by linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, T ^ k‖ ≤ (n : ℝ)⁻¹ * (2 / (1 - c)) := by gcongr
      _ = 2 / (n * (1 - c)) := by field_simp

/-- **B7 in Mathlib's vocabulary**: `‖birkhoffAverage 𝕜 T id n x‖ ≤ 2‖x‖/(n(1 − c))`, the
quantitative counterpart of `ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`
(Mathlib `MeanErgodic.lean`), which `EGF.Markov.tendsto_birkhoffAverage_densityActionL2` uses
(C-39's route). `T` a contraction with a one-sided gap `c < 1`; no self-adjointness. -/
theorem norm_birkhoffAverage_le {T : E →L[𝕜] E} {c : ℝ} (h : OneSidedGap T c) (hc : c < 1)
    (hT : ‖T‖ ≤ 1) (n : ℕ) (x : E) :
    ‖birkhoffAverage 𝕜 T _root_.id n x‖ ≤ 2 * ‖x‖ / (n * (1 - c)) := by
  have heq : birkhoffAverage 𝕜 T _root_.id n x = ((n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, T ^ k) x := by
    simp [birkhoffAverage, birkhoffSum, ContinuousLinearMap.coe_pow']
  rw [heq]
  calc ‖((n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, T ^ k) x‖
      ≤ ‖(n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, T ^ k‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 / (n * (1 - c)) * ‖x‖ := by gcongr; exact norm_cesaro_le h hc hT n
    _ = 2 * ‖x‖ / (n * (1 - c)) := by ring

/-- **Lax–Milgram for `I − T`**: on a Hilbert space over `ℝ` or `ℂ`, a one-sided gap `c < 1` makes
`I − T` coercive, hence invertible, with `‖(I − T)⁻¹‖ ≤ 1/(1 − c)` (the argument of Mathlib's
`IsCoercive.range_eq_top`, run over `𝕜`, then `ContinuousLinearMap.isUnit_iff_bijective`). Any
operator. -/
theorem OneSidedGap.exists_inverse_one_sub [CompleteSpace E] {T : E →L[𝕜] E} {c : ℝ}
    (h : OneSidedGap T c) (hc : c < 1) :
    ∃ R : E →L[𝕜] E, (1 - T) * R = 1 ∧ R * (1 - T) = 1 ∧ ‖R‖ ≤ 1 / (1 - c) := by
  have hc0 : 0 < 1 - c := by linarith
  have happ : ∀ x, (1 - T) x = x - T x := fun x => by simp
  have hcoer : ∀ x, (1 - c) * ‖x‖ ^ 2 ≤ RCLike.re ⟪(1 - T) x, x⟫_𝕜 := fun x => by
    rw [happ, inner_sub_left, map_sub, inner_self_eq_norm_sq]
    have := h x
    linarith
  have hbelow : ∀ x, (1 - c) * ‖x‖ ≤ ‖(1 - T) x‖ := fun x => by
    have := h.singularValueGap x
    rw [happ, ← norm_neg (x - T x), neg_sub]
    exact this
  have hinj : Function.Injective ⇑(1 - T : E →L[𝕜] E) := by
    intro x y hxy
    have h1 := hbelow (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h1
    have h2 : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have hclosed : IsClosed (LinearMap.range ((1 - T : E →L[𝕜] E) : E →ₗ[𝕜] E) : Set E) := by
    have hanti : AntilipschitzWith (⟨1 / (1 - c), by positivity⟩ : ℝ≥0) ⇑(1 - T : E →L[𝕜] E) :=
      ContinuousLinearMap.antilipschitz_of_bound _ fun x => by
        change ‖x‖ ≤ 1 / (1 - c) * ‖(1 - T) x‖
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc0, mul_comm]
        exact hbelow x
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    exact hanti.isClosed_range (1 - T).uniformContinuous
  have hsurj : LinearMap.range ((1 - T : E →L[𝕜] E) : E →ₗ[𝕜] E) = ⊤ := by
    haveI : CompleteSpace (LinearMap.range ((1 - T : E →L[𝕜] E) : E →ₗ[𝕜] E)) :=
      hclosed.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    have h0 : ⟪(1 - T) w, w⟫_𝕜 = 0 :=
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w) hw
    have h1 := hcoer w
    rw [h0, map_zero] at h1
    have h2 : ‖w‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w‖]
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg w])
  have hbij : Function.Bijective ⇑(1 - T : E →L[𝕜] E) := ⟨hinj, LinearMap.range_eq_top.1 hsurj⟩
  obtain ⟨u, hu⟩ := ContinuousLinearMap.isUnit_iff_bijective.2 hbij
  refine ⟨↑u⁻¹, by rw [← hu, Units.mul_inv], by rw [← hu, Units.inv_mul], ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have h1 := hbelow ((↑u⁻¹ : E →L[𝕜] E) y)
  have h2 : (1 - T) ((↑u⁻¹ : E →L[𝕜] E) y) = y := by
    rw [← mul_apply_eq_comp, ← hu, Units.mul_inv, one_apply_eq_self]
  rw [h2] at h1
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc0, mul_comm]
  exact h1

/-- `∑_{k<n} Tᵏ = (I − Tⁿ)(I − T)⁻¹` (`geom_sum_mul_neg`). -/
theorem sum_pow_eq_mul_inverse {T R : E →L[𝕜] E} (hR : (1 - T) * R = 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, T ^ k = (1 - T ^ n) * R := by
  calc ∑ k ∈ Finset.range n, T ^ k = (∑ k ∈ Finset.range n, T ^ k) * ((1 - T) * R) := by
        rw [hR, mul_one]
    _ = ((∑ k ∈ Finset.range n, T ^ k) * (1 - T)) * R := by rw [mul_assoc]
    _ = (1 - T ^ n) * R := by rw [geom_sum_mul_neg]

/-- **The Poisson equation** (`chatterjee2025spectral` Lemma 3.1's `Lf = g − µg`, `[V]`): under a
one-sided gap `c < 1`, `f − Tf = g` has exactly one solution with `‖f‖ ≤ ‖g‖/(1 − c)` (and no other: `R(I − T) = I` in `OneSidedGap.exists_inverse_one_sub`). Any operator. -/
theorem OneSidedGap.existsUnique_poisson [CompleteSpace E] {T : E →L[𝕜] E} {c : ℝ}
    (h : OneSidedGap T c) (hc : c < 1) (g : E) :
    ∃! f : E, f - T f = g ∧ ‖f‖ ≤ ‖g‖ / (1 - c) := by
  obtain ⟨R, hR1, hR2, hRn⟩ := h.exists_inverse_one_sub hc
  have hc0 : 0 < 1 - c := by linarith
  refine ⟨R g, ⟨?_, ?_⟩, ?_⟩
  · have := congrArg (fun A => A g) hR1
    simpa [mul_apply_eq_comp] using this
  · calc ‖R g‖ ≤ ‖R‖ * ‖g‖ := R.le_opNorm g
      _ ≤ 1 / (1 - c) * ‖g‖ := by gcongr
      _ = ‖g‖ / (1 - c) := by ring
  · rintro f ⟨hf, -⟩
    have := congrArg (fun A => A f) hR2
    simp only [mul_apply_eq_comp, one_apply_eq_self] at this
    rw [← this, ← hf]
    simp

/-- **The lazy chain** `(I + T)/2`. -/
def lazyOp (T : E →L[𝕜] E) : E →L[𝕜] E := (((2 : ℝ)⁻¹ : ℝ) : 𝕜) • (1 + T)

/-- `(I + T)/2 x = (x + Tx)/2`. -/
theorem lazyOp_apply (T : E →L[𝕜] E) (x : E) :
    lazyOp T x = (((2 : ℝ)⁻¹ : ℝ) : 𝕜) • (x + T x) := rfl

/-- `Re⟨(I + T)/2 x, x⟩ = (‖x‖² + Re⟨Tx, x⟩)/2`. -/
theorem re_inner_lazyOp (T : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪lazyOp T x, x⟫_𝕜 = (‖x‖ ^ 2 + RCLike.re ⟪T x, x⟫_𝕜) / 2 := by
  rw [lazyOp_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_add_left,
    map_add, inner_self_eq_norm_sq]
  ring

/-- N1 of the lazy chain with constant `(1 + c)/2` is N1 of `T` with constant `c`. -/
theorem oneSidedGap_lazyOp_iff {T : E →L[𝕜] E} {c : ℝ} :
    OneSidedGap (lazyOp T) ((1 + c) / 2) ↔ OneSidedGap T c := by
  simp only [OneSidedGap, re_inner_lazyOp]
  constructor
  · intro h x; have := h x; linarith
  · intro h x; have := h x; linarith

/-- **The lazy chain of a contraction has its numerical range in `[0, 1]`**:
`Re⟨(I + T)/2 x, x⟩ ≥ 0` (its bottom is bounded). -/
theorem re_inner_lazyOp_nonneg {T : E →L[𝕜] E} (hT : ‖T‖ ≤ 1) (x : E) :
    0 ≤ RCLike.re ⟪lazyOp T x, x⟫_𝕜 := by
  rw [re_inner_lazyOp]
  have h1 := abs_re_inner_le_norm_mul_sq T x
  have h2 : ‖T‖ * ‖x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
  have h3 := neg_abs_le (RCLike.re ⟪T x, x⟫_𝕜)
  linarith

/-- **B7, the lazy chain**: a contraction with `Re⟨Tx, x⟩ ≤ c‖x‖²` has `‖(I + T)/2‖ ≤ √((1 + c)/2)`
(SYNTHESIS B7, `[D]`, proved here). Any operator, no self-adjointness. -/
theorem OneSidedGap.normGap_lazyOp {T : E →L[𝕜] E} {c : ℝ} (h : OneSidedGap T c)
    (hT : ‖T‖ ≤ 1) : NormGap (lazyOp T) (Real.sqrt ((1 + c) / 2)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have h1 : ‖lazyOp T x‖ ^ 2 ≤ (1 + c) / 2 * ‖x‖ ^ 2 := by
    rw [lazyOp_apply, norm_smul, RCLike.norm_ofReal, mul_pow, @norm_add_sq 𝕜,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have h2 := h x
    have h3 : RCLike.re ⟪x, T x⟫_𝕜 = RCLike.re ⟪T x, x⟫_𝕜 := by
      rw [← inner_conj_symm, RCLike.conj_re]
    have h4 : ‖T x‖ ≤ ‖x‖ :=
      (T.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg x))
    have h5 : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    rw [h3]
    linarith
  calc ‖lazyOp T x‖ = Real.sqrt (‖lazyOp T x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 + c) / 2 * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt ((1 + c) / 2) * ‖x‖ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- A one-sided gap of a contraction gives the lazy chain a norm gap. -/
theorem HasOneSidedGap.hasNormGap_lazyOp {T : E →L[𝕜] E} (h : HasOneSidedGap T)
    (hT : ‖T‖ ≤ 1) : HasNormGap (lazyOp T) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨Real.sqrt ((1 + c) / 2), ?_, h.normGap_lazyOp hT⟩
  rw [Real.sqrt_lt' one_pos]
  linarith

end Cesaro

/-- **Over `ℝ`, `I − T` is coercive in Mathlib's sense** (`IsCoercive`, Mathlib `NormedSpace.lean`,
the hypothesis of `IsCoercive.continuousLinearEquivOfBilin`, `LaxMilgram.lean`): the bilinear form
`⟨(I − T)u, v⟩` has constant `1 − c`. -/
theorem isCoercive_one_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {c : ℝ} (h : OneSidedGap T c) (hc : c < 1) :
    IsCoercive ((innerSL ℝ).comp (1 - T)) := by
  refine ⟨1 - c, by linarith, fun u => ?_⟩
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have h1 := h u
  rw [RCLike.re_to_real] at h1
  have h2 : ⟪(1 - T) u, u⟫_ℝ = ‖u‖ ^ 2 - ⟪T u, u⟫_ℝ := by
    have : (1 - T) u = u - T u := by simp
    rw [this, inner_sub_left, real_inner_self_eq_norm_sq]
  rw [h2]
  have h3 : (1 - c) * ‖u‖ * ‖u‖ = ‖u‖ ^ 2 - c * ‖u‖ ^ 2 := by ring
  linarith

section MarkovCesaro

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]

/-- **B7 for the Markov operator on `L²₀`**: a one-sided gap `c < 1` of `P₀` gives
`‖(1/n)∑_{k<n} P₀ᵏ‖ ≤ 2/(n(1 − c))`, over `ℝ` and `ℂ` alike. Constant weights `αᵢ ≥ 0`, `∑ αᵢ = 1`
(for `‖P₀‖ ≤ 1`); `μ`-preserving moves. -/
theorem norm_cesaro_markovOp₀_le {α : ι → ℝ} {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) {c : ℝ}
    (h : OneSidedGap (markovOp₀ 𝕜 α hΦ) c) (hc : c < 1) (n : ℕ) :
    ‖(n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, markovOp₀ 𝕜 α hΦ ^ k‖ ≤ 2 / (n * (1 - c)) := by
  exact norm_cesaro_le h hc (norm_markovOp₀_le_one hΦ hα0 hα1) n

/-- **B7 on `L²` in Chatterjee's form**: for `g ∈ L²` and the constant `a` with `g − a` of mean
zero, `‖(1/n)∑_{k<n} Pᵏg − a‖ ≤ 2‖g − a‖/(n(1 − c))` (`n ≠ 0`). Constant weights `αᵢ ≥ 0`,
`∑ αᵢ = 1`; `μ`-preserving moves. -/
theorem norm_cesaro_markovOp_sub_const_le {α : ι → ℝ} {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) {c : ℝ}
    (h : OneSidedGap (markovOp₀ 𝕜 α hΦ) c) (hc : c < 1) (g : Lp 𝕜 2 μ) (a : 𝕜)
    (hg : g - Lp.const 2 μ a ∈ L2Zero 𝕜 μ) {n : ℕ} (hn : n ≠ 0) :
    ‖(n : 𝕜)⁻¹ • ∑ k ∈ Finset.range n, (markovOp 𝕜 α hΦ ^ k) g - Lp.const 2 μ a‖ ≤
      2 * ‖g - Lp.const 2 μ a‖ / (n * (1 - c)) := by
  set k : Lp 𝕜 2 μ := Lp.const 2 μ a with hk
  set g₀ : L2Zero 𝕜 μ := ⟨g - k, hg⟩ with hg₀
  have hPk : ∀ j, (markovOp 𝕜 α hΦ ^ j) k = k := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, markovOp_const_of_sum_eq_one hΦ hα1]
  have hn' : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hvec : (n : 𝕜)⁻¹ • ∑ j ∈ Finset.range n, (markovOp 𝕜 α hΦ ^ j) g - k =
      (((n : 𝕜)⁻¹ • ∑ j ∈ Finset.range n, markovOp₀ 𝕜 α hΦ ^ j) g₀ : Lp 𝕜 2 μ) := by
    have h1 : ∀ j, (markovOp 𝕜 α hΦ ^ j) g = (markovOp 𝕜 α hΦ ^ j) (g - k) + k := fun j => by
      rw [map_sub, hPk, sub_add_cancel]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜,
      smul_add, smul_smul, inv_mul_cancel₀ hn', one_smul, add_sub_cancel_right,
      _root_.smul_apply, _root_.sum_apply, Submodule.coe_smul, Submodule.coe_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (coe_markovOp₀_pow_apply α hΦ j g₀).symm
  rw [hvec, ← Submodule.coe_norm]
  have hg₀n : ‖g₀‖ = ‖g - k‖ := by rw [Submodule.coe_norm]
  calc ‖((n : 𝕜)⁻¹ • ∑ j ∈ Finset.range n, markovOp₀ 𝕜 α hΦ ^ j) g₀‖
      ≤ ‖(n : 𝕜)⁻¹ • ∑ j ∈ Finset.range n, markovOp₀ 𝕜 α hΦ ^ j‖ * ‖g₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 / (n * (1 - c)) * ‖g₀‖ := by
        gcongr; exact norm_cesaro_markovOp₀_le hΦ hα0 hα1 h hc n
    _ = 2 * ‖g - k‖ / (n * (1 - c)) := by rw [hg₀n]; ring

/-- **The Poisson equation on `L²₀`**: a one-sided gap `c < 1` of `P₀` solves `f − P₀f = g` uniquely
with `‖f‖ ≤ ‖g‖/(1 − c)`. Constant weights (any sign); `μ`-preserving moves. -/
theorem exists_poisson_markovOp₀ {α : ι → ℝ} {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) {c : ℝ}
    (h : OneSidedGap (markovOp₀ 𝕜 α hΦ) c) (hc : c < 1) (g : L2Zero 𝕜 μ) :
    ∃! f : L2Zero 𝕜 μ, f - markovOp₀ 𝕜 α hΦ f = g ∧ ‖f‖ ≤ ‖g‖ / (1 - c) := by
  exact h.existsUnique_poisson hc g

/-- The weights of the lazy family indexed by `Option ι`: `1/2` on the identity, `αᵢ/2` on `Φᵢ`. -/
def lazyWeights (α : ι → ℝ) : Option ι → ℝ
  | none => 1 / 2
  | some i => α i / 2

/-- The moves of the lazy family indexed by `Option ι`: the identity, then the `Φᵢ`. -/
def lazyMoves (Φ : ι → X → X) : Option ι → X → X
  | none => id
  | some i => Φ i

omit [IsFiniteMeasure μ] [Fintype ι] in
/-- The lazy moves preserve `μ`. -/
theorem measurePreserving_lazyMoves {Φ : ι → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) :
    ∀ o, MeasurePreserving (lazyMoves Φ o) μ μ
  | none => MeasurePreserving.id μ
  | some i => hΦ i

omit [IsFiniteMeasure μ] in
/-- **The lazy chain of `P` is a Markov operator**: `(I + P)/2` is the Markov operator of the family
with the identity added at weight `1/2` and the other weights halved. Constant weights,
`μ`-preserving moves. -/
theorem lazyOp_markovOp (α : ι → ℝ) {Φ : ι → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) :
    lazyOp (markovOp 𝕜 α hΦ) = markovOp 𝕜 (lazyWeights α) (measurePreserving_lazyMoves hΦ) := by
  rw [lazyOp, markovOp, markovOp, avgOp, avgOp, Fintype.sum_option, smul_add, Finset.smul_sum]
  congr 1
  · rw [koopman_eq_one (measurePreserving_lazyMoves hΦ none) fun x => rfl]
    simp [lazyWeights]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← RCLike.ofReal_mul]
    congr 2
    simp only [lazyWeights]
    ring

/-- The lazy chain of `P₀` is the Markov operator on `L²₀` of the lazy family. -/
theorem lazyOp_markovOp₀ (α : ι → ℝ) {Φ : ι → X → X} (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) :
    lazyOp (markovOp₀ 𝕜 α hΦ) = markovOp₀ 𝕜 (lazyWeights α) (measurePreserving_lazyMoves hΦ) := by
  ext1 f
  apply Subtype.ext
  rw [coe_markovOp₀_apply, ← lazyOp_markovOp α hΦ, lazyOp_apply, lazyOp_apply]
  simp only [Submodule.coe_smul, Submodule.coe_add, coe_markovOp₀_apply]

/-- **The lazy family has a norm gap under N1**: `OneSidedGap P₀ c` gives
`‖P₀^{lazy}‖ ≤ √((1 + c)/2)`. Constant weights `αᵢ ≥ 0`, `∑ αᵢ = 1`; `μ`-preserving moves. -/
theorem normGap_lazyOp_markovOp₀ {α : ι → ℝ} {Φ : ι → X → X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) {c : ℝ}
    (h : OneSidedGap (markovOp₀ 𝕜 α hΦ) c) :
    NormGap (markovOp₀ 𝕜 (lazyWeights α) (measurePreserving_lazyMoves hΦ))
      (Real.sqrt ((1 + c) / 2)) := by
  rw [← lazyOp_markovOp₀]
  exact h.normGap_lazyOp (norm_markovOp₀_le_one hΦ hα0 hα1)

end MarkovCesaro

section TransferKernel

variable {X : Type*} [MeasurableSpace X] {π : ProbabilityTheory.Kernel X X}
  [ProbabilityTheory.IsMarkovKernel π] {μ : Measure X} [IsFiniteMeasure μ] (hinv : μ.bind π = μ)

/-- The paper's transfer operator `φ ↦ d((φλ)π)/dλ` on `L²₀` is a contraction, for any Markov kernel
`π` leaving the finite `λ` invariant (`Markov.norm_densityActionL2_le`). -/
theorem norm_transferOp₀_le_one : ‖transferOp₀ π μ hinv‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, Submodule.coe_norm, Submodule.coe_norm]
  change ‖Markov.densityActionL2 π μ hinv (f : Lp ℝ 2 μ)‖ ≤ _
  calc ‖Markov.densityActionL2 π μ hinv (f : Lp ℝ 2 μ)‖
      ≤ ‖Markov.densityActionL2 π μ hinv‖ * ‖(f : Lp ℝ 2 μ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖(f : Lp ℝ 2 μ)‖ := by gcongr; exact Markov.norm_densityActionL2_le π μ hinv
    _ = ‖(f : Lp ℝ 2 μ)‖ := one_mul _

include hinv in
/-- **The two one-sided forms of `main.tex:273`'s gloss coincide**: for any Markov kernel `π`
leaving the finite `λ` invariant (position-dependent weights included),
`HasOneSidedSpectralGap π λ ↔ HasNoAlmostInvariantVectors π λ` (N1 ⇔ N4 for the contraction
`transferOp₀`, through Bridges' `hasOneSidedSpectralGap_iff_transferOp₀`,
`hasNoAlmostInvariantVectors_iff_transferOp₀`). -/
theorem hasOneSidedSpectralGap_iff_hasNoAlmostInvariantVectors :
    HasOneSidedSpectralGap π μ ↔ HasNoAlmostInvariantVectors π μ := by
  rw [hasOneSidedSpectralGap_iff_transferOp₀ hinv, hasNoAlmostInvariantVectors_iff_transferOp₀ hinv]
  exact hasOneSidedGap_iff_hasSingularValueGap (norm_transferOp₀_le_one hinv)

include hinv in
/-- **`main.tex:271` with a rate, in the paper's notation**: for any Markov kernel `π` leaving the
finite `λ` invariant (position-dependent weights included) with the one-sided bound
`∫ (φπ) φ ≤ (1 − γ) ∫ φ²` on mean-zero `φ ∈ L²(λ)`, `γ > 0`, the Cesàro averages of the iterates
satisfy `∫ ((1/n)∑_{k<n} φπᵏ)² dλ ≤ (2/(nγ))² ∫ φ² dλ`. -/
theorem integral_cesaro_transfer_sq_le {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ φ : X → ℝ, MemLp φ 2 μ → ∫ s, φ s ∂μ = 0 →
      ∫ s, transfer π μ 1 φ s * φ s ∂μ ≤ (1 - γ) * ∫ s, φ s ^ 2 ∂μ)
    {φ : X → ℝ} (hφ : MemLp φ 2 μ) (hφ0 : ∫ s, φ s ∂μ = 0) (n : ℕ) :
    ∫ s, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, transfer π μ k φ s) ^ 2 ∂μ ≤
      (2 / (n * γ)) ^ 2 * ∫ s, φ s ^ 2 ∂μ := by
  have hT : OneSidedGap (transferOp₀ π μ hinv) (1 - γ) := by
    intro x
    rw [RCLike.re_to_real]
    exact (forall_meanZero_iff hinv (fun a b _ => a ≤ (1 - γ) * b)).1 h x
  set x : L2Zero ℝ μ := ⟨hφ.toLp φ, toLp_mem_L2Zero hφ hφ0⟩ with hx
  set A := (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, transferOp₀ π μ hinv ^ k with hA
  have hbound : ‖A x‖ ≤ 2 / (n * (1 - (1 - γ))) * ‖x‖ :=
    (A.le_opNorm x).trans (by
      gcongr
      exact norm_cesaro_le hT (by linarith) (norm_transferOp₀_le_one hinv) n)
  rw [sub_sub_cancel] at hbound
  have hk : ∀ k, (((transferOp₀ π μ hinv ^ k) x : L2Zero ℝ μ) : Lp ℝ 2 μ) =ᵐ[μ]
      transfer π μ k φ := fun k => by
    refine (coeFn_transferOp₀_pow hinv k x).trans ?_
    rw [transfer_congr_ae π μ k hφ.coeFn_toLp]
  have e1 : ((A x : L2Zero ℝ μ) : Lp ℝ 2 μ) = (n : ℝ)⁻¹ •
      ∑ k ∈ Finset.range n, (((transferOp₀ π μ hinv ^ k) x : L2Zero ℝ μ) : Lp ℝ 2 μ) := by
    rw [hA, _root_.smul_apply, _root_.sum_apply, Submodule.coe_smul, Submodule.coe_sum]
  have hAx : ((A x : L2Zero ℝ μ) : Lp ℝ 2 μ) =ᵐ[μ]
      fun s => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, transfer π μ k φ s := by
    rw [e1]
    filter_upwards [Lp.coeFn_smul ((n : ℝ)⁻¹)
        (∑ k ∈ Finset.range n, (((transferOp₀ π μ hinv ^ k) x : L2Zero ℝ μ) : Lp ℝ 2 μ)),
      Lp.coeFn_fun_finsetSum (Finset.range n)
        (fun k => (((transferOp₀ π μ hinv ^ k) x : L2Zero ℝ μ) : Lp ℝ 2 μ)),
      ae_all_iff.2 hk] with s h1 h2 h3
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => h3 k
  have hnorm1 : ‖A x‖ ^ 2 =
      ∫ s, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, transfer π μ k φ s) ^ 2 ∂μ := by
    rw [Submodule.coe_norm, norm_sq_eq_integral_sq]
    exact integral_congr_ae (hAx.mono fun s hs => by simp only [hs])
  have hnorm2 : ‖x‖ ^ 2 = ∫ s, φ s ^ 2 ∂μ := by
    rw [Submodule.coe_norm]
    exact norm_toLp_sq_eq_integral hφ
  rw [← hnorm1, ← hnorm2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

include hinv in
/-- **`HasOneSidedSpectralGap` (the gloss of `main.tex:273`) gives Cesàro convergence of `φπⁿ` at
rate `O(1/n)`** in `L²(λ)`, for any Markov kernel leaving the finite `λ` invariant. -/
theorem HasOneSidedSpectralGap.exists_cesaro_rate (h : HasOneSidedSpectralGap π μ) :
    ∃ γ > 0, ∀ φ : X → ℝ, MemLp φ 2 μ → ∫ s, φ s ∂μ = 0 → ∀ n : ℕ,
      ∫ s, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, transfer π μ k φ s) ^ 2 ∂μ ≤
        (2 / (n * γ)) ^ 2 * ∫ s, φ s ^ 2 ∂μ := by
  obtain ⟨γ, hγ, hb⟩ := h
  exact ⟨γ, hγ, fun φ hφ hφ0 n => integral_cesaro_transfer_sq_le hinv hγ hb hφ hφ0 n⟩

include hinv in
/-- **The lazy transfer `(I + T)/2` has a norm gap** under `HasOneSidedSpectralGap`, for any Markov
kernel leaving the finite `λ` invariant (position-dependent weights included; the kernel `(δ + π)/2`
itself is not built here). -/
theorem HasOneSidedSpectralGap.hasNormGap_lazyOp_transferOp₀ (h : HasOneSidedSpectralGap π μ) :
    HasNormGap (lazyOp (transferOp₀ π μ hinv)) :=
  ((hasOneSidedSpectralGap_iff_transferOp₀ hinv).1 h).hasNormGap_lazyOp
    (norm_transferOp₀_le_one hinv)

/-- **The Poisson equation for the paper's transfer operator** on `L²₀`, any Markov kernel leaving
the finite `λ` invariant. -/
theorem exists_poisson_transferOp₀ {c : ℝ} (h : OneSidedGap (transferOp₀ π μ hinv) c) (hc : c < 1)
    (g : L2Zero ℝ μ) :
    ∃! f : L2Zero ℝ μ, f - transferOp₀ π μ hinv f = g ∧ ‖f‖ ≤ ‖g‖ / (1 - c) := by
  exact h.existsUnique_poisson hc g

end TransferKernel

section LazyEGF

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p : ℕ}

/-- The weights of the lazy EGF family on `Fin (p + 1)`: `1/2` on the identity (index `0`), `αᵢ/2`
on `Φᵢ`. -/
def lazyWeightsFin (α : Fin p → ℝ) : Fin (p + 1) → ℝ := Fin.cons (1 / 2) fun i => α i / 2

/-- The moves of the lazy EGF family on `Fin (p + 1)`: the identity (index `0`), then the `Φᵢ`. -/
def lazyMovesFin (e : Fin p → X ≃ᵐ X) : Fin (p + 1) → X ≃ᵐ X :=
  Fin.cons (MeasurableEquiv.refl X) e

omit [IsFiniteMeasure μ] in
/-- The lazy EGF moves preserve `μ`. -/
theorem measurePreserving_lazyMovesFin {e : Fin p → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) (i : Fin (p + 1)) :
    MeasurePreserving (lazyMovesFin e i) μ μ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact MeasurePreserving.id μ
  · exact he j

/-- The lazy weights are nonnegative when the `αᵢ` are. -/
theorem lazyWeightsFin_nonneg {α : Fin p → ℝ} (hα0 : ∀ i, 0 ≤ α i) (i : Fin (p + 1)) :
    0 ≤ lazyWeightsFin α i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [lazyWeightsFin]
  · simp only [lazyWeightsFin, Fin.cons_succ]
    linarith [hα0 j]

/-- The lazy weights sum to `1` when the `αᵢ` do. -/
theorem sum_lazyWeightsFin {α : Fin p → ℝ} (hα1 : ∑ i, α i = 1) :
    ∑ i, lazyWeightsFin α i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [lazyWeightsFin, Fin.cons_zero, Fin.cons_succ]
  rw [← Finset.sum_div, hα1]
  norm_num

omit [IsFiniteMeasure μ] in
/-- `(I + P)/2` is the Markov operator of the lazy EGF family (constant weights, invertible moves).
-/
theorem lazyOp_markovOp_fin {𝕜 : Type*} [RCLike 𝕜] (α : Fin p → ℝ) {e : Fin p → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) :
    lazyOp (markovOp 𝕜 α he) =
      markovOp 𝕜 (lazyWeightsFin α) (measurePreserving_lazyMovesFin he) := by
  rw [lazyOp, markovOp, markovOp, avgOp, avgOp, Fin.sum_univ_succ, smul_add, Finset.smul_sum]
  congr 1
  · rw [koopman_eq_one (measurePreserving_lazyMovesFin he 0) fun x => rfl]
    simp [lazyWeightsFin]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← RCLike.ofReal_mul]
    congr 2
    simp only [lazyWeightsFin, Fin.cons_succ]
    ring

/-- `(I + P₀)/2` is the Markov operator on `L²₀` of the lazy EGF family. -/
theorem lazyOp_markovOp₀_fin {𝕜 : Type*} [RCLike 𝕜] (α : Fin p → ℝ) {e : Fin p → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) :
    lazyOp (markovOp₀ 𝕜 α he) =
      markovOp₀ 𝕜 (lazyWeightsFin α) (measurePreserving_lazyMovesFin he) := by
  ext1 f
  apply Subtype.ext
  rw [coe_markovOp₀_apply, ← lazyOp_markovOp_fin α he, lazyOp_apply, lazyOp_apply]
  simp only [Submodule.coe_smul, Submodule.coe_add, coe_markovOp₀_apply]

/-- **A one-sided gap makes the lazy EGF policy summably mixing**: if `P₀` has a one-sided gap
`c < 1` on the real `L²₀` (Bourgain–Gamburd's notion, `EGF.HasBGSpectralGap` by Bridges'
`hasBGSpectralGap_iff`), the EGF kernel with the identity added at weight `1/2`,
`π'(x) = ½δₓ + ∑ (αᵢ/2) δ_{Φᵢ x}`, is summably `L²`-mixing (`λ̂ = λ`) and its iterates decay
exponentially. Constant weights `αᵢ ≥ 0`, `∑ αᵢ = 1`; invertible moves. -/
theorem isSummablyL2Mixing_lazy_of_oneSidedGap {α : Fin p → ℝ} {e : Fin p → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) {c : ℝ}
    (h : OneSidedGap (markovOp₀ ℝ α he) c) (hc : c < 1) :
    IsSummablyL2Mixing (egfKernelConst (lazyWeightsFin α) (measurePreserving_lazyMovesFin he)) μ ∧
      HasExponentialL2Decay
        (egfKernelConst (lazyWeightsFin α) (measurePreserving_lazyMovesFin he)) μ := by
  have hn : NormGap (markovOp₀ ℝ (lazyWeightsFin α) (measurePreserving_lazyMovesFin he))
      (Real.sqrt ((1 + c) / 2)) := by
    rw [← lazyOp_markovOp₀_fin α he]
    exact h.normGap_lazyOp (norm_markovOp₀_le_one he hα0 hα1)
  have hlt : Real.sqrt ((1 + c) / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  exact isSummablyL2Mixing_of_powContraction (measurePreserving_lazyMovesFin he)
    (lazyWeightsFin_nonneg hα0) (sum_lazyWeightsFin hα1) hn.powContraction_one hlt

/-- **Bourgain–Gamburd's one-sided gap makes the lazy EGF policy summably mixing**:
`HasBGSpectralGap π λ` (the one-sided notion of `main.tex:273`'s gloss and of C-30) for the EGF
kernel `π(x) = ∑ αᵢ δ_{Φᵢ x}` gives summable `L²`-mixing (`λ̂ = λ`) and exponential decay for
`π'(x) = ½δₓ + ∑ (αᵢ/2) δ_{Φᵢ x}`. Constant weights `αᵢ ≥ 0`, `∑ αᵢ = 1`; invertible moves. -/
theorem isSummablyL2Mixing_lazy_of_hasBGSpectralGap {α : Fin p → ℝ} {e : Fin p → X ≃ᵐ X}
    (he : ∀ i, MeasurePreserving (e i) μ μ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1)
    (h : HasBGSpectralGap (egfKernelConst α he) μ) :
    IsSummablyL2Mixing (egfKernelConst (lazyWeightsFin α) (measurePreserving_lazyMovesFin he)) μ ∧
      HasExponentialL2Decay
        (egfKernelConst (lazyWeightsFin α) (measurePreserving_lazyMovesFin he)) μ := by
  obtain ⟨c, hc, h⟩ := (hasBGSpectralGap_iff he hα0).1 h
  exact isSummablyL2Mixing_lazy_of_oneSidedGap he hα0 hα1 h hc

end LazyEGF

end

end EGF
