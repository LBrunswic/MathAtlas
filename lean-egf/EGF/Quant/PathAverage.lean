import EGF.Quant.Universality
import EGF.SpectralGap.Bridges
import EGF.Sampling
import EGF.Alpha.Dirichlet
import Mathlib.Probability.Moments.SubGaussian

/-!
# Path averages along one chain: stationary variance, mean square error with burn-in, pseudo-spectral gap, Hoeffding

`def:summably_mixing` — `main.tex:262` (not marked: the definition is certified in `EGF/Defs.lean`;
this file proves what the coefficients buy for averages along one path, for the new iteration,
DEC-303, DEC-305 (2); see SCOPE)

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ and such that the $L^2$-mixing
> coefficients given by, $\gamma_n := \sup_{\varphi \in H} \int_{s\in \Statespace}
> \left(\varphi\pi^n(s)\right)^2 d\widehat \lambda(s)$, […] are summable:
> $\sum_{n\geq 0} \gamma_n < +\infty$. (`main.tex:262–269`)

> The technical summably $L^2$-mixing property informally means that iterating the Markov kernel
> $\pi$ is averaging out functions fast enough to ensure that the sum of errors is finite.
> (`main.tex:271`)

`λ` is an invariant probability, `L₀ = transferOp₀ π λ _` the transfer on `L²₀(λ)`, so that
`√γₙ = ‖L₀ⁿ‖` (`mixingCoeff_eq_norm_transferOp₀_pow`), `B̂ = ∑ₙ ‖L₀ⁿ‖`, `P₀ = kernelOp₀` its adjoint,
the Markov operator; `(X_n)_{n ≥ 0}` is the chain from `X₀ ∼ ν`; `α(l) = (1 + l)/(1 − l)`.

## What is proved (no `sorry`; everything unconditional except where the cited Prop is named)

| | |
|---|---|
| `chainPathLaw`, `chainPathLaw_map_eval`, `integral_chain_past_mul_next` | (1) the law of the chain; `X_j ∼ νπʲ`; the Markov property against the whole past |
| `integral_chain_mul_eq_transfer` | (1) `𝔼_ν g(X_i)h(X_{i+k}) = ∫ (g'πᵏ) h dλ`, `g' = g·d(νπⁱ)/dλ`, for `ν ≪ λ`, `g` integrable for `νπⁱ`, `h` `λ`-essentially bounded |
| `chain_variance_eq` | (2) `𝔼_λ(∑_{j<n} g(X_j))² = n‖g‖² + 2∑_{k=1}^{n−1}(n − k)⟪L₀ᵏg, g⟫`, `g ∈ L²₀(λ)` |
| `chain_variance_le_sum`, `…_le_B`, `…_le_of_powContraction`, `…_le_of_normGap`, `variance_chain_sum_le` | (2) `≤ n‖g‖²(2∑_{k<n}‖L₀ᵏ‖ − 1)`, `(2B̂ − 1)`, `(2N₀/(1 − c) − 1)`, `α(β)` |
| `mse_burnIn_le`, `mse_burnIn_le_rudolf`, `pathAverage_tail_le` | (3) from `ν = hλ`, `h ∈ L²(λ)`: the sharpened bound; Rudolf's non-reversible bound at `p = ∞`, `64p/(p − 2)` read as its limit `64`; the Chebyshev tail |
| `MseBurnInPlanned`, `not_mseBurnInPlanned` | (3) the planned bias factor `β^{n₀+1}` is false for `X₀ ∼ ν` and `X_{n₀+j}`, `0 ≤ j < n`; the true one is `β^{n₀}` |
| `pseudoSpectralGap`, `le_pseudoSpectralGap_of_powContraction`, `pseudoSpectralGap_mul_chain_variance_le` | (4) `γ_ps ≥ (1 − c²)/N₀`; Paulin's `Var ≤ 4n‖g‖²/γ_ps`, `γ_ps` in the norm reading (SCOPE) |
| `FanJiangSunHoeffding`, `fanJiangSun_iid` | (5) the cited Prop; proved for the i.i.d. chain (`λ = 0`) |
| `chainPathLaw_le_smul` | (5) `ν ≤ Mπ₀ ⟹ P_ν ≤ M P_{π₀}` |
| `FanJiangSunHoeffding.hasSubgaussianMGF`, `.tail_of_le_smul`, `.pathAverage_tail`, `.sample_size` | (5) **under the cited Prop**: `2M exp(−2nε²/(α(β)(b − a)²))` |
| `minimalMoves_chain_variance_le`, `…_mse_burnIn_le`, `…_mse_two`, `…_mse_halfTorus`, `…_pseudoSpectralGap` | `𝕋²`: `5257/23`; `229.6/n`; `1/γ_ps ≤ 57.643`. `minimalMoves_sample_size`, **under the cited Prop**: `5257/46`. Sharper in `EGF.Quant.SharpConstants`: `186993/1807`; `104.5/n` (burn-in 216, `n ≥ 169`); `1/γ_ps < 26.374`; `186993/3614` |

## Hypothesis checklist

| paper (`main.tex:262`) or source | here |
|---|---|
| `λ̂` invariant, `λ̂ ~ λ` | ⚠ strengthened: `λ` itself invariant, a probability |
| summable `γₙ` | ⚠ changed: (2) asks nothing (finite sums), or `∑ ‖L₀ⁿ‖ = ∑ √γₙ < ∞`; the rates ask `PowContraction N₀ c` or `‖L₀‖ ≤ β < 1` |
| (2) `g` bounded (plan) | ⚠ weakened: `g ∈ L²(λ)`, measurable, of mean zero |
| (3) `f` bounded, `h ∈ L²(λ)` (Rudolf, Thm 3.41, `p = ∞`) | ✓ `|f − ∫f| ≤ G` `λ`-a.e.; no reversibility |
| (4) reversibility | ✓ none |
| (5) standard Borel, stationary, `‖P₀‖ < 1`, `f_i` into `[a_i, b_i]` (Fan–Jiang–Sun, Thm 2.1) | ✓ in the Prop; the start `ν ≤ Mπ₀` is proved from it |

## SCOPE (disclosed)

`def:summably_mixing` is not marked: these are consequences of a rate, not a printed statement, and
they do not go to v2 (DEC-303). `FanJiangSunHoeffding` (tier T2) is a hypothesis, never an axiom, and
is visible in every conclusion that uses it; nothing else here is cited. The source shows `α(λ)`
sharp, on the León–Perron chain `λI + (1 − λ)Π` (§2, after Thm 2.1; not proved here). The reader's
audit of its right-gap theorem (Thm 2.2, **not** used here): the power step cites, in v4, a lemma for
normal operators and, in JMLR, the Berger–Pearcy inequality on a complex space; it holds because
`E^{tf/2} P E^{tf/2}` preserves positivity. The Hoeffding results have no burn-in: at `p = ∞` it
brings nothing (Thm 6.2 there). Averages run over a fixed number of steps of one chain; nothing is
said of the killed chain stopped at `τ`. In (3) the time index matters: with `X₀ ∼ ν`,
`n⁻¹∑_{j<n} f(X_{n₀+j})` has bias `β^{n₀}`, and `n⁻¹∑_{j=1}^n f(X_{n₀+j})` has `β^{n₀+1}` (the same theorem at `n₀ + 1`).
In (4), `γ_ps` is defined by the norm reading `1 − ‖L₀ᵏ‖²` (on the real `L²₀(λ)`) of Paulin's
spectral gap `γ((P*)ᵏPᵏ)`; the passage from the spectrum to the norm is not formalized, so his
variance bound is proved for `γ_ps` in this reading. `mse_burnIn_le_rudolf` is the non-reversible
bound of Rudolf's Theorem 3.41 at `p = ∞` only, his constant `64p/(p − 2)` read as its limit `64`;
neither the reversible branch `2/(n(1 − Λ))` nor the limit statement (3.27) is proved.
Nothing is ported from GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target `T-egf-quant-mse`
(`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

noncomputable section

/-! ## (1) The chain, its marginals and its covariances -/

section Chain

variable {X : Type*} [MeasurableSpace X] (pi : Kernel X X)

/-- The transition kernels of the homogeneous chain, in the form of Ionescu-Tulcea. -/
def chainKernels (n : ℕ) : Kernel (Π _ : Finset.Iic n, X) X :=
  pi.comap (fun h => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

variable [IsMarkovKernel pi]

instance isMarkovKernel_chainKernels (n : ℕ) : IsMarkovKernel (chainKernels pi n) := by
  unfold chainKernels; infer_instance

/-- **The law of the chain `(X_n)_{n ≥ 0}`**, `X₀ ∼ ν`, `X_{n+1} ∼ π(X_n, ·)`. -/
def chainPathLaw (ν : Measure X) : Measure (ℕ → X) :=
  Kernel.trajMeasure (X := fun _ => X) ν (chainKernels pi)

instance isProbabilityMeasure_chainPathLaw (ν : Measure X) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (chainPathLaw pi ν) := by
  unfold chainPathLaw; infer_instance

/-- **The Markov property against the whole past**, on `[0, ∞]`-valued functions (the pattern of
`GenerativeFlow.lintegral_past_mul_next`). -/
theorem lintegral_chain_past_mul_next (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ)
    {H : (Π _ : Finset.Iic n, X) → ℝ≥0∞} (hH : Measurable H) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, H (Preorder.frestrictLe n ω) * f (ω (n + 1)) ∂(chainPathLaw pi ν)
      = ∫⁻ ω, H (Preorder.frestrictLe n ω) * ∫⁻ y, f y ∂(pi (ω n)) ∂(chainPathLaw pi ν) := by
  have L := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => X)
    (μ₀ := ν) (κ := chainKernels pi) (a := n)
  have hG : Measurable fun p : (Π _ : Finset.Iic n, X) × X => H p.1 * f p.2 :=
    (hH.comp measurable_fst).mul (hf.comp measurable_snd)
  have hr : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => X) n) :=
    Preorder.measurable_frestrictLe n
  have h1 := congrArg (fun m => ∫⁻ p, H p.1 * f p.2 ∂m) L
  beta_reduce at h1
  rw [Measure.lintegral_compProd hG, lintegral_map hG (hr.prodMk (measurable_pi_apply _))] at h1
  unfold chainPathLaw
  rw [← h1]
  have hin : ∀ h : (Π _ : Finset.Iic n, X),
      ∫⁻ y, H h * f y ∂(chainKernels pi n h) = H h * ∫⁻ y, f y ∂(chainKernels pi n h) :=
    fun h => lintegral_const_mul _ hf
  simp only [hin]
  rw [lintegral_map (hH.mul (Measurable.lintegral_kernel hf)) hr]
  rfl

/-- **The Markov property against the whole past**, on real functions: for `G` a function of
`X₀, …, X_n` with `G h(X_{n+1})` integrable, `𝔼 G h(X_{n+1}) = 𝔼 G (πh)(X_n)`. -/
theorem integral_chain_past_mul_next (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ)
    {G : (Π _ : Finset.Iic n, X) → ℝ} (hG : Measurable G) {h : X → ℝ} (hh : Measurable h)
    (hint : Integrable (fun ω => G (Preorder.frestrictLe n ω) * h (ω (n + 1)))
      (chainPathLaw pi ν)) :
    ∫ ω, G (Preorder.frestrictLe n ω) * h (ω (n + 1)) ∂(chainPathLaw pi ν)
      = ∫ ω, G (Preorder.frestrictLe n ω) * kernelIntegral pi h (ω n) ∂(chainPathLaw pi ν) := by
  have L := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => X)
    (μ₀ := ν) (κ := chainKernels pi) (a := n)
  have hF : Measurable fun p : (Π _ : Finset.Iic n, X) × X => G p.1 * h p.2 :=
    (hG.comp measurable_fst).mul (hh.comp measurable_snd)
  have hr : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => X) n) :=
    Preorder.measurable_frestrictLe n
  have hpair : Measurable fun ω : ℕ → X => (Preorder.frestrictLe (π := fun _ : ℕ => X) n ω,
      ω (n + 1)) := hr.prodMk (measurable_pi_apply _)
  have hint' : Integrable (fun p : (Π _ : Finset.Iic n, X) × X => G p.1 * h p.2)
      ((chainPathLaw pi ν).map fun ω => (Preorder.frestrictLe (π := fun _ : ℕ => X) n ω,
        ω (n + 1))) :=
    (integrable_map_measure hF.aestronglyMeasurable hpair.aemeasurable).2 hint
  have e1 := integral_map (μ := chainPathLaw pi ν) hpair.aemeasurable
    (f := fun p : (Π _ : Finset.Iic n, X) × X => G p.1 * h p.2) hF.aestronglyMeasurable
  have L' : (chainPathLaw pi ν).map (fun ω => (Preorder.frestrictLe (π := fun _ : ℕ => X) n ω,
        ω (n + 1)))
      = ((chainPathLaw pi ν).map (Preorder.frestrictLe (π := fun _ : ℕ => X) n))
          ⊗ₘ (chainKernels pi n) := L.symm
  rw [← e1]
  rw [L'] at hint' ⊢
  rw [Measure.integral_compProd hint']
  have hin : ∀ p : (Π _ : Finset.Iic n, X), ∫ y, G p * h y ∂(chainKernels pi n p)
      = G p * kernelIntegral pi h (p ⟨n, Finset.mem_Iic.2 le_rfl⟩) := fun p => by
    rw [integral_const_mul]; rfl
  simp only [hin]
  have hK : Measurable (kernelIntegral pi h) := hh.stronglyMeasurable.integral_kernel.measurable
  rw [integral_map hr.aemeasurable
    (f := fun p : (Π _ : Finset.Iic n, X) => G p * kernelIntegral pi h
      (p ⟨n, Finset.mem_Iic.2 le_rfl⟩))
    (hG.mul (hK.comp (measurable_pi_apply _))).aestronglyMeasurable]
  rfl

/-- `X₀ ∼ ν`. -/
theorem chainPathLaw_map_zero (ν : Measure X) :
    (chainPathLaw pi ν).map (fun ω => ω 0) = ν := by
  ext B hB
  unfold chainPathLaw Kernel.trajMeasure
  rw [Measure.map_apply (measurable_pi_apply 0) hB,
    Measure.bind_apply (measurable_pi_apply 0 hB) (Kernel.aemeasurable _)]
  have key : ∀ x₀ : (Π _ : Finset.Iic 0, X),
      Kernel.traj (X := fun _ => X) (chainKernels pi) 0 x₀ ((fun ω => ω 0) ⁻¹' B)
        = B.indicator 1 (x₀ ⟨0, Finset.mem_Iic.2 le_rfl⟩) := by
    intro x₀
    have h := Kernel.traj_map_frestrictLe_apply (X := fun _ => X) (κ := chainKernels pi) 0 0 x₀
    rw [Kernel.partialTraj_self, Kernel.id_apply] at h
    have hm : MeasurableSet ((fun h : (Π _ : Finset.Iic 0, X) =>
        h ⟨0, Finset.mem_Iic.2 le_rfl⟩) ⁻¹' B) := measurable_pi_apply _ hB
    have e : ((fun ω : ℕ → X => ω 0) ⁻¹' B)
        = Preorder.frestrictLe 0 ⁻¹' ((fun h : (Π _ : Finset.Iic 0, X) =>
          h ⟨0, Finset.mem_Iic.2 le_rfl⟩) ⁻¹' B) := rfl
    rw [e, ← Measure.map_apply (Preorder.measurable_frestrictLe 0) hm, h,
      Measure.dirac_apply' _ hm]
    rfl
  simp_rw [key]
  rw [lintegral_map (f := fun a : (Π _ : Finset.Iic 0, X) =>
      B.indicator (1 : X → ℝ≥0∞) (a ⟨0, Finset.mem_Iic.2 le_rfl⟩))
    ((measurable_one.indicator hB).comp (measurable_pi_apply _)) (MeasurableEquiv.measurable _)]
  have : ∀ y : X, B.indicator (1 : X → ℝ≥0∞)
      (((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => X)).symm y)
        ⟨0, Finset.mem_Iic.2 le_rfl⟩) = B.indicator 1 y := fun y => rfl
  simp_rw [this]
  rw [lintegral_indicator_one hB]

/-- **(1) The marginals: `X_j ∼ νπʲ`.** -/
theorem chainPathLaw_map_eval (ν : Measure X) [IsProbabilityMeasure ν] (j : ℕ) :
    (chainPathLaw pi ν).map (fun ω => ω j) = pushIter pi j ν := by
  induction j with
  | zero => exact chainPathLaw_map_zero pi ν
  | succ j ih =>
    ext B hB
    have h := lintegral_chain_past_mul_next pi ν j (H := fun _ => 1) measurable_const
      (f := B.indicator 1) (measurable_one.indicator hB)
    simp only [one_mul, lintegral_indicator_one hB] at h
    rw [pushIter_succ, ← ih, Measure.bind_apply hB pi.aemeasurable,
      lintegral_map (pi.measurable_coe hB) (measurable_pi_apply j), ← h,
      Measure.map_apply (measurable_pi_apply _) hB]
    rw [← lintegral_indicator_one (measurable_pi_apply (j + 1) hB)]
    rfl

/-- In stationarity every `X_j ∼ λ`. -/
theorem chainPathLaw_map_eval_of_invariant {lam : Measure X} [IsProbabilityMeasure lam]
    (hinv : lam.bind pi = lam) (j : ℕ) :
    (chainPathLaw pi lam).map (fun ω => ω j) = lam := by
  rw [chainPathLaw_map_eval]
  induction j with
  | zero => rfl
  | succ j ih => rw [pushIter_succ, ih, hinv]

variable {pi}

omit [IsMarkovKernel pi] in
/-- `πᵏh`, the iterated Markov operator on functions, is measurable. -/
theorem measurable_iterate_kernelIntegral {h : X → ℝ} (hh : Measurable h) (k : ℕ) :
    Measurable ((kernelIntegral pi)^[k] h) := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.stronglyMeasurable.integral_kernel.measurable

/-- `𝔼 g(X_i) h(X_{i+k}) = 𝔼 g(X_i) (πᵏh)(X_i)`, when the intermediate products are integrable. -/
theorem integral_chain_mul_eq_iterate (ν : Measure X) [IsProbabilityMeasure ν] {g : X → ℝ}
    (hg : Measurable g) (i k : ℕ) {h : X → ℝ} (hh : Measurable h)
    (hint : ∀ m ≤ k, Integrable (fun ω : ℕ → X =>
      g (ω i) * (kernelIntegral pi)^[m] h (ω (i + (k - m)))) (chainPathLaw pi ν)) :
    ∫ ω, g (ω i) * h (ω (i + k)) ∂(chainPathLaw pi ν)
      = ∫ x, g x * (kernelIntegral pi)^[k] h x ∂(pushIter pi i ν) := by
  induction k generalizing h with
  | zero =>
    rw [← chainPathLaw_map_eval, integral_map (measurable_pi_apply i).aemeasurable
      (hg.mul (measurable_iterate_kernelIntegral hh 0)).aestronglyMeasurable]
    rfl
  | succ k ih =>
    have h0 := hint 0 (Nat.zero_le _)
    have step := integral_chain_past_mul_next pi ν (i + k)
      (G := fun p => g (p ⟨i, Finset.mem_Iic.2 (Nat.le_add_right i k)⟩))
      (hg.comp (measurable_pi_apply _)) hh h0
    refine step.trans ?_
    refine (ih (h := kernelIntegral pi h) (measurable_iterate_kernelIntegral hh 1) fun m hm => ?_)
    have := hint (m + 1) (Nat.succ_le_succ hm)
    rwa [Nat.add_sub_add_right] at this

/-- A `λ`-a.e. bound on `h` is a `λ`-a.e. bound on every `πᵏh`, `λ` invariant. -/
theorem ae_abs_iterate_kernelIntegral_le {lam : Measure X} (hinv : lam.bind pi = lam)
    {h : X → ℝ} {C : ℝ} (hC : ∀ᵐ x ∂lam, |h x| ≤ C) (k : ℕ) :
    ∀ᵐ x ∂lam, |(kernelIntegral pi)^[k] h x| ≤ C := by
  induction k with
  | zero => exact hC
  | succ k ih =>
    filter_upwards [dirichlet_ae_ae_kernel_of_bind_eq hinv ih] with x hx
    rw [Function.iterate_succ_apply', ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const hx).trans ?_
    simp

omit [IsMarkovKernel pi] in
/-- `νπʲ ≪ λ` when `ν ≪ λ` and `λ` is invariant. -/
theorem pushIter_ac_of_invariant {lam ν : Measure X} (hinv : lam.bind pi = lam) (hν : ν ≪ lam)
    (j : ℕ) : pushIter pi j ν ≪ lam :=
  pushIter_ac_of_bind_ac pi (by rw [hinv]) hν j

/-- A `λ`-a.e. property holds almost surely at every `X_j`, from any `ν ≪ λ`. -/
theorem ae_chain_of_ae {lam ν : Measure X} [IsProbabilityMeasure ν] (hinv : lam.bind pi = lam)
    (hν : ν ≪ lam) {P : X → Prop} (h : ∀ᵐ x ∂lam, P x) (j : ℕ) :
    ∀ᵐ ω ∂(chainPathLaw pi ν), P (ω j) := by
  have h1 : ∀ᵐ x ∂((chainPathLaw pi ν).map fun ω => ω j), P x := by
    rw [chainPathLaw_map_eval]; exact (pushIter_ac_of_invariant hinv hν j).ae_le h
  exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h1

/-- **(1) Two-point laws from `ν ≪ λ`**: `𝔼_ν g(X_i) h(X_{i+k}) = ∫ g (πᵏh) d(νπⁱ)`, for `g`
integrable under `νπⁱ` and `h` `λ`-essentially bounded. -/
theorem integral_chain_mul_of_bounded {lam ν : Measure X} [IsProbabilityMeasure ν]
    (hinv : lam.bind pi = lam) (hν : ν ≪ lam) {g h : X → ℝ} (hg : Measurable g) (hh : Measurable h)
    (i k : ℕ) (hgi : Integrable g (pushIter pi i ν)) {C : ℝ} (hC : ∀ᵐ x ∂lam, |h x| ≤ C) :
    ∫ ω, g (ω i) * h (ω (i + k)) ∂(chainPathLaw pi ν)
      = ∫ x, g x * (kernelIntegral pi)^[k] h x ∂(pushIter pi i ν) := by
  refine integral_chain_mul_eq_iterate ν hg i k hh fun m _ => ?_
  have hg' : Integrable (fun ω : ℕ → X => g (ω i)) (chainPathLaw pi ν) := by
    rw [← chainPathLaw_map_eval] at hgi
    exact hgi.comp_measurable (measurable_pi_apply i)
  refine hg'.mul_bdd (c := C)
    ((measurable_iterate_kernelIntegral hh m).comp (measurable_pi_apply _)).aestronglyMeasurable ?_
  exact ae_chain_of_ae hinv hν (ae_abs_iterate_kernelIntegral_le hinv hC m) _

/-- `∫ h d(μπᵏ) = ∫ πᵏh dμ`, `μ ≪ λ` finite, `h` `λ`-essentially bounded. -/
theorem integral_pushIter_eq_iterate {lam μ : Measure X} [IsFiniteMeasure μ]
    (hinv : lam.bind pi = lam) (hμ : μ ≪ lam) {h : X → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ᵐ x ∂lam, |h x| ≤ C) (k : ℕ) :
    ∫ x, h x ∂(pushIter pi k μ) = ∫ x, (kernelIntegral pi)^[k] h x ∂μ := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    have hi : Integrable h ((pushIter pi k μ).bind pi) := by
      rw [← pushIter_succ]
      exact Integrable.of_bound hh.aestronglyMeasurable C
        ((pushIter_ac_of_invariant hinv hμ (k + 1)).ae_le hC)
    rw [pushIter_succ, (integrable_kernelIntegral_and_integral_bind pi hi).2]
    exact ih (measurable_iterate_kernelIntegral hh 1) (ae_abs_iterate_kernelIntegral_le hinv hC 1)

/-- **The duality on `L¹ × L^∞`**: `∫ (φπᵏ) h dλ = ∫ φ (πᵏh) dλ`. -/
theorem integral_transfer_mul_eq_iterate {lam : Measure X} [IsFiniteMeasure lam]
    (hinv : lam.bind pi = lam) {φ h : X → ℝ} (hφ : Integrable φ lam) (hh : Measurable h) {C : ℝ}
    (hC : ∀ᵐ x ∂lam, |h x| ≤ C) (k : ℕ) :
    ∫ x, transfer pi lam k φ x * h x ∂lam = ∫ x, φ x * (kernelIntegral pi)^[k] h x ∂lam := by
  have key : ∀ u : X → ℝ, Integrable u lam →
      Integrable (fun x => ((pushIter pi k (lam.withDensity fun x => ENNReal.ofReal (u x))).rnDeriv
        lam x).toReal * h x) lam ∧
      Integrable (fun x => (ENNReal.ofReal (u x)).toReal * (kernelIntegral pi)^[k] h x) lam ∧
      ∫ x, ((pushIter pi k (lam.withDensity fun x => ENNReal.ofReal (u x))).rnDeriv lam x).toReal
          * h x ∂lam = ∫ x, (ENNReal.ofReal (u x)).toReal * (kernelIntegral pi)^[k] h x ∂lam := by
    intro u hu
    haveI : IsFiniteMeasure (lam.withDensity fun x => ENNReal.ofReal (u x)) :=
      isFiniteMeasure_withDensity_ofReal hu.2
    have hac : (lam.withDensity fun x => ENNReal.ofReal (u x)) ≪ lam :=
      withDensity_absolutelyContinuous _ _
    refine ⟨Measure.integrable_toReal_rnDeriv.mul_bdd (c := C) hh.aestronglyMeasurable hC, ?_, ?_⟩
    · refine Integrable.mul_bdd (c := C) ?_
        (measurable_iterate_kernelIntegral hh k).aestronglyMeasurable
        (ae_abs_iterate_kernelIntegral_le hinv hC k)
      simp only [ENNReal.toReal_ofReal']
      exact hu.pos_part
    · have e1 := integral_rnDeriv_smul (pushIter_ac_of_invariant hinv hac k) (f := h)
      simp only [smul_eq_mul] at e1
      rw [e1, integral_pushIter_eq_iterate hinv hac hh hC k,
        integral_withDensity_eq_integral_toReal_smul₀ hu.1.aemeasurable.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      rfl
  obtain ⟨a1, b1, c1⟩ := key φ hφ
  obtain ⟨a2, b2, c2⟩ := key (fun x => -φ x) hφ.neg
  simp only [transfer, sub_mul]
  rw [integral_sub a1 a2, c1, c2, ← integral_sub b1 b2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [← sub_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_eq_self]

/-- **(1) The covariance through the transfer**: for a probability `ν ≪ λ`, `g` integrable for `νπⁱ`
and `h` `λ`-essentially bounded (both measurable),
`𝔼_ν g(X_i) h(X_{i+k}) = ∫ (g'πᵏ) h dλ`, `g' = g · d(νπⁱ)/dλ`. -/
theorem integral_chain_mul_eq_transfer {lam ν : Measure X} [IsFiniteMeasure lam]
    [IsProbabilityMeasure ν] (hinv : lam.bind pi = lam) (hν : ν ≪ lam) {g h : X → ℝ}
    (hg : Measurable g) (hh : Measurable h) (i k : ℕ) (hgi : Integrable g (pushIter pi i ν)) {C : ℝ}
    (hC : ∀ᵐ x ∂lam, |h x| ≤ C) :
    ∫ ω, g (ω i) * h (ω (i + k)) ∂(chainPathLaw pi ν)
      = ∫ x, transfer pi lam k (fun y => ((pushIter pi i ν).rnDeriv lam y).toReal * g y) x * h x
          ∂lam := by
  have hac := pushIter_ac_of_invariant hinv hν i
  have hφ : Integrable (fun y => ((pushIter pi i ν).rnDeriv lam y).toReal * g y) lam :=
    (integrable_rnDeriv_smul_iff hac).2 hgi
  rw [integral_chain_mul_of_bounded hinv hν hg hh i k hgi hC,
    integral_transfer_mul_eq_iterate hinv hφ hh hC k, ← integral_rnDeriv_smul hac]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, mul_assoc]

end Chain

/-! ## (2) The stationary variance -/

section Variance

variable {X : Type*} [MeasurableSpace X] {pi : Kernel X X} [IsMarkovKernel pi] {lam : Measure X}

/-- `πᵏ` maps `L²(λ)` into itself. -/
theorem memLp_two_iterate_kernelIntegral [IsFiniteMeasure lam] (hinv : lam.bind pi = lam)
    {h : X → ℝ} (hh : MemLp h 2 lam) (k : ℕ) : MemLp ((kernelIntegral pi)^[k] h) 2 lam := by
  induction k with
  | zero => exact hh
  | succ k ih => rw [Function.iterate_succ_apply']; exact memLp_two_kernelIntegral hinv ih

/-- A mean-zero `g ∈ L²(λ)` as an element of `L²₀(λ)`. -/
def meanZeroL2 [IsFiniteMeasure lam] {g : X → ℝ} (hg : MemLp g 2 lam) (hg0 : ∫ x, g x ∂lam = 0) :
    L2Zero ℝ lam :=
  ⟨hg.toLp g, toLp_mem_L2Zero hg hg0⟩

theorem norm_meanZeroL2_sq [IsFiniteMeasure lam] {g : X → ℝ} (hg : MemLp g 2 lam)
    (hg0 : ∫ x, g x ∂lam = 0) : ‖meanZeroL2 hg hg0‖ ^ 2 = ∫ x, g x ^ 2 ∂lam :=
  norm_toLp_sq_eq_integral hg

/-- `‖g‖₂ = √(∫ g² dλ)`. -/
theorem norm_meanZeroL2 [IsFiniteMeasure lam] {g : X → ℝ} (hg : MemLp g 2 lam)
    (hg0 : ∫ x, g x ∂lam = 0) : ‖meanZeroL2 hg hg0‖ = Real.sqrt (∫ x, g x ^ 2 ∂lam) := by
  rw [← norm_meanZeroL2_sq hg hg0, Real.sqrt_sq (norm_nonneg _)]

/-- `P₀ᵏ g = πᵏg` a.e., `P₀` the Markov operator on `L²₀(λ)`. -/
theorem coeFn_kernelOp₀_pow_meanZeroL2 [IsFiniteMeasure lam] (hinv : lam.bind pi = lam) {g : X → ℝ}
    (hg : MemLp g 2 lam) (hg0 : ∫ x, g x ∂lam = 0) (k : ℕ) :
    (((kernelOp₀ pi lam hinv ^ k) (meanZeroL2 hg hg0) : Lp ℝ 2 lam) : X → ℝ)
      =ᵐ[lam] (kernelIntegral pi)^[k] g := by
  induction k with
  | zero => rw [pow_zero, one_apply_eq_self]; exact hg.coeFn_toLp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      Function.iterate_succ_apply']
    exact (coeFn_kernelOp₀ hinv _).trans (kernelIntegral_congr_ae hinv ih)

/-- `⟪L₀ᵏx, y⟫ = ⟪x, P₀ᵏy⟫`. -/
theorem inner_transferOp₀_pow_left [IsFiniteMeasure lam] (hinv : lam.bind pi = lam) (k : ℕ)
    (x y : L2Zero ℝ lam) :
    ⟪(transferOp₀ pi lam hinv ^ k) x, y⟫_ℝ = ⟪x, (kernelOp₀ pi lam hinv ^ k) y⟫_ℝ := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih,
      ← adjoint_transferOp₀, ContinuousLinearMap.adjoint_inner_right]

/-- `‖P₀ᵏ‖ = ‖L₀ᵏ‖`: the Markov operator and the transfer have the same norms on `L²₀(λ)`. -/
theorem norm_kernelOp₀_pow [IsFiniteMeasure lam] (hinv : lam.bind pi = lam) (k : ℕ) :
    ‖kernelOp₀ pi lam hinv ^ k‖ = ‖transferOp₀ pi lam hinv ^ k‖ := by
  rw [← adjoint_transferOp₀, norm_adjoint_pow]

/-- **The square of a sum of a process**: `𝔼(∑_{j<n} Y_j)² = ∑_{m<n} (𝔼Y_m² + 2∑_{i<m} 𝔼Y_iY_m)`. -/
theorem integral_sq_sum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hY : ∀ i j, Integrable (fun ω => Y i ω * Y j ω) P) (n : ℕ) :
    Integrable (fun ω => (∑ j ∈ Finset.range n, Y j ω) ^ 2) P ∧
    ∫ ω, (∑ j ∈ Finset.range n, Y j ω) ^ 2 ∂P
      = ∑ m ∈ Finset.range n, ((∫ ω, Y m ω * Y m ω ∂P)
          + 2 * ∑ i ∈ Finset.range m, ∫ ω, Y i ω * Y m ω ∂P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (fun ω => (∑ j ∈ Finset.range (n + 1), Y j ω) ^ 2)
        = fun ω => (∑ j ∈ Finset.range n, Y j ω) ^ 2
          + (Y n ω * Y n ω + 2 * ∑ i ∈ Finset.range n, Y i ω * Y n ω) := by
      funext ω
      rw [Finset.sum_range_succ, ← Finset.sum_mul]; ring
    have hs : Integrable (fun ω => ∑ i ∈ Finset.range n, Y i ω * Y n ω) P :=
      integrable_finsetSum _ fun i _ => hY i n
    have h2 : Integrable (fun ω => Y n ω * Y n ω + 2 * ∑ i ∈ Finset.range n, Y i ω * Y n ω) P :=
      (hY n n).add (hs.const_mul 2)
    rw [e]
    refine ⟨ih.1.add h2, ?_⟩
    rw [integral_add ih.1 h2, ih.2, integral_add (hY n n) (hs.const_mul 2), integral_const_mul,
      integral_finsetSum _ fun i _ => hY i n, Finset.sum_range_succ _ n]

/-- The products `g(X_i) h(X_j)` are integrable in stationarity, `g, h ∈ L²(λ)`. -/
theorem integrable_chain_mul_of_memLp [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {g h : X → ℝ} (hg : MemLp g 2 lam) (hh : MemLp h 2 lam) (i j : ℕ) :
    Integrable (fun ω : ℕ → X => g (ω i) * h (ω j)) (chainPathLaw pi lam) := by
  have key : ∀ {u : X → ℝ} (l : ℕ), MemLp u 2 lam →
      MemLp (fun ω : ℕ → X => u (ω l)) 2 (chainPathLaw pi lam) := fun l hu =>
    hu.comp_measurePreserving
      ⟨measurable_pi_apply l, chainPathLaw_map_eval_of_invariant pi hinv l⟩
  exact (key i hg).integrable_mul (key j hh)

/-- **(1)–(2) The stationary covariances**: `𝔼_λ g(X_i) g(X_{i+k}) = ⟪L₀ᵏg, g⟫`, `g ∈ L²(λ)` of
mean zero (no bound on `g`). -/
theorem integral_chain_mul_stationary [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {g : X → ℝ} (hgm : Measurable g) (hg : MemLp g 2 lam) (hg0 : ∫ x, g x ∂lam = 0) (i k : ℕ) :
    ∫ ω, g (ω i) * g (ω (i + k)) ∂(chainPathLaw pi lam)
      = ⟪(transferOp₀ pi lam hinv ^ k) (meanZeroL2 hg hg0), meanZeroL2 hg hg0⟫_ℝ := by
  rw [integral_chain_mul_eq_iterate lam hgm i k hgm fun m _ =>
    integrable_chain_mul_of_memLp hinv hg (memLp_two_iterate_kernelIntegral hinv hg m) _ _,
    ← chainPathLaw_map_eval, chainPathLaw_map_eval_of_invariant pi hinv,
    inner_transferOp₀_pow_left, Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kernelOp₀_pow_meanZeroL2 hinv hg hg0 k, hg.coeFn_toLp] with x h1 h2
  have h2' : ((meanZeroL2 hg hg0 : Lp ℝ 2 lam) : X → ℝ) x = g x := h2
  simp only [RCLike.inner_apply, conj_trivial, h1, h2', mul_comm]

/-- `∑_{m<n} (r₀ + 2 ∑_{i<m} r_{m−i}) = n r₀ + 2 ∑_{k=1}^{n−1} (n − k) r_k`. -/
theorem sum_toeplitz_eq (r : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, (r 0 + 2 * ∑ i ∈ Finset.range m, r (m - i))
      = n * r 0 + 2 * ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * r k := by
  have hrefl : ∀ m, ∑ i ∈ Finset.range m, r (m - i) = ∑ i ∈ Finset.range m, r (i + 1) := fun m => by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1; have := Finset.mem_range.1 hi; omega
  have hIco : ∀ n : ℕ, ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * r k
      = ∑ i ∈ Finset.range n, ((n : ℝ) - (i + 1)) * r (i + 1) := fun n => by
    rcases n with _ | n
    · simp
    · rw [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ _ n]
      simp only [Nat.add_sub_cancel, add_comm 1]
      push_cast
      simp
  rw [hIco]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, hrefl, Finset.sum_range_succ _ n]
    push_cast
    have : ∑ i ∈ Finset.range n, ((n : ℝ) + 1 - (i + 1)) * r (i + 1)
        = ∑ i ∈ Finset.range n, ((n : ℝ) - (i + 1)) * r (i + 1)
          + ∑ i ∈ Finset.range n, r (i + 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring

/-- **(2) The stationary variance, exactly**: for `g ∈ L²(λ)` of mean zero,
`𝔼_λ (∑_{j<n} g(X_j))² = n‖g‖² + 2 ∑_{k=1}^{n−1} (n − k) ⟪L₀ᵏg, g⟫`. -/
theorem chain_variance_eq [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {g : X → ℝ} (hgm : Measurable g) (hg : MemLp g 2 lam) (hg0 : ∫ x, g x ∂lam = 0) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2 ∂(chainPathLaw pi lam)
      = n * (∫ x, g x ^ 2 ∂lam) + 2 * ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k)
          * ⟪(transferOp₀ pi lam hinv ^ k) (meanZeroL2 hg hg0), meanZeroL2 hg hg0⟫_ℝ := by
  have h := (integral_sq_sum_eq (P := chainPathLaw pi lam) (Y := fun j ω => g (ω j))
    (fun i j => integrable_chain_mul_of_memLp hinv hg hg i j) n).2
  rw [h]
  have h0 : ⟪(transferOp₀ pi lam hinv ^ 0) (meanZeroL2 hg hg0), meanZeroL2 hg hg0⟫_ℝ
      = ∫ x, g x ^ 2 ∂lam := by
    rw [pow_zero, one_apply_eq_self, real_inner_self_eq_norm_sq, norm_meanZeroL2_sq]
  rw [← h0, ← sum_toeplitz_eq fun k =>
    ⟪(transferOp₀ pi lam hinv ^ k) (meanZeroL2 hg hg0), meanZeroL2 hg hg0⟫_ℝ]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  · exact integral_chain_mul_stationary hinv hgm hg hg0 m 0
  · congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 := integral_chain_mul_stationary hinv hgm hg hg0 i (m - i)
    rwa [Nat.add_sub_cancel' (Finset.mem_range.1 hi).le] at h1

/-- `⟪L₀ᵏx, x⟫ ≤ ‖L₀ᵏ‖ ‖x‖²`. -/
theorem inner_pow_le_norm_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (k : ℕ) (x : E) : ⟪(T ^ k) x, x⟫_ℝ ≤ ‖T ^ k‖ * ‖x‖ ^ 2 := by
  calc ⟪(T ^ k) x, x⟫_ℝ ≤ ‖(T ^ k) x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ (‖T ^ k‖ * ‖x‖) * ‖x‖ := by gcongr; exact (T ^ k).le_opNorm x
    _ = _ := by ring

/-- **(2) `𝔼_λ (∑_{j<n} g(X_j))² ≤ n ‖g‖₂² (2 ∑_{k<n} ‖L₀ᵏ‖ − 1)`.** -/
theorem chain_variance_le_sum [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {g : X → ℝ} (hgm : Measurable g) (hg : MemLp g 2 lam) (hg0 : ∫ x, g x ∂lam = 0) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2 ∂(chainPathLaw pi lam)
      ≤ n * (∫ x, g x ^ 2 ∂lam)
          * (2 * ∑ k ∈ Finset.range n, ‖transferOp₀ pi lam hinv ^ k‖ - 1) := by
  rw [chain_variance_eq hinv hgm hg hg0]
  set x := meanZeroL2 hg hg0 with hx
  set T := transferOp₀ pi lam hinv with hT
  rw [← norm_meanZeroL2_sq hg hg0, ← hx]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h0 : ‖x‖ ^ 2 = ‖T ^ 0‖ * ‖x‖ ^ 2 := by
    refine le_antisymm ?_ ?_
    · have := inner_pow_le_norm_mul T 0 x
      rwa [pow_zero, one_apply_eq_self, real_inner_self_eq_norm_sq] at this
    · have : ‖T ^ 0‖ ≤ 1 := by rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
      nlinarith [sq_nonneg ‖x‖]
  have hs : ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * ⟪(T ^ k) x, x⟫_ℝ
      ≤ ∑ k ∈ Finset.Ico 1 n, (n : ℝ) * (‖T ^ k‖ * ‖x‖ ^ 2) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.1 hk).2.le
    have hp : 0 ≤ ‖T ^ k‖ * ‖x‖ ^ 2 := by positivity
    calc ((n : ℝ) - k) * ⟪(T ^ k) x, x⟫_ℝ ≤ ((n : ℝ) - k) * (‖T ^ k‖ * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (inner_pow_le_norm_mul T k x) (by linarith)
      _ ≤ n * (‖T ^ k‖ * ‖x‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hp
          linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hsplit : ∑ k ∈ Finset.range n, ‖T ^ k‖
      = ‖T ^ 0‖ + ∑ k ∈ Finset.Ico 1 n, ‖T ^ k‖ := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hs
  rw [hsplit]
  calc (n : ℝ) * ‖x‖ ^ 2 + 2 * ∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - k) * ⟪(T ^ k) x, x⟫_ℝ
      ≤ n * ‖x‖ ^ 2 + 2 * (n * ((∑ k ∈ Finset.Ico 1 n, ‖T ^ k‖) * ‖x‖ ^ 2)) := by linarith
    _ = n * ‖x‖ ^ 2 * (2 * (∑ k ∈ Finset.Ico 1 n, ‖T ^ k‖) - 1)
          + 2 * n * (‖x‖ ^ 2) := by ring
    _ = n * ‖x‖ ^ 2 * (2 * (∑ k ∈ Finset.Ico 1 n, ‖T ^ k‖) - 1)
          + 2 * n * (‖T ^ 0‖ * ‖x‖ ^ 2) := by rw [← h0]
    _ = _ := by ring

/-- **(2) Through `B̂ = ∑ₙ ‖L₀ⁿ‖`**: `𝔼_λ (∑_{j<n} g(X_j))² ≤ n ‖g‖₂² (2B̂ − 1)`. -/
theorem chain_variance_le_B [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    (hsum : Summable (Mixing.beta (Markov.densityActionL2 pi lam hinv) (meanProj lam)))
    {g : X → ℝ} (hgm : Measurable g) (hg : MemLp g 2 lam) (hg0 : ∫ x, g x ∂lam = 0) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2 ∂(chainPathLaw pi lam)
      ≤ n * (∫ x, g x ^ 2 ∂lam)
          * (2 * Mixing.B (Markov.densityActionL2 pi lam hinv) (meanProj lam) - 1) := by
  refine (chain_variance_le_sum hinv hgm hg hg0 n).trans ?_
  have h1 : ∑ k ∈ Finset.range n, ‖transferOp₀ pi lam hinv ^ k‖
      ≤ Mixing.B (Markov.densityActionL2 pi lam hinv) (meanProj lam) := by
    rw [← Finset.sum_congr rfl fun k _ => beta_eq_norm_transferOp₀_pow pi hinv k]
    exact hsum.sum_le_tsum _ fun k _ => Mixing.beta_nonneg _ _ k
  have h2 : 0 ≤ ∫ x, g x ^ 2 ∂lam := integral_nonneg fun x => sq_nonneg _
  gcongr

/-- **(2) Under `PowContraction N₀ c`, `c < 1`**:
`𝔼_λ (∑_{j<n} g(X_j))² ≤ n ‖g‖₂² (2N₀/(1 − c) − 1)`. -/
theorem chain_variance_le_of_powContraction [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {N₀ : ℕ} (hN₀ : 0 < N₀) {c : ℝ} (hc1 : c < 1)
    (hc : PowContraction (transferOp₀ pi lam hinv) N₀ c)
    {g : X → ℝ} (hgm : Measurable g) (hg : MemLp g 2 lam) (hg0 : ∫ x, g x ∂lam = 0) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2 ∂(chainPathLaw pi lam)
      ≤ n * (∫ x, g x ^ 2 ∂lam) * (2 * N₀ / (1 - c) - 1) := by
  refine (chain_variance_le_B hinv (summable_beta_of_powContraction pi hinv hN₀ hc1 hc)
    hgm hg hg0 n).trans ?_
  have h2 : 0 ≤ ∫ x, g x ^ 2 ∂lam := integral_nonneg fun x => sq_nonneg _
  have h3 := B_le_of_powContraction pi hinv hN₀ hc1 hc
  have h4 : 2 * (N₀ : ℝ) / (1 - c) = 2 * (N₀ / (1 - c)) := by ring
  rw [h4]
  gcongr

/-- **`α(l) = (1 + l)/(1 − l)`**, the variance factor. -/
def pathAlpha (l : ℝ) : ℝ := (1 + l) / (1 - l)

theorem pathAlpha_eq {l : ℝ} (hl : l < 1) : pathAlpha l = 2 / (1 - l) - 1 := by
  have : 1 - l ≠ 0 := by linarith
  unfold pathAlpha; field_simp; ring

theorem pathAlpha_mono {l l' : ℝ} (hl' : l' < 1) (h : l ≤ l') : pathAlpha l ≤ pathAlpha l' := by
  rw [pathAlpha_eq (h.trans_lt hl'), pathAlpha_eq hl']
  have : 0 < 1 - l' := by linarith
  gcongr

theorem pathAlpha_nonneg {l : ℝ} (hl0 : 0 ≤ l) (hl : l < 1) : 0 ≤ pathAlpha l :=
  div_nonneg (by linarith) (by linarith)

/-- **(2) Under a norm gap `‖L₀‖ ≤ β < 1`**: `𝔼_λ (∑_{j<n} g(X_j))² ≤ n ‖g‖₂² α(β)`. -/
theorem chain_variance_le_of_normGap [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {β : ℝ} (hβ1 : β < 1) (hβ : NormGap (transferOp₀ pi lam hinv) β)
    {g : X → ℝ} (hgm : Measurable g) (hg : MemLp g 2 lam) (hg0 : ∫ x, g x ∂lam = 0) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2 ∂(chainPathLaw pi lam)
      ≤ n * (∫ x, g x ^ 2 ∂lam) * pathAlpha β := by
  have h := chain_variance_le_of_powContraction hinv one_pos hβ1
    (show PowContraction (transferOp₀ pi lam hinv) 1 β by
      rw [PowContraction, pow_one]; exact hβ) hgm hg hg0 n
  rwa [Nat.cast_one, mul_one, ← pathAlpha_eq hβ1] at h

end Variance

/-! ## (3) The mean square error with burn-in, from an `L²` density -/

section BurnIn

variable {X : Type*} [MeasurableSpace X] {pi : Kernel X X} [IsMarkovKernel pi] {lam : Measure X}

/-- `h − 1`, `h = dν/dλ`, has mean zero. -/
theorem integral_rnDeriv_sub_one [IsProbabilityMeasure lam] {ν : Measure X}
    [IsProbabilityMeasure ν] (hν : ν ≪ lam) :
    ∫ x, ((ν.rnDeriv lam x).toReal - 1) ∂lam = 0 := by
  rw [integral_sub Measure.integrable_toReal_rnDeriv (integrable_const 1),
    Measure.integral_toReal_rnDeriv hν]
  simp

/-- **The law at time `i` against a bounded function** (Rudolf's `L_i(u)`):
`∫ u d(νπⁱ) = ∫ u dλ + ∫ (L₀ⁱ(h − 1)) u dλ`, `h = dν/dλ ∈ L²(λ)`. -/
theorem integral_pushIter_eq_add [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ lam)
    (hw : MemLp (fun x => (ν.rnDeriv lam x).toReal - 1) 2 lam) {u : X → ℝ} (hu : Measurable u)
    {C : ℝ} (hC : ∀ᵐ x ∂lam, |u x| ≤ C) (i : ℕ) :
    ∫ x, u x ∂(pushIter pi i ν) = ∫ x, u x ∂lam
      + ∫ x, (((transferOp₀ pi lam hinv ^ i) (meanZeroL2 hw (integral_rnDeriv_sub_one hν)) :
          Lp ℝ 2 lam) : X → ℝ) x * u x ∂lam := by
  have hK := measurable_iterate_kernelIntegral (pi := pi) hu i
  have hKC := ae_abs_iterate_kernelIntegral_le hinv hC i
  have hwi : Integrable (fun x => (ν.rnDeriv lam x).toReal - 1) lam := hw.integrable (by norm_num)
  have hKi : Integrable ((kernelIntegral pi)^[i] u) lam :=
    Integrable.of_bound hK.aestronglyMeasurable C hKC
  have e0 : ∫ x, (kernelIntegral pi)^[i] u x ∂lam = ∫ x, u x ∂lam := by
    rw [← integral_pushIter_eq_iterate hinv Measure.AbsolutelyContinuous.rfl hu hC i,
      ← chainPathLaw_map_eval, chainPathLaw_map_eval_of_invariant pi hinv]
  have e1 : ∫ x, (((transferOp₀ pi lam hinv ^ i) (meanZeroL2 hw (integral_rnDeriv_sub_one hν)) :
      Lp ℝ 2 lam) : X → ℝ) x * u x ∂lam
      = ∫ x, ((ν.rnDeriv lam x).toReal - 1) * (kernelIntegral pi)^[i] u x ∂lam := by
    rw [← integral_transfer_mul_eq_iterate hinv hwi hu hC i]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_transferOp₀_pow hinv i (meanZeroL2 hw (integral_rnDeriv_sub_one hν))]
      with x hx
    rw [hx, transfer_congr_ae pi lam i (show ((meanZeroL2 hw (integral_rnDeriv_sub_one hν) :
      Lp ℝ 2 lam) : X → ℝ) =ᵐ[lam] _ from hw.coeFn_toLp)]
  rw [integral_pushIter_eq_iterate hinv hν hu hC i, ← integral_rnDeriv_smul hν, e1, ← e0,
    ← integral_add hKi (hwi.mul_bdd (c := C) hK.aestronglyMeasurable hKC)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]; ring

/-- `‖Tᵏ‖ ≤ βᵏ` under a norm gap. -/
theorem norm_pow_le_of_normGap [IsFiniteMeasure lam] (hinv : lam.bind pi = lam) {β : ℝ}
    (hβ : NormGap (transferOp₀ pi lam hinv) β) (k : ℕ) :
    ‖transferOp₀ pi lam hinv ^ k‖ ≤ β ^ k := by
  have h := PowContraction.norm_pow_le (T := transferOp₀ pi lam hinv) (m := 1) (c := β)
    (by rw [PowContraction, pow_one]; exact hβ) (norm_transferOp₀_le_one hinv) k
  rwa [Nat.div_one] at h

/-- **The two-point functions from `ν`**: `𝔼_ν g(X_i) g(X_{i+k}) ≤ 𝔼_λ g(X_0) g(X_k)
+ β^{i+k} G ‖g‖₂ ‖h − 1‖₂`, for `|g| ≤ G` and `‖L₀‖ ≤ β`. -/
theorem integral_chain_mul_le_burnIn [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ lam)
    (hw : MemLp (fun x => (ν.rnDeriv lam x).toReal - 1) 2 lam)
    {β : ℝ} (hβ : NormGap (transferOp₀ pi lam hinv) β) {g : X → ℝ} (hgm : Measurable g)
    (hg0 : ∫ x, g x ∂lam = 0) {G : ℝ} (hG : ∀ᵐ x ∂lam, |g x| ≤ G) (i k : ℕ) :
    ∫ ω, g (ω i) * g (ω (i + k)) ∂(chainPathLaw pi ν)
      ≤ (∫ ω, g (ω 0) * g (ω (0 + k)) ∂(chainPathLaw pi lam))
        + β ^ (i + k) * (G * Real.sqrt (∫ x, g x ^ 2 ∂lam)
            * Real.sqrt (∫ x, ((ν.rnDeriv lam x).toReal - 1) ^ 2 ∂lam)) := by
  have hβ0 : 0 ≤ β := le_trans (by positivity) (show ‖transferOp₀ pi lam hinv‖ ≤ β from hβ)
  obtain ⟨x₁, hx₁⟩ := hG.exists
  have hG0 : 0 ≤ G := (abs_nonneg _).trans hx₁
  have hg : MemLp g 2 lam := MemLp.of_bound hgm.aestronglyMeasurable G hG
  have hKm := measurable_iterate_kernelIntegral (pi := pi) hgm k
  have hKG := ae_abs_iterate_kernelIntegral_le hinv hG k
  have hum : Measurable fun x => g x * (kernelIntegral pi)^[k] g x := hgm.mul hKm
  have huC : ∀ᵐ x ∂lam, |g x * (kernelIntegral pi)^[k] g x| ≤ G * G := by
    filter_upwards [hG, hKG] with x h1 h2
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hG0
  have hgi : ∀ (ν' : Measure X) [IsProbabilityMeasure ν'], ν' ≪ lam → ∀ j,
      Integrable g (pushIter pi j ν') := fun ν' _ hν' j =>
    Integrable.of_bound hgm.aestronglyMeasurable G ((pushIter_ac_of_invariant hinv hν' j).ae_le hG)
  rw [integral_chain_mul_of_bounded hinv hν hgm hgm i k (hgi ν hν i) hG,
    integral_chain_mul_of_bounded hinv Measure.AbsolutelyContinuous.rfl hgm hgm 0 k
      (hgi lam Measure.AbsolutelyContinuous.rfl 0) hG,
    integral_pushIter_eq_add hinv hν hw hum huC i, pushIter_zero]
  gcongr
  set w := meanZeroL2 hw (integral_rnDeriv_sub_one hν) with hwdef
  set x := meanZeroL2 hg hg0 with hx
  have huL : MemLp (fun x => g x * (kernelIntegral pi)^[k] g x) 2 lam :=
    MemLp.of_bound hum.aestronglyMeasurable (G * G) huC
  have e : ∫ s, (((transferOp₀ pi lam hinv ^ i) w : Lp ℝ 2 lam) : X → ℝ) s
        * (g s * (kernelIntegral pi)^[k] g s) ∂lam
      = ⟪((transferOp₀ pi lam hinv ^ i) w : Lp ℝ 2 lam), huL.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [huL.coeFn_toLp] with s hs
    simp only [RCLike.inner_apply, conj_trivial, hs, mul_comm]
  have hnu : ‖huL.toLp _‖ ≤ G * ‖((kernelOp₀ pi lam hinv ^ k) x : Lp ℝ 2 lam)‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [huL.coeFn_toLp, coeFn_kernelOp₀_pow_meanZeroL2 hinv hg hg0 k, hG]
      with s h1 h2 h3
    rw [h1, h2, norm_mul]
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have hPk : ‖(kernelOp₀ pi lam hinv ^ k) x‖ ≤ β ^ k * ‖x‖ := by
    refine ((kernelOp₀ pi lam hinv ^ k).le_opNorm x).trans ?_
    rw [norm_kernelOp₀_pow]
    exact mul_le_mul_of_nonneg_right (norm_pow_le_of_normGap hinv hβ k) (norm_nonneg _)
  have hLi : ‖(transferOp₀ pi lam hinv ^ i) w‖ ≤ β ^ i * ‖w‖ :=
    ((transferOp₀ pi lam hinv ^ i).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (norm_pow_le_of_normGap hinv hβ i) (norm_nonneg _))
  rw [e, ← norm_meanZeroL2 hg hg0, ← norm_meanZeroL2 hw (integral_rnDeriv_sub_one hν)]
  calc ⟪((transferOp₀ pi lam hinv ^ i) w : Lp ℝ 2 lam), huL.toLp _⟫_ℝ
      ≤ ‖(transferOp₀ pi lam hinv ^ i) w‖ * ‖huL.toLp _‖ := real_inner_le_norm _ _
    _ ≤ (β ^ i * ‖w‖) * (G * (β ^ k * ‖x‖)) := by
        refine mul_le_mul hLi (hnu.trans (mul_le_mul_of_nonneg_left hPk hG0)) (norm_nonneg _)
          (by positivity)
    _ = β ^ (i + k) * (G * ‖x‖ * ‖w‖) := by ring

/-- `∑_{m<n} (2m + 1) βᵐ ≤ (1 + β)/(1 − β)²`. -/
theorem sum_odd_mul_pow_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * β ^ m ≤ (1 + β) / (1 - β) ^ 2 := by
  have key : ∀ n : ℕ, (∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * β ^ m) * (1 - β) ^ 2
      = 1 + β - β ^ n * (2 * n + 1 - (2 * n - 1) * β) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  rw [le_div_iff₀ (by have : 0 < 1 - β := by linarith
                      positivity), key]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : 0 ≤ 2 * (n : ℝ) + 1 - (2 * n - 1) * β := by nlinarith
  have := mul_nonneg (pow_nonneg h0 n) h2
  linarith

/-- **(3) The square of the path sum after a burn-in `n₀`, from `ν = hλ`**:
`𝔼_ν (∑_{j<n} g(X_{n₀+j}))² ≤ 𝔼_λ (∑_{j<n} g(X_j))² + β^{n₀} (1 + β)/(1 − β)² G ‖g‖₂ ‖h − 1‖₂`. -/
theorem chain_sq_sum_burnIn_le [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ lam)
    (hw : MemLp (fun x => (ν.rnDeriv lam x).toReal - 1) 2 lam)
    {β : ℝ} (hβ1 : β < 1) (hβ : NormGap (transferOp₀ pi lam hinv) β) {g : X → ℝ}
    (hgm : Measurable g) (hg0 : ∫ x, g x ∂lam = 0) {G : ℝ} (hG : ∀ᵐ x ∂lam, |g x| ≤ G)
    (n₀ n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, g (ω (n₀ + j))) ^ 2 ∂(chainPathLaw pi ν)
      ≤ (∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2 ∂(chainPathLaw pi lam))
        + β ^ n₀ * ((1 + β) / (1 - β) ^ 2) * (G * Real.sqrt (∫ x, g x ^ 2 ∂lam)
            * Real.sqrt (∫ x, ((ν.rnDeriv lam x).toReal - 1) ^ 2 ∂lam)) := by
  have hβ0 : 0 ≤ β := le_trans (by positivity) (show ‖transferOp₀ pi lam hinv‖ ≤ β from hβ)
  obtain ⟨x₁, hx₁⟩ := hG.exists
  have hG0 : 0 ≤ G := (abs_nonneg _).trans hx₁
  have hint : ∀ (ν' : Measure X) [IsProbabilityMeasure ν'], ν' ≪ lam → ∀ i j,
      Integrable (fun ω : ℕ → X => g (ω i) * g (ω j)) (chainPathLaw pi ν') := fun ν' _ hν' i j => by
    refine Integrable.of_bound ((hgm.comp (measurable_pi_apply i)).mul
      (hgm.comp (measurable_pi_apply j))).aestronglyMeasurable (G * G) ?_
    filter_upwards [ae_chain_of_ae hinv hν' hG i, ae_chain_of_ae hinv hν' hG j] with ω h1 h2
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hG0
  have hg : MemLp g 2 lam := MemLp.of_bound hgm.aestronglyMeasurable G hG
  set D := G * Real.sqrt (∫ x, g x ^ 2 ∂lam)
    * Real.sqrt (∫ x, ((ν.rnDeriv lam x).toReal - 1) ^ 2 ∂lam) with hD
  have hD0 : 0 ≤ D := by positivity
  rw [(integral_sq_sum_eq (P := chainPathLaw pi ν) (Y := fun j ω => g (ω (n₀ + j)))
      (fun i j => hint ν hν _ _) n).2,
    (integral_sq_sum_eq (P := chainPathLaw pi lam) (Y := fun j ω => g (ω j))
      (fun i j => hint lam Measure.AbsolutelyContinuous.rfl i j) n).2]
  -- stationarity: the covariances depend on the lag only
  have hst : ∀ i k, ∫ ω, g (ω i) * g (ω (i + k)) ∂(chainPathLaw pi lam)
      = ∫ ω, g (ω 0) * g (ω (0 + k)) ∂(chainPathLaw pi lam) := fun i k => by
    rw [integral_chain_mul_stationary hinv hgm hg hg0, integral_chain_mul_stationary hinv hgm hg hg0]
  have hcov : ∀ i m, i ≤ m → ∫ ω, g (ω (n₀ + i)) * g (ω (n₀ + m)) ∂(chainPathLaw pi ν)
      ≤ (∫ ω, g (ω i) * g (ω m) ∂(chainPathLaw pi lam)) + β ^ (n₀ + m) * D := fun i m him => by
    have h := integral_chain_mul_le_burnIn hinv hν hw hβ hgm hg0 hG (n₀ + i) (m - i)
    have e1 : n₀ + i + (m - i) = n₀ + m := by omega
    rw [← hst i (m - i), e1, Nat.add_sub_cancel' him] at h
    exact h
  have hterm : ∀ m ∈ Finset.range n,
      ((∫ ω, g (ω (n₀ + m)) * g (ω (n₀ + m)) ∂(chainPathLaw pi ν))
        + 2 * ∑ i ∈ Finset.range m, ∫ ω, g (ω (n₀ + i)) * g (ω (n₀ + m)) ∂(chainPathLaw pi ν))
      ≤ ((∫ ω, g (ω m) * g (ω m) ∂(chainPathLaw pi lam))
        + 2 * ∑ i ∈ Finset.range m, ∫ ω, g (ω i) * g (ω m) ∂(chainPathLaw pi lam))
        + β ^ n₀ * D * ((2 * (m : ℝ) + 1) * β ^ m) := fun m _ => by
    have h1 := hcov m m le_rfl
    have h2 : ∑ i ∈ Finset.range m, ∫ ω, g (ω (n₀ + i)) * g (ω (n₀ + m)) ∂(chainPathLaw pi ν)
        ≤ ∑ i ∈ Finset.range m, ((∫ ω, g (ω i) * g (ω m) ∂(chainPathLaw pi lam))
          + β ^ (n₀ + m) * D) :=
      Finset.sum_le_sum fun i hi => hcov i m (Finset.mem_range.1 hi).le
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have e : β ^ (n₀ + m) = β ^ n₀ * β ^ m := pow_add _ _ _
    rw [e] at h1 h2
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left (sum_odd_mul_pow_le hβ0 hβ1 n)
    (mul_nonneg (pow_nonneg hβ0 n₀) hD0)
  have e : β ^ n₀ * ((1 + β) / (1 - β) ^ 2) * D = β ^ n₀ * D * ((1 + β) / (1 - β) ^ 2) := by ring
  rw [e]
  linarith

/-- The path average after a burn-in `n₀`: `n⁻¹ ∑_{j<n} f(X_{n₀+j})`. -/
def pathAverage (f : X → ℝ) (n₀ n : ℕ) (ω : ℕ → X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (ω (n₀ + j))

theorem measurable_pathAverage {f : X → ℝ} (hf : Measurable f) (n₀ n : ℕ) :
    Measurable (pathAverage f n₀ n) :=
  (Finset.measurable_fun_sum _ fun _ _ => hf.comp (measurable_pi_apply _)).const_mul _

omit [MeasurableSpace X] in
/-- `n⁻¹ ∑ f(X_{n₀+j}) − a = n⁻¹ ∑ (f(X_{n₀+j}) − a)`, `n > 0`. -/
theorem pathAverage_sub {f : X → ℝ} {n : ℕ} (hn : 0 < n) (n₀ : ℕ) (a : ℝ) (ω : ℕ → X) :
    pathAverage f n₀ n ω - a = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (f (ω (n₀ + j)) - a) := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [pathAverage, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- **(3) The mean square error with burn-in, sharpened form** (Rudolf 2012, Thm 3.41 at `p = ∞`,
without reversibility; constants `(1 + β)/(1 − β)` and `(1 + β)`, proved here): `X₀ ∼ ν = hλ`,
`h ∈ L²(λ)`, `g = f − ∫f dλ`, `|g| ≤ G` `λ`-a.e., `‖L₀‖ ≤ β < 1`:
`𝔼_ν |n⁻¹∑_{j<n} f(X_{n₀+j}) − ∫f dλ|² ≤ (1+β)/(n(1−β)) ‖g‖₂²
+ (1+β) β^{n₀} G ‖g‖₂ ‖h − 1‖₂/(n²(1−β)²)`. -/
theorem mse_burnIn_le [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ lam)
    (hL2 : MemLp (fun x => (ν.rnDeriv lam x).toReal) 2 lam)
    {β : ℝ} (hβ1 : β < 1) (hβ : NormGap (transferOp₀ pi lam hinv) β) {f : X → ℝ}
    (hf : Measurable f) {G : ℝ} (hG : ∀ᵐ x ∂lam, |f x - ∫ y, f y ∂lam| ≤ G) (n₀ : ℕ) {n : ℕ}
    (hn : 0 < n) :
    ∫ ω, (pathAverage f n₀ n ω - ∫ y, f y ∂lam) ^ 2 ∂(chainPathLaw pi ν)
      ≤ (1 + β) / (n * (1 - β)) * ∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam
        + (1 + β) * β ^ n₀ * G * Real.sqrt (∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam)
            * Real.sqrt (∫ x, ((ν.rnDeriv lam x).toReal - 1) ^ 2 ∂lam)
          / (n ^ 2 * (1 - β) ^ 2) := by
  set m := ∫ y, f y ∂lam with hm
  have hgm : Measurable fun x => f x - m := hf.sub_const m
  have hg : MemLp (fun x => f x - m) 2 lam := MemLp.of_bound hgm.aestronglyMeasurable G hG
  have hfi : Integrable f lam := by
    refine ((hg.integrable (by norm_num)).add (integrable_const m)).congr
      (ae_of_all _ fun x => ?_)
    simp
  have hg0 : ∫ x, (f x - m) ∂lam = 0 := by
    rw [integral_sub hfi (integrable_const m)]; simp [hm]
  have hw : MemLp (fun x => (ν.rnDeriv lam x).toReal - 1) 2 lam := hL2.sub (memLp_const 1)
  have h1 := chain_sq_sum_burnIn_le hinv hν hw hβ1 hβ hgm hg0 hG n₀ n
  have h2 := chain_variance_le_of_normGap hinv hβ1 hβ hgm hg hg0 n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < 1 - β := by linarith
  simp only [pathAverage_sub hn, mul_pow]
  rw [integral_const_mul]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _))
    (show 0 ≤ ((n : ℝ)⁻¹) ^ 2 by positivity)
  refine h3.trans (le_of_eq ?_)
  unfold pathAlpha
  field_simp

/-- `|f| ≤ F` gives `|f − ∫f| ≤ 2F` and `∫ (f − ∫f)² ≤ F²`. -/
theorem centered_bounds {X : Type*} [MeasurableSpace X] {lam : Measure X} [IsProbabilityMeasure lam]
    {f : X → ℝ} (hf : Measurable f) {F : ℝ} (hF : ∀ᵐ x ∂lam, |f x| ≤ F) :
    (∀ᵐ x ∂lam, |f x - ∫ y, f y ∂lam| ≤ 2 * F) ∧
      ∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam ≤ F ^ 2 := by
  have hm : |∫ y, f y ∂lam| ≤ F := by
    have := norm_integral_le_of_norm_le_const (μ := lam) (f := f) hF
    simpa using this
  have hfi : Integrable f lam := Integrable.of_bound hf.aestronglyMeasurable F hF
  have hf2 : Integrable (fun x => f x ^ 2) lam :=
    (MemLp.of_bound (p := 2) hf.aestronglyMeasurable F hF).integrable_sq
  refine ⟨hF.mono fun x hx => (abs_sub _ _).trans (by linarith), ?_⟩
  set m := ∫ y, f y ∂lam with hmdef
  have e : ∫ x, (f x - m) ^ 2 ∂lam = (∫ x, f x ^ 2 ∂lam) - m ^ 2 := by
    have e1 : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - (2 * m * f x - m ^ 2) := by
      funext x; ring
    have h1 : Integrable (fun x => 2 * m * f x) lam := hfi.const_mul _
    have h3 : Integrable (fun x => 2 * m * f x - m ^ 2) lam := h1.sub (integrable_const _)
    rw [e1, integral_sub hf2 h3, integral_sub h1 (integrable_const _),
      integral_const_mul, ← hmdef]
    simp; ring
  have h2 : ∫ x, f x ^ 2 ∂lam ≤ F ^ 2 := by
    calc ∫ x, f x ^ 2 ∂lam ≤ ∫ _, F ^ 2 ∂lam := by
          refine integral_mono_ae hf2 (integrable_const _) (hF.mono fun x hx => ?_)
          exact sq_le_sq' (by linarith [(abs_le.1 hx).1]) (abs_le.1 hx).2
      _ = F ^ 2 := by simp
  rw [e]; nlinarith [sq_nonneg m]

/-- `(n⁻¹∑f(X_{n₀+j}) − ∫f)²` is integrable. -/
theorem integrable_sq_pathAverage_sub [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ lam) {f : X → ℝ} (hf : Measurable f) {G : ℝ}
    (hG : ∀ᵐ x ∂lam, |f x - ∫ y, f y ∂lam| ≤ G) (n₀ : ℕ) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => (pathAverage f n₀ n ω - ∫ y, f y ∂lam) ^ 2) (chainPathLaw pi ν) := by
  simp only [pathAverage_sub hn]
  set m := ∫ y, f y ∂lam
  have h1 : ∀ j ∈ Finset.range n,
      MemLp (fun ω : ℕ → X => f (ω (n₀ + j)) - m) 2 (chainPathLaw pi ν) := fun j _ =>
    MemLp.of_bound ((hf.sub_const m).comp (measurable_pi_apply (n₀ + j))).aestronglyMeasurable G
      (ae_chain_of_ae hinv hν hG (n₀ + j))
  have h2 := (memLp_finsetSum _ h1).const_mul (n : ℝ)⁻¹
  exact h2.integrable_sq

/-- `exp(t ∑(f_i(X_i) − m_i))` is integrable for bounded `f_i`. -/
theorem integrable_exp_chain_sum {X : Type*} [MeasurableSpace X] (Q : Measure (ℕ → X))
    [IsFiniteMeasure Q] (m : ℕ → ℝ) {a b : ℕ → ℝ} {f : ℕ → X → ℝ} (hf : ∀ i, Measurable (f i))
    (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (n : ℕ) (t : ℝ) :
    Integrable (fun ω : ℕ → X =>
      Real.exp (t * ∑ i ∈ Finset.range n, (f i (ω i) - m i))) Q := by
  refine integrable_exp_mul_of_mem_Icc (a := ∑ i ∈ Finset.range n, (a i - m i))
    (b := ∑ i ∈ Finset.range n, (b i - m i))
    (Finset.measurable_fun_sum _ fun i _ =>
      ((hf i).comp (measurable_pi_apply i)).sub_const _).aemeasurable (ae_of_all _ fun ω => ?_)
  exact ⟨Finset.sum_le_sum fun i _ => sub_le_sub_right (hab i _).1 _,
    Finset.sum_le_sum fun i _ => sub_le_sub_right (hab i _).2 _⟩

end BurnIn

section BurnInCorollaries

variable {X : Type*} [MeasurableSpace X] {pi : Kernel X X} [IsMarkovKernel pi] {lam : Measure X}

/-- **A bounded density**: `ν ≤ Mλ` gives `h = dν/dλ ∈ L²(λ)` and `‖h − 1‖₂ ≤ √(M − 1)`. -/
theorem sqrt_integral_rnDeriv_sub_one_sq_le [IsProbabilityMeasure lam] {ν : Measure X}
    [IsProbabilityMeasure ν] {M : ℝ≥0} (hM : ν ≤ (M : ℝ≥0∞) • lam) :
    MemLp (fun x => (ν.rnDeriv lam x).toReal) 2 lam ∧
      Real.sqrt (∫ x, ((ν.rnDeriv lam x).toReal - 1) ^ 2 ∂lam) ≤ Real.sqrt (M - 1) := by
  obtain ⟨h1, h2⟩ := eLpNorm_densityDiff_self_le lam ν hM
  have hae : densityDiff lam lam ν =ᵐ[lam] fun x => 1 - (ν.rnDeriv lam x).toReal := by
    filter_upwards [Measure.rnDeriv_self lam] with s hs
    simp [densityDiff, hs]
  have h3 : MemLp (fun x => 1 - (ν.rnDeriv lam x).toReal) 2 lam := h1.ae_eq hae
  constructor
  · have := (memLp_const (1 : ℝ)).sub h3
    refine this.ae_eq (ae_of_all _ fun x => ?_)
    simp
  · refine le_trans (le_of_eq ?_) h2
    rw [eLpNorm_congr_ae hae, ← Lp.norm_toLp _ h3, ← Real.sqrt_sq (norm_nonneg (h3.toLp _)),
      norm_toLp_sq_eq_integral]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce; ring

/-- **(3) The non-reversible bound of Rudolf 2012, Theorem 3.41, at `p = ∞`**, the printed constant
`64p/(p − 2)` read as its limit `64`: for `|f| ≤ F` `λ`-a.e., the mean square error is
`≤ 2F²/(n(1 − β)) + 64 F² β^{n₀} ‖h − 1‖₂/(n²(1 − β)²)`. The bound only: neither the limit statement
(3.27) nor the reversible branch `2/(n(1 − Λ))` of the theorem is proved. Rudolf's
`X₁ ∼ ν` and `n⁻¹∑_{j=1}^n f(X_{j+n₀})` are this file's `X₀ ∼ ν` and `n⁻¹∑_{j<n} f(X_{n₀+j})`. -/
theorem mse_burnIn_le_rudolf [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ lam)
    (hL2 : MemLp (fun x => (ν.rnDeriv lam x).toReal) 2 lam)
    {β : ℝ} (hβ1 : β < 1) (hβ : NormGap (transferOp₀ pi lam hinv) β) {f : X → ℝ}
    (hf : Measurable f) {F : ℝ} (hF : ∀ᵐ x ∂lam, |f x| ≤ F) (n₀ : ℕ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (pathAverage f n₀ n ω - ∫ y, f y ∂lam) ^ 2 ∂(chainPathLaw pi ν)
      ≤ 2 * F ^ 2 / (n * (1 - β))
        + 64 * F ^ 2 * β ^ n₀ * Real.sqrt (∫ x, ((ν.rnDeriv lam x).toReal - 1) ^ 2 ∂lam)
          / (n ^ 2 * (1 - β) ^ 2) := by
  have hβ0 : 0 ≤ β := le_trans (by positivity) (show ‖transferOp₀ pi lam hinv‖ ≤ β from hβ)
  obtain ⟨x₁, hx₁⟩ := hF.exists
  have hF0 : 0 ≤ F := (abs_nonneg _).trans hx₁
  obtain ⟨hG, hV⟩ := centered_bounds hf hF
  have h := mse_burnIn_le hinv hν hL2 hβ1 hβ hf hG n₀ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 0 < 1 - β := by linarith
  have hs : Real.sqrt (∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam) ≤ F :=
    (Real.sqrt_le_sqrt hV).trans (Real.sqrt_sq hF0).le
  set s := Real.sqrt (∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam)
  set d := Real.sqrt (∫ x, ((ν.rnDeriv lam x).toReal - 1) ^ 2 ∂lam)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine h.trans (add_le_add ?_ ?_)
  · calc (1 + β) / (n * (1 - β)) * ∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam
        ≤ 2 / (n * (1 - β)) * F ^ 2 := by gcongr; linarith
      _ = _ := by ring
  · have h1 : (1 + β) * β ^ n₀ * (2 * F) * s * d ≤ 2 * β ^ n₀ * (2 * F) * F * d := by
      gcongr; linarith
    have h2 : 0 ≤ F ^ 2 * β ^ n₀ * d := by positivity
    have h3 : (1 + β) * β ^ n₀ * (2 * F) * s * d ≤ 64 * F ^ 2 * β ^ n₀ * d := by linarith
    exact div_le_div_of_nonneg_right h3 (by positivity)

/-- **Chebyshev** from a mean square error: `P(ε ≤ |Y − m|) ≤ 𝔼(Y − m)²/ε²`. -/
theorem measureReal_abs_ge_le_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {m : ℝ} (hY : Integrable (fun ω => (Y ω - m) ^ 2) P)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |Y ω - m|} ≤ (∫ ω, (Y ω - m) ^ 2 ∂P) / ε ^ 2 := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun ω => sq_nonneg (Y ω - m))
    hY (ε ^ 2)
  have e : {ω | ε ^ 2 ≤ (Y ω - m) ^ 2} = {ω | ε ≤ |Y ω - m|} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [← sq_abs (Y ω - m)]
    exact pow_le_pow_iff_left₀ hε.le (abs_nonneg _) two_ne_zero
  rw [e] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- **(3) The tail, by Chebyshev**: `P_ν(|n⁻¹∑ f(X_{n₀+j}) − ∫f dλ| ≥ ε) ≤` the bound of
`mse_burnIn_le` over `ε²`. -/
theorem pathAverage_tail_le [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ lam)
    (hL2 : MemLp (fun x => (ν.rnDeriv lam x).toReal) 2 lam)
    {β : ℝ} (hβ1 : β < 1) (hβ : NormGap (transferOp₀ pi lam hinv) β) {f : X → ℝ}
    (hf : Measurable f) {G : ℝ} (hG : ∀ᵐ x ∂lam, |f x - ∫ y, f y ∂lam| ≤ G) (n₀ : ℕ) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    (chainPathLaw pi ν).real {ω | ε ≤ |pathAverage f n₀ n ω - ∫ y, f y ∂lam|}
      ≤ ((1 + β) / (n * (1 - β)) * ∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam
        + (1 + β) * β ^ n₀ * G * Real.sqrt (∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam)
            * Real.sqrt (∫ x, ((ν.rnDeriv lam x).toReal - 1) ^ 2 ∂lam)
          / (n ^ 2 * (1 - β) ^ 2)) / ε ^ 2 := by
  refine (measureReal_abs_ge_le_of_sq (integrable_sq_pathAverage_sub hinv hν hf hG n₀ hn) hε).trans
    ?_
  have := mse_burnIn_le hinv hν hL2 hβ1 hβ hf hG n₀ hn
  gcongr

/-- **(2) As a variance**: for `f ∈ L²(λ)`, not centred,
`Var_λ(∑_{j<n} f(X_j)) ≤ n α(β) Var_λ(f)`. -/
theorem variance_chain_sum_le [IsProbabilityMeasure lam] (hinv : lam.bind pi = lam)
    {β : ℝ} (hβ1 : β < 1) (hβ : NormGap (transferOp₀ pi lam hinv) β) {f : X → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 lam) (n : ℕ) :
    Var[fun ω => ∑ j ∈ Finset.range n, f (ω j); chainPathLaw pi lam]
      ≤ n * pathAlpha β * Var[f; lam] := by
  have hfi : Integrable f lam := hf.integrable (by norm_num)
  set m := ∫ y, f y ∂lam with hm
  have hg0 : ∫ x, (f x - m) ∂lam = 0 := by
    rw [integral_sub hfi (integrable_const m)]; simp [hm]
  have hMP : ∀ j, MeasurePreserving (fun ω : ℕ → X => ω j) (chainPathLaw pi lam) lam := fun j =>
    ⟨measurable_pi_apply j, chainPathLaw_map_eval_of_invariant pi hinv j⟩
  have hE : ∫ ω, ∑ j ∈ Finset.range n, f (ω j) ∂(chainPathLaw pi lam) = n * m := by
    have h1 : ∀ j, ∫ ω : ℕ → X, f (ω j) ∂(chainPathLaw pi lam) = m := fun j => by
      rw [← integral_map (φ := fun ω : ℕ → X => ω j) (measurable_pi_apply j).aemeasurable
        hfm.aestronglyMeasurable, chainPathLaw_map_eval_of_invariant pi hinv]
    have h2 : ∀ j ∈ Finset.range n,
        Integrable (fun ω : ℕ → X => f (ω j)) (chainPathLaw pi lam) := fun j _ =>
      (hMP j).integrable_comp_of_integrable hfi
    rw [integral_finsetSum _ h2, Finset.sum_congr rfl fun j _ => h1 j]
    simp
  have hSm : Measurable fun ω : ℕ → X => ∑ j ∈ Finset.range n, f (ω j) :=
    Finset.measurable_fun_sum _ fun j _ => hfm.comp (measurable_pi_apply j)
  rw [variance_eq_integral hSm.aemeasurable, variance_eq_integral hfm.aemeasurable, hE]
  have h := chain_variance_le_of_normGap hinv hβ1 hβ (hfm.sub_const m) (hf.sub (memLp_const m))
    hg0 n
  have e : ∀ ω : ℕ → X, (∑ j ∈ Finset.range n, f (ω j)) - n * m
      = ∑ j ∈ Finset.range n, (f (ω j) - m) := fun ω => by
    rw [Finset.sum_sub_distrib]; simp
  simp only [e]
  linarith

end BurnInCorollaries

/-! ### The planned index `β^{n₀+1}` is false when `X₀ ∼ ν` -/

section Planned

/-- `P₀ = 0` for the resampling chain `π(x, ·) = λ` (the i.i.d. chain). -/
theorem kernelOp₀_const {X : Type*} [MeasurableSpace X] (lam : Measure X) [IsProbabilityMeasure lam]
    (hinv : lam.bind (Kernel.const X lam) = lam) : kernelOp₀ (Kernel.const X lam) lam hinv = 0 := by
  refine ContinuousLinearMap.ext fun f => Subtype.ext (Lp.ext ?_)
  refine (coeFn_kernelOp₀ hinv f).trans ?_
  have h0 : ∫ x, ((f : Lp ℝ 2 lam) : X → ℝ) x ∂lam = 0 := mem_L2Zero_iff.1 f.2
  filter_upwards [Lp.coeFn_zero ℝ 2 lam] with x hx
  have e : (((0 : L2Zero ℝ lam →L[ℝ] L2Zero ℝ lam) f : L2Zero ℝ lam) : Lp ℝ 2 lam) = 0 := rfl
  rw [e, hx]
  simpa [kernelIntegral] using h0

/-- `λ` is invariant under resampling from `λ`. -/
theorem bind_const_self {X : Type*} [MeasurableSpace X] (lam : Measure X) [IsProbabilityMeasure lam] :
    lam.bind (Kernel.const X lam) = lam := by
  change lam.bind (fun _ => lam) = lam
  rw [Measure.bind_const, measure_univ, one_smul]

/-- `‖L₀‖ = 0` for the i.i.d. chain. -/
theorem norm_transferOp₀_const {X : Type*} [MeasurableSpace X] (lam : Measure X)
    [IsProbabilityMeasure lam] (hinv : lam.bind (Kernel.const X lam) = lam) :
    ‖transferOp₀ (Kernel.const X lam) lam hinv‖ = 0 := by
  have h := norm_kernelOp₀_pow hinv 1
  rw [pow_one, pow_one, kernelOp₀_const lam hinv] at h
  rw [← h]; exact ContinuousLinearMap.opNorm_zero

/-- **The planned form of (3)** (`papers/egf/programme/roadmap.toml`, T-egf-quant-mse (3)): `X₀ ∼ ν`,
the average over `X_{j+n₀}`, `j < n`, and the bias factor `β^{n₀+1}` with `β = ‖L₀‖`. The factor
belongs to the average over `X_{j+n₀}`, `1 ≤ j ≤ n`. -/
def MseBurnInPlanned : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (pi : Kernel X X) [IsMarkovKernel pi] (lam ν : Measure X)
    [IsProbabilityMeasure lam] [IsProbabilityMeasure ν] (hinv : lam.bind pi = lam), ν ≪ lam →
    MemLp (fun x => (ν.rnDeriv lam x).toReal) 2 lam → ‖transferOp₀ pi lam hinv‖ < 1 →
    ∀ (f : X → ℝ), Measurable f → ∀ G : ℝ, (∀ᵐ x ∂lam, |f x - ∫ y, f y ∂lam| ≤ G) →
    ∀ n₀ n : ℕ, 0 < n →
    ∫ ω, (pathAverage f n₀ n ω - ∫ y, f y ∂lam) ^ 2 ∂(chainPathLaw pi ν)
      ≤ (1 + ‖transferOp₀ pi lam hinv‖) / (n * (1 - ‖transferOp₀ pi lam hinv‖))
          * ∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam
        + (1 + ‖transferOp₀ pi lam hinv‖) * ‖transferOp₀ pi lam hinv‖ ^ (n₀ + 1) * G
            * Real.sqrt (∫ x, (f x - ∫ y, f y ∂lam) ^ 2 ∂lam)
            * Real.sqrt (∫ x, ((ν.rnDeriv lam x).toReal - 1) ^ 2 ∂lam)
          / (n ^ 2 * (1 - ‖transferOp₀ pi lam hinv‖) ^ 2)

/-- `λ = ¼ δ_true + ¾ δ_false`. -/
def quarterLaw : Measure Bool :=
  (1 / 4 : ℝ≥0) • Measure.dirac true + (3 / 4 : ℝ≥0) • Measure.dirac false

instance isProbabilityMeasure_quarterLaw : IsProbabilityMeasure quarterLaw := by
  refine ⟨?_⟩
  simp only [quarterLaw, Measure.add_apply, Measure.smul_apply, measure_univ, ENNReal.smul_def,
    smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add]
  norm_num

theorem integral_quarterLaw (u : Bool → ℝ) :
    ∫ x, u x ∂quarterLaw = 1 / 4 * u true + 3 / 4 * u false := by
  have hi : ∀ (c : ℝ≥0) (b : Bool), Integrable u (c • Measure.dirac b) := fun c b =>
    Integrable.of_finite
  rw [quarterLaw, integral_add_measure (hi _ _) (hi _ _), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

/-- **The planned form of (3) is false**: `𝒮 = {true, false}`, `λ = (¼, ¾)`, `π = λ` (so `L₀ = 0`),
`ν = δ_true`, `f = 1_true`, `n₀ = 0`, `n = 1`: the error is `(3/4)² = 9/16`, the planned bound
`3/16`. -/
theorem not_mseBurnInPlanned : ¬ MseBurnInPlanned := by
  intro H
  set f : Bool → ℝ := fun b => if b then 1 else 0 with hf
  have hν : (Measure.dirac true : Measure Bool) ≪ quarterLaw := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    have h1 : (1 / 4 : ℝ≥0) • (Measure.dirac true : Measure Bool) ≤ quarterLaw :=
      Measure.le_add_right le_rfl
    have h2 := le_antisymm ((h1 s).trans hs.le) zero_le
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at h2
    exact h2.resolve_left (by simp)
  have hinv := bind_const_self quarterLaw
  have h0 := norm_transferOp₀_const quarterLaw hinv
  have hm : ∫ y, f y ∂quarterLaw = 1 / 4 := by rw [integral_quarterLaw]; norm_num [hf]
  have h := H Bool (Kernel.const Bool quarterLaw) quarterLaw (Measure.dirac true) hinv hν
    MemLp.of_discrete (by rw [h0]; exact one_pos) f (measurable_of_finite _) 1
    (ae_of_all _ fun x => by rw [hm]; cases x <;> norm_num [hf, abs_le]) 0 1 one_pos
  rw [h0, hm] at h
  have hL : ∫ ω, (pathAverage f 0 1 ω - 1 / 4) ^ 2
      ∂(chainPathLaw (Kernel.const Bool quarterLaw) (Measure.dirac true)) = 9 / 16 := by
    have e : (fun ω : ℕ → Bool => (pathAverage f 0 1 ω - 1 / 4) ^ 2)
        = fun ω => (fun b => (f b - 1 / 4) ^ 2) (ω 0) := by
      funext ω; simp [pathAverage]
    rw [e, ← integral_map (φ := fun ω : ℕ → Bool => ω 0)
      (f := fun b => (f b - 1 / 4) ^ 2) (measurable_pi_apply 0).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable, chainPathLaw_map_zero, integral_dirac]
    norm_num [hf]
  rw [hL, integral_quarterLaw] at h
  norm_num [hf] at h

end Planned

/-! ## (4) The pseudo-spectral gap -/

section Pseudo

variable {X : Type*} [MeasurableSpace X] {pi : Kernel X X} [IsMarkovKernel pi] {lam : Measure X}

variable (pi lam) in
/-- **The pseudo-spectral gap** `γ_ps = sup_{k ≥ 1} (1 − ‖L₀ᵏ‖²)/k` (paulin2012concentration (3.3),
`γ_ps = max_{k ≥ 1} γ((P*)ᵏPᵏ)/k`). Paulin's `γ` of a self-adjoint operator is `1 − sup(spec ∖ {1})`,
`0` if `1` is not simple; for the positive operator `(P*)ᵏPᵏ` it is read here as
`1 − ‖(P₀*)ᵏP₀ᵏ‖`, the norm on `L²₀(λ)`, which is `1 − ‖L₀ᵏ‖²` (`norm_adjoint_mul_pow`). The passage
from the spectrum to the norm is standard and not formalized. -/
def pseudoSpectralGap [IsFiniteMeasure lam] (hinv : lam.bind pi = lam) : ℝ :=
  ⨆ k : ℕ, (1 - ‖transferOp₀ pi lam hinv ^ (k + 1)‖ ^ 2) / ((k : ℝ) + 1)

/-- `‖(P₀*)ᵏ P₀ᵏ‖ = ‖L₀ᵏ‖²`: the norm on `L²₀(λ)` of Paulin's multiplicative reversibilization. -/
theorem norm_adjoint_mul_pow [IsFiniteMeasure lam] (hinv : lam.bind pi = lam) (k : ℕ) :
    ‖(ContinuousLinearMap.adjoint (kernelOp₀ pi lam hinv ^ k)).comp (kernelOp₀ pi lam hinv ^ k)‖
      = ‖transferOp₀ pi lam hinv ^ k‖ ^ 2 := by
  rw [ContinuousLinearMap.norm_adjoint_comp_self, norm_kernelOp₀_pow, sq]

theorem norm_transferOp₀_pow_le_one [IsFiniteMeasure lam] (hinv : lam.bind pi = lam) (k : ℕ) :
    ‖transferOp₀ pi lam hinv ^ k‖ ≤ 1 :=
  (norm_opPow_le _ k).trans (pow_le_one₀ (by positivity) (norm_transferOp₀_le_one hinv))

theorem bddAbove_pseudo [IsFiniteMeasure lam] (hinv : lam.bind pi = lam) : BddAbove
    (Set.range fun k : ℕ => (1 - ‖transferOp₀ pi lam hinv ^ (k + 1)‖ ^ 2) / ((k : ℝ) + 1)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have := sq_nonneg ‖transferOp₀ pi lam hinv ^ (k + 1)‖
  beta_reduce
  rw [div_le_one (by linarith)]
  linarith

/-- **(4) `γ_ps ≥ (1 − c²)/N₀` under `PowContraction N₀ c`.** -/
theorem le_pseudoSpectralGap_of_powContraction [IsFiniteMeasure lam] (hinv : lam.bind pi = lam)
    {N₀ : ℕ} (hN₀ : 0 < N₀) {c : ℝ} (hc : PowContraction (transferOp₀ pi lam hinv) N₀ c) :
    (1 - c ^ 2) / N₀ ≤ pseudoSpectralGap pi lam hinv := by
  obtain ⟨k, rfl⟩ : ∃ k, N₀ = k + 1 := ⟨N₀ - 1, by omega⟩
  refine le_trans ?_ (le_ciSup (bddAbove_pseudo hinv) k)
  have h : ‖transferOp₀ pi lam hinv ^ (k + 1)‖ ≤ c := hc
  have h2 : ‖transferOp₀ pi lam hinv ^ (k + 1)‖ ^ 2 ≤ c ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  push_cast
  gcongr

/-- **(4) Paulin's variance bound for non-reversible chains** (paulin2012concentration, Thm 3.7
(3.18)), proved: `γ_ps · 𝔼_λ (∑_{j<n} g(X_j))² ≤ 4 n ‖g‖₂²`. -/
theorem pseudoSpectralGap_mul_chain_variance_le [IsProbabilityMeasure lam]
    (hinv : lam.bind pi = lam) {g : X → ℝ} (hgm : Measurable g) (hg : MemLp g 2 lam)
    (hg0 : ∫ x, g x ∂lam = 0) (n : ℕ) :
    pseudoSpectralGap pi lam hinv
        * ∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2 ∂(chainPathLaw pi lam)
      ≤ 4 * n * ∫ x, g x ^ 2 ∂lam := by
  set V := ∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2 ∂(chainPathLaw pi lam) with hV
  have hV0 : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
  have hs : 0 ≤ ∫ x, g x ^ 2 ∂lam := integral_nonneg fun x => sq_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [pseudoSpectralGap, Real.iSup_mul_of_nonneg hV0]
  refine ciSup_le fun k => ?_
  set q := ‖transferOp₀ pi lam hinv ^ (k + 1)‖ with hq
  have hq0 : 0 ≤ q := by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rcases (norm_transferOp₀_pow_le_one hinv (k + 1)).lt_or_eq with h1 | h1
  · have h := chain_variance_le_of_powContraction hinv (Nat.succ_pos k) h1
      (show PowContraction (transferOp₀ pi lam hinv) (k + 1) q from le_rfl) hgm hg hg0 n
    rw [← hq] at h1
    have hb : 0 < 1 - q := by linarith
    push_cast at h
    have hc0 : 0 ≤ (1 - q ^ 2) / ((k : ℝ) + 1) := div_nonneg (by nlinarith) hk.le
    calc (1 - q ^ 2) / ((k : ℝ) + 1) * V
        ≤ (1 - q ^ 2) / ((k : ℝ) + 1) * (n * (∫ x, g x ^ 2 ∂lam) * (2 * ((k : ℝ) + 1) / (1 - q))) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) hc0
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hs)
      _ = 2 * (1 + q) * (n * ∫ x, g x ^ 2 ∂lam) := by field_simp; ring
      _ ≤ 4 * (n * ∫ x, g x ^ 2 ∂lam) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hn hs)
      _ = _ := by ring
  · rw [← hq] at h1
    rw [h1]
    simp only [one_pow, sub_self, zero_div, zero_mul]
    positivity

end Pseudo

/-! ## (5) Hoeffding's inequality for Markov chains: the cited Prop and its consequences -/

section Hoeffding

universe u

/-- **Fan–Jiang–Sun, Theorem 2.1 (2.1)** (fan2018hoeffding: arXiv 1802.00211v4, Thm 2.1; JMLR 22
(2021), no. 139, Thm 1), a **cited** statement, never an axiom: it is a hypothesis of every result
that uses it. "Let `{X_i}_{i≥1}` be a Markov chain with invariant measure `π` and absolute spectral
gap `1 − λ > 0` (see Definition 3.6). Then for any bounded functions `f_i : 𝒳 → [a_i, b_i]`, the sum
`∑ f_i(X_i)` is sub-Gaussian with variance proxy `α(λ)·∑(b_i − a_i)²/4`. That is, for any `t ∈ ℝ`,
`E_π[e^{t∑(f_i(X_i) − π(f_i))}] ≤ exp(t²/2 · α(λ) · ∑(b_i − a_i)²/4)`." Here `𝒳` is standard Borel
(§3), the chain is stationary (`E_π`), and `λ` is "the operator norm of `P` acting on `L²₀(π)`", `P`
the Markov operator, not the transfer (`kernelOp₀`; the norms agree, `norm_kernelOp₀_pow`). The
source's `X₁, …, X_n` are `X₀, …, X_{n−1}`. -/
def FanJiangSunHoeffding : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] (P : Kernel X X) [IsMarkovKernel P]
    (π₀ : Measure X) [IsProbabilityMeasure π₀] (hinv : π₀.bind P = π₀),
    ‖kernelOp₀ P π₀ hinv‖ < 1 →
    ∀ (n : ℕ) (a b : ℕ → ℝ) (f : ℕ → X → ℝ), (∀ i, Measurable (f i)) →
      (∀ i x, f i x ∈ Set.Icc (a i) (b i)) → ∀ t : ℝ,
      ∫ ω, Real.exp (t * ∑ i ∈ Finset.range n, (f i (ω i) - ∫ y, f i y ∂π₀)) ∂(chainPathLaw P π₀)
        ≤ Real.exp (t ^ 2 / 2 * (pathAlpha ‖kernelOp₀ P π₀ hinv‖
            * ∑ i ∈ Finset.range n, (b i - a i) ^ 2 / 4))

/-- **The cited statement holds, unconditionally, for the i.i.d. chain** `P(x, ·) = π₀`, where
`λ = 0`, `α(λ) = 1` and it is the classical Hoeffding lemma (the source's own remark after Thm 2.1):
a check of the constant and of the operator. No standard Borel hypothesis. -/
theorem fanJiangSun_iid {X : Type*} [MeasurableSpace X] (π₀ : Measure X) [IsProbabilityMeasure π₀]
    (hinv : π₀.bind (Kernel.const X π₀) = π₀) (n : ℕ) (a b : ℕ → ℝ) (f : ℕ → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (t : ℝ) :
    ‖kernelOp₀ (Kernel.const X π₀) π₀ hinv‖ = 0 ∧
    ∫ ω, Real.exp (t * ∑ i ∈ Finset.range n, (f i (ω i) - ∫ y, f i y ∂π₀))
        ∂(chainPathLaw (Kernel.const X π₀) π₀)
      ≤ Real.exp (t ^ 2 / 2 * (pathAlpha ‖kernelOp₀ (Kernel.const X π₀) π₀ hinv‖
          * ∑ i ∈ Finset.range n, (b i - a i) ^ 2 / 4)) := by
  have hz : ‖kernelOp₀ (Kernel.const X π₀) π₀ hinv‖ = 0 := by
    rw [kernelOp₀_const]; exact ContinuousLinearMap.opNorm_zero
  refine ⟨hz, ?_⟩
  have hα : pathAlpha 0 = 1 := by norm_num [pathAlpha]
  rw [hz, hα, one_mul]
  set h : ℕ → X → ℝ := fun i x => Real.exp (t * (f i x - ∫ y, f i y ∂π₀)) with hh
  have hhm : ∀ i, Measurable (h i) := fun i =>
    (((hf i).sub_const _).const_mul t).exp
  have hone : ∀ i, ∫ x, h i x ∂π₀ ≤ Real.exp (t ^ 2 / 2 * ((b i - a i) ^ 2 / 4)) := fun i => by
    have := (hasSubgaussianMGF_of_mem_Icc (μ := π₀) (hf i).aemeasurable
      (ae_of_all _ (hab i))).mgf_le t
    refine this.trans (le_of_eq ?_)
    congr 1
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs]; ring
  have hsplit : ∀ n, (fun ω : ℕ → X => Real.exp (t * ∑ i ∈ Finset.range (n + 1),
      (f i (ω i) - ∫ y, f i y ∂π₀)))
      = fun ω => Real.exp (t * ∑ i ∈ Finset.range n, (f i (ω i) - ∫ y, f i y ∂π₀)) * h n (ω n) :=
    fun n => by
      funext ω; rw [Finset.sum_range_succ, mul_add, Real.exp_add]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hsplit]
    rcases n with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, one_mul, zero_add,
        Finset.sum_range_one]
      rw [← integral_map (φ := fun ω : ℕ → X => ω 0) (measurable_pi_apply 0).aemeasurable
        (hhm 0).aestronglyMeasurable, chainPathLaw_map_zero]
      exact hone 0
    · set G : (Π _ : Finset.Iic m, X) → ℝ := fun p => Real.exp (t * ∑ i : Fin (m + 1),
        (f i (p ⟨i, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩) - ∫ y, f i y ∂π₀)) with hG
      have hGm : Measurable G := by
        refine Measurable.exp (Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ => ?_) t)
        exact ((hf i).comp (measurable_pi_apply _)).sub_const _
      have hGe : ∀ ω : ℕ → X, G (Preorder.frestrictLe (π := fun _ : ℕ => X) m ω)
          = Real.exp (t * ∑ i ∈ Finset.range (m + 1), (f i (ω i) - ∫ y, f i y ∂π₀)) := fun ω => by
        rw [Finset.sum_range]; rfl
      have hint : Integrable (fun ω : ℕ → X => G (Preorder.frestrictLe (π := fun _ : ℕ => X) m ω)
          * h (m + 1) (ω (m + 1))) (chainPathLaw (Kernel.const X π₀) π₀) := by
        have e : (fun ω : ℕ → X => G (Preorder.frestrictLe (π := fun _ : ℕ => X) m ω)
            * h (m + 1) (ω (m + 1))) = fun ω => Real.exp (t * ∑ i ∈ Finset.range (m + 1 + 1),
              (f i (ω i) - ∫ y, f i y ∂π₀)) := by
          rw [hsplit]; funext ω; rw [hGe]
        rw [e]
        exact integrable_exp_chain_sum _ _ hf hab _ t
      have hstep := integral_chain_past_mul_next (Kernel.const X π₀) π₀ m hGm (hhm (m + 1)) hint
      simp only [hGe] at hstep
      rw [hstep]
      have hk : ∀ x, kernelIntegral (Kernel.const X π₀) (h (m + 1)) x = ∫ y, h (m + 1) y ∂π₀ :=
        fun x => by simp [kernelIntegral]
      simp only [hk]
      rw [integral_mul_const, Finset.sum_range_succ _ (m + 1), mul_add, Real.exp_add]
      exact mul_le_mul ih (hone _) (integral_nonneg fun x => (Real.exp_pos _).le)
        (Real.exp_pos _).le

variable {X : Type*} [MeasurableSpace X] {P : Kernel X X} [IsMarkovKernel P]

/-- **`ν ≤ Mπ₀` gives `P_ν ≤ M P_{π₀}` on paths**: the change of measure at `X₀`. -/
theorem chainPathLaw_le_smul (P : Kernel X X) [IsMarkovKernel P] {ν π₀ : Measure X} {M : ℝ≥0∞}
    (h : ν ≤ M • π₀) : chainPathLaw P ν ≤ M • chainPathLaw P π₀ := by
  unfold chainPathLaw Kernel.trajMeasure
  rw [← Measure.bind_smul, ← Measure.map_smul]
  have h1 := Measure.map_mono h
    (MeasurableEquiv.measurable (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => X)).symm)
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact lintegral_mono' h1 le_rfl

/-- **From the cited Prop: Mathlib's `HasSubgaussianMGF`** under a norm gap `‖L₀‖ ≤ β < 1` of the
transfer, with proxy `α(β)∑(b_i − a_i)²/4`. -/
theorem FanJiangSunHoeffding.hasSubgaussianMGF {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {P : Kernel X X} [IsMarkovKernel P] (hFJS : FanJiangSunHoeffding.{u})
    {π₀ : Measure X} [IsProbabilityMeasure π₀] (hinv : π₀.bind P = π₀) {β : ℝ} (hβ1 : β < 1)
    (hβ : NormGap (transferOp₀ P π₀ hinv) β) (n : ℕ) {a b : ℕ → ℝ} {f : ℕ → X → ℝ}
    (hf : ∀ i, Measurable (f i)) (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) :
    HasSubgaussianMGF (fun ω : ℕ → X => ∑ i ∈ Finset.range n, (f i (ω i) - ∫ y, f i y ∂π₀))
      (pathAlpha β * ∑ i ∈ Finset.range n, (b i - a i) ^ 2 / 4).toNNReal (chainPathLaw P π₀) := by
  have hn : ‖kernelOp₀ P π₀ hinv‖ ≤ β := by
    have h := norm_kernelOp₀_pow hinv 1
    rw [pow_one, pow_one] at h
    rw [h]; exact hβ
  have hβ0 : 0 ≤ β := le_trans (by positivity) (show ‖transferOp₀ P π₀ hinv‖ ≤ β from hβ)
  have hS : 0 ≤ ∑ i ∈ Finset.range n, (b i - a i) ^ 2 / 4 :=
    Finset.sum_nonneg fun i _ => by positivity
  refine ⟨fun t => integrable_exp_chain_sum _ _ hf hab n t, fun t => ?_⟩
  refine (hFJS X P π₀ hinv (hn.trans_lt hβ1) n a b f hf hab t).trans (Real.exp_le_exp.2 ?_)
  rw [Real.coe_toNNReal _ (mul_nonneg (pathAlpha_nonneg hβ0 hβ1) hS)]
  have h1 := mul_le_mul_of_nonneg_right (pathAlpha_mono hβ1 hn) hS
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ t ^ 2 / 2 by positivity)
  linarith

/-- **(5) Hoeffding from a bounded density** (Fan–Jiang–Sun, Thm 2.3 at `p = ∞`, `q = 1`; here
derived from the stationary Thm 2.1 by a change of measure): under the cited `FanJiangSunHoeffding`,
for `ν ≤ Mπ₀` and `‖L₀‖ ≤ β < 1`,
`P_ν(|∑(f_i(X_i) − π₀f_i)| ≥ ε) ≤ 2M exp(−2ε²/(α(β)∑(b_i − a_i)²))`. -/
theorem FanJiangSunHoeffding.tail_of_le_smul {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {P : Kernel X X} [IsMarkovKernel P] (hFJS : FanJiangSunHoeffding.{u})
    {π₀ ν : Measure X} [IsProbabilityMeasure π₀] {M : ℝ≥0} (hM : ν ≤ (M : ℝ≥0∞) • π₀)
    (hinv : π₀.bind P = π₀) {β : ℝ} (hβ1 : β < 1)
    (hβ : NormGap (transferOp₀ P π₀ hinv) β) (n : ℕ) {a b : ℕ → ℝ} {f : ℕ → X → ℝ}
    (hf : ∀ i, Measurable (f i)) (hab : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) {ε : ℝ} (hε : 0 ≤ ε) :
    (chainPathLaw P ν).real
        {ω | ε ≤ |∑ i ∈ Finset.range n, (f i (ω i) - ∫ y, f i y ∂π₀)|}
      ≤ 2 * M * Real.exp (-(2 * ε ^ 2)
          / (pathAlpha β * ∑ i ∈ Finset.range n, (b i - a i) ^ 2)) := by
  have hβ0 : 0 ≤ β := le_trans (by positivity) (show ‖transferOp₀ P π₀ hinv‖ ≤ β from hβ)
  have hsub := hFJS.hasSubgaussianMGF hinv hβ1 hβ n hf hab
  have hS : 0 ≤ ∑ i ∈ Finset.range n, (b i - a i) ^ 2 / 4 :=
    Finset.sum_nonneg fun i _ => by positivity
  set Y : (ℕ → X) → ℝ := fun ω => ∑ i ∈ Finset.range n, (f i (ω i) - ∫ y, f i y ∂π₀) with hY
  have e : -ε ^ 2 / (2 * (((pathAlpha β * ∑ i ∈ Finset.range n, (b i - a i) ^ 2 / 4).toNNReal
        : ℝ≥0) : ℝ))
      = -(2 * ε ^ 2) / (pathAlpha β * ∑ i ∈ Finset.range n, (b i - a i) ^ 2) := by
    rw [Real.coe_toNNReal _ (mul_nonneg (pathAlpha_nonneg hβ0 hβ1) hS), ← Finset.sum_div]
    rw [show 2 * (pathAlpha β * ((∑ i ∈ Finset.range n, (b i - a i) ^ 2) / 4))
      = (pathAlpha β * ∑ i ∈ Finset.range n, (b i - a i) ^ 2) / 2 by ring, div_div_eq_mul_div]
    congr 1; ring
  have h1 := hsub.measure_ge_le hε
  have h2 := hsub.neg.measure_ge_le hε
  rw [e] at h1 h2
  have hπ : (chainPathLaw P π₀).real {ω | ε ≤ |Y ω|} ≤ 2 * Real.exp (-(2 * ε ^ 2)
      / (pathAlpha β * ∑ i ∈ Finset.range n, (b i - a i) ^ 2)) := by
    have hset : {ω | ε ≤ |Y ω|} = {ω | ε ≤ Y ω} ∪ {ω | ε ≤ (-Y) ω} := by
      ext ω; simp [le_abs]
    rw [hset]
    refine (measureReal_union_le _ _).trans ?_
    linarith
  have hle := chainPathLaw_le_smul P hM
  have h3 : (chainPathLaw P ν).real {ω | ε ≤ |Y ω|}
      ≤ M * (chainPathLaw P π₀).real {ω | ε ≤ |Y ω|} := by
    have h4 := hle {ω | ε ≤ |Y ω|}
    rw [Measure.smul_apply, smul_eq_mul] at h4
    have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) h4
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h5
  refine h3.trans ((mul_le_mul_of_nonneg_left hπ M.coe_nonneg).trans (le_of_eq ?_))
  ring

/-- **(5) For one `f : 𝒳 → [a, b]`, on the path average**:
`P_ν(|n⁻¹∑_{i<n} f(X_i) − π₀f| ≥ ε) ≤ 2M exp(−2nε²/(α(β)(b − a)²))`. -/
theorem FanJiangSunHoeffding.pathAverage_tail {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {P : Kernel X X} [IsMarkovKernel P] (hFJS : FanJiangSunHoeffding.{u})
    {π₀ ν : Measure X} [IsProbabilityMeasure π₀] {M : ℝ≥0} (hM : ν ≤ (M : ℝ≥0∞) • π₀)
    (hinv : π₀.bind P = π₀) {β : ℝ} (hβ1 : β < 1)
    (hβ : NormGap (transferOp₀ P π₀ hinv) β) {n : ℕ} (hn : 0 < n) {a b : ℝ} {f : X → ℝ}
    (hf : Measurable f) (hab : ∀ x, f x ∈ Set.Icc a b) {ε : ℝ} (hε : 0 ≤ ε) :
    (chainPathLaw P ν).real {ω | ε ≤ |pathAverage f 0 n ω - ∫ y, f y ∂π₀|}
      ≤ 2 * M * Real.exp (-(2 * n * ε ^ 2) / (pathAlpha β * (b - a) ^ 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := hFJS.tail_of_le_smul hM hinv hβ1 hβ n (a := fun _ => a) (b := fun _ => b)
    (f := fun _ => f) (fun _ => hf) (fun _ => hab) (ε := n * ε) (by positivity)
  have hset : {ω : ℕ → X | ε ≤ |pathAverage f 0 n ω - ∫ y, f y ∂π₀|}
      = {ω | n * ε ≤ |∑ i ∈ Finset.range n, (f (ω i) - ∫ y, f y ∂π₀)|} := by
    ext ω
    simp only [Set.mem_setOf_eq, pathAverage_sub hn, zero_add]
    rw [abs_mul, abs_of_pos (inv_pos.2 hn'), inv_mul_eq_div, le_div_iff₀ hn', mul_comm]
  rw [hset]
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 2
  rw [show -(2 * ((n : ℝ) * ε) ^ 2) = n * -(2 * n * ε ^ 2) by ring,
    show pathAlpha β * ((n : ℝ) * (b - a) ^ 2) = n * (pathAlpha β * (b - a) ^ 2) by ring]
  exact mul_div_mul_left _ _ hn'.ne'

/-- **(5) The sample size**: `n ≥ (α(β)/2)(b − a)² log(2M/δ)/ε²` gives a deviation `≥ ε` with
probability `≤ δ`, from `ν ≤ Mπ₀`, under the cited `FanJiangSunHoeffding`. -/
theorem FanJiangSunHoeffding.sample_size {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {P : Kernel X X} [IsMarkovKernel P] (hFJS : FanJiangSunHoeffding.{u})
    {π₀ ν : Measure X} [IsProbabilityMeasure π₀] [IsProbabilityMeasure ν] {M : ℝ≥0}
    (hM : ν ≤ (M : ℝ≥0∞) • π₀) (hinv : π₀.bind P = π₀) {β : ℝ} (hβ1 : β < 1)
    (hβ : NormGap (transferOp₀ P π₀ hinv) β) {n : ℕ} (hn : 0 < n) {a b : ℝ} (hlt : a < b)
    {f : X → ℝ} (hf : Measurable f) (hab : ∀ x, f x ∈ Set.Icc a b) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hN : pathAlpha β / 2 * (b - a) ^ 2 * Real.log (2 * M / δ) / ε ^ 2 ≤ n) :
    (chainPathLaw P ν).real {ω | ε ≤ |pathAverage f 0 n ω - ∫ y, f y ∂π₀|} ≤ δ := by
  have hβ0 : 0 ≤ β := le_trans (by positivity) (show ‖transferOp₀ P π₀ hinv‖ ≤ β from hβ)
  have hα : 0 < pathAlpha β := div_pos (by linarith) (by linarith)
  have hM0 : (0 : ℝ) < M := by
    rcases eq_or_ne M 0 with rfl | h
    · have := hM Set.univ
      simp at this
    · exact_mod_cast pos_iff_ne_zero.2 h
  have hba : 0 < (b - a) ^ 2 := by have : 0 < b - a := by linarith
                                   positivity
  refine (hFJS.pathAverage_tail hM hinv hβ1 hβ hn hf hab hε.le).trans ?_
  rw [div_le_iff₀ (by positivity)] at hN
  have h1 : Real.log (2 * M / δ) ≤ 2 * n * ε ^ 2 / (pathAlpha β * (b - a) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : Real.exp (-(2 * n * ε ^ 2) / (pathAlpha β * (b - a) ^ 2)) ≤ δ / (2 * M) := by
    rw [neg_div, ← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,
      show δ / (2 * (M : ℝ)) = (2 * M / δ)⁻¹ by rw [inv_div], Real.log_inv]
    linarith
  calc 2 * M * Real.exp (-(2 * n * ε ^ 2) / (pathAlpha β * (b - a) ^ 2))
      ≤ 2 * M * (δ / (2 * M)) := by gcongr
    _ = δ := by field_simp

end Hoeffding

/-! ## `𝕋²`: EGF's minimal four moves, uniform weights, every translation -/

section Torus

/-- **`‖L₀‖ ≤ 2617/2640 = 1 − 23/2640` on `𝕋²`** (from `minimalMoves_mixingCoeff_le`, no cited
Prop). -/
theorem minimalMoves_normGap_transferOp₀ (b : Fin 4 → UnitAddTorus (Fin 2)) :
    NormGap (transferOp₀ (torusUniformKernel minimalMoves b) volume
      (bind_torusUniformKernel isUnit_det_minimalMoves b)) (2617 / 2640) := by
  have h1 := minimalMoves_mixingCoeff_le b 1
  rw [mixingCoeff_eq_norm_transferOp₀_pow (bind_torusUniformKernel isUnit_det_minimalMoves b) 1]
    at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff
    (show (0 : ℝ) ≤ 1 * ((2617 / 2640 : ℝ) ^ 2) ^ 1 by norm_num)).1 h1
  rw [one_mul, pow_one, pow_one] at h2
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h2

/-- `α(2617/2640) = 5257/23 ≈ 228.57`, which is `2·2640/23 − 1`. -/
theorem pathAlpha_minimalMoves :
    pathAlpha (2617 / 2640) = 5257 / 23 ∧ (2 * (2640 / 23) - 1 : ℝ) = 5257 / 23 := by
  constructor <;> norm_num [pathAlpha]

/-- **(2) on `𝕋²`**: `𝔼 (∑_{j<n} g(X_j))² ≤ (5257/23) n ‖g‖₂²` in stationarity. -/
theorem minimalMoves_chain_variance_le (b : Fin 4 → UnitAddTorus (Fin 2))
    {g : UnitAddTorus (Fin 2) → ℝ} (hgm : Measurable g) (hg : MemLp g 2 volume)
    (hg0 : ∫ x, g x = 0) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, g (ω j)) ^ 2
        ∂(chainPathLaw (torusUniformKernel minimalMoves b) volume)
      ≤ 5257 / 23 * n * ∫ x, g x ^ 2 := by
  have h := chain_variance_le_of_normGap (bind_torusUniformKernel isUnit_det_minimalMoves b)
    (by norm_num) (minimalMoves_normGap_transferOp₀ b) hgm hg hg0 n
  rw [pathAlpha_minimalMoves.1] at h
  linarith

/-- **(3) on `𝕋²`**: from `ν ≤ M vol`, for `|f| ≤ F`, the mean square error after a burn-in `n₀` is
`≤ (5257/23) F²/n + 2 (13878480/529) F² √(M − 1) (2617/2640)^{n₀}/n²`
(`13878480/529 = (1 + c)/(1 − c)² ≈ 26235.3`). -/
theorem minimalMoves_mse_burnIn_le (b : Fin 4 → UnitAddTorus (Fin 2))
    (ν : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure ν] {M : ℝ≥0}
    (hM : ν ≤ (M : ℝ≥0∞) • volume) {f : UnitAddTorus (Fin 2) → ℝ} (hf : Measurable f) {F : ℝ}
    (hF : ∀ x, |f x| ≤ F) (n₀ : ℕ) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (pathAverage f n₀ n ω - ∫ y, f y) ^ 2
        ∂(chainPathLaw (torusUniformKernel minimalMoves b) ν)
      ≤ 5257 / 23 * F ^ 2 / n
        + 2 * (13878480 / 529) * F ^ 2 * Real.sqrt (M - 1) * (2617 / 2640) ^ n₀ / n ^ 2 := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hν : ν ≪ volume :=
    (Measure.absolutelyContinuous_of_le hM).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  obtain ⟨hL2, hd⟩ := sqrt_integral_rnDeriv_sub_one_sq_le hM
  obtain ⟨hG, hV⟩ := centered_bounds (lam := volume) hf (ae_of_all _ hF)
  have h := mse_burnIn_le (bind_torusUniformKernel isUnit_det_minimalMoves b) hν hL2
    (by norm_num) (minimalMoves_normGap_transferOp₀ b) hf hG n₀ hn
  have hs : Real.sqrt (∫ x, (f x - ∫ y, f y) ^ 2) ≤ F :=
    (Real.sqrt_le_sqrt hV).trans (Real.sqrt_sq hF0).le
  set s := Real.sqrt (∫ x, (f x - ∫ y, f y) ^ 2)
  set d := Real.sqrt (∫ x, ((ν.rnDeriv volume x).toReal - 1) ^ 2)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine h.trans (add_le_add ?_ ?_)
  · calc (1 + 2617 / 2640 : ℝ) / (n * (1 - 2617 / 2640)) * ∫ x, (f x - ∫ y, f y) ^ 2
        = 5257 / 23 / n * ∫ x, (f x - ∫ y, f y) ^ 2 := by
          congr 1; field_simp; norm_num
      _ ≤ 5257 / 23 / n * F ^ 2 := by gcongr
      _ = _ := by ring
  · calc (1 + 2617 / 2640 : ℝ) * (2617 / 2640) ^ n₀ * (2 * F) * s * d
          / (n ^ 2 * (1 - 2617 / 2640) ^ 2)
        ≤ (1 + 2617 / 2640 : ℝ) * (2617 / 2640) ^ n₀ * (2 * F) * F * Real.sqrt (M - 1)
          / (n ^ 2 * (1 - 2617 / 2640) ^ 2) := by
          have : (0 : ℝ) < 1 - 2617 / 2640 := by norm_num
          gcongr
      _ = _ := by field_simp; ring

/-- **(3) on `𝕋²`, explicit numbers**: from any law of density `≤ 2`, for any measurable
`|f| ≤ 1`, after `n₀ ≥ 476` steps of burn-in and for `n ≥ 820`, the mean square error is
`≤ 229.6/n`, and the deviation is `≥ ε` with probability `≤ 229.6/(nε²)`. No cited Prop. -/
theorem minimalMoves_mse_two (b : Fin 4 → UnitAddTorus (Fin 2))
    (ν : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure ν]
    (hM : ν ≤ (2 : ℝ≥0∞) • volume) {f : UnitAddTorus (Fin 2) → ℝ} (hf : Measurable f)
    (hF : ∀ x, |f x| ≤ 1) {n₀ n : ℕ} (hn₀ : 476 ≤ n₀) (hn : 820 ≤ n) :
    ∫ ω, (pathAverage f n₀ n ω - ∫ y, f y) ^ 2
        ∂(chainPathLaw (torusUniformKernel minimalMoves b) ν) ≤ 229.6 / (n : ℝ) ∧
    ∀ ε : ℝ, 0 < ε → (chainPathLaw (torusUniformKernel minimalMoves b) ν).real
        {ω | ε ≤ |pathAverage f n₀ n ω - ∫ y, f y|} ≤ 229.6 / ((n : ℝ) * ε ^ 2) := by
  have hM' : ν ≤ ((2 : ℝ≥0) : ℝ≥0∞) • volume := by simpa using hM
  have hn' : (820 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h := minimalMoves_mse_burnIn_le b ν hM' hf hF n₀ (show 0 < n by omega)
  have hc1 : (2617 / 2640 : ℝ) ^ 119 ≤ 3534 / 10000 := by norm_num
  have hc : (2617 / 2640 : ℝ) ^ n₀ ≤ 1 / 64 :=
    calc (2617 / 2640 : ℝ) ^ n₀ ≤ (2617 / 2640) ^ (119 * 4) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn₀
      _ = ((2617 / 2640) ^ 119) ^ 4 := pow_mul _ _ _
      _ ≤ (3534 / 10000) ^ 4 := pow_le_pow_left₀ (by positivity) hc1 4
      _ ≤ 1 / 64 := by norm_num
  have hsq : Real.sqrt (((2 : ℝ≥0) : ℝ) - 1) = 1 := by norm_num
  rw [hsq] at h
  have hmse : ∫ ω, (pathAverage f n₀ n ω - ∫ y, f y) ^ 2
      ∂(chainPathLaw (torusUniformKernel minimalMoves b) ν) ≤ 229.6 / (n : ℝ) := by
    refine h.trans ?_
    have h1 : 2 * (13878480 / 529) * (1 : ℝ) ^ 2 * 1 * (2617 / 2640) ^ n₀ / (n : ℝ) ^ 2
        ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn0]
      have h2 : 2 * (13878480 / 529) * (1 : ℝ) ^ 2 * 1 * (2617 / 2640) ^ n₀ ≤ n := by linarith
      calc _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_right h2 hn0.le
        _ = _ := by ring
    calc _ ≤ 5257 / 23 * (1 : ℝ) ^ 2 / (n : ℝ) + 1 / (n : ℝ) := by linarith
      _ = (5257 / 23 + 1) / (n : ℝ) := by ring
      _ ≤ 229.6 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn0.le
  refine ⟨hmse, fun ε hε => ?_⟩
  have hν : ν ≪ volume :=
    (Measure.absolutelyContinuous_of_le hM).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  refine (measureReal_abs_ge_le_of_sq (integrable_sq_pathAverage_sub
    (bind_torusUniformKernel isUnit_det_minimalMoves b) hν hf
    (centered_bounds (lam := volume) hf (ae_of_all _ hF)).1 n₀ (show 0 < n by omega)) hε).trans ?_
  calc _ ≤ 229.6 / (n : ℝ) / ε ^ 2 := by gcongr
    _ = _ := by rw [div_div]

/-- **(4) on `𝕋²`**: `γ_ps ≥ 23·5257/2640² ≈ 0.01735`, so `1/γ_ps ≤ 2640²/(23·5257) ≈ 57.64`. -/
theorem minimalMoves_pseudoSpectralGap (b : Fin 4 → UnitAddTorus (Fin 2)) :
    (23 * 5257 / 2640 ^ 2 : ℝ) ≤ pseudoSpectralGap (torusUniformKernel minimalMoves b) volume
        (bind_torusUniformKernel isUnit_det_minimalMoves b) ∧
    1 / pseudoSpectralGap (torusUniformKernel minimalMoves b) volume
        (bind_torusUniformKernel isUnit_det_minimalMoves b) ≤ 2640 ^ 2 / (23 * 5257) ∧
    (2640 ^ 2 / (23 * 5257) : ℝ) < 57.643 := by
  have h := le_pseudoSpectralGap_of_powContraction
    (bind_torusUniformKernel isUnit_det_minimalMoves b) one_pos (c := 2617 / 2640)
    (by rw [PowContraction, pow_one]; exact minimalMoves_normGap_transferOp₀ b)
  have h1 : (23 * 5257 / 2640 ^ 2 : ℝ) ≤ pseudoSpectralGap (torusUniformKernel minimalMoves b)
      volume (bind_torusUniformKernel isUnit_det_minimalMoves b) :=
    le_trans (le_of_eq (by norm_num)) h
  refine ⟨h1, ?_, by norm_num⟩
  have h2 := one_div_le_one_div_of_le (by norm_num) h1
  exact h2.trans (le_of_eq (by norm_num))

/-- **(5) on `𝕋²`**, under the cited `FanJiangSunHoeffding`: from `ν ≤ M vol`, for `f` measurable
into `[a, b]`, `n ≥ (5257/46)(b − a)² log(2M/δ)/ε²` (`5257/46 ≈ 114.28`) gives
`P_ν(|n⁻¹∑_{i<n} f(X_i) − ∫f| ≥ ε) ≤ δ`; no burn-in. -/
theorem minimalMoves_sample_size (hFJS : FanJiangSunHoeffding.{0})
    (t : Fin 4 → UnitAddTorus (Fin 2)) (ν : Measure (UnitAddTorus (Fin 2)))
    [IsProbabilityMeasure ν] {M : ℝ≥0} (hM : ν ≤ (M : ℝ≥0∞) • volume) {n : ℕ} (hn : 0 < n)
    {a b : ℝ} (hlt : a < b) {f : UnitAddTorus (Fin 2) → ℝ} (hf : Measurable f)
    (hab : ∀ x, f x ∈ Set.Icc a b) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hN : 5257 / 46 * (b - a) ^ 2 * Real.log (2 * M / δ) / ε ^ 2 ≤ n) :
    (chainPathLaw (torusUniformKernel minimalMoves t) ν).real
        {ω | ε ≤ |pathAverage f 0 n ω - ∫ y, f y|} ≤ δ := by
  refine hFJS.sample_size hM (bind_torusUniformKernel isUnit_det_minimalMoves t)
    (β := 2617 / 2640) (by norm_num) (minimalMoves_normGap_transferOp₀ t) hn hlt hf hab hε hδ ?_
  rw [pathAlpha_minimalMoves.1, show (5257 / 23 / 2 : ℝ) = 5257 / 46 by norm_num]
  exact hN

/-- The half torus `{x | ‖x₀‖ ≤ 1/4}`. -/
def halfTorus : Set (UnitAddTorus (Fin 2)) :=
  {x | x 0 ∈ Metric.closedBall (0 : UnitAddCircle) (1 / 4)}

theorem measurableSet_halfTorus : MeasurableSet halfTorus :=
  (measurable_pi_apply 0) Metric.isClosed_closedBall.measurableSet

theorem volume_halfTorus : volume halfTorus = 1 / 2 := by
  have h : MeasurePreserving (Function.eval 0) (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure UnitAddCircle) :=
    measurePreserving_eval (fun _ : Fin 2 => (volume : Measure UnitAddCircle)) 0
  have e : halfTorus = Function.eval 0 ⁻¹' Metric.closedBall (0 : UnitAddCircle) (1 / 4) := rfl
  rw [e, h.measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    AddCircle.volume_closedBall, show min (1 : ℝ) (2 * (1 / 4)) = 2⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos two_pos]
  simp

/-- **A concrete instance** of `minimalMoves_mse_two`: the chain of the four moves `{S^{±1}, T^{±1}}`
started from the uniform law on the half torus `H` (`ν = 2 vol|_H`, not the stationary law), and
`f = 1_H`: after 476 steps of burn-in the frequency of `H` along `n ≥ 820` steps has mean square
error `≤ 229.6/n` about `vol(H) = 1/2`. -/
theorem minimalMoves_mse_halfTorus (b : Fin 4 → UnitAddTorus (Fin 2)) {n : ℕ} (hn : 820 ≤ n) :
    ∫ ω, (pathAverage (halfTorus.indicator (1 : UnitAddTorus (Fin 2) → ℝ)) 476 n ω - 1 / 2) ^ 2
        ∂(chainPathLaw (torusUniformKernel minimalMoves b)
          ((2 : ℝ≥0∞) • volume.restrict halfTorus)) ≤ 229.6 / (n : ℝ) := by
  haveI : IsProbabilityMeasure ((2 : ℝ≥0∞) • (volume : Measure (UnitAddTorus (Fin 2))).restrict
      halfTorus) := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, volume_halfTorus, smul_eq_mul, one_div]
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have hle : (2 : ℝ≥0∞) • (volume : Measure (UnitAddTorus (Fin 2))).restrict halfTorus
      ≤ (2 : ℝ≥0∞) • volume := by
    gcongr; exact Measure.restrict_le_self
  have h := (minimalMoves_mse_two b _ hle
    (f := halfTorus.indicator 1) (measurable_one.indicator measurableSet_halfTorus)
    (fun x => by by_cases hx : x ∈ halfTorus <;> simp [hx]) le_rfl hn).1
  have hm : ∫ y, halfTorus.indicator (1 : UnitAddTorus (Fin 2) → ℝ) y = 1 / 2 := by
    rw [integral_indicator_one measurableSet_halfTorus, measureReal_def, volume_halfTorus]
    norm_num
  rwa [hm] at h

end Torus

end

end EGF
