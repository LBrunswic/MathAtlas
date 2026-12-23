import EGF.Quant.Universality
import EGF.Quant.Stopping
import EGF.UniversalityErgodic
import EGF.SpectralGap.EstimatorTorus
import EGF.SpectralGap.GabberGalilTorus
import EGF.SpectralGap.R6Dense
import EGF.SpectralGap.CitedBourgainGamburdNorm
import EGF.SpectralGap.EstimatorSphere

/-!
# Quantitative universality for the gapped families beyond the minimal moves: `𝕋²` with constants and worked numbers, `S²` conditional on a gap

`theo:universality_tori` — `main.tex:291` (not marked)
`theo:universality_sphere` — `main.tex:305` (not marked)

> Any affine toroidal family is a universal EGF family provided mild technical assumptions on the
> $(\Phi_i)_{i=1}^p$. (`main.tex:291`)

> An isometry spherical family is a universal EGF family, provided technical assumptions on the
> $(\Phi_i)_{i=1}^p$. (`main.tex:305`)

A quantitative strengthening for the new iteration (DEC-303, DEC-305 (2)): how long the sampler
runs, family by family. `φ = dF_init/dλ − dF_term/dλ`, `F_term ≤ Mλ`, `ε > 0`.

## What is proved

`IsQuantSampler F λ F_init F_term ε B`: `F_out ≪ λ`, `F_out(𝒮) ≤ B`, total defect `≤ ε`, `τ < ∞`
a.s., `𝔼τ ≤ B + 1 + ε/2`, `TV(s_τ, F_term) ≤ ε`, and the cost of stopping at any `t`.
`HasQuantRate π λ K`: for all such `F_init`, `F_term`, `M`, `ε`, a flow of policy `π` with
`B = M · K log⁺(‖φ‖₂/ε)`. `HasQuantRate.ceil`: hence the planned `B = M⌈K log(‖φ‖₂/ε)⌉`.

| | |
|---|---|
| `hasQuantRate_of_powContraction` | `‖L₀^{N₀}‖ ≤ c < 1` gives `K = N₀/(1 − c)`, no integer part lost: `exists_outflow_of_geometric` mixes two truncated outflows |
| (1) `abl…_hasQuantRate`, `ablation_quantitative_universality` | the gapped `𝕋²` families, every translation, at `K = N₀/(1 − c)` (table below) |
| (2) `minimalMoves_worked`, `ablation_worked` | the worked numbers, with truncation |
| (3) `burgerMoves_hasQuantRate_sqrt_three`, `ablSanov4_hasQuantRate` | Gabber–Galil's `√3/2` |
| (4) `sphereUniformKernel_hasQuantRate_of_normGap`, `r6_exists_hasQuantRate_of_norm`, `sphere_families_exist_hasQuantRate` | `S²`: a gap assumed, or a named `Prop` and no number |
| `not_hasQuantRate_of_invariant_set`, `ablT2Zero_not_hasQuantRate` | the predicate fails for a gapless family |

`𝕋²`, uniform weights, every translation; the last two columns at `F_init = λ`, `M = 10`,
`ε = 1/100` (`𝔼τ ≤ 10(T + 1) + 1 + 1/200`):

| family | `N₀`, `c` | `K` | `T + 1` | `𝔼τ ≤` (`+ 1/200`) |
|---|---|---|---|---|
| Sanov4 | 1, `√3/2` | `2(2 + √3) ≈ 7.46` | 40 | 401 |
| TU4 | 1, `1 − 51/2378` | `2378/51 ≈ 46.6` | 264 | 2641 |
| ST8 | 1, `1 − 51/4756` | `4756/51 ≈ 93.3` | 530 | 5301 |
| ST4 (minimal) | 1, `1 − 23/2640` | `2640/23 ≈ 114.8` | 652 | 6521 |
| `{(ST)^{±1}, T^{±1}}` | 1, `1 − 17/2378` | `2378/17 ≈ 139.9` | 796 | 7961 |
| ST16 | 1, `1 − 51/9512` | `9512/51 ≈ 186.5` | 1061 | 10611 |
| m12 (RL) | 1, `1 − 23/7920` | `7920/23 ≈ 344.3` | 1962 | 19621 |
| ST2 | 2, `√(1 − 51/38048)` | `2/(1 − √(1 − 51/38048)) ≈ 2983.2` | 17010 | 170101 |

`K = N₀/(1 − c)` in every row. ST2's is irrational; `ablST2_hasQuantRate_rat` gives the slightly
larger rational `152192/51 ≈ 2984.2`.

Tr4, Tr8, Tr16, T2, Cat2, Quarter4, T2-zero have no gap (`abl…_noGap`): no rate is claimed.

## Hypothesis checklist

| paper | here |
|---|---|
| `Φᵢ ∈ Aff(𝕋^d)`, "mild technical assumptions" | ⚠ strengthened: `d = 2` and the listed families; every translation |
| `Φᵢ ∈ SO(d + 1)`, "technical assumptions" | ⚠ strengthened: a norm gap or a contracting power, assumed; at R6 and the listed families of `S²`, `BourgainGamburdTheorem1` or `BourgainGamburdNorm`, assumed |
| trainable softmax head `αⁱ(s)` | ⚠ strengthened: constant weights `1/p` (the paper's family contains them) |
| `F_init, F_term ≪ λ` | ⚠ strengthened: `φ ∈ L²(λ)`, `F_term ≤ Mλ` |
| trainable scalar head `f*_out` (`:288`, `:302`), `f_out ∈ L²(λ)` | ⚠ changed (weaker conclusion): some finite `F_out ≪ λ`; no `L²(λ)` density claimed, nor membership in a model class |
| universal (ε-universal, C-18) | ⚠ changed: stronger in the explicit mass, defect and `𝔼τ`; weaker in the outflow (row above), so not the universality of a parameterized family |

## SCOPE (disclosed)

Neither label is marked: this is the quantitative form at listed families, not the printed
theorems, and it goes to no corrections entry. No `sorry`, no axiom beyond the usual three; nothing
ported from GFNBounds. **`𝕋²`**: no named `Prop`. The numbers are upper bounds from certified
contractions, not the samplers' true lengths. `𝔼τ` is bounded by `6521 + 1/200`, not `6521`:
the mass of `δF_init`, at most `ε/2`, adds to the length. `T + 1 = 652` is the least count the bound certifies
(`worked_count_minimalMoves`); the formula through `log(1/c) ≥ 1 − c` gives `655`
(`ceil_minimalMoves`); `t_max ≥ 652 100` suffices (planned: `≈ 6.53·10⁵`). Sharper since, on the
same data, in `EGF.Quant.SharpConstants`: ST4 `K = 94400/1807`, 296 terms, `𝔼τ ≤ 2961 + 1/200`
(and `𝔼τ ≤ 2229.51` by another outflow, `EGF.minimalMoves_worked_clipped`);
TU4 `K = 4(3 + 2√2)`, 131 terms, `𝔼τ ≤ 1311 + 1/200`. **`S²`**: every
statement carries a gap or a named `Prop` as a hypothesis; the `Prop`s give `∃ C` with no number;
the library proves no unconditional gap for any of these families. `λ = sphereProb n`, the uniform probability; the
gap is stated for `sphereVolume n`, as in the library (`powContraction_transferOp₀_smul`). R6's
hypothesis is a cited theorem, never an axiom. The Haar families are the exact rounded ones.
**Left out**: Kesten's constants (`EGF.SpectralGap.CitedKesten`, conditional); `𝕋^d`, `d ≥ 3`,
whose rates are `EGF.coverMoves_quant` and `EGF.elemSL_gaps` (`EGF.SpectralGap.TorusDim`, no cited
`Prop`); the V-gates' `√5/3` (cited `[S]`); learned weights.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-families` (`papers/egf/programme/roadmap.toml`); `references/egf-spectral-gap/`
SYNTHESIS Q9 (its worked example is graded `[D]`, proved here).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

variable {S : Type*} [MeasurableSpace S]

/-! ## The certificate: an ε-flow-matching outflow and its sampler -/

/-- **An ε-flow-matching flow and its sampler, with length budget `B`.** For the generative flow
`F = (π, F_out)`, run from `F_init` and stopped with the virtual terminal `F̂_term`
(`main.tex:317–328`):
(i) `F_out ≪ λ`; (ii) `F_out(𝒮) ≤ B`; (iii) `δF_init(𝒮) + δF_term(𝒮) ≤ ε`; (iv) `τ < ∞` almost
surely; (v) `𝔼τ ≤ B + 1 + ε/2`; (vi) `TV(s_τ, F_term) ≤ ε`; (vii), (viii) for every `t`,
`P(τ > t) ≤ (B + 1 + ε/2)/(t + 1)` and the sampler stopped at `min(τ, t)` is within
`ε + (B + 1 + ε/2)/(t + 1)` of `F_term`. -/
def IsQuantSampler (F : GenerativeFlow S) (lam Finit Fterm : Measure S) (ε B : ℝ≥0∞) : Prop :=
  F.outflow ≪ lam ∧
  F.outflow Set.univ ≤ B ∧
  initialError F.policy F.outflow Finit Fterm Set.univ
      + terminalError F.policy F.outflow Finit Fterm Set.univ ≤ ε ∧
  F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm) {ω | stopTime ω = ⊤} = 0 ∧
  ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm))
    ≤ B + 1 + ε / 2 ∧
  tvDist ((F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map sampledState) Fterm
    ≤ ε ∧
  ∀ t : ℕ,
    F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm) {ω | (t : ℕ∞) < stopTime ω}
      ≤ (B + 1 + ε / 2) / (t + 1) ∧
    tvDist ((F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map
        (truncatedSample t)) Fterm ≤ ε + (B + 1 + ε / 2) / (t + 1)

/-- **`π` has an ε-flow-matching outflow with length budget `B`** (`IsQuantSampler`). -/
def HasQuantSampler (π : Kernel S S) (lam Finit Fterm : Measure S) (ε B : ℝ≥0∞) : Prop :=
  ∃ F : GenerativeFlow S, F.policy = π ∧ IsQuantSampler F lam Finit Fterm ε B

/-- **Quantitative universality of `π` at rate `K`**: for all probabilities `F_init ≪ λ`,
`F_term ≤ Mλ` with `φ = dF_init/dλ − dF_term/dλ ∈ L²(λ)` and all `ε > 0`, some outflow is
ε-flow-matching with length budget `B = M · K log(‖φ‖₂/ε)` (`0` if `‖φ‖₂ ≤ ε`), so
`𝔼τ ≤ M · K log(‖φ‖₂/ε) + 1 + ε/2`. `K` depends on none of `F_init`, `F_term`, `M`, `ε`. -/
def HasQuantRate (π : Kernel S S) (lam : Measure S) (K : ℝ) : Prop :=
  ∀ (Finit Fterm : Measure S) [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (M : ℝ≥0),
    Finit ≪ lam → Fterm ≤ (M : ℝ≥0∞) • lam → MemLp (densityDiff lam Finit Fterm) 2 lam →
    ∀ ε : ℝ, 0 < ε → HasQuantSampler π lam Finit Fterm (ENNReal.ofReal ε)
      (M * ENNReal.ofReal
        (K * Real.log ((eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal / ε)))

theorem IsQuantSampler.mono {F : GenerativeFlow S} {lam Finit Fterm : Measure S} {ε B B' : ℝ≥0∞}
    (h : IsQuantSampler F lam Finit Fterm ε B) (hB : B ≤ B') :
    IsQuantSampler F lam Finit Fterm ε B' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2.trans hB, h3, h4, h5.trans (by gcongr), h6, fun t => ⟨(h7 t).1.trans ?_,
    (h7 t).2.trans ?_⟩⟩ <;> gcongr

theorem HasQuantSampler.mono {π : Kernel S S} {lam Finit Fterm : Measure S} {ε B B' : ℝ≥0∞}
    (h : HasQuantSampler π lam Finit Fterm ε B) (hB : B ≤ B') :
    HasQuantSampler π lam Finit Fterm ε B' :=
  let ⟨F, hF, h'⟩ := h; ⟨F, hF, h'.mono hB⟩

/-- A larger constant is a weaker rate. -/
theorem HasQuantRate.mono {π : Kernel S S} {lam : Measure S} {K K' : ℝ} (h : HasQuantRate π lam K)
    (hK0 : 0 ≤ K) (hK : K ≤ K') : HasQuantRate π lam K' := by
  intro Finit Fterm _ _ M hi hM hL ε hε
  refine (h Finit Fterm M hi hM hL ε hε).mono ?_
  gcongr M * ?_
  set l := Real.log ((eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal / ε)
  rcases le_total 0 l with hl | hl
  · exact ENNReal.ofReal_le_ofReal (by gcongr)
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hK0 hl)]; exact zero_le

/-- **The planned form, with an integer number of steps**: length budget `M ⌈K log(‖φ‖₂/ε)⌉`, so
`𝔼τ ≤ M ⌈K log(‖φ‖₂/ε)⌉ + 1 + ε/2`. -/
theorem HasQuantRate.ceil {π : Kernel S S} {lam : Measure S} {K : ℝ} (h : HasQuantRate π lam K)
    (Finit Fterm : Measure S) [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] {M : ℝ≥0}
    (hinit : Finit ≪ lam) (hM : Fterm ≤ (M : ℝ≥0∞) • lam)
    (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam) {ε : ℝ} (hε : 0 < ε) :
    HasQuantSampler π lam Finit Fterm (ENNReal.ofReal ε)
      (M * (⌈K * Real.log
        ((eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal / ε)⌉₊ : ℝ≥0∞)) := by
  refine (h Finit Fterm M hinit hM hL2 ε hε).mono ?_
  gcongr
  exact ENNReal.ofReal_le_natCast.2 (Nat.le_ceil _)

/-- **Defect and mass suffice**: any flow with `F_out ≪ λ`, `F_out(𝒮) ≤ B` and total defect `≤ ε`
between probabilities is `IsQuantSampler` (`main_quantitative_sampling_truncated`; the two defects
have equal mass, `virtualInit_univ`). -/
theorem isQuantSampler_of_errors_le (F : GenerativeFlow S) {lam Finit Fterm : Measure S}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] {ε B : ℝ≥0∞} (hac : F.outflow ≪ lam)
    (hB : F.outflow Set.univ ≤ B)
    (herr : initialError F.policy F.outflow Finit Fterm Set.univ
      + terminalError F.policy F.outflow Finit Fterm Set.univ ≤ ε) :
    IsQuantSampler F lam Finit Fterm ε B := by
  have hδeq : initialError F.policy F.outflow Finit Fterm Set.univ
      = terminalError F.policy F.outflow Finit Fterm Set.univ := by
    have h := virtualInit_univ F.policy F.outflow Finit Fterm
    simp only [virtualInit, virtualTerm, Measure.add_apply, measure_univ] at h
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h
  obtain ⟨⟨htop, hEτ, hprob, hmass, hTV, -⟩, htr⟩ := main_quantitative_sampling_truncated F
    (Finit := Finit) (Fterm := Fterm) (IsProbabilityMeasure.ne_zero Finit)
  set Fhat := virtualTerm F.policy F.outflow Finit Fterm with hFhat
  set δi := initialError F.policy F.outflow Finit Fterm Set.univ with hδi
  set δt := terminalError F.policy F.outflow Finit Fterm Set.univ with hδt
  have hδhalf : δi ≤ ε / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_two]
    calc δi + δi = δi + δt := by rw [← hδeq]
      _ ≤ ε := herr
  have hlen : (Fhat Set.univ + F.outflow Set.univ) / Finit Set.univ ≤ B + 1 + ε / 2 := by
    rw [hmass, measure_univ, div_one]
    calc 1 + δi + F.outflow Set.univ ≤ 1 + ε / 2 + B := by gcongr
      _ = B + 1 + ε / 2 := by ring
  have hhat1 : 1 ≤ Fhat Set.univ := by rw [hmass, measure_univ]; exact le_self_add
  have hnorm : normalize Fterm = Fterm := by rw [normalize, measure_univ, inv_one, one_smul]
  have h2 := tvDist_normalize_add_le Fterm (terminalError F.policy F.outflow Finit Fterm)
    (IsProbabilityMeasure.ne_zero Fterm)
  rw [hnorm, show Fterm + terminalError F.policy F.outflow Finit Fterm = Fhat from rfl] at h2
  have hle : ∀ x : ℝ≥0∞, x / Fhat Set.univ ≤ x := fun x =>
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le hhat1)
  haveI := F.isProbabilityMeasure_pathLaw Finit Fhat (IsProbabilityMeasure.ne_zero Finit)
  -- any law close to `F̂_term/F̂_term(𝒮)` is close to `F_term`
  have key : ∀ (ν : Measure S) [IsFiniteMeasure ν] (x : ℝ≥0∞),
      tvDist ν (normalize Fhat) ≤ δi / Fhat Set.univ + x → tvDist ν Fterm ≤ ε + x := by
    intro ν _ x hν
    calc tvDist ν Fterm ≤ tvDist ν (normalize Fhat) + tvDist (normalize Fhat) Fterm :=
          tvDist_triangle _ _ _
      _ ≤ (δi / Fhat Set.univ + x) + δt / Fhat Set.univ :=
          add_le_add hν (by rw [tvDist_comm]; exact h2)
      _ ≤ (δi + x) + δt := by gcongr <;> exact hle _
      _ = (δi + δt) + x := by ring
      _ ≤ ε + x := by gcongr
  refine ⟨hac, hB, herr, htop, hEτ.trans hlen, ?_, fun t => ⟨(htr t).1.trans (by gcongr), ?_⟩⟩
  · simpa using key _ 0 (by simpa using hTV)
  · exact key _ _ ((htr t).2.trans (by gcongr))

/-! ## The interpolated outflow -/

/-- **`n` terms of the truncated Neumann series**: `0` for `n = 0`, `truncatedOutflow` at
`T = n − 1` otherwise. -/
noncomputable def seriesOutflow (π : Kernel S S) (lam : Measure S) (M : ℝ≥0)
    (Finit Fterm : Measure S) : ℕ → Measure S
  | 0 => 0
  | T + 1 => truncatedOutflow π lam M T Finit Fterm

instance isFiniteMeasure_seriesOutflow (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [IsFiniteMeasure lam] (M : ℝ≥0) (Finit Fterm : Measure S) [IsFiniteMeasure Finit] (n : ℕ) :
    IsFiniteMeasure (seriesOutflow π lam M Finit Fterm n) := by
  cases n <;> unfold seriesOutflow <;> infer_instance

/-- `n` terms: `≪ λ`, mass `nM`, defect at most the total variation after `n` steps. -/
theorem seriesOutflow_spec (π : Kernel S S) [IsMarkovKernel π] {lam : Measure S}
    [IsProbabilityMeasure lam] (hinv : lam.bind π = lam) {Finit Fterm : Measure S}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (hinit : Finit ≪ lam) {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • lam) (n : ℕ) :
    seriesOutflow π lam M Finit Fterm n ≪ lam ∧
      seriesOutflow π lam M Finit Fterm n Set.univ = n * M ∧
      tvMass (Finit + inflow π (seriesOutflow π lam M Finit Fterm n))
          (Fterm + seriesOutflow π lam M Finit Fterm n)
        ≤ tvMass (pushIter π n Finit) (pushIter π n Fterm) := by
  cases n with
  | zero =>
    refine ⟨Measure.AbsolutelyContinuous.zero _, by simp [seriesOutflow], ?_⟩
    simp only [seriesOutflow, inflow, Measure.bind_zero_left, add_zero]
    exact le_rfl
  | succ T =>
    refine ⟨truncatedOutflow_ac π hinv hinit Fterm M T, ?_, ?_⟩
    · rw [seriesOutflow, truncatedOutflow_univ π lam hinv Finit Fterm hM T]; push_cast; rfl
    · rw [← errors_eq_tvMass]
      exact errors_truncatedOutflow_le π lam hinv Finit Fterm hM T

/-- Total variation is subadditive: `‖(μ + μ') − (ν + ν')‖ ≤ ‖μ − ν‖ + ‖μ' − ν'‖`. -/
theorem tvMass_add_add_le (μ μ' ν ν' : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    [IsFiniteMeasure ν] [IsFiniteMeasure ν'] :
    tvMass (μ + μ') (ν + ν') ≤ tvMass μ ν + tvMass μ' ν' :=
  (tvMass_triangle _ (ν + μ') _).trans
    (add_le_add (tvMass_add_right_le _ _ _) (tvMass_add_left_le _ _ _))

/-- **The defect is convex in the outflow**: for `a + b = 1`,
`defect(aO₁ + bO₂) ≤ a defect(O₁) + b defect(O₂)`. -/
theorem tvMass_mix_le (π : Kernel S S) [IsMarkovKernel π] (Finit Fterm O₁ O₂ : Measure S)
    [IsFiniteMeasure Finit] [IsFiniteMeasure Fterm] [IsFiniteMeasure O₁] [IsFiniteMeasure O₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    tvMass (Finit + inflow π (a • O₁ + b • O₂)) (Fterm + (a • O₁ + b • O₂))
      ≤ a * tvMass (Finit + inflow π O₁) (Fterm + O₁)
        + b * tvMass (Finit + inflow π O₂) (Fterm + O₂) := by
  have hs : ∀ μ : Measure S, μ = a • μ + b • μ := fun μ => by rw [← add_smul, hab, one_smul]
  have h1 : Finit + inflow π (a • O₁ + b • O₂)
      = a • (Finit + inflow π O₁) + b • (Finit + inflow π O₂) := by
    have hb : inflow π (a • O₁ + b • O₂) = a • inflow π O₁ + b • inflow π O₂ := by
      unfold inflow
      rw [bind_add_measure]
      exact congrArg₂ (· + ·) (Measure.bind_smul (a : ℝ≥0∞) O₁ π)
        (Measure.bind_smul (b : ℝ≥0∞) O₂ π)
    conv_lhs => rw [hs Finit]
    rw [hb, smul_add, smul_add]
    exact add_add_add_comm _ _ _ _
  have h2 : Fterm + (a • O₁ + b • O₂) = a • (Fterm + O₁) + b • (Fterm + O₂) := by
    conv_lhs => rw [hs Fterm]
    rw [smul_add, smul_add]
    exact add_add_add_comm _ _ _ _
  haveI : IsFiniteMeasure (inflow π O₁) := isFiniteMeasure_bind π O₁
  haveI : IsFiniteMeasure (inflow π O₂) := isFiniteMeasure_bind π O₂
  rw [h1, h2]
  exact (tvMass_add_add_le _ _ _ _).trans
    (add_le_add (tvMass_smul_le (a : ℝ≥0∞) _ _) (tvMass_smul_le (b : ℝ≥0∞) _ _))

/-- The interpolation inequality: `(1 − w)cᵐ + w c^{m+1} ≤ e^{−(1−c)(m+w)}` for `0 ≤ c` and
every real `w`. -/
theorem interp_pow_le_exp {c w : ℝ} (hc0 : 0 ≤ c) (m : ℕ) :
    (1 - w) * c ^ m + w * c ^ (m + 1) ≤ Real.exp (-((1 - c) * (m + w))) := by
  have h1 : c ≤ Real.exp (-(1 - c)) := by have := Real.add_one_le_exp (-(1 - c)); linarith
  have h2 : 1 - w * (1 - c) ≤ Real.exp (-(w * (1 - c))) := by
    have := Real.add_one_le_exp (-(w * (1 - c))); linarith
  have h3 : c ^ m ≤ Real.exp (-(1 - c)) ^ m := pow_le_pow_left₀ hc0 h1 m
  calc (1 - w) * c ^ m + w * c ^ (m + 1) = c ^ m * (1 - w * (1 - c)) := by ring
    _ ≤ c ^ m * Real.exp (-(w * (1 - c))) := by gcongr
    _ ≤ Real.exp (-(1 - c)) ^ m * Real.exp (-(w * (1 - c))) := by gcongr
    _ = Real.exp (-((1 - c) * (m + w))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- **The interpolated outflow**: if the total variation after `N₀ m` steps is `≤ cᵐ a` for every
`m`, then for every real `y ≥ 0` some finite `F_out ≪ λ` of mass `M N₀ y` has defect
`≤ e^{−(1−c)y} a`: the mixture of `N₀⌊y⌋` and `N₀(⌊y⌋ + 1)` terms of the series. No integer part
is lost, also for `N₀ > 1`. -/
theorem exists_outflow_of_geometric (π : Kernel S S) [IsMarkovKernel π] {lam : Measure S}
    [IsProbabilityMeasure lam] (hinv : lam.bind π = lam) {Finit Fterm : Measure S}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (hinit : Finit ≪ lam) {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • lam) {N₀ : ℕ} {c a : ℝ} (hc0 : 0 ≤ c) (ha : 0 ≤ a)
    (hdec : ∀ m : ℕ, tvMass (pushIter π (N₀ * m) Finit) (pushIter π (N₀ * m) Fterm)
      ≤ ENNReal.ofReal (c ^ m * a)) {y : ℝ} (hy : 0 ≤ y) :
    ∃ F : GenerativeFlow S, F.policy = π ∧ F.outflow ≪ lam ∧
      F.outflow Set.univ = M * ENNReal.ofReal (N₀ * y) ∧
      initialError F.policy F.outflow Finit Fterm Set.univ
        + terminalError F.policy F.outflow Finit Fterm Set.univ
        ≤ ENNReal.ofReal (Real.exp (-((1 - c) * y)) * a) := by
  set m := ⌊y⌋₊ with hm
  have hw0 : 0 ≤ y - m := sub_nonneg.2 (Nat.floor_le hy)
  have hw1 : 0 ≤ 1 - (y - m) := by have := Nat.lt_floor_add_one y; rw [← hm] at this; linarith
  set w : ℝ≥0 := (y - m).toNNReal with hw
  set v : ℝ≥0 := (1 - (y - m)).toNNReal with hv
  have hvw : v + w = 1 := by
    rw [hv, hw, ← Real.toNNReal_add hw1 hw0]; simp
  have hvE : (v : ℝ≥0∞) = ENNReal.ofReal (1 - (y - m)) := rfl
  have hwE : (w : ℝ≥0∞) = ENNReal.ofReal (y - m) := rfl
  obtain ⟨a1, m1, d1⟩ := seriesOutflow_spec π hinv hinit hM (N₀ * m)
  obtain ⟨a2, m2, d2⟩ := seriesOutflow_spec π hinv hinit hM (N₀ * (m + 1))
  set O₁ := seriesOutflow π lam M Finit Fterm (N₀ * m)
  set O₂ := seriesOutflow π lam M Finit Fterm (N₀ * (m + 1))
  refine ⟨⟨π, v • O₁ + w • O₂, inferInstance, inferInstance⟩, rfl, ?_, ?_, ?_⟩
  · intro s hs
    simp [a1 hs, a2 hs]
  · show (v • O₁ + w • O₂) Set.univ = _
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def,
      ENNReal.smul_def, smul_eq_mul, smul_eq_mul, m1, m2, hvE, hwE]
    have e1 : ((N₀ * m : ℕ) : ℝ≥0∞) = ENNReal.ofReal (N₀ * m) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    have e2 : ((N₀ * (m + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal (N₀ * (m + 1)) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [e1, e2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw0,
      ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_comm]
    congr 2; ring
  · show initialError π (v • O₁ + w • O₂) Finit Fterm Set.univ
      + terminalError π (v • O₁ + w • O₂) Finit Fterm Set.univ ≤ _
    rw [errors_eq_tvMass]
    refine (tvMass_mix_le π Finit Fterm O₁ O₂ hvw).trans ?_
    calc (v : ℝ≥0∞) * tvMass (Finit + inflow π O₁) (Fterm + O₁)
          + w * tvMass (Finit + inflow π O₂) (Fterm + O₂)
        ≤ ENNReal.ofReal (1 - (y - m)) * ENNReal.ofReal (c ^ m * a)
          + ENNReal.ofReal (y - m) * ENNReal.ofReal (c ^ (m + 1) * a) := by
          rw [hvE, hwE]
          gcongr
          · exact d1.trans (hdec m)
          · exact d2.trans (hdec (m + 1))
      _ = ENNReal.ofReal (((1 - (y - m)) * c ^ m + (y - m) * c ^ (m + 1)) * a) := by
          rw [← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw0,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (Real.exp (-((1 - c) * y)) * a) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ha)
          refine (interp_pow_le_exp hc0 m).trans (le_of_eq ?_)
          congr 3; ring

/-- **A power contraction gives the rate `N₀/(1 − c)`**: `‖L₀^{N₀}‖ ≤ c < 1` for the paper's
operator on `L²₀(λ)` gives `𝔼τ ≤ M · N₀ log(‖φ‖₂/ε)/(1 − c) + 1 + ε/2`. -/
theorem hasQuantRate_of_powContraction (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [IsProbabilityMeasure lam] (hinv : lam.bind π = lam) {N₀ : ℕ} (hN₀ : 0 < N₀) {c : ℝ}
    (hc1 : c < 1) (hc : PowContraction (transferOp₀ π lam hinv) N₀ c) :
    HasQuantRate π lam (N₀ / (1 - c)) := by
  intro Finit Fterm _ _ M hinit hM hL2 ε hε
  have hc0 : 0 ≤ c := (norm_nonneg (transferOp₀ π lam hinv ^ N₀)).trans hc
  have h1c : 0 < 1 - c := by linarith
  have hterm : Fterm ≪ lam :=
    (Measure.absolutelyContinuous_of_le hM).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hmass : Finit Set.univ = Fterm Set.univ := by rw [measure_univ, measure_univ]
  have hfin : eLpNorm (densityDiff lam Finit Fterm) 2 lam ≠ ∞ := hL2.2.ne
  set a := (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hdec : ∀ m : ℕ, tvMass (pushIter π (N₀ * m) Finit) (pushIter π (N₀ * m) Fterm)
      ≤ ENNReal.ofReal (c ^ m * a) := fun m => by
    have h := tvMass_pushIter_le_of_powContraction π lam hinv hinit hterm hmass hL2 hc (N₀ * m)
    rwa [Nat.mul_div_cancel_left m hN₀, ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_mul (pow_nonneg hc0 _)] at h
  set y := max 0 (Real.log (a / ε) / (1 - c)) with hy
  obtain ⟨F, hF, h1, h2, h3⟩ := exists_outflow_of_geometric π hinv hinit hM hc0 ha0 hdec
    (le_max_left 0 (Real.log (a / ε) / (1 - c)))
  refine ⟨F, hF, isQuantSampler_of_errors_le F h1 (h2.le.trans ?_) (h3.trans ?_)⟩
  · gcongr M * ?_
    refine le_of_eq ?_
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg N₀), mul_zero, ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_right zero_le]
    congr 1; ring
  · refine ENNReal.ofReal_le_ofReal ?_
    rcases ha0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hε.le
    · have hle : Real.log (a / ε) ≤ (1 - c) * y := by
        have := le_max_right 0 (Real.log (a / ε) / (1 - c))
        rw [← hy, div_le_iff₀ h1c] at this; linarith
      calc Real.exp (-((1 - c) * y)) * a ≤ Real.exp (-Real.log (a / ε)) * a := by gcongr
        _ = ε := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

/-- **An integer number of steps, without logarithms**: if `‖L₀^{N₀}‖ ≤ c`, `‖φ‖₂ ≤ a` and
`a cᵏ ≤ ε`, the truncated outflow with `T + 1 = N₀ k` terms has length budget `(T + 1)M`. -/
theorem isQuantSampler_truncatedFlow (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [IsProbabilityMeasure lam] (hinv : lam.bind π = lam) {Finit Fterm : Measure S}
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] (hinit : Finit ≪ lam) {M : ℝ≥0}
    (hM : Fterm ≤ (M : ℝ≥0∞) • lam) (hL2 : MemLp (densityDiff lam Finit Fterm) 2 lam)
    {N₀ : ℕ} (hN₀ : 0 < N₀) {c : ℝ} (hc : PowContraction (transferOp₀ π lam hinv) N₀ c) {a ε : ℝ}
    (ha : (eLpNorm (densityDiff lam Finit Fterm) 2 lam).toReal ≤ a) (k T : ℕ)
    (hk : a * c ^ k ≤ ε) (hT : T + 1 = N₀ * k) :
    IsQuantSampler (truncatedFlow π lam M T Finit Fterm) lam Finit Fterm (ENNReal.ofReal ε)
      (((T : ℝ≥0∞) + 1) * M) := by
  have hc0 : 0 ≤ c := (norm_nonneg (transferOp₀ π lam hinv ^ N₀)).trans hc
  have hterm : Fterm ≪ lam :=
    (Measure.absolutelyContinuous_of_le hM).trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hmass : Finit Set.univ = Fterm Set.univ := by rw [measure_univ, measure_univ]
  refine isQuantSampler_of_errors_le _ (truncatedOutflow_ac π hinv hinit Fterm M T)
    (truncatedOutflow_univ π lam hinv Finit Fterm hM T).le
    ((errors_truncatedOutflow_le π lam hinv Finit Fterm hM T).trans ?_)
  have h := tvMass_pushIter_le_of_powContraction π lam hinv hinit hterm hmass hL2 hc (T + 1)
  refine h.trans ?_
  rw [hT, Nat.mul_div_cancel_left k hN₀, ← ENNReal.ofReal_toReal hL2.2.ne,
    ← ENNReal.ofReal_mul (pow_nonneg hc0 _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hk)
  rw [mul_comm]
  gcongr

/-! ## Rescaling `λ`: the round measure and its probability -/

/-- The mixing coefficients do not increase when `λ` is multiplied by a constant `r > 0`. -/
theorem mixingCoeff_smul_le (π : Kernel S S) [IsMarkovKernel π] (lam : Measure S)
    [IsFiniteMeasure lam] {r : ℝ≥0} (hr : r ≠ 0) (n : ℕ) :
    mixingCoeff π (r • lam) (r • lam) n ≤ mixingCoeff π lam lam n := by
  refine iSup₂_le fun φ hφ => ?_
  obtain ⟨hL, hn, h0⟩ := hφ
  have hrpos : (0 : ℝ) < r := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr)
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hrpos
  have hL' : MemLp φ 2 lam := by
    refine hL.of_measure_le_smul (c := ((r⁻¹ : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top (le_of_eq ?_)
    show lam = r⁻¹ • r • lam
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hroot : (r : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt r) := by
    rw [← ofReal_rpow_half, ENNReal.ofReal_coe_nnreal]
  have hψ : (fun s => Real.sqrt r * φ s) ∈ unitMeanZero lam := by
    refine ⟨hL'.const_mul _, ?_, ?_⟩
    · have e : (fun s => Real.sqrt r * φ s) = Real.sqrt r • φ := rfl
      rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hs0, ← hroot, ← hn]
      have := eLpNorm_smul_measure_of_ne_top (p := 2) ENNReal.ofNat_ne_top φ (r : ℝ≥0∞) (μ := lam)
      rw [show r • lam = (r : ℝ≥0∞) • lam from rfl, this, smul_eq_mul]
      norm_num
    · have h1 : ∫ s, φ s ∂(r • lam) = r • ∫ s, φ s ∂lam := integral_smul_nnreal_measure φ r
      rw [h1, NNReal.smul_def, smul_eq_mul] at h0
      rw [integral_const_mul, (mul_eq_zero.1 h0).resolve_left hrpos.ne', mul_zero]
  have hφi : Integrable φ lam := hL'.integrable (by norm_num)
  haveI : IsFiniteMeasure (lam.withDensity fun x => ENNReal.ofReal (φ x)) :=
    isFiniteMeasure_withDensity_ofReal hφi.2
  haveI : IsFiniteMeasure (lam.withDensity fun x => ENNReal.ofReal (-φ x)) :=
    isFiniteMeasure_withDensity_ofReal hφi.neg.2
  have hw : ∀ f : S → ℝ≥0∞, (r • lam).withDensity f = r • lam.withDensity f := fun f =>
    withDensity_smul_measure (r : ℝ≥0∞) f
  have hp : ∀ μ : Measure S, pushIter π n (r • μ) = r • pushIter π n μ := fun μ =>
    pushIter_smul π n (r : ℝ≥0∞) μ
  have htop : ENNReal.ofReal (Real.sqrt r) ≠ ∞ := ENNReal.ofReal_ne_top
  have e1 : (fun x => ENNReal.ofReal (Real.sqrt r * φ x))
      = ENNReal.ofReal (Real.sqrt r) • fun x => ENNReal.ofReal (φ x) := by
    funext x; simp [ENNReal.ofReal_mul hs0.le]
  have e2 : (fun x => ENNReal.ofReal (-(Real.sqrt r * φ x)))
      = ENNReal.ofReal (Real.sqrt r) • fun x => ENNReal.ofReal (-φ x) := by
    funext x
    rw [← mul_neg, ENNReal.ofReal_mul hs0.le]; rfl
  have htr : ∀ᵐ s ∂lam, transfer π lam n (fun s => Real.sqrt r * φ s) s
      = Real.sqrt r * transfer π (r • lam) n φ s := by
    filter_upwards [Measure.rnDeriv_smul_left_of_ne_top
        (pushIter π n (lam.withDensity fun x => ENNReal.ofReal (φ x))) lam htop,
      Measure.rnDeriv_smul_left_of_ne_top
        (pushIter π n (lam.withDensity fun x => ENNReal.ofReal (-φ x))) lam htop,
      Measure.rnDeriv_smul_same
        (pushIter π n (lam.withDensity fun x => ENNReal.ofReal (φ x))) lam hr,
      Measure.rnDeriv_smul_same
        (pushIter π n (lam.withDensity fun x => ENNReal.ofReal (-φ x))) lam hr]
      with s h1 h2 h3 h4
    simp only [transfer]
    rw [e1, e2, withDensity_smul' _ _ htop, withDensity_smul' _ _ htop, pushIter_smul,
      pushIter_smul, h1, h2, hw, hw, hp, hp, h3, h4]
    simp only [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0.le]
    ring
  calc ∫⁻ s, ENNReal.ofReal (transfer π (r • lam) n φ s ^ 2) ∂(r • lam)
      = ENNReal.ofReal r * ∫⁻ s, ENNReal.ofReal (transfer π (r • lam) n φ s ^ 2) ∂lam := by
        rw [show r • lam = (r : ℝ≥0∞) • lam from rfl, lintegral_smul_measure, smul_eq_mul,
          ENNReal.ofReal_coe_nnreal]
    _ = ∫⁻ s, ENNReal.ofReal (transfer π lam n (fun s => Real.sqrt r * φ s) s ^ 2) ∂lam := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr_ae (htr.mono fun s hs => ?_)
        simp only
        rw [hs, mul_pow, Real.sq_sqrt hrpos.le, ENNReal.ofReal_mul hrpos.le]
    _ ≤ mixingCoeff π lam lam n :=
        le_iSup₂ (f := fun φ (_ : φ ∈ unitMeanZero lam) =>
          ∫⁻ s, ENNReal.ofReal (transfer π lam n φ s ^ 2) ∂lam) _ hψ

/-- A power contraction of the paper's operator passes from `λ` to `r λ`, `0 < r < ∞`. -/
theorem powContraction_transferOp₀_smul (π : Kernel S S) [IsMarkovKernel π] {lam : Measure S}
    [IsFiniteMeasure lam] (hinv : lam.bind π = lam) {r : ℝ≥0} (hr : r ≠ 0)
    (hinv' : (r • lam).bind π = r • lam) {m : ℕ} {c : ℝ}
    (h : PowContraction (transferOp₀ π lam hinv) m c) :
    PowContraction (transferOp₀ π (r • lam) hinv') m c := by
  have h1 := mixingCoeff_smul_le π lam hr m
  rw [mixingCoeff_eq_norm_transferOp₀_pow hinv' m, mixingCoeff_eq_norm_transferOp₀_pow hinv m,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1).trans h

/-- **From the Markov operator of finitely many invertible `μ`-preserving moves to a rate** for
the normalized measure `μ̄ = μ(X)⁻¹ μ`: `‖P₀^{N₀}‖ ≤ c < 1` on the real `L²₀(μ)`, constant weights
`α`, gives the rate `N₀/(1 − c)` (`transferOp₀ = P₀*`, `transferOp₀_egfKernelConst`). -/
theorem hasQuantRate_egfKernelConst {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {p : ℕ} {α : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) μ μ) (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) {N₀ : ℕ}
    (hN₀ : 0 < N₀) {c : ℝ} (hc1 : c < 1) (hc : PowContraction (markovOp₀ ℝ α hΦ) N₀ c) :
    HasQuantRate (egfKernelConst α hΦ) ((μ Set.univ)⁻¹ • μ) (N₀ / (1 - c)) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  have hinv := bind_egfKernelConst hΦ hα0 hα1
  have hu0 : μ Set.univ ≠ 0 := fun h => hμ (Measure.measure_univ_eq_zero.1 h)
  have hut : (μ Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hu0
  have hT : PowContraction (transferOp₀ (egfKernelConst α hΦ) μ hinv) N₀ c := by
    rw [PowContraction, transferOp₀_egfKernelConst hΦ hα0 hα1, norm_adjoint_pow]
    exact hc
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = (μ Set.univ)⁻¹ := ⟨_, ENNReal.coe_toNNReal hut⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact ENNReal.inv_ne_zero.2 (measure_ne_top μ Set.univ) hr.symm
  have e : (μ Set.univ)⁻¹ • μ = r • μ := by rw [← hr]; rfl
  haveI : IsProbabilityMeasure (r • μ) := by
    refine ⟨?_⟩
    rw [← e, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hu0 (measure_ne_top _ _)
  have hinv' : (r • μ).bind (egfKernelConst α hΦ) = r • μ := by
    rw [show r • μ = (r : ℝ≥0∞) • μ from rfl, Measure.bind_smul, hinv]
  rw [e]
  exact hasQuantRate_of_powContraction _ _ hinv' hN₀ hc1
    (powContraction_transferOp₀_smul _ hinv hr0 hinv' hT)

/-! ## (1), (3) The torus families -/

/-- The paper's operator on `L²₀(𝕋ᵈ)` for the uniform kernel inherits a power contraction of the
complex Markov operator (`norm_markovOp₀_pow_complex`, `transferOp₀ = P₀*`). -/
theorem powContraction_transferOp₀_torusUniformKernel {d p : ℕ} [NeZero p]
    {A : Fin p → Matrix (Fin d) (Fin d) ℤ} (hA : ∀ i, IsUnit (A i).det)
    (b : Fin p → UnitAddTorus (Fin d)) {m : ℕ} {c : ℝ}
    (h : PowContraction (markovOp₀ ℂ (fun _ : Fin p => 1 / (p : ℝ))
      (fun i => measurePreserving_torusAffine (hA i) (b i))) m c) :
    PowContraction (transferOp₀ (torusUniformKernel A b) volume (bind_torusUniformKernel hA b))
      m c := by
  have he := measurePreserving_torusAffineMEquiv hA b
  have hR : ‖markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ)) he ^ m‖ ≤ c := by
    rw [← norm_markovOp₀_pow_complex]; exact h
  have hT := transferOp₀_egfKernelConst he (burgerTorus_uniformWeight_nonneg (p := p))
    burgerTorus_sum_uniformWeight
  haveI := isMarkovKernel_egfKernelConst he (burgerTorus_uniformWeight_nonneg (p := p))
    burgerTorus_sum_uniformWeight
  show ‖transferOp₀ (egfKernelConst (fun _ : Fin p => 1 / (p : ℝ)) he) volume
    (bind_egfKernelConst he burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight) ^ m‖ ≤ c
  rw [hT, norm_adjoint_pow]
  exact hR

/-- The same from the estimator's operator `F.op` of a uniform-weight family. -/
theorem TorusFamily.powContraction_transferOp₀ {d p : ℕ} [NeZero p] {F : TorusFamily d p}
    (hF : F.valid = true) (hu : ∀ i, F.w i = 1 / p) (b : Fin p → UnitAddTorus (Fin d)) {m : ℕ}
    {c : ℝ} (h : PowContraction (F.op hF b) m c) :
    PowContraction (transferOp₀ (torusUniformKernel F.A b) volume
      (bind_torusUniformKernel (TorusFamily.isUnit_det hF) b)) m c := by
  have hw : (fun i => (F.w i : ℝ)) = fun _ : Fin p => 1 / (p : ℝ) := by
    funext i; rw [hu i]; push_cast; rfl
  refine powContraction_transferOp₀_torusUniformKernel (TorusFamily.isUnit_det hF) b ?_
  unfold TorusFamily.op at h
  rwa [hw] at h

/-- **A power contraction of a uniform-weight torus family at `b` gives the rate `N₀/(1 − c)`**. -/
theorem TorusFamily.hasQuantRate {d p : ℕ} [NeZero p] {F : TorusFamily d p}
    (hF : F.valid = true) (hu : ∀ i, F.w i = 1 / p) (b : Fin p → UnitAddTorus (Fin d)) {N₀ : ℕ}
    (hN₀ : 0 < N₀) {c : ℝ} (hc1 : c < 1) (h : PowContraction (F.op hF b) N₀ c) :
    HasQuantRate (torusUniformKernel F.A b) volume (N₀ / (1 - c)) :=
  hasQuantRate_of_powContraction _ _ _ hN₀ hc1 (TorusFamily.powContraction_transferOp₀ hF hu b h)

/-- **ST4** (the minimal four moves), every translation: rate `2640/23 ≈ 114.8`. -/
theorem ablST4_hasQuantRate (b : Fin 4 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablST4.A b) volume (2640 / 23) := by
  have h := TorusFamily.hasQuantRate ablST4_valid (fun _ => by norm_num [ablST4]) b one_pos
    (by norm_num) (ablST4_bounds.2.1 b).powContraction_one
  norm_num at h ⊢; exact h

/-- **TU4** (the unit shears), every translation: rate `2378/51 ≈ 46.6`. -/
theorem ablTU4_hasQuantRate (b : Fin 4 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablTU4.A b) volume (2378 / 51) := by
  have h := TorusFamily.hasQuantRate ablTU4_valid (fun _ => by norm_num [ablTU4]) b one_pos
    (by norm_num) (ablTU4_bounds.2.1 b).powContraction_one
  norm_num at h ⊢; exact h

/-- **ST8**, every translation: rate `4756/51 ≈ 93.3`. -/
theorem ablST8_hasQuantRate (b : Fin 8 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablST8.A b) volume (4756 / 51) := by
  have h := TorusFamily.hasQuantRate ablST8_valid (fun _ => by norm_num [ablST8]) b one_pos
    (by norm_num) (ablST8_bounds.2.1 b).powContraction_one
  norm_num at h ⊢; exact h

/-- **ST16**, every translation: rate `9512/51 ≈ 186.5`. -/
theorem ablST16_hasQuantRate (b : Fin 16 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablST16.A b) volume (9512 / 51) := by
  have h := TorusFamily.hasQuantRate ablST16_valid (fun _ => by norm_num [ablST16]) b one_pos
    (by norm_num) (ablST16_bounds.2.1 b).powContraction_one
  norm_num at h ⊢; exact h

/-- **m12** (the RL moves `EGF.rlMoves12`, `ablM12_A`), every translation: rate
`7920/23 ≈ 344.3`. -/
theorem ablM12_hasQuantRate (b : Fin 12 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablM12.A b) volume (7920 / 23) := by
  have h := TorusFamily.hasQuantRate ablM12_valid (fun _ => by norm_num [ablM12]) b one_pos
    (by norm_num) (ablM12_bounds.2.1 b).powContraction_one
  norm_num at h ⊢; exact h

/-- **`{(ST)^{±1}, T^{±1}}`**, every translation: rate `2378/17 ≈ 139.9`. -/
theorem ablSTT_hasQuantRate (b : Fin 4 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablSTT.A b) volume (2378 / 17) := by
  have h := TorusFamily.hasQuantRate ablSTT_valid (fun _ => by norm_num [ablSTT]) b one_pos
    (by norm_num) (ablSTT_bounds.2.1 b).powContraction_one
  norm_num at h ⊢; exact h

/-- `√(1 − 51/38048) ≤ 1 − 51/76096 < 1`: the contraction of ST2's square. -/
theorem sqrt_ablST2_le : Real.sqrt (1 - 51 / 38048) ≤ 1 - 51 / 76096 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- **ST2 = `{S, T}`**, every translation: rate `N₀/(1 − c) = 2/(1 − √(1 − 51/38048)) ≈ 2983.2`,
the constant of the certified contraction itself (rational bound: `ablST2_hasQuantRate_rat`). Its
`N₀` is `2`, not `1`: `‖P_b‖ = 1` (`ablST2_bounds`), only `P_b²` contracts. -/
theorem ablST2_hasQuantRate (b : Fin 2 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablST2.A b) volume
      (2 / (1 - Real.sqrt (1 - 51 / 38048))) := by
  have h := TorusFamily.hasQuantRate ablST2_valid (fun _ => by norm_num [ablST2]) b two_pos
    (lt_of_le_of_lt sqrt_ablST2_le (by norm_num)) (ablST2_paper b).1
  exact_mod_cast h

/-- **ST2 with a rational constant**: rate `152192/51 ≈ 2984.2`, an upper bound of the
`2/(1 − √(1 − 51/38048)) ≈ 2983.2` of `ablST2_hasQuantRate`. -/
theorem ablST2_hasQuantRate_rat (b : Fin 2 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablST2.A b) volume (152192 / 51) := by
  have hle := sqrt_ablST2_le
  have h1 : 0 < 1 - Real.sqrt (1 - 51 / 38048) := by linarith
  refine (ablST2_hasQuantRate b).mono (by positivity) ?_
  rw [div_le_iff₀ h1]
  linarith

/-- `1/(1 − √3/2) = 2(2 + √3) ≈ 7.46`. -/
theorem one_div_one_sub_sqrt_three_div_two :
    1 / (1 - Real.sqrt 3 / 2) = 2 * (2 + Real.sqrt 3) := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hlt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have : 1 - Real.sqrt 3 / 2 ≠ 0 := by linarith
  rw [div_eq_iff this]
  linear_combination (1 : ℝ) * h3

theorem sqrt_three_div_two_lt_one : Real.sqrt 3 / 2 < 1 := by
  have hlt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  linarith

/-- **(3) The shears by integers `m, m'` with `|m m'| ≥ 4`** and their inverses, every
translation: rate `2(2 + √3) ≈ 7.46` (Gabber–Galil, `burgerMoves_normGap_sqrt_three`). -/
theorem burgerMoves_hasQuantRate_sqrt_three {m m' : ℤ} (hmm : 4 ≤ |m * m'|)
    (b : Fin 4 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel (burgerMoves m m') b) volume (2 * (2 + Real.sqrt 3)) := by
  have h := burgerMoves_normGap_sqrt_three hmm b
  have h' : PowContraction (markovOp₀ ℂ (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
      (fun i => measurePreserving_torusAffine (isUnit_det_burgerMoves m m' i) (b i))) 1
      (Real.sqrt 3 / 2) := by
    have := h.powContraction_one
    rwa [show (1 / 4 : ℝ) = 1 / ((4 : ℕ) : ℝ) by norm_num] at this
  have hR := hasQuantRate_of_powContraction _ _ _ one_pos sqrt_three_div_two_lt_one
    (powContraction_transferOp₀_torusUniformKernel (isUnit_det_burgerMoves m m') b h')
  rwa [Nat.cast_one, one_div_one_sub_sqrt_three_div_two] at hR

/-- **(3) Sanov4**, every translation: rate `2(2 + √3) ≈ 7.46`, against the estimator's
`2378/51 ≈ 46.6`. -/
theorem ablSanov4_hasQuantRate (b : Fin 4 → UnitAddTorus (Fin 2)) :
    HasQuantRate (torusUniformKernel ablSanov4.A b) volume (2 * (2 + Real.sqrt 3)) := by
  rw [ablSanov4_A]; exact burgerMoves_hasQuantRate_sqrt_three (by norm_num) b

/-! ## (4) The sphere: a gap is a hypothesis, or comes from a named `Prop` -/

/-- **`S^{n−1}`, a rotation family with a power contraction** `‖P₀^{N₀}‖ ≤ c < 1` on the real
`L²₀(σ)`, uniform weights: rate `N₀/(1 − c)` for the uniform probability `σ̄ = sphereProb n`. The
contraction is a hypothesis. -/
theorem sphereUniformKernel_hasQuantRate {n p : ℕ} [NeZero p] (hn : 0 < n) (Φ : Fin p → SO n)
    {N₀ : ℕ} (hN₀ : 0 < N₀) {c : ℝ} (hc1 : c < 1)
    (hc : PowContraction (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
      fun i => measurePreserving_rotSphere (Φ i)) N₀ c) :
    HasQuantRate (sphereUniformKernel Φ) (sphereProb n) (N₀ / (1 - c)) := by
  have he : ∀ i, MeasurePreserving (rotMEquiv (Φ i)) (sphereVolume n) (sphereVolume n) := fun i =>
    measurePreserving_rotSphere (Φ i)
  have hT : markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
      (fun i => measurePreserving_rotSphere (Φ i)) =
      markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ)) he :=
    markovOp₀_congr _ _ he fun i x => rfl
  rw [hT] at hc
  exact hasQuantRate_egfKernelConst (fun h => sphereVolume_univ_ne_zero hn (by rw [h]; rfl)) he
    burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight hN₀ hc1 hc

/-- **(4) `S^{n−1}`, a rotation family with a norm gap** `‖P₀‖ ≤ c < 1`: the bound with `N₀ = 1`,
rate `1/(1 − c)`. The gap is a hypothesis. -/
theorem sphereUniformKernel_hasQuantRate_of_normGap {n p : ℕ} [NeZero p] (hn : 0 < n)
    (Φ : Fin p → SO n) {c : ℝ} (hc1 : c < 1)
    (hc : NormGap (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
      fun i => measurePreserving_rotSphere (Φ i)) c) :
    HasQuantRate (sphereUniformKernel Φ) (sphereProb n) (1 / (1 - c)) := by
  have h := sphereUniformKernel_hasQuantRate hn Φ one_pos hc1 hc.powContraction_one
  rwa [Nat.cast_one] at h

/-- Some power contracts: some finite rate, with no number. -/
theorem sphereUniformKernel_exists_hasQuantRate {n p : ℕ} [NeZero p] (hn : 0 < n)
    (Φ : Fin p → SO n) (h : HasPowContraction (markovOp₀ ℝ (fun _ : Fin p => 1 / (p : ℝ))
      fun i => measurePreserving_rotSphere (Φ i))) :
    ∃ C : ℝ, 0 < C ∧ HasQuantRate (sphereUniformKernel Φ) (sphereProb n) C := by
  obtain ⟨m, c, hm, hc1, hc⟩ := h
  exact ⟨m / (1 - c), div_pos (Nat.cast_pos.2 hm) (by linarith),
    sphereUniformKernel_hasQuantRate hn Φ hm hc1 hc⟩

/-- **(4) Symmetric algebraic dense families of `S²`, under Bourgain–Gamburd's Theorem 1** (named
`Prop`, a hypothesis): some rate `C`, with no number. -/
theorem sphere_three_exists_hasQuantRate (hBG : BourgainGamburdTheorem1) {p : ℕ} (Φ : Fin p → SO 3)
    (halg : ∀ i a b, IsAlgebraic ℤ ((Φ i : Matrix (Fin 3) (Fin 3) ℝ) a b))
    (hdense : Dense ((Subgroup.closure (Set.range Φ) : Subgroup (SO 3)) : Set (SO 3)))
    (hsymm : ∀ i, ∃ j, Φ j = (Φ i)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ HasQuantRate (sphereUniformKernel Φ) (sphereProb 3) C := by
  haveI : NeZero p := ⟨(pos_of_dense_closure_SO3 Φ hdense).ne'⟩
  exact sphereUniformKernel_exists_hasQuantRate (by norm_num) Φ
    (hasNormGap_sphere_three hBG Φ halg hdense hsymm).hasPowContraction

/-- **(4) The six `π/4` rotations of the experiments** (`main.tex:496`), under Bourgain–Gamburd's
eq. (10.2) (`BourgainGamburdNorm`, named `Prop`, a hypothesis): some rate `C`, with no number. The
literature gives no lower bound on this family's gap. -/
theorem r6_exists_hasQuantRate_of_norm (hBG : BourgainGamburdNorm) :
    ∃ C : ℝ, 0 < C ∧ HasQuantRate (sphereUniformKernel r6) (sphereProb 3) C :=
  sphereUniformKernel_exists_hasQuantRate (by norm_num) r6
    (hasNormGap_r6_of_norm hBG).hasPowContraction

/-- (4) The same under Theorem 1 (`BourgainGamburdTheorem1`, the weaker named `Prop`). -/
theorem r6_exists_hasQuantRate (hBG : BourgainGamburdTheorem1) :
    ∃ C : ℝ, 0 < C ∧ HasQuantRate (sphereUniformKernel r6) (sphereProb 3) C :=
  sphere_three_exists_hasQuantRate hBG r6 r6_algebraic r6_dense r6_inv

/-- An estimator family of `S²` (constant rational weights) with a contracting power of its
operator: rate `N₀/(1 − c)`. The contraction is a hypothesis. -/
theorem SphereFamily.hasQuantRate {p : ℕ} {F : SphereFamily p} (hF : F.valid = true) {N₀ : ℕ}
    (hN₀ : 0 < N₀) {c : ℝ} (hc1 : c < 1) (hc : PowContraction (F.op ℝ hF) N₀ c) :
    HasQuantRate (F.kernel hF) (sphereProb 3) (N₀ / (1 - c)) := by
  have he : ∀ i, MeasurePreserving (rotMEquiv (F.rot hF i)) (sphereVolume 3) (sphereVolume 3) :=
    fun i => measurePreserving_rotSphere (F.rot hF i)
  have hT : F.op ℝ hF = markovOp₀ ℝ (fun i => (F.w i : ℝ)) he :=
    markovOp₀_congr _ _ he fun i x => rfl
  rw [hT] at hc
  exact hasQuantRate_egfKernelConst
    (fun h => sphereVolume_univ_ne_zero (n := 3) (by norm_num) (by rw [h]; rfl)) he
    (SphereFamily.w_nonneg hF) (SphereFamily.sum_w hF) hN₀ hc1 hc

/-- The same with no number. -/
theorem SphereFamily.exists_hasQuantRate {p : ℕ} {F : SphereFamily p} (hF : F.valid = true)
    (h : HasPowContraction (F.op ℝ hF)) :
    ∃ C : ℝ, 0 < C ∧ HasQuantRate (F.kernel hF) (sphereProb 3) C := by
  obtain ⟨m, c, hm, hc1, hc⟩ := h
  exact ⟨m / (1 - c), div_pos (Nat.cast_pos.2 hm) (by linarith),
    SphereFamily.hasQuantRate hF hm hc1 hc⟩

/-- **(4) The other gapped `S²` families of the estimator, under Bourgain–Gamburd's Theorem 1**
(named `Prop`, a hypothesis): some rate for each, with no number. R3, W6, `so3Witness`, the V-gates,
the pair `so3Pair` (whose `N₀` is `2`: `‖P₀‖ = 1`), and the exact rounded Haar families
(`haarExact`, never the run's float matrices nor the Haar draws). -/
theorem sphere_families_exist_hasQuantRate (hBG : BourgainGamburdTheorem1) :
    (∃ C : ℝ, 0 < C ∧ HasQuantRate (sphereUniformKernel r3) (sphereProb 3) C) ∧
    (∃ C : ℝ, 0 < C ∧ HasQuantRate (sphereUniformKernel w6) (sphereProb 3) C) ∧
    (∃ C : ℝ, 0 < C ∧ HasQuantRate (sphereUniformKernel so3Witness) (sphereProb 3) C) ∧
    (∃ C : ℝ, 0 < C ∧ HasQuantRate (sphereUniformKernel vGates) (sphereProb 3) C) ∧
    (∃ C : ℝ, 0 < C ∧ HasQuantRate (sphereUniformKernel so3Pair) (sphereProb 3) C) ∧
    (∃ C : ℝ, 0 < C ∧ HasQuantRate (sphHaar2.kernel sphHaar2_valid) (sphereProb 3) C) ∧
    (∃ C : ℝ, 0 < C ∧ HasQuantRate (sphHaar4.kernel sphHaar4_valid) (sphereProb 3) C) ∧
    (∃ C : ℝ, 0 < C ∧ HasQuantRate (sphHaar12.kernel sphHaar12_valid) (sphereProb 3) C) := by
  have two : ∀ {p : ℕ} {F : SphereFamily p} (hF : F.valid = true),
      (∃ c < 1, PowContraction (F.op ℝ hF) 2 c) → HasPowContraction (F.op ℝ hF) :=
    fun hF ⟨c, hc, h⟩ => ⟨2, c, two_pos, hc, h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sphR3_eq.2]
    exact SphereFamily.exists_hasQuantRate _ ((sphR3_bounds ℝ).2.2.2 hBG).1.hasPowContraction
  · rw [← sphW6_eq.2]
    exact SphereFamily.exists_hasQuantRate _ ((sphW6_bounds ℝ).2.2.2 hBG).1.hasPowContraction
  · rw [← sphWitness_eq.2]
    exact SphereFamily.exists_hasQuantRate _ ((sphWitness_bounds ℝ).2.2.2 hBG).1.hasPowContraction
  · exact sphereUniformKernel_exists_hasQuantRate (by norm_num) vGates
      (hasNormGap_vGates hBG).hasPowContraction
  · rw [← sphPair_eq.2]
    exact SphereFamily.exists_hasQuantRate _ (two _ ((sphPair_bounds ℝ).2.2.2 hBG).1)
  · exact SphereFamily.exists_hasQuantRate _ (two _ ((sphHaar2_bounds ℝ).2.2.2 hBG).1)
  · exact SphereFamily.exists_hasQuantRate _ ((sphHaar4_bounds ℝ).2.2.2 hBG).1.hasPowContraction
  · exact SphereFamily.exists_hasQuantRate _ ((sphHaar12_bounds ℝ).2.2.2 hBG).1.hasPowContraction

/-! ## (1) The planned form over the list of gapped families -/

/-- **(1) The ablation's gapped `𝕋²` families, the planned form**: uniform weights, every
translation, all probabilities `F_init ≪ λ`, `F_term ≤ Mλ` with `φ ∈ L²(λ)`, all `ε > 0`: an
ε-flow-matching outflow whose sampler has `𝔼τ ≤ M⌈K log(‖φ‖₂/ε)⌉ + 1 + ε/2` (`IsQuantSampler`
(v)), with `K = N₀/(1 − c)` of the family's certified contraction: for ST2, `N₀ = 2` and
`K = 2/(1 − √(1 − 51/38048))` (not its rational bound `152192/51`); for the others, `N₀ = 1`. No
cited `Prop`. -/
theorem ablation_quantitative_universality (Finit Fterm : Measure (UnitAddTorus (Fin 2)))
    [IsProbabilityMeasure Finit] [IsProbabilityMeasure Fterm] {M : ℝ≥0} (hinit : Finit ≪ volume)
    (hM : Fterm ≤ (M : ℝ≥0∞) • volume) (hL2 : MemLp (densityDiff volume Finit Fterm) 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    let B : ℝ → ℝ≥0∞ := fun K => M * (⌈K * Real.log
      ((eLpNorm (densityDiff volume Finit Fterm) 2 volume).toReal / ε)⌉₊ : ℝ≥0∞)
    (∀ b, HasQuantSampler (torusUniformKernel ablST4.A b) volume Finit Fterm (ENNReal.ofReal ε)
      (B (2640 / 23))) ∧
    (∀ b, HasQuantSampler (torusUniformKernel ablTU4.A b) volume Finit Fterm (ENNReal.ofReal ε)
      (B (2378 / 51))) ∧
    (∀ b, HasQuantSampler (torusUniformKernel ablSanov4.A b) volume Finit Fterm (ENNReal.ofReal ε)
      (B (2 * (2 + Real.sqrt 3)))) ∧
    (∀ b, HasQuantSampler (torusUniformKernel ablST8.A b) volume Finit Fterm (ENNReal.ofReal ε)
      (B (4756 / 51))) ∧
    (∀ b, HasQuantSampler (torusUniformKernel ablST16.A b) volume Finit Fterm (ENNReal.ofReal ε)
      (B (9512 / 51))) ∧
    (∀ b, HasQuantSampler (torusUniformKernel ablM12.A b) volume Finit Fterm (ENNReal.ofReal ε)
      (B (7920 / 23))) ∧
    (∀ b, HasQuantSampler (torusUniformKernel ablSTT.A b) volume Finit Fterm (ENNReal.ofReal ε)
      (B (2378 / 17))) ∧
    (∀ b, HasQuantSampler (torusUniformKernel ablST2.A b) volume Finit Fterm (ENNReal.ofReal ε)
      (B (2 / (1 - Real.sqrt (1 - 51 / 38048))))) :=
  ⟨fun b => (ablST4_hasQuantRate b).ceil Finit Fterm hinit hM hL2 hε,
    fun b => (ablTU4_hasQuantRate b).ceil Finit Fterm hinit hM hL2 hε,
    fun b => (ablSanov4_hasQuantRate b).ceil Finit Fterm hinit hM hL2 hε,
    fun b => (ablST8_hasQuantRate b).ceil Finit Fterm hinit hM hL2 hε,
    fun b => (ablST16_hasQuantRate b).ceil Finit Fterm hinit hM hL2 hε,
    fun b => (ablM12_hasQuantRate b).ceil Finit Fterm hinit hM hL2 hε,
    fun b => (ablSTT_hasQuantRate b).ceil Finit Fterm hinit hM hL2 hε,
    fun b => (ablST2_hasQuantRate b).ceil Finit Fterm hinit hM hL2 hε⟩

/-! ## (2) Worked numbers: `F_init = λ`, `F_term ≤ 10λ`, `ε = 1/100` -/

/-- **Reading a certificate at `ε = 1/100` and budget `10 n`**: `𝔼τ ≤ 10n + 1 + 1/200`, and
truncating at any `t ≥ 1000 n + 100` costs at most `1/100`: `P(τ > t) ≤ 1/100` and
`TV(s_{τ∧t}, F_term) ≤ 2/100`. -/
theorem IsQuantSampler.worked {F : GenerativeFlow S} {lam Finit Fterm : Measure S} {n : ℕ}
    (h : IsQuantSampler F lam Finit Fterm (ENNReal.ofReal (1 / 100)) (n * 10)) :
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂(F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm))
        ≤ ENNReal.ofReal (10 * n + 1 + 1 / 200) ∧
      ∀ t : ℕ, 1000 * n + 100 ≤ t →
        F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm) {ω | (t : ℕ∞) < stopTime ω}
            ≤ ENNReal.ofReal (1 / 100) ∧
          tvDist ((F.pathLaw Finit (virtualTerm F.policy F.outflow Finit Fterm)).map
            (truncatedSample t)) Fterm ≤ ENNReal.ofReal (2 / 100) := by
  obtain ⟨-, -, -, -, h5, -, h7⟩ := h
  have e : ((n : ℝ≥0∞) * 10 + 1 + ENNReal.ofReal (1 / 100) / 2)
      = ENNReal.ofReal (10 * n + 1 + 1 / 200) := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_add (by positivity)
      (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat, mul_comm (10 : ℝ≥0∞),
      show (1 / 200 : ℝ) = 1 / 100 / 2 by norm_num, ENNReal.ofReal_div_of_pos (y := 2) two_pos,
      ENNReal.ofReal_ofNat]
  rw [e] at h5 h7
  refine ⟨h5, fun t ht => ?_⟩
  have ht' : (1000 : ℝ) * n + 100 ≤ t := by exact_mod_cast ht
  have hle : ENNReal.ofReal (10 * n + 1 + 1 / 200) / ((t : ℝ≥0∞) + 1)
      ≤ ENNReal.ofReal (1 / 100) := by
    rw [show (t : ℝ≥0∞) + 1 = ENNReal.ofReal (t + 1) by
      rw [ENNReal.ofReal_add (by positivity) one_pos.le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one], ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨(h7 t).1.trans hle, (h7 t).2.trans ?_⟩
  calc _ ≤ ENNReal.ofReal (1 / 100) + ENNReal.ofReal (1 / 100) := by gcongr
    _ = ENNReal.ofReal (2 / 100) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- For a uniform start and `F_term ≤ 10λ`, `‖φ‖₂ ≤ √(10 − 1) = 3`. -/
theorem norm_densityDiff_le_three (lam : Measure S) [IsProbabilityMeasure lam]
    (Fterm : Measure S) [IsProbabilityMeasure Fterm] (hM : Fterm ≤ (10 : ℝ≥0∞) • lam) :
    MemLp (densityDiff lam lam Fterm) 2 lam ∧
      (eLpNorm (densityDiff lam lam Fterm) 2 lam).toReal ≤ 3 := by
  obtain ⟨h1, h2⟩ := eLpNorm_densityDiff_self_le (M := 10) lam Fterm (by simpa using hM)
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [show ((10 : ℝ≥0) : ℝ) - 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **A worked count for a uniform-weight torus family**: `‖P_b^{N₀}‖ ≤ c` and `3cᵏ ≤ 1/100` give,
with `T + 1 = N₀k` terms, budget `10(T + 1)` at `ε = 1/100`, from the uniform start to any
probability `F_term ≤ 10λ`. -/
theorem TorusFamily.worked {d p : ℕ} [NeZero p] {F : TorusFamily d p} (hF : F.valid = true)
    (hu : ∀ i, F.w i = 1 / p) (b : Fin p → UnitAddTorus (Fin d)) {N₀ : ℕ} (hN₀ : 0 < N₀) {c : ℝ}
    (h : PowContraction (F.op hF b) N₀ c) (k T : ℕ) (hk : 3 * c ^ k ≤ 1 / 100)
    (hT : T + 1 = N₀ * k) (Fterm : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (10 : ℝ≥0∞) • volume) :
    IsQuantSampler (truncatedFlow (torusUniformKernel F.A b) volume 10 T volume Fterm) volume
      volume Fterm (ENNReal.ofReal (1 / 100)) ((T + 1 : ℕ) * 10) := by
  obtain ⟨h1, h2⟩ := norm_densityDiff_le_three volume Fterm hM
  have := isQuantSampler_truncatedFlow (M := 10) (torusUniformKernel F.A b) volume
    (bind_torusUniformKernel (TorusFamily.isUnit_det hF) b) Measure.AbsolutelyContinuous.rfl
    (by simpa using hM) h1 hN₀ (TorusFamily.powContraction_transferOp₀ hF hu b h) h2 k T hk hT
  simpa using this

set_option exponentiation.threshold 1000 in
/-- `3 (2617/2640)^652 ≤ 1/100 < 3 (2617/2640)^651`: with the certified contraction and
`‖φ‖₂ ≤ 3`, `T + 1 = 652` is the least number of terms the bound certifies. -/
theorem worked_count_minimalMoves :
    3 * (1 - 23 / 2640 : ℝ) ^ 652 ≤ 1 / 100 ∧ 1 / 100 < 3 * (1 - 23 / 2640 : ℝ) ^ 651 := by
  constructor <;> norm_num

/-- **(2) The worked numbers on `𝕋²`**: minimal four moves, uniform weights, every translation,
`F_init = λ`, any probability `F_term ≤ 10λ`, `ε = 1/100`. The truncated outflow with
`T + 1 = 652` terms has mass `6520`, defect `≤ 1/100`, `τ < ∞` a.s., `𝔼τ ≤ 6521 + 1/200`,
`TV(s_τ, F_term) ≤ 1/100`; and stopping at any `t_max ≥ 652 100` adds at most `1/100`. -/
theorem minimalMoves_worked (b : Fin 4 → UnitAddTorus (Fin 2))
    (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (10 : ℝ≥0∞) • volume) :
    let π := torusUniformKernel minimalMoves b
    let F := truncatedFlow π volume 10 651 volume Fterm
    let P := F.pathLaw volume (virtualTerm π F.outflow volume Fterm)
    F.outflow ≪ volume ∧ F.outflow Set.univ = 6520 ∧
    initialError π F.outflow volume Fterm Set.univ
      + terminalError π F.outflow volume Fterm Set.univ ≤ ENNReal.ofReal (1 / 100) ∧
    P {ω | stopTime ω = ⊤} = 0 ∧
    ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (6521 + 1 / 200) ∧
    tvDist (P.map sampledState) Fterm ≤ ENNReal.ofReal (1 / 100) ∧
    ∀ t : ℕ, 652100 ≤ t → P {ω | (t : ℕ∞) < stopTime ω} ≤ ENNReal.ofReal (1 / 100) ∧
      tvDist (P.map (truncatedSample t)) Fterm ≤ ENNReal.ofReal (2 / 100) := by
  have h := TorusFamily.worked ablST4_valid (fun _ => by norm_num [ablST4]) b one_pos
    (ablST4_bounds.2.1 b).powContraction_one 652 651 worked_count_minimalMoves.1 rfl Fterm hM
  rw [ablST4_A] at h
  obtain ⟨w1, w2⟩ := h.worked
  obtain ⟨h1, -, h3, h4, -, h6, -⟩ := h
  refine ⟨h1, ?_, h3, h4, w1.trans (le_of_eq (by norm_num)), h6, fun t ht => w2 t (by omega)⟩
  show truncatedOutflow (torusUniformKernel minimalMoves b) volume 10 651 volume Fterm Set.univ = _
  rw [truncatedOutflow_univ _ _ (bind_torusUniformKernel isUnit_det_minimalMoves b) _ _
    (by simpa using hM)]
  norm_num

set_option exponentiation.threshold 1000 in
/-- `8.2222 log 2 ≤ log 300 ≤ 8.23 log 2`, from `2^74 ≤ 300^9` and `300^100 ≤ 2^823`. -/
theorem log_three_hundred_bounds :
    74 / 9 * Real.log 2 ≤ Real.log 300 ∧ Real.log 300 ≤ 823 / 100 * Real.log 2 := by
  constructor
  · have h : Real.log ((2 : ℝ) ^ 74) ≤ Real.log ((300 : ℝ) ^ 9) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  · have h : Real.log ((300 : ℝ) ^ 100) ≤ Real.log ((2 : ℝ) ^ 823) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

/-- **`655` through `log(1/c) ≥ 1 − c`**: the general formula's count at `‖φ‖₂ = 3`, `ε = 1/100` is
`⌈(2640/23) log 300⌉ = 655`, against `652` from `c` itself. -/
theorem ceil_minimalMoves : ⌈(2640 / 23 : ℝ) * Real.log (3 / (1 / 100))⌉₊ = 655 := by
  obtain ⟨h1, h2⟩ := log_three_hundred_bounds
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  rw [show (3 / (1 / 100) : ℝ) = 300 by norm_num, Nat.ceil_eq_iff (by norm_num)]
  constructor
  · norm_num at l1 ⊢; linarith
  · norm_num at l2 ⊢; linarith

set_option exponentiation.threshold 20000 in
/-- ST2's count: `3 √(1 − 51/38048)^8505 ≤ 1/100`, squared to a rational inequality. -/
theorem worked_count_ST2 : 3 * Real.sqrt (1 - 51 / 38048) ^ 8505 ≤ 1 / 100 := by
  have hq : (0 : ℝ) ≤ 1 - 51 / 38048 := by norm_num
  have h2 : (3 * Real.sqrt (1 - 51 / 38048) ^ 8505) ^ 2 ≤ (1 / 100) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm 8505 2, pow_mul, Real.sq_sqrt hq]
    norm_num
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 h2

/-- Sanov4's count: `3 (√3/2)^40 = 3 (3/4)^20 ≤ 1/100`. -/
theorem worked_count_Sanov4 : 3 * (Real.sqrt 3 / 2) ^ 40 ≤ 1 / 100 := by
  rw [show 40 = 2 * 20 from rfl, pow_mul, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

set_option exponentiation.threshold 2000 in
/-- **(2) The same example for every gapped `𝕋²` family**: uniform weights, every translation,
`F_init = λ`, `F_term ≤ 10λ`, `ε = 1/100`. The budget `10 n` with `n = T + 1` terms gives
`𝔼τ ≤ 10n + 1 + 1/200` (`IsQuantSampler.worked`): Sanov4 `n = 40`, TU4 `264`, ST8 `530`, ST4 `652`,
`{(ST)^{±1}, T^{±1}}` `796`, ST16 `1061`, m12 `1962`, ST2 `17010 = 2 · 8505`. -/
theorem ablation_worked (Fterm : Measure (UnitAddTorus (Fin 2))) [IsProbabilityMeasure Fterm]
    (hM : Fterm ≤ (10 : ℝ≥0∞) • volume) :
    let Q : Kernel (UnitAddTorus (Fin 2)) (UnitAddTorus (Fin 2)) → ℕ → Prop := fun π n =>
      HasQuantSampler π volume volume Fterm (ENNReal.ofReal (1 / 100)) (n * 10)
    (∀ b, Q (torusUniformKernel ablSanov4.A b) 40) ∧
    (∀ b, Q (torusUniformKernel ablTU4.A b) 264) ∧
    (∀ b, Q (torusUniformKernel ablST8.A b) 530) ∧
    (∀ b, Q (torusUniformKernel ablST4.A b) 652) ∧
    (∀ b, Q (torusUniformKernel ablSTT.A b) 796) ∧
    (∀ b, Q (torusUniformKernel ablST16.A b) 1061) ∧
    (∀ b, Q (torusUniformKernel ablM12.A b) 1962) ∧
    (∀ b, Q (torusUniformKernel ablST2.A b) 17010) := by
  intro Q
  have mk : ∀ {F : GenerativeFlow (UnitAddTorus (Fin 2))} {n : ℕ},
      IsQuantSampler F volume volume Fterm (ENNReal.ofReal (1 / 100)) (n * 10) → Q F.policy n :=
    fun h => ⟨_, rfl, h⟩
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_⟩
  · exact mk (TorusFamily.worked ablSanov4_valid (fun _ => by norm_num [ablSanov4]) b one_pos
      (ablSanov4_sharp.1 b).powContraction_one 40 39 worked_count_Sanov4 rfl Fterm hM)
  · exact mk (TorusFamily.worked ablTU4_valid (fun _ => by norm_num [ablTU4]) b one_pos
      (ablTU4_bounds.2.1 b).powContraction_one 264 263 (by norm_num) rfl Fterm hM)
  · exact mk (TorusFamily.worked ablST8_valid (fun _ => by norm_num [ablST8]) b one_pos
      (ablST8_bounds.2.1 b).powContraction_one 530 529 (by norm_num) rfl Fterm hM)
  · exact mk (TorusFamily.worked ablST4_valid (fun _ => by norm_num [ablST4]) b one_pos
      (ablST4_bounds.2.1 b).powContraction_one 652 651 (by norm_num) rfl Fterm hM)
  · exact mk (TorusFamily.worked ablSTT_valid (fun _ => by norm_num [ablSTT]) b one_pos
      (ablSTT_bounds.2.1 b).powContraction_one 796 795 (by norm_num) rfl Fterm hM)
  · exact mk (TorusFamily.worked ablST16_valid (fun _ => by norm_num [ablST16]) b one_pos
      (ablST16_bounds.2.1 b).powContraction_one 1061 1060 (by norm_num) rfl Fterm hM)
  · exact mk (TorusFamily.worked ablM12_valid (fun _ => by norm_num [ablM12]) b one_pos
      (ablM12_bounds.2.1 b).powContraction_one 1962 1961 (by norm_num) rfl Fterm hM)
  · exact mk (TorusFamily.worked ablST2_valid (fun _ => by norm_num [ablST2]) b two_pos
      (ablST2_paper b).1 8505 17009 worked_count_ST2 rfl Fterm hM)

/-! ## A policy with no rate -/

/-- **`HasQuantRate` fails for a policy with a non-trivial invariant set** (`π(x, E) = 𝟏_E(x)`,
`0 < λ(E) < 1`), for every constant: from `λ` to `λ(· | E)` every outflow has defect `≥ 1 − λ(E)`.
So the predicate is not satisfied for free. -/
theorem not_hasQuantRate_of_invariant_set {π : Kernel S S} {lam : Measure S}
    [IsProbabilityMeasure lam] {E : Set S} (hE : MeasurableSet E)
    (hπ : ∀ x, π x E = E.indicator 1 x) (h0 : lam E ≠ 0) (h1 : lam E ≠ 1) (K : ℝ) :
    ¬ HasQuantRate π lam K := by
  intro h
  have hlt : lam E < 1 := lt_of_le_of_ne prob_le_one h1
  have hinvtop : (lam E)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 h0
  set Fterm : Measure S := (lam E)⁻¹ • lam.restrict E with hF
  haveI : IsProbabilityMeasure Fterm := ⟨by
    rw [hF, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)⟩
  have hFE : Fterm E = 1 := by
    rw [hF, Measure.smul_apply, Measure.restrict_apply_self, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)
  have hM : Fterm ≤ (((lam E)⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) • lam := by
    rw [ENNReal.coe_toNNReal hinvtop, hF]
    refine Measure.le_iff'.2 fun s => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    gcongr
    exact Measure.restrict_le_self
  have hgap : 0 < 1 - (lam E).toReal := by
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hlt
    rw [ENNReal.toReal_one] at this; linarith
  obtain ⟨F, hFπ, hQ⟩ := h lam Fterm _ Measure.AbsolutelyContinuous.rfl hM
    (eLpNorm_densityDiff_self_le lam Fterm hM).1 ((1 - (lam E).toReal) / 2) (by linarith)
  have herr := hQ.2.2.1
  have hin : inflow F.policy F.outflow E = F.outflow E := by
    rw [inflow, Measure.bind_apply hE F.policy.aemeasurable, hFπ]
    simp_rw [hπ]
    rw [lintegral_indicator_one hE]
  have hsub : Fterm + F.outflow
      ≤ initialError F.policy F.outflow lam Fterm + (lam + inflow F.policy F.outflow) := by
    haveI : IsFiniteMeasure (inflow F.policy F.outflow) := isFiniteMeasure_bind _ _
    exact Measure.sub_le_iff_le_add.1 le_rfl
  have hs := hsub E
  simp only [Measure.add_apply, hFE, hin] at hs
  rw [← add_assoc] at hs
  have hs' : 1 ≤ initialError F.policy F.outflow lam Fterm E + lam E :=
    (ENNReal.add_le_add_iff_right (measure_ne_top _ _)).1 hs
  have hle : initialError F.policy F.outflow lam Fterm E
      ≤ ENNReal.ofReal ((1 - (lam E).toReal) / 2) :=
    ((measure_mono (Set.subset_univ E)).trans le_self_add).trans herr
  have hfin : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((1 - (lam E).toReal) / 2 + (lam E).toReal) := by
    rw [ENNReal.ofReal_add (by linarith) ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact hs'.trans (by gcongr)
  rw [ENNReal.one_le_ofReal] at hfin
  linarith

/-- **An instance among the gapless families**: T2-zero (`{T, T⁻¹}`, translations `0`,
`ablT2Zero_noGap`) has no rate: it preserves the band `{x | |x₁| ≤ 1/4}`, of measure `1/2`. -/
theorem ablT2Zero_not_hasQuantRate (K : ℝ) :
    ¬ HasQuantRate (torusUniformKernel ablT2.A 0) volume K := by
  set I : Set UnitAddCircle := Metric.closedBall 0 (1 / 4) with hI
  have hIm : MeasurableSet I := measurableSet_closedBall
  have hIv : (volume : Measure UnitAddCircle) I = ENNReal.ofReal (1 / 2) := by
    rw [hI, AddCircle.volume_closedBall]; norm_num
  have hmp : MeasurePreserving (fun x : UnitAddTorus (Fin 2) => x 1) volume volume :=
    measurePreserving_eval (fun _ : Fin 2 => (volume : Measure UnitAddCircle)) 1
  have hEv : (volume : Measure (UnitAddTorus (Fin 2)))
      ((fun x : UnitAddTorus (Fin 2) => x 1) ⁻¹' I) = ENNReal.ofReal (1 / 2) := by
    rw [hmp.measure_preimage hIm.nullMeasurableSet, hIv]
  have hE := hmp.measurable hIm
  refine not_hasQuantRate_of_invariant_set hE (fun x => ?_) (by rw [hEv]; simp) (fun h => ?_) K
  · have hfix : ∀ i, torusAffine (ablT2.A i) ((0 : Fin 2 → UnitAddTorus (Fin 2)) i) x 1 = x 1 := by
      intro i
      fin_cases i <;> simp [torusAffine, ablT2, Fin.sum_univ_two]
    rw [(isEGFPolicy_torusUniformKernel two_pos ablT2.A 0).apply_set x hE]
    have hind : ∀ i, ((fun x : UnitAddTorus (Fin 2) => x 1) ⁻¹' I).indicator
        (1 : UnitAddTorus (Fin 2) → ℝ≥0∞)
        (torusAffine (ablT2.A i) ((0 : Fin 2 → UnitAddTorus (Fin 2)) i) x)
        = ((fun x : UnitAddTorus (Fin 2) => x 1) ⁻¹' I).indicator 1 x := fun i => by
      have hiff : torusAffine (ablT2.A i) ((0 : Fin 2 → UnitAddTorus (Fin 2)) i) x
          ∈ (fun x : UnitAddTorus (Fin 2) => x 1) ⁻¹' I
          ↔ x ∈ (fun x : UnitAddTorus (Fin 2) => x 1) ⁻¹' I := by
        show torusAffine _ _ x 1 ∈ I ↔ x 1 ∈ I
        rw [hfix i]
      by_cases hx : x ∈ (fun x : UnitAddTorus (Fin 2) => x 1) ⁻¹' I
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]; rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hiff.1 h))]
    simp_rw [hind]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    norm_num
  · rw [hEv, ← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h
    norm_num at h

end EGF
