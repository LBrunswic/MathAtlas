import EGF.UniversalityErgodic
import EGF.DefEGF
import EGF.InflowNonsingular
import EGF.MixingCriteria

/-!
# Kozlov's facts for EGF policies: an absolutely continuous invariant measure is equivalent, unique and ergodic

`theo:universality_true` — `main.tex:775` (not marked: a strengthening of the corrected form C-29
for EGF policies; the label is marked in `EGF/Universality.lean`; see SCOPE)

> Assume that $\ForwardPolicyStar$ is ergodic on $(\Statespace,\lambda)$ with summable
> $L^2$-mixing coefficients (`main.tex:775`)

> A Markov kernel $\pi$ on $(\Statespace,\lambda)$ is summably $L^2$-mixing if $\pi$ admits an
> invariant measure $\widehat \lambda$ equivalent to $\lambda$ (`main.tex:262`)

v2 (`~/Dropbox/ErgodicGFN arXiv/source/main.tex` at `c48e1dd`, l.903, C-29 applied):

> Let $(\Statespace,\lambda)$ be a measured space with $\lambda$ finite and $\ForwardPolicyStar$ a
> Markov kernel on $\Statespace$ which admits a finite invariant measure $\widehat\lambda$
> equivalent to $\lambda$ for which it is ergodic.

For the forward policy `π(s) = ∑ᵢ αⁱ(s) δ_{Φᵢ(s)}` of an EGF with `λ`-a.e. positive weights and
`λ`-preserving moves with no common non-trivial a.e.-invariant set (`λ ≠ 0` finite), the hypothesis
"a finite invariant `λ̂` equivalent to `λ` for which `π` is ergodic" reduces to "a finite invariant
`λ̂ ≪ λ`, `λ̂ ≠ 0`" (Kozlov's facts, dolgopyat2019invariant [V] §1.1; conze2000marches [V]
Prop. 2.3 for `Γ = ℤ`; the general group of moves is [D], SYNTHESIS Q5, proved here).

## What is proved

| | |
|---|---|
| `IsEGFPolicy.preimage_rnDeriv_pos_ae_eq` | `{dλ̂/dλ > 0}` is a.e.-invariant under every move |
| `IsEGFPolicy.absolutelyContinuous_of_invariant` | **K1**: `λ̂π = λ̂`, `λ̂ ≪ λ`, `λ̂ ≠ 0` (s-finite) ⇒ `λ ≪ λ̂` |
| `IsEGFPolicy.isKernelErgodic_of_ae_pos`, `IsEGFPolicy.isKernelErgodic_of_invariant` | **K2**: `π` is ergodic for `λ` and for `λ̂` |
| `IsEGFPolicy.smul_eq_smul_of_invariant`, `IsEGFPolicy.eq_of_invariant_of_isProbabilityMeasure` | **K3**: two finite invariant `μ, ν ≪ λ` are proportional, `ν(𝒮) μ = μ(𝒮) ν`; two such probabilities are equal |
| `IsEGFPolicy.isUniversalPolicy_of_invariant`, `IsEGFPolicy.exists_equiv_ergodic_iff`, `IsEGFPolicy.isUniversalFamilyEps_of_invariant`, `IsEGFErgodic.isUniversalPolicy_of_invariant_ac`, `IsEGFErgodic.isUniversalFamilyEps_of_invariant_ac` | **K4**: Theorem B.1 (and 3.4) from `λ̂ ≪ λ`, `λ̂ ≠ 0` alone; v2's hypothesis is equivalent to it |
| `IsEGFPolicy.summablyMixing_clause_iff`, `IsEGFPolicy.isSummablyL2Mixing_of_invariant`, `summablyMixing_clause_iff_fails_of_zero` | **K5**: `def:summably_mixing`'s `λ ≪ λ̂` may be replaced by `λ̂ ≠ 0` (for `λ ≠ 0`, which is needed) |
| `IsEGFPolicy.bind_mutuallySingular`, `IsEGFPolicy.bind_lebesgue_parts`, `IsEGFPolicy.bind_singularPart_eq`, `IsEGFPolicy.bind_withDensity_rnDeriv_eq` | **pure types**: the `λ`-singular and `λ`-a.c. parts of a finite invariant `ν` are invariant, as soon as the moves map `λ`-null sets to `λ`-null sets (Barnsley's hypothesis; no measure preservation, no positivity, no ergodicity) |
| `IsEGFPolicy.existsUnique_ac_invariant_prob`, `IsEGFPolicy.isUniversalPolicy_of_not_mutuallySingular`, `IsEGFPolicy.invariant_eq_smul_add_singularPart` | an invariant `ν` with a non-zero a.c. part gives the unique a.c. invariant probability `μ₀`, and `ν = c μ₀ + ν_s` |
| `KozlovCoin.*`, `PureTypes3.*` | non-vacuity: on `Bool`, `λ` uniform, moves `id, not`, weights `(1/2, 1/2)` at `true`, `(3/4, 1/4)` at `false`: `λπ ≠ λ`, `λ̂ = (1/3, 2/3)` the only invariant probability, every K-statement applied (K5's `isSummablyL2Mixing_of_invariant` on the uniform weights); on `Fin 3`, `λ = δ₀`, moves `id, (1 2)`, uniform `ν`: both parts non-zero, `ν = c δ₀ + ν_s` |
| `KozlovConst.counterexample` | K1 fails without measure preservation (the constant move `b ↦ true` on `Bool`) |

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `λ` finite (v2 l.903) | ✓ `[IsFiniteMeasure lam]` (K1–K5); `[SigmaFinite lam]` for the pure types |
| `π` a Markov kernel | ⚠ strengthened: an EGF policy, `IsEGFPolicy π Φ α` (C-27), Markov by `IsEGFPolicy.isMarkovKernel` |
| a finite invariant `λ̂` **equivalent** to `λ` | ⚠ weakened: `λ̂ ≪ λ`, `λ̂ ≠ 0` (K1 gives `λ ≪ λ̂`); K1, K2 for any s-finite `λ̂` |
| `π` ergodic for `λ̂` | ⚠ weakened: proved (K2) |
| added for EGF policies (B.1 is for any kernel) | ⚠ strengthened: `∀ i, MeasurePreserving (Φ i) lam lam` (needed in K1: `KozlovConst.counterexample`); `∀ i, ∀ᵐ s ∂lam, 0 < α i s` (needed in K2, K4: `EGF.ZeroWeight`, C-50, has `λ̂ = λ` and is not universal); no common non-trivial a.e.-invariant set of the moves (`def:egf` of record, `isGroupErgodic_egfGroup_iff`) |
| pure types | `Φᵢ : 𝒮 ≃ᵐ 𝒮` (K1–K5: any measurable maps), `∀ i, lam.map (Φ i).symm ≪ lam` (`λ(A) = 0 ⇒ λ(Φᵢ A) = 0`, Barnsley's hypothesis), `λ` σ-finite, `ν` finite |
| `λ ≠ 0` | ⚠ strengthened, in `exists_equiv_ergodic_iff` and `summablyMixing_clause_iff` only (needed) |

## SCOPE (disclosed)

No `sorry`. Not marked: `theo:universality_true` is certified in its printed form by
`EGF.main_universality`; this file proves, for EGF policies with a.e.-positive weights and
measure-preserving moves with no common non-trivial a.e.-invariant set, that C-29's corrected hypothesis (v2 l.903) is
equivalent, for `λ ≠ 0`, to the existence of a non-zero finite invariant `λ̂ ≪ λ`, a strengthening
of v2 for the
new iteration (DEC-303), anchoring no corrections entry. The three added hypotheses are those of
Kozlov's setting; measure preservation is used (with `λ` finite) to turn the a.e. inclusion
`{h > 0} ⊆ Φᵢ⁻¹{h > 0}` into an a.e. equality. The planner's K5 is false for `λ = 0`
(`summablyMixing_clause_iff_fails_of_zero`), hence `hlam : lam ≠ 0`; it is stated for a finite `λ̂`,
which `def:summably_mixing` does not ask. The pure types
(barnsley1988invariant [P] Thm 1.2(b) with `m = λ`, a proof obligation, proved here) need of the
moves only that they are measurable equivalences mapping `λ`-null sets to `λ`-null sets. The
existence of an invariant probability with a
non-zero a.c. part is a hypothesis of the corollaries. It can fail for an ergodic EGF with weights
bounded below: `EGF.halfCircle_limits` (`EGF/Alpha/Limits.lean`), weights in `[1/3, 2/3]`, every
finite invariant measure singular.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

variable {S : Type*} [MeasurableSpace S] {p : ℕ}

/-! ## K1: an absolutely continuous invariant measure is equivalent to `λ` -/

/-- **The support of `dλ̂/dλ` is a.e.-invariant under every move**: for an EGF policy with
`λ`-a.e. positive weights and `λ`-preserving moves, `λ` finite, and an s-finite invariant
`λ̂ ≪ λ`, the set `{dλ̂/dλ > 0}` is a.e. equal to its preimage under each `Φᵢ`. -/
theorem IsEGFPolicy.preimage_rnDeriv_pos_ae_eq {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S → S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hmp : ∀ i, MeasurePreserving (Φ i) lam lam) (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    {lamHat : Measure S} [SFinite lamHat] (hinv : lamHat.bind π = lamHat) (hac : lamHat ≪ lam)
    (i : Fin p) :
    Φ i ⁻¹' {x | 0 < lamHat.rnDeriv lam x} =ᵐ[lam] {x | 0 < lamHat.rnDeriv lam x} := by
  set h := lamHat.rnDeriv lam with hh
  have hhm : Measurable h := Measure.measurable_rnDeriv _ _
  set P := {x | 0 < h x} with hP
  have hPm : MeasurableSet P := measurableSet_lt measurable_const hhm
  have hwd : lam.withDensity h = lamHat := Measure.withDensity_rnDeriv_eq lamHat lam hac
  -- `λ̂` does not charge `{h = 0}`
  have hZ : lamHat Pᶜ = 0 := by
    rw [← hwd, withDensity_apply _ hPm.compl]
    have h0 : ∀ x ∈ Pᶜ, h x = 0 := fun x hx => by
      have hx' : ¬ 0 < h x := hx
      exact nonpos_iff_eq_zero.mp (not_lt.mp hx')
    calc ∫⁻ x in Pᶜ, h x ∂lam = ∫⁻ _ in Pᶜ, 0 ∂lam := setLIntegral_congr_fun hPm.compl h0
      _ = 0 := lintegral_zero
  -- hence `π(x, {h = 0}) = 0` for `λ̂`-a.e. `x`
  have h1 : ∀ᵐ x ∂lamHat, π x Pᶜ = 0 := by
    have hb : (lamHat.bind π) Pᶜ = 0 := by rw [hinv]; exact hZ
    rw [Measure.bind_apply hPm.compl π.aemeasurable] at hb
    exact (lintegral_eq_zero_iff (π.measurable_coe hPm.compl)).mp hb
  -- the positive weight of the move `Φᵢ` keeps `x` in `P`
  have h2 : ∀ᵐ x ∂lamHat, Φ i x ∈ P := by
    filter_upwards [h1, hac.ae_le (hpos i)] with x hx hαx
    rw [hπ.apply_set x hPm.compl, Finset.sum_eq_zero_iff] at hx
    have hxi := hx i (Finset.mem_univ i)
    by_contra hxP
    rw [Set.indicator_of_mem (show Φ i x ∈ Pᶜ from hxP), Pi.one_apply, mul_one] at hxi
    exact (ENNReal.ofReal_pos.mpr hαx).ne' hxi
  -- so `P ⊆ Φᵢ⁻¹ P` `λ`-a.e.
  have hmeas : MeasurableSet (Φ i ⁻¹' Pᶜ) := (hmp i).measurable hPm.compl
  have h3 : ∀ᵐ x ∂lam, x ∈ P → Φ i x ∈ P := by
    have h0 : lamHat (Φ i ⁻¹' Pᶜ) = 0 := by
      rw [ae_iff] at h2
      exact h2
    rw [← hwd, withDensity_apply _ hmeas, lintegral_eq_zero_iff hhm] at h0
    have h4 := (ae_restrict_iff' hmeas).mp h0
    filter_upwards [h4] with x hx hxP
    by_contra hc
    have hx0 : h x = 0 := hx hc
    have hxP' : 0 < h x := hxP
    rw [hx0] at hxP'
    exact lt_irrefl _ hxP'
  have hle : P ≤ᵐ[lam] Φ i ⁻¹' P := h3
  exact (ae_eq_of_ae_subset_of_measure_ge hle ((hmp i).measure_preimage hPm.nullMeasurableSet).le
    hPm.nullMeasurableSet (measure_ne_top _ _)).symm

/-- **K1 (Kozlov's equivalence, general group of moves)**: for an EGF policy with `λ`-a.e.
positive weights and `λ`-preserving moves with no common non-trivial a.e.-invariant set, `λ`
finite, every non-zero s-finite invariant `λ̂ ≪ λ` is equivalent to `λ`. -/
theorem IsEGFPolicy.absolutelyContinuous_of_invariant {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S → S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hmp : ∀ i, MeasurePreserving (Φ i) lam lam) (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    {lamHat : Measure S} [SFinite lamHat] (hinv : lamHat.bind π = lamHat) (hac : lamHat ≪ lam)
    (hne : lamHat ≠ 0) : lam ≪ lamHat := by
  set h := lamHat.rnDeriv lam with hh
  have hhm : Measurable h := Measure.measurable_rnDeriv _ _
  set P := {x | 0 < h x} with hP
  have hPm : MeasurableSet P := measurableSet_lt measurable_const hhm
  have hwd : lam.withDensity h = lamHat := Measure.withDensity_rnDeriv_eq lamHat lam hac
  rcases herg P hPm (fun i => hπ.preimage_rnDeriv_pos_ae_eq hmp hpos hinv hac i) with h0 | h0
  · -- `λ(P) = 0` would make `λ̂ = 0`
    exfalso
    apply hne
    rw [← hwd, withDensity_eq_zero_iff hhm.aemeasurable]
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    have hx' : h x ≠ 0 := hx
    exact pos_iff_ne_zero.mpr hx'
  · -- `λ(h = 0) = 0`: `λ ≪ h λ = λ̂`
    rw [← hwd]
    refine withDensity_absolutelyContinuous' hhm.aemeasurable ?_
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h0
    have hx' : h x = 0 := not_not.mp hx
    show ¬ 0 < h x
    rw [hx']
    exact lt_irrefl 0

/-! ## K2: the stationary chain is ergodic -/

/-- **An EGF policy with a.e.-positive weights is ergodic** for `μ` as soon as every set
a.e.-invariant under all the moves is null or conull (`IsEGFPolicy.isKernelErgodic` with the
weights positive only `μ`-a.e.; it generalises `EGF/UniversalityErgodic.lean:808`). -/
theorem IsEGFPolicy.isKernelErgodic_of_ae_pos {π : Kernel S S} {Φ : Fin p → S → S}
    {α : Fin p → S → ℝ} (h : IsEGFPolicy π Φ α) {μ : Measure S} (hpos : ∀ i, ∀ᵐ s ∂μ, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[μ] A) → μ A = 0 ∨ μ Aᶜ = 0) :
    IsKernelErgodic π μ := by
  haveI := h.isMarkovKernel
  intro A hA hinv
  have hzero : ∀ x B, MeasurableSet B → π x B = 0 → ∀ i, 0 < α i x → Φ i x ∉ B := by
    intro x B hB h0 i hαi hi
    rw [h.apply_set x hB, Finset.sum_eq_zero_iff] at h0
    have := h0 i (Finset.mem_univ i)
    rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one] at this
    exact (ENNReal.ofReal_pos.mpr hαi).ne' this
  refine herg A hA fun i => ?_
  filter_upwards [hinv, hpos i] with x hx hαx
  apply propext
  change Φ i x ∈ A ↔ x ∈ A
  by_cases hxA : x ∈ A
  · have hc : π x Aᶜ = 0 := by
      rw [prob_compl_eq_one_sub hA, hx, Set.indicator_of_mem hxA, Pi.one_apply, tsub_self]
    exact ⟨fun _ => hxA, fun _ => not_not.mp (hzero x Aᶜ hA.compl hc i hαx)⟩
  · have hc : π x A = 0 := by rw [hx, Set.indicator_of_notMem hxA]
    exact ⟨fun h' => absurd h' (hzero x A hA hc i hαx), fun h' => absurd h' hxA⟩

/-- **K2**: under K1's hypotheses `π` is ergodic for `λ̂`. -/
theorem IsEGFPolicy.isKernelErgodic_of_invariant {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S → S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hmp : ∀ i, MeasurePreserving (Φ i) lam lam) (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    {lamHat : Measure S} [SFinite lamHat] (hinv : lamHat.bind π = lamHat) (hac : lamHat ≪ lam)
    (hne : lamHat ≠ 0) : IsKernelErgodic π lamHat :=
  (isKernelErgodic_congr (hπ.absolutelyContinuous_of_invariant hmp hpos herg hinv hac hne) hac).mp
    (hπ.isKernelErgodic_of_ae_pos hpos herg)

/-! ## K3: uniqueness -/

/-- **K3 (Kozlov's uniqueness)**: two finite invariant measures `μ, ν ≪ λ` of an EGF policy with
a.e.-positive weights and `λ`-preserving ergodic moves are proportional: `ν(𝒮) μ = μ(𝒮) ν`. -/
theorem IsEGFPolicy.smul_eq_smul_of_invariant {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S → S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hmp : ∀ i, MeasurePreserving (Φ i) lam lam) (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : μ.bind π = μ)
    (hν : ν.bind π = ν) (hμl : μ ≪ lam) (hνl : ν ≪ lam) :
    ν Set.univ • μ = μ Set.univ • ν := by
  haveI := hπ.isMarkovKernel
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  by_cases hν0 : ν = 0
  · subst hν0; simp
  have hνμ : ν ≪ μ := hνl.trans (hπ.absolutelyContinuous_of_invariant hmp hpos herg hμ hμl hμ0)
  have herg' : IsKernelErgodic π μ := hπ.isKernelErgodic_of_invariant hmp hpos herg hμ hμl hμ0
  -- the density `z = dν/dμ` is a fixed point of the density action relative to `μ`
  have hzm : Measurable fun s => (ν.rnDeriv μ s).toReal :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hzi : Integrable (fun s => (ν.rnDeriv μ s).toReal) μ := Measure.integrable_toReal_rnDeriv
  have hfix : Markov.densityAction π μ (fun s => (ν.rnDeriv μ s).toReal)
      =ᵐ[μ] fun s => (ν.rnDeriv μ s).toReal := by
    have h1 := Markov.densityAction_toReal_rnDeriv π μ ν hνμ
    rw [hν] at h1
    exact h1
  obtain ⟨c, hc⟩ := Markov.ae_eq_const_of_densityAction_eq π μ hμ herg' hzm hzi hfix
  -- hence `ν = c μ`
  have hνc : ν = ENNReal.ofReal c • μ := by
    rw [← Measure.withDensity_rnDeriv_eq ν μ hνμ, ← withDensity_const]
    apply withDensity_congr_ae
    filter_upwards [hc, Measure.rnDeriv_lt_top ν μ] with s hs hlt
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact congrArg ENNReal.ofReal hs
  rw [hνc, Measure.smul_apply, smul_eq_mul, smul_smul, mul_comm]

/-- **K3 for probabilities**: an invariant probability `≪ λ` is unique. -/
theorem IsEGFPolicy.eq_of_invariant_of_isProbabilityMeasure {lam : Measure S}
    [IsFiniteMeasure lam] {π : Kernel S S} {Φ : Fin p → S → S} {α : Fin p → S → ℝ}
    (hπ : IsEGFPolicy π Φ α) (hmp : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ.bind π = μ)
    (hν : ν.bind π = ν) (hμl : μ ≪ lam) (hνl : ν ≪ lam) : μ = ν := by
  have h := hπ.smul_eq_smul_of_invariant hmp hpos herg hμ hν hμl hνl
  simpa [measure_univ] using h

/-! ## K4: Theorem B.1 from absolute continuity alone -/

/-- **K4 (Theorem B.1 from `λ̂ ≪ λ`)**: an EGF policy with a.e.-positive weights and
`λ`-preserving ergodic moves, `λ` finite, is a universal policy as soon as it has a non-zero
finite invariant `λ̂ ≪ λ`. -/
theorem IsEGFPolicy.isUniversalPolicy_of_invariant {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S → S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hmp : ∀ i, MeasurePreserving (Φ i) lam lam) (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    {lamHat : Measure S} [IsFiniteMeasure lamHat] (hinv : lamHat.bind π = lamHat)
    (hac : lamHat ≪ lam) (hne : lamHat ≠ 0) : IsUniversalPolicy lam π := by
  haveI := hπ.isMarkovKernel
  exact isUniversalPolicy_of_ergodic lam π lamHat hinv hac
    (hπ.absolutelyContinuous_of_invariant hmp hpos herg hinv hac hne)
    (hπ.isKernelErgodic_of_invariant hmp hpos herg hinv hac hne)

/-- **v2's hypothesis of Theorem B.1 (l.903) is the existence of a non-zero finite invariant
`λ̂ ≪ λ`**, for EGF policies with a.e.-positive weights and `λ`-preserving ergodic moves,
`λ ≠ 0` finite. -/
theorem IsEGFPolicy.exists_equiv_ergodic_iff {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S → S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hmp : ∀ i, MeasurePreserving (Φ i) lam lam) (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    (hlam : lam ≠ 0) :
    (∃ lamHat : Measure S, IsFiniteMeasure lamHat ∧ lamHat.bind π = lamHat ∧ lamHat ≪ lam ∧
        lam ≪ lamHat ∧ IsKernelErgodic π lamHat) ↔
      ∃ lamHat : Measure S, IsFiniteMeasure lamHat ∧ lamHat.bind π = lamHat ∧ lamHat ≪ lam ∧
        lamHat ≠ 0 := by
  constructor
  · rintro ⟨lamHat, hfin, hinv, hac, hac', -⟩
    refine ⟨lamHat, hfin, hinv, hac, fun h0 => hlam ?_⟩
    rw [h0] at hac'
    exact Measure.absolutelyContinuous_zero_iff.mp hac'
  · rintro ⟨lamHat, hfin, hinv, hac, hne⟩
    exact ⟨lamHat, hfin, hinv, hac, hπ.absolutelyContinuous_of_invariant hmp hpos herg hinv hac hne,
      hπ.isKernelErgodic_of_invariant hmp hpos herg hinv hac hne⟩

/-- **K4, the family form (Theorem 3.4)**: a family containing `(π, f λ)` for such a policy and
every `f` of a set dense in the non-negative cone of `L²(λ)` is ε-universal. -/
theorem IsEGFPolicy.isUniversalFamilyEps_of_invariant {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S → S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hmp : ∀ i, MeasurePreserving (Φ i) lam lam) (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    {lamHat : Measure S} [IsFiniteMeasure lamHat] (hinv : lamHat.bind π = lamHat)
    (hac : lamHat ≪ lam) (hne : lamHat ≠ 0) (𝓕 : Set (GenerativeFlow S)) (D : Set (S → ℝ))
    (hD : ∀ f ∈ D, ∃ F ∈ 𝓕, F.policy = π ∧
      F.outflow = lam.withDensity fun s => ENNReal.ofReal (f s))
    (hdense : IsDenseNonnegConeL2 lam D) : IsUniversalFamilyEps lam 𝓕 :=
  universality_of_ergodic_family lam 𝓕 π lamHat hinv hac
    (hπ.absolutelyContinuous_of_invariant hmp hpos herg hinv hac hne)
    (hπ.isKernelErgodic_of_invariant hmp hpos herg hinv hac hne) D hD hdense

/-- **K4 for an EGF of record** (`IsEGFErgodic`, DEC-146) with measure-preserving moves and
a.e.-positive weights: a non-zero finite invariant `λ̂ ≪ λ` makes its policy universal. -/
theorem IsEGFErgodic.isUniversalPolicy_of_invariant_ac {lam : Measure S} [IsFiniteMeasure lam]
    {F : GenerativeFlow S} {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ}
    (h : IsEGFErgodic lam F Φ α) (hmp : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind F.policy = lamHat) (hac : lamHat ≪ lam) (hne : lamHat ≠ 0) :
    IsUniversalPolicy lam F.policy :=
  h.policy.isUniversalPolicy_of_invariant hmp hpos h.ergodic_moves hinv hac hne

/-- **K4, family form, for an EGF of record.** -/
theorem IsEGFErgodic.isUniversalFamilyEps_of_invariant_ac {lam : Measure S}
    [IsFiniteMeasure lam] {F₀ : GenerativeFlow S} {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ}
    (h : IsEGFErgodic lam F₀ Φ α) (hmp : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s) {lamHat : Measure S} [IsFiniteMeasure lamHat]
    (hinv : lamHat.bind F₀.policy = lamHat) (hac : lamHat ≪ lam) (hne : lamHat ≠ 0)
    (𝓕 : Set (GenerativeFlow S)) (D : Set (S → ℝ))
    (hD : ∀ f ∈ D, ∃ F ∈ 𝓕, F.policy = F₀.policy ∧
      F.outflow = lam.withDensity fun s => ENNReal.ofReal (f s))
    (hdense : IsDenseNonnegConeL2 lam D) : IsUniversalFamilyEps lam 𝓕 :=
  h.policy.isUniversalFamilyEps_of_invariant hmp hpos h.ergodic_moves hinv hac hne 𝓕 D hD hdense

/-! ## K5: `def:summably_mixing`'s equivalence clause is automatic -/

/-- **K5**: for such a policy, `λ ≠ 0` finite, and a finite `λ̂`, the clause of
`def:summably_mixing` with `λ ≪ λ̂` is the same as with `λ̂ ≠ 0`. -/
theorem IsEGFPolicy.summablyMixing_clause_iff {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S → S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hmp : ∀ i, MeasurePreserving (Φ i) lam lam) (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    (hlam : lam ≠ 0) (lamHat : Measure S) [IsFiniteMeasure lamHat] :
    (lamHat.bind π = lamHat ∧ lamHat ≪ lam ∧ lam ≪ lamHat ∧
        ∑' n, mixingCoeff π lam lamHat n ≠ ∞) ↔
      (lamHat.bind π = lamHat ∧ lamHat ≪ lam ∧ lamHat ≠ 0 ∧
        ∑' n, mixingCoeff π lam lamHat n ≠ ∞) := by
  constructor
  · rintro ⟨hinv, hac, hac', hsum⟩
    refine ⟨hinv, hac, fun h0 => hlam ?_, hsum⟩
    rw [h0] at hac'
    exact Measure.absolutelyContinuous_zero_iff.mp hac'
  · rintro ⟨hinv, hac, hne, hsum⟩
    exact ⟨hinv, hac, hπ.absolutelyContinuous_of_invariant hmp hpos herg hinv hac hne, hsum⟩

/-- **K5, as `IsSummablyL2Mixing`**: a non-zero finite invariant `λ̂ ≪ λ` with summable mixing
coefficients makes such a policy summably `L²`-mixing. -/
theorem IsEGFPolicy.isSummablyL2Mixing_of_invariant {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S → S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π Φ α)
    (hmp : ∀ i, MeasurePreserving (Φ i) lam lam) (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    {lamHat : Measure S} [IsFiniteMeasure lamHat] (hinv : lamHat.bind π = lamHat)
    (hac : lamHat ≪ lam) (hne : lamHat ≠ 0) (hsum : ∑' n, mixingCoeff π lam lamHat n ≠ ∞) :
    IsSummablyL2Mixing π lam :=
  ⟨lamHat, hinv, hac, hπ.absolutelyContinuous_of_invariant hmp hpos herg hinv hac hne, hsum⟩

/-- **K5 needs `λ ≠ 0`**: at `λ = λ̂ = 0` the left clause holds and the right one fails, for any
kernel. -/
theorem summablyMixing_clause_iff_fails_of_zero (π : Kernel S S) :
    ((0 : Measure S).bind π = 0 ∧ (0 : Measure S) ≪ 0 ∧ (0 : Measure S) ≪ 0 ∧
        ∑' n, mixingCoeff π 0 0 n ≠ ∞) ∧
      ¬ ((0 : Measure S).bind π = 0 ∧ (0 : Measure S) ≪ 0 ∧ (0 : Measure S) ≠ 0 ∧
        ∑' n, mixingCoeff π 0 0 n ≠ ∞) := by
  refine ⟨⟨Measure.bind_zero_left _, Measure.AbsolutelyContinuous.rfl,
    Measure.AbsolutelyContinuous.rfl, ?_⟩, fun h => h.2.2.1 rfl⟩
  simp [mixingCoeff]

/-! ## Pure types -/

/-- **The push of a `λ`-singular measure is `λ`-singular**, for an EGF policy whose inverse moves
are nonsingular (`(Φᵢ⁻¹)₊λ ≪ λ`). -/
theorem IsEGFPolicy.bind_mutuallySingular {lam : Measure S} {π : Kernel S S}
    {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π (fun i => Φ i) α)
    (hns : ∀ i, lam.map (Φ i).symm ≪ lam) {s : Measure S} (hs : s ⟂ₘ lam) :
    s.bind π ⟂ₘ lam := by
  obtain ⟨N, hNm, hsN, hlamN⟩ := hs
  -- `s` lives on the `λ`-null set `Nᶜ`, so `sπ` lives on `T = ⋃ᵢ Φᵢ(Nᶜ)`, `λ`-null too
  set T : Set S := ⋃ i, (Φ i).symm ⁻¹' Nᶜ with hT
  have hTm : MeasurableSet T := MeasurableSet.iUnion fun i => (Φ i).symm.measurable hNm.compl
  have hlamT : lam T = 0 := by
    refine measure_iUnion_null fun i => ?_
    have h := hns i hlamN
    rwa [Measure.map_apply (Φ i).symm.measurable hNm.compl] at h
  refine ⟨Tᶜ, hTm.compl, ?_, by rwa [compl_compl]⟩
  rw [Measure.bind_apply hTm.compl π.aemeasurable]
  have hae : ∀ᵐ x ∂s, π x Tᶜ = 0 := by
    have hN : ∀ᵐ x ∂s, x ∈ Nᶜ := by
      rw [ae_iff]
      simpa using hsN
    filter_upwards [hN] with x hx
    rw [hπ.apply_set x hTm.compl]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hxT : (Φ i) x ∈ T := Set.mem_iUnion.mpr ⟨i, by simpa using hx⟩
    rw [Set.indicator_of_notMem (show (Φ i) x ∉ Tᶜ from fun h => h hxT), mul_zero]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- **Pure types** (barnsley1988invariant [P] Thm 1.2(b) with `m = λ`), both parts at once: for an
EGF policy whose moves map `λ`-null sets to `λ`-null sets (`(Φᵢ⁻¹)₊λ ≪ λ`, Barnsley's hypothesis
`m(A) = 0 ⇒ m(wᵢ(A)) = 0`), the `λ`-singular part and the `λ`-absolutely continuous part of a
finite invariant `ν` are invariant. -/
theorem IsEGFPolicy.bind_lebesgue_parts {lam : Measure S} [SigmaFinite lam] {π : Kernel S S}
    {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π (fun i => Φ i) α)
    (hns : ∀ i, lam.map (Φ i).symm ≪ lam) {ν : Measure S} [IsFiniteMeasure ν]
    (hinv : ν.bind π = ν) :
    (ν.singularPart lam).bind π = ν.singularPart lam ∧
      (lam.withDensity (ν.rnDeriv lam)).bind π = lam.withDensity (ν.rnDeriv lam) := by
  haveI := hπ.isMarkovKernel
  set νs := ν.singularPart lam with hνs
  set νa := lam.withDensity (ν.rnDeriv lam) with hνa
  have hdec : ν = νs + νa := Measure.haveLebesgueDecomposition_add ν lam
  haveI : IsFiniteMeasure νa := isFiniteMeasure_of_le ν (Measure.withDensity_rnDeriv_le ν lam)
  set ρ := νa.bind π with hρ
  -- the push of the singular part is singular; split the push of the a.c. part
  have hρdec : ρ = ρ.singularPart lam + lam.withDensity (ρ.rnDeriv lam) :=
    Measure.haveLebesgueDecomposition_add ρ lam
  have hsπ : νs.bind π ⟂ₘ lam :=
    hπ.bind_mutuallySingular hns (Measure.mutuallySingular_singularPart ν lam)
  have hsing : νs.bind π + ρ.singularPart lam ⟂ₘ lam :=
    hsπ.add_left (Measure.mutuallySingular_singularPart ρ lam)
  have hsum : ν = (νs.bind π + ρ.singularPart lam) + lam.withDensity (ρ.rnDeriv lam) := by
    rw [add_assoc, ← hρdec, hρ, ← bind_add_measure, ← hdec, hinv]
  -- uniqueness of the Lebesgue decomposition
  have h1 : νs.bind π + ρ.singularPart lam = νs :=
    Measure.eq_singularPart (Measure.measurable_rnDeriv _ _) hsing hsum
  have h2 : lam.withDensity (ρ.rnDeriv lam) = νa :=
    Measure.eq_withDensity_rnDeriv (Measure.measurable_rnDeriv _ _) hsing hsum
  -- a Markov kernel keeps the mass of `νs`, so `ρ` has no singular part
  have hmass : ρ.singularPart lam = 0 := by
    have h3 := congrArg (fun m : Measure S => m Set.univ) h1
    simp only [Measure.add_apply, bind_univ] at h3
    exact Measure.measure_univ_eq_zero.mp
      ((ENNReal.add_right_inj (measure_ne_top νs Set.univ)).mp (h3.trans (add_zero _).symm))
  refine ⟨by rw [hmass, add_zero] at h1; exact h1, ?_⟩
  rw [hρdec, hmass, zero_add, h2]

/-- **Pure types, the singular part** (barnsley1988invariant [P] Thm 1.2(b) with `m = λ`): for an
EGF policy whose moves map `λ`-null sets to `λ`-null sets, the `λ`-singular part of a finite
invariant `ν` is invariant. -/
theorem IsEGFPolicy.bind_singularPart_eq {lam : Measure S} [SigmaFinite lam] {π : Kernel S S}
    {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ} (hπ : IsEGFPolicy π (fun i => Φ i) α)
    (hns : ∀ i, lam.map (Φ i).symm ≪ lam) {ν : Measure S}
    [IsFiniteMeasure ν] (hinv : ν.bind π = ν) :
    (ν.singularPart lam).bind π = ν.singularPart lam :=
  (hπ.bind_lebesgue_parts hns hinv).1

/-- **Pure types, the absolutely continuous part**: under the same hypothesis, the `λ`-a.c. part
`(dν/dλ) λ` of a finite invariant `ν` is invariant. -/
theorem IsEGFPolicy.bind_withDensity_rnDeriv_eq {lam : Measure S} [SigmaFinite lam]
    {π : Kernel S S} {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ}
    (hπ : IsEGFPolicy π (fun i => Φ i) α)
    (hns : ∀ i, lam.map (Φ i).symm ≪ lam) {ν : Measure S}
    [IsFiniteMeasure ν] (hinv : ν.bind π = ν) :
    (lam.withDensity (ν.rnDeriv lam)).bind π = lam.withDensity (ν.rnDeriv lam) :=
  (hπ.bind_lebesgue_parts hns hinv).2

/-- **An invariant measure with a non-zero a.c. part gives a universal policy**: for an EGF policy
with a.e.-positive weights and `λ`-preserving ergodic moves (measurable equivalences), `λ` finite,
a finite invariant `ν` not singular to `λ` makes `π` universal. -/
theorem IsEGFPolicy.isUniversalPolicy_of_not_mutuallySingular {lam : Measure S}
    [IsFiniteMeasure lam] {π : Kernel S S} {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ}
    (hπ : IsEGFPolicy π (fun i => Φ i) α) (hmp : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    {ν : Measure S} [IsFiniteMeasure ν] (hinv : ν.bind π = ν) (hν : ¬ ν ⟂ₘ lam) :
    IsUniversalPolicy lam π := by
  haveI : IsFiniteMeasure (lam.withDensity (ν.rnDeriv lam)) :=
    isFiniteMeasure_of_le ν (Measure.withDensity_rnDeriv_le ν lam)
  exact hπ.isUniversalPolicy_of_invariant hmp hpos herg
    (hπ.bind_lebesgue_parts (fun i => (nonsingular_of_measurePreserving (hmp i)).2) hinv).2
    (withDensity_absolutelyContinuous _ _)
    (fun h0 => hν ((Measure.withDensity_rnDeriv_eq_zero ν lam).mp h0))

/-- **The unique absolutely continuous invariant probability**: under the same hypotheses, a
finite invariant `ν` not singular to `λ` gives exactly one invariant probability `≪ λ`. -/
theorem IsEGFPolicy.existsUnique_ac_invariant_prob {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ}
    (hπ : IsEGFPolicy π (fun i => Φ i) α) (hmp : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    {ν : Measure S} [IsFiniteMeasure ν] (hinv : ν.bind π = ν) (hν : ¬ ν ⟂ₘ lam) :
    ∃! μ : Measure S, IsProbabilityMeasure μ ∧ μ.bind π = μ ∧ μ ≪ lam := by
  set νa := lam.withDensity (ν.rnDeriv lam) with hνa
  haveI : IsFiniteMeasure νa := isFiniteMeasure_of_le ν (Measure.withDensity_rnDeriv_le ν lam)
  have hinva : νa.bind π = νa :=
    (hπ.bind_lebesgue_parts (fun i => (nonsingular_of_measurePreserving (hmp i)).2) hinv).2
  have hne : νa Set.univ ≠ 0 := fun h0 =>
    hν ((Measure.withDensity_rnDeriv_eq_zero ν lam).mp (Measure.measure_univ_eq_zero.mp h0))
  haveI hprob : IsProbabilityMeasure ((νa Set.univ)⁻¹ • νa) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]⟩
  refine ⟨(νa Set.univ)⁻¹ • νa, ⟨hprob, by rw [Measure.bind_smul, hinva],
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)⟩, ?_⟩
  rintro μ ⟨hμp, hμ, hμl⟩
  exact hπ.eq_of_invariant_of_isProbabilityMeasure hmp hpos herg hμ
    (by rw [Measure.bind_smul, hinva]) hμl
    (Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _))

/-- **Every finite invariant measure is `c μ₀ + ν_s`**: `μ₀` an invariant probability `≪ λ`,
`c` the mass of the a.c. part, `ν_s` the (invariant) singular part. -/
theorem IsEGFPolicy.invariant_eq_smul_add_singularPart {lam : Measure S} [IsFiniteMeasure lam]
    {π : Kernel S S} {Φ : Fin p → S ≃ᵐ S} {α : Fin p → S → ℝ}
    (hπ : IsEGFPolicy π (fun i => Φ i) α) (hmp : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hpos : ∀ i, ∀ᵐ s ∂lam, 0 < α i s)
    (herg : ∀ A, MeasurableSet A → (∀ i, Φ i ⁻¹' A =ᵐ[lam] A) → lam A = 0 ∨ lam Aᶜ = 0)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] (hμ₀ : μ₀.bind π = μ₀) (hμ₀l : μ₀ ≪ lam)
    {ν : Measure S} [IsFiniteMeasure ν] (hinv : ν.bind π = ν) :
    ν = (lam.withDensity (ν.rnDeriv lam)) Set.univ • μ₀ + ν.singularPart lam := by
  set νa := lam.withDensity (ν.rnDeriv lam) with hνa
  haveI : IsFiniteMeasure νa := isFiniteMeasure_of_le ν (Measure.withDensity_rnDeriv_le ν lam)
  have hinva : νa.bind π = νa :=
    (hπ.bind_lebesgue_parts (fun i => (nonsingular_of_measurePreserving (hmp i)).2) hinv).2
  have h := hπ.smul_eq_smul_of_invariant hmp hpos herg hμ₀ hinva hμ₀l
    (withDensity_absolutelyContinuous _ _)
  rw [measure_univ (μ := μ₀), one_smul] at h
  rw [h, add_comm]
  exact Measure.haveLebesgueDecomposition_add ν lam

/-! ## Non-vacuity: a two-state EGF policy whose `λ` is not invariant -/

namespace KozlovCoin

/-- The swap `b ↦ ¬b` of `Bool` as a measurable equivalence. -/
def swapME : Bool ≃ᵐ Bool where
  toFun := not
  invFun := not
  left_inv := Bool.not_not
  right_inv := Bool.not_not
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

/-- The moves `id` and `not`. -/
def moves : Fin 2 → Bool ≃ᵐ Bool := ![MeasurableEquiv.refl Bool, swapME]

theorem moves_zero_apply (b : Bool) : moves 0 b = b := rfl

theorem moves_one_apply (b : Bool) : moves 1 b = !b := rfl

/-- The weights: at `true`, stay `1/2`, switch `1/2`; at `false`, stay `3/4`, switch `1/4`. -/
noncomputable def weights : Fin 2 → Bool → ℝ :=
  ![fun b => if b then 1 / 2 else 3 / 4, fun b => if b then 1 / 2 else 1 / 4]

theorem weights_pos : ∀ i b, 0 < weights i b := by
  rw [Fin.forall_fin_two]
  refine ⟨fun b => ?_, fun b => ?_⟩ <;> cases b <;> norm_num [weights]

theorem weights_sum (b : Bool) : ∑ i, weights i b = 1 := by
  cases b <;> norm_num [weights, Fin.sum_univ_two]

/-- The EGF policy `π(b) = α⁰(b) δ_b + α¹(b) δ_{¬b}`. -/
noncomputable def policy : Kernel Bool Bool :=
  egfKernel (fun i => moves i) weights (fun i => (moves i).measurable)
    (fun _ => measurable_of_countable _)

theorem isEGFPolicy_policy : IsEGFPolicy policy (fun i => moves i) weights :=
  isEGFPolicy_egfKernel _ _ _ _ (fun i b => (weights_pos i b).le) weights_sum

/-- On the uniform `λ` of `Bool`, every point has positive mass: `λ`-a.e. is everywhere. -/
theorem ae_lam_iff {P : Bool → Prop} : (∀ᵐ x ∂Coin.lam, P x) ↔ ∀ x, P x := by
  refine ⟨fun h x => ?_, fun h => ae_of_all _ h⟩
  by_contra hx
  have h1 : Coin.lam {x} ≤ Coin.lam {y | ¬ P y} := measure_mono (Set.singleton_subset_iff.2 hx)
  rw [ae_iff.1 h, Coin.lam_singleton] at h1
  exact (ENNReal.inv_pos.2 (by norm_num)).ne' (le_antisymm h1 (zero_le))

theorem measurePreserving_moves (i : Fin 2) : MeasurePreserving (moves i) Coin.lam Coin.lam := by
  refine ⟨(moves i).measurable, Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply (moves i).measurable (measurableSet_singleton a), Coin.lam_singleton]
  have h : (moves i) ⁻¹' {a} = {(moves i).symm a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => by rw [← h, MeasurableEquiv.symm_apply_apply],
      fun h => by rw [h, MeasurableEquiv.apply_symm_apply]⟩
  rw [h, Coin.lam_singleton]

theorem ergodic_moves : ∀ A, MeasurableSet A → (∀ i, (moves i) ⁻¹' A =ᵐ[Coin.lam] A) →
    Coin.lam A = 0 ∨ Coin.lam Aᶜ = 0 := by
  intro A _ hinv
  have h1 : ∀ b, ((!b) ∈ A ↔ b ∈ A) := fun b => Iff.of_eq (ae_lam_iff.mp (hinv 1) b)
  by_cases ht : true ∈ A
  · right
    have hf : false ∈ A := (h1 false).mp ht
    have hc : Aᶜ = ∅ := by ext b; cases b <;> simp [ht, hf]
    rw [hc, measure_empty]
  · left
    have hf : false ∉ A := fun h => ht ((h1 false).mpr h)
    have hc : A = ∅ := by ext b; cases b <;> simp [ht, hf]
    rw [hc, measure_empty]

theorem hpos : ∀ i, ∀ᵐ s ∂Coin.lam, 0 < weights i s := fun i => ae_of_all _ (weights_pos i)

/-- The density `(2/3, 4/3)` of the invariant probability with respect to `λ`. -/
noncomputable def g : Bool → ℝ := fun b => if b then 2 / 3 else 4 / 3

/-- **The invariant probability** `λ̂ = (1/3) δ_true + (2/3) δ_false`, as `g λ`. -/
noncomputable def lamHat : Measure Bool := Coin.lam.withDensity fun s => ENNReal.ofReal (g s)

instance : IsFiniteMeasure lamHat := Coin.isFiniteMeasure_lam_withDensity g

theorem lamHat_singleton (b : Bool) : lamHat {b} = ENNReal.ofReal (g b) * 2⁻¹ :=
  Coin.lam_withDensity_singleton _ b

instance : IsProbabilityMeasure lamHat := by
  constructor
  rw [lamHat, Coin.lam_withDensity_univ,
    ← ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.one_ne_top]
  simp (disch := finiteness) only [g, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_add,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal', ENNReal.toReal_ofNat,
    ENNReal.toReal_one]
  norm_num

theorem policy_singleton (x b : Bool) :
    policy x {b} = ∑ i, ENNReal.ofReal (weights i x) * ({b} : Set Bool).indicator 1 (moves i x) :=
  isEGFPolicy_policy.apply_set x (measurableSet_singleton b)

/-- **`λ̂` is invariant**: `λ̂π = λ̂`. -/
theorem bind_policy_lamHat : lamHat.bind policy = lamHat := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.bind_apply (measurableSet_singleton b) policy.aemeasurable, lintegral_fintype,
    Fintype.sum_bool, policy_singleton, policy_singleton]
  simp only [lamHat_singleton]
  cases b <;> simp [Fin.sum_univ_two, moves_zero_apply, moves_one_apply, weights, g,
    Set.indicator] <;>
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)] <;>
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofNat] <;>
    norm_num

theorem lamHat_ne_zero : lamHat ≠ 0 := IsProbabilityMeasure.ne_zero lamHat

/-- **`λ` is not invariant**: `(λπ){true} = 3/8 ≠ 1/2`. -/
theorem bind_policy_lam_ne : Coin.lam.bind policy ≠ Coin.lam := by
  intro h
  have h1 : (Coin.lam.bind policy) {true} = Coin.lam {true} := by rw [h]
  rw [Measure.bind_apply (measurableSet_singleton true) policy.aemeasurable, lintegral_fintype,
    Fintype.sum_bool, policy_singleton, policy_singleton] at h1
  simp only [Coin.lam_singleton] at h1
  simp [Fin.sum_univ_two, moves_zero_apply, moves_one_apply, weights, Set.indicator] at h1
  have h2 := congrArg ENNReal.toReal h1
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at h2
  norm_num at h2

/-- `λ̂ ≠ λ`. -/
theorem lamHat_ne_lam : lamHat ≠ Coin.lam := fun h => bind_policy_lam_ne (h ▸ bind_policy_lamHat)

/-- K1 on the instance: `λ ≪ λ̂`. -/
theorem lam_ac_lamHat : Coin.lam ≪ lamHat :=
  isEGFPolicy_policy.absolutelyContinuous_of_invariant measurePreserving_moves hpos ergodic_moves
    bind_policy_lamHat (withDensity_absolutelyContinuous _ _) lamHat_ne_zero

/-- K2 on the instance. -/
theorem isKernelErgodic_lamHat : IsKernelErgodic policy lamHat :=
  isEGFPolicy_policy.isKernelErgodic_of_invariant measurePreserving_moves hpos ergodic_moves
    bind_policy_lamHat (withDensity_absolutelyContinuous _ _) lamHat_ne_zero

/-- K4 on the instance: the policy is universal although `λ` is not invariant. -/
theorem isUniversalPolicy_policy : IsUniversalPolicy Coin.lam policy :=
  isEGFPolicy_policy.isUniversalPolicy_of_invariant measurePreserving_moves hpos ergodic_moves
    bind_policy_lamHat (withDensity_absolutelyContinuous _ _) lamHat_ne_zero

/-- The two-state EGF as a generative flow (outflow `λ`). -/
noncomputable def flow : GenerativeFlow Bool :=
  ⟨policy, Coin.lam, isEGFPolicy_policy.isMarkovKernel, inferInstance⟩

/-- It is an EGF of record (`IsEGFErgodic`, DEC-146). -/
theorem isEGFErgodic_flow : IsEGFErgodic Coin.lam flow moves weights :=
  isEGFErgodic_iff.mpr ⟨isEGFPolicy_policy,
    fun i => nonsingular_of_measurePreserving (measurePreserving_moves i), ergodic_moves⟩

/-- K4 for the EGF of record on the instance. -/
theorem isUniversalPolicy_flow : IsUniversalPolicy Coin.lam flow.policy :=
  isEGFErgodic_flow.isUniversalPolicy_of_invariant_ac measurePreserving_moves hpos
    bind_policy_lamHat (withDensity_absolutelyContinuous _ _) lamHat_ne_zero

/-- K4, family form, on the instance: the fixed-policy family `{π} × L²₊(λ)` is ε-universal. -/
theorem isUniversalFamilyEps_fixedPolicyFamily :
    IsUniversalFamilyEps Coin.lam (fixedPolicyFamily Coin.lam policy) := by
  haveI := isEGFPolicy_policy.isMarkovKernel
  refine isEGFPolicy_policy.isUniversalFamilyEps_of_invariant measurePreserving_moves hpos
    ergodic_moves bind_policy_lamHat (withDensity_absolutelyContinuous _ _) lamHat_ne_zero _
    {f | MemLp f 2 Coin.lam ∧ ∀ s, 0 ≤ f s} (fun f hf => ?_)
    (fun g hg hgnn η hη => ⟨g, ⟨hg, hgnn⟩, hg.1, by simpa using hη⟩)
  haveI : IsFiniteMeasure (Coin.lam.withDensity fun s => ENNReal.ofReal (f s)) :=
    Coin.isFiniteMeasure_lam_withDensity f
  let F : GenerativeFlow Bool :=
    ⟨policy, Coin.lam.withDensity (fun s => ENNReal.ofReal (f s)), inferInstance, inferInstance⟩
  exact ⟨F, ⟨rfl, f, hf.1, hf.2, rfl⟩, rfl, rfl⟩

/-- K5 on the instance (`λ ≠ 0`). -/
theorem summablyMixing_clause_iff_instance :
    (lamHat.bind policy = lamHat ∧ lamHat ≪ Coin.lam ∧ Coin.lam ≪ lamHat ∧
        ∑' n, mixingCoeff policy Coin.lam lamHat n ≠ ∞) ↔
      (lamHat.bind policy = lamHat ∧ lamHat ≪ Coin.lam ∧ lamHat ≠ 0 ∧
        ∑' n, mixingCoeff policy Coin.lam lamHat n ≠ ∞) :=
  isEGFPolicy_policy.summablyMixing_clause_iff measurePreserving_moves hpos ergodic_moves
    (IsProbabilityMeasure.ne_zero Coin.lam) lamHat

/-- `λ̂` is not singular to `λ` (it is `≪ λ` and non-zero). -/
theorem not_lamHat_mutuallySingular : ¬ lamHat ⟂ₘ Coin.lam := fun h =>
  lamHat_ne_zero (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    (withDensity_absolutelyContinuous _ _) h)

/-- The unique a.c. invariant probability of the instance, obtained from `λ̂`. -/
theorem existsUnique_ac_invariant_prob :
    ∃! μ : Measure Bool, IsProbabilityMeasure μ ∧ μ.bind policy = μ ∧ μ ≪ Coin.lam :=
  isEGFPolicy_policy.existsUnique_ac_invariant_prob measurePreserving_moves hpos ergodic_moves
    bind_policy_lamHat not_lamHat_mutuallySingular

/-- The decomposition on the instance, `ν = λ̂`: no singular part. -/
theorem lamHat_decomposition :
    lamHat = (Coin.lam.withDensity (lamHat.rnDeriv Coin.lam)) Set.univ • lamHat +
      lamHat.singularPart Coin.lam :=
  isEGFPolicy_policy.invariant_eq_smul_add_singularPart measurePreserving_moves hpos ergodic_moves
    bind_policy_lamHat (withDensity_absolutelyContinuous _ _) bind_policy_lamHat

/-- K4, family form, for the EGF of record on the instance. -/
theorem isUniversalFamilyEps_flow :
    IsUniversalFamilyEps Coin.lam (fixedPolicyFamily Coin.lam flow.policy) := by
  refine isEGFErgodic_flow.isUniversalFamilyEps_of_invariant_ac measurePreserving_moves hpos
    bind_policy_lamHat (withDensity_absolutelyContinuous _ _) lamHat_ne_zero _
    {f | MemLp f 2 Coin.lam ∧ ∀ s, 0 ≤ f s} (fun f hf => ?_)
    (fun g hg hgnn η hη => ⟨g, ⟨hg, hgnn⟩, hg.1, by simpa using hη⟩)
  haveI : IsFiniteMeasure (Coin.lam.withDensity fun s => ENNReal.ofReal (f s)) :=
    Coin.isFiniteMeasure_lam_withDensity f
  let F : GenerativeFlow Bool :=
    ⟨flow.policy, Coin.lam.withDensity (fun s => ENNReal.ofReal (f s)), inferInstance,
      inferInstance⟩
  exact ⟨F, ⟨rfl, f, hf.1, hf.2, rfl⟩, rfl, rfl⟩

/-- Every measure on `Bool` is `≪ λ` (both points have mass `1/2`). -/
theorem ac_lam (μ : Measure Bool) : μ ≪ Coin.lam := by
  refine Measure.AbsolutelyContinuous.mk fun s _ h0 => ?_
  have hs : s = ∅ := by
    have h1 : ∀ᵐ x ∂Coin.lam, x ∉ s := measure_eq_zero_iff_ae_notMem.mp h0
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    exact ae_lam_iff.mp h1 x
  rw [hs, measure_empty]

/-- K3 on the instance: `λ̂` is the only invariant probability of the policy. -/
theorem eq_lamHat_of_invariant (μ : Measure Bool) [IsProbabilityMeasure μ]
    (hμ : μ.bind policy = μ) : μ = lamHat :=
  isEGFPolicy_policy.eq_of_invariant_of_isProbabilityMeasure measurePreserving_moves hpos
    ergodic_moves hμ bind_policy_lamHat (ac_lam μ) (ac_lam lamHat)

/-- K4's equivalence on the instance: v2's hypothesis of Theorem B.1 holds. -/
theorem exists_equiv_ergodic :
    ∃ lamHat : Measure Bool, IsFiniteMeasure lamHat ∧ lamHat.bind policy = lamHat ∧
      lamHat ≪ Coin.lam ∧ Coin.lam ≪ lamHat ∧ IsKernelErgodic policy lamHat :=
  (isEGFPolicy_policy.exists_equiv_ergodic_iff measurePreserving_moves hpos ergodic_moves
    (IsProbabilityMeasure.ne_zero Coin.lam)).mpr
    ⟨lamHat, inferInstance, bind_policy_lamHat, withDensity_absolutelyContinuous _ _,
      lamHat_ne_zero⟩

/-- The uniform kernel of the moves `id, not` is the resampling kernel `b ↦ λ`. -/
theorem uniformEGFKernel_eq_const : uniformEGFKernel moves = Kernel.const Bool Coin.lam := by
  ext b : 1
  rw [Kernel.const_apply]
  refine Measure.ext_of_singleton fun a => ?_
  rw [(isEGFPolicy_uniformEGFKernel (by norm_num) moves).apply_set b (measurableSet_singleton a),
    Coin.lam_singleton]
  have h2 : ENNReal.ofReal (1 / ((2 : ℕ) : ℝ)) = 2⁻¹ := by
    rw [Nat.cast_ofNat, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [Fin.sum_univ_two, h2]
  cases a <;> cases b <;> simp [moves_zero_apply, moves_one_apply, Set.indicator]

/-- **K5's hypothesis set is inhabited**: the uniform policy of the moves `id, not` has a
non-zero finite invariant `λ̂ ≪ λ` with summable mixing coefficients (from
`isSummablyL2Mixing_const`; `λ̂` is finite by `trivial_of_lamHat_univ_eq_top`). -/
theorem exists_summablyMixing_instance :
    ∃ lamHat : Measure Bool, IsFiniteMeasure lamHat ∧
      lamHat.bind (uniformEGFKernel moves) = lamHat ∧ lamHat ≪ Coin.lam ∧ lamHat ≠ 0 ∧
      ∑' n, mixingCoeff (uniformEGFKernel moves) Coin.lam lamHat n ≠ ∞ := by
  rw [uniformEGFKernel_eq_const]
  obtain ⟨lamHat, hinv, hac, hac', hsum⟩ := isSummablyL2Mixing_const Coin.lam
  have hpos2 : Coin.lam {true} ≠ 0 ∧ Coin.lam {true}ᶜ ≠ 0 := by
    have hc : ({true}ᶜ : Set Bool) = {false} := by ext b; cases b <;> simp
    rw [hc, Coin.lam_singleton, Coin.lam_singleton]
    exact ⟨(ENNReal.inv_pos.2 (by norm_num)).ne', (ENNReal.inv_pos.2 (by norm_num)).ne'⟩
  have hfin : lamHat Set.univ ≠ ∞ := fun htop => by
    rcases trivial_of_lamHat_univ_eq_top _ Coin.lam lamHat hac hsum htop
      (measurableSet_singleton true) with h | h
    · exact hpos2.1 h
    · exact hpos2.2 h
  haveI : IsFiniteMeasure lamHat := ⟨lt_top_iff_ne_top.mpr hfin⟩
  refine ⟨lamHat, inferInstance, hinv, hac, fun h0 => ?_, hsum⟩
  rw [h0] at hac'
  exact IsProbabilityMeasure.ne_zero Coin.lam (Measure.absolutelyContinuous_zero_iff.mp hac')

/-- K5 (`isSummablyL2Mixing_of_invariant`) applied on that instance. -/
theorem isSummablyL2Mixing_uniform : IsSummablyL2Mixing (uniformEGFKernel moves) Coin.lam := by
  obtain ⟨lamHat, hfin, hinv, hac, hne, hsum⟩ := exists_summablyMixing_instance
  exact (isEGFPolicy_uniformEGFKernel (by norm_num) moves).isSummablyL2Mixing_of_invariant
    measurePreserving_moves (fun _ => ae_of_all _ fun _ => by norm_num) ergodic_moves hinv hac hne
    hsum

end KozlovCoin

/-! ## Non-vacuity of the pure types: both parts non-zero -/

namespace PureTypes3

/-- The transposition `(1 2)` of `Fin 3`, which fixes `0`. -/
def swap12 : Fin 3 ≃ᵐ Fin 3 where
  toEquiv := Equiv.swap 1 2
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

/-- The moves `id` and `(1 2)`. -/
def moves : Fin 2 → Fin 3 ≃ᵐ Fin 3 := ![MeasurableEquiv.refl _, swap12]

theorem moves_apply_zero : ∀ i, moves i 0 = 0 := by
  rw [Fin.forall_fin_two]
  exact ⟨rfl, by decide⟩

theorem moves_symm_apply_zero (i : Fin 2) : (moves i).symm 0 = 0 := by
  conv_lhs => rw [← moves_apply_zero i]
  exact MeasurableEquiv.symm_apply_apply _ _

/-- `λ = δ₀`. -/
noncomputable def lam : Measure (Fin 3) := Measure.dirac 0

instance : IsProbabilityMeasure lam := by unfold lam; infer_instance

/-- `ν` uniform on `Fin 3`. -/
noncomputable def nu : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count

theorem nu_singleton (x : Fin 3) : nu {x} = 3⁻¹ := by
  simp [nu]

instance : IsProbabilityMeasure nu := by
  constructor
  rw [nu, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  have h3 : (ENat.card (Fin 3) : ℝ≥0∞) = 3 := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; rfl
  rw [h3, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- The uniform EGF kernel `π(x) = ½ δ_x + ½ δ_{(1 2) x}`. -/
noncomputable def policy : Kernel (Fin 3) (Fin 3) := uniformEGFKernel moves

theorem isEGFPolicy_policy :
    IsEGFPolicy policy (fun i => moves i) (fun _ _ => 1 / ((2 : ℕ) : ℝ)) :=
  isEGFPolicy_uniformEGFKernel (by norm_num) moves

theorem nonsingular (i : Fin 2) : lam.map (moves i) ≪ lam ∧ lam.map (moves i).symm ≪ lam := by
  rw [lam, Measure.map_dirac' (moves i).measurable, Measure.map_dirac' (moves i).symm.measurable,
    moves_apply_zero, moves_symm_apply_zero]
  exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

theorem measurePreserving_nu (i : Fin 2) : MeasurePreserving (moves i) nu nu := by
  refine ⟨(moves i).measurable, Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply (moves i).measurable (measurableSet_singleton a), nu_singleton]
  have h : (moves i) ⁻¹' {a} = {(moves i).symm a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => by rw [← h, MeasurableEquiv.symm_apply_apply],
      fun h => by rw [h, MeasurableEquiv.apply_symm_apply]⟩
  rw [h, nu_singleton]

/-- `ν` is invariant. -/
theorem bind_policy_nu : nu.bind policy = nu :=
  isEGFPolicy_policy.bind_eq_of_uniform measurePreserving_nu

/-- `ν` is not `≪ δ₀`: its singular part is non-zero. -/
theorem singularPart_ne_zero : nu.singularPart lam ≠ 0 := by
  intro h
  have hac := (Measure.singularPart_eq_zero nu lam).mp h
  have h1 : lam {1} = 0 := by simp [lam]
  have h2 := hac h1
  rw [nu_singleton] at h2
  exact (ENNReal.inv_pos.2 (by norm_num)).ne' h2

/-- `ν` is not singular to `δ₀`: its absolutely continuous part is non-zero. -/
theorem acPart_ne_zero : lam.withDensity (nu.rnDeriv lam) ≠ 0 := by
  intro h
  obtain ⟨N, -, hN, hlamN⟩ := (Measure.withDensity_rnDeriv_eq_zero nu lam).mp h
  have h0 : (0 : Fin 3) ∈ N := by
    by_contra h0
    have : lam Nᶜ = 1 := by simp [lam, h0]
    rw [hlamN] at this
    exact zero_ne_one this
  have h1 : nu {0} ≤ nu N := measure_mono (Set.singleton_subset_iff.2 h0)
  rw [hN, nu_singleton] at h1
  exact (ENNReal.inv_pos.2 (by norm_num)).ne' (le_antisymm h1 (zero_le))

/-- **Pure types on the instance**: both parts of `ν` are invariant (both are non-zero:
`singularPart_ne_zero`, `acPart_ne_zero`). -/
theorem pure_types :
    (nu.singularPart lam).bind policy = nu.singularPart lam ∧
      (lam.withDensity (nu.rnDeriv lam)).bind policy = lam.withDensity (nu.rnDeriv lam) :=
  ⟨isEGFPolicy_policy.bind_singularPart_eq (fun i => (nonsingular i).2) bind_policy_nu,
    isEGFPolicy_policy.bind_withDensity_rnDeriv_eq (fun i => (nonsingular i).2) bind_policy_nu⟩

/-- `ν` is not singular to `δ₀`. -/
theorem not_nu_mutuallySingular : ¬ nu ⟂ₘ lam := fun h =>
  acPart_ne_zero ((Measure.withDensity_rnDeriv_eq_zero nu lam).mpr h)

/-- The moves fix `0`, so they preserve `δ₀`. -/
theorem measurePreserving_lam (i : Fin 2) : MeasurePreserving (moves i) lam lam :=
  ⟨(moves i).measurable, by rw [lam, Measure.map_dirac' (moves i).measurable, moves_apply_zero]⟩

/-- Every family of moves is ergodic for a Dirac mass. -/
theorem ergodic_lam : ∀ A, MeasurableSet A → (∀ i, (moves i) ⁻¹' A =ᵐ[lam] A) →
    lam A = 0 ∨ lam Aᶜ = 0 := by
  intro A hA _
  by_cases h0 : (0 : Fin 3) ∈ A
  · right
    rw [lam, Measure.dirac_apply' _ hA.compl]
    simp [h0]
  · left
    rw [lam, Measure.dirac_apply' _ hA]
    simp [h0]

/-- The weights `1/2` are positive. -/
theorem hpos_lam : ∀ (_ : Fin 2), ∀ᵐ _ ∂lam, (0 : ℝ) < 1 / ((2 : ℕ) : ℝ) :=
  fun _ => ae_of_all _ fun _ => by norm_num

/-- `δ₀` is invariant. -/
theorem bind_policy_lam : lam.bind policy = lam :=
  isEGFPolicy_policy.bind_eq_of_uniform measurePreserving_lam

/-- **The decomposition on the instance**: `ν = c δ₀ + ν_s`, `c` the mass of the a.c. part
(`ν_s ≠ 0` by `singularPart_ne_zero`, invariant by `pure_types`; `δ₀` is the unique a.c. invariant
probability by `bind_policy_lam` and `existsUnique_ac_invariant_prob`). -/
theorem nu_decomposition :
    nu = (lam.withDensity (nu.rnDeriv lam)) Set.univ • lam + nu.singularPart lam :=
  isEGFPolicy_policy.invariant_eq_smul_add_singularPart measurePreserving_lam hpos_lam ergodic_lam
    bind_policy_lam Measure.AbsolutelyContinuous.rfl bind_policy_nu

/-- The unique a.c. invariant probability on the instance, obtained from `ν`. -/
theorem existsUnique_ac_invariant_prob :
    ∃! μ : Measure (Fin 3), IsProbabilityMeasure μ ∧ μ.bind policy = μ ∧ μ ≪ lam :=
  isEGFPolicy_policy.existsUnique_ac_invariant_prob measurePreserving_lam hpos_lam ergodic_lam
    bind_policy_nu not_nu_mutuallySingular

/-- The corollary of `ν` gives a universal policy on `(Fin 3, δ₀)`. -/
theorem isUniversalPolicy_policy : IsUniversalPolicy lam policy :=
  isEGFPolicy_policy.isUniversalPolicy_of_not_mutuallySingular measurePreserving_lam hpos_lam
    ergodic_lam bind_policy_nu not_nu_mutuallySingular

end PureTypes3

/-! ## K1 needs measure preservation -/

namespace KozlovConst

/-- One move, the constant map `b ↦ true` of `Bool`: not measure-preserving for the uniform `λ`. -/
def moves : Fin 1 → Bool → Bool := fun _ _ => true

/-- The EGF policy `π(b) = δ_true` of that move, weight `1`. -/
noncomputable def policy : Kernel Bool Bool :=
  egfKernel moves (fun _ _ => 1) (fun _ => measurable_const) (fun _ => measurable_const)

theorem isEGFPolicy_policy : IsEGFPolicy policy moves (fun _ _ => 1) :=
  isEGFPolicy_egfKernel _ _ _ _ (fun _ _ => zero_le_one) (fun _ => by simp)

theorem policy_apply (b : Bool) : policy b = Measure.dirac true := by
  show ∑ i : Fin 1, ENNReal.ofReal 1 • Measure.dirac (moves i b) = _
  simp [moves]

/-- The only sets a.e.-invariant under the move are `∅` and `Bool`. -/
theorem ergodic_moves : ∀ A, MeasurableSet A → (∀ i, moves i ⁻¹' A =ᵐ[Coin.lam] A) →
    Coin.lam A = 0 ∨ Coin.lam Aᶜ = 0 := by
  intro A _ hinv
  have h1 : ∀ b, (true ∈ A ↔ b ∈ A) := fun b => Iff.of_eq (KozlovCoin.ae_lam_iff.mp (hinv 0) b)
  by_cases ht : true ∈ A
  · right
    have hc : Aᶜ = ∅ := by
      ext b
      simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact (h1 b).mp ht
    rw [hc, measure_empty]
  · left
    have hc : A = ∅ := by
      ext b
      simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hb => ht ((h1 b).mpr hb)
    rw [hc, measure_empty]

/-- `δ_true` is invariant. -/
theorem bind_dirac_true : (Measure.dirac true).bind policy = Measure.dirac true := by
  rw [Measure.dirac_bind policy.measurable, policy_apply]

/-- `δ_true ≪ λ`. -/
theorem dirac_true_ac : Measure.dirac true ≪ Coin.lam := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [Measure.dirac_apply' _ hs, Set.indicator_apply_eq_zero]
  intro ht
  have h1 : Coin.lam {true} ≤ Coin.lam s := measure_mono (Set.singleton_subset_iff.2 ht)
  rw [h0, Coin.lam_singleton] at h1
  exact absurd (le_antisymm h1 (zero_le)) (ENNReal.inv_pos.2 (by norm_num)).ne'

/-- `λ` is not `≪ δ_true`. -/
theorem not_lam_ac : ¬ Coin.lam ≪ Measure.dirac true := fun h => by
  have h0 : Measure.dirac true {false} = 0 := by simp
  have h1 := h h0
  rw [Coin.lam_singleton] at h1
  exact (ENNReal.inv_pos.2 (by norm_num)).ne' h1

/-- The move is not measure-preserving. -/
theorem not_measurePreserving : ¬ MeasurePreserving (moves 0) Coin.lam Coin.lam := fun h => by
  have h1 := congrArg (fun m : Measure Bool => m {false}) h.map_eq
  rw [Measure.map_apply h.measurable (measurableSet_singleton false), Coin.lam_singleton] at h1
  have h2 : moves 0 ⁻¹' {false} = ∅ := by ext b; simp [moves]
  rw [h2, measure_empty] at h1
  exact (ENNReal.inv_pos.2 (by norm_num)).ne' h1.symm

/-- **Measure preservation cannot be dropped from K1**: with every other hypothesis of
`IsEGFPolicy.absolutelyContinuous_of_invariant` (an EGF policy, positive weight, no non-trivial
a.e.-invariant set, `λ` finite, a non-zero finite invariant `λ̂ = δ_true ≪ λ`), `λ ≪ λ̂` fails
when the move is not `λ`-preserving. -/
theorem counterexample :
    IsEGFPolicy policy moves (fun _ _ => 1) ∧ (∀ (_ : Fin 1), ∀ᵐ _ ∂Coin.lam, (0 : ℝ) < 1) ∧
      (∀ A, MeasurableSet A → (∀ i, moves i ⁻¹' A =ᵐ[Coin.lam] A) →
        Coin.lam A = 0 ∨ Coin.lam Aᶜ = 0) ∧
      (Measure.dirac true).bind policy = Measure.dirac true ∧ Measure.dirac true ≪ Coin.lam ∧
      Measure.dirac true ≠ 0 ∧ ¬ MeasurePreserving (moves 0) Coin.lam Coin.lam ∧
      ¬ Coin.lam ≪ Measure.dirac true :=
  ⟨isEGFPolicy_policy, fun _ => ae_of_all _ fun _ => one_pos, ergodic_moves, bind_dirac_true,
    dirac_true_ac, IsProbabilityMeasure.ne_zero _, not_measurePreserving, not_lam_ac⟩

end KozlovConst

end EGF
