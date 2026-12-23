import EGF.UniversalFamily
import EGF.SpectralGap.Relations
import EGF.SpectralGap.Bridges
import EGF.SpectralGap.BurgerTorus
import EGF.Quant.Universality

/-!
# No `L^∞` theory for EGF kernels: no uniform mixing rate and no bounded inverse of `I − L` on `L^∞₀`, although the `L²` gap is explicit

`def:universal_family` — `main.tex:249` (statement `main.tex:249–252`)

Target `T-egf-quant-linfty` (DEC-305 (2); SYNTHESIS "Q9–Q11", Q9 "What an `L²` gap does not give:
the `L^∞` side", "For the quantitative Lean plan" B7 (a)–(b)). The label is not marked: see SCOPE.

> On a state space $(\Statespace,\lambda)$, a family of generative flow family is universal if for
> any two distributions $\mu,\nu\ll \lambda$ with bounded density there is a flow
> $(\foutstar,\ForwardPolicyStar)$ in the family that is flow matching for $\Finit=\nu$ and
> $\Fterm=\mu$. (`main.tex:250–251`)

An exact outflow from `ν` to `μ` is a non-negative solution of `(I − L) f_out = dν/dλ − dμ/dλ`,
`L φ = d((φλ)π)/dλ`; with bounded densities, bounding `f_out` from below is an `L^∞` question. This
file proves that the `L²` theory does not answer it.

Notation: `Φ₁, …, Φ_p` measurable bijections preserving the probability `λ`,
`π(x) = ∑ αᵢ(x) δ_{Φᵢx}`, `Pf(x) = ∫ f dπ(x)`, `L` the paper's transfer
`EGF.transfer`, `A_n B = ⋃_w Φ_w(B)` over the words of length `n`,
`d_B(x) = inf {n | x ∈ A_n B}`.

## What is proved (no `sorry`)

| | |
|---|---|
| `HasSmallSets`, `hasSmallSets_of_noAtoms`, `hasSmallSets_unitAddTorus` | the hypothesis `hsmall`, from `NoAtoms` (no such lemma found in Mathlib at the pin), and on `𝕋ᵈ`, `d ≥ 1` |
| `measure_wordImages_le`, `IsEGFPolicy.pow_apply_wordImages`, `IsEGFPolicy.exists_small_pow_eq_one` | (a) `λ(A_n B) ≤ pⁿ λ(B)`, `πⁿ(x, A_n B) = 1` on `B`, any weights |
| `IsEGFPolicy.essSup_tvDist_pow_eq_one`, `IsEGFPolicy.tvDist_pow_eq_one` | (a) `ess sup_x TV(πⁿ(x, ·), λ) = 1` for every `n`; without atoms `TV = 1` at **every** `x` |
| `IsEGFPolicy.one_le_of_linfty_bound`, `IsEGFPolicy.not_exists_linfty_rate` | (a) for `Pⁿ` on `L^∞₀`: every bound is `≥ 1`, no rate, any weights |
| `transfer_egfKernelConst_ae_integral`, `one_le_of_transfer_linfty_bound`, `not_exists_transfer_linfty_rate` | (a) for `Lⁿ`, constant weights: `Lⁿ` is the `n`-step kernel of the **inverse** moves |
| `wordDist`, `wordRamp`, `abs_wordRamp_apply_sub_le`, `integral_wordRamp_le`, `IsEGFPolicy.abs_wordRamp_sub_integral_le`, `abs_wordRamp_sub_transfer_le` | (b) the clipped ramp `(n − d_B)⁺` of a symmetric family, after `brunswic2026universality` Thm 72 (v1 as the knowledge base records it, tier T3); proved here, not a cited input |
| `exists_slow` | (b) the witnesses with no symmetry: the ramp of `{Φᵢ, Φᵢ⁻¹}`, centred |
| `IsEGFPolicy.not_exists_linfty_inverse(_centred)`, `not_exists_transfer_linfty_inverse(_centred)` | (b) `I − P` (any weights) and `I − L` (constant weights) have no bounded inverse on `L^∞₀` |
| `torusUniformKernel_no_linfty_theory`, `minimalMoves_l2_inverse`, **`minimalMoves_l2_gap_no_linfty_theory`** | (c) every torus family with uniform weights, every translation; the minimal four moves on `𝕋²` with `γₙ ≤ (1 − 23/2640)^{2n}` and `‖(I − L₀)⁻¹‖ ≤ 2640/23` beside it (sharper: `1807/94400`, `94400/1807`, by `EGF.minimalMoves_gaps_sharp`, `EGF.HasUniformTorusGap.green`) |
| `LInftyCoin.smallSets_needed` | small sets cannot be dropped (`Bool`, the kernel `Coin.pol` of `EGF/UniversalFamily.lean`) |

## Hypothesis checklist

| roadmap | here |
|---|---|
| `λ` a probability, `Φᵢ` measurable bijections preserving `λ` | ✓ carried; ⚠ weakened to measurable maps in `IsEGFPolicy.tvDist_pow_eq_one` |
| weights measurable, `≥ 0`, sum `1` | ✓ `IsEGFPolicy`; ⚠ constant for the transfer |
| small sets (named) | ✓ `HasSmallSets`, discharged on `𝕋ᵈ`; needed (`LInftyCoin.smallSets_needed`) |
| (b) a symmetric family | ⚠ dropped (`exists_slow`); kept only for the ramp of the family itself |

## SCOPE (disclosed)

The label is not marked: it is certified in `EGF/UniversalFamily.lean` in its corrected form of
record. Nothing here contradicts C-18 (exact flow matching is not implied; `EGF.tvMass_construction`
is ε-truncated): it is confirmed. No bounded `f_init` without exact outflow is produced on `𝕋²`;
that is (c) of the plan's B7, target `T-egf-quant-exact`. For the transfer the weights are constant;
state-dependent weights are covered for `P` only. Bounds and inverses are stated on bounded
measurable mean-zero functions with `eLpNorm · ⊤`, not on `Lp ℝ ⊤`. Nothing is ported from
GFNBounds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Target
`T-egf-quant-linfty` (`papers/egf/programme/roadmap.toml`).
-/

namespace EGF

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-! ## Small sets -/

section SmallSets

variable {X : Type*} [MeasurableSpace X]

/-- **Small sets** (the hypothesis `hsmall`): measurable sets of positive measure, as small as
wanted. It holds for a non-zero finite measure without atoms (`hasSmallSets_of_noAtoms`). -/
def HasSmallSets (lam : Measure X) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ B, MeasurableSet B ∧ 0 < lam B ∧ lam B ≤ δ

/-- The cells of the countable partitions of a countably generated space decrease. -/
theorem countablePartitionSet_succ_subset [MeasurableSpace.CountablyGenerated X] (n : ℕ) (x : X) :
    MeasurableSpace.countablePartitionSet (n + 1) x ⊆
      MeasurableSpace.countablePartitionSet n x := by
  have h := MeasurableSpace.countablePartitionSet_mem (n + 1) x
  have hx := MeasurableSpace.mem_countablePartitionSet (n + 1) x
  rw [MeasurableSpace.countablePartition, memPartition_succ] at h
  obtain ⟨u, hu, h⟩ := h
  have hsub : MeasurableSpace.countablePartitionSet (n + 1) x ⊆ u := by
    rcases h with h | h
    · rw [h]; exact Set.inter_subset_left
    · rw [h]; exact Set.sdiff_subset
  rwa [MeasurableSpace.countablePartitionSet_of_mem hu (hsub hx)]

/-- The cells around `x` shrink to `{x}` when singletons are measurable. -/
theorem iInter_countablePartitionSet [MeasurableSpace.CountablyGenerated X]
    [MeasurableSingletonClass X] (x : X) :
    ⋂ n, MeasurableSpace.countablePartitionSet n x = {x} := by
  refine Set.Subset.antisymm (fun y hy => ?_)
    (Set.singleton_subset_iff.2 (Set.mem_iInter.2 fun n =>
      MeasurableSpace.mem_countablePartitionSet n x))
  rw [Set.mem_iInter] at hy
  have key : ∀ s : Set X, MeasurableSet s → (x ∈ s ↔ y ∈ s) := by
    intro s hs
    rw [← MeasurableSpace.generateFrom_iUnion_countablePartition X] at hs
    induction s, hs using MeasurableSpace.generateFrom_induction with
    | hC t ht _ =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ht
      constructor
      · intro hxt
        rw [← MeasurableSpace.countablePartitionSet_of_mem hn hxt]
        exact hy n
      · intro hyt
        have hne : ¬ Disjoint t (MeasurableSpace.countablePartitionSet n x) :=
          Set.not_disjoint_iff.2 ⟨y, hyt, hy n⟩
        have heq : t = MeasurableSpace.countablePartitionSet n x := by
          by_contra h
          exact hne (MeasurableSpace.disjoint_countablePartition hn
            (MeasurableSpace.countablePartitionSet_mem n x) h)
        rw [heq]
        exact MeasurableSpace.mem_countablePartitionSet n x
    | empty => simp
    | compl t _ ih => simp only [Set.mem_compl_iff, ih]
    | iUnion f _ ih => simp only [Set.mem_iUnion, ih]
  exact ((key {x} (measurableSet_singleton x)).1 rfl)

/-- **`hsmall` from `NoAtoms`**: a non-zero finite measure without atoms on a countably generated
space with measurable singletons (every standard Borel space) has small sets. -/
theorem hasSmallSets_of_noAtoms [MeasurableSpace.CountablyGenerated X] [MeasurableSingletonClass X]
    (lam : Measure X) [IsFiniteMeasure lam] [NoAtoms lam] (hlam : lam ≠ 0) : HasSmallSets lam := by
  intro δ hδ
  set N : Set X := ⋃ n, ⋃ s ∈ {s | s ∈ MeasurableSpace.countablePartition X n ∧ lam s = 0}, s
    with hN
  have hN0 : lam N = 0 := by
    refine measure_iUnion_null fun n => ?_
    refine (measure_biUnion_null_iff ?_).2 fun s hs => hs.2
    exact ((MeasurableSpace.finite_countablePartition X n).subset fun s hs => hs.1).countable
  obtain ⟨x, hx⟩ : ∃ x, x ∉ N := by
    by_contra h
    simp only [not_exists, not_not] at h
    rw [Set.eq_univ_of_forall h] at hN0
    exact hlam (Measure.measure_univ_eq_zero.1 hN0)
  have hpos : ∀ n, 0 < lam (MeasurableSpace.countablePartitionSet n x) := fun n => by
    refine pos_iff_ne_zero.2 fun h0 => hx ?_
    exact Set.mem_iUnion.2 ⟨n, Set.mem_biUnion
      (show _ ∈ {s | s ∈ MeasurableSpace.countablePartition X n ∧ lam s = 0} from
        ⟨MeasurableSpace.countablePartitionSet_mem n x, h0⟩)
      (MeasurableSpace.mem_countablePartitionSet n x)⟩
  have hanti : Antitone fun n => MeasurableSpace.countablePartitionSet n x :=
    antitone_nat_of_succ_le fun n => countablePartitionSet_succ_subset n x
  have hlim := tendsto_measure_iInter_atTop (μ := lam)
    (fun n => (MeasurableSpace.measurableSet_countablePartitionSet n x).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [iInter_countablePartitionSet, measure_singleton] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  exact ⟨_, MeasurableSpace.measurableSet_countablePartitionSet n x, hpos n, hn.le⟩

end SmallSets

/-! ## The images of a set under the words, the word distance and the clipped ramp -/

section Words

variable {X : Type*} [MeasurableSpace X] {ι : Type*} (Φ : ι → X ≃ᵐ X)

/-- **`A_n B = ⋃_w Φ_w(B)`**, the union of the images of `B` under the words of length `n`. -/
def wordImages (n : ℕ) (B : Set X) : Set X := ⋃ w : Fin n → ι, wordEquiv Φ n w '' B

variable {Φ}

theorem mem_wordImages {n : ℕ} {B : Set X} {y : X} :
    y ∈ wordImages Φ n B ↔ ∃ w : Fin n → ι, ∃ x ∈ B, wordMap (fun i => ⇑(Φ i)) n w x = y := by
  simp only [wordImages, Set.mem_iUnion, Set.mem_image, coe_wordEquiv]

/-- `A_0 B = B`. -/
theorem wordImages_zero (B : Set X) : wordImages Φ 0 B = B := by
  ext y
  simp [mem_wordImages, wordMap]

omit [MeasurableSpace X] in
/-- A word followed by one more letter is a word. -/
theorem exists_wordMap_append (Ψ : ι → X → X) (i : ι) (n : ℕ) (w : Fin n → ι) :
    ∃ w' : Fin (n + 1) → ι, wordMap Ψ (n + 1) w' = Ψ i ∘ wordMap Ψ n w := by
  induction n with
  | zero => exact ⟨fun _ => i, rfl⟩
  | succ n ih =>
    obtain ⟨w'', h⟩ := ih (Fin.tail w)
    refine ⟨Fin.cons (w 0) w'', ?_⟩
    rw [wordMap, Fin.tail_cons, Fin.cons_zero, h]
    rfl

/-- `Φᵢ(A_n B) ⊆ A_{n+1} B`. -/
theorem apply_mem_wordImages_succ {n : ℕ} {B : Set X} {x : X} (hx : x ∈ wordImages Φ n B) (i : ι) :
    Φ i x ∈ wordImages Φ (n + 1) B := by
  obtain ⟨w, z, hz, rfl⟩ := mem_wordImages.1 hx
  obtain ⟨w', h⟩ := exists_wordMap_append (fun i => ⇑(Φ i)) i n w
  exact mem_wordImages.2 ⟨w', z, hz, by rw [h]; rfl⟩

theorem measurableSet_wordImages [Finite ι] (n : ℕ) {B : Set X} (hB : MeasurableSet B) :
    MeasurableSet (wordImages Φ n B) :=
  MeasurableSet.iUnion fun w => (wordEquiv Φ n w).measurableSet_image.2 hB

/-- **`λ(A_n B) ≤ pⁿ λ(B)`** for `p` moves preserving `λ`. -/
theorem measure_wordImages_le [Fintype ι] {lam : Measure X}
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (n : ℕ) (B : Set X) :
    lam (wordImages Φ n B) ≤ (Fintype.card ι : ℝ≥0∞) ^ n * lam B := by
  have himg : ∀ w : Fin n → ι, lam (wordEquiv Φ n w '' B) = lam B := fun w => by
    rw [MeasurableEquiv.image_eq_preimage_symm]
    exact (MeasurePreserving.symm _ (measurePreserving_wordEquiv hΦ n w)).measure_preimage_equiv B
  calc lam (wordImages Φ n B) ≤ ∑ w : Fin n → ι, lam (wordEquiv Φ n w '' B) :=
        measure_iUnion_fintype_le _ _
    _ = (Fintype.card ι : ℝ≥0∞) ^ n * lam B := by
        simp_rw [himg]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow]

variable (Φ)

/-- **The word distance to `B`**, `d_B(x) = inf {n | x ∈ A_n B} ∈ ℕ∞`. -/
def wordDist (B : Set X) (x : X) : ℕ∞ := ⨅ (n : ℕ) (_ : x ∈ wordImages Φ n B), (n : ℕ∞)

/-- **The clipped ramp** `f_n = (n − d_B)⁺ ∈ [0, n]`, after `brunswic2026universality` Thm 72 as the
knowledge base records its v1 (tier T3); every property used is proved here, none is cited as an
input. -/
def wordRamp (B : Set X) (n : ℕ) (x : X) : ℝ := (((n : ℕ∞) - wordDist Φ B x).toNat : ℝ)

variable {Φ}

theorem wordDist_le_of_mem {B : Set X} {n : ℕ} {x : X} (hx : x ∈ wordImages Φ n B) :
    wordDist Φ B x ≤ n := iInf₂_le (f := fun (n : ℕ) (_ : x ∈ wordImages Φ n B) => (n : ℕ∞)) n hx

theorem wordDist_lt_iff {B : Set X} {k : ℕ} {x : X} :
    wordDist Φ B x < k ↔ ∃ j < k, x ∈ wordImages Φ j B := by
  simp only [wordDist, iInf_lt_iff, Nat.cast_lt, exists_prop]
  exact ⟨fun ⟨j, h1, h2⟩ => ⟨j, h2, h1⟩, fun ⟨j, h1, h2⟩ => ⟨j, h2, h1⟩⟩

/-- `d_B = 0` on `B`. -/
theorem wordDist_eq_zero {B : Set X} {x : X} (hx : x ∈ B) : wordDist Φ B x = 0 := by
  have h := wordDist_le_of_mem (Φ := Φ) (n := 0) (by rwa [wordImages_zero])
  simpa using h

/-- `d_B(Φᵢ x) ≤ d_B(x) + 1`. -/
theorem wordDist_apply_le (B : Set X) (i : ι) (x : X) :
    wordDist Φ B (Φ i x) ≤ wordDist Φ B x + 1 := by
  induction h : wordDist Φ B x using ENat.recTopCoe with
  | top => simp
  | coe m =>
    have hlt : wordDist Φ B x < ((m + 1 : ℕ) : ℕ∞) := by
      rw [h]; exact_mod_cast Nat.lt_succ_self m
    obtain ⟨j, hj, hx⟩ := wordDist_lt_iff.1 hlt
    refine (wordDist_le_of_mem (apply_mem_wordImages_succ hx i)).trans ?_
    exact_mod_cast hj

/-- `d_B(x) ≤ d_B(Φᵢ x) + 1` for a symmetric family. -/
theorem wordDist_le_apply {bar : ι → ι} (hbar : ∀ i x, Φ (bar i) x = (Φ i).symm x) (B : Set X)
    (i : ι) (x : X) : wordDist Φ B x ≤ wordDist Φ B (Φ i x) + 1 := by
  have h := wordDist_apply_le (Φ := Φ) B (bar i) (Φ i x)
  rwa [hbar, MeasurableEquiv.symm_apply_apply] at h

theorem measurable_wordDist [Finite ι] {B : Set X} (hB : MeasurableSet B) :
    Measurable (wordDist Φ B) := by
  have hlt : ∀ k : ℕ, MeasurableSet {x | wordDist Φ B x < k} := fun k => by
    have h : {x | wordDist Φ B x < k} = ⋃ j ∈ Finset.range k, wordImages Φ j B := by
      ext x
      simp only [Set.mem_setOf_eq, wordDist_lt_iff, Set.mem_iUnion, Finset.mem_range, exists_prop]
    rw [h]
    exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_wordImages j hB
  refine measurable_to_countable' fun a => ?_
  induction a using ENat.recTopCoe with
  | top =>
    have h : wordDist Φ B ⁻¹' {⊤} = (⋃ k : ℕ, {x | wordDist Φ B x < k})ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_setOf_eq, not_exists, not_lt]
      exact ⟨fun h k => h ▸ le_top, fun h => ENat.eq_top_iff_forall_ge.2 h⟩
    rw [h]
    exact (MeasurableSet.iUnion hlt).compl
  | coe m =>
    have h : wordDist Φ B ⁻¹' {(m : ℕ∞)} =
        {x | wordDist Φ B x < (m + 1 : ℕ)} \ {x | wordDist Φ B x < m} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_setOf_eq, not_lt,
        Nat.cast_add, Nat.cast_one, ENat.lt_coe_add_one_iff]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
    rw [h]
    exact (hlt _).diff (hlt _)

theorem measurable_wordRamp [Finite ι] {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    Measurable (wordRamp Φ B n) :=
  (Measurable.of_discrete (f := fun d : ℕ∞ => (((n : ℕ∞) - d).toNat : ℝ))).comp
    (measurable_wordDist hB)

theorem wordRamp_nonneg (B : Set X) (n : ℕ) (x : X) : 0 ≤ wordRamp Φ B n x := Nat.cast_nonneg _

theorem wordRamp_le (B : Set X) (n : ℕ) (x : X) : wordRamp Φ B n x ≤ n := by
  rw [wordRamp, Nat.cast_le]
  exact ENat.toNat_le_of_le_coe tsub_le_self

/-- `f_n = n` on `B`. -/
theorem wordRamp_eq {B : Set X} (n : ℕ) {x : X} (hx : x ∈ B) : wordRamp Φ B n x = n := by
  rw [wordRamp, wordDist_eq_zero hx, tsub_zero, ENat.toNat_coe]

/-- `f_n` vanishes off `⋃_{k<n} A_k B`. -/
theorem wordRamp_eq_zero {B : Set X} {n : ℕ} {x : X}
    (hx : x ∉ ⋃ k ∈ Finset.range n, wordImages Φ k B) : wordRamp Φ B n x = 0 := by
  have h : (n : ℕ∞) ≤ wordDist Φ B x := by
    refine not_lt.1 fun hlt => hx ?_
    obtain ⟨j, hj, hxj⟩ := wordDist_lt_iff.1 hlt
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) hxj
  rw [wordRamp, tsub_eq_zero_of_le h]
  simp

/-- The ramp is `1`-Lipschitz in the word distance. -/
theorem abs_wordRamp_sub_le {B : Set X} {n : ℕ} {x y : X}
    (h1 : wordDist Φ B y ≤ wordDist Φ B x + 1) (h2 : wordDist Φ B x ≤ wordDist Φ B y + 1) :
    |wordRamp Φ B n y - wordRamp Φ B n x| ≤ 1 := by
  unfold wordRamp
  generalize wordDist Φ B y = a at *
  generalize wordDist Φ B x = b at *
  induction a using ENat.recTopCoe with
  | top =>
    have : b = ⊤ := by
      by_contra hb
      obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 hb
      exact absurd h1 (by rw [top_le_iff]; exact_mod_cast ENat.coe_ne_top (m + 1))
    simp [this]
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => exact absurd h2 (by rw [top_le_iff]; exact_mod_cast ENat.coe_ne_top (a + 1))
    | coe b =>
      rw [← ENat.coe_sub, ← ENat.coe_sub, ENat.toNat_coe, ENat.toNat_coe]
      have h1' : a ≤ b + 1 := by exact_mod_cast h1
      have h2' : b ≤ a + 1 := by exact_mod_cast h2
      have e1 : n - a ≤ (n - b) + 1 := by omega
      have e2 : n - b ≤ (n - a) + 1 := by omega
      have e1' : ((n - a : ℕ) : ℝ) ≤ (n - b : ℕ) + 1 := by exact_mod_cast e1
      have e2' : ((n - b : ℕ) : ℝ) ≤ (n - a : ℕ) + 1 := by exact_mod_cast e2
      rw [abs_le]
      constructor <;> linarith

/-- **`|f_n(Φᵢ x) − f_n(x)| ≤ 1`** for a symmetric family. -/
theorem abs_wordRamp_apply_sub_le {bar : ι → ι} (hbar : ∀ i x, Φ (bar i) x = (Φ i).symm x)
    (B : Set X) (n : ℕ) (i : ι) (x : X) :
    |wordRamp Φ B n (Φ i x) - wordRamp Φ B n x| ≤ 1 :=
  abs_wordRamp_sub_le (wordDist_apply_le B i x) (wordDist_le_apply hbar B i x)

/-- **`∫ f_n dλ ≤ n (∑_{k<n} pᵏ) λ(B)`**. -/
theorem integral_wordRamp_le [Fintype ι] {lam : Measure X} [IsFiniteMeasure lam]
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    ∫ x, wordRamp Φ B n x ∂lam
      ≤ n * (∑ k ∈ Finset.range n, (Fintype.card ι : ℝ) ^ k) * lam.real B := by
  set U : Set X := ⋃ k ∈ Finset.range n, wordImages Φ k B with hU
  have hUm : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun k _ => measurableSet_wordImages k hB
  have hle : ∀ x, wordRamp Φ B n x ≤ U.indicator (fun _ => (n : ℝ)) x := fun x => by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]; exact wordRamp_le B n x
    · rw [Set.indicator_of_notMem hx, wordRamp_eq_zero hx]
  have hUle : lam.real U ≤ (∑ k ∈ Finset.range n, (Fintype.card ι : ℝ) ^ k) * lam.real B := by
    rw [Finset.sum_mul]
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) (measure_ne_top lam B))
      (measure_wordImages_le hΦ k B)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h
  calc ∫ x, wordRamp Φ B n x ∂lam ≤ ∫ x, U.indicator (fun _ => (n : ℝ)) x ∂lam :=
        integral_mono_of_nonneg (ae_of_all _ (wordRamp_nonneg B n))
          ((integrable_const _).indicator hUm) (ae_of_all _ hle)
    _ = n * lam.real U := by
        rw [integral_indicator_const _ hUm, smul_eq_mul, mul_comm]
    _ ≤ _ := by rw [mul_assoc]; gcongr

end Words

/-! ## `L^∞` bookkeeping -/

section Sup

variable {X : Type*} [MeasurableSpace X] {lam : Measure X}

/-- A lower bound on a set of positive measure is a lower bound of the `L^∞` norm. -/
theorem ofReal_le_eLpNorm_top {E : Set X} (hE : 0 < lam E) {f : X → ℝ} {c : ℝ}
    (h : ∀ x ∈ E, c ≤ |f x|) : ENNReal.ofReal c ≤ eLpNorm f ⊤ lam := by
  rw [eLpNorm_exponent_top]
  obtain ⟨x, hxE, hx⟩ : ∃ x ∈ E, ‖f x‖ₑ ≤ eLpNormEssSup f lam := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    exact hE.ne' (measure_mono_null hcon (ae_iff.1 (enorm_ae_le_eLpNormEssSup f lam)))
  refine le_trans ?_ hx
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h x hxE)

theorem eLpNorm_top_le_ofReal {f : X → ℝ} {c : ℝ} (h : ∀ᵐ x ∂lam, |f x| ≤ c) :
    eLpNorm f ⊤ lam ≤ ENNReal.ofReal c := by
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound h

theorem integrable_of_abs_le [IsFiniteMeasure lam] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (h : ∀ x, |f x| ≤ M) : Integrable f lam :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ h)

end Sup

/-! ## (b) The witnesses: slow mean-zero functions of large sup norm -/

section Slow

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι] {Φ : ι → X ≃ᵐ X} {lam : Measure X}

/-- The centred ramp of a symmetric family. -/
theorem exists_slow_of_symmetric [IsProbabilityMeasure lam]
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    {bar : ι → ι} (hbar : ∀ i x, Φ (bar i) x = (Φ i).symm x) (hsmall : HasSmallSets lam) (n : ℕ) :
    ∃ φ : X → ℝ, Measurable φ ∧ (∃ M, ∀ x, |φ x| ≤ M) ∧ ∫ x, φ x ∂lam = 0 ∧
      (n : ℝ≥0∞) ≤ eLpNorm φ ⊤ lam ∧ ∀ i x, |φ (Φ i x) - φ x| ≤ 1 := by
  set c : ℝ := (n + 1 : ℕ) * ∑ k ∈ Finset.range (n + 1), (Fintype.card ι : ℝ) ^ k with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨B, hB, hBpos, hBle⟩ := hsmall (ENNReal.ofReal (1 / (c + 1)))
    (ENNReal.ofReal_pos.2 (by positivity))
  have hBr : lam.real B ≤ 1 / (c + 1) := ENNReal.toReal_le_of_le_ofReal (by positivity) hBle
  set f := wordRamp Φ B (n + 1) with hf
  have hfm : Measurable f := measurable_wordRamp hB _
  have hfa : ∀ x, |f x| ≤ (n + 1 : ℕ) := fun x => by
    rw [abs_of_nonneg (wordRamp_nonneg B _ x)]; exact wordRamp_le B _ x
  have hfi : Integrable f lam := integrable_of_abs_le hfm hfa
  have hI1 : ∫ x, f x ∂lam ≤ 1 := by
    refine (integral_wordRamp_le hΦ hB (n + 1)).trans ?_
    calc c * lam.real B ≤ c * (1 / (c + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  refine ⟨fun x => f x - ∫ y, f y ∂lam, hfm.sub_const _,
    ⟨(n + 1 : ℕ) + |∫ y, f y ∂lam|, fun x => (abs_sub _ _).trans (by gcongr; exact hfa x)⟩, ?_, ?_,
    fun i x => ?_⟩
  · rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  · rw [← ENNReal.ofReal_natCast]
    refine ofReal_le_eLpNorm_top hBpos fun x hx => le_trans ?_ (le_abs_self _)
    rw [hf, wordRamp_eq _ hx, ← hf]
    push_cast
    linarith
  · rw [sub_sub_sub_cancel_right]
    exact abs_wordRamp_apply_sub_le hbar B _ i x

/-- **(b), the witnesses, no symmetry needed**: for finitely many `λ`-preserving moves on a
probability with small sets, and every `n`, a bounded measurable mean-zero `φ` with `‖φ‖_∞ ≥ n`
that moves by at most `1` along every `Φᵢ` and every `Φᵢ⁻¹` (the ramp of the family
`{Φᵢ, Φᵢ⁻¹}`). -/
theorem exists_slow [IsProbabilityMeasure lam] (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hsmall : HasSmallSets lam) (n : ℕ) :
    ∃ φ : X → ℝ, Measurable φ ∧ (∃ M, ∀ x, |φ x| ≤ M) ∧ ∫ x, φ x ∂lam = 0 ∧
      (n : ℝ≥0∞) ≤ eLpNorm φ ⊤ lam ∧ (∀ i x, |φ (Φ i x) - φ x| ≤ 1) ∧
      ∀ i x, |φ ((Φ i).symm x) - φ x| ≤ 1 := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_slow_of_symmetric (lam := lam)
    (Φ := Sum.elim Φ fun i => (Φ i).symm) (bar := Sum.swap)
    (by rintro (i | i)
        · exact hΦ i
        · exact MeasurePreserving.symm (Φ i) (hΦ i))
    (by rintro (i | i) x <;> rfl) hsmall n
  exact ⟨φ, h1, h2, h3, h4, fun i x => h5 (Sum.inl i) x, fun i x => h5 (Sum.inr i) x⟩

end Slow

/-! ## The `n`-step kernel is carried by the images of the words -/

section Kernel

variable {X : Type*} [MeasurableSpace X] {p : ℕ} {π : Kernel X X} {α : Fin p → X → ℝ}

/-- `∫ f dπ(x) = ∑ᵢ αᵢ(x) f(Φᵢ x)` for a measurable `f` and every `x`, no singleton
class. This is the inner step `hstrong` of `IsEGFPolicy.integral_ae_eq_sum`
(`EGF/Alpha/Invariance.lean:535`) and of `IsEGFPolicy.kernelIntegral_ae_eq_sum`
(`EGF/Alpha/Dirichlet.lean:324`), whose statements are almost everywhere. -/
theorem IsEGFPolicy.integral_eq_sum_of_measurable {Φ : Fin p → X → X} (hπ : IsEGFPolicy π Φ α)
    {f : X → ℝ} (hf : Measurable f) (x : X) : ∫ y, f y ∂(π x) = ∑ i, α i x * f (Φ i x) := by
  rw [hπ.apply_eq x, integral_finsetSum_measure fun i _ =>
    (integrable_dirac' hf.stronglyMeasurable enorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (hπ.weight_nonneg i x), smul_eq_mul]

/-- The iterates of a Markov kernel are Markov. -/
theorem isMarkovKernel_pow (π : Kernel X X) [IsMarkovKernel π] (n : ℕ) :
    IsMarkovKernel (π ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ n ih => rw [pow_succ]; exact inferInstanceAs (IsMarkovKernel ((π ^ n) ∘ₖ π))

/-- **`πⁿ(x, ·)` is carried by the images of `x` under the words of length `n`**: `πⁿ(x, S) = 1`
for every measurable `S` containing them. Any measurable moves and weights. -/
theorem IsEGFPolicy.pow_apply_eq_one {Φ : Fin p → X → X} (hπ : IsEGFPolicy π Φ α) {T : Set X}
    (hT : MeasurableSet T) (n : ℕ) (x : X) (h : ∀ w, wordMap Φ n w x ∈ T) : (π ^ n) x T = 1 := by
  haveI := hπ.isMarkovKernel
  induction n generalizing x with
  | zero =>
    have hx : x ∈ T := h Fin.elim0
    rw [pow_zero]
    change Kernel.id x T = 1
    rw [Kernel.id_apply, Measure.dirac_apply' _ hT, Set.indicator_of_mem hx, Pi.one_apply]
  | succ n ih =>
    have hstep : ∀ i, (π ^ n) (Φ i x) T = 1 := fun i => ih _ fun w => by
      have := h (Fin.cons i w)
      rwa [wordMap, Fin.tail_cons, Fin.cons_zero] at this
    rw [add_comm, Kernel.pow_add_apply_eq_lintegral _ _ _ _ hT, pow_one, hπ.apply_eq x,
      lintegral_finsetSum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac' _ ((π ^ n).measurable_coe hT), hstep,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hπ.weight_nonneg i x, hπ.weight_sum x,
      ENNReal.ofReal_one]

/-- **(a) `πⁿ(x, A_n B) = 1` for every `x ∈ B`.** -/
theorem IsEGFPolicy.pow_apply_wordImages {Φ : Fin p → X ≃ᵐ X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) {B : Set X} (hB : MeasurableSet B) (n : ℕ) {x : X}
    (hx : x ∈ B) : (π ^ n) x (wordImages Φ n B) = 1 :=
  hπ.pow_apply_eq_one (measurableSet_wordImages n hB) n x fun w => mem_wordImages.2 ⟨w, x, hx, rfl⟩

variable {lam : Measure X}

/-- **(a) Small sets reached with probability one from a set of positive measure**: for every `n`
and `ε > 0` a measurable `A` with `λ(A) ≤ ε` and `λ{x | πⁿ(x, A) = 1} > 0`. Any weights. -/
theorem IsEGFPolicy.exists_small_pow_eq_one {Φ : Fin p → X ≃ᵐ X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hsmall : HasSmallSets lam) (n : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, MeasurableSet A ∧ lam A ≤ ε ∧ 0 < lam {x | (π ^ n) x A = 1} := by
  have hpn : ((p : ℝ≥0∞) ^ n) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  obtain ⟨B, hB, hpos, hle⟩ := hsmall (ε / (p : ℝ≥0∞) ^ n) (ENNReal.div_pos hε.ne' hpn)
  refine ⟨wordImages Φ n B, measurableSet_wordImages n hB, ?_,
    hpos.trans_le (measure_mono fun x hx => hπ.pow_apply_wordImages hB n hx)⟩
  refine (measure_wordImages_le hΦ n B).trans ?_
  rw [Fintype.card_fin]
  calc (p : ℝ≥0∞) ^ n * lam B ≤ (p : ℝ≥0∞) ^ n * (ε / (p : ℝ≥0∞) ^ n) := by gcongr
    _ ≤ ε := ENNReal.mul_div_le

/-- The total variation distance of two probabilities is at most `1`. -/
theorem tvDist_le_one (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν ≤ 1 := by
  rw [tvDist_eq_sub_univ (by rw [measure_univ, measure_univ])]
  exact (Measure.le_iff'.1 Measure.sub_le Set.univ).trans_eq measure_univ

/-- **(a) No `L^∞` rate: `ess sup_x TV(πⁿ(x, ·), λ) = 1` for every `n`**, any weights
(`rudolf2012explicit` Prop. 3.23: `‖Pⁿ − Π‖_{L^∞ → L^∞}` is twice this number). -/
theorem IsEGFPolicy.essSup_tvDist_pow_eq_one [IsProbabilityMeasure lam] {Φ : Fin p → X ≃ᵐ X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hsmall : HasSmallSets lam) (n : ℕ) : essSup (fun x => tvDist ((π ^ n) x) lam) lam = 1 := by
  haveI := hπ.isMarkovKernel
  haveI := isMarkovKernel_pow π n
  refine le_antisymm (essSup_le_of_ae_le _ (ae_of_all _ fun x => tvDist_le_one _ _)) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨A, -, hAε, hpos⟩ := hπ.exists_small_pow_eq_one hΦ hsmall n (ENNReal.coe_pos.2 hε)
  obtain ⟨x, hx1, hx⟩ : ∃ x, (π ^ n) x A = 1 ∧
      tvDist ((π ^ n) x) lam ≤ essSup (fun x => tvDist ((π ^ n) x) lam) lam := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    exact hpos.ne' (measure_mono_null hcon
      (ae_iff.1 (ENNReal.ae_le_essSup fun x => tvDist ((π ^ n) x) lam)))
  calc (1 : ℝ≥0∞) = (π ^ n) x A := hx1.symm
    _ ≤ lam A + tvDist ((π ^ n) x) lam := le_add_tvDist (by rw [measure_univ, measure_univ]) A
    _ ≤ ε + essSup (fun x => tvDist ((π ^ n) x) lam) lam := by gcongr
    _ = _ := add_comm _ _

/-- **(a), pointwise, without atoms: `TV(πⁿ(x, ·), λ) = 1` for every `x` and every `n`.** Any
measurable moves (neither invertible nor `λ`-preserving), any weights. -/
theorem IsEGFPolicy.tvDist_pow_eq_one [MeasurableSingletonClass X] [IsProbabilityMeasure lam]
    [NoAtoms lam] {Φ : Fin p → X → X} (hπ : IsEGFPolicy π Φ α) (n : ℕ) (x : X) :
    tvDist ((π ^ n) x) lam = 1 := by
  haveI := hπ.isMarkovKernel
  haveI := isMarkovKernel_pow π n
  refine le_antisymm (tvDist_le_one _ _) ?_
  have hfin : (Set.range fun w => wordMap Φ n w x).Finite := Set.finite_range _
  have h1 := hπ.pow_apply_eq_one hfin.measurableSet n x fun w => Set.mem_range_self w
  have h2 := le_add_tvDist (μ := (π ^ n) x) (ν := lam) (by rw [measure_univ, measure_univ])
    (Set.range fun w => wordMap Φ n w x)
  rwa [h1, hfin.measure_zero, zero_add] at h2

/-- **(a) in operator form, for the kernel**: any `C` with `‖Pⁿφ‖_∞ ≤ C ‖φ‖_∞` for all bounded
measurable mean-zero `φ` is at least `1`; `Pⁿφ(x) = ∫ φ dπⁿ(x)`, any weights. -/
theorem IsEGFPolicy.one_le_of_linfty_bound [IsProbabilityMeasure lam] {Φ : Fin p → X ≃ᵐ X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hsmall : HasSmallSets lam) (n : ℕ) {C : ℝ≥0∞}
    (hC : ∀ φ : X → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) → ∫ x, φ x ∂lam = 0 →
      eLpNorm (fun x => ∫ y, φ y ∂((π ^ n) x)) ⊤ lam ≤ C * eLpNorm φ ⊤ lam) : 1 ≤ C := by
  haveI := hπ.isMarkovKernel
  haveI := isMarkovKernel_pow π n
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨A, hA, hAε, hpos⟩ := hπ.exists_small_pow_eq_one hΦ hsmall n (ENNReal.coe_pos.2 hε)
  set a : ℝ := lam.real A with ha
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  have haε : a ≤ ε := ENNReal.toReal_le_coe_of_le_coe hAε
  have hind : ∀ ν : Measure X, [IsProbabilityMeasure ν] →
      ∫ y, (A.indicator (fun _ => (1 : ℝ)) y - a) ∂ν = ν.real A - a := fun ν _ => by
    rw [integral_sub ((integrable_const _).indicator hA) (integrable_const _),
      integral_indicator_const _ hA, integral_const, probReal_univ, smul_eq_mul, mul_one, one_smul]
  have hbd : ∀ x, |A.indicator (fun _ => (1 : ℝ)) x - a| ≤ 1 := fun x => by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, abs_le]; constructor <;> linarith
    · rw [Set.indicator_of_notMem hx, abs_le]; constructor <;> linarith
  have h := hC (fun x => A.indicator (fun _ => (1 : ℝ)) x - a)
    ((measurable_const.indicator hA).sub_const _) ⟨1, hbd⟩ (by rw [hind lam, ← ha, sub_self])
  have hlow : ENNReal.ofReal (1 - a) ≤
      eLpNorm (fun x => ∫ y, (A.indicator (fun _ => (1 : ℝ)) y - a) ∂((π ^ n) x)) ⊤ lam :=
    ofReal_le_eLpNorm_top hpos fun x hx => by
      have hx' : ((π ^ n) x).real A = 1 := by rw [measureReal_def, hx, ENNReal.toReal_one]
      rw [hind, hx']
      exact le_abs_self _
  have hup : eLpNorm (fun x => A.indicator (fun _ => (1 : ℝ)) x - a) ⊤ lam ≤ 1 := by
    simpa using eLpNorm_top_le_ofReal (lam := lam) (ae_of_all _ hbd)
  calc (1 : ℝ≥0∞) = ENNReal.ofReal ((1 - a) + a) := by simp
    _ = ENNReal.ofReal (1 - a) + ENNReal.ofReal a := ENNReal.ofReal_add (by linarith) ha0
    _ ≤ C * 1 + ε := by
        refine add_le_add (hlow.trans (h.trans (by gcongr))) ?_
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal haε
    _ = C + ε := by rw [mul_one]

/-- A family of `L^∞` bounds `r n` that are all `≥ 1` does not tend to `0`. -/
theorem not_tendsto_zero_of_one_le {r : ℕ → ℝ} (h : ∀ n, 1 ≤ ENNReal.ofReal (r n)) :
    ¬ Tendsto r atTop (𝓝 0) := fun hr => by
  obtain ⟨n, hn⟩ := (hr.eventually (gt_mem_nhds one_pos)).exists
  exact absurd (h n) (not_le.2 (ENNReal.ofReal_lt_one.2 hn))

/-- **(a) No rate of `Pⁿ → 0` on `L^∞₀(λ)`**, any weights. -/
theorem IsEGFPolicy.not_exists_linfty_rate [IsProbabilityMeasure lam] {Φ : Fin p → X ≃ᵐ X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hsmall : HasSmallSets lam) :
    ¬ ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ (n : ℕ) (φ : X → ℝ), Measurable φ →
      (∃ M, ∀ x, |φ x| ≤ M) → ∫ x, φ x ∂lam = 0 →
      eLpNorm (fun x => ∫ y, φ y ∂((π ^ n) x)) ⊤ lam ≤ ENNReal.ofReal (r n) * eLpNorm φ ⊤ lam := by
  rintro ⟨r, hr, h⟩
  exact not_tendsto_zero_of_one_le (fun n => hπ.one_le_of_linfty_bound hΦ hsmall n (h n)) hr

/-- A function moving by at most `1` along the moves is moved by at most `1` by `P`. -/
theorem IsEGFPolicy.abs_sub_integral_le {Φ : Fin p → X → X} (hπ : IsEGFPolicy π Φ α) {f : X → ℝ}
    (hf : Measurable f) {x : X} (h : ∀ i, |f (Φ i x) - f x| ≤ 1) :
    |f x - ∫ y, f y ∂(π x)| ≤ 1 := by
  have e : f x - ∫ y, f y ∂(π x) = -∑ i, α i x * (f (Φ i x) - f x) := by
    rw [hπ.integral_eq_sum_of_measurable hf]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.weight_sum x]
    ring
  rw [e, abs_neg]
  calc |∑ i, α i x * (f (Φ i x) - f x)| ≤ ∑ i, |α i x * (f (Φ i x) - f x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, α i x := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hπ.weight_nonneg i x)]
        exact mul_le_of_le_one_right (hπ.weight_nonneg i x) (h i)
    _ = 1 := hπ.weight_sum x

/-- **(b) for the ramp itself**: `|f_n − ∫ f_n dπ(·)| ≤ 1`, a symmetric family, any weights. -/
theorem IsEGFPolicy.abs_wordRamp_sub_integral_le {Φ : Fin p → X ≃ᵐ X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) {bar : Fin p → Fin p}
    (hbar : ∀ i x, Φ (bar i) x = (Φ i).symm x) {B : Set X} (hB : MeasurableSet B) (n : ℕ) (x : X) :
    |wordRamp Φ B n x - ∫ y, wordRamp Φ B n y ∂(π x)| ≤ 1 :=
  hπ.abs_sub_integral_le (measurable_wordRamp hB n) fun i => abs_wordRamp_apply_sub_le hbar B n i x

/-- No finite `C` bounds `n` for every `n`. -/
theorem not_forall_natCast_le (C : ℝ≥0) : ¬ ∀ n : ℕ, (n : ℝ≥0∞) ≤ C := fun h => by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact absurd (h n) (not_le.2 (by exact_mod_cast hn))

/-- **(b) `I − P` has no bounded inverse on `L^∞₀(λ)`**, any weights, no symmetry: no finite `C`
has `‖f‖_∞ ≤ C ‖f − Pf‖_∞` for all bounded measurable mean-zero `f`. -/
theorem IsEGFPolicy.not_exists_linfty_inverse [IsProbabilityMeasure lam] {Φ : Fin p → X ≃ᵐ X}
    (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α) (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hsmall : HasSmallSets lam) :
    ¬ ∃ C : ℝ≥0, ∀ f : X → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂lam = 0 →
      eLpNorm f ⊤ lam ≤ C * eLpNorm (fun x => f x - ∫ y, f y ∂(π x)) ⊤ lam := by
  rintro ⟨C, hC⟩
  refine not_forall_natCast_le C fun n => ?_
  obtain ⟨φ, h1, h2, h3, h4, h5, -⟩ := exists_slow hΦ hsmall n
  have hle : eLpNorm (fun x => φ x - ∫ y, φ y ∂(π x)) ⊤ lam ≤ 1 := by
    simpa using eLpNorm_top_le_ofReal (lam := lam)
      (ae_of_all _ fun x => hπ.abs_sub_integral_le h1 fun i => h5 i x)
  calc (n : ℝ≥0∞) ≤ eLpNorm φ ⊤ lam := h4
    _ ≤ C * eLpNorm (fun x => φ x - ∫ y, φ y ∂(π x)) ⊤ lam := hC φ h1 h2 h3
    _ ≤ C * 1 := by gcongr
    _ = C := mul_one _

/-- **(b) as planned**: no finite `C` has `‖f − ∫ f dλ‖_∞ ≤ C ‖f − Pf‖_∞` for all bounded
measurable `f`. -/
theorem IsEGFPolicy.not_exists_linfty_inverse_centred [IsProbabilityMeasure lam]
    {Φ : Fin p → X ≃ᵐ X} (hπ : IsEGFPolicy π (fun i => ⇑(Φ i)) α)
    (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam) (hsmall : HasSmallSets lam) :
    ¬ ∃ C : ℝ≥0, ∀ f : X → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      eLpNorm (fun x => f x - ∫ y, f y ∂lam) ⊤ lam ≤
        C * eLpNorm (fun x => f x - ∫ y, f y ∂(π x)) ⊤ lam := by
  rintro ⟨C, hC⟩
  refine hπ.not_exists_linfty_inverse hΦ hsmall ⟨C, fun f h1 h2 h3 => ?_⟩
  simpa only [h3, sub_zero] using hC f h1 h2

end Kernel

/-! ## The paper's transfer: the inverse words -/

section Transfer

variable {X : Type*} [MeasurableSpace X] {lam : Measure X} [IsProbabilityMeasure lam] {p : ℕ}
  {α : Fin p → ℝ} {Φ : Fin p → X ≃ᵐ X}

/-- **The transfer iterates are the kernel iterates of the inverse moves**:
`φπⁿ(x) = ∫ φ dπ̌ⁿ(x)`, `π̌ = ∑ αᵢ δ_{Φᵢ⁻¹}`, almost everywhere, for bounded measurable `φ`. So the
support of `πⁿ(x, ·)` is governed by the words and that of the transfer by the inverse words. -/
theorem transfer_egfKernelConst_ae_integral (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) (n : ℕ) {φ : X → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) :
    transfer (egfKernelConst α hΦ) lam n φ =ᵐ[lam] fun x => ∫ y, φ y
      ∂((egfKernelConst α (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) ^ n) x) := by
  haveI := isMarkovKernel_egfKernelConst hΦ hα0 hα1
  set hΨ := fun i => MeasurePreserving.symm (Φ i) (hΦ i)
  haveI := isMarkovKernel_egfKernelConst hΨ hα0 hα1
  have hmeas : ∀ n, Measurable fun x => ∫ y, φ y ∂((egfKernelConst α hΨ ^ n) x) := fun n => by
    haveI := isMarkovKernel_pow (egfKernelConst α hΨ) n
    exact (hφ.stronglyMeasurable.integral_kernel).measurable
  induction n with
  | zero =>
    refine (transfer_zero_ae _ lam hφ.aemeasurable).trans (ae_of_all _ fun x => ?_)
    rw [pow_zero]
    change φ x = ∫ y, φ y ∂(Kernel.id x)
    rw [Kernel.id_apply, integral_dirac' _ _ hφ.stronglyMeasurable]
  | succ n ih =>
    haveI := isMarkovKernel_pow (egfKernelConst α hΨ) n
    haveI := isMarkovKernel_pow (egfKernelConst α hΨ) (n + 1)
    refine (transfer_succ_ae _ lam (bind_egfKernelConst hΦ hα0 hα1) n
      (integrable_of_abs_le hφ hM)).trans ?_
    rw [transfer_congr_ae _ lam 1 ih]
    refine (transfer_one_egfKernelConst_ae hΦ hα0 hα1 (hmeas n).aemeasurable).trans
      (ae_of_all _ fun x => ?_)
    have hpow : egfKernelConst α hΨ ^ (n + 1) = (egfKernelConst α hΨ ^ n) ∘ₖ egfKernelConst α hΨ :=
      pow_succ _ _
    simp only
    rw [hpow, Kernel.integral_comp (by
        rw [← hpow]; exact integrable_of_abs_le hφ hM),
      integral_egfKernelConst_of_stronglyMeasurable hΨ hα0 (hmeas n).stronglyMeasurable]

/-- **(a) in operator form, for the paper's transfer** (constant weights): any `C` with
`‖φπⁿ‖_∞ ≤ C ‖φ‖_∞` for all bounded measurable mean-zero `φ` is at least `1`. -/
theorem one_le_of_transfer_linfty_bound (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) (hsmall : HasSmallSets lam) (n : ℕ) {C : ℝ≥0∞}
    (hC : ∀ φ : X → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) → ∫ x, φ x ∂lam = 0 →
      eLpNorm (transfer (egfKernelConst α hΦ) lam n φ) ⊤ lam ≤ C * eLpNorm φ ⊤ lam) : 1 ≤ C := by
  refine (isEGFPolicy_egfKernelConst (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) hα0
    hα1).one_le_of_linfty_bound (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) hsmall n
    fun φ h1 h2 h3 => ?_
  obtain ⟨M, hM⟩ := h2
  rw [← eLpNorm_congr_ae (transfer_egfKernelConst_ae_integral hΦ hα0 hα1 n h1 hM)]
  exact hC φ h1 ⟨M, hM⟩ h3

/-- **(a) The paper's transfer has no `L^∞` mixing rate** (constant weights). -/
theorem not_exists_transfer_linfty_rate (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) (hsmall : HasSmallSets lam) :
    ¬ ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ (n : ℕ) (φ : X → ℝ), Measurable φ →
      (∃ M, ∀ x, |φ x| ≤ M) → ∫ x, φ x ∂lam = 0 →
      eLpNorm (transfer (egfKernelConst α hΦ) lam n φ) ⊤ lam ≤
        ENNReal.ofReal (r n) * eLpNorm φ ⊤ lam := by
  rintro ⟨r, hr, h⟩
  exact not_tendsto_zero_of_one_le
    (fun n => one_le_of_transfer_linfty_bound hΦ hα0 hα1 hsmall n (h n)) hr

/-- **(b) `I − L` has no bounded inverse on `L^∞₀(λ)`**, `L` the paper's transfer, constant
weights, no symmetry. -/
theorem not_exists_transfer_linfty_inverse (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) (hsmall : HasSmallSets lam) :
    ¬ ∃ C : ℝ≥0, ∀ f : X → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) → ∫ x, f x ∂lam = 0 →
      eLpNorm f ⊤ lam ≤
        C * eLpNorm (fun x => f x - transfer (egfKernelConst α hΦ) lam 1 f x) ⊤ lam := by
  rintro ⟨C, hC⟩
  refine (isEGFPolicy_egfKernelConst (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) hα0
    hα1).not_exists_linfty_inverse (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) hsmall
    ⟨C, fun f h1 h2 h3 => ?_⟩
  obtain ⟨M, hM⟩ := h2
  refine (hC f h1 ⟨M, hM⟩ h3).trans_eq ?_
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [transfer_egfKernelConst_ae_integral hΦ hα0 hα1 1 h1 hM] with x hx
  rw [hx, pow_one]

/-- **(b) for the transfer, as planned**: no finite `C` has `‖f − ∫ f dλ‖_∞ ≤ C ‖f − Lf‖_∞` for
all bounded measurable `f`. -/
theorem not_exists_transfer_linfty_inverse_centred (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) (hsmall : HasSmallSets lam) :
    ¬ ∃ C : ℝ≥0, ∀ f : X → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      eLpNorm (fun x => f x - ∫ y, f y ∂lam) ⊤ lam ≤
        C * eLpNorm (fun x => f x - transfer (egfKernelConst α hΦ) lam 1 f x) ⊤ lam := by
  rintro ⟨C, hC⟩
  refine not_exists_transfer_linfty_inverse hΦ hα0 hα1 hsmall ⟨C, fun f h1 h2 h3 => ?_⟩
  simpa only [h3, sub_zero] using hC f h1 h2

/-- **(b) for the ramp itself and the transfer**: `|f_n − L f_n| ≤ 1` a.e., a symmetric family,
constant weights. -/
theorem abs_wordRamp_sub_transfer_le (hΦ : ∀ i, MeasurePreserving (Φ i) lam lam)
    (hα0 : ∀ i, 0 ≤ α i) (hα1 : ∑ i, α i = 1) {bar : Fin p → Fin p}
    (hbar : ∀ i x, Φ (bar i) x = (Φ i).symm x) {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    ∀ᵐ x ∂lam,
      |wordRamp Φ B n x - transfer (egfKernelConst α hΦ) lam 1 (wordRamp Φ B n) x| ≤ 1 := by
  have hm := measurable_wordRamp (Φ := Φ) hB n
  filter_upwards [transfer_egfKernelConst_ae_integral hΦ hα0 hα1 1 hm (M := n) fun x => by
    rw [abs_of_nonneg (wordRamp_nonneg B n x)]; exact wordRamp_le B n x] with x hx
  rw [hx, pow_one]
  refine (isEGFPolicy_egfKernelConst (fun i => MeasurePreserving.symm (Φ i) (hΦ i)) hα0
    hα1).abs_sub_integral_le hm fun i => ?_
  have h := abs_wordRamp_apply_sub_le hbar B n i ((Φ i).symm x)
  rwa [MeasurableEquiv.apply_symm_apply, abs_sub_comm] at h

end Transfer

/-! ## (c) The torus -/

section Torus

/-- The Haar measure of the circle has no atoms (not an instance at this pin, `kb/0027`). -/
theorem noAtoms_volume_unitAddCircle : NoAtoms (volume : Measure UnitAddCircle) := by
  refine ⟨fun x => ?_⟩
  have h := AddCircle.volume_closedBall (T := 1) (x := x) 0
  rw [Metric.closedBall_zero] at h
  rw [h]; simp

/-- The Haar measure of `𝕋ᵈ`, `d ≥ 1`, has no atoms. -/
theorem noAtoms_volume_unitAddTorus (d : ℕ) [NeZero d] :
    NoAtoms (volume : Measure (UnitAddTorus (Fin d))) := by
  haveI := noAtoms_volume_unitAddCircle
  exact Measure.pi_noAtoms (μ := fun _ : Fin d => (volume : Measure UnitAddCircle)) 0

/-- **`hsmall` holds on `𝕋ᵈ`, `d ≥ 1`.** -/
theorem hasSmallSets_unitAddTorus (d : ℕ) [NeZero d] :
    HasSmallSets (volume : Measure (UnitAddTorus (Fin d))) := by
  haveI := noAtoms_volume_unitAddTorus d
  exact hasSmallSets_of_noAtoms _ (IsProbabilityMeasure.ne_zero _)

variable {d p : ℕ} [NeZero d] [NeZero p]

/-- **(c) No torus family has an `L^∞` theory**: for all moves `x ↦ Aᵢx + bᵢ`, `det Aᵢ = ±1`,
`d ≥ 1`, uniform weights: `TV(πⁿ(x, ·), λ) = 1` everywhere, its essential supremum is `1`, no
`L^∞` rate of the transfer, and neither `I − P` nor `I − L` has a bounded inverse on `L^∞₀`. -/
theorem torusUniformKernel_no_linfty_theory {A : Fin p → Matrix (Fin d) (Fin d) ℤ}
    (hA : ∀ i, IsUnit (A i).det) (b : Fin p → UnitAddTorus (Fin d)) :
    (∀ n x, tvDist ((torusUniformKernel A b ^ n) x) volume = 1) ∧
    (∀ n, essSup (fun x => tvDist ((torusUniformKernel A b ^ n) x) volume) volume = 1) ∧
    (∀ (n : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ E, MeasurableSet E ∧ volume E ≤ ε ∧
      0 < volume {x | (torusUniformKernel A b ^ n) x E = 1}) ∧
    (¬ ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ (n : ℕ) (φ : UnitAddTorus (Fin d) → ℝ),
      Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) → ∫ x, φ x = 0 →
      eLpNorm (transfer (torusUniformKernel A b) volume n φ) ⊤ volume ≤
        ENNReal.ofReal (r n) * eLpNorm φ ⊤ volume) ∧
    (¬ ∃ C : ℝ≥0, ∀ f : UnitAddTorus (Fin d) → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      ∫ x, f x = 0 → eLpNorm f ⊤ volume ≤
        C * eLpNorm (fun x => f x - ∫ y, f y ∂(torusUniformKernel A b x)) ⊤ volume) ∧
    (¬ ∃ C : ℝ≥0, ∀ f : UnitAddTorus (Fin d) → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      ∫ x, f x = 0 → eLpNorm f ⊤ volume ≤
        C * eLpNorm (fun x => f x - transfer (torusUniformKernel A b) volume 1 f x) ⊤ volume) := by
  haveI := noAtoms_volume_unitAddTorus d
  have hs := hasSmallSets_unitAddTorus d
  have hΦ := measurePreserving_torusAffineMEquiv hA b
  have h0 := burgerTorus_uniformWeight_nonneg (p := p)
  have h1 := burgerTorus_sum_uniformWeight (p := p)
  have hπ := isEGFPolicy_egfKernelConst hΦ h0 h1
  rw [torusUniformKernel_eq_egfKernelConst hA b]
  exact ⟨fun n x => hπ.tvDist_pow_eq_one n x, hπ.essSup_tvDist_pow_eq_one hΦ hs,
    fun n ε hε => hπ.exists_small_pow_eq_one hΦ hs n hε,
    not_exists_transfer_linfty_rate hΦ h0 h1 hs, hπ.not_exists_linfty_inverse hΦ hs,
    not_exists_transfer_linfty_inverse hΦ h0 h1 hs⟩

/-- **The `L²` side for EGF's minimal four moves, every translation**: the transfer `L₀` on
`L²₀(𝕋²)` has the one-sided gap `23/2640`, and `I − L₀` has a bounded inverse of norm at most
`2640/23`. -/
theorem minimalMoves_l2_inverse (b : Fin 4 → UnitAddTorus (Fin 2)) :
    OneSidedGap (transferOp₀ (torusUniformKernel minimalMoves b) volume
        (bind_torusUniformKernel isUnit_det_minimalMoves b)) (1 - 23 / 2640) ∧
      ∃ R : L2Zero ℝ (volume : Measure (UnitAddTorus (Fin 2))) →L[ℝ] L2Zero ℝ volume,
        (1 - transferOp₀ (torusUniformKernel minimalMoves b) volume
          (bind_torusUniformKernel isUnit_det_minimalMoves b)) * R = 1 ∧
        R * (1 - transferOp₀ (torusUniformKernel minimalMoves b) volume
          (bind_torusUniformKernel isUnit_det_minimalMoves b)) = 1 ∧ ‖R‖ ≤ 2640 / 23 := by
  have hgap : OneSidedGap (transferOp₀ (torusUniformKernel minimalMoves b) volume
      (bind_torusUniformKernel isUnit_det_minimalMoves b)) (1 - 23 / 2640) := by
    have e := transferOp₀_egfKernelConst (measurePreserving_torusAffineMEquiv
      isUnit_det_minimalMoves b) burgerTorus_uniformWeight_nonneg burgerTorus_sum_uniformWeight
    have h : OneSidedGap (ContinuousLinearMap.adjoint (markovOp₀ ℝ
        (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ))
        (measurePreserving_torusAffineMEquiv isUnit_det_minimalMoves b))) (1 - 23 / 2640) :=
      oneSidedGap_adjoint_iff.2 (NormGap.oneSidedGap (minimalMoves_gaps b).1)
    rw [← e] at h
    exact h
  refine ⟨hgap, ?_⟩
  obtain ⟨R, h1, h2, h3⟩ := hgap.exists_inverse_one_sub (by norm_num)
  exact ⟨R, h1, h2, h3.trans (le_of_eq (by norm_num))⟩

/-- **(c) EGF's minimal four moves on `𝕋²`, every translation, uniform weights: an explicit `L²`
theory and no `L^∞` theory.** `γₙ ≤ (1 − 23/2640)^{2n}` and `‖(I − L₀)⁻¹‖ ≤ 2640/23` on `L²₀`,
while `TV(πⁿ(x, ·), λ) = 1` for every `x` and `n`, the transfer has no `L^∞` rate, and neither
`I − P` nor `I − L` has a bounded inverse on `L^∞₀`. -/
theorem minimalMoves_l2_gap_no_linfty_theory (b : Fin 4 → UnitAddTorus (Fin 2)) :
    ((∀ n : ℕ, mixingCoeff (torusUniformKernel minimalMoves b) volume volume n ≤
        ENNReal.ofReal ((1 - 23 / 2640) ^ (2 * n))) ∧
      ∃ R : L2Zero ℝ (volume : Measure (UnitAddTorus (Fin 2))) →L[ℝ] L2Zero ℝ volume,
        (1 - transferOp₀ (torusUniformKernel minimalMoves b) volume
          (bind_torusUniformKernel isUnit_det_minimalMoves b)) * R = 1 ∧
        R * (1 - transferOp₀ (torusUniformKernel minimalMoves b) volume
          (bind_torusUniformKernel isUnit_det_minimalMoves b)) = 1 ∧ ‖R‖ ≤ 2640 / 23) ∧
    (∀ n x, tvDist ((torusUniformKernel minimalMoves b ^ n) x) volume = 1) ∧
    (∀ n, essSup (fun x => tvDist ((torusUniformKernel minimalMoves b ^ n) x) volume) volume = 1) ∧
    (∀ (n : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ E, MeasurableSet E ∧ volume E ≤ ε ∧
      0 < volume {x | (torusUniformKernel minimalMoves b ^ n) x E = 1}) ∧
    (¬ ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ (n : ℕ) (φ : UnitAddTorus (Fin 2) → ℝ),
      Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) → ∫ x, φ x = 0 →
      eLpNorm (transfer (torusUniformKernel minimalMoves b) volume n φ) ⊤ volume ≤
        ENNReal.ofReal (r n) * eLpNorm φ ⊤ volume) ∧
    (¬ ∃ C : ℝ≥0, ∀ f : UnitAddTorus (Fin 2) → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      ∫ x, f x = 0 → eLpNorm f ⊤ volume ≤
        C * eLpNorm (fun x => f x - ∫ y, f y ∂(torusUniformKernel minimalMoves b x)) ⊤ volume) ∧
    (¬ ∃ C : ℝ≥0, ∀ f : UnitAddTorus (Fin 2) → ℝ, Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      ∫ x, f x = 0 → eLpNorm f ⊤ volume ≤ C * eLpNorm (fun x => f x -
        transfer (torusUniformKernel minimalMoves b) volume 1 f x) ⊤ volume) :=
  ⟨⟨(minimalMoves_gaps b).2.2.2.2.2.2.2.2.1, (minimalMoves_l2_inverse b).2⟩,
    torusUniformKernel_no_linfty_theory isUnit_det_minimalMoves b⟩

/-- **The planned symmetry hypothesis of (b) holds for the minimal moves with paired translations**
`b_{ī} = −A_{ī} bᵢ` (`S ↔ S⁻¹`, `T ↔ T⁻¹`; e.g. `b = 0`): `Φ_{ī} = Φᵢ⁻¹`. For other translations the
family is not symmetric, and `exists_slow` (no symmetry) is what applies. -/
theorem minimalMoves_symmetric {b : Fin 4 → UnitAddTorus (Fin 2)}
    (hb : ∀ i, b (burgerPairing i) = -torusLin (minimalMoves (burgerPairing i)) (b i))
    (i : Fin 4) (x : UnitAddTorus (Fin 2)) :
    torusAffineMEquiv (minimalMoves (burgerPairing i)) (b (burgerPairing i))
        (isUnit_det_minimalMoves _) x =
      (torusAffineMEquiv (minimalMoves i) (b i) (isUnit_det_minimalMoves i)).symm x := by
  obtain ⟨y, rfl⟩ := (torusAffineMEquiv (minimalMoves i) (b i)
    (isUnit_det_minimalMoves i)).surjective x
  rw [MeasurableEquiv.symm_apply_apply]
  change torusAffine (minimalMoves (burgerPairing i)) (b (burgerPairing i))
    (torusAffine (minimalMoves i) (b i) y) = y
  rw [torusAffine_comp, minimalMoves_pairing, hb, add_neg_cancel, torusAffine_one_zero]
  rfl

end Torus

/-! ## Small sets cannot be dropped -/

namespace LInftyCoin

/-- The two moves of `EGF.Coin.moves` (the identity and the exchange) preserve the uniform `λ`
(`EGF.KozlovCoin.measurePreserving_moves`, `EGF/Alpha/Kozlov.lean:570`, is the same fact for that
file's own `KozlovCoin.moves`). -/
theorem measurePreserving_moves (i : Fin 2) :
    MeasurePreserving (Coin.moves i) Coin.lam Coin.lam := by
  fin_cases i
  · exact MeasurePreserving.id _
  · exact ⟨Swap.notEquiv.measurable, Swap.lam_map_notEquiv⟩

/-- **Small sets cannot be dropped**: for the uniform `λ` on `Bool` (atoms, no small sets) the
resampling kernel `EGF.Coin.pol`, the uniform EGF policy of the identity and the exchange
(`EGF.Coin.isEGFPolicy_pol`), both `λ`-preserving, is at total variation distance `0` of `λ` after
one step, and `‖f‖_∞ = ‖f − Pf‖_∞` for every mean-zero `f`. -/
theorem smallSets_needed : ¬ HasSmallSets Coin.lam ∧
    IsEGFPolicy Coin.pol (fun i => Coin.moves i) (fun _ _ => 1 / 2) ∧
    (∀ i, MeasurePreserving (Coin.moves i) Coin.lam Coin.lam) ∧
    (∀ n, essSup (fun x => tvDist ((Coin.pol ^ (n + 1)) x) Coin.lam) Coin.lam = 0) ∧
    ∀ f : Bool → ℝ, ∫ x, f x ∂Coin.lam = 0 →
      eLpNorm f ⊤ Coin.lam = eLpNorm (fun x => f x - ∫ y, f y ∂(Coin.pol x)) ⊤ Coin.lam := by
  refine ⟨fun h => ?_, Coin.isEGFPolicy_pol, measurePreserving_moves, fun n => ?_, fun f hf => ?_⟩
  · obtain ⟨B, -, hpos, hle⟩ := h 4⁻¹ (by norm_num)
    obtain ⟨b, hb⟩ : B.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty] at hpos
      exact lt_irrefl _ hpos
    have h1 := (measure_mono (μ := Coin.lam) (Set.singleton_subset_iff.2 hb)).trans hle
    rw [Coin.lam_singleton, ENNReal.inv_le_inv] at h1
    exact absurd h1 (by norm_num)
  · have hp : ∀ x, (Coin.pol ^ (n + 1)) x = Coin.lam := fun x => by
      haveI := isMarkovKernel_pow Coin.pol n
      have h : Coin.pol ^ (n + 1) = Kernel.const Bool Coin.lam ∘ₖ (Coin.pol ^ n) := pow_succ' _ _
      rw [h, Kernel.const_comp', Kernel.const_apply]
    have h0 : ∀ x, tvDist ((Coin.pol ^ (n + 1)) x) Coin.lam = 0 := fun x => by
      rw [hp x, tvDist_eq_sub_univ rfl, Measure.sub_self]; rfl
    simp_rw [h0]
    exact essSup_const_bot
  · simp only [Coin.pol, Kernel.const_apply, hf, sub_zero]

end LInftyCoin

end

end EGF
