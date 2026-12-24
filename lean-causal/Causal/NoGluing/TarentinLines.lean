import Causal.NoGluing.Basic

/-!
# The source line and the radial line as precausalities: `cexemple:misner_tarentin`

Programme target `T-abs-gluing-retype-chains` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). Not marked: `cexemple:misner_tarentin` — `ETT.tex:1368`.

> The causality extends to all of $M$, but every causal curve issued from a singular point is future
> directed, so a singular point has no past. Hence $M$ is not tarentin. (`ETT.tex:1369–1371`)

* **`sourceLine`** — `y ≤ z ↔ y = z ∨ 0 ≤ y < z` on `ℝ`: the origin has no past, its causal
  future is no neighbourhood of it, and it is not tarentin (`sourceLine_no_past`): the witness of the
  hypotheses of `Precausality.not_tarentin_of_Jminus_eq`.
* **`radialLine`** — `y ≤ z ↔ y = z ∨ |y| < |z|` on `ℝ`: causal, tarentin, and its origin has
  no past. Hence `no_past_not_enough`: "no past" alone does not refute tarentin.
* For each, `…_openChronology` and `…_not_glues`.
* `Precausality.not_tarentin_of_no_past` and `…_of_Jminus_eq` are the two lemmas of
  `Causal.Remarks.Tarentin`, for precausalities.

## Hypothesis checklist

| paper | here |
|---|---|
| Misner singularity | ⚠ as in `Causal.Remarks.Tarentin`: a point `x` with no past near it **and** `J^+(x)` not a neighbourhood of `x` |
| a topological spacetime | restated: a precausality with an open chronology |

## SCOPE (disclosed)

* **The two witnesses are precausalities and say nothing of causalities**, which glue. For causalities
  the finding of `no_past_not_enough` rests on the planar argument of the SCOPE of
  `Causal.Remarks.Tarentin`, which is not formalized.
* **No model is imported.** `Causal.Remarks.Tarentin` imports the `E₀` model for its other remarks; the
  two lines and the mechanism do not need it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

namespace Precausality

variable {M : Type u} [TopologicalSpace M] {P : Precausality M} {x : M}

/-- `cexemple:misner_tarentin`, the mechanism: a point with no past in some neighbourhood of it,
whose causal future is not a neighbourhood of it, forbids tarentin. -/
theorem not_tarentin_of_no_past (hpast : ∃ N ∈ 𝓝 x, ∀ p ∈ N, P.le ⊤ p x → p = x)
    (hJ : P.Jplus ⊤ {x} ∉ 𝓝 x) : ¬ P.Tarentin := by
  intro hT
  obtain ⟨N, hN, hNx⟩ := hpast
  obtain ⟨p, hpN, q, -, hxpq⟩ := hT x N hN
  have hpx : P.le ⊤ p x := (mem_diamond.1 (interior_subset hxpq)).1
  have hpeq : p = x := hNx p hpN hpx
  subst hpeq
  exact hJ (mem_of_superset (isOpen_interior.mem_nhds hxpq)
    (interior_subset.trans inter_subset_right))

/-- `cexemple:misner_tarentin`, with "no past" read globally: `J^-(x) = {x}`. -/
theorem not_tarentin_of_Jminus_eq (hx : P.Jminus ⊤ {x} = {x}) (hJ : P.Jplus ⊤ {x} ∉ 𝓝 x) :
    ¬ P.Tarentin := by
  refine not_tarentin_of_no_past ⟨univ, univ_mem, fun p _ hp => ?_⟩ hJ
  have hmem : p ∈ P.Jminus ⊤ {x} := by simpa using hp
  rw [hx] at hmem
  exact hmem

end Precausality

/-! ### The source line -/

/-- `ℝ` with `y ≤ z ↔ y = z ∨ 0 ≤ y < z` and `y ≪ z ↔ 0 < y < z` in every open set
(`Precausality.ofRelation`): it does not glue (`sourceLine_not_glues`). The origin has no past and
its causal future is `[0, ∞[`. -/
def sourceLine : Precausality ℝ :=
  Precausality.ofRelation (fun y z => y = z ∨ (0 ≤ y ∧ y < z)) (fun y z => 0 < y ∧ y < z)
    (fun _ => Or.inl rfl)
    (fun _ _ _ hxy hyz => by
      rcases hxy with rfl | ⟨h0, hxy⟩
      · exact hyz
      · rcases hyz with rfl | ⟨-, hyz⟩
        · exact Or.inr ⟨h0, hxy⟩
        · exact Or.inr ⟨h0, hxy.trans hyz⟩)
    (fun _ _ _ h₁ h₂ => ⟨h₁.1, h₁.2.trans h₂.2⟩)

theorem sourceLine_openChronology : sourceLine.OpenChronology :=
  Precausality.ofRelation_openChronology
    (fun _ _ h => Or.inr ⟨h.1.le, h.2⟩)
    (fun y => by
      by_cases hy : 0 < y
      · have h : {z : ℝ | 0 < y ∧ y < z} = Ioi y := by ext z; simp [hy]
        rw [h]
        exact isOpen_Ioi
      · simp [hy])
    (fun _ => isOpen_Ioo)

/-- `sourceLine` relates `0` to `1` in every open set containing both: it is not absolutely minimal. -/
theorem GluingModels.sourceLine_not_minimal : ¬ sourceLine.AbsolutelyMinimal :=
  GluingModels.ofRelation_not_absolutelyMinimal (x := 0) (y := 1) zero_ne_one (Or.inr ⟨le_rfl, zero_lt_one⟩)

theorem sourceLine_not_glues : ¬ sourceLine.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal GluingModels.sourceLine_not_minimal

theorem GluingModels.sourceLine_not_hereditary : ¬ ∀ W, sourceLine.AbsolutelyMinimalOn W :=
  sourceLine_not_glues

theorem sourceLine_le_top {y z : ℝ} : sourceLine.le ⊤ y z ↔ y = z ∨ (0 ≤ y ∧ y < z) :=
  ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩

/-- **Witness of the hypotheses of `not_tarentin_of_Jminus_eq`** (kb/0011), at `x = 0` on
`sourceLine`: `J^-(0) = {0}` and `J^+(0) = [0, ∞[` is not a neighbourhood of `0`; hence the line is
not tarentin. -/
theorem sourceLine_no_past :
    sourceLine.OpenChronology ∧ sourceLine.Jminus ⊤ {0} = {0} ∧
      sourceLine.Jplus ⊤ {0} ∉ 𝓝 (0 : ℝ) ∧ ¬ sourceLine.Tarentin := by
  have hJm : sourceLine.Jminus ⊤ {0} = {0} := by
    ext z
    rw [Precausality.mem_Jminus_singleton, sourceLine_le_top, mem_singleton_iff]
    constructor
    · rintro (h | ⟨h0, h⟩)
      · exact h
      · exact absurd (h0.trans_lt h) (lt_irrefl _)
    · exact Or.inl
  have hJp : sourceLine.Jplus ⊤ {0} ∉ 𝓝 (0 : ℝ) := by
    intro h
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h
    have hm : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have h' := hb hm
    rw [Precausality.mem_Jplus_singleton, sourceLine_le_top] at h'
    rcases h' with h' | ⟨-, h'⟩ <;> linarith
  exact ⟨sourceLine_openChronology, hJm, hJp, Precausality.not_tarentin_of_Jminus_eq hJm hJp⟩

/-! ### "No past" alone does not refute tarentin: the radial line -/

/-- **The radial line**: `ℝ` with `y ≤ z ↔ y = z ∨ |y| < |z|` and `y ≪ z ↔ |y| < |z|` in every open
set (`Precausality.ofRelation`): it does not glue (`radialLine_not_glues`). Time is `|·|`, the
origin is a source; no curve of `ℝ` realises `-s ≤ t`, so this is not a topological spacetime in the
paper's sheaf sense (DEC-167). -/
def radialLine : Precausality ℝ :=
  Precausality.ofRelation (fun y z => y = z ∨ |y| < |z|) (fun y z => |y| < |z|)
    (fun _ => Or.inl rfl)
    (fun _ _ _ hxy hyz => by
      rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact Or.inr (hxy.trans hyz))
    (fun _ _ _ h₁ h₂ => h₁.trans h₂)

theorem radialLine_openChronology : radialLine.OpenChronology :=
  Precausality.ofRelation_openChronology
    (fun _ _ h => Or.inr h)
    (fun _ => isOpen_lt continuous_const continuous_abs)
    (fun _ => isOpen_lt continuous_abs continuous_const)

/-- `radialLine` relates `0` to `1` in every open set containing both: it is not absolutely minimal. -/
theorem GluingModels.radialLine_not_minimal : ¬ radialLine.AbsolutelyMinimal :=
  GluingModels.ofRelation_not_absolutelyMinimal (x := 0) (y := 1) zero_ne_one (Or.inr (by norm_num))

theorem radialLine_not_glues : ¬ radialLine.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal GluingModels.radialLine_not_minimal

theorem GluingModels.radialLine_not_hereditary : ¬ ∀ W, radialLine.AbsolutelyMinimalOn W :=
  radialLine_not_glues

theorem radialLine_le_top {y z : ℝ} : radialLine.le ⊤ y z ↔ y = z ∨ |y| < |z| :=
  ⟨fun h => h.2.2, fun h => ⟨trivial, trivial, h⟩⟩

theorem radialLine_isCausal : radialLine.IsCausal := by
  intro y z hyz hzy
  rw [radialLine_le_top] at hyz hzy
  rcases hyz with h | h
  · exact h
  · rcases hzy with h' | h'
    · exact h'.symm
    · exact absurd (h.trans h') (lt_irrefl _)

/-- The origin has no past: `J^-(0) = {0}`. -/
theorem radialLine_Jminus_zero : radialLine.Jminus ⊤ {0} = {0} := by
  ext z
  rw [Precausality.mem_Jminus_singleton, radialLine_le_top, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact h
    · simp at h
      exact absurd h (not_lt.2 (abs_nonneg z))
  · intro h
    exact Or.inl h

/-- The causal future of the origin is everything. -/
theorem radialLine_Jplus_zero : radialLine.Jplus ⊤ {0} = univ := by
  refine eq_univ_of_forall fun z => ?_
  rw [Precausality.mem_Jplus_singleton, radialLine_le_top]
  by_cases hz : z = 0
  · exact Or.inl hz.symm
  · exact Or.inr (by simpa using abs_pos.2 hz)

/-- The radial line is tarentin. -/
theorem radialLine_tarentin : radialLine.Tarentin := by
  intro x U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  by_cases hx : x = 0
  · subst hx
    refine ⟨0, hball (Metric.mem_ball_self hε), ε / 2, hball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · have hsub : Ioo (-(ε / 2)) (ε / 2) ⊆ radialLine.diamond ⊤ 0 (ε / 2) := by
        intro z hz
        rw [Precausality.mem_diamond, radialLine_le_top, radialLine_le_top]
        refine ⟨?_, Or.inr ?_⟩
        · by_cases hz0 : z = 0
          · exact Or.inl hz0.symm
          · exact Or.inr (by simpa using abs_pos.2 hz0)
        · rw [abs_of_pos (half_pos hε)]
          exact abs_lt.2 hz
      exact mem_interior_iff_mem_nhds.2
        (mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) hsub)
  · have hx0 : 0 < |x| := abs_pos.2 hx
    set t : ℝ := min (1 / 2) (ε / (2 * |x|)) with ht
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have htε : |x| * t < ε := by
      have hle : t ≤ ε / (2 * |x|) := min_le_right _ _
      calc |x| * t ≤ |x| * (ε / (2 * |x|)) := mul_le_mul_of_nonneg_left hle hx0.le
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    have hp : |x * (1 - t)| = |x| * (1 - t) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - t)]
    have hq : |x * (1 + t)| = |x| * (1 + t) := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + t)]
    refine ⟨x * (1 - t), hball ?_, x * (1 + t), hball ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, show x * (1 - t) - x = -(x * t) by ring, abs_neg,
        abs_mul, abs_of_pos ht0]
      exact htε
    · rw [Metric.mem_ball, Real.dist_eq, show x * (1 + t) - x = x * t by ring, abs_mul,
        abs_of_pos ht0]
      exact htε
    · have hO : IsOpen {z : ℝ | |x * (1 - t)| < |z| ∧ |z| < |x * (1 + t)|} :=
        (isOpen_lt continuous_const continuous_abs).inter
          (isOpen_lt continuous_abs continuous_const)
      have hsub : {z : ℝ | |x * (1 - t)| < |z| ∧ |z| < |x * (1 + t)|} ⊆
          radialLine.diamond ⊤ (x * (1 - t)) (x * (1 + t)) := by
        intro z hz
        rw [Precausality.mem_diamond, radialLine_le_top, radialLine_le_top]
        exact ⟨Or.inr hz.1, Or.inr hz.2⟩
      have hxmem : x ∈ {z : ℝ | |x * (1 - t)| < |z| ∧ |z| < |x * (1 + t)|} := by
        refine ⟨?_, ?_⟩
        · rw [hp]; nlinarith
        · rw [hq]; nlinarith
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset (hO.mem_nhds hxmem) hsub)

/-- **On `cexemple:misner_tarentin`, for precausalities**: one point with no past does not by itself
refute tarentin. This is no objection to the text, where the points with no past form a line
(`Causality.not_tarentin_of_no_past_accumulating`). The radial line has an open chronology, is causal and tarentin, its origin has
`J^-(0) = {0}`, and (as `Precausality.not_tarentin_of_no_past` requires it not to be) `J^+(0)` is a
neighbourhood of `0`. It is tarentin at `0` only because it does not glue: its relation crosses the
origin. For causalities see the planar argument of the SCOPE of `Causal.Remarks.Tarentin`
(unproved). -/
theorem no_past_not_enough :
    ∃ P : Precausality ℝ, P.OpenChronology ∧ P.Tarentin ∧ P.IsCausal ∧ P.Jminus ⊤ {0} = {0} ∧
      P.Jplus ⊤ {0} ∈ 𝓝 0 :=
  ⟨radialLine, radialLine_openChronology, radialLine_tarentin, radialLine_isCausal,
    radialLine_Jminus_zero, by rw [radialLine_Jplus_zero]; exact univ_mem⟩

/-- The radial line, bundled with its failure to glue. -/
theorem radialLine_separates_tarentin :
    radialLine.OpenChronology ∧ ¬ radialLine.Glues ∧ radialLine.Tarentin ∧ radialLine.IsCausal ∧
      radialLine.Jminus ⊤ {0} = {0} ∧ radialLine.Jplus ⊤ {0} = univ :=
  ⟨radialLine_openChronology, radialLine_not_glues, radialLine_tarentin, radialLine_isCausal,
    radialLine_Jminus_zero, radialLine_Jplus_zero⟩

end Causal
