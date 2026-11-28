import Causal.ErsWitnesses

/-! T-abs-ers-4-63-filter-witness: non-vacuity probes (scratch, imported by nothing).
(1) The `_top` instances with (a): `]-1, 1[` is a common development of `U₁ = U₂ = ℝ`.
(2) `⊤ ⊓ ⊤` meets the family's other two conditions, so the agreement alone excludes it.
(3) The contrast at §8's datum: every open of `U₁ ∩ U₂ = ]-1, 1[` agrees (the filter is inert).
(4) The failing point of `hstep`, which the module's SCOPE calls argued: at `V = ]-1, 1[`,
`p = 1` is a frontier point in `U₁ ∩ U₂`, spacelike, and no common development is larger.
(5) The predicate of the instances is not trivially true: `⊤ ⊓ ⊤` is no common development.
(6) The planner's bare statement (c) is the separation's eleventh conjunct. -/

namespace Causal

open Set TopologicalSpace Causality ErsNoArcWitness ErsWitness

example : timelikeLine.IsCommonDevelopment ({0} : Set ℝ) ⊤ ⊤ clampAgree ersWitnessIoo :=
  localDevelopmentUnion_clampAgree_top.1 ▸ timelikeLine_ers_prop_4_63_of_isAcausalOn_top

example : (⊤ ⊓ ⊤ : Opens ℝ) ≤ ⊤ ⊓ ⊤ ∧
    ∃ Sp ⊆ ({0} : Set ℝ), timelikeLine.IsCauchySurfaceOn (⊤ ⊓ ⊤) Sp :=
  ⟨le_rfl, {0}, subset_rfl, by rw [inf_idem]; exact timelikeLine_isCauchySurface_zero⟩

example : ∀ D : Opens ℝ, D ≤ ⊤ ⊓ ersWitnessIoo → clampAgree D := fun D hD =>
  clampAgree_of_subset fun x hx => by
    have := hD hx
    rwa [← SetLike.mem_coe, coe_top_inf_ersWitnessIoo] at this

example : timelikeLine.IsCommonDevelopment ({0} : Set ℝ) ⊤ ⊤ clampAgree ersWitnessIoo ∧
    (1 : ℝ) ∈ frontier (ersWitnessIoo : Set ℝ) ∩ (((⊤ : Opens ℝ) ⊓ ⊤ : Opens ℝ) : Set ℝ) ∧
    timelikeLine.IsSpacelikeBoundaryPoint ⊤ {0} (frontier (ersWitnessIoo : Set ℝ)) 1 ∧
    ¬ ∃ V', timelikeLine.IsCommonDevelopment ({0} : Set ℝ) ⊤ ⊤ clampAgree V' ∧
      ersWitnessIoo < V' := by
  have hV : timelikeLine.IsCommonDevelopment ({0} : Set ℝ) ⊤ ⊤ clampAgree ersWitnessIoo :=
    localDevelopmentUnion_clampAgree_top.1 ▸ timelikeLine_ers_prop_4_63_of_isAcausalOn_top
  have hfr : frontier (ersWitnessIoo : Set ℝ) = {-1, 1} := frontier_Ioo (by norm_num)
  refine ⟨hV, ⟨by rw [hfr]; exact Or.inr rfl, by simp⟩, Or.inl ?_, ?_⟩
  · rw [hfr]
    ext z
    simp only [mem_inter_iff, Precausality.mem_Jminus_singleton, Precausality.mem_Jplus,
      mem_singleton_iff, exists_eq_left, timelikeLine_le_top, mem_insert_iff]
    constructor
    · rintro ⟨⟨-, h | h⟩, h0⟩
      · rw [h] at h0; norm_num at h0
      · exact h
    · rintro rfl
      norm_num
  · rintro ⟨V', hV', hlt⟩
    have hle : V' ≤ ersWitnessIoo := by
      rw [← localDevelopmentUnion_clampAgree_top.1]
      exact le_sSup ⟨hV'.le, hV'.agree, {0}, subset_rfl, hV'.cauchy⟩
    exact lt_irrefl _ (hlt.trans_le hle)

example : ¬ timelikeLine.IsCommonDevelopment ({0} : Set ℝ) ⊤ ⊤ clampAgree (⊤ ⊓ ⊤) :=
  fun h => localDevelopmentUnion_clampAgree_top.2.2 h.agree

/-- (6) The planner's statement (c), under its name's shape, is the eleventh conjunct. -/
example : ¬ ∀ V, timelikeLine.IsCommonDevelopment ({0} : Set ℝ) ⊤ ⊤ clampAgree V →
    timelikeLine.SliceRestart ⊤ ({0} : Set ℝ) V ((⊤ ⊓ ⊤ : Opens ℝ) : Set ℝ)
      (fun _ => ∃ V', timelikeLine.IsCommonDevelopment ({0} : Set ℝ) ⊤ ⊤ clampAgree V' ∧
        V < V') :=
  hstep_separation_4_64_clampAgree_top.2.2.2.2.2.2.2.2.2.2

end Causal
