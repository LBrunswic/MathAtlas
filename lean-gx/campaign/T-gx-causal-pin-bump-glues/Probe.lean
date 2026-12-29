import GX.BBS.SingularCausality
import GX.BBS.StableCausality

/-! T-gx-causal-pin-bump-glues, not in the library: why `GX.curveCausality` needs a hypothesis and why
`GX.StableTime.fibreCausality` needs another relation. Compiled on the bumped library. -/

open Set TopologicalSpace Relation

/-- `curveCausality` had no hypothesis on the classes of curves; for the class of all functions `[0, 1] → ℝ` and
no time-like curve, the precausality does not glue, and the other hypotheses hold. -/
theorem curvePrecausality_all_glues_false :
    ¬ (GX.curvePrecausality (M := ℝ) (fun _ => True) (fun _ => False) fun _ => trivial).Glues ∧
      (∀ (U : Opens ℝ) (x : ℝ), IsOpen {y | TransGen (GX.CurveJoin (fun _ => False) U) x y}) ∧
      ∀ (U : Opens ℝ) (x : ℝ), IsOpen {y | TransGen (GX.CurveJoin (fun _ => False) U) y x} := by
  have hno : ∀ (U : Opens ℝ) (x y : ℝ), ¬ TransGen (GX.CurveJoin (fun _ : ℝ → ℝ => False) (U : Set ℝ)) x y :=
    fun U x y h => by obtain ⟨_, ⟨_, h, -⟩, -⟩ := TransGen.head'_iff.1 h; exact h
  refine ⟨fun h => ?_, fun U x => by simp [hno], fun U x => by simp [hno]⟩
  have h1 := ((h _).mem_of_le_sup_of_disjoint (A := ⟨Iio 0, isOpen_Iio⟩) (B := ⟨Ioi 0, isOpen_Ioi⟩)
    (disjoint_left.2 fun x (hx : x < 0) (hx' : 0 < x) => lt_asymm hx hx') (x := -1) (y := 1)
    (show (-1 : ℝ) < 0 by norm_num)).1 (.single ⟨fun s => if s ≤ 0 then -1 else 1, trivial, fun s _ => ?_, by simp, by norm_num⟩)
  · exact absurd (show (1 : ℝ) < 0 from h1) (by norm_num)
  · by_cases hs : s ≤ 0
    · left; show (if s ≤ 0 then (-1 : ℝ) else 1) < 0; simp [hs]
    · right; show (0 : ℝ) < if s ≤ 0 then (-1 : ℝ) else 1; simp [hs]

/-- The former relation of `fibreCausality`, « `p, q ∈ U` on one vertical line », is that of no Causality. -/
theorem fibre_former_relation_false (C : Causal.Causality (ℝ × ℝ))
    (hC : ∀ U p q, C.le U p q ↔ p.1 = q.1 ∧ p ∈ U ∧ q ∈ U) : False := by
  have h1 := ((C.glues _).mem_of_le_sup_of_disjoint (A := ⟨{p : ℝ × ℝ | p.2 < 0}, isOpen_lt continuous_snd continuous_const⟩)
    (B := ⟨{p : ℝ × ℝ | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩)
    (disjoint_left.2 fun (x : ℝ × ℝ) (hx : x.2 < 0) (hx' : 0 < x.2) => lt_asymm hx hx') (x := (0, -1)) (y := (0, 1))
    (show (-1 : ℝ) < 0 by norm_num)).1
    ((hC _ _ _).2 ⟨rfl, .inl (show (-1 : ℝ) < 0 by norm_num), .inr (show (0 : ℝ) < 1 by norm_num)⟩)
  exact absurd (show (1 : ℝ) < 0 from h1) (by norm_num)

#print axioms curvePrecausality_all_glues_false
#print axioms fibre_former_relation_false
