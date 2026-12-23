import Causal.GluingCurves

/-! T-abs-gluing-defs: a non-trivial instance of `Causal.Precausality.glues_of_curves`, built with
no `Causality` in sight, and a precausality which its hypothesis excludes. Not part of any library:
`taskset -c 0-11 lake env lean campaign/T-abs-gluing-defs/Probe.lean`. -/

open Causal Set TopologicalSpace

/-- The timelike line as a bare precausality: `x ≤_U y` iff `x ≤ y` and `[x, y] ⊂ U`. -/
def linePre : Precausality ℝ where
  le U x y := x ≤ y ∧ Icc x y ⊆ (U : Set ℝ)
  lt U x y := x < y ∧ Icc x y ⊆ (U : Set ℝ)
  le_mem_left h := h.2 (left_mem_Icc.2 h.1)
  le_mem_right h := h.2 (right_mem_Icc.2 h.1)
  lt_mem_left h := h.2 (left_mem_Icc.2 h.1.le)
  lt_mem_right h := h.2 (right_mem_Icc.2 h.1.le)
  le_refl hx := ⟨le_rfl, by simpa using hx⟩
  le_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, Icc_subset_Icc_union_Icc.trans (union_subset h₁.2 h₂.2)⟩
  lt_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, Icc_subset_Icc_union_Icc.trans (union_subset h₁.2 h₂.2)⟩
  le_mono h _ _ h' := ⟨h'.1, fun _ hz => h (h'.2 hz)⟩
  lt_mono h _ _ h' := ⟨h'.1, fun _ hz => h (h'.2 hz)⟩

/-- A small interval of parameters around `t` is sent into `N` by `s ↦ p + s (q - p)`. -/
theorem small {p q t : ℝ} (hpq : p ≤ q) (N : Opens ℝ) (ht : p + t * (q - p) ∈ N) :
    ∃ l u, l < t ∧ t < u ∧ ∀ s s', l < s → s' < u →
      Icc (p + s * (q - p)) (p + s' * (q - p)) ⊆ (N : Set ℝ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 N.isOpen _ ht
  have hk : 0 < q - p + 1 := by linarith
  have hδ : 0 < ε / (q - p + 1) := div_pos hε hk
  have hδk : ε / (q - p + 1) * (q - p) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hk]; nlinarith
  refine ⟨t - ε / (q - p + 1), t + ε / (q - p + 1), by linarith, by linarith,
    fun s s' hs hs' z hz => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have h1 := mul_le_mul_of_nonneg_right hs.le (sub_nonneg.2 hpq)
  have h2 := mul_le_mul_of_nonneg_right hs'.le (sub_nonneg.2 hpq)
  constructor <;> nlinarith [hz.1, hz.2]

theorem seg_mem {p q t : ℝ} (hpq : p ≤ q) (ht : t ∈ Icc (0 : ℝ) 1) :
    p + t * (q - p) ∈ Icc p q :=
  ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- **The instance.** The line glues, by its segments. -/
theorem linePre_glues : linePre.Glues := by
  refine linePre.glues_of_curves (fun U p q h => ?_) (fun U p q h => ?_)
  · refine ⟨fun t => p + t * (q - p), ⟨fun t ht => h.2 (seg_mem h.1 ht), fun t _ N _ htN => ?_⟩,
      by simp, by simp⟩
    obtain ⟨l, u, hl, hu, H⟩ := small h.1 N htN
    exact ⟨l, u, hl, hu, fun s _ s' _ h1 h2 h3 =>
      ⟨by nlinarith [mul_le_mul_of_nonneg_right h2.le (sub_nonneg.2 h.1)], H s s' h1 h3⟩⟩
  · refine ⟨fun t => p + t * (q - p), ⟨fun t ht => h.2 (seg_mem h.1.le ht), fun t _ N _ htN => ?_⟩,
      by simp, by simp⟩
    obtain ⟨l, u, hl, hu, H⟩ := small h.1.le N htN
    exact ⟨l, u, hl, hu, fun s _ s' _ h1 h2 h3 =>
      ⟨by nlinarith [mul_lt_mul_of_pos_right h2 (sub_pos.2 h.1)], H s s' h1 h3⟩⟩

/-- Its reversal glues, by the new dual lemma. -/
example : linePre.dual.Glues := linePre_glues.dual

/-- The relations are not trivial. -/
theorem linePre_zero_one : linePre.le ⊤ 0 1 ∧ linePre.lt ⊤ 0 1 :=
  ⟨⟨zero_le_one, fun _ _ => trivial⟩, zero_lt_one, fun _ _ => trivial⟩

/-- `0 ≪ 1` is cut into steps shorter than `1/10`: the cover by the balls of radius `1/20`. -/
example : Relation.TransGen (fun a b : ℝ => 0 < b - a ∧ b - a < 1 / 10) 0 1 := by
  have h := ((linePre_glues ⊤) (range fun x : ℝ => ⟨Metric.ball x (1 / 20), Metric.isOpen_ball⟩)
    (fun x _ => ⟨_, ⟨x, rfl⟩, Metric.mem_ball_self (by norm_num)⟩) ⊤ le_rfl 0 1).2
      linePre_zero_one.2
  refine Relation.TransGen.mono ?_ h
  rintro a b ⟨_, ⟨x, rfl⟩, hab⟩
  have ha : a ∈ Metric.ball x (1 / 20) := (hab.2 (left_mem_Icc.2 hab.1.le)).2
  have hb : b ∈ Metric.ball x (1 / 20) := (hab.2 (right_mem_Icc.2 hab.1.le)).2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb
  exact ⟨sub_pos.2 hab.1, by linarith [ha.1, hb.2]⟩

/-- The hypothesis excludes something: `≤_U` the order of `U`, `≪` empty, with no interval asked,
does not glue, so its relations are not all realised by curves. -/
def orderPre : Precausality ℝ where
  le U x y := x ≤ y ∧ x ∈ U ∧ y ∈ U
  lt _ _ _ := False
  le_mem_left h := h.2.1
  le_mem_right h := h.2.2
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := ⟨le_rfl, hx, hx⟩
  le_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1, h₂.2.2⟩
  lt_trans h _ := h
  le_mono h _ _ h' := ⟨h'.1, h h'.2.1, h h'.2.2⟩
  lt_mono _ _ _ h' := h'

theorem orderPre_not_glues : ¬ orderPre.Glues := by
  intro h
  let A : Opens ℝ := ⟨Iio 0, isOpen_Iio⟩
  let B : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
  have hc := ((h (A ⊔ B)) {A, B} (fun x hx => by
    rcases hx with hx | hx
    · exact ⟨A, by simp, hx⟩
    · exact ⟨B, by simp, hx⟩) (A ⊔ B) le_rfl (-1) 1).1
      ⟨by norm_num, Or.inl (show (-1 : ℝ) < 0 by norm_num), Or.inr (show (0 : ℝ) < 1 by norm_num)⟩
  have key : ∀ y, Relation.TransGen
      (fun a b => ∃ O ∈ ({A, B} : Set (Opens ℝ)), orderPre.le ((A ⊔ B) ⊓ O) a b) (-1) y → y < 0 := by
    have step : ∀ a b : ℝ, a < 0 →
        (∃ O ∈ ({A, B} : Set (Opens ℝ)), orderPre.le ((A ⊔ B) ⊓ O) a b) → b < 0 := by
      rintro a b ha ⟨O, rfl | rfl, hab⟩
      · exact hab.2.2.2
      · exact absurd (show (0 : ℝ) < a from hab.2.1.2) ha.not_gt
    intro y hy
    induction hy with
    | single h => exact step _ _ (by norm_num) h
    | tail _ h ih => exact step _ _ ih h
  exact absurd (key 1 hc) (by norm_num)

#print axioms Causal.Precausality.glues_of_curves
#print axioms Causal.Precausality.dual_glues
#print axioms Causal.Precausality.dual_absolutelyMinimalOn
#print axioms linePre_glues
#print axioms orderPre_not_glues
