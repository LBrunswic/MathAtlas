import Causal.Complete.Order
import Causal.GHWithoutTarentin

/-!
# The comb: chains have suprema, and the space is not complete

Target `T-abs-complete` (DEC-376), part (D); layer 3. **No label is marked.** `def:causally_complete` in the form of
DEC-21 (`Causality.CausallyCompleteOrder`) does not give completeness by sequences without local compactness.

**The comb**: the half-line `[1, ∞[ × {0}` run towards `+∞`, and for each `m ≥ 1` a segment from `(m, 0)` to
`(0, 1)`. The point `(0, 1)` is the supremum of the half-line, which does not converge to it.

* `Comb.le_top_iff`: `≤` in coordinates; `Comb.isClosed_le`, `Comb.isCausal`, `Comb.hasChainSups`,
  `Comb.not_futureComplete`; **`not_causallyCompleteOrder_imp_complete`**.

## SCOPE (disclosed)

* `≪` is empty, so the comb is not tarentin. It is not locally compact near `(0, 1)` (not formalized; it follows from
  `Causality.CausallyCompleteOrder.pastComplete`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter Relation

namespace Causal

namespace Comb

/-- The comb: the half-line `[1, ∞[ × {0}`, and for each `m ≥ 1` the segment from `(m, 0)` to the point
`(0, 1)`. -/
def carrier : Set (ℝ × ℝ) :=
  {z | (1 ≤ z.1 ∧ z.2 = 0) ∨ ∃ m : ℕ, 1 ≤ m ∧ z.1 = m * (1 - z.2) ∧ 0 ≤ z.2 ∧ z.2 ≤ 1}

/-- The arc `m`, on `[0, 1]`: from `(1, 0)` to `(m + 1, 0)` along the half-line, then to `(0, 1)`. -/
noncomputable def arc (m : ℕ) (t : ℝ) : ℝ × ℝ :=
  ((1 + min (2 * clampUnit t) 1 * m) * (1 - max 0 (2 * clampUnit t - 1)),
    max 0 (2 * clampUnit t - 1))

/-- The arc on the half-line. -/
theorem arc_of_le {m : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : arc m t = (1 + 2 * t * m, 0) := by
  have hc : clampUnit t = t := clampUnit_of_mem ⟨h0, by linarith⟩
  rw [arc, hc, max_eq_left (by linarith), min_eq_left (by linarith)]
  simp

/-- The arc on its segment. -/
theorem arc_of_ge {m : ℕ} {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t ≤ 1) :
    arc m t = ((1 + m) * (1 - (2 * t - 1)), 2 * t - 1) := by
  have hc : clampUnit t = t := clampUnit_of_mem ⟨by linarith, h1⟩
  rw [arc, hc, max_eq_right (by linarith), min_eq_right (by linarith)]
  simp

theorem continuous_arc (m : ℕ) : Continuous (arc m) := by
  have := continuous_clampUnit
  unfold arc
  fun_prop

theorem clampUnit_mem (t : ℝ) : clampUnit t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem arc_clampUnit (m : ℕ) (t : ℝ) : arc m t = arc m (clampUnit t) := by
  unfold arc; rw [clampUnit_of_mem (clampUnit_mem t)]

theorem arc_mem (m : ℕ) (t : ℝ) : arc m t ∈ carrier := by
  rw [arc_clampUnit]
  obtain ⟨h0, h1⟩ := clampUnit_mem t
  rcases le_total (clampUnit t) (1 / 2) with h | h
  · rw [arc_of_le h0 h]
    refine Or.inl ⟨?_, rfl⟩
    have : 0 ≤ 2 * clampUnit t * m := by positivity
    simpa using this
  · rw [arc_of_ge h h1]
    exact Or.inr ⟨m + 1, by omega, by push_cast; ring, by simp only; linarith, by simp only; linarith⟩

/-- The arcs, in the comb. -/
noncomputable def γ (m : ℕ) (t : ℝ) : carrier := ⟨arc m t, arc_mem m t⟩

theorem continuous_γ (m : ℕ) : Continuous (γ m) := (continuous_arc m).subtype_mk _

/-- **The comb**, with the causality of its arcs. -/
noncomputable def comb : Causality carrier := arcCausality γ continuous_γ

/-- The order of the comb, in coordinates. -/
def R (x y : ℝ × ℝ) : Prop :=
  (x.2 = 0 ∧ x.1 * (1 - y.2) ≤ y.1) ∨ (x.2 ≤ y.2 ∧ y.1 * (1 - x.2) = x.1 * (1 - y.2))

theorem carrier_snd {z : ℝ × ℝ} (hz : z ∈ carrier) : 0 ≤ z.2 ∧ z.2 ≤ 1 := by
  rcases hz with ⟨-, h⟩ | ⟨-, -, -, h⟩
  · rw [h]; exact ⟨le_rfl, zero_le_one⟩
  · exact h

theorem eq_apex {z : ℝ × ℝ} (hz : z ∈ carrier) (h : z.2 = 1) : z = (0, 1) := by
  rcases hz with ⟨-, h'⟩ | ⟨m, -, h', -⟩
  · rw [h] at h'; norm_num at h'
  · rw [h] at h'; exact Prod.ext (by simpa using h') h

theorem R_refl (x : ℝ × ℝ) : R x x := Or.inr ⟨le_rfl, rfl⟩

theorem R_trans {x y z : ℝ × ℝ} (hx : x ∈ carrier) (hy : y ∈ carrier) (hz : z ∈ carrier)
    (h₁ : R x y) (h₂ : R y z) : R x z := by
  have hx' := carrier_snd hx
  have hy' := carrier_snd hy
  have hz' := carrier_snd hz
  by_cases hy1 : y.2 = 1
  · -- `y` is the apex, and so is `z`
    have hz1 : z.2 = 1 := by
      rcases h₂ with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hy1; norm_num at hy1
      · linarith [hz'.2]
    rwa [eq_apex hz hz1, ← eq_apex hy hy1]
  have hy2 : 0 < 1 - y.2 := by
    have := lt_of_le_of_ne hy'.2 hy1
    linarith
  have hzpos : 0 ≤ 1 - z.2 := by linarith [hz'.2]
  rcases h₁ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine Or.inl ⟨h0, ?_⟩
    rcases h₂ with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2] at h1
      nlinarith
    · refine le_of_mul_le_mul_right ?_ hy2
      rw [h3]
      nlinarith
  · rcases h₂ with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have hx0 : x.2 = 0 := le_antisymm (h2 ▸ h0) hx'.1
      refine Or.inl ⟨hx0, ?_⟩
      rw [h2, hx0] at h1
      nlinarith
    · refine Or.inr ⟨h0.trans h2, mul_right_cancel₀ hy2.ne' ?_⟩
      linear_combination (1 - x.2) * h3 + (1 - z.2) * h1

theorem R_arc (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : R (arc m s) (arc m t) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases le_total s (1 / 2) with h | h
  · rw [arc_of_le hs h]
    refine Or.inl ⟨rfl, ?_⟩
    rcases le_total t (1 / 2) with h' | h'
    · rw [arc_of_le (hs.trans hst) h']
      simp only; nlinarith
    · rw [arc_of_ge h' ht]
      simp only
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      nlinarith
  · rw [arc_of_ge h (hst.trans ht), arc_of_ge (h.trans hst) ht]
    exact Or.inr ⟨by simp only; linarith, by simp only; ring⟩

/-- `≤` of the comb, in coordinates. -/
theorem le_top_iff {x y : carrier} : comb.le ⊤ x y ↔ R x y := by
  constructor
  · rintro (⟨-, rfl⟩ | h)
    · exact R_refl _
    · induction h with
      | single h =>
        obtain ⟨m, s, t, hs, hst, ht, rfl, rfl, -⟩ := h
        exact R_arc m hs hst ht
      | tail _ h ih =>
        obtain ⟨m, s, t, hs, hst, ht, rfl, rfl, -⟩ := h
        exact R_trans x.2 (arc_mem m s) (arc_mem m t) ih (R_arc m hs hst ht)
  · obtain ⟨⟨a, b⟩, hx⟩ := x
    obtain ⟨⟨a', b'⟩, hy⟩ := y
    intro h
    have hx' := carrier_snd hx
    have hy' := carrier_snd hy
    -- two points of one arc
    have hon : ∀ (m : ℕ) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 → arc m s = (a, b) → arc m t = (a', b') →
        comb.le ⊤ ⟨(a, b), hx⟩ ⟨(a', b'), hy⟩ := fun m s t h1 h2 h3 h4 h5 =>
      Or.inr (TransGen.single ⟨m, s, t, h1, h2, h3, Subtype.ext h4, Subtype.ext h5, fun _ _ => trivial⟩)
    -- the point `(a, 0)` on the arc `m`, if `a ≤ m + 1`
    have hbase : ∀ m : ℕ, 1 ≤ m → 1 ≤ a → a ≤ m + 1 → 0 ≤ (a - 1) / (2 * m) ∧ (a - 1) / (2 * m) ≤ 1 / 2 ∧
        arc m ((a - 1) / (2 * m)) = (a, 0) := fun m hm h1 h2 => by
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have e0 : 0 ≤ (a - 1) / (2 * m) := div_nonneg (by linarith) (by positivity)
      have e1 : (a - 1) / (2 * m) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      refine ⟨e0, e1, ?_⟩
      rw [arc_of_le e0 e1]
      refine Prod.ext ?_ rfl
      simp only; field_simp; ring
    have hbranch : ∀ m : ℕ, a' = (m + 1) * (1 - b') → arc m ((1 + b') / 2) = (a', b') := fun m hm => by
      rw [arc_of_ge (by simp only at hy'; linarith) (by simp only at hy'; linarith), hm]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
    simp only at hx' hy'
    by_cases hb1 : b = 1
    · -- the apex
      have hb1' : b' = 1 := by
        rcases h with ⟨h, -⟩ | ⟨h, -⟩
        · simp only at h; rw [h] at hb1; norm_num at hb1
        · simp only at h; linarith
      have e1 := eq_apex hx hb1
      have e2 := eq_apex hy hb1'
      exact Or.inl ⟨trivial, Subtype.ext (e1.trans e2.symm)⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · -- from the half-line
      have ha1 : 1 ≤ a := by
        rcases hx with ⟨h1, -⟩ | ⟨m, hm, h1, -⟩
        · exact h1
        · simp only at h1; rw [h1]
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          linarith
      have hle : a * (1 - b') ≤ a' := by
        rcases h with ⟨-, h⟩ | ⟨-, h⟩
        · exact h
        · simp only at h; linarith
      rcases hy with ⟨h1, h2⟩ | ⟨m, hm, h1, h2, h3⟩
      · -- to the half-line
        simp only at h1 h2
        subst h2
        have haa : a ≤ a' := by linarith
        obtain ⟨m, hm⟩ := exists_nat_ge a'
        have hm1 : 1 ≤ m := by
          have : (1 : ℝ) ≤ m := h1.trans hm
          exact_mod_cast this
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
        obtain ⟨e0, e1, e2⟩ := hbase m hm1 ha1 (by linarith)
        have f0 : (a' - 1) / (2 * m) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have f1 : (a - 1) / (2 * m) ≤ (a' - 1) / (2 * m) := by gcongr
        refine hon m _ ((a' - 1) / (2 * m)) e0 f1 (by linarith) e2 ?_
        rw [arc_of_le (e0.trans f1) f0]
        refine Prod.ext ?_ rfl
        simp only; field_simp; ring
      · -- to a branch
        simp only at h1 h2 h3
        by_cases hb' : b' = 1
        · obtain ⟨n, hn⟩ := exists_nat_ge a
          have hn1 : 1 ≤ n := by
            have : (1 : ℝ) ≤ n := ha1.trans hn
            exact_mod_cast this
          obtain ⟨e0, e1, e2⟩ := hbase n hn1 ha1 (by linarith)
          refine hon n _ ((1 + b') / 2) e0 (by linarith) (by linarith) e2 (hbranch n ?_)
          rw [h1, hb']; ring
        · have hlt : 0 < 1 - b' := by
            have := lt_of_le_of_ne h3 hb'
            linarith
          have ham : a ≤ m := le_of_mul_le_mul_right (by rw [← h1]; exact hle) hlt
          rcases Nat.lt_or_ge m 2 with hm2 | hm2
          · -- the first arc has no horizontal part
            obtain rfl : m = 1 := by omega
            have ha : a = 1 := le_antisymm (by simpa using ham) ha1
            refine hon 0 0 ((1 + b') / 2) le_rfl (by linarith) (by linarith) ?_ (hbranch 0 ?_)
            · rw [arc_of_le le_rfl (by norm_num)]; simp [ha]
            · rw [h1]; push_cast; ring
          · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
            push_cast at ham h1
            obtain ⟨e0, e1, e2⟩ := hbase k (by omega) ha1 ham
            exact hon k _ ((1 + b') / 2) e0 (by linarith) (by linarith) e2 (hbranch k h1)
    · -- along a branch
      obtain ⟨hbb, he⟩ : b ≤ b' ∧ a' * (1 - b) = a * (1 - b') := h.resolve_left fun h' => hb0 h'.1
      rcases hx with ⟨-, h2⟩ | ⟨m, hm, h1, h2, h3⟩
      · exact absurd h2 hb0
      simp only at h1 h2 h3
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      push_cast at h1
      have hne : (1 - b) ≠ 0 := fun h' => hb1 (by linarith)
      have ha' : a' = (k + 1) * (1 - b') := mul_right_cancel₀ hne (by rw [he, h1]; ring)
      refine hon k ((1 + b) / 2) ((1 + b') / 2) (by linarith) (by linarith) (by linarith) ?_ (hbranch k ha')
      rw [arc_of_ge (by linarith) (by linarith), h1]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- `≤` is closed on the comb. -/
theorem isClosed_le : IsClosed {z : carrier × carrier | comb.le ⊤ z.1 z.2} := by
  have : {z : carrier × carrier | comb.le ⊤ z.1 z.2} =
      {z : carrier × carrier | z.1.1.2 = 0} ∩ {z | z.1.1.1 * (1 - z.2.1.2) ≤ z.2.1.1} ∪
      {z : carrier × carrier | z.1.1.2 ≤ z.2.1.2} ∩
        {z | z.2.1.1 * (1 - z.1.1.2) = z.1.1.1 * (1 - z.2.1.2)} := by
    ext z; exact le_top_iff
  rw [this]
  refine IsClosed.union (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact _root_.isClosed_le (by fun_prop) (by fun_prop)
  · exact _root_.isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)

/-- The comb has no time loop. -/
theorem isCausal : comb.IsCausal := by
  intro x y hxy hyx
  have hx' := carrier_snd x.2
  have hy' := carrier_snd y.2
  have h1 := le_top_iff.1 hxy
  have h2 := le_top_iff.1 hyx
  have hsnd : x.1.2 = y.1.2 := by
    rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> linarith [hx'.1, hy'.1]
  by_cases h : y.1.2 = 1
  · exact Subtype.ext ((eq_apex x.2 (hsnd.trans h)).trans (eq_apex y.2 h).symm)
  have hpos : 0 < 1 - y.1.2 := by
    have := lt_of_le_of_ne hy'.2 h
    linarith
  refine Subtype.ext (Prod.ext ?_ hsnd)
  rcases h1 with ⟨h0, h1⟩ | ⟨-, h1⟩
  · rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [← hsnd, h0] at * <;> linarith
  · rw [hsnd] at h1
    exact (mul_right_cancel₀ hpos.ne' h1).symm

/-- Every chain of the comb which is not empty has a supremum. -/
theorem hasChainSups : comb.HasChainSups := by
  intro A hA ⟨a₀, ha₀⟩ _
  have htot : ∀ a ∈ A, ∀ a' ∈ A, comb.le ⊤ a a' ∨ comb.le ⊤ a' a := fun a ha a' ha' => by
    by_cases h' : a = a'
    · exact Or.inl (h' ▸ comb.le_refl trivial)
    · exact hA ha ha' h'
  have hapex : ((0, 1) : ℝ × ℝ) ∈ carrier := Or.inr ⟨1, le_rfl, by simp, by simp, le_rfl⟩
  have hle : ∀ x : carrier, comb.le ⊤ x ⟨(0, 1), hapex⟩ := fun x =>
    le_top_iff.2 (Or.inr ⟨(carrier_snd x.2).2, by simp⟩)
  by_cases hbr : ∃ a ∈ A, a.1.2 ≠ 0
  · -- a point of `A` is on a branch: the supremum is on this branch
    obtain ⟨a, ha, hab⟩ := hbr
    have hbdd : BddAbove ((fun x : carrier => x.1.2) '' A) :=
      ⟨1, by rintro _ ⟨x, -, rfl⟩; exact (carrier_snd x.2).2⟩
    set β := sSup ((fun x : carrier => x.1.2) '' A) with hβ
    have hle_β : ∀ x ∈ A, x.1.2 ≤ β := fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
    have hβ1 : β ≤ 1 := csSup_le ⟨_, a, ha, rfl⟩ (by rintro _ ⟨x, -, rfl⟩; exact (carrier_snd x.2).2)
    have ha0 : 0 < a.1.2 := lt_of_le_of_ne (carrier_snd a.2).1 (Ne.symm hab)
    by_cases ha1 : a.1.2 = 1
    · refine ⟨a, fun x _ => ?_, fun v hv => hv a ha⟩
      have : a = ⟨(0, 1), hapex⟩ := Subtype.ext (eq_apex a.2 ha1)
      rw [this]; exact hle x
    have hane : 0 < 1 - a.1.2 := by
      have := lt_of_le_of_ne (carrier_snd a.2).2 ha1
      linarith
    obtain ⟨m, hm, h1, -⟩ : ∃ m : ℕ, 1 ≤ m ∧ a.1.1 = m * (1 - a.1.2) ∧ 0 ≤ a.1.2 ∧ a.1.2 ≤ 1 :=
      a.2.resolve_left fun h => hab h.2
    have hqmem : ((m * (1 - β), β) : ℝ × ℝ) ∈ carrier :=
      Or.inr ⟨m, hm, rfl, ha0.le.trans (hle_β a ha), hβ1⟩
    refine ⟨⟨_, hqmem⟩, fun x hx => ?_, fun v hv => ?_⟩
    · have haq : comb.le ⊤ a ⟨_, hqmem⟩ :=
        le_top_iff.2 (Or.inr ⟨hle_β a ha, by simp only; rw [h1]; ring⟩)
      rcases htot x hx a ha with h | h
      · exact comb.le_trans h haq
      · obtain ⟨-, h2⟩ := (le_top_iff.1 h).resolve_left fun h => hab h.1
        refine le_top_iff.2 (Or.inr ⟨hle_β x hx, ?_⟩)
        have : x.1.1 = m * (1 - x.1.2) := mul_right_cancel₀ hane.ne' (by rw [h2, h1]; ring)
        simp only; rw [this]; ring
    · obtain ⟨-, h2⟩ := (le_top_iff.1 (hv a ha)).resolve_left fun h => hab h.1
      have hv1 : v.1.1 = m * (1 - v.1.2) := mul_right_cancel₀ hane.ne' (by rw [h2, h1]; ring)
      refine le_top_iff.2 (Or.inr ⟨csSup_le ⟨_, a, ha, rfl⟩ ?_, by simp only; rw [hv1]; ring⟩)
      rintro _ ⟨x, hx, rfl⟩
      rcases le_top_iff.1 (hv x hx) with ⟨h, -⟩ | ⟨h, -⟩
      · simp only; rw [h]; exact (carrier_snd v.2).1
      · exact h
  · -- `A` is in the half-line
    push Not at hbr
    have hv' : ∀ v : carrier, (∀ a ∈ A, comb.le ⊤ a v) → ∀ a ∈ A, a.1.1 * (1 - v.1.2) ≤ v.1.1 :=
      fun v hv a ha => by
        rcases le_top_iff.1 (hv a ha) with ⟨-, h⟩ | ⟨-, h⟩
        · exact h
        · rw [hbr a ha] at h; linarith
    have h1 : ∀ a ∈ A, 1 ≤ a.1.1 := fun a ha => by
      rcases a.2 with ⟨h, -⟩ | ⟨m, hm, h, -⟩
      · exact h
      · rw [h, hbr a ha]
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
    by_cases hbdd : BddAbove ((fun x : carrier => x.1.1) '' A)
    · set α := sSup ((fun x : carrier => x.1.1) '' A) with hα
      have hle_α : ∀ x ∈ A, x.1.1 ≤ α := fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
      refine ⟨⟨(α, 0), Or.inl ⟨(h1 _ ha₀).trans (hle_α _ ha₀), rfl⟩⟩, fun x hx => ?_, fun v hv => ?_⟩
      · exact le_top_iff.2 (Or.inl ⟨hbr x hx, by simpa using hle_α x hx⟩)
      · refine le_top_iff.2 (Or.inl ⟨rfl, ?_⟩)
        rcases (carrier_snd v.2).2.eq_or_lt with h | h
        · have := eq_apex v.2 h
          rw [this]; simp
        · have hpos : 0 < 1 - v.1.2 := by linarith
          rw [← le_div_iff₀ hpos]
          refine csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_
          rintro _ ⟨x, hx, rfl⟩
          rw [le_div_iff₀ hpos]; exact hv' v hv x hx
    · refine ⟨⟨(0, 1), hapex⟩, fun x _ => hle x, fun v hv => ?_⟩
      have : v = ⟨(0, 1), hapex⟩ := by
        refine Subtype.ext (eq_apex v.2 ?_)
        by_contra hne
        have hpos : 0 < 1 - v.1.2 := by
          have := lt_of_le_of_ne (carrier_snd v.2).2 hne
          linarith
        refine hbdd ⟨v.1.1 / (1 - v.1.2), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        simp only
        rw [le_div_iff₀ hpos]; exact hv' v hv x hx
      rw [this]
      exact comb.le_refl trivial

/-- The comb is not complete towards the future: `(n + 1, 0)` is before `(0, 1)`, and does not
converge. -/
theorem not_futureComplete : ¬ comb.FutureComplete := by
  intro h
  have hapex : ((0, 1) : ℝ × ℝ) ∈ carrier := Or.inr ⟨1, le_rfl, by simp, by simp, le_rfl⟩
  have hmem : ∀ n : ℕ, (((n : ℝ) + 1, 0) : ℝ × ℝ) ∈ carrier := fun n =>
    Or.inl ⟨by simp, rfl⟩
  obtain ⟨p, hp⟩ := h (fun n => ⟨_, hmem n⟩) ⟨(0, 1), hapex⟩
    (fun n => le_top_iff.2 (Or.inl ⟨rfl, by simp⟩)) fun n => le_top_iff.2 (Or.inl ⟨rfl, by simp⟩)
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop (𝓝 p.1.1) :=
    ((continuous_fst.comp continuous_subtype_val).tendsto p).comp hp
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) _ h1

end Comb

/-- **DEC-21 does not give completeness without local compactness**: the comb is Hausdorff, second
countable, causal, causally arc-connected, with `≤` closed; its chains have suprema; it is not complete.
A supremum there is not a limit. -/
theorem not_causallyCompleteOrder_imp_complete :
    ¬ ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] (D : Causality N),
      D.IsCausal → D.CausallyArcConnected → IsClosed {z : N × N | D.le ⊤ z.1 z.2} →
      D.HasChainSups → D.CausallyCompleteOrder → D.Complete :=
  fun h => Comb.not_futureComplete (h Comb.carrier Comb.comb Comb.isCausal
    (arcCausality_causallyArcConnected Comb.continuous_γ) Comb.isClosed_le Comb.hasChainSups
    Comb.hasChainSups.causallyCompleteOrder).2

end Causal
