import Benzecri.Chapter3.ProprieteI

/-!
# `Benzecri.Chapter3.ContactNonDegenere` — the contact set with `B ≠ A ≠ C` (Chapter 3 § 5, Prop. 6)

J.-P. Benzécri, *Sur les variétés localement affines et localement projectives*, Bull. SMF 88
(1960) 229–332, Chapter 3 § 5, journal p. 278; transcription
`papers/benzecri/legacy/labeled/benzecri1960_ch3.tex`. Target T-bz-c3-contact-nd, the question left
open by DEC-236 (c). Over an arbitrary real vector space `E`, no topology.

* `bzprop:c3s5p6_contact_convexe` — `benzecri1960_ch3.tex:1244` (Prop. 6). Not marked here: its mark
  is in `Benzecri/Chapter3/ProprieteI.lean`, in the form that DEC-236 (c) rules
  (`convex_ensembleContact_of_convex_union`: Déf. 2 as printed, `U ∪ V` convex). This file proves the
  proposition for the points `A` of Déf. 2 that have `B ≠ A` and `C ≠ A`, for all disjoint convex
  `U`, `V`, no hypothesis on `U ∪ V`: `convex_ensembleContactND`.

> **Définition 2.** Soient $U$, $V$ deux convexes tels que $U\cap V=\emptyset$. On appelle
> *ensemble de contact* de $U$ et $V$ l'ensemble $F$ des points $A$ tels qu'il existe deux points
> $B$ et $C$ alignés avec $A$, et tels que $)B, A(\subset U$; $)A, C(\subset V$ (comme dans § 1,
> déf. 1, $)A, A($ désigne $\{A\}$).
>
> **Proposition 6.** L'ensemble de contact $F$ de deux convexes est conxexe. [sic: convexe]

## The proof

`mem_ensembleContactND_iff`: for `U ∩ V = ∅`, such a point `A` is one for which some vector `v` has
`A - t v ∈ U` and `A + t v ∈ V` for all `0 < t < 1`: `A` is between `B` and `C`, since on the same side
the two segments would meet, and the longer segment may be shortened until `A` is the midpoint. The
condition passes to convex combinations of `(A, v)`. The sentences of the printed proof are true for
these points; the shortening is the argument that its last one (« le segment `(AA')` est contenu dans
l'ensemble de contact de ces deux enveloppes convexes ») does not give.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| Prop. 6: « deux convexes », Déf. 2: `U ∩ V = ∅` | ✓ carried: `Convex ℝ U`, `Convex ℝ V`, `Disjoint U V` |
| Déf. 2: « `B` et `C` alignés avec `A` » | ✓ `Collinear ℝ {B, A, C}`, as `ensembleContact` |
| Déf. 2: « `)A, A(` désigne `{A}` » | ⚠ strengthened: `B ≠ A`, `C ≠ A` are asked for, which the printed convention does not |

## SCOPE (disclosed)

* `ensembleContactND` is not Déf. 2: the printed convention allows `B = A` and `C = A`, and with these
  points Prop. 6 is false (`not_convex_ensembleContact`). For the two sets of that counterexample
  `ensembleContactND` is empty (`ensembleContactND_cex`).
* A contact point outside `ensembleContactND` is in `U ∪ V` (`ensembleContact_subset`). So Prop. 6 can
  only fail for two points one of which, at least, is such a point.
* It cannot replace Déf. 2 in Prop. 7, whose proof takes for `F` the contact set of `V` and `W - V` and
  states `H ∩ W = F`: for `W = {|y| ≤ x}` and `V = {0 ≤ y ≤ x}` in `ℝ²`, which meet every hypothesis of
  Prop. 7, the vertex `0` is a contact point and is not in `ensembleContactND` (`coin_prop7`).
* Instance: the two open half-planes of `ℝ²`, whose union is not convex, so that the form of record
  does not apply to them; `ensembleContactND` is the line between them (`ensembleContactND_demiPlans`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set

namespace Benzecri

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The points of Déf. 2's contact set that have `B ≠ A` and `C ≠ A`. -/
def ensembleContactND (U V : Set E) : Set E :=
  {A | ∃ B C : E, B ≠ A ∧ C ≠ A ∧ Collinear ℝ ({B, A, C} : Set E) ∧ openSegment ℝ B A ⊆ U ∧
    openSegment ℝ A C ⊆ V}

theorem ensembleContactND_subset (U V : Set E) : ensembleContactND U V ⊆ ensembleContact U V := by
  rintro A ⟨B, C, -, -, h⟩; exact ⟨B, C, h⟩

/-- A contact point is in `ensembleContactND` or in `U ∪ V`: `B = A` gives `A ∈ U`, `C = A` gives
`A ∈ V`. -/
theorem ensembleContact_subset (U V : Set E) :
    ensembleContact U V ⊆ ensembleContactND U V ∪ (U ∪ V) := by
  rintro A ⟨B, C, hcol, hB, hC⟩
  by_cases h1 : B = A
  · subst h1; rw [openSegment_same] at hB; exact Or.inr (Or.inl (hB rfl))
  by_cases h2 : C = A
  · subst h2; rw [openSegment_same] at hC; exact Or.inr (Or.inr (hC rfl))
  exact Or.inl ⟨B, C, h1, h2, hcol, hB, hC⟩

/-- For disjoint `U`, `V`: `A` is a contact point with `B ≠ A ≠ C` iff there is a vector `v` with
`A - t v ∈ U` and `A + t v ∈ V` for all `0 < t < 1`. -/
theorem mem_ensembleContactND_iff {U V : Set E} (hUV : Disjoint U V) {A : E} :
    A ∈ ensembleContactND U V ↔
      ∃ v : E, ∀ t : ℝ, 0 < t → t < 1 → A - t • v ∈ U ∧ A + t • v ∈ V := by
  constructor
  · rintro ⟨B, C, hB, hC, hcol, hBU, hCV⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, B - A = r • (C - A) := by
      obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := A) (by simp)).1 hcol
      obtain ⟨r₁, h₁⟩ := hv B (by simp)
      obtain ⟨r₂, h₂⟩ := hv C (by simp)
      rw [vadd_eq_add] at h₁ h₂
      have h0 : r₂ ≠ 0 := by rintro rfl; exact hC (by rw [h₂]; simp)
      refine ⟨r₁ / r₂, ?_⟩
      rw [h₁, h₂, add_sub_cancel_right, add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ h0]
    have hU : ∀ t : ℝ, 0 < t → t < 1 → A + (t * r) • (C - A) ∈ U := fun t h0 h1 =>
      hBU ⟨t, 1 - t, h0, by linarith, by ring, by rw [mul_smul, ← hr]; module⟩
    have hV : ∀ t : ℝ, 0 < t → t < 1 → A + t • (C - A) ∈ V := fun t h0 h1 =>
      hCV ⟨1 - t, t, by linarith, h0, by ring, by module⟩
    have hr0 : r ≠ 0 := by
      rintro rfl; rw [zero_smul] at hr; exact hB (sub_eq_zero.1 hr)
    -- `B` and `C` are on two sides of `A`: on one side the two segments would meet
    have hneg : r < 0 := by
      by_contra h
      have hpos : 0 < r := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hr0)
      have h1 := hU (1 / (1 + r)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
      have h2 := hV (1 / (1 + r) * r) (by positivity)
        (by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith)
      exact Set.disjoint_left.1 hUV h1 h2
    -- the longer segment is shortened
    set s : ℝ := min 1 (-r)
    have hs : 0 < s := lt_min one_pos (by linarith)
    refine ⟨s • (C - A), fun t h0 h1 => ⟨?_, ?_⟩⟩
    · have := hU (t * s / (-r)) (div_pos (mul_pos h0 hs) (by linarith)) (by
        rw [div_lt_one (by linarith)]
        have : s ≤ -r := min_le_right _ _
        nlinarith)
      have e : t * s / (-r) * r = -(t * s) := by field_simp
      rw [e] at this
      convert this using 1
      module
    · have := hV (t * s) (mul_pos h0 hs) (by
        have : s ≤ 1 := min_le_left _ _
        nlinarith)
      rwa [mul_smul] at this
  · rintro ⟨v, hv⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      have := hv (1 / 2) (by norm_num) (by norm_num)
      simp only [smul_zero, sub_zero, add_zero] at this
      exact Set.disjoint_left.1 hUV this.1 this.2
    refine ⟨A - v, A + v, by simpa using hv0, by simpa using hv0, ?_, ?_, ?_⟩
    · refine (collinear_iff_of_mem (p₀ := A) (by simp)).2 ⟨v, ?_⟩
      rintro p (rfl | rfl | rfl)
      · exact ⟨-1, by rw [vadd_eq_add]; module⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by rw [vadd_eq_add]; module⟩
    · rintro x ⟨a, b, ha, hb, hab, rfl⟩
      convert (hv a ha (by linarith)).1 using 1
      obtain rfl : b = 1 - a := by linarith
      module
    · rintro x ⟨a, b, ha, hb, hab, rfl⟩
      convert (hv b hb (by linarith)).2 using 1
      obtain rfl : a = 1 - b := by linarith
      module

/-- **Prop. 6 for the contact points with `B ≠ A ≠ C`**: for all disjoint convex `U`, `V` they form a
convex set. No hypothesis on `U ∪ V`. -/
theorem convex_ensembleContactND {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V)
    (hUV : Disjoint U V) : Convex ℝ (ensembleContactND U V) := by
  intro A hA A' hA' a b ha hb hab
  obtain ⟨v, hv⟩ := (mem_ensembleContactND_iff hUV).1 hA
  obtain ⟨v', hv'⟩ := (mem_ensembleContactND_iff hUV).1 hA'
  refine (mem_ensembleContactND_iff hUV).2 ⟨a • v + b • v', fun t h0 h1 => ⟨?_, ?_⟩⟩
  · convert hU (hv t h0 h1).1 (hv' t h0 h1).1 ha hb hab using 1; module
  · convert hV (hv t h0 h1).2 (hv' t h0 h1).2 ha hb hab using 1; module

/-! ### Instances -/

/-- The two disjoint convex sets that refute Prop. 6 as printed have no contact point with
`B ≠ A ≠ C`. -/
theorem ensembleContactND_cex : ensembleContactND cexU cexV = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun A hA => ?_
  obtain ⟨⟨vx, vy, vz⟩, hv⟩ := (mem_ensembleContactND_iff disjoint_cexU_cexV).1 hA
  obtain ⟨x, y, z⟩ := A
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hv (1 / 4) (by norm_num) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2 h3 h4 k1 k2 k3 k4
  have ey : y = 0 := by linarith
  have ez : z = 0 := by linarith
  have evy : vy = 0 := by linarith
  have evz : vz = 0 := by linarith
  subst ey ez evy evz
  rcases h2 with h2 | ⟨-, h2⟩
  · linarith
  rcases h4 with h4 | ⟨-, h4⟩
  · linarith
  rcases k2 with k2 | ⟨-, k2⟩
  · linarith
  linarith

/-- **Instance**: the open half-planes `y < 0` and `y > 0` of `ℝ²` are convex and disjoint, their
union is not convex, and the points `A` with `B ≠ A ≠ C` are those of the line `y = 0`. -/
theorem ensembleContactND_demiPlans :
    Convex ℝ {p : ℝ × ℝ | p.2 < 0} ∧ Convex ℝ {p : ℝ × ℝ | 0 < p.2} ∧
      Disjoint {p : ℝ × ℝ | p.2 < 0} {p : ℝ × ℝ | 0 < p.2} ∧
      ¬ Convex ℝ ({p : ℝ × ℝ | p.2 < 0} ∪ {p : ℝ × ℝ | 0 < p.2}) ∧
      ensembleContactND {p : ℝ × ℝ | p.2 < 0} {p : ℝ × ℝ | 0 < p.2} = {p | p.2 = 0} := by
  have hd : Disjoint {p : ℝ × ℝ | p.2 < 0} {p : ℝ × ℝ | 0 < p.2} :=
    Set.disjoint_left.2 fun p h1 h2 => lt_asymm (show p.2 < 0 from h1) h2
  refine ⟨(convex_Iio (0 : ℝ)).is_linear_preimage (LinearMap.snd ℝ ℝ ℝ).isLinear,
    (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.snd ℝ ℝ ℝ).isLinear, hd, fun h => ?_, ?_⟩
  · have := h (x := (0, -1)) (Or.inl (by simp)) (y := (0, 1)) (Or.inr (by simp))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp at this
  · ext ⟨x, y⟩
    rw [mem_ensembleContactND_iff hd]
    constructor
    · rintro ⟨⟨vx, vy⟩, hv⟩
      simp only [mem_setOf_eq, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul] at hv ⊢
      by_contra hy
      -- a point off the line is at a distance `|y|` from it
      have key : ∀ t : ℝ, 0 < t → t < 1 → |y| < t * vy := fun t h0 h1 =>
        abs_lt.2 ⟨by linarith [(hv t h0 h1).2], by linarith [(hv t h0 h1).1]⟩
      have hpos : 0 < |y| := abs_pos.2 hy
      have hvy : 0 < vy := by
        have := key (1 / 2) (by norm_num) (by norm_num)
        linarith
      have := key (|y| / (|y| + vy)) (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith)
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at this
      nlinarith
    · intro hy
      have hy' : y = 0 := hy
      subst hy'
      refine ⟨(0, 1), fun t h0 _ => ⟨?_, ?_⟩⟩ <;>
        simp only [mem_setOf_eq, Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_add_mk, smul_eq_mul] <;>
        linarith

/-- **Déf. 2's degenerate points are needed in the proof of Prop. 7**, which states `H ∩ W = F`: in `ℝ²` let `W = {|y| ≤ x}` and
`V = {0 ≤ y ≤ x}`. They are nonempty, convex, of the same support, `V` is closed, `V ≠ W` and `I(V, W)`
(the hypotheses of Prop. 7); `0` is a contact point of `W - V` and `V`, on the separating line `y = 0`
and in `W`, and it has no `B ≠ A ≠ C`. -/
theorem coin_prop7 :
    let W : Set (ℝ × ℝ) := {p | -p.1 ≤ p.2 ∧ p.2 ≤ p.1}
    let V : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1}
    V.Nonempty ∧ Convex ℝ W ∧ Convex ℝ V ∧ affineSpan ℝ V = affineSpan ℝ W ∧ IsClosed V ∧ V ≠ W ∧
      ProprieteI V W ∧ (0 : ℝ × ℝ) ∈ ensembleContact (W \ V) V ∧
      (0 : ℝ × ℝ) ∉ ensembleContactND (W \ V) V := by
  intro W V
  have hW : Convex ℝ W := by
    rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h1', h2'⟩ a b ha hb -
    simp only at h1 h2 h1' h2'
    constructor <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;>
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h1' hb,
        mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h2' hb]
  have hV : Convex ℝ V := by
    rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h1', h2'⟩ a b ha hb -
    simp only at h1 h2 h1' h2'
    constructor <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;>
      nlinarith [mul_nonneg ha h1, mul_nonneg hb h1',
        mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left h2' hb]
  have hVW : V ⊆ W := fun p hp => ⟨by linarith [hp.1, hp.2], hp.2⟩
  have hdiff : W \ V = {p | -p.1 ≤ p.2 ∧ p.2 < 0} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      exact ⟨h1, not_le.1 fun h0 => h ⟨h0, h2⟩⟩
    · rintro ⟨h1, h2⟩
      simp only at h1 h2
      exact ⟨⟨h1, by simp only; linarith⟩, fun h => not_lt.2 h.1 h2⟩
  have hU : Convex ℝ (W \ V) := by
    rw [hdiff]
    refine convex_iff_forall_pos.2 ?_
    rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h1', h2'⟩ a b ha hb -
    simp only at h1 h2 h1' h2'
    constructor <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;>
      nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h1' hb.le,
        mul_neg_of_pos_of_neg ha h2, mul_neg_of_pos_of_neg hb h2']
  have hspan : affineSpan ℝ V = ⊤ := by
    have ho : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)
    refine top_le_iff.1 ((ho.affineSpan_eq_top ⟨(2, 1), by norm_num, by norm_num⟩).symm.le.trans ?_)
    exact affineSpan_mono ℝ fun p hp => ⟨hp.1.le, hp.2.le⟩
  have hd : Disjoint (W \ V) V := disjoint_sdiff_left
  refine ⟨⟨0, le_rfl, le_rfl⟩, hW, hV, ?_, ?_, ?_, ⟨hVW, hV, hU⟩, ?_, ?_⟩
  · rw [hspan]
    exact (top_le_iff.1 (hspan.symm.le.trans (affineSpan_mono ℝ hVW))).symm
  · exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_fst)
  · intro h
    have : ((1, -1) : ℝ × ℝ) ∈ V := by rw [h]; constructor <;> norm_num
    exact absurd this.1 (by norm_num)
  · refine ⟨(1, -1), 0, ?_, ?_, ?_⟩
    · rw [pair_eq_singleton]; exact collinear_pair ℝ _ _
    · rw [hdiff]
      rintro p ⟨a, b, ha, hb, hab, rfl⟩
      simp only [mem_setOf_eq, smul_zero, add_zero, Prod.smul_mk, smul_eq_mul]
      constructor <;> linarith
    · rw [openSegment_same]
      exact singleton_subset_iff.2 ⟨le_rfl, le_rfl⟩
  · rw [mem_ensembleContactND_iff hd, hdiff]
    rintro ⟨⟨vx, vy⟩, hv⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hv (1 / 2) (by norm_num) (by norm_num)
    simp only [zero_sub, zero_add, Prod.smul_mk, Prod.neg_mk, smul_eq_mul] at h1 h2 h3 h4
    linarith

end Benzecri
