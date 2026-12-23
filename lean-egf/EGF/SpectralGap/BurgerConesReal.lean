import EGF.SpectralGap.BurgerCones

/-!
# Burger's cone lemma on `ℝ² ∖ {0}`: the cone-union form holds iff `|m m'| ≥ 1`

`theo:spectral_gap_tori` — `main.tex:811` (the theorem `main.tex:810–817`, its use
`main.tex:818`). Not marked: this file proves no item of Bekka–Guivarc'h's Theorem 5, and nothing
about a spectral gap. It settles the boundary that `EGF/SpectralGap/BurgerCones.lean` left between
`EGF.burger_lemma_real` (`|m|, |m'| ≥ 1`) and `EGF.burger_real_fails_of_abs_mul_lt_one`
(`|m m'| < 1`).

**For completeness only: it improves no constant in use.** The certified gap `1807/94400` of the
four minimal moves (`EGF.minimalMoves_normGap_sharp`, `EGF/SpectralGap/FourMovesSharp.lean`) does
not come from this lemma. The older `23/2640` (`EGF/SpectralGap/BurgerTorus.lean`) uses the sum form
on `ℤ²`, where `|m m'| ≥ 1` only says `m ≠ 0` and `m' ≠ 0`, a case already covered
(`EGF.burgerConclusion_quarter_iff`). The constant `1/4` stays `1/4`.

> Let $H$ be a countable subgroup of $\mathrm{Aff}(\mathbb T^d)$. The following properties are
> equivalent: (i) The action of H on $\mathbb{T}$ does not have a spectral gap. (ii) There exists
> a non-trivial $H$-invariant factor torus $\overline{\mathbb T}$ such that the projection of $H$
> on $\mathrm{Aut}(\overline {\mathbb T})$ is amenable. (`main.tex:812–815`)

The cited lemma is `shalom1999bounded` Lemma 2.2 (Burger), quoted in
`EGF/SpectralGap/BurgerCones.lean`; it is the case `m = m' = 1`.

## What is proved

Here `up t = [[1, t], [0, 1]]`, `lo t = [[1, 0], [t, 1]]`, and `A, B, C, D` are the half-open cone
pairs of `EGF/SpectralGap/BurgerCones.lean`.

| | |
|---|---|
| `burgerConeAB_iff`, `burgerConeCD_iff` | on `ℝ²`, `A ∪ B` is `{x > 0, y ≥ 0}` and its antipode, `C ∪ D` is `{x ≤ 0, y > 0}` and its antipode; the origin is in neither |
| `burger_two_images` | two disjoint measurable subsets of `Y` have together at most the mass of `Y`; for two images of `Y`, the two losses add up to at least `ν(Y)` |
| `burger_real_sum_defects` | the sum form: for `m, m' > 0` and `m m' ≥ 1`, the losses of `up m`, `lo m'` on `A ∪ B` and of `up (-m)`, `lo (-m')` on `C ∪ D` add up to at least `ν(ℝ² ∖ {0})` |
| `burger_real_coneUnion_loss` | for `|m m'| ≥ 1`, either sign of `m` and of `m'`: one of the four shears makes one of the two cone unions lose at least `1/4` |
| `burger_real_coneUnion_iff_of_pos` | for each `c` with `0 < c ≤ 1/4`: the cone-union form with constant `c` holds iff `1 ≤ |m m'|` |
| `burger_real_coneUnion_iff` | the case `c = 1/4` |

The proof. For `m, m' > 0`, `up m` and `lo m'` map `A ∪ B` into itself. If `up m a = lo m' b` with
`a₀ > 0`, `a₁ ≥ 0`, then `b₀ = a₀ + m a₁ > 0`, so `b₁ ≥ 0` and
`a₁ = m' b₀ + b₁ ≥ m' a₀ + m m' a₁ > a₁`, absurd: the two images are disjoint. The strict inequality
comes from `m' a₀ > 0`, so `m m' = 1` is allowed. The same holds on `C ∪ D` for `up (-m)` and
`lo (-m')`. Signs: the set of four shears depends on `|m|, |m'|` only (`EGF.burgerShears_abs`).

## Hypothesis checklist

| hypothesis (Shalom's Lemma 2.2) | here |
|---|---|
| `ν` a finitely additive probability on the Borel sets of `ℝ² ∖ {0}` | ✓ carried: `ν` is a real set function, nonnegative and additive on disjoint Borel sets of `ℝ²`, with `ν({0}ᶜ) = 1`; no countable additivity; the value of `ν` at `{0}` is free and unused |
| `g ∈ {T^±, S^±}`, that is `m = m' = 1` | ⚠ weakened: any real `m, m'` with `|m m'| ≥ 1`, necessary for the cone-union form |
| "a Borel set `Y`" | ✓ carried; conclusion strengthened: `Y` is `A ∪ B` or `C ∪ D` |

## SCOPE (disclosed)

`theo:spectral_gap_tori` is unmarked. The equivalence is about the cone-union form only, `Y` in
`{A ∪ B, C ∪ D}`. Shalom's form with an arbitrary Borel `Y` is not refuted for `|m m'| < 1`: at
`m = m' = 1/2` it holds with a constant `≥ 1/8`, since `up(1/2)² = up 1` and `lo(1/2)² = lo 1`
(remark, not proved here). That `1/4` is the best constant on `ℝ²` is not claimed (on `ℤ²` it is
`EGF.burger_isGreatest`). "Moved by" is `|ν(gY) − ν(Y)|` with `gY` the image of `Y`. The converse
direction is `EGF.burger_real_fails_of_abs_mul_lt_one` (a point mass). No `sorry`, no named `Prop`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace EGF

open Matrix

/-- On `ℝ²`, `A ∪ B` is the quadrant `{x > 0, y ≥ 0}` and its antipode. -/
theorem burgerConeAB_iff (k : Fin 2 → ℝ) :
    k ∈ (burgerConeA ∪ burgerConeB : Set (Fin 2 → ℝ)) ↔
      (0 < k 0 ∧ 0 ≤ k 1) ∨ (k 0 < 0 ∧ k 1 ≤ 0) := by
  simp only [burgerConeA, burgerConeB, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ((h | h) | (h | h)) <;> [left; right; left; right] <;> constructor <;>
      linarith [h.1, h.2]
  · rintro (h | h)
    · rcases lt_or_ge (k 1) (k 0) with h' | h'
      · exact Or.inl (Or.inl ⟨h.1, h.2, h'⟩)
      · exact Or.inr (Or.inl ⟨h.1, h'⟩)
    · rcases lt_or_ge (k 0) (k 1) with h' | h'
      · exact Or.inl (Or.inr ⟨h.1, h.2, h'⟩)
      · exact Or.inr (Or.inr ⟨h.1, h'⟩)

/-- On `ℝ²`, `C ∪ D` is the quadrant `{x ≤ 0, y > 0}` and its antipode. -/
theorem burgerConeCD_iff (k : Fin 2 → ℝ) :
    k ∈ (burgerConeC ∪ burgerConeD : Set (Fin 2 → ℝ)) ↔
      (k 0 ≤ 0 ∧ 0 < k 1) ∨ (0 ≤ k 0 ∧ k 1 < 0) := by
  simp only [burgerConeC, burgerConeD, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ((h | h) | (h | h)) <;> [left; right; left; right] <;> constructor <;>
      linarith [h.1, h.2]
  · rintro (h | h)
    · rcases lt_or_ge 0 (k 0 + k 1) with h' | h'
      · exact Or.inl (Or.inl ⟨h.1, h'⟩)
      · exact Or.inr (Or.inl ⟨h.2, h'⟩)
    · rcases lt_or_ge (k 0 + k 1) 0 with h' | h'
      · exact Or.inl (Or.inr ⟨h.1, h'⟩)
      · exact Or.inr (Or.inr ⟨h.2, h'⟩)

/-- Two disjoint measurable sets inside `Y` have together at most the mass of `Y`, for `ν`
nonnegative and finitely additive on the measurable sets. Equivalently
`ν Y ≤ (ν Y - ν U) + (ν Y - ν V)`: two disjoint images of `Y` inside `Y` lose at least `ν Y`
together. -/
theorem burger_two_images {ν : Set (Fin 2 → ℝ) → ℝ} (hnn : ∀ S, MeasurableSet S → 0 ≤ ν S)
    (hadd : ∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T → ν (S ∪ T) = ν S + ν T)
    {U V Y : Set (Fin 2 → ℝ)} (hU : MeasurableSet U) (hV : MeasurableSet V) (hY : MeasurableSet Y)
    (hUY : U ⊆ Y) (hVY : V ⊆ Y) (hUV : Disjoint U V) : ν U + ν V ≤ ν Y := by
  have h := hadd (U ∪ V) (Y \ (U ∪ V)) (hU.union hV) (hY.diff (hU.union hV))
    Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel (Set.union_subset hUY hVY), hadd U V hU hV hUV] at h
  linarith [hnn _ (hY.diff (hU.union hV))]

/-- **The sum form on `ℝ²`**, for `m, m' > 0` with `m m' ≥ 1`: the four losses, of `up m` and
`lo m'` on `A ∪ B` and of `up (-m)` and `lo (-m')` on `C ∪ D`, add up to at least the mass off the
origin. No normalisation of `ν`. `EGF.burger_sum_defects_of_additive` is the case `m, m' ≥ 1`
(over any ordered ring). -/
theorem burger_real_sum_defects {m m' : ℝ} (hm : 0 < m) (hm' : 0 < m') (h : 1 ≤ m * m')
    (ν : Set (Fin 2 → ℝ) → ℝ) (hnn : ∀ S, MeasurableSet S → 0 ≤ ν S)
    (hadd : ∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T → ν (S ∪ T) = ν S + ν T) :
    ν {0}ᶜ ≤
      (ν (burgerConeA ∪ burgerConeB) - ν ((shearUp m *ᵥ ·) '' (burgerConeA ∪ burgerConeB))) +
      (ν (burgerConeA ∪ burgerConeB) - ν ((shearLo m' *ᵥ ·) '' (burgerConeA ∪ burgerConeB))) +
      (ν (burgerConeC ∪ burgerConeD) - ν ((shearUp (-m) *ᵥ ·) '' (burgerConeC ∪ burgerConeD))) +
      (ν (burgerConeC ∪ burgerConeD) -
        ν ((shearLo (-m') *ᵥ ·) '' (burgerConeC ∪ burgerConeD))) := by
  have mQ : MeasurableSet (burgerConeA ∪ burgerConeB : Set (Fin 2 → ℝ)) :=
    measurableSet_burgerConeA.union measurableSet_burgerConeB
  have mR : MeasurableSet (burgerConeC ∪ burgerConeD : Set (Fin 2 → ℝ)) :=
    measurableSet_burgerConeC.union measurableSet_burgerConeD
  have mU : ∀ (t : ℝ) {S}, MeasurableSet S → MeasurableSet ((shearUp t *ᵥ ·) '' S) :=
    fun t S hS => by rw [image_shearUp]; exact measurable_shearUp_mulVec _ hS
  have mL : ∀ (t : ℝ) {S}, MeasurableSet S → MeasurableSet ((shearLo t *ᵥ ·) '' S) :=
    fun t S hS => by rw [image_shearLo]; exact measurable_shearLo_mulVec _ hS
  -- `up m` and `lo m'` map `A ∪ B` into itself, with disjoint images
  have a1 := burger_two_images hnn hadd (mU m mQ) (mL m' mQ) mQ
    (by
      rintro _ ⟨a, ha, rfl⟩
      rw [burgerConeAB_iff] at *
      simp only [shearUp_mulVec, cons_val_zero, cons_val_one]
      rcases ha with ⟨p, q⟩ | ⟨p, q⟩
      · left; constructor <;> nlinarith [mul_nonneg hm.le q]
      · right; constructor <;> nlinarith [mul_nonneg hm.le (neg_nonneg.2 q)])
    (by
      rintro _ ⟨a, ha, rfl⟩
      rw [burgerConeAB_iff] at *
      simp only [shearLo_mulVec, cons_val_zero, cons_val_one]
      rcases ha with ⟨p, q⟩ | ⟨p, q⟩
      · left; constructor <;> nlinarith [mul_pos hm' p]
      · right; constructor <;> nlinarith [mul_pos hm' (neg_pos.2 p)])
    (by
      rw [Set.disjoint_left]
      rintro k ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      rw [burgerConeAB_iff] at ha hb
      have e0 : b 0 = a 0 + m * a 1 := by simpa using congrFun hab 0
      have e1 : m' * b 0 + b 1 = a 1 := by simpa using congrFun hab 1
      rw [e0] at e1 hb
      rcases ha with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hb with ⟨r, s⟩ | ⟨r, s⟩
      · nlinarith [mul_nonneg (sub_nonneg.2 h) q, mul_pos hm' p]
      · nlinarith [mul_nonneg hm.le q]
      · nlinarith [mul_nonneg hm.le (neg_nonneg.2 q)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 q), mul_pos hm' (neg_pos.2 p)])
  -- `up (-m)` and `lo (-m')` map `C ∪ D` into itself, with disjoint images
  have a2 := burger_two_images hnn hadd (mU (-m) mR) (mL (-m') mR) mR
    (by
      rintro _ ⟨a, ha, rfl⟩
      rw [burgerConeCD_iff] at *
      simp only [shearUp_mulVec, cons_val_zero, cons_val_one]
      rcases ha with ⟨p, q⟩ | ⟨p, q⟩
      · left; constructor <;> nlinarith [mul_pos hm q]
      · right; constructor <;> nlinarith [mul_pos hm (neg_pos.2 q)])
    (by
      rintro _ ⟨a, ha, rfl⟩
      rw [burgerConeCD_iff] at *
      simp only [shearLo_mulVec, cons_val_zero, cons_val_one]
      rcases ha with ⟨p, q⟩ | ⟨p, q⟩
      · left; constructor <;> nlinarith [mul_nonneg hm'.le (neg_nonneg.2 p)]
      · right; constructor <;> nlinarith [mul_nonneg hm'.le p])
    (by
      rw [Set.disjoint_left]
      rintro k ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      rw [burgerConeCD_iff] at ha hb
      have e0 : b 0 = a 0 - m * a 1 := by simpa [sub_eq_add_neg] using congrFun hab 0
      have e1 : b 1 = a 1 + m' * b 0 := by
        have : -(m' * b 0) + b 1 = a 1 := by simpa using congrFun hab 1
        linarith
      rw [e1, e0] at hb
      rcases ha with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hb with ⟨r, s⟩ | ⟨r, s⟩
      · nlinarith [mul_nonneg (sub_nonneg.2 h) q.le, mul_nonneg hm'.le (neg_nonneg.2 p)]
      · nlinarith [mul_pos hm q]
      · nlinarith [mul_pos hm (neg_pos.2 q)]
      · nlinarith [mul_nonneg (sub_nonneg.2 h) (neg_pos.2 q).le, mul_nonneg hm'.le p])
  have tot := hadd _ _ mQ mR disjoint_burgerHalves
  rw [burgerCone_union] at tot
  linarith

/-- The loss form, for real `m, m'` of any sign with `|m m'| ≥ 1`: for a finitely additive
probability on the Borel sets of `ℝ² ∖ {0}`, one of the four shears makes `A ∪ B` or `C ∪ D` lose at
least `1/4`. -/
theorem burger_real_coneUnion_loss {m m' : ℝ} (h : 1 ≤ |m * m'|)
    (ν : Set (Fin 2 → ℝ) → ℝ) (hnn : ∀ S, MeasurableSet S → 0 ≤ ν S)
    (hadd : ∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T → ν (S ∪ T) = ν S + ν T)
    (h1 : ν {0}ᶜ = 1) :
    ∃ g ∈ burgerShears m m', ∃ Y ∈ (burgerHalves : Set (Set (Fin 2 → ℝ))),
      1 / 4 ≤ ν Y - ν ((g *ᵥ ·) '' Y) := by
  have hne : m * m' ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; norm_num at h
  have key := burger_real_sum_defects (abs_pos.2 (left_ne_zero_of_mul hne))
    (abs_pos.2 (right_ne_zero_of_mul hne)) (by rwa [← abs_mul]) ν hnn hadd
  rw [h1] at key
  rw [burgerShears_abs]
  by_contra hc
  push Not at hc
  have c1 := hc (shearUp |m|) (by simp [burgerShears]) _ burgerConeAB_mem_burgerHalves
  have c2 := hc (shearLo |m'|) (by simp [burgerShears]) _ burgerConeAB_mem_burgerHalves
  have c3 := hc (shearUp (-|m|)) (by simp [burgerShears]) _ burgerConeCD_mem_burgerHalves
  have c4 := hc (shearLo (-|m'|)) (by simp [burgerShears]) _ burgerConeCD_mem_burgerHalves
  linarith

/-- The threshold does not depend on the constant: for `0 < c ≤ 1/4`, the cone-union form with
constant `c` holds on `ℝ² ∖ {0}` iff `|m m'| ≥ 1`. -/
theorem burger_real_coneUnion_iff_of_pos (m m' : ℝ) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 4) :
    (∀ ν : Set (Fin 2 → ℝ) → ℝ, (∀ S, MeasurableSet S → 0 ≤ ν S) →
      (∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T → ν (S ∪ T) = ν S + ν T) →
      ν {0}ᶜ = 1 → ∃ g ∈ burgerShears m m', ∃ Y ∈ (burgerHalves : Set (Set (Fin 2 → ℝ))),
        c ≤ |ν ((g *ᵥ ·) '' Y) - ν Y|) ↔ 1 ≤ |m * m'| := by
  constructor
  · intro H
    by_contra hlt
    obtain ⟨ν, hnn, hadd, h1, hfix⟩ := burger_real_fails_of_abs_mul_lt_one (not_le.1 hlt)
    obtain ⟨g, hg, Y, hY, h⟩ := H ν hnn hadd h1
    rw [hfix g hg Y hY, sub_self, abs_zero] at h
    exact absurd h (not_le.2 hc0)
  · intro h ν hnn hadd h1
    obtain ⟨g, hg, Y, hY, hl⟩ := burger_real_coneUnion_loss h ν hnn hadd h1
    exact ⟨g, hg, Y, hY, by
      rw [abs_sub_comm]; exact hc.trans (hl.trans (le_abs_self _))⟩

/-- **The cone-union form of Burger's lemma on `ℝ² ∖ {0}` holds iff `|m m'| ≥ 1`**: every
finitely additive probability on the Borel sets of `ℝ² ∖ {0}` is moved by at least `1/4` by one of
`up (±m)`, `lo (±m')` on `A ∪ B` or on `C ∪ D`, exactly when `|m m'| ≥ 1` (`m, m'` real, of any
sign, zero included). -/
theorem burger_real_coneUnion_iff (m m' : ℝ) :
    (∀ ν : Set (Fin 2 → ℝ) → ℝ, (∀ S, MeasurableSet S → 0 ≤ ν S) →
      (∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T → ν (S ∪ T) = ν S + ν T) →
      ν {0}ᶜ = 1 → ∃ g ∈ burgerShears m m', ∃ Y ∈ (burgerHalves : Set (Set (Fin 2 → ℝ))),
        1 / 4 ≤ |ν ((g *ᵥ ·) '' Y) - ν Y|) ↔ 1 ≤ |m * m'| :=
  burger_real_coneUnion_iff_of_pos m m' (by norm_num) le_rfl

end EGF
