import Causal.Model.ConeFieldConstant

/-!
# A signal which goes in one direction: the constant cone field of a half-line

Targets `T-abs-dominating` and `T-loc-dominating-bridge` (`programme/roadmap.toml`, DEC-386); layer 3: a model. **No label is marked**: no
label of `ETT.tex`. The causality is that of `ex:no-slowest` of the lecture notes, `lectures/ett/16-dominating.tex`, in any direction of any
normed space.

> Let $e_1=(1,0)$ and $e_2=(1,1)$, and let $\mathscr C_i$ be the causality of the constant cone field $\{\lambda e_i:\lambda>0\}$, with $\ll$
> empty: a signal goes in the direction $e_i$.

* `rayCone e`: the open half-line `{λ e : λ > 0}`, a cone, closed with `0`, regular if `e ≠ 0`.
* `rayPair e he`: the constant cone pair, with no timelike vector; its fibres are regular and not empty.
* `rayCausality e he`: its causality. `rayCausality_sub_mem`: on every open set, `x ≤_U y` implies `y - x = k e`, `k ≥ 0`;
  `rayCausality_le_iff_of_convex`: on a convex one, this is the relation. `≪` is empty; it is causally arc-connected; each point has
  others before it and after it in every open set (`rayCausality_exists_ball`).
* On `ℝ × F`, the direction `(1, 0)`: `mem_rayCone_one_zero`, `rayCausality_one_zero_le_iff`.

## Hypothesis checklist

| the text | here |
|---|---|
| `ℝ²`, the directions `(1, 0)` and `(1, 1)` | ⚠ weakened: a normed space, any `e ≠ 0` |

## SCOPE (disclosed)

* On an open set which is not convex, the relation is not computed: only `rayCausality_sub_mem` and `rayCausality_exists_ball` are given.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Metric

universe u

/-! ### A signal which goes in one direction -/

section Ray

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The open half-line `{λ e : λ > 0}`. -/
def rayCone (e : V) : Set V := {v | ∃ k : ℝ, 0 < k ∧ v = k • e}

theorem rayCone_isCone (e : V) : IsCone (rayCone e) where
  smul := by rintro k _ hk ⟨l, hl, rfl⟩; exact ⟨k * l, mul_pos hk hl, smul_smul _ _ _⟩
  add := by rintro _ _ ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩; exact ⟨k + l, add_pos hk hl, (add_smul _ _ _).symm⟩

theorem mem_rayCone_union_zero {e v : V} : v ∈ rayCone e ∪ {0} ↔ ∃ k : ℝ, 0 ≤ k ∧ v = k • e := by
  constructor
  · rintro (⟨k, hk, rfl⟩ | h)
    · exact ⟨k, hk.le, rfl⟩
    · exact ⟨0, le_rfl, by rw [zero_smul]; exact h⟩
  · rintro ⟨k, hk, rfl⟩
    rcases hk.eq_or_lt with rfl | hk
    · exact Or.inr (zero_smul _ _)
    · exact Or.inl ⟨k, hk, rfl⟩

theorem isClosed_rayCone_union_zero (e : V) : IsClosed (rayCone e ∪ {0}) := by
  have : rayCone e ∪ {0} = (fun k : ℝ => k • e) '' Ici 0 := by
    ext v
    rw [mem_rayCone_union_zero]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩
  rw [this]
  exact isClosedMap_smul_left e _ isClosed_Ici

theorem rayCone_isRegular {e : V} (he : e ≠ 0) : IsRegularCone (rayCone e) := by
  obtain ⟨p, hp⟩ := SeparatingDual.exists_eq_one (R := ℝ) he
  refine ⟨p, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  rw [map_smul, hp, smul_eq_mul, mul_one]; exact hk

/-- The constant cone pair of the half-line of `e`, without timelike vector. -/
def rayPair (e : V) (he : e ≠ 0) : ConePair V V :=
  constPair ∅ (rayCone e) ⟨fun _ _ _ h => h.elim, fun _ _ h _ => h.elim⟩ isOpen_empty (rayCone_isCone e)
    (Or.inr (rayCone_isRegular he)) (isClosed_rayCone_union_zero e) (empty_subset _)

/-- **A signal goes in the direction `e`** (`ex:no-slowest`): the causality of the constant cone field `{λ e : λ > 0}`, with `≪` empty. -/
noncomputable def rayCausality (e : V) (he : e ≠ 0) : Causality V := (rayPair e he).causality

/-- No fibre of the cone field is full. -/
theorem rayPair_regular {e : V} {he : e ≠ 0} (x : V) : IsRegularCone (coneAt (rayPair e he).causal.carrier x) :=
  show IsRegularCone (V := V) (rayCone e) from rayCone_isRegular he

/-- No fibre of the cone field is empty. -/
theorem rayPair_nonempty {e : V} {he : e ≠ 0} (x : V) : (coneAt (rayPair e he).causal.carrier x).Nonempty :=
  ⟨(e : V), show e ∈ rayCone e from ⟨1, one_pos, (one_smul ℝ e).symm⟩⟩

variable {e : V} {he : e ≠ 0} {U : Opens V} {x y : V}

/-- **On every open set**, `x ≤_U y` implies `y - x = k e`, `k ≥ 0`. -/
theorem rayCausality_sub_mem (h : (rayCausality e he).le U x y) : ∃ k : ℝ, 0 ≤ k ∧ y - x = k • e := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  exact mem_rayCone_union_zero.1 (sub_mem_of_isLipCurve (rayCone_isCone e) (Or.inr (rayCone_isRegular he))
    (isClosed_rayCone_union_zero e) (fun p hp => hp) hγ)

/-- On a convex open set, this is the relation. -/
theorem rayCausality_le_iff_of_convex (hU : Convex ℝ (U : Set V)) :
    (rayCausality e he).le U x y ↔ x ∈ U ∧ y ∈ U ∧ ∃ k : ℝ, 0 ≤ k ∧ y - x = k • e :=
  (constPair_le_iff_of_convex hU).trans (by rw [mem_rayCone_union_zero])

/-- `≪` is empty. -/
theorem rayCausality_not_lt : ¬ (rayCausality e he).lt U x y := fun h => by
  have h1 := (constPair_lt_iff_of_convex (U := ⊤) convex_univ).1 ((rayCausality e he).lt_mono le_top h)
  exact h1.2.2

theorem rayCausality_causallyArcConnected : (rayCausality e he).CausallyArcConnected :=
  ConePair.causality_causallyArcConnected _

theorem rayCausality_exists_ball (hx : x ∈ U) : ∃ k : ℝ, 0 < k ∧
    (rayCausality e he).le U (x - k • e) x ∧ (rayCausality e he).le U x (x + k • e) := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 U.isOpen x hx
  have hn : 0 < ‖e‖ := norm_pos_iff.2 he
  have hk : 0 < r / (2 * ‖e‖) := by positivity
  have hnk : ‖(r / (2 * ‖e‖)) • e‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    field_simp; linarith
  have hle : (⟨ball x r, isOpen_ball⟩ : Opens V) ≤ U := hb
  refine ⟨_, hk, (rayCausality e he).le_mono hle ((rayCausality_le_iff_of_convex (convex_ball x r)).2
      ⟨?_, mem_ball_self hr, _, hk.le, by abel⟩), (rayCausality e he).le_mono hle ((rayCausality_le_iff_of_convex
      (convex_ball x r)).2 ⟨mem_ball_self hr, ?_, _, hk.le, by abel⟩)⟩
  · exact mem_ball_iff_norm.2 (by simpa using hnk)
  · exact mem_ball_iff_norm.2 (by simpa using hnk)

/-! ### The direction `(1, 0)` of `ℝ × F` -/

variable (V) in
omit [NormedSpace ℝ V] in
/-- The direction `(1, 0)` is not `0`. -/
theorem one_zero_ne_zero : ((1, 0) : ℝ × V) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)

theorem mem_rayCone_one_zero {w : ℝ × V} : w ∈ rayCone ((1, 0) : ℝ × V) ↔ 0 < w.1 ∧ w.2 = 0 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using hk
  · rintro ⟨h1, h2⟩
    exact ⟨w.1, h1, Prod.ext (by simp) (by simp [h2])⟩

/-- On a convex open `U`, `x ≤_U y` iff `y` is `x` or is above `x` on the same vertical line. -/
theorem rayCausality_one_zero_le_iff {U : Opens (ℝ × V)} (hU : Convex ℝ (U : Set (ℝ × V))) {x y : ℝ × V} :
    (rayCausality (1, 0) (one_zero_ne_zero V)).le U x y ↔ x ∈ U ∧ y ∈ U ∧ x.1 ≤ y.1 ∧ x.2 = y.2 := by
  rw [rayCausality_le_iff_of_convex hU]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun ⟨h1, h2⟩ => ⟨y.1 - x.1, sub_nonneg.2 h1, ?_⟩⟩
  · rintro ⟨k, hk, h⟩
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero] at e1 e2
    exact ⟨by linarith, (sub_eq_zero.1 e2).symm⟩
  · exact Prod.ext (by simp) (by simp [h2])

end Ray

end Causal
