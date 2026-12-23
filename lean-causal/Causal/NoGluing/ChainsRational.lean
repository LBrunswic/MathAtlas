import Causal.NoGluing.Curves
import Causal.NoGluing.ChainsLinearGluing
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.NumberTheory.Real.Irrational

/-!
# The rationals: a precausality which does not glue, not connected, complete for curves only

Programme target `T-abs-gluing-retype-chains` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). Not marked: `def:causally_connected` — `ETT.tex:337`, `def:causally_complete` —
`ETT.tex:353`.

> $M$ is causally connected if for all $p,q\in M$ such that $p\leq_M q$ there exists a connected
> maximal causal chain from $p$ to $q$. (`ETT.tex:337`)

> $M$ is causally complete if every maximal causal chain is Dedekind-complete. (`ETT.tex:353`)

* **`NoGluing.linearCausality ℚ`** does not glue (`linearCausality_rat_not_glues`), is not causally
  connected in DEC-20's reading (`rat_not_causallyConnectedCurves`), not causally arc-connected
  (`rat_not_causallyArcConnected`), not causally complete in DEC-21's
  (`rat_not_causallyCompleteOrder`), and causally complete for curves
  (`rat_causallyCompleteCurves`). The last two are conjoined, with the open chronology, in
  `rat_separates_completeness`.
* **The copied predicates**, each `Causal.Precausality.X`, word for word `Causal.Causality.X`:
  `CausallyConnectedCurves`, `IsLUBOn`, `SupCompleteIn`, `AmbientDedekindComplete`,
  `CausallyCompleteCurves` (of `Causal.ChainsCurves`), `CausallyCompleteOrder` (of
  `Causal.ChainsOrder`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| a causality of `ℚ` | restated: a precausality with an open chronology which does not glue |

## SCOPE (disclosed)

* **The bridges of the copied predicates are in `NoGluing.AgreementChains`**: the originals live in
  `Causal.ChainsCurves` and `Causal.ChainsOrder`, which import the Minkowski model, and this module
  is of the ETT layer.
* `CausallyCompleteCurves` does not imply `CausallyCompleteOrder` **for precausalities**. On a
  causality the question is not settled by this witness.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Precausality

section Defs

variable (P : Precausality M)

/-- `def:causally_connected`, DEC-20. For `p ≤_M q` there is an inextensible causal curve
through `p` and then `q`. -/
def CausallyConnectedCurves : Prop :=
  ∀ p q : M, P.le ⊤ p q → ∃ (I : Set ℝ) (c : ℝ → M), P.Inextensible ⊤ I c ∧
    ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ c s = p ∧ c t = q

/-- `s` is a least upper bound of `A` **on `S`** for `≤_M`. -/
def IsLUBOn (S A : Set M) (s : M) : Prop :=
  s ∈ S ∧ (∀ a ∈ A, P.le ⊤ a s) ∧ ∀ s' ∈ S, (∀ a ∈ A, P.le ⊤ a s') → P.le ⊤ s s'

/-- Every non-empty `A ⊂ S` bounded above **in `M`** has a least upper bound on `S`. -/
def SupCompleteIn (S : Set M) : Prop :=
  ∀ A ⊆ S, A.Nonempty → (∃ b : M, ∀ a ∈ A, P.le ⊤ a b) → ∃ s, P.IsLUBOn S A s

/-- Reading (b) of "Dedekind-complete": suprema of parts bounded above in `M`, and infima of parts
bounded below in `M` (the suprema for `P.dual`), exist on `S`. -/
def AmbientDedekindComplete (S : Set M) : Prop := P.SupCompleteIn S ∧ P.dual.SupCompleteIn S

/-- `def:causally_complete`, DEC-20, reading (b). Every inextensible causal curve is
Dedekind-complete for bounds taken in `M`. -/
def CausallyCompleteCurves : Prop :=
  ∀ (I : Set ℝ) (c : ℝ → M), P.Inextensible ⊤ I c → P.AmbientDedekindComplete (c '' I)

/-- `def:causally_complete`, DEC-21. Every maximal chain of the preorder `(M, ≤_M)` is
Dedekind-complete. -/
def CausallyCompleteOrder : Prop :=
  ∀ S : Set M, IsMaxChain (P.le ⊤) S → P.DedekindComplete S

end Defs

variable {P : Precausality M} {I : Set ℝ} {c : ℝ → M}

/-- The image of a causal curve over an interval is connected. -/
theorem CausalCurveIn.isConnected_image {W : Opens M} (hc : P.CausalCurveIn W I c) :
    IsConnected (c '' I) := by
  obtain ⟨t₀, ht₀⟩ := hc.nonempty
  have hmin : ∀ b : I, min t₀ b ∈ I := fun b => min_rec' (· ∈ I) ht₀ b.2
  have hmax : ∀ b : I, max t₀ b ∈ I := fun b => max_rec' (· ∈ I) ht₀ b.2
  refine ⟨⟨c t₀, t₀, ht₀, rfl⟩, ?_⟩
  have heq : c '' I = ⋃ b : I, c '' Icc (min t₀ b) (max t₀ b) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨⟨t, ht⟩, t, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
    · intro hx
      obtain ⟨b, t, htI, rfl⟩ := mem_iUnion.1 hx
      exact ⟨t, hc.ordConnected.out (hmin b) (hmax b) htI, rfl⟩
  rw [heq]
  refine isPreconnected_iUnion ⟨c t₀, mem_iInter.2 fun b =>
    ⟨t₀, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩⟩ fun b => ?_
  exact isPreconnected_Icc.image _
    ((hc.curve _ (hmin b) _ (hmax b)).continuousOn P.isRelFamily_le)

/-- On `ℚ` (totally disconnected) every causal curve, of any precausality, is constant. -/
theorem rat_causalCurveIn_subsingleton {P : Precausality ℚ} {W : Opens ℚ} {I : Set ℝ} {c : ℝ → ℚ}
    (hc : P.CausalCurveIn W I c) : (c '' I).Subsingleton :=
  hc.isConnected_image.isPreconnected.subsingleton

/-- From suprema on `S` to `DedekindComplete`, whose bounds are on `S`. -/
theorem dedekindComplete_of_isLUBOn {S : Set M}
    (h : ∀ A ⊆ S, A.Nonempty → (∃ b ∈ S, ∀ a ∈ A, P.le ⊤ a b) → ∃ s, P.IsLUBOn S A s) :
    P.DedekindComplete S := by
  rw [dedekindComplete_iff]
  rintro A ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨s, hsS, h1, h2⟩ := h (Subtype.val '' A) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    ⟨a.1, a, ha, rfl⟩ ⟨b.1, b.2, by rintro _ ⟨x, hx, rfl⟩; exact hb x hx⟩
  exact ⟨⟨s, hsS⟩, fun x hx => h1 _ ⟨x, hx, rfl⟩,
    fun b' hb' => h2 b'.1 b'.2 (by rintro _ ⟨x, hx, rfl⟩; exact hb' x hx)⟩

/-- `DedekindComplete`, with parts of `S` as sets of `M`. -/
theorem dedekindComplete_iff_isLUBOn {S : Set M} : P.DedekindComplete S ↔
    ∀ A ⊆ S, A.Nonempty → (∃ b ∈ S, ∀ a ∈ A, P.le ⊤ a b) → ∃ s, P.IsLUBOn S A s := by
  refine ⟨fun h A hA hne hb => ?_, dedekindComplete_of_isLUBOn⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hbS, hb⟩ := hb
  obtain ⟨s, hs1, hs2⟩ := dedekindComplete_iff.1 h {x : S | x.1 ∈ A} ⟨⟨a, hA ha⟩, ha⟩
    ⟨⟨b, hbS⟩, fun x hx => hb _ hx⟩
  exact ⟨s.1, s.2, fun a' ha' => hs1 ⟨a', hA ha'⟩ ha',
    fun s' hs' hub => hs2 ⟨s', hs'⟩ fun x hx => hub _ hx⟩

end Precausality

namespace NoGluing

/-! ### Connectedness and gluing -/

/-- **`ℚ` with the precausality of its order is not causally connected**: `0 ≤ 1`, and no causal
curve meets two points. The precausality `linearCausality ℚ` is not causally arc-connected and not
absolutely minimal: a non-local witness (kb/0019). -/
theorem rat_not_causallyConnectedCurves : ¬ (linearCausality ℚ).CausallyConnectedCurves := by
  intro h
  obtain ⟨I, c, hc, s, hs, t, ht, -, hcs, hct⟩ := h 0 1 ⟨zero_le_one, fun _ _ => trivial⟩
  have := Precausality.rat_causalCurveIn_subsingleton hc.1 ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
  rw [hcs, hct] at this
  exact zero_ne_one this

/-- `ℚ` with the precausality of its order is **not causally arc-connected**: `0 ≤ 1` and no causal
curve joins them. -/
theorem rat_not_causallyArcConnected : ¬ (linearCausality ℚ).CausallyArcConnected := by
  intro hC
  obtain ⟨γ, hγ, h0, h1⟩ := (hC ⊤ le_rfl 0 1).1.1 ⟨zero_le_one, fun _ _ => trivial⟩
  have hsub := (isPreconnected_Icc.image γ
    (CurveOn.continuousOn (linearCausality ℚ).isRelFamily_le hγ)).subsingleton
  have := hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  rw [h0, h1] at this
  exact zero_ne_one this

/-- `ℚ` with the precausality of its order is **not absolutely minimal**: for the cover by the two
sides of `√2`, the generated relation never crosses `√2`, while `1 ≤ 2`. -/
theorem rat_not_absolutelyMinimal : ¬ (linearCausality ℚ).AbsolutelyMinimal := by
  rw [Precausality.absolutelyMinimal_iff]
  intro h
  let O₁ : Opens ℚ := ⟨{x | (x : ℝ) < √2}, isOpen_lt Rat.continuous_coe_real continuous_const⟩
  let O₂ : Opens ℚ := ⟨{x | √2 < (x : ℝ)}, isOpen_lt continuous_const Rat.continuous_coe_real⟩
  have hne : ∀ x : ℚ, (x : ℝ) ≠ √2 := fun x hx => irrational_sqrt_two.ne_rat x hx.symm
  have hS : ∀ x ∈ (⊤ : Opens ℚ), ∃ O ∈ ({O₁, O₂} : Set (Opens ℚ)), x ∈ O := fun x _ => by
    rcases lt_or_gt_of_ne (hne x) with hx | hx
    · exact ⟨O₁, Or.inl rfl, hx⟩
    · exact ⟨O₂, Or.inr rfl, hx⟩
  have hstep : ∀ a b : ℚ, (∃ O ∈ ({O₁, O₂} : Set (Opens ℚ)), (linearCausality ℚ).le (⊤ ⊓ O) a b) →
      ((a : ℝ) < √2 ↔ (b : ℝ) < √2) := by
    rintro a b ⟨O, hO, hab⟩
    have ha := (linearCausality ℚ).le_mem_left hab
    have hb := (linearCausality ℚ).le_mem_right hab
    rcases hO with rfl | rfl
    · exact ⟨fun _ => hb.2, fun _ => ha.2⟩
    · exact ⟨fun h' => absurd h' (not_lt.2 (le_of_lt ha.2)),
        fun h' => absurd h' (not_lt.2 (le_of_lt hb.2))⟩
  have key : ∀ x y : ℚ, Relation.TransGen
      (fun a b => ∃ O ∈ ({O₁, O₂} : Set (Opens ℚ)), (linearCausality ℚ).le (⊤ ⊓ O) a b) x y →
      ((x : ℝ) < √2 ↔ (y : ℝ) < √2) := by
    intro x y hxy
    induction hxy with
    | single h' => exact hstep _ _ h'
    | tail _ h' ih => exact ih.trans (hstep _ _ h')
  have h12 := key 1 2 ((h _ hS ⊤ le_rfl 1 2).1 ⟨by norm_num, fun _ _ => trivial⟩)
  have h1 : ((1 : ℚ) : ℝ) < √2 := by
    push_cast; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : ¬ ((2 : ℚ) : ℝ) < √2 := by
    push_cast; rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact h2 (h12.1 h1)

theorem linearCausality_rat_not_glues : ¬ (linearCausality ℚ).Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal rat_not_absolutelyMinimal

/-! ### Completeness -/

/-- `ℚ` with the precausality of its order (non-local, kb/0019) is not causally complete: its only
maximal chain is `ℚ`, cut at `√2`. -/
theorem rat_not_causallyCompleteOrder : ¬ (linearCausality ℚ).CausallyCompleteOrder := by
  intro h
  have hchain : IsChain ((linearCausality ℚ).le ⊤) univ := fun x _ y _ _ => by
    rcases le_total x y with hxy | hxy
    · exact Or.inl ⟨hxy, fun _ _ => trivial⟩
    · exact Or.inr ⟨hxy, fun _ _ => trivial⟩
  have hmax : IsMaxChain ((linearCausality ℚ).le ⊤) univ :=
    ⟨hchain, fun T _ hsub => subset_antisymm hsub (subset_univ T)⟩
  have hc := Precausality.dedekindComplete_iff_isLUBOn.1 (h _ hmax)
  obtain ⟨s, -, hs1, hs2⟩ := hc {x : ℚ | (x : ℝ) < √2} (subset_univ _)
    ⟨0, by simp⟩ ⟨2, trivial, fun a ha => ⟨by
      have : (a : ℝ) < 2 := ha.trans (by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num)
      exact_mod_cast this.le, fun _ _ => trivial⟩⟩
  have hirr := irrational_sqrt_two
  rcases lt_or_gt_of_ne (hirr.ne_rat s).symm with hlt | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have := (hs1 q hq2).1
    have : (q : ℝ) ≤ s := by exact_mod_cast this
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
    have := (hs2 q trivial fun a ha => ⟨by
      have : (a : ℝ) < q := ha.trans hq1
      exact_mod_cast this.le, fun _ _ => trivial⟩).1
    have : (s : ℝ) ≤ q := by exact_mod_cast this
    linarith

/-- On `ℚ` every inextensible causal curve is constant, so reading (b) holds:
`CausallyCompleteCurves` does not imply `CausallyCompleteOrder` (non-local witness). -/
theorem rat_causallyCompleteCurves : (linearCausality ℚ).CausallyCompleteCurves := by
  intro I c hc
  have hsub := Precausality.rat_causalCurveIn_subsingleton hc.1
  have key : ∀ (D : Precausality ℚ), D.SupCompleteIn (c '' I) := by
    intro D A hA ⟨a, ha⟩ _
    refine ⟨a, hA ha, fun a' ha' => ?_, fun s' hs' _ => ?_⟩
    · rw [hsub (hA ha') (hA ha)]; exact D.le_refl trivial
    · rw [hsub (hA ha) hs']; exact D.le_refl trivial
  exact ⟨key _, key _⟩

/-- **Completeness for curves does not give completeness of the order**, on precausalities with an
open chronology: the order of `ℚ`. -/
theorem rat_separates_completeness :
    (linearCausality ℚ).OpenChronology ∧ ¬ (linearCausality ℚ).Glues ∧
      (linearCausality ℚ).CausallyCompleteCurves ∧ ¬ (linearCausality ℚ).CausallyCompleteOrder :=
  ⟨linearCausality_openChronology, linearCausality_rat_not_glues, rat_causallyCompleteCurves,
    rat_not_causallyCompleteOrder⟩

end NoGluing

end Causal
