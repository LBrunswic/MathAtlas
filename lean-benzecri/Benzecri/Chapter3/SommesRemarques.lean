import Benzecri.Chapter3.Sommes

/-!
# `Benzecri.Chapter3.SommesRemarques` — Remarques 1 and 2 of Chapter 3 § 2: exact conditions, instances

J.-P. Benzécri, *Sur les variétés localement affines et localement projectives*, Bull. SMF 88
(1960) 229–332, Chapter 3 § 2, journal pp. 263–264; transcription
`papers/benzecri/legacy/labeled/benzecri1960_ch3.tex`. Target T-bz-c3-oq160-forms. The definitions, the
parts of Remarque 1 and its two refutations are in `Benzecri/Chapter3/Sommes.lean`.

* `bzrem:c3s2r1_somme_classes` — `benzecri1960_ch3.tex:312` (Remarque 1), marked in `Sommes.lean`:
  `remarque1`, the printed sentences together, with three added conditions, `n ≥ 1`, `E ≠ 0` and
  `W'` nonempty; `remarque1_infinite_iff` (for `n ≥ 1` and `W'` nonempty, there are infinitely many
  families exactly when `n ≠ 1` and `E ≠ 0`), `remarque1_unique` (`n = 1`: one family),
  `remarque1_finite_dimZero` (`E = 0`: finitely many). « `W'` nonempty » is sufficient and not
  necessary: `remarque1_infinite_vide`.
* `bzrem:c3s2r2_somme_infinie` — `benzecri1960_ch3.tex:348` (Remarque 2), marked in `Sommes.lean`:
  `isSommeInfinie_cube`, an instance of `IsSommeInfinie` with an infinite `I` and summands that are not
  subspaces.

> **Remarque.** […] dans ce cas, à tout système de $n$ convexes $V'_i$ de classes $v_i$ correspond un
> convexe et un seul $W'$ de classe $w$, qui en est la somme; à tout convexe $W'$ de classe $w$, on
> peut (et ce d'une infinité de façons si $n\neq 1$) faire correspondre une famille de $n$
> convexes $V'_i$ de classe $v_i$ dont $W'$ soit la somme.

## SCOPE (disclosed)

* `remarque1` is a corrected form (DEC-356 (a)): `n ≥ 1` for the second sentence, and `E ≠ 0` and `W'`
  nonempty for its parenthesis, are not printed. Without them it is false:
  `not_remarque1_famille_fin_zero`, `remarque1_finite_dimZero`, `not_remarque1_infinite_vide`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Function
open scoped Pointwise

namespace Benzecri

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The families `V'` of classes `v i` with sum `W'` (Remarque 1, second sentence). -/
def famillesSomme {I : Type*} [Fintype I] (v : I → KModE E) (W' : KE E) : Set (I → KE E) :=
  {V' | (∀ k, classe (V' k) = v k) ∧ IsSommeConvexes W'.1 (fun k => (V' k).1)}

/-- With one index a family with sum `W'` is `W'` itself: there is at most one. -/
theorem remarque1_unique {I : Type*} [Fintype I] [Unique I] (v : I → KModE E) (W' : KE E) :
    (famillesSomme v W').Subsingleton := by
  have key : ∀ V' ∈ famillesSomme v W', V' = fun _ => W' := by
    rintro V' ⟨-, hS⟩
    rw [isSommeConvexes_iff_bijOn] at hS
    funext k
    apply Subtype.ext
    ext x
    rw [← hS.2.image_eq]
    constructor
    · intro hx
      exact ⟨fun _ => x, fun j _ => by rwa [Subsingleton.elim j k], by simp⟩
    · rintro ⟨y, hy, rfl⟩
      have := hy k trivial
      simpa [Subsingleton.elim k default] using this
  intro V₁ h₁ V₂ h₂
  rw [key V₁ h₁, key V₂ h₂]

/-- For `E = 0` there are finitely many families: `K(E)` has two elements, `∅` and `{0}`. -/
theorem remarque1_finite_dimZero {I : Type*} [Fintype I] [Subsingleton E] (v : I → KModE E)
    (W' : KE E) : (famillesSomme v W').Finite := by
  haveI : Finite (KE E) := Subtype.finite
  exact Set.toFinite _

/-- **Remarque 1, the exact condition**: for `n ≥ 1` and `W'` nonempty the families are infinitely many
iff there are two indices at least and `E ≠ 0`. -/
theorem remarque1_infinite_iff {I : Type*} [Fintype I] [Nonempty I] {w : KModE E} {v : I → KModE E}
    (h : SommeClasses w v) (W' : KE E) (hW' : classe W' = w) (hne : W'.1.Nonempty) :
    (famillesSomme v W').Infinite ↔ Nontrivial I ∧ Nontrivial E := by
  constructor
  · intro hinf
    refine ⟨?_, ?_⟩
    · by_contra hI
      rw [not_nontrivial_iff_subsingleton] at hI
      haveI : Unique I := uniqueOfSubsingleton (Classical.arbitrary I)
      exact hinf (remarque1_unique v W').finite
    · by_contra hE
      rw [not_nontrivial_iff_subsingleton] at hE
      exact hinf (remarque1_finite_dimZero v W')
  · rintro ⟨⟨i, j, hij⟩, hE⟩
    exact remarque1_infinite h W' hW' hne hij

/-- **Remarque 1**, the two printed sentences together, `n` being the number of indices: to every
system `V'` of classes `v i` corresponds one and only one `W'` of class `w` which is its sum; if `n ≥ 1`,
every `W'` of class `w` is the sum of a family of classes `v i`, and of infinitely many if `n ≠ 1`,
`E ≠ 0` and `W'` is nonempty. -/
theorem remarque1 {I : Type*} [Fintype I] {w : KModE E} {v : I → KModE E} (h : SommeClasses w v) :
    (∀ V' : I → KE E, (∀ i, classe (V' i) = v i) →
        ∃! W' : KE E, classe W' = w ∧ IsSommeConvexes W'.1 (fun i => (V' i).1)) ∧
      (1 ≤ Fintype.card I → ∀ W' : KE E, classe W' = w → (famillesSomme v W').Nonempty ∧
        (Fintype.card I ≠ 1 → Nontrivial E → W'.1.Nonempty → (famillesSomme v W').Infinite)) := by
  refine ⟨fun V' hV' => remarque1_somme_unique h V' hV', fun h1 W' hW' => ?_⟩
  haveI : Nonempty I := Fintype.card_pos_iff.1 h1
  exact ⟨remarque1_famille h W' hW', fun hn hE hne =>
    (remarque1_infinite_iff h W' hW' hne).2
      ⟨Fintype.one_lt_card_iff_nontrivial.1 (lt_of_le_of_ne h1 (Ne.symm hn)), hE⟩⟩

/-- **« `W'` nonempty » is not necessary**: in `ℝ`, with `V₁ = ∅` and `V₂ = {0}`, the convex `∅` is the
sum of infinitely many families, `∅` and any point. -/
theorem remarque1_infinite_vide :
    SommeClasses (classe (KE.mk (∅ : Set ℝ) convex_empty))
        ![classe (KE.mk (∅ : Set ℝ) convex_empty), classe (KE.mk ({0} : Set ℝ) (convex_singleton 0))] ∧
      (famillesSomme ![classe (KE.mk (∅ : Set ℝ) convex_empty),
        classe (KE.mk ({0} : Set ℝ) (convex_singleton 0))] (KE.mk ∅ convex_empty)).Infinite := by
  have hS : ∀ t : ℝ, ![KE.mk (∅ : Set ℝ) convex_empty, KE.mk ({t} : Set ℝ) (convex_singleton t)] ∈
      famillesSomme ![classe (KE.mk (∅ : Set ℝ) convex_empty),
        classe (KE.mk ({0} : Set ℝ) (convex_singleton 0))] (KE.mk ∅ convex_empty) := by
    intro t
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · rfl
      · exact (classe_eq_iff _ _).2 ⟨-t, by simp [KE.mk]⟩
    · rw [isSommeConvexes_iff_bijOn]
      refine ⟨fun k => Subtype.property _, ?_⟩
      rw [Set.univ_pi_eq_empty (i := (0 : Fin 2)) rfl]
      exact Set.bijOn_empty _
  refine ⟨⟨_, _, rfl, (hS 0).1, (hS 0).2⟩, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ =>
    (![KE.mk (∅ : Set ℝ) convex_empty, KE.mk ({t} : Set ℝ) (convex_singleton t)] : Fin 2 → KE ℝ))
    (fun t s hts => ?_) hS
  have h1 : ({t} : Set ℝ) = {s} := congrArg (fun F : Fin 2 → KE ℝ => (F 1).1) hts
  exact Set.singleton_injective h1

/-- **Remarque 2, an instance with `I = ℕ`**: in the space of the finitely supported real sequences, the
cube `{f | 0 ≤ f i ≤ 1 for all i}` is the sum of its edges `{t eᵢ | 0 ≤ t ≤ 1}`. -/
theorem isSommeInfinie_cube :
    IsSommeInfinie {f : ℕ →₀ ℝ | ∀ i, f i ∈ Icc (0 : ℝ) 1}
      (fun i => (fun t : ℝ => Finsupp.single i t) '' Icc (0 : ℝ) 1) := by
  classical
  have hsum : ∀ g : ℕ →₀ (ℕ →₀ ℝ),
      (∀ i, g i ∈ (fun t : ℝ => Finsupp.single i t) '' Icc (0 : ℝ) 1) →
        ∀ j, sommeF ℕ (ℕ →₀ ℝ) g j = g j j := by
    intro g hg j
    rw [sommeF_apply, Finsupp.sum_apply, Finsupp.sum]
    by_cases hj : j ∈ g.support
    · refine Finset.sum_eq_single_of_mem j hj fun i _ hij => ?_
      obtain ⟨t, -, ht⟩ := hg i
      rw [← ht]; exact Finsupp.single_eq_of_ne (Ne.symm hij)
    · rw [Finsupp.notMem_support_iff.1 hj, Finsupp.zero_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨t, -, ht⟩ := hg i
      rw [← ht]; exact Finsupp.single_eq_of_ne fun h => hj (h ▸ hi)
  have hedge : ∀ (g : ℕ →₀ (ℕ →₀ ℝ)) (i : ℕ),
      g i ∈ (fun t : ℝ => Finsupp.single i t) '' Icc (0 : ℝ) 1 →
        g i = Finsupp.single i (g i i) ∧ g i i ∈ Icc (0 : ℝ) 1 := by
    rintro g i ⟨t, ht, h⟩
    have h' : Finsupp.single i t = g i := h
    rw [← h', Finsupp.single_eq_same]
    exact ⟨rfl, ht⟩
  refine ⟨fun f hf g hg a b ha hb hab i => ?_, fun i => ?_, fun i => by simp, fun i => ?_, ?_, ?_, ?_⟩
  · simpa using (convex_Icc (0 : ℝ) 1) (hf i) (hg i) ha hb hab
  · exact (convex_Icc (0 : ℝ) 1).is_linear_image (Finsupp.lsingle (R := ℝ) i).isLinear
  · exact ⟨0, by simp, by simp⟩
  · intro g hg i
    rw [hsum g hg]
    exact (hedge g i (hg i)).2
  · intro g hg g' hg' hgg
    ext1 i
    have hi : g i i = g' i i := by rw [← hsum g hg, ← hsum g' hg', hgg]
    rw [(hedge g i (hg i)).1, (hedge g' i (hg' i)).1, hi]
  · intro f hf
    have hf' : ∀ i, f i ∈ Icc (0 : ℝ) 1 := hf
    let g : ℕ →₀ (ℕ →₀ ℝ) := Finsupp.onFinset f.support (fun i => Finsupp.single i (f i))
      fun i hi => Finsupp.mem_support_iff.2 fun h => hi (by rw [h, Finsupp.single_zero])
    have hgi : ∀ i, g i = Finsupp.single i (f i) := fun i => rfl
    have hg : ∀ i, g i ∈ (fun t : ℝ => Finsupp.single i t) '' Icc (0 : ℝ) 1 := fun i =>
      ⟨f i, hf' i, (hgi i).symm⟩
    refine ⟨g, hg, ?_⟩
    ext j
    rw [hsum g hg, hgi, Finsupp.single_eq_same]

end Benzecri
