import Causal.CauchyClosedOrder
import Causal.CausalIsoInvariance
import Causal.Complete.Compact
import Causal.CurvesExtendOneEnd
import Causal.NestedClosed

/-!
# What an initial condition determines: domains of dependence, and two causalities

Target `T-abs-determination` (`programme/roadmap.toml`, DEC-385); layer 1: no model is imported. **No label is marked**: no
label of `ETT.tex`. The statements are those of the lecture notes, `lectures/ett/15-determination.tex` and
`lectures/ett/18-two-causalities.tex`; their labels are given between brackets.

> Let $u\in\mathrm{Sol}(M)$ be determined by the past, let $S$ be a closed subset of $M$, and let $v\in\mathrm{Sol}(M)$ be equal
> to $u$ on a neighbourhood of $S$. Then every point of $D^+(S)$ has a neighbourhood on which $v=u$. (`thm:determination`)

## What is proved

* `Equation M B` [`def:equation`]: a sheaf of sets of maps, with restriction and gluing (`Equation.glue_family`: for any family).
* `Causality.futureDomain C W S`, `pastDomain` [`def:dependence`], in an open `W`; the text has `W = M`. Beside the two-sided
  `dependenceDomain`: `dependenceDomain_subset_union` (`D(S) ⊆ D⁺(S) ∪ D⁻(S)`, no hypothesis), `dependenceDomain_eq_union` (equal,
  without time loop), `IsCauchySurfaceOn.futureDomain_union_pastDomain` (`W = D⁺(S) ∪ D⁻(S)` for a Cauchy surface).
* `Causality.DeterminedByPast C E u`, `DeterminedByFuture` [`def:determined`].
* **`DeterminedByPast.eventuallyEq_of_mem_futureDomain`** [`thm:determination`], and `DeterminedByFuture.eventuallyEq_of_mem_pastDomain` by
  time reversal; `IsCauchySurface.eq_of_determined`: with a closed Cauchy surface, `v = u`.
* `exists_first_of_mem_futureDomain`: a closed set, in an open `V` which does not meet `S`, has a first point for `≤_V` before each of its points
  which is in `D⁺(S)`. The theorem is the case of the points near which `v` is not `u`.
* `DeterminedByPast.of_faster`, `futureDomain_subset_of_nested` [`prop:faster`]; `futureDomain_subset_of_leNested` is the second one
  with its hypothesis on curves proved.
* `isCauchySurface_of_leNested`, `globallyHyperbolic_of_leNested` [`thm:two`, (2)]. Part (1) is `LeNested.isCausal`,
  `.stronglyCausal`, `.hasTimeFunction` (`Causal.NestedTransfer`), and `LeNested.strictClock` for « with the same clock ».
* `IsCausalIso.futureDomain_image`: domains of dependence are carried by the isomorphisms.

No closedness of `≤` is asked. The step where one could expect it is `PastExtensible.exists_first`: an extension before the beginning is a causal
curve, so its point at the end of the old one is before the old one by relations as local as one wants.

## Hypothesis checklist

| the text | here |
|---|---|
| `thm:determination`: Hausdorff, countable basis; causally arc-connected; `S` closed | ✓ carried |
| — `u ∈ Sol(M)` | ⚠ weakened: not used; `u` is a map which is determined by the past. `v ∈ Sol(M)` ✓ |
| — `v = u` on a neighbourhood of `S` | ✓ near each point of `S`, which is the same (`DeterminedByPast.eventuallyEq_of_eqOn`) |
| `M = D⁺(S) ∪ D⁻(S)` for a Cauchy surface `S`, with no other hypothesis | ✓ carried, in any open `W` |
| `prop:faster`, second assertion: `C` slower than `C'` | ⚠ weakened: not used, only the hypothesis on curves |
| `thm:two` (2): arcs, no end point, `≤` locally closed for `C`; no time loop for `C'` | ✓ carried (`SmallClosedLe`) |
| — Hausdorff, countable basis | first assertion ⚠ weakened: T1; second ✓ |
| — locally compact, `C` tarentin | ✓ carried, for the second assertion |

## SCOPE (disclosed)

* `u : M → B` is a map of `M`, and `E.IsSolution u` says that its restriction to the open set `M` is in `E.Sol ⊤`. On an open `U`, a
  solution is a map `U → B`, as in the text.
* `DeterminedByPast` and the theorem are on the whole of `M`; no form in an open `W` is given.
* « Inextensible before its beginning » is `PastInextensible` (DEC-13), which is `def:inextensible` of the notes.
* `S` closed is used to have `M ∖ S` open. A counter-example without it is given by hand in
  `campaign/T-abs-determination/REPORT.json`, not in Lean.
* `exists_causalCurveIn_of_antitone_on` repeats the proof of `exists_causalCurveIn_of_antitone` (`Causal.GerochComplete.Curves`, `W = M`)
  in an open `W`.
* The examples, and an instance where all the hypotheses hold, are in `Causal.Model.Determination`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v

/-! ### Equations -/

/-- **An equation on `M` with values in `B`** (`def:equation`): for each open set `U`, a set of maps `U → B`, the
solutions on `U`, stable by restriction, and by gluing. -/
structure Equation (M : Type u) (B : Type v) [TopologicalSpace M] where
  /-- The solutions on the open set `U`. -/
  Sol : ∀ U : Opens M, Set (U → B)
  /-- The restriction of a solution is a solution. -/
  restrict : ∀ {U V : Opens M} (h : V ≤ U) {u : U → B}, u ∈ Sol U → (fun x : V => u ⟨x, h x.2⟩) ∈ Sol V
  /-- A map on `U` which is a solution on each member of a cover of `U` is a solution. -/
  glue : ∀ {U : Opens M} (𝒪 : Set (Opens M)) (h𝒪 : ∀ O ∈ 𝒪, O ≤ U), (∀ x ∈ U, ∃ O ∈ 𝒪, x ∈ O) →
    ∀ u : U → B, (∀ (O : Opens M) (hO : O ∈ 𝒪), (fun x : O => u ⟨x, h𝒪 O hO x.2⟩) ∈ Sol O) → u ∈ Sol U

namespace Equation

variable {M : Type u} {B : Type v} [TopologicalSpace M] (E : Equation M B)

/-- A map of `M` is a **solution** if it is one on the open set `M`. -/
def IsSolution (u : M → B) : Prop := (fun x : (⊤ : Opens M) => u x) ∈ E.Sol ⊤

variable {E}

/-- The gluing axiom for a family indexed by any type, as in the text. -/
theorem glue_family {ι : Sort*} {U : Opens M} (O : ι → Opens M) (hO : ∀ i, O i ≤ U) (hU : ∀ x ∈ U, ∃ i, x ∈ O i)
    {u : U → B} (h : ∀ i, (fun x : O i => u ⟨x, hO i x.2⟩) ∈ E.Sol (O i)) : u ∈ E.Sol U :=
  E.glue (range O) (by rintro _ ⟨i, rfl⟩; exact hO i)
    (fun x hx => (hU x hx).elim fun i hi => ⟨O i, ⟨i, rfl⟩, hi⟩) u (by rintro _ ⟨i, rfl⟩; exact h i)

theorem IsSolution.restrict {u : M → B} (h : E.IsSolution u) (U : Opens M) : (fun x : U => u x) ∈ E.Sol U :=
  E.restrict le_top h

end Equation

namespace Causality

variable {M : Type u} {B : Type v} [TopologicalSpace M]

/-! ### Domains of dependence, one-sided -/

section Domains

variable (C : Causality M)

/-- **The future domain of dependence** `D⁺(S)` in the open `W` (`def:dependence`): the points `p` of `W` such that every
causal curve of `W` which ends at `p` and is inextensible before its beginning meets `S`. -/
def futureDomain (W : Opens M) (S : Set M) : Set M :=
  {p | p ∈ W ∧ ∀ (I : Set ℝ) (c : ℝ → M) (b : ℝ), C.PastInextensible W I c → IsGreatest I b → c b = p →
    (c '' I ∩ S).Nonempty}

/-- **The past domain of dependence** `D⁻(S)` in `W`: the future one for the opposite causality. -/
def pastDomain (W : Opens M) (S : Set M) : Set M := C.dual.futureDomain W S

variable {C} {W : Opens M} {S T : Set M} {I : Set ℝ} {c : ℝ → M}

theorem futureDomain_subset : C.futureDomain W S ⊆ W := fun _ hp => hp.1

theorem subset_futureDomain (hS : S ⊆ W) : S ⊆ C.futureDomain W S :=
  fun p hp => ⟨hS hp, fun _ _ b _ hb hc => ⟨p, ⟨b, hb.1, hc⟩, hp⟩⟩

theorem futureDomain_mono (h : S ⊆ T) : C.futureDomain W S ⊆ C.futureDomain W T := fun _ hp =>
  ⟨hp.1, fun I c b hc hb hcb => (hp.2 I c b hc hb hcb).mono (inter_subset_inter_right _ h)⟩

/-- `D⁻(S)` with curves of `C`: every causal curve which begins at `p` and is inextensible after its end meets `S`. -/
theorem mem_pastDomain_iff {p : M} : p ∈ C.pastDomain W S ↔ p ∈ W ∧ ∀ (I : Set ℝ) (c : ℝ → M) (a : ℝ),
    C.FutureInextensible W I c → IsLeast I a → c a = p → (c '' I ∩ S).Nonempty := by
  have himg : ∀ (I : Set ℝ) (c : ℝ → M), (fun t => c (-t)) '' (-I) = c '' I := fun I c => by
    ext x
    exact ⟨fun ⟨t, ht, h⟩ => ⟨-t, ht, h⟩, fun ⟨t, ht, h⟩ => ⟨-t, by simpa using ht, by simpa using h⟩⟩
  refine and_congr Iff.rfl ⟨fun h I c a hc ha hca => ?_, fun h I c b hc hb hcb => ?_⟩
  · have h1 := h (-I) (fun t => c (-t)) (-a) (dual_pastInextensible_iff.2 hc)
      ⟨by simpa using ha.1, fun t ht => by have := ha.2 (show -t ∈ I from ht); linarith⟩ (by simpa using hca)
    rwa [himg] at h1
  · have h1 := h (-I) (fun t => c (-t)) (-b)
      (dual_futureInextensible_iff (C := C.dual) (I := I) (c := c) |>.2 hc)
      ⟨by simpa using hb.1, fun t ht => by have := hb.2 (show -t ∈ I from ht); linarith⟩ (by simpa using hcb)
    rwa [himg] at h1

/-- The final piece of a curve which is inextensible after its end is so too, without time loop. -/
theorem FutureInextensible.inter_Ici (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y)
    (hc : C.FutureInextensible W I c) {t₀ : ℝ} (ht₀ : t₀ ∈ I) : C.FutureInextensible W (I ∩ Ici t₀) c := by
  refine ⟨⟨⟨t₀, ht₀, self_mem_Ici⟩, hc.1.ordConnected.inter ordConnected_Ici, fun a ha b hb =>
    hc.1.curve a ha.1 b hb.1⟩, ?_⟩
  rintro ⟨I', c', hc', ⟨φ, hφ, hm, ho, he, hinit⟩, t', ht', hnew⟩
  refine hc.2 (futureExtensible_of_final_on hcaus hc.1 inter_subset_left ⟨ht₀, self_mem_Ici⟩
    (fun t ht s hs hst => ⟨ht, le_trans hs.2 hst⟩) hc' hφ hm ho he hinit ht' (fun t ht => ?_) hnew)
  by_contra hle
  obtain ⟨s, hs, hse⟩ := hinit t ht t' ht' (not_lt.1 hle)
  exact hnew s hs (hse ▸ he s hs)

/-- The initial piece of a curve which is inextensible before its beginning is so too, without time loop. -/
theorem PastInextensible.inter_Iic (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y)
    (hc : C.PastInextensible W I c) {t₀ : ℝ} (ht₀ : t₀ ∈ I) : C.PastInextensible W (I ∩ Iic t₀) c := by
  have h := FutureInextensible.inter_Ici (C := C.dual) (fun x y h1 h2 => hcaus h2 h1)
    (dual_futureInextensible_iff.2 hc) (t₀ := -t₀) (by simpa using ht₀)
  refine dual_futureInextensible_iff.1 ?_
  rwa [inter_neg, neg_Iic]

/-- **The two-sided domain of dependence is contained in the union of the two others.** No hypothesis. -/
theorem dependenceDomain_subset_union : C.dependenceDomain W S ⊆ C.futureDomain W S ∪ C.pastDomain W S := by
  rintro p ⟨hpW, hp⟩
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : ∃ (I : Set ℝ) (c : ℝ → M) (b : ℝ), C.PastInextensible W I c ∧ IsGreatest I b ∧ c b = p ∧
      ¬ (c '' I ∩ S).Nonempty := by
    by_contra h; push Not at h
    exact h1 ⟨hpW, fun I c b hc hb hcb => h I c b hc hb hcb⟩
  have h2' : ∃ (J : Set ℝ) (d : ℝ → M) (a : ℝ), C.FutureInextensible W J d ∧ IsLeast J a ∧ d a = p ∧
      ¬ (d '' J ∩ S).Nonempty := by
    by_contra h; push Not at h
    exact h2 (mem_pastDomain_iff.2 ⟨hpW, fun I c b hc hb hcb => h I c b hc hb hcb⟩)
  obtain ⟨I, c, b, hc, hb, hcb, hcS⟩ := h1'
  obtain ⟨J, d, a, hd, ha, hda, hdS⟩ := h2'
  -- the two curves end to end, the second one moved to begin at `b`
  set K : Set ℝ := {t | (t ≤ b ∧ t ∈ I) ∨ (b ≤ t ∧ t + (a - b) ∈ J)} with hK
  set k : ℝ → M := fun t => if t ≤ b then c t else d (t + (a - b)) with hk
  have hkI : ∀ t, t ≤ b → k t = c t := fun t ht => if_pos ht
  have hkJ : ∀ t, b ≤ t → k t = d (t + (a - b)) := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [hkI _ le_rfl, hcb, ← hda]; congr 1; ring
    · exact if_neg (not_le.2 h)
  have hKle : ∀ t ∈ K, t ≤ b → t ∈ I := by
    rintro t (⟨-, h⟩ | ⟨h, -⟩) ht
    · exact h
    · rw [le_antisymm ht h]; exact hb.1
  have hKge : ∀ t ∈ K, b ≤ t → t + (a - b) ∈ J := by
    rintro t (⟨h, -⟩ | ⟨-, h⟩) ht
    · rw [le_antisymm h ht, show b + (a - b) = a by ring]; exact ha.1
    · exact h
  have hbK : b ∈ K := Or.inl ⟨le_rfl, hb.1⟩
  have hdc : C.CausalCurveIn W {t | t + (a - b) ∈ J} fun t => d (t + (a - b)) := by
    refine hd.1.comp (ψ := fun t => t + (a - b)) ⟨b, ?_⟩ ⟨fun x hx y hy z hz => hd.1.ordConnected.out hx hy
      ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩ (fun s _ t _ hst => by simpa using hst) (by fun_prop) fun t ht => ht
    show b + (a - b) ∈ J
    rw [show b + (a - b) = a by ring]; exact ha.1
  have hKc : C.CausalCurveIn W K k := by
    refine ⟨⟨b, hbK⟩, ⟨fun x hx y hy z hz => ?_⟩, fun x hx y hy => ?_⟩
    · rcases le_total z b with h | h
      · exact Or.inl ⟨h, hc.1.ordConnected.out (hKle x hx (hz.1.trans h)) hb.1 ⟨hz.1, h⟩⟩
      · exact Or.inr ⟨h, hd.1.ordConnected.out ha.1 (hKge y hy (h.trans hz.2)) ⟨by linarith, by linarith [hz.2]⟩⟩
    · rcases lt_or_ge y x with h | hxy
      · exact CurveOn.of_lt h
      rcases le_total y b with h | h
      · exact (hc.1.curve x (hKle x hx (hxy.trans h)) y (hKle y hy h)).congr fun t ht => (hkI t (ht.2.trans h)).symm
      rcases le_total b x with h' | h'
      · exact (hdc.curve x (hKge x hx h') y (hKge y hy h)).congr fun t ht => (hkJ t (h'.trans ht.1)).symm
      · exact CurveOn.concat C.isRelFamily_le (hc.1.curve x (hKle x hx h') b hb.1)
          (hdc.curve b (hKge b hbK le_rfl) y (hKge y hy h)) h' h (by rw [← hkJ b le_rfl, hkI b le_rfl])
  have hKi : C.Inextensible W K k := by
    refine inextensible_iff.2 ⟨⟨hKc, fun h => hc.2 ?_⟩, ⟨hKc, fun h => hd.2 ?_⟩⟩
    · refine PastExtensible.of_dual_reverse ?_
      have h' : C.dual.FutureExtensible W (-K) fun t => k (-t) := by
        by_contra h'
        have h2 : C.PastInextensible W K k := dual_futureInextensible_iff.1 ⟨hKc.reverse, h'⟩
        exact h2.2 h
      refine h'.of_subArc hc.1.reverse.nonempty (φ := id) strictMonoOn_id (fun t ht => ?_) ?_ fun t ht => ?_
      · exact Or.inl ⟨hb.2 ht, ht⟩
      · rw [image_id]; exact hc.1.reverse.ordConnected
      · exact hkI _ (hb.2 ht)
    · refine h.of_subArc hd.1.nonempty (φ := fun t => t + (b - a)) (fun s _ t _ hst => by simpa using hst)
        (fun t ht => Or.inr ⟨by linarith [ha.2 ht], by
          rw [show t + (b - a) + (a - b) = t by ring]; exact ht⟩) ⟨?_⟩ fun t ht => ?_
      · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ z hz
        exact ⟨z - (b - a), hd.1.ordConnected.out hs ht ⟨by linarith [hz.1], by linarith [hz.2]⟩, by simp⟩
      · rw [hkJ _ (by linarith [ha.2 ht]), show t + (b - a) + (a - b) = t by ring]
  obtain ⟨_, ⟨t, ht, rfl⟩, hS⟩ := hp K k hKi ⟨b, hbK, (hkI b le_rfl).trans hcb⟩
  rcases le_total t b with h | h
  · exact hcS ⟨k t, ⟨t, hKle t ht h, (hkI t h).symm⟩, hS⟩
  · exact hdS ⟨k t, ⟨_, hKge t ht h, (hkJ t h).symm⟩, hS⟩

/-- **`D(S) = D⁺(S) ∪ D⁻(S)`** on an open set without time loop. -/
theorem dependenceDomain_eq_union (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y) :
    C.dependenceDomain W S = C.futureDomain W S ∪ C.pastDomain W S := by
  refine dependenceDomain_subset_union.antisymm (union_subset ?_ ?_)
  · rintro p ⟨hpW, hp⟩
    refine ⟨hpW, ?_⟩
    rintro I c hc ⟨t, ht, htp⟩
    exact (hp _ c t ((inextensible_iff.1 hc).1.inter_Iic hcaus ht) ⟨⟨ht, self_mem_Iic⟩, fun s hs => hs.2⟩ htp).mono
      (inter_subset_inter_left _ (image_mono inter_subset_left))
  · intro p hp
    obtain ⟨hpW, hp⟩ := mem_pastDomain_iff.1 hp
    refine ⟨hpW, ?_⟩
    rintro I c hc ⟨t, ht, htp⟩
    exact (hp _ c t ((inextensible_iff.1 hc).2.inter_Ici hcaus ht) ⟨⟨ht, self_mem_Ici⟩, fun s hs => hs.2⟩ htp).mono
      (inter_subset_inter_left _ (image_mono inter_subset_left))

/-- **If `S` is a Cauchy surface of `W`, then `W = D⁺(S) ∪ D⁻(S)`**. Neither arcs nor « no time loop » are used. -/
theorem IsCauchySurfaceOn.futureDomain_union_pastDomain (h : C.IsCauchySurfaceOn W S) :
    C.futureDomain W S ∪ C.pastDomain W S = W :=
  (union_subset futureDomain_subset (futureDomain_subset (C := C.dual))).antisymm
    ((dependenceDomain_eq_of_isCauchySurfaceOn h).symm.subset.trans dependenceDomain_subset_union)

end Domains

/-! ### Determined by the past -/

section Determined

variable (C : Causality M) (E : Equation M B)

/-- **`u` is determined by the past** for the causality `C` (`def:determined`): every point `p` has arbitrarily small open
neighbourhoods `U` such that a solution `v` on `U`, equal to `u` near each `y ≤_U p` other than `p`, is equal to `u` near
`p`. -/
def DeterminedByPast (u : M → B) : Prop :=
  ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ v ∈ E.Sol U,
    (∀ y, C.le U y p → y ≠ p → ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z) →
      ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z

/-- **Determined by the future**: determined by the past for the opposite causality. -/
def DeterminedByFuture (u : M → B) : Prop := C.dual.DeterminedByPast E u

end Determined

section Theorem

variable {C : Causality M} {E : Equation M B} {W : Opens M} {S : Set M} {I : Set ℝ} {c : ℝ → M}

/-- **What an extension before the beginning gives**: a point `x` before the curve, and in every open `N ∋ x` the
relations `x ≤_N c s` near the beginning. So `c` tends to `x`, and nothing is asked of `≤`. -/
theorem PastExtensible.exists_first (h : C.PastExtensible W I c) (hI : I.Nonempty) :
    ∃ x ∈ W, ∀ N : Opens M, N ≤ W → x ∈ N → ∃ t ∈ I, ∀ s ∈ I, s ≤ t → C.le N x (c s) := by
  obtain ⟨I', c', hc', ⟨φ, hφ, hm, -, he, hend⟩, t', ht', hnew⟩ := h
  have hlt : ∀ t ∈ I, t' < φ t := fun t ht => by
    by_contra hle
    obtain ⟨s, hs, hse⟩ := hend t ht t' ht' (not_lt.1 hle)
    exact hnew s hs (hse ▸ he s hs)
  obtain ⟨t₀, ht₀⟩ := hI
  have hne : (φ '' I).Nonempty := ⟨_, t₀, ht₀, rfl⟩
  have hbdd : BddBelow (φ '' I) := ⟨t', by rintro _ ⟨t, ht, rfl⟩; exact (hlt t ht).le⟩
  set a := sInf (φ '' I) with ha
  have hale : ∀ t ∈ I, a ≤ φ t := fun t ht => csInf_le hbdd ⟨t, ht, rfl⟩
  have haI : a ∈ I' := hc'.ordConnected.out ht' (hm ht₀)
    ⟨le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact (hlt t ht).le), hale t₀ ht₀⟩
  refine ⟨c' a, hc'.mem haI, fun N hN hxN => ?_⟩
  obtain ⟨l, r, hl, hr, hrel⟩ := (hc'.curve a haI (φ t₀) (hm ht₀)).rel a ⟨le_rfl, hale t₀ ht₀⟩ N hN hxN
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, htr⟩ := exists_lt_of_csInf_lt hne hr
  have key : ∀ t ∈ I, t ≤ t₀ → t ≤ t₁ → C.le N (c' a) (c t) := fun t ht h0 h1 => by
    rw [← he t ht]
    rcases (hale t ht).eq_or_lt with h | h
    · rw [← h]; exact C.le_refl hxN
    · exact hrel a ⟨le_rfl, hale t₀ ht₀⟩ (φ t) ⟨h.le, hφ.monotoneOn ht ht₀ h0⟩ hl h
        ((hφ.monotoneOn ht ht₁ h1).trans_lt htr)
  rcases le_total t₀ t₁ with h | h
  · exact ⟨t₀, ht₀, fun s hs hst => key s hs hst (hst.trans h)⟩
  · exact ⟨t₁, ht₁, fun s hs hst => key s hs (hst.trans h) hst⟩

/-- **A curve of `W` through all the points of a decreasing sequence of `≤_W`**, over `]-∞, 0]`, with the `n`-th point at
`-n`. For `W = M` it is `exists_causalCurveIn_of_antitone`. -/
theorem exists_causalCurveIn_of_antitone_on (hC : C.CausallyArcConnected) {x : ℕ → M}
    (hx : ∀ n, C.le W (x (n + 1)) (x n)) : ∃ c : ℝ → M, C.CausalCurveIn W (Iic 0) c ∧ ∀ n : ℕ, c (-n) = x n := by
  choose g hg hg0 hg1 using fun n => (hC W le_top (x (n + 1)) (x n)).1.1 (hx n)
  set c : ℝ → M := fun t => g ⌊-t⌋₊ (t + (⌊-t⌋₊ + 1)) with hcdef
  have hcn : ∀ n : ℕ, c (-n) = x n := fun n => by
    simp only [hcdef, neg_neg, Nat.floor_natCast]
    rw [show -(n : ℝ) + (n + 1) = 1 by ring, hg1]
  have hcI : ∀ (n : ℕ) (t : ℝ), -(n + 1 : ℝ) ≤ t → t ≤ -n → c t = g n (t + (n + 1)) := fun n t h1 h2 => by
    rcases h1.eq_or_lt with h | h
    · rw [← h, show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring, hcn,
        show -((n + 1 : ℕ) : ℝ) + (n + 1) = 0 by push_cast; ring, hg0]
    · have : ⌊-t⌋₊ = n := (Nat.floor_eq_iff (by have := n.cast_nonneg (α := ℝ); linarith)).2
        ⟨by linarith, by linarith⟩
      simp only [hcdef, this]
  have hcurve : ∀ n : ℕ, C.CausalCurveOn W c (-n) 0 := fun n => by
    induction n with
    | zero =>
      have h0 := hcn 0
      refine (causalCurveOn_const (C := C) (p := x 0) (W := W) (C.le_mem_right (hx 0))).congr fun t ht => ?_
      have : t = -((0 : ℕ) : ℝ) := le_antisymm (by simpa using ht.2) ht.1
      rw [this, h0]
    | succ n ih =>
      have h1 : C.CausalCurveOn W (fun t => g n (1 * t + (n + 1))) (-((n + 1 : ℕ) : ℝ)) (-n) :=
        CurveOn.comp_affine (k := 1) (m := n + 1) one_pos (by
          have e1 : (1 : ℝ) * (-((n + 1 : ℕ) : ℝ)) + (n + 1) = 0 := by push_cast; ring
          have e2 : (1 : ℝ) * (-(n : ℝ)) + (n + 1) = 1 := by ring
          rw [e1, e2]; exact hg n)
      refine (CurveOn.concat C.isRelFamily_le h1 ih (by push_cast; linarith) (by simp) ?_).congr fun t ht => ?_
      · rw [hcn, show (1 : ℝ) * (-(n : ℝ)) + (n + 1) = 1 by ring, hg1]
      · by_cases h : t ≤ -n
        · simp only [h, if_true]
          rw [hcI n t (by have := ht.1; push_cast at this; linarith) h, one_mul]
        · simp only [h, if_false]
  refine ⟨c, ⟨⟨0, mem_Iic.2 le_rfl⟩, ordConnected_Iic, fun a ha b hb => ?_⟩, hcn⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact CurveOn.restrict (hcurve n) (by linarith) hb le_rfl fun t ht =>
    (hcurve n).mem t ⟨by linarith [ht.1], ht.2.trans hb⟩

/-- **The first point**: a closed set `B`, in an open set `V` which does not meet `S`, has a first point for `≤_V` before each of its points
which is in `D⁺(S)`. -/
theorem exists_first_of_mem_futureDomain [T2Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected) {V : Opens M}
    (hVS : ∀ x ∈ V, x ∉ S) {B : Set M} (hB : IsClosed B) (hBV : B ⊆ V) {p : M} (hp : p ∈ C.futureDomain ⊤ S) (hpB : p ∈ B) :
    ∃ w ∈ B, C.le V w p ∧ ∀ y ∈ B, C.le V y w → y = w := by
  set P : Set M := {z | C.le V z p ∧ z ∈ B} with hP
  have hpP : p ∈ P := ⟨C.le_refl (hBV hpB), hpB⟩
  have hseq : ∀ y : ℕ → M, (∀ n, y n ∈ P) → (∀ n, y (n + 1) = y n ∨ C.le V (y (n + 1)) (y n)) →
      ∃ l ∈ P, Tendsto y atTop (𝓝 l) ∧ ∀ n, l = y n ∨ C.le V l (y n) := by
    intro y hyP hy
    have hy' : ∀ n, C.le V (y (n + 1)) (y n) := fun n => (hy n).elim (fun h => h ▸ C.le_refl (hBV (hyP _).2)) id
    obtain ⟨c, hc, hcn⟩ := exists_causalCurveIn_of_antitone_on (W := V) hC
      (x := fun n => Nat.casesOn n p y) (fun n => by
        cases n with
        | zero => exact (hyP 0).1
        | succ n => exact hy' n)
    have hcy : ∀ n : ℕ, c (-((n + 1 : ℕ) : ℝ)) = y n := fun n => hcn (n + 1)
    have hcp : c 0 = p := by simpa using hcn 0
    have hcT : C.CausalCurveIn ⊤ (Iic 0) c :=
      ⟨hc.nonempty, hc.ordConnected, fun a ha b hb => CurveOn.mono_opens C.isRelFamily_le (hc.curve a ha b hb) le_top⟩
    have hext : C.PastExtensible ⊤ (Iic 0) c := by
      by_contra h
      obtain ⟨_, ⟨t, ht, rfl⟩, hS'⟩ := hp.2 (Iic 0) c 0 ⟨hcT, h⟩ isGreatest_Iic hcp
      exact hVS _ (hc.mem ht) hS'
    obtain ⟨x, -, hx⟩ := hext.exists_first ⟨0, mem_Iic.2 le_rfl⟩
    have hneg : ∀ n : ℕ, -((n + 1 : ℕ) : ℝ) ≤ 0 := fun n => neg_nonpos.2 (Nat.cast_nonneg _)
    have hlim : Tendsto y atTop (𝓝 x) := fun O hO => by
      obtain ⟨t, -, ht⟩ := hx ⟨interior O, isOpen_interior⟩ le_top (mem_interior_iff_mem_nhds.2 hO)
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge (-t)
      refine mem_map.2 (mem_atTop_sets.2 ⟨n₀, fun n hn => ?_⟩)
      have h1 : (n₀ : ℝ) ≤ n := Nat.cast_le.2 hn
      have h2 := C.le_mem_right (ht _ (hneg n) (by push_cast; linarith))
      rw [hcy] at h2
      exact show y n ∈ O from interior_subset h2
    have hxB : x ∈ B := hB.mem_of_tendsto hlim (Eventually.of_forall fun n => (hyP n).2)
    obtain ⟨t, ht0, ht⟩ := hx V le_top (hBV hxB)
    have hxy : ∀ n, C.le V x (y n) := fun n => by
      have h1 : min t (-((n + 1 : ℕ) : ℝ)) ∈ Iic (0 : ℝ) := mem_Iic.2 ((min_le_left _ _).trans (mem_Iic.1 ht0))
      have h2 := hc.le_of_le h1 (hneg n) (min_le_right _ _)
      rw [hcy] at h2
      exact C.le_trans (ht _ h1 (min_le_left _ _)) h2
    exact ⟨x, ⟨C.le_trans (hxy 0) (hyP 0).1, hxB⟩, hlim, fun n => Or.inr (hxy n)⟩
  obtain ⟨w, hwP, -, hmin⟩ := exists_minimal_of_seq (r := fun a b => a = b ∨ C.le V a b) (P := P)
    (fun _ => Or.inl rfl) (by
      rintro a b d (rfl | h1) (rfl | h2)
      · exact Or.inl rfl
      · exact Or.inr h2
      · exact Or.inr h1
      · exact Or.inr (C.le_trans h1 h2)) hseq hpP
  exact ⟨w, hwP.2, hwP.1, fun y hy hyw => hmin y ⟨C.le_trans hyw hwP.1, hy⟩ (Or.inr hyw)⟩

/-- **The domain of dependence is determined** (`thm:determination`). Let `M` be Hausdorff with a countable basis, and
causally arc-connected. Let `u` be determined by the past, `S` closed, and `v` a solution equal to `u` near `S`. Then `v = u`
near each point of `D⁺(S)`. That `≤` is locally closed is not used, nor that `u` is a solution. -/
theorem DeterminedByPast.eventuallyEq_of_mem_futureDomain [T2Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) {u v : M → B} (hu : C.DeterminedByPast E u) (hS : IsClosed S) (hv : E.IsSolution v)
    (huv : ∀ x ∈ S, v =ᶠ[𝓝 x] u) {p : M} (hp : p ∈ C.futureDomain ⊤ S) : v =ᶠ[𝓝 p] u := by
  by_contra hbad
  set M' : Opens M := ⟨Sᶜ, hS.isOpen_compl⟩
  have hop : IsOpen {w | v =ᶠ[𝓝 w] u} := isOpen_setOf_eventually_nhds
  obtain ⟨w, hwB, hwp, hmin⟩ := exists_first_of_mem_futureDomain hC (V := M') (S := S) (fun _ h => h)
    (B := {w | v =ᶠ[𝓝 w] u}ᶜ) hop.isClosed_compl (fun w hw hwS => hw (huv w hwS)) hp hbad
  obtain ⟨U, hwU, hUM, hU⟩ := hu w M' (M'.isOpen.mem_nhds (C.le_mem_left hwp))
  refine hwB ?_
  have h1 := hU (fun x : U => v x) (hv.restrict U) fun y hy hne => by
    have hgood : v =ᶠ[𝓝 y] u := by
      by_contra h
      exact hne (hmin y h (C.le_mono hUM hy))
    filter_upwards [hgood] with z hz _ using hz
  filter_upwards [h1, U.isOpen.mem_nhds hwU] with z hz hzU using hz hzU

/-- **The past domain of dependence is determined**, for a solution determined by the future, by time reversal. -/
theorem DeterminedByFuture.eventuallyEq_of_mem_pastDomain [T2Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) {u v : M → B} (hu : C.DeterminedByFuture E u) (hS : IsClosed S) (hv : E.IsSolution v)
    (huv : ∀ x ∈ S, v =ᶠ[𝓝 x] u) {p : M} (hp : p ∈ C.pastDomain ⊤ S) : v =ᶠ[𝓝 p] u :=
  DeterminedByPast.eventuallyEq_of_mem_futureDomain (C := C.dual) (dual_causallyArcConnectedOn.2 hC) hu hS hv huv hp

/-- **The same with a neighbourhood of `S`**, as in the text: `v = u` on an open set which contains `S`. -/
theorem DeterminedByPast.eventuallyEq_of_eqOn [T2Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) {u v : M → B} (hu : C.DeterminedByPast E u) (hS : IsClosed S) (hv : E.IsSolution v)
    {O : Set M} (hO : O ∈ 𝓝ˢ S) (huv : EqOn v u O) {p : M} (hp : p ∈ C.futureDomain ⊤ S) : v =ᶠ[𝓝 p] u :=
  hu.eventuallyEq_of_mem_futureDomain hC hS hv
    (fun _ hx => mem_of_superset (mem_nhdsSet_iff_forall.1 hO _ hx) huv) hp

/-- **With a Cauchy surface, `v = u`**, for a solution determined by the past and by the future. -/
theorem IsCauchySurface.eq_of_determined [T2Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    {u v : M → B} (hp : C.DeterminedByPast E u) (hf : C.DeterminedByFuture E u) (hSc : C.IsCauchySurface S)
    (hS : IsClosed S) (hv : E.IsSolution v) (huv : ∀ x ∈ S, v =ᶠ[𝓝 x] u) : v = u := by
  funext x
  have hx : x ∈ C.futureDomain ⊤ S ∪ C.pastDomain ⊤ S := by
    rw [IsCauchySurfaceOn.futureDomain_union_pastDomain hSc]; trivial
  rcases hx with hx | hx
  · exact (hp.eventuallyEq_of_mem_futureDomain hC hS hv huv hx).self_of_nhds
  · exact (hf.eventuallyEq_of_mem_pastDomain hC hS hv huv hx).self_of_nhds

end Theorem

/-! ### A faster causality -/

section Faster

variable {C C' : Causality M} {E : Equation M B} {W : Opens M} {S : Set M}

/-- **Determined by the past, for a faster causality** (`prop:faster`). -/
theorem DeterminedByPast.of_faster (h : C.LeNested C') {u : M → B} (hu : C.DeterminedByPast E u) :
    C'.DeterminedByPast E u := fun p N hN => by
  obtain ⟨U, hpU, hUN, hU⟩ := hu p N hN
  exact ⟨U, hpU, hUN, fun v hv hy => hU v hv fun y hyp => hy y (h hyp)⟩

theorem DeterminedByFuture.of_faster (h : C.LeNested C') {u : M → B} (hu : C.DeterminedByFuture E u) :
    C'.DeterminedByFuture E u := DeterminedByPast.of_faster (dual_leNested_iff.2 h) hu

/-- **A faster causality has a smaller domain of dependence** (`prop:faster`), if the curves which are inextensible before
their beginning are so for the faster causality. -/
theorem futureDomain_subset_of_nested
    (h : ∀ (I : Set ℝ) (c : ℝ → M), C.PastInextensible W I c → C'.PastInextensible W I c) :
    C'.futureDomain W S ⊆ C.futureDomain W S :=
  fun _ hp => ⟨hp.1, fun I c b hc => hp.2 I c b (h I c hc)⟩

/-- **The same, with the hypothesis on curves proved**: `C` slower than `C'`, causally arc-connected, without time loop,
without first point, and limits of related pairs near each point related nearby. -/
theorem futureDomain_subset_of_leNested [T1Space M] (h : C.LeNested C') (hC : C.CausallyArcConnected)
    (hcaus : C.IsCausal) (hE : C.NoPastEndpoint) (hL : ∀ p ∈ W, NestedClosed.LocalLimitsAt C W p) :
    C'.futureDomain W S ⊆ C.futureDomain W S := by
  refine futureDomain_subset_of_nested fun I c hc => pastInextensible_of_nested (h.curveNestedOn W)
    (fun x y h1 h2 => hcaus (C.le_mono le_top h1) (C.le_mono le_top h2)) hL (fun p hp => ?_) hc
  obtain ⟨γ, a, b, hab, hγ, h1, h2⟩ := NestedClosed.exists_curve_of_noFutureEndpoint (C := C.dual)
    (dual_causallyArcConnectedOn.2 hC) hE hp
  exact ⟨fun t => γ (-t), -b, -a, neg_le_neg hab, CurveOn.neg (r := C.dual.le)
    (by rw [neg_neg, neg_neg]; exact hγ), by simpa using h1, by simpa using h2⟩

end Faster

/-! ### What passes from a causality to a slower one -/

section TwoCausalities

variable {C C' : Causality M} {S : Set M}

variable (C) in
/-- **`≤` is locally closed** (`def:locally-closed`): each point has arbitrarily small open neighbourhoods `V` such that
`≤_V` is closed in `V × V`. It is the hypothesis which `limitsAttach_of_isClosed_small` (`Causal.GerochComplete.Attach`) writes out. It is not
`LocallyClosedLe` (`Causal.GerochClosedOnly`), which speaks of the relation of `M` near each point; both give `LocalLimitsLe`. -/
def SmallClosedLe : Prop := ∀ (p : M) (N : Opens M), p ∈ N → ∃ V ≤ N, p ∈ V ∧
  closure {z : M × M | C.le V z.1 z.2} ∩ ((V : Set M) ×ˢ (V : Set M)) ⊆ {z : M × M | C.le V z.1 z.2}

theorem SmallClosedLe.localLimitsAt (h : C.SmallClosedLe) (W : Opens M) (p : M) : NestedClosed.LocalLimitsAt C W p :=
  fun N _ hp => by
    obtain ⟨V, hVN, hpV, hV⟩ := h p N hp
    exact ⟨V, hpV, fun z hz => C.le_mono hVN (hV hz)⟩

theorem SmallClosedLe.localLimitsLe (h : C.SmallClosedLe) : C.LocalLimitsLe := fun p => by
  obtain ⟨V, -, hpV, hV⟩ := h p ⊤ trivial
  exact ⟨V, hpV, fun z hz => C.le_mono le_top (hV hz)⟩

/-- `≤` closed, and small causally convex open sets, give `≤` locally closed. -/
theorem smallClosedLe_of_isClosed_le (hC : C.CausallyArcConnected) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2})
    (hSC : C.StronglyCausalOpen) : C.SmallClosedLe := fun p N hp => by
  obtain ⟨V, hpV, hVN, hV⟩ := hSC p N (N.isOpen.mem_nhds hp)
  refine ⟨V, hVN, hpV, fun z hz => le_of_causallyConvexIn hC hV Subset.rfl hz.2.1 hz.2.2 ?_⟩
  exact hle.closure_subset (closure_mono (fun _ h => C.le_mono le_top h) hz.1)

/-- **A strict clock of a faster causality is one of the slower**, the same function (`thm:two`, (1)). -/
theorem LeNested.strictClock (h : C.LeNested C') {T : M → ℝ} (hT : ∀ x y, C'.le ⊤ x y → x ≠ y → T x < T y) :
    ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y := fun x y hxy hne => hT x y (h hxy) hne

/-- **A Cauchy surface of a faster causality is one of the slower** (`thm:two`, (2)). -/
theorem isCauchySurface_of_leNested [T1Space M] (h : C.LeNested C') (hC : C.CausallyArcConnected)
    (hE : C.NoCausalEndpoint) (hL : C.SmallClosedLe) (hcaus : C'.IsCausal) (hS : C'.IsCauchySurface S) :
    C.IsCauchySurface S :=
  isCauchySurfaceOn_of_nested_of_localLimits (W := ⊤) (h.curveNestedOn ⊤) hC (LeNested.isCausal h hcaus) hE
    (fun p _ => hL.localLimitsAt ⊤ p) hS

/-- **Then the slower one is globally hyperbolic** (`thm:two`, (2)), if `M` is locally compact, and `C` tarentin. -/
theorem globallyHyperbolic_of_leNested [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    (h : C.LeNested C') (hC : C.CausallyArcConnected) (hE : C.NoCausalEndpoint) (hL : C.SmallClosedLe)
    (hcaus : C'.IsCausal) (hT : C.Tarentin) (hS : C'.IsCauchySurface S) : C.GloballyHyperbolic := by
  haveI : MetrizableSpace M := metrizableSpace_of_t3_secondCountable M
  exact (isCauchySurface_of_leNested h hC hE hL hcaus hS).globallyHyperbolic_of_localLimitsLe hT hC
    (LeNested.isCausal h hcaus) hL.localLimitsLe

end TwoCausalities

end Causality

/-! ### Isomorphisms -/

section Iso

open Causality

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M} {D : Causality N} {e : M ≃ₜ N}
  {W : Opens M} {I : Set ℝ} {c : ℝ → M} {S : Set M}

namespace IsCausalIso

theorem pastExtensible_comp (h : IsCausalIso C D e) (hc : C.PastExtensible W I c) :
    D.PastExtensible (e.opensCongr W) I (e ∘ c) := by
  obtain ⟨I', c', hc', ⟨φ, hφ, hm, ho, he, hend⟩, t', ht', hnew⟩ := hc
  refine ⟨I', e ∘ c', ⟨hc'.nonempty, hc'.ordConnected, fun a ha b hb =>
    curveOn_comp e (fun _ _ _ h' => h.le_iff.1 h') (hc'.curve a ha b hb)⟩,
    ⟨φ, hφ, hm, ho, fun t ht => congrArg e (he t ht), hend⟩, t', ht', fun t ht h' => hnew t ht (e.injective h')⟩

theorem pastInextensible_comp (h : IsCausalIso C D e) (hc : C.PastInextensible W I c) :
    D.PastInextensible (e.opensCongr W) I (e ∘ c) := by
  refine ⟨⟨hc.1.nonempty, hc.1.ordConnected, fun a ha b hb =>
    curveOn_comp e (fun _ _ _ h' => h.le_iff.1 h') (hc.1.curve a ha b hb)⟩, fun h' => hc.2 ?_⟩
  have h1 := h.symm.pastExtensible_comp h'
  rw [symm_opensCongr_opensCongr] at h1
  have h2 : e.symm ∘ e ∘ c = c := by funext t; simp
  rwa [h2] at h1

theorem image_futureDomain_subset (h : IsCausalIso C D e) :
    e '' C.futureDomain W S ⊆ D.futureDomain (e.opensCongr W) (e '' S) := by
  rintro _ ⟨p, ⟨hpW, hp⟩, rfl⟩
  refine ⟨(mem_opensCongr e).2 hpW, fun I d b hd hb hdb => ?_⟩
  have h1 := h.symm.pastInextensible_comp hd
  rw [symm_opensCongr_opensCongr] at h1
  obtain ⟨_, ⟨t, ht, rfl⟩, hS⟩ := hp I _ b h1 hb (by simp [hdb])
  exact ⟨d t, ⟨t, ht, rfl⟩, _, hS, by simp⟩

/-- **The domain of dependence is carried by the isomorphisms.** -/
theorem futureDomain_image (h : IsCausalIso C D e) :
    D.futureDomain (e.opensCongr W) (e '' S) = e '' C.futureDomain W S := by
  refine Subset.antisymm (fun q hq => ⟨e.symm q, ?_, by simp⟩) h.image_futureDomain_subset
  have h2 := h.symm.image_futureDomain_subset ⟨q, hq, rfl⟩
  rwa [symm_opensCongr_opensCongr, homeomorph_symm_image_image] at h2

theorem futureDomain_top_image (h : IsCausalIso C D e) :
    D.futureDomain ⊤ (e '' S) = e '' C.futureDomain ⊤ S := by
  rw [← h.futureDomain_image, opensCongr_top]

end IsCausalIso

end Iso

end Causal
