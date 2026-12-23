import Causal.NoGluing.Curves

/-!
# Global hyperbolicity and gluing give causal curves

Programme target `T-abs-gluing-retype-dens`, its question on causalities that glue. No label of
`ETT.tex` is certified by this file; cited: `def:causal_arc_connectedness` — `ETT.tex:378`,
`def:globally_hyperbolic`. ETT-layer imports only, no model, no metric notion.

**The theorem** (`Precausality.GloballyHyperbolicOn.exists_causalCurveOn`): let `W` be an open set of
a Hausdorff second countable space, globally hyperbolic and absolutely minimal for a precausality.
Then `p ≤_W q` implies that a future causal curve of `W` over `[0, 1]` goes from `p` to `q`. So the
causal half of causal arc-connectedness holds on `W` itself
(`Precausality.GloballyHyperbolicOn.le_iff_exists_causalCurveOn`). For
`W = ⊤` and a causality this is `Causality.GloballyHyperbolic.exists_causalCurveOn`.

> The Lean object `glues : toPrecausality.Glues` is hereditary: `∀ W, AbsolutelyMinimalOn W`.
> (DEC-308, `lean-causal/docs/GLUING-DESIGN.md`, § 1)

**The proof.** Let `J(a, b)` be the diamond of `W`, compact and closed.
1. Zorn gives a maximal `≤_W`-chain `C` between `p` and `q` (`SaturatedChain`,
   `exists_saturatedChain`): a point of `J(p, q)` comparable to all of `C` is in `C`. Hence `C` is
   closed.
2. `C` is dense (`SaturatedChain.exists_between`): if `J(a, b) ∩ C = {a, b}` then `J(a, b) = {a, b}`,
   and no chain of small steps goes from `a` to `b`. This is the first use of gluing.
3. `C` is complete (`SaturatedChain.exists_isLub`), by compactness of the diamonds.
4. The diamonds of `C` shrink to the points of `C` (`SaturatedChain.exists_diamond_subset`).
5. `x ≤_W y` with `J(x, y) ⊆ N` gives `x ≤_N y` (`le_of_diamond_subset`): the second use of gluing.
6. Second countability gives a strictly increasing `T : C → [0, 1]`
   (`SaturatedChain.exists_height`), and `γ(s) = sup {c ∈ C | T c ≤ s}` is the curve.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `M` Hausdorff, second countable (`ETT.tex:255`) | ✓ instances |
| `W` globally hyperbolic | ✓ `P.GloballyHyperbolicOn W` |
| gluing (DEC-167, DEC-308) | ⚠ weakened: `P.AbsolutelyMinimalOn W`, for this `W` only |
| axiom (c), openness of `≪` | ⚠ weakened: not used, so `P` is any precausality |

## SCOPE (disclosed)

* **The causal relation of `W` only.** Causal arc-connectedness (`CausallyArcConnectedOn W`) asks more:
  the same on every open `U ≤ W`, and chronal curves for `≪`. Neither is proved here, and `U` need
  not be globally hyperbolic. With strong causality the causal half holds on every open `U`
  (`Precausality.GloballyHyperbolic.exists_causalCurveOn_of_stronglyCausal`); the chronal half fails
  even then (`Causal.puncturedChronology_separates`, `Causal.PuncturedChronology`).
* No strong causality and no tarentin hypothesis is used in the main theorem.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation Function

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Precausality

variable {P : Precausality M} {W : Opens M} {p q : M} {C : Set M}

/-- **A saturated chain** of `W` from `p` to `q`: a `≤_W`-chain `C` between `p` and `q`, containing
both, which contains each point of `J_W(p, q)` comparable to all of it. -/
structure SaturatedChain (P : Precausality M) (W : Opens M) (p q : M) (C : Set M) : Prop where
  left : p ∈ C
  right : q ∈ C
  le_left : ∀ c ∈ C, P.le W p c
  le_right : ∀ c ∈ C, P.le W c q
  total : ∀ a ∈ C, ∀ b ∈ C, P.le W a b ∨ P.le W b a
  saturated : ∀ z, P.le W p z → P.le W z q → (∀ c ∈ C, P.le W c z ∨ P.le W z c) → z ∈ C

theorem SaturatedChain.dual (h : P.SaturatedChain W p q C) : P.dual.SaturatedChain W q p C where
  left := h.right
  right := h.left
  le_left := h.le_right
  le_right := h.le_left
  total a ha b hb := (h.total a ha b hb).symm
  saturated z h₁ h₂ h₃ := h.saturated z h₂ h₁ fun c hc => (h₃ c hc).symm

/-- **Saturated chains exist** (Zorn). -/
theorem exists_saturatedChain (hpq : P.le W p q) : ∃ C, P.SaturatedChain W p q C := by
  let F : Set (Set M) := {C | (∀ c ∈ C, P.le W p c ∧ P.le W c q) ∧
    ∀ a ∈ C, ∀ b ∈ C, P.le W a b ∨ P.le W b a}
  have hp : P.le W p p := P.le_refl (P.le_mem_left hpq)
  have hq : P.le W q q := P.le_refl (P.le_mem_right hpq)
  have h0 : ({p, q} : Set M) ∈ F := by
    refine ⟨?_, ?_⟩
    · rintro c (rfl | rfl)
      · exact ⟨hp, hpq⟩
      · exact ⟨hpq, hq⟩
    · rintro a (rfl | rfl) b (rfl | rfl)
      · exact Or.inl hp
      · exact Or.inl hpq
      · exact Or.inr hpq
      · exact Or.inl hq
  obtain ⟨C, hsub, hC⟩ := zorn_subset_nonempty F (fun ch hch hchain _ => by
    refine ⟨⋃₀ ch, ⟨?_, ?_⟩, fun _ hs => subset_sUnion_of_mem hs⟩
    · rintro c ⟨K, hK, hc⟩; exact (hch hK).1 c hc
    · rintro a ⟨K, hK, ha⟩ b ⟨K', hK', hb⟩
      rcases hchain.total hK hK' with h | h
      · exact (hch hK').2 a (h ha) b hb
      · exact (hch hK).2 a ha b (h hb)) _ h0
  refine ⟨C, hsub (Or.inl rfl), hsub (Or.inr rfl), fun c hc => (hC.1.1 c hc).1,
    fun c hc => (hC.1.1 c hc).2, hC.1.2, fun z h₁ h₂ h₃ => ?_⟩
  have hz : insert z C ∈ F := by
    refine ⟨?_, ?_⟩
    · rintro c (rfl | hc)
      · exact ⟨h₁, h₂⟩
      · exact hC.1.1 c hc
    · rintro a (rfl | ha) b (rfl | hb)
      · exact Or.inl (P.le_refl (P.le_mem_right h₁))
      · exact (h₃ b hb).symm
      · exact h₃ a ha
      · exact hC.1.2 a ha b hb
  exact hC.2 hz (subset_insert z C) (mem_insert z C)

/-- **A relation whose diamond lies in `N` is a relation of `N`**: the second use of gluing. The cover
is `{N, W ∖ J_W(x, y)}`, and a chain from `x` to `y` stays in `J_W(x, y)`. -/
theorem le_of_diamond_subset (hA : P.AbsolutelyMinimalOn W) {x y : M} {N : Opens M}
    (hcl : IsClosed (P.diamond W x y)) (hNW : N ≤ W) (hxy : P.le W x y)
    (hN : P.diamond W x y ⊆ N) : P.le N x y := by
  let O' : Opens M := ⟨(P.diamond W x y)ᶜ, hcl.isOpen_compl⟩
  have hS : ∀ z ∈ W, ∃ O ∈ ({N, O'} : Set (Opens M)), z ∈ O := by
    intro z _
    by_cases hz : z ∈ P.diamond W x y
    · exact ⟨N, Or.inl rfl, hN hz⟩
    · exact ⟨O', Or.inr rfl, hz⟩
  have hx : x ∈ P.diamond W x y := mem_diamond.2 ⟨P.le_refl (P.le_mem_left hxy), hxy⟩
  have step : ∀ u v, P.le W x u → P.le W v y →
      (∃ O ∈ ({N, O'} : Set (Opens M)), P.le (W ⊓ O) u v) → P.le W u v ∧ P.le N u v := by
    rintro u v hxu hvy ⟨O, rfl | rfl, huv⟩
    · exact ⟨P.le_mono inf_le_left huv, P.le_mono inf_le_right huv⟩
    · exact absurd (mem_diamond.2 ⟨hxu, P.le_trans (P.le_mono inf_le_left huv) hvy⟩)
        (P.le_mem_left huv).2
  have key : ∀ v, TransGen (fun a b => ∃ O ∈ ({N, O'} : Set (Opens M)), P.le (W ⊓ O) a b) x v →
      P.le W v y → P.le W x v ∧ P.le N x v := by
    intro v hv
    induction hv with
    | single h => exact fun hy => step _ _ (mem_diamond.1 hx).1 hy h
    | tail _ h ih =>
      intro hy
      obtain ⟨O, hO, h'⟩ := h
      have ih' := ih (P.le_trans (P.le_mono inf_le_left h') hy)
      have := step _ _ ih'.1 hy ⟨O, hO, h'⟩
      exact ⟨P.le_trans ih'.1 this.1, P.le_trans ih'.2 this.2⟩
  exact (key y ((hA _ hS W le_rfl x y).1 hxy) (P.le_refl (P.le_mem_right hxy))).2

namespace SaturatedChain

variable [T2Space M] (h : P.SaturatedChain W p q C) (hG : P.GloballyHyperbolicOn W)
include h hG

/-- **A saturated chain is closed.** -/
theorem isClosed : IsClosed C := by
  refine closure_subset_iff_isClosed.1 fun z hz => ?_
  have hzpq : z ∈ P.diamond W p q := closure_minimal
    (fun c hc => mem_diamond.2 ⟨h.le_left c hc, h.le_right c hc⟩) (hG.2 p q).isClosed hz
  refine h.saturated z (mem_diamond.1 hzpq).1 (mem_diamond.1 hzpq).2 fun c hc => ?_
  have hsub : C ⊆ P.diamond W p c ∪ P.diamond W c q := fun d hd =>
    (h.total d hd c hc).imp (fun h' => mem_diamond.2 ⟨h.le_left d hd, h'⟩)
      fun h' => mem_diamond.2 ⟨h', h.le_right d hd⟩
  rcases closure_minimal hsub ((hG.2 p c).isClosed.union (hG.2 c q).isClosed) hz with h' | h'
  · exact Or.inr (mem_diamond.1 h').2
  · exact Or.inl (mem_diamond.1 h').1

omit hG in
/-- **A saturated chain is dense**: the first use of gluing. -/
theorem exists_between (hA : P.AbsolutelyMinimalOn W) {a b : M} (ha : a ∈ C) (hb : b ∈ C)
    (hab : P.le W a b) (hne : a ≠ b) :
    ∃ z ∈ C, P.le W a z ∧ P.le W z b ∧ z ≠ a ∧ z ≠ b := by
  by_contra hno
  push Not at hno
  -- the diamond is `{a, b}`
  have hdiam : ∀ z, P.le W a z → P.le W z b → z = a ∨ z = b := by
    intro z hz₁ hz₂
    have hzC : z ∈ C := by
      refine h.saturated z (P.le_trans (h.le_left a ha) hz₁) (P.le_trans hz₂ (h.le_right b hb))
        fun c hc => ?_
      by_cases hca : P.le W c a
      · exact Or.inl (P.le_trans hca hz₁)
      · by_cases hbc : P.le W b c
        · exact Or.inr (P.le_trans hz₂ hbc)
        · have h₁ := (h.total c hc a ha).resolve_left hca
          have h₂ := (h.total c hc b hb).resolve_right hbc
          have hca' : c ≠ a := fun e => hca (e.symm ▸ P.le_refl (P.le_mem_left hab))
          exact absurd (hno c hc h₁ h₂ hca')
            fun e => hbc (by rw [e]; exact P.le_refl (P.le_mem_right hab))
    by_cases hza : z = a
    · exact Or.inl hza
    · exact Or.inr (hno z hzC hz₁ hz₂ hza)
  let S : Set (Opens M) :=
    {⟨{a}ᶜ, isClosed_singleton.isOpen_compl⟩, ⟨{b}ᶜ, isClosed_singleton.isOpen_compl⟩}
  have hS : ∀ z ∈ W, ∃ O ∈ S, z ∈ O := by
    intro z _
    by_cases hz : z = a
    · exact ⟨_, Or.inr rfl, fun e => hne (hz.symm.trans e)⟩
    · exact ⟨_, Or.inl rfl, hz⟩
  have step : ∀ v, P.le W v b → (∃ O ∈ S, P.le (W ⊓ O) a v) → v = a := by
    rintro v hvb ⟨O, rfl | rfl, hv⟩
    · exact absurd rfl (P.le_mem_left hv).2
    · exact (hdiam v (P.le_mono inf_le_left hv) hvb).resolve_right (P.le_mem_right hv).2
  have key : ∀ v, TransGen (fun x y => ∃ O ∈ S, P.le (W ⊓ O) x y) a v → P.le W v b → v = a := by
    intro v hv
    induction hv with
    | single h' => exact fun hvb => step _ hvb h'
    | tail _ h' ih =>
      intro hvb
      obtain ⟨O, hO, h''⟩ := h'
      have := ih (P.le_trans (P.le_mono inf_le_left h'') hvb)
      subst this
      exact step _ hvb ⟨O, hO, h''⟩
  exact hne (key b ((hA S hS W le_rfl a b).1 hab) (P.le_refl (P.le_mem_right hab))).symm

/-- **A saturated chain is complete**: a non-empty subset has a least upper bound in it. -/
theorem exists_isLub {A : Set M} (hAC : A ⊆ C) (hne : A.Nonempty) :
    ∃ s ∈ C, (∀ a ∈ A, P.le W a s) ∧ ∀ b ∈ C, (∀ a ∈ A, P.le W a b) → P.le W s b := by
  let B : Set M := {b | b ∈ C ∧ ∀ a ∈ A, P.le W a b}
  haveI : Nonempty (A × B) :=
    ⟨⟨hne.some, hne.some_mem⟩, ⟨q, h.right, fun a ha => h.le_right a (hAC ha)⟩⟩
  have hdir : Directed (· ⊇ ·) fun i : A × B => P.diamond W i.1 i.2 := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    obtain ⟨a₀, ha₀, h₁, h₂⟩ : ∃ a₀ ∈ A, P.le W a a₀ ∧ P.le W a' a₀ := by
      rcases h.total a (hAC ha) a' (hAC ha') with h' | h'
      · exact ⟨a', ha', h', P.le_refl (P.le_mem_right h')⟩
      · exact ⟨a, ha, P.le_refl (P.le_mem_right h'), h'⟩
    obtain ⟨b₀, hb₀, h₃, h₄⟩ : ∃ b₀ ∈ B, P.le W b₀ b ∧ P.le W b₀ b' := by
      rcases h.total b hb.1 b' hb'.1 with h' | h'
      · exact ⟨b, hb, P.le_refl (P.le_mem_left h'), h'⟩
      · exact ⟨b', hb', h', P.le_refl (P.le_mem_left h')⟩
    refine ⟨⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩, fun z hz => ?_, fun z hz => ?_⟩
    · exact mem_diamond.2 ⟨P.le_trans h₁ (mem_diamond.1 hz).1, P.le_trans (mem_diamond.1 hz).2 h₃⟩
    · exact mem_diamond.2 ⟨P.le_trans h₂ (mem_diamond.1 hz).1, P.le_trans (mem_diamond.1 hz).2 h₄⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir
    (fun i => ⟨i.1, mem_diamond.2 ⟨P.le_refl (P.le_mem_left (h.le_right _ (hAC i.1.2))),
      i.2.2.2 _ i.1.2⟩⟩) (fun i => hG.2 _ _) fun i => (hG.2 _ _).isClosed
  rw [mem_iInter] at hz
  have hlow : ∀ a ∈ A, P.le W a z := fun a ha =>
    (mem_diamond.1 (hz ⟨⟨a, ha⟩, ⟨q, h.right, fun a ha => h.le_right a (hAC ha)⟩⟩)).1
  have hupp : ∀ b ∈ C, (∀ a ∈ A, P.le W a b) → P.le W z b := fun b hb hb' =>
    (mem_diamond.1 (hz ⟨⟨hne.some, hne.some_mem⟩, ⟨b, hb, hb'⟩⟩)).2
  refine ⟨z, h.saturated z (P.le_trans (h.le_left _ (hAC hne.some_mem)) (hlow _ hne.some_mem))
    (hupp q h.right fun a ha => h.le_right a (hAC ha)) fun c hc => ?_, hlow, hupp⟩
  by_cases hc' : ∀ a ∈ A, P.le W a c
  · exact Or.inr (hupp c hc hc')
  · push Not at hc'
    obtain ⟨a, ha, hac⟩ := hc'
    exact Or.inl (P.le_trans ((h.total a (hAC ha) c hc).resolve_left hac) (hlow a ha))

/-- **A point of the chain is below each point above what precedes it.** -/
theorem le_of_forall_lt (hA : P.AbsolutelyMinimalOn W) {z w : M} (hz : z ∈ C)
    (hpw : P.le W p w) (hw : ∀ a ∈ C, P.le W a z → a ≠ z → P.le W a w) : P.le W z w := by
  by_cases hzp : z = p
  · rw [hzp]; exact hpw
  let A : Set M := {a | a ∈ C ∧ P.le W a z ∧ a ≠ z}
  have hAC : A ⊆ C := fun a ha => ha.1
  have hpA : p ∈ A := ⟨h.left, h.le_left z hz, Ne.symm hzp⟩
  -- `z` is the least upper bound of `A` in `C`
  have hlub : ∀ b ∈ C, (∀ a ∈ A, P.le W a b) → P.le W z b := by
    obtain ⟨s, hs, hsA, hsup⟩ := h.exists_isLub hG hAC ⟨p, hpA⟩
    have hsz : P.le W s z := hsup z hz fun a ha => ha.2.1
    have hse : s = z := by
      by_contra hne
      obtain ⟨t, ht, h₁, h₂, h₃, h₄⟩ := h.exists_between hA hs hz hsz hne
      exact h₃ (hG.1 (hsA t ⟨ht, h₂, h₄⟩) h₁)
    exact hse ▸ hsup
  -- `z` is in the closure of `A`
  have hzA : z ∈ closure A := by
    haveI : Nonempty A := ⟨⟨p, hpA⟩⟩
    have hdir : Directed (· ⊇ ·) fun a : A => closure A ∩ P.diamond W a z := by
      rintro ⟨a, ha⟩ ⟨a', ha'⟩
      have hsub : ∀ {x y : M}, P.le W x y →
          closure A ∩ P.diamond W y z ⊆ closure A ∩ P.diamond W x z := fun hxy v hv =>
        ⟨hv.1, mem_diamond.2 ⟨P.le_trans hxy (mem_diamond.1 hv.2).1, (mem_diamond.1 hv.2).2⟩⟩
      rcases h.total a (hAC ha) a' (hAC ha') with h' | h'
      · exact ⟨⟨a', ha'⟩, hsub h', Subset.rfl⟩
      · exact ⟨⟨a, ha⟩, Subset.rfl, hsub h'⟩
    obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir
      (fun a => ⟨a, subset_closure a.2,
        mem_diamond.2 ⟨P.le_refl (P.le_mem_left a.2.2.1), a.2.2.1⟩⟩)
      (fun a => (hG.2 _ _).inter_left isClosed_closure)
      fun a => isClosed_closure.inter (hG.2 _ _).isClosed
    rw [mem_iInter] at hv
    have hvC : v ∈ C := closure_minimal hAC (h.isClosed hG) (hv ⟨p, hpA⟩).1
    have hzv : P.le W z v := hlub v hvC fun a ha => (mem_diamond.1 (hv ⟨a, ha⟩).2).1
    have hvz : P.le W v z := (mem_diamond.1 (hv ⟨p, hpA⟩).2).2
    exact hG.1 hzv hvz ▸ (hv ⟨p, hpA⟩).1
  exact (mem_diamond.1 (closure_minimal (fun a ha =>
    mem_diamond.2 ⟨h.le_left a ha.1, hw a ha.1 ha.2.1 ha.2.2⟩) (hG.2 p w).isClosed hzA)).2

/-- **The diamonds of the chain shrink to its points**: around `z ∈ C`, in an open `N`, some diamond
`J_W(a, b)` with `a, b ∈ C`, `a < z` or `a = z = p`, and `z < b` or `b = z = q`. -/
theorem exists_diamond_subset (hA : P.AbsolutelyMinimalOn W) {z : M} (hz : z ∈ C) {N : Opens M}
    (hzN : z ∈ N) : ∃ a ∈ C, ∃ b ∈ C, P.le W a z ∧ P.le W z b ∧ (a ≠ z ∨ z = p) ∧
      (b ≠ z ∨ z = q) ∧ P.diamond W a b ⊆ N := by
  let A : Set M := {a | a ∈ C ∧ P.le W a z ∧ (a ≠ z ∨ z = p)}
  let B : Set M := {b | b ∈ C ∧ P.le W z b ∧ (b ≠ z ∨ z = q)}
  have hpA : p ∈ A := ⟨h.left, h.le_left z hz, by
    by_cases e : z = p
    · exact Or.inr e
    · exact Or.inl (Ne.symm e)⟩
  have hqB : q ∈ B := ⟨h.right, h.le_right z hz, by
    by_cases e : z = q
    · exact Or.inr e
    · exact Or.inl (Ne.symm e)⟩
  haveI : Nonempty (A × B) := ⟨⟨p, hpA⟩, ⟨q, hqB⟩⟩
  have hdir : Directed (· ⊇ ·) fun i : A × B => P.diamond W i.1 i.2 := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
    obtain ⟨a₀, ha₀, h₁, h₂⟩ : ∃ a₀ ∈ A, P.le W a a₀ ∧ P.le W a' a₀ := by
      rcases h.total a ha.1 a' ha'.1 with h' | h'
      · exact ⟨a', ha', h', P.le_refl (P.le_mem_right h')⟩
      · exact ⟨a, ha, P.le_refl (P.le_mem_right h'), h'⟩
    obtain ⟨b₀, hb₀, h₃, h₄⟩ : ∃ b₀ ∈ B, P.le W b₀ b ∧ P.le W b₀ b' := by
      rcases h.total b hb.1 b' hb'.1 with h' | h'
      · exact ⟨b, hb, P.le_refl (P.le_mem_left h'), h'⟩
      · exact ⟨b', hb', h', P.le_refl (P.le_mem_left h')⟩
    refine ⟨⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩, fun v hv => ?_, fun v hv => ?_⟩
    · exact mem_diamond.2 ⟨P.le_trans h₁ (mem_diamond.1 hv).1, P.le_trans (mem_diamond.1 hv).2 h₃⟩
    · exact mem_diamond.2 ⟨P.le_trans h₂ (mem_diamond.1 hv).1, P.le_trans (mem_diamond.1 hv).2 h₄⟩
  have hempty : P.diamond W p q ∩ (N : Set M)ᶜ ∩ ⋂ i : A × B, P.diamond W i.1 i.2 = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => hw.1.2 ?_
    have hw' := mem_iInter.1 hw.2
    have hwpq := mem_diamond.1 hw.1.1
    have h₁ : P.le W z w := h.le_of_forall_lt hG hA hz hwpq.1 fun a ha haz hne =>
      (mem_diamond.1 (hw' ⟨⟨a, ha, haz, Or.inl hne⟩, ⟨q, hqB⟩⟩)).1
    have h₂ : P.le W w z := h.dual.le_of_forall_lt
      ⟨fun x y hxy hyx => hG.1 hyx hxy, fun a b => by
        have : P.dual.diamond W a b = P.diamond W b a := inter_comm _ _
        rw [this]; exact hG.2 b a⟩
      (Precausality.dual_absolutelyMinimalOn.2 hA) hz hwpq.2 fun b hb hbz hne =>
      (mem_diamond.1 (hw' ⟨⟨p, hpA⟩, ⟨b, hb, hbz, Or.inl hne⟩⟩)).2
    exact hG.1 h₁ h₂ ▸ hzN
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩ := ((hG.2 p q).inter_right
    N.isOpen.isClosed_compl).elim_directed_family_closed _ (fun i => (hG.2 _ _).isClosed) hempty hdir
  refine ⟨a, ha.1, b, hb.1, ha.2.1, hb.2.1, ha.2.2, hb.2.2, fun v hv => ?_⟩
  by_contra hvN
  have hv' := mem_diamond.1 hv
  exact (eq_empty_iff_forall_notMem.1 hab) v ⟨⟨mem_diamond.2 ⟨P.le_trans (h.le_left a ha.1) hv'.1,
    P.le_trans hv'.2 (h.le_right b hb.1)⟩, hvN⟩, hv⟩

/-- **A strictly increasing height on the chain**, from second countability: `T` vanishes at `p`, is
at most `1`, and is strictly increasing on `C`. -/
theorem exists_height [SecondCountableTopology M] (hA : P.AbsolutelyMinimalOn W) :
    ∃ T : M → ℝ, T p = 0 ∧ (∀ c ∈ C, T c ≤ 1) ∧
      ∀ a ∈ C, ∀ b ∈ C, P.le W a b → a ≠ b → T a < T b := by
  classical
  haveI : Nonempty C := ⟨⟨p, h.left⟩⟩
  let d : ℕ → C := denseSeq C
  let f : M → ℕ → ℝ := fun c n => if P.le W c (d n) then 0 else (1 / 2 : ℝ) ^ (n + 1)
  have hgeo : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hgeo1 : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hf0 : ∀ c n, 0 ≤ f c n := fun c n => by
    simp only [f]; split_ifs <;> positivity
  have hf1 : ∀ c n, f c n ≤ (1 / 2 : ℝ) ^ (n + 1) := fun c n => by
    simp only [f]; split_ifs
    · positivity
    · exact le_rfl
  have hsum : ∀ c, Summable (f c) := fun c => Summable.of_nonneg_of_le (hf0 c) (hf1 c) hgeo
  refine ⟨fun c => ∑' n, f c n, ?_, fun c _ => ?_, fun a ha b hb hab hne => ?_⟩
  · have : f p = fun _ => 0 := funext fun n => if_pos (h.le_left _ (d n).2)
    show ∑' n, f p n = 0
    rw [this, tsum_zero]
  · exact hgeo1 ▸ (hsum c).tsum_le_tsum (hf1 c) hgeo
  · -- a term of the dense sequence strictly between `a` and `b`
    obtain ⟨z, hz, h₁, h₂, h₃, h₄⟩ := h.exists_between hA ha hb hab hne
    let O : Set C := {c | (c : M) ∉ P.diamond W p a ∧ (c : M) ∉ P.diamond W b q}
    have hO : IsOpen O :=
      ((hG.2 p a).isClosed.isOpen_compl.preimage continuous_subtype_val).inter
        ((hG.2 b q).isClosed.isOpen_compl.preimage continuous_subtype_val)
    have hzO : (⟨z, hz⟩ : C) ∈ O :=
      ⟨fun h' => h₃ (hG.1 (mem_diamond.1 h').2 h₁), fun h' => h₄ (hG.1 h₂ (mem_diamond.1 h').1)⟩
    obtain ⟨n, hn⟩ := (denseRange_denseSeq C).exists_mem_open hO ⟨_, hzO⟩
    have hdn : (d n : M) ∈ C := (d n).2
    have hna : ¬ P.le W (d n) a := fun h' => hn.1 (mem_diamond.2 ⟨h.le_left _ hdn, h'⟩)
    have hnb : ¬ P.le W b (d n) := fun h' => hn.2 (mem_diamond.2 ⟨h', h.le_right _ hdn⟩)
    refine (hsum a).tsum_lt_tsum (i := n) (fun m => ?_) ?_ (hsum b)
    · simp only [f]
      split_ifs with h₅ h₆ h₆
      · exact le_rfl
      · positivity
      · exact absurd (P.le_trans hab h₆) h₅
      · exact le_rfl
    · simp only [f]
      rw [if_pos ((h.total _ hdn a ha).resolve_left hna), if_neg hnb]
      positivity

/-- **A saturated chain is the image of a causal curve.** -/
theorem exists_causalCurveOn [SecondCountableTopology M] (hA : P.AbsolutelyMinimalOn W) :
    ∃ γ : ℝ → M, P.CausalCurveOn W γ 0 1 ∧ γ 0 = p ∧ γ 1 = q ∧ (∀ s, γ s ∈ C) ∧
      C ⊆ γ '' Icc 0 1 := by
  obtain ⟨T, hT0, hT1, hT⟩ := h.exists_height hG hA
  have hTnn : ∀ c ∈ C, 0 ≤ T c := fun c hc => by
    by_cases e : p = c
    · rw [← e, hT0]
    · rw [← hT0]; exact (hT p h.left c hc (h.le_left c hc) e).le
  -- `T` reflects the order
  have hTle : ∀ a ∈ C, ∀ b ∈ C, T a ≤ T b → P.le W a b := fun a ha b hb hab => by
    rcases h.total a ha b hb with h' | h'
    · exact h'
    · by_cases e : b = a
      · exact e ▸ P.le_refl (P.le_mem_left h')
      · exact absurd (hT b hb a ha h' e) (not_lt.2 hab)
  have hsup : ∀ s : ℝ, ∃ x ∈ C, (∀ a ∈ {c | c ∈ C ∧ T c ≤ max s 0}, P.le W a x) ∧
      ∀ b ∈ C, (∀ a ∈ {c | c ∈ C ∧ T c ≤ max s 0}, P.le W a b) → P.le W x b := fun s =>
    h.exists_isLub hG (fun _ hc => hc.1) ⟨p, h.left, by rw [hT0]; exact le_max_right _ _⟩
  choose γ hγC hγub hγle using hsup
  have hγT : ∀ c ∈ C, γ (T c) = c := fun c hc => by
    have hm : max (T c) 0 = T c := max_eq_left (hTnn c hc)
    exact hG.1 (hγle _ c hc fun a ha => hTle a ha.1 c hc (hm ▸ ha.2)) (hγub _ c ⟨hc, hm.ge⟩)
  have hγmono : ∀ {s s' : ℝ}, s ≤ s' → P.le W (γ s) (γ s') := fun {s s'} hss =>
    hγle s _ (hγC s') fun a ha => hγub s' a ⟨ha.1, ha.2.trans (max_le_max_right 0 hss)⟩
  have hγ0 : γ 0 = p := by rw [← hT0]; exact hγT p h.left
  have hγ1 : γ 1 = q := hG.1 (h.le_right _ (hγC 1))
    (hγub 1 q ⟨h.right, (hT1 q h.right).trans (le_max_left _ _)⟩)
  refine ⟨γ, ⟨fun t _ => P.le_mem_left (h.le_right _ (hγC t)), fun t _ N hNW htN => ?_⟩, hγ0, hγ1,
    hγC, fun c hc => ⟨T c, ⟨hTnn c hc, hT1 c hc⟩, hγT c hc⟩⟩
  obtain ⟨a, ha, b, hb, haz, hzb, ha', hb', hsub⟩ := h.exists_diamond_subset hG hA (hγC t) htN
  obtain ⟨l, hl, hla⟩ : ∃ l < t, ∀ s, l < s → P.le W a (γ s) := by
    rcases ha' with ha' | ha'
    · refine ⟨T a, lt_of_not_ge fun hta => ha' (hG.1 haz ?_), fun s hs => ?_⟩
      · have := hγmono hta; rwa [hγT a ha] at this
      · have := hγmono hs.le; rwa [hγT a ha] at this
    · have : a = p := hG.1 (ha' ▸ haz) (h.le_left a ha)
      exact ⟨t - 1, by linarith, fun s _ => this ▸ h.le_left _ (hγC s)⟩
  obtain ⟨u, hu, hub⟩ : ∃ u > t, ∀ s, s < u → P.le W (γ s) b := by
    rcases hb' with hb' | hb'
    · refine ⟨T b, lt_of_not_ge fun hta => hb' (hG.1 ?_ hzb), fun s hs => ?_⟩
      · have := hγmono hta; rwa [hγT b hb] at this
      · have := hγmono hs.le; rwa [hγT b hb] at this
    · have : b = q := hG.1 (h.le_right b hb) (hb' ▸ hzb)
      exact ⟨t + 1, by linarith, fun s _ => this ▸ h.le_right _ (hγC s)⟩
  refine ⟨l, u, hl, hu, fun s _ s' _ h1 h2 h3 => ?_⟩
  refine le_of_diamond_subset hA (hG.2 _ _).isClosed hNW (hγmono h2.le) fun v hv => hsub ?_
  exact mem_diamond.2 ⟨P.le_trans (hla s h1) (mem_diamond.1 hv).1,
    P.le_trans (mem_diamond.1 hv).2 (hub s' h3)⟩

end SaturatedChain

/-- **Global hyperbolicity and gluing give causal curves.** In a Hausdorff second countable space, if
the open set `W` is globally hyperbolic and absolutely minimal, then `p ≤_W q` implies that a future
causal curve of `W` over `[0, 1]` goes from `p` to `q`. -/
theorem GloballyHyperbolicOn.exists_causalCurveOn [T2Space M] [SecondCountableTopology M]
    (hG : P.GloballyHyperbolicOn W) (hA : P.AbsolutelyMinimalOn W) (hpq : P.le W p q) :
    ∃ γ : ℝ → M, P.CausalCurveOn W γ 0 1 ∧ γ 0 = p ∧ γ 1 = q := by
  obtain ⟨C, hC⟩ := exists_saturatedChain hpq
  obtain ⟨γ, h₁, h₂, h₃, -⟩ := hC.exists_causalCurveOn hG hA
  exact ⟨γ, h₁, h₂, h₃⟩

/-- The causal half of causal arc-connectedness, on `W` itself. -/
theorem GloballyHyperbolicOn.le_iff_exists_causalCurveOn [T2Space M] [SecondCountableTopology M]
    (hG : P.GloballyHyperbolicOn W) (hA : P.AbsolutelyMinimalOn W) :
    P.le W p q ↔ ∃ γ : ℝ → M, P.CausalCurveOn W γ 0 1 ∧ γ 0 = p ∧ γ 1 = q :=
  ⟨hG.exists_causalCurveOn hA, by
    rintro ⟨γ, hγ, rfl, rfl⟩; exact hγ.le_of_le le_rfl zero_le_one le_rfl⟩

/-- **With strong causality, on every open set**: in a Hausdorff second countable space, if `M` is
globally hyperbolic and strongly causal and `P` glues, then `p ≤_U q` implies that a future causal
curve of `U` goes from `p` to `q`, for every open `U`. This is the causal half of causal
arc-connectedness. A chain of `U` has steps in open subsets of causally convex sets, and the curve of
a step stays in its convex set. -/
theorem GloballyHyperbolic.exists_causalCurveOn_of_stronglyCausal [T2Space M]
    [SecondCountableTopology M] (hG : P.GloballyHyperbolic) (hSC : P.StronglyCausal) (hA : P.Glues)
    {U : Opens M} (hpq : P.le U p q) :
    ∃ γ : ℝ → M, P.CausalCurveOn U γ 0 1 ∧ γ 0 = p ∧ γ 1 = q := by
  let S : Set (Opens M) := {O | ∃ V : Set M, (O : Set M) ⊆ V ∧ V ⊆ U ∧ P.CausallyConvexIn V ⊤}
  have hS : ∀ x ∈ U, ∃ O ∈ S, x ∈ O := fun x hx => by
    obtain ⟨V, hV, hVU, hconv⟩ := hSC x U (U.isOpen.mem_nhds hx)
    exact ⟨⟨interior V, isOpen_interior⟩, ⟨V, interior_subset, hVU, hconv⟩,
      mem_interior_iff_mem_nhds.2 hV⟩
  have step : ∀ a b, (∃ O ∈ S, P.le (U ⊓ O) a b) →
      ∃ γ : ℝ → M, P.CausalCurveOn U γ 0 1 ∧ γ 0 = a ∧ γ 1 = b := by
    rintro a b ⟨O, ⟨V, hOV, hVU, hconv⟩, hab⟩
    obtain ⟨γ, hγ, h0, h1⟩ := GloballyHyperbolicOn.exists_causalCurveOn (W := ⊤) hG (hA ⊤)
      (P.le_mono le_top hab)
    refine ⟨γ, CurveOn.restrict hγ le_rfl le_rfl le_top fun t ht => hVU ?_, h0, h1⟩
    refine hconv.2 a (hOV (P.le_mem_left hab).2) b (hOV (P.le_mem_right hab).2) (mem_diamond.2 ?_)
    rw [← h0, ← h1]
    exact ⟨hγ.le_of_le le_rfl ht.1 ht.2, hγ.le_of_le ht.1 ht.2 le_rfl⟩
  have hc := (hA U S hS U le_rfl p q).1 hpq
  clear hpq
  induction hc with
  | single h => exact step _ _ h
  | tail _ h ih =>
    obtain ⟨γ, hγ, h0, h1⟩ := ih
    obtain ⟨γ', hγ', h0', h1'⟩ := step _ _ h
    obtain ⟨γ'', hγ'', h0'', h1''⟩ :=
      CurveOn.exists_concat P.isRelFamily_le hγ hγ' (h1.trans h0'.symm)
    exact ⟨γ'', hγ'', h0''.trans h0, h1''.trans h1'⟩

end Precausality

/-- **In a Hausdorff second countable space, a globally hyperbolic causality that glues realises each
`p ≤_M q` by a future causal curve.** -/
theorem Causality.GloballyHyperbolic.exists_causalCurveOn [T2Space M] [SecondCountableTopology M]
    {C : Causality M} (hG : C.GloballyHyperbolic) (hA : C.AbsolutelyMinimal) {p q : M}
    (hpq : C.le ⊤ p q) : ∃ γ : ℝ → M, C.CausalCurveOn ⊤ γ 0 1 ∧ γ 0 = p ∧ γ 1 = q :=
  Precausality.GloballyHyperbolicOn.exists_causalCurveOn (P := C.toPrecausality) hG
    (Precausality.absolutelyMinimal_iff.1 hA) hpq

end Causal
