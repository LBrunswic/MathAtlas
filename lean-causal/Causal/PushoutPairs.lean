import Causal.Pushout

/-!
# Two gluings along the same pairs

Programme target `T-loc-singular-cbg-rows` (layer 1: no model, no causality). No label of ETT is certified; cited: `defi:ppcm` — `ETT.tex:1987`.

> where $p\sim q$ if there is $x\in \pgcd$ whose images in $M_1$ and $M_2$ are $p$ and $q$, in either order. (`ETT.tex:1990–1991`)

* **`exists_gluing_homeomorph`**: the glued space depends only on the pairs `(k₁ w, k₂ w)`: if `W → W'` is onto and commutes with the maps, the gluings of `A` and `B` along `W` and along `W'` are homeomorphic, over `A` and `B`. So `M₁ ∨ M₂` may be glued along
  any maximal common sub-extension.

## SCOPE (disclosed)

* The four spaces are in one universe. `W → W'` is not asked to be continuous.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Function

universe u

/-- Two gluings of the same spaces along the same pairs are homeomorphic, over the two spaces. -/
theorem exists_gluing_homeomorph {W W' A B : Type u} [TopologicalSpace W] [TopologicalSpace W'] [TopologicalSpace A] [TopologicalSpace B] {k₁ : W → A} {k₂ : W → B}
    {l₁ : W' → A} {l₂ : W' → B} (r : W → W') (hr : Surjective r) (h₁ : l₁ ∘ r = k₁) (h₂ : l₂ ∘ r = k₂) :
    ∃ e : Gluing k₁ k₂ ≃ₜ Gluing l₁ l₂, e ∘ Gluing.ι₁ k₁ k₂ = Gluing.ι₁ l₁ l₂ ∧ e ∘ Gluing.ι₂ k₁ k₂ = Gluing.ι₂ l₁ l₂ := by
  subst h₁ h₂
  have key : ∀ a b, GlueRel (l₁ ∘ r) (l₂ ∘ r) a b ↔ GlueRel l₁ l₂ a b := fun a b ↦ by
    constructor
    · rintro ⟨w, hw⟩; exact ⟨r w, hw⟩
    · rintro ⟨w, hw⟩; obtain ⟨v, rfl⟩ := hr w; exact ⟨v, hw⟩
  let e : Gluing (l₁ ∘ r) (l₂ ∘ r) ≃ₜ Gluing l₁ l₂ :=
    { toFun := Quot.map id fun a b h ↦ (key a b).1 h
      invFun := Quot.map id fun a b h ↦ (key a b).2 h
      left_inv := by rintro ⟨a⟩; rfl
      right_inv := by rintro ⟨a⟩; rfl
      continuous_toFun := continuous_quot_lift _ continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_quot_mk }
  exact ⟨e, rfl, rfl⟩

end Causal
