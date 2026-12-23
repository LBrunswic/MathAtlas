import Causal.GluingTools

/-!
# A causality given on an open subset extends to the whole space

`Causal.Generated` carries "each `U_i` is endowed with a causality" by a causality on `M` of which
only the restriction to `U_i` is read. This file is the justification: a precausality, or a
causality, given on the open subsets of `W` alone (`LocalPrecausality W`, `LocalCausality W`) is
the restriction of one given on `M` (`extend`, `extend_le_iff`, `extend_lt_iff`), and absolute
minimality and causal plainness of `W` are read on the restriction. So nothing is lost by
quantifying over causalities on `M`.

No paper label is certified by this file.

**Gluing** (`lean-causal/docs/GLUING-DESIGN.md`, § 4, step 1).
`LocalPrecausality.Glues` is the hereditary gluing of a precausality given on `W`. It is preserved
by `extend` (`LocalPrecausality.extend_glues`), and the restriction of a precausality that glues glues
(`Precausality.restrict_glues`). The two are stated above `LocalCausality`, whose constructors
`LocalCausality.extend` and `Causality.restrict` are built on the precausality ones.

## SCOPE (disclosed)

* The extension adds the diagonal to the causal relation and nothing to the chronological one. It
  is one extension among others; no statement of the library depends on which.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace

universe u

variable {M : Type u} [TopologicalSpace M]

/-- A precausality on the open subset `W`: the axioms of `Precausality`, asked of the open
subsets of `W` only. -/
structure LocalPrecausality (W : Opens M) where
  le : Opens M → M → M → Prop
  lt : Opens M → M → M → Prop
  le_mem_left : ∀ {U : Opens M} {x y : M}, U ≤ W → le U x y → x ∈ U
  le_mem_right : ∀ {U : Opens M} {x y : M}, U ≤ W → le U x y → y ∈ U
  lt_mem_left : ∀ {U : Opens M} {x y : M}, U ≤ W → lt U x y → x ∈ U
  lt_mem_right : ∀ {U : Opens M} {x y : M}, U ≤ W → lt U x y → y ∈ U
  le_refl : ∀ {U : Opens M} {x : M}, U ≤ W → x ∈ U → le U x x
  le_trans : ∀ {U : Opens M} {x y z : M}, U ≤ W → le U x y → le U y z → le U x z
  lt_trans : ∀ {U : Opens M} {x y z : M}, U ≤ W → lt U x y → lt U y z → lt U x z
  le_mono : ∀ {U V : Opens M}, U ≤ W → V ≤ U → ∀ {x y : M}, le V x y → le U x y
  lt_mono : ∀ {U V : Opens M}, U ≤ W → V ≤ U → ∀ {x y : M}, lt V x y → lt U x y

variable {W : Opens M}

namespace LocalPrecausality

variable (L : LocalPrecausality W)

/-- The extension of a precausality on `W` to `M`: the diagonal is added to the causal
relation. -/
def extend : Precausality M where
  le U x y := (x = y ∧ x ∈ U) ∨ L.le (U ⊓ W) x y
  lt U x y := L.lt (U ⊓ W) x y
  le_mem_left := by
    rintro U x y (⟨-, hx⟩ | h)
    · exact hx
    · exact (inf_le_left : U ⊓ W ≤ U) (L.le_mem_left inf_le_right h)
  le_mem_right := by
    rintro U x y (⟨rfl, hx⟩ | h)
    · exact hx
    · exact (inf_le_left : U ⊓ W ≤ U) (L.le_mem_right inf_le_right h)
  lt_mem_left h := (inf_le_left : _ ⊓ W ≤ _) (L.lt_mem_left inf_le_right h)
  lt_mem_right h := (inf_le_left : _ ⊓ W ≤ _) (L.lt_mem_right inf_le_right h)
  le_refl hx := Or.inl ⟨rfl, hx⟩
  le_trans := by
    rintro U x y z (⟨rfl, -⟩ | h₁) h₂
    · exact h₂
    · rcases h₂ with ⟨rfl, -⟩ | h₂
      · exact Or.inr h₁
      · exact Or.inr (L.le_trans inf_le_right h₁ h₂)
  lt_trans h₁ h₂ := L.lt_trans inf_le_right h₁ h₂
  le_mono := by
    rintro U V hVU x y (⟨rfl, hx⟩ | h)
    · exact Or.inl ⟨rfl, hVU hx⟩
    · exact Or.inr (L.le_mono inf_le_right (inf_le_inf_right _ hVU) h)
  lt_mono hVU _ _ h := L.lt_mono inf_le_right (inf_le_inf_right _ hVU) h

variable {L} {U : Opens M} {x y : M}

/-- The extension restricts to the given precausality on the open subsets of `W`. -/
theorem extend_le_iff (hU : U ≤ W) : L.extend.le U x y ↔ L.le U x y := by
  have hUW : U ⊓ W = U := inf_eq_left.2 hU
  constructor
  · rintro (⟨rfl, hx⟩ | h)
    · exact L.le_refl hU hx
    · rwa [hUW] at h
  · intro h
    refine Or.inr ?_
    rwa [hUW]

theorem extend_lt_iff (hU : U ≤ W) : L.extend.lt U x y ↔ L.lt U x y := by
  have hUW : U ⊓ W = U := inf_eq_left.2 hU
  constructor
  · intro h
    have h' : L.lt (U ⊓ W) x y := h
    rwa [hUW] at h'
  · intro h
    show L.lt (U ⊓ W) x y
    rwa [hUW]

end LocalPrecausality

/-! ### Gluing of a precausality given on `W` -/

namespace LocalPrecausality

variable {W : Opens M} (L : LocalPrecausality W)

/-- **Gluing of a precausality given on `W`**, in the hereditary form (DEC-308): its extension to
`M` is absolutely minimal on every open subset of `W`. It reads the relations of the open subsets of
`W` only (`extend_le_iff`, `extend_lt_iff`). -/
def Glues : Prop := ∀ W' : Opens M, W' ≤ W → L.extend.AbsolutelyMinimalOn W'

/-- The extension of a precausality on `W` is hereditarily minimal as soon as it is absolutely
minimal on every open subset of `W`. -/
theorem extend_absolutelyMinimalOn_all
    (hL : ∀ W' : Opens M, W' ≤ W → L.extend.AbsolutelyMinimalOn W') (W' : Opens M) :
    L.extend.AbsolutelyMinimalOn W' := by
  refine Precausality.absolutelyMinimalOn_of_supported (W := W) (fun V x y h => ?_)
    (fun V x y h => (extend_lt_iff (L := L) inf_le_right).2 h) hL W'
  rcases h with ⟨rfl, -⟩ | h
  · exact Or.inl rfl
  · exact Or.inr ((extend_le_iff (L := L) inf_le_right).2 h)

/-- The extension of a precausality absolutely minimal on `W` is absolutely minimal on every open
`W' ⊇ W`. -/
theorem extend_absolutelyMinimalOn_of_le (hL : L.extend.AbsolutelyMinimalOn W) {W' : Opens M}
    (hWW' : W ≤ W') : L.extend.AbsolutelyMinimalOn W' := by
  refine Precausality.absolutelyMinimalOn_of_supported_of_le (W := W) (fun V x y h => ?_)
    (fun V x y h => (extend_lt_iff (L := L) inf_le_right).2 h) hL hWW'
  rcases h with ⟨rfl, -⟩ | h
  · exact Or.inl rfl
  · exact Or.inr ((extend_le_iff (L := L) inf_le_right).2 h)

/-- The extension of a precausality absolutely minimal on `W` is absolutely minimal. -/
theorem extend_absolutelyMinimal (hL : L.extend.AbsolutelyMinimalOn W) :
    L.extend.AbsolutelyMinimal := by
  rw [Precausality.absolutelyMinimal_iff]
  exact L.extend_absolutelyMinimalOn_of_le hL le_top

/-- **The extension glues exactly when the precausality on `W` does.** -/
theorem extend_glues_iff : L.extend.Glues ↔ L.Glues :=
  ⟨fun h W' _ => h W', fun h => L.extend_absolutelyMinimalOn_all h⟩

/-- The gluing of `LocalCausality.extend`. -/
theorem extend_glues (h : L.Glues) : L.extend.Glues := L.extend_glues_iff.2 h

end LocalPrecausality

/-! ### Restriction of a precausality -/

/-- The restriction of a precausality on `M` to an open subset. -/
def Precausality.restrict (P : Precausality M) (W : Opens M) : LocalPrecausality W where
  le := P.le
  lt := P.lt
  le_mem_left _ h := P.le_mem_left h
  le_mem_right _ h := P.le_mem_right h
  lt_mem_left _ h := P.lt_mem_left h
  lt_mem_right _ h := P.lt_mem_right h
  le_refl _ hx := P.le_refl hx
  le_trans _ h₁ h₂ := P.le_trans h₁ h₂
  lt_trans _ h₁ h₂ := P.lt_trans h₁ h₂
  le_mono _ hVU _ _ h := P.le_mono hVU h
  lt_mono _ hVU _ _ h := P.lt_mono hVU h

namespace Precausality

variable (P : Precausality M) {W W' : Opens M}

/-- On the open subsets of `W`, the restriction to `W`, extended by the diagonal, is absolutely
minimal exactly when `P` is. -/
theorem restrict_extend_absolutelyMinimalOn_iff (hW' : W' ≤ W) :
    (P.restrict W).extend.AbsolutelyMinimalOn W' ↔ P.AbsolutelyMinimalOn W' :=
  absolutelyMinimalOn_congr fun _ hV _ _ =>
    ⟨LocalPrecausality.extend_le_iff (hV.trans hW'), LocalPrecausality.extend_lt_iff (hV.trans hW')⟩

variable {P}

/-- **The restriction of a precausality that glues glues**: the gluing of `Causality.restrict`. -/
theorem restrict_glues (h : P.Glues) (W : Opens M) : (P.restrict W).Glues :=
  fun W' hW' => (P.restrict_extend_absolutelyMinimalOn_iff hW').2 (h W')

end Precausality

/-! ### Causalities on `W` -/

/-- A causality on the open subset `W`. -/
structure LocalCausality (W : Opens M) extends LocalPrecausality W where
  le_of_lt : ∀ {U : Opens M} {x y : M}, U ≤ W → lt U x y → le U x y
  isOpen_lt_right : ∀ (U : Opens M) (x : M), U ≤ W → IsOpen {y | lt U x y}
  isOpen_lt_left : ∀ (U : Opens M) (x : M), U ≤ W → IsOpen {y | lt U y x}
  /-- The gluing clause on the open subsets of `W` (DEC-167, DEC-308). -/
  glues : toLocalPrecausality.Glues

namespace LocalCausality

variable (L : LocalCausality W)

/-- The extension of a causality on `W` to `M`. -/
def extend : Causality M where
  toPrecausality := L.toLocalPrecausality.extend
  le_of_lt h := Or.inr (L.le_of_lt inf_le_right h)
  isOpen_lt_right U x := L.isOpen_lt_right (U ⊓ W) x inf_le_right
  isOpen_lt_left U x := L.isOpen_lt_left (U ⊓ W) x inf_le_right
  glues := L.toLocalPrecausality.extend_glues L.glues

variable {L} {U : Opens M} {x y : M}

theorem extend_le_iff (hU : U ≤ W) : L.extend.le U x y ↔ L.le U x y :=
  LocalPrecausality.extend_le_iff hU

theorem extend_lt_iff (hU : U ≤ W) : L.extend.lt U x y ↔ L.lt U x y :=
  LocalPrecausality.extend_lt_iff hU

end LocalCausality

/-- The restriction of a causality on `M` to an open subset. -/
def Causality.restrict (C : Causality M) (W : Opens M) : LocalCausality W where
  toLocalPrecausality := C.toPrecausality.restrict W
  le_of_lt _ h := C.le_of_lt h
  isOpen_lt_right U x _ := C.isOpen_lt_right U x
  isOpen_lt_left U x _ := C.isOpen_lt_left U x
  glues := Precausality.restrict_glues C.glues W

theorem Causality.restrict_toLocalPrecausality (C : Causality M) (W : Opens M) :
    (C.restrict W).toLocalPrecausality = C.toPrecausality.restrict W := rfl

/-- Every causality on the open subset `W` is the restriction of a causality on `M`: the
relations of the extension and the given ones agree on every open subset of `W`. -/
theorem LocalCausality.exists_extension (L : LocalCausality W) :
    ∃ C : Causality M, ∀ U : Opens M, U ≤ W → ∀ x y : M,
      (C.le U x y ↔ L.le U x y) ∧ (C.lt U x y ↔ L.lt U x y) :=
  ⟨L.extend, fun _ hU _ _ => ⟨extend_le_iff hU, extend_lt_iff hU⟩⟩

end Causal
