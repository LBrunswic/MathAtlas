import Causal.Morphism
import Causal.GluingCausality

/-!
# A causality of the space `W`, read on the open subsets of `W ⊆ M`

`LocalCausality.toSubtype` reads a causality given on the open subsets of `W` as one of the space `W`
(`ex:open_subset`, not marked). `LocalCausality.ofOpens` is the other direction, and
`LocalCausality.ofOpens_toSubtype` says that nothing is lost. A model that lives on an open subset, such
as a Lorentzian metric given on `U ⊆ ℝ^{d+1}`, so enters the theorems about a causality of `M` read
on `U`, through `LocalCausality.extend`.

It is built on `LocalPrecausality.ofOpens`, which glues exactly when the space `W` does
(`LocalPrecausality.ofOpens_glues_iff`).

ETT programme, layer 1; proposed by the audit of T-lor-open-fields.

## SCOPE (disclosed)

* The other round trip, `ofOpens L.toSubtype = L`, is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace

universe u

namespace LocalPrecausality

variable {M : Type u} [TopologicalSpace M] {W : Opens M}

/-- The precausality `Q` of the space `W`, as a precausality on the open subsets of `W ⊆ M`. -/
def ofOpens (Q : Precausality W) : LocalPrecausality W where
  le U x y := ∃ (hx : x ∈ W) (hy : y ∈ W),
    Q.le (preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) ⟨x, hx⟩ ⟨y, hy⟩
  lt U x y := ∃ (hx : x ∈ W) (hy : y ∈ W),
    Q.lt (preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) ⟨x, hx⟩ ⟨y, hy⟩
  le_mem_left := fun _ ⟨_, _, h⟩ => Q.le_mem_left h
  le_mem_right := fun _ ⟨_, _, h⟩ => Q.le_mem_right h
  lt_mem_left := fun _ ⟨_, _, h⟩ => Q.lt_mem_left h
  lt_mem_right := fun _ ⟨_, _, h⟩ => Q.lt_mem_right h
  le_refl := fun hU hx => ⟨hU hx, hU hx, Q.le_refl hx⟩
  le_trans := fun _ ⟨h1, _, h⟩ ⟨_, h3, h'⟩ => ⟨h1, h3, Q.le_trans h h'⟩
  lt_trans := fun _ ⟨h1, _, h⟩ ⟨_, h3, h'⟩ => ⟨h1, h3, Q.lt_trans h h'⟩
  le_mono := fun _ hV _ _ ⟨h1, h2, h⟩ => ⟨h1, h2, Q.le_mono (fun _ hz => hV hz) h⟩
  lt_mono := fun _ hV _ _ ⟨h1, h2, h⟩ => ⟨h1, h2, Q.lt_mono (fun _ hz => hV hz) h⟩

/-- `ofOpens` is inverse to `toSubtype`: the space `W` gets `Q` back. -/
theorem ofOpens_toSubtype (Q : Precausality W) : (ofOpens Q).toSubtype = Q := by
  have hp : ∀ V : Opens W, preimageOpens (continuous_subtype_val (p := (· ∈ W)))
      (imageOpens V) = V := by
    intro V; ext z; exact val_mem_imageOpens
  ext V x y
  · change (∃ (hx : x.1 ∈ W) (hy : y.1 ∈ W), Q.le _ _ _) ↔ _
    rw [hp]; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.2, y.2, h⟩⟩
  · change (∃ (hx : x.1 ∈ W) (hy : y.1 ∈ W), Q.lt _ _ _) ↔ _
    rw [hp]; exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.2, y.2, h⟩⟩

/-- `ofOpens Q` glues exactly when the space `W` does. -/
theorem ofOpens_glues_iff {Q : Precausality W} : (ofOpens Q).Glues ↔ Q.Glues := by
  rw [← toSubtype_glues_iff, ofOpens_toSubtype]

/-- The gluing of `LocalCausality.ofOpens`. -/
theorem ofOpens_glues {Q : Precausality W} (h : Q.Glues) : (ofOpens Q).Glues :=
  ofOpens_glues_iff.2 h

end LocalPrecausality

namespace LocalCausality

variable {M : Type u} [TopologicalSpace M]

/-- The causality `C` of the space `W`, as a causality on the open subsets of `W ⊆ M`. -/
def ofOpens {W : Opens M} (C : Causality W) : LocalCausality W where
  toLocalPrecausality := LocalPrecausality.ofOpens C.toPrecausality
  le_of_lt := fun _ ⟨h1, h2, h⟩ => ⟨h1, h2, C.le_of_lt h⟩
  isOpen_lt_right U x _ := by
    change IsOpen {y | ∃ (hx : x ∈ W) (hy : y ∈ W),
      C.lt (preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) ⟨x, hx⟩ ⟨y, hy⟩}
    by_cases hx : x ∈ W
    · convert W.isOpen.isOpenMap_subtype_val _ (C.isOpen_lt_right (preimageOpens
        (continuous_subtype_val (p := (· ∈ W))) U) ⟨x, hx⟩) using 1
      ext y; constructor
      · rintro ⟨_, hy, h⟩; exact ⟨⟨y, hy⟩, h, rfl⟩
      · rintro ⟨z, h, rfl⟩; exact ⟨hx, z.2, h⟩
    · convert isOpen_empty using 1
      ext y; exact ⟨fun h => hx h.1, fun h => h.elim⟩
  isOpen_lt_left U x _ := by
    change IsOpen {y | ∃ (hy : y ∈ W) (hx : x ∈ W),
      C.lt (preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) ⟨y, hy⟩ ⟨x, hx⟩}
    by_cases hx : x ∈ W
    · convert W.isOpen.isOpenMap_subtype_val _ (C.isOpen_lt_left (preimageOpens
        (continuous_subtype_val (p := (· ∈ W))) U) ⟨x, hx⟩) using 1
      ext y; constructor
      · rintro ⟨hy, _, h⟩; exact ⟨⟨y, hy⟩, h, rfl⟩
      · rintro ⟨z, h, rfl⟩; exact ⟨z.2, hx, h⟩
    · convert isOpen_empty using 1
      ext y; exact ⟨fun h => hx h.2.1, fun h => h.elim⟩
  glues := LocalPrecausality.ofOpens_glues C.glues

/-- `ofOpens` is inverse to `toSubtype`: the space `W` gets `C` back. -/
theorem ofOpens_toSubtype {W : Opens M} (C : Causality W) : (ofOpens C).toSubtype = C :=
  causality_eq_of_toPrecausality (LocalPrecausality.ofOpens_toSubtype C.toPrecausality)

end LocalCausality

end Causal
