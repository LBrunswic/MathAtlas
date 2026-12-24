import Causal.NoGluing.Basic
import Causal.CausallyPlainLocZ

/-!
# The interior of `≤`, read as a chronology

ETT programme, layer 1 (from target `T-cone-causality`, DEC-343 (3)). No label of ETT is certified; cited:
`defi:causalite` — `ETT.tex:237`, `rem:droites_pas_plates` — `ETT.tex:299`.

For a precausality `P`, `(x, y) ∈ Int {≤_U}`, the interior being taken in `M × M`.

* `Precausality.interiorChronology`: with the same `≤` it is a precausality, and its chronology is open
  (`interiorChronology_openChronology`): transitive, inside `≤`, with `I^±_U(x)` open.
* `Causality.lt_iff_mem_interior_le`: in a causally arc-connected causality with push-up, when every point is a limit of its
  chronological future in every open set, `≪_U` **is** the interior of `≤_U`, for every open `U`. The pasts may be empty:
  it applies to `E₀`, BTZ line included (`Causal.Model.ConeFieldInterior`).

## Hypothesis checklist

| `lt_iff_mem_interior_le` | used for |
|---|---|
| causally arc-connected | `≪` in the interior: a point between `x` and `y` |
| push-up | the interior in `≪` |
| `Z⁺ = M` in every open set (`E0LM.LocZplus`) | the interior in `≪` |

## SCOPE (disclosed)

* Gluing is not claimed for `interiorChronology`, and fails in general. By hand: on `ℝ²` with the closed cone spanned by `e₁` at
  the points `x₁ < 1` and `|v₂| ≤ v₁` at `x₁ ≥ 1`, the pair `((0, 0), (2, 0))` is in the interior of `≤`, and in `{x₁ < 1}` the
  interior of `≤` is empty.
* `y ∈ Int J⁺_U(x)`, the interior in `M`, is another relation, and no chronology on `E₀`
  (`E0.not_isOpen_interior_Jplus_left`).
* It reads `≤` only. On the lightlike line, where `≪` is empty, it gives `x < y` (`lightlikeLine_mem_interior_iff`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace

namespace Causal

universe v

section Interior

variable {M : Type v} [TopologicalSpace M]

theorem Precausality.le_of_mem_interior {P : Precausality M} {U : Opens M} {x y : M}
    (h : (x, y) ∈ interior {z : M × M | P.le U z.1 z.2}) : P.le U x y := by
  have h' : (x, y) ∈ {z : M × M | P.le U z.1 z.2} := interior_subset h
  exact h'

/-- **`≪_U` read as the interior of `≤_U`**, in `M × M`. -/
def Precausality.interiorChronology (P : Precausality M) : Precausality M where
  le := P.le
  lt U x y := (x, y) ∈ interior {z : M × M | P.le U z.1 z.2}
  le_mem_left := P.le_mem_left
  le_mem_right := P.le_mem_right
  lt_mem_left h := P.le_mem_left (P.le_of_mem_interior h)
  lt_mem_right h := P.le_mem_right (P.le_of_mem_interior h)
  le_refl := P.le_refl
  le_trans := P.le_trans
  lt_trans {U x y z} h h' := by
    rw [mem_interior_iff_mem_nhds] at h h' ⊢
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h
    obtain ⟨A', hA', B', hB', hAB'⟩ := mem_nhds_prod_iff.1 h'
    refine mem_of_superset (prod_mem_nhds hA hB') ?_
    rintro ⟨x', z'⟩ ⟨hx, hz⟩
    have h1 : (x', y) ∈ {z : M × M | P.le U z.1 z.2} := hAB ⟨hx, mem_of_mem_nhds hB⟩
    have h2 : (y, z') ∈ {z : M × M | P.le U z.1 z.2} := hAB' ⟨mem_of_mem_nhds hA', hz⟩
    exact P.le_trans h1 h2
  le_mono := P.le_mono
  lt_mono h _ _ h' := interior_mono (fun _ hz ↦ P.le_mono h hz) h'

/-- The interior of `≤` is an open chronology, for every precausality. Gluing is not claimed. -/
theorem Precausality.interiorChronology_openChronology (P : Precausality M) :
    P.interiorChronology.OpenChronology where
  le_of_lt h := P.le_of_mem_interior h
  isOpen_lt_right U x := by
    change IsOpen ((fun y : M ↦ (x, y)) ⁻¹' interior {z : M × M | P.le U z.1 z.2})
    exact isOpen_interior.preimage (Continuous.prodMk_right x)
  isOpen_lt_left U x := by
    change IsOpen ((fun y : M ↦ (y, x)) ⁻¹' interior {z : M × M | P.le U z.1 z.2})
    exact isOpen_interior.preimage (Continuous.prodMk_left x)

/-- `x ≪_U z ≪_U y` puts `(x, y)` in the interior of `≤_U`. -/
theorem Causality.mem_interior_le_of_lt_of_lt (C : Causality M) {U : Opens M} {x y z : M} (h : C.lt U x z)
    (h' : C.lt U z y) : (x, y) ∈ interior {z : M × M | C.le U z.1 z.2} := by
  rw [mem_interior_iff_mem_nhds]
  refine mem_of_superset (prod_mem_nhds ((C.isOpen_lt_left U z).mem_nhds h) ((C.isOpen_lt_right U z).mem_nhds h')) ?_
  rintro ⟨x', y'⟩ ⟨hx, hy⟩
  exact C.le_trans (C.le_of_lt hx) (C.le_of_lt hy)

/-- **`≪` is the interior of `≤`** in a causally arc-connected causality with push-up, when every point is a limit of
its chronological future in every open set. No condition on the pasts. -/
theorem Causality.lt_iff_mem_interior_le (C : Causality M) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hZ : E0LM.LocZplus C) {U : Opens M} {x y : M} :
    C.lt U x y ↔ (x, y) ∈ interior {z : M × M | C.le U z.1 z.2} := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl, rfl⟩ := (hC U le_top x y).2.1 h
    have hh : (0 : ℝ) < 1 / 2 := by norm_num
    have hh' : (1 / 2 : ℝ) < 1 := by norm_num
    exact C.mem_interior_le_of_lt_of_lt (hc.lt_of_lt le_rfl hh hh'.le) (hc.lt_of_lt hh.le hh' le_rfl)
  · intro h
    have hx : x ∈ U := C.le_mem_left (C.le_of_mem_interior h)
    have hN : {x' | (x', y) ∈ interior {z : M × M | C.le U z.1 z.2}} ∈ 𝓝 x :=
      (isOpen_interior.preimage (Continuous.prodMk_left y)).mem_nhds h
    obtain ⟨z, hz, hxz⟩ := hZ U x hx _ hN
    exact ((Causality.pushUp_iff.1 hP U).1 hxz (C.le_of_mem_interior hz))

end Interior

end Causal
