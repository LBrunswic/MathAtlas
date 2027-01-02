import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Regular

/-!
# Nachbin: a closed preorder on a compact Hausdorff space is given by its continuous non-decreasing functions

General topology, no causality. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ». L. Nachbin, *Topology and
order*, 1965. mathlib at this pin has the case of Priestley spaces (`Mathlib.Topology.Order.Priestley`, clopen sets) and not this one.

* `isClosed_increasingHull`, `isClosed_decreasingHull`: for a closed relation on a compact space, the hulls of a closed set are closed.
* `exists_isOpen_increasing_between`: order-normality.
* **`exists_monotone_separating_sets`**: two closed sets `A`, `B` with no relation from a point of `A` to a point of `B` are separated by a continuous
  non-decreasing function, `1` on `A` and `0` on `B`.
* **`nachbin`**: the case of two points. `closed_preorder_iff_monotone`: `r x y` iff `f x ≤ f y` for every continuous non-decreasing `f`.

The proof is Urysohn's, with mathlib's `Urysohns.CU` and, as its predicate, « the open set is increasing ».

## Hypothesis checklist

| the notes | here |
|---|---|
| `K` compact Hausdorff; `r` a closed preorder | ✓ carried; each lemma asks for what it uses |

## SCOPE (disclosed)

* For a locally compact, second countable space and a closed preorder on the whole space there is a theorem of Levin; it is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology

namespace Causal

namespace Nachbin

variable {K : Type*} [TopologicalSpace K] {r : K → K → Prop}

/-- A set is increasing for `r`: it contains what is after its points. -/
def Increasing (r : K → K → Prop) (A : Set K) : Prop := ∀ ⦃a b⦄, r a b → a ∈ A → b ∈ A

/-- The points after a point of `A`. -/
def upHull (r : K → K → Prop) (A : Set K) : Set K := {b | ∃ a ∈ A, r a b}

/-- The points before a point of `A`. -/
def downHull (r : K → K → Prop) (A : Set K) : Set K := {a | ∃ b ∈ A, r a b}

/-- The increasing hull of a closed set is closed. -/
theorem isClosed_increasingHull [CompactSpace K] (hr : IsClosed {z : K × K | r z.1 z.2}) {A : Set K} (hA : IsClosed A) : IsClosed (upHull r A) := by
  have : upHull r A = Prod.snd '' ({z : K × K | r z.1 z.2} ∩ Prod.fst ⁻¹' A) := by
    ext b
    exact ⟨fun ⟨a, ha, h⟩ => ⟨(a, b), ⟨h, ha⟩, rfl⟩, fun ⟨z, ⟨h, ha⟩, e⟩ => ⟨z.1, ha, e ▸ h⟩⟩
  rw [this]
  exact isClosedMap_snd_of_compactSpace _ (hr.inter (hA.preimage continuous_fst))

/-- The decreasing hull of a closed set is closed. -/
theorem isClosed_decreasingHull [CompactSpace K] (hr : IsClosed {z : K × K | r z.1 z.2}) {A : Set K} (hA : IsClosed A) : IsClosed (downHull r A) :=
  isClosed_increasingHull (r := fun a b => r b a) (hr.preimage continuous_swap) hA

omit [TopologicalSpace K] in
/-- The complement of a decreasing hull is increasing. -/
theorem increasing_compl_downHull (htrans : ∀ a b c, r a b → r b c → r a c) (A : Set K) : Increasing r (downHull r A)ᶜ :=
  fun a b hab ha ⟨c, hc, hbc⟩ => ha ⟨c, hc, htrans a b c hab hbc⟩

/-- **Order-normality**: between a closed set `c` and an increasing open set `u` which contains it there is an increasing open `v`, `c ⊆ v` and
`closure v ⊆ u`. -/
theorem exists_isOpen_increasing_between [CompactSpace K] [T2Space K] (hr : IsClosed {z : K × K | r z.1 z.2}) (hrefl : ∀ a, r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c) {c u : Set K} (hc : IsClosed c) (hu : IsOpen u) (hinc : Increasing r u) (hcu : c ⊆ u) :
    ∃ v, IsOpen v ∧ c ⊆ v ∧ closure v ⊆ u ∧ Increasing r v := by
  have hcu' : upHull r c ⊆ u := fun b ⟨a, ha, hab⟩ => hinc hab (hcu ha)
  obtain ⟨O, hO, hcO, hOu⟩ := normal_exists_closure_subset (isClosed_increasingHull hr hc) hu hcu'
  refine ⟨(downHull r Oᶜ)ᶜ, (isClosed_decreasingHull hr hO.isClosed_compl).isOpen_compl, fun a ha ⟨b, hb, hab⟩ => hb (hcO ⟨a, ha, hab⟩),
    (closure_mono fun a ha => ?_).trans hOu, increasing_compl_downHull htrans _⟩
  by_contra haO
  exact ha ⟨a, haO, hrefl a⟩

/-- The approximations of Urysohn's function decrease along `r` when the open sets are increasing. -/
theorem approx_antitone (n : ℕ) (c : Urysohns.CU fun _ u : Set K => Increasing r u) {a b : K} (hab : r a b) : c.approx n b ≤ c.approx n a := by
  induction n generalizing c with
  | zero =>
    by_cases ha : a ∈ c.U
    · have hb : b ∈ c.U := c.P_C_U hab ha
      simp [Urysohns.CU.approx, ha, hb]
    · have h1 : c.approx 0 a = 1 := by simp [Urysohns.CU.approx, ha]
      rw [h1]; exact c.approx_le_one 0 b
  | succ n ih =>
    simp only [Urysohns.CU.approx]
    exact midpoint_le_midpoint (ih _) (ih _)

/-- **Nachbin, for two closed sets.** `K` compact Hausdorff, `r` a closed preorder, `A` and `B` closed, no point of `A` before a point of `B`. There is a
continuous non-decreasing `f : K → [0, 1]` equal to `1` on `A` and to `0` on `B`. -/
theorem exists_monotone_separating_sets [CompactSpace K] [T2Space K] (hr : IsClosed {z : K × K | r z.1 z.2}) (hrefl : ∀ a, r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c) {A B : Set K} (hA : IsClosed A) (hB : IsClosed B) (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ r a b) :
    ∃ f : C(K, ℝ), (∀ a, f a ∈ Icc (0 : ℝ) 1) ∧ (∀ a b, r a b → f a ≤ f b) ∧ (∀ a ∈ A, f a = 1) ∧ ∀ b ∈ B, f b = 0 := by
  let c : Urysohns.CU fun _ u : Set K => Increasing r u :=
    { C := A
      U := (downHull r B)ᶜ
      P_C_U := increasing_compl_downHull htrans B
      closed_C := hA
      open_U := (isClosed_decreasingHull hr hB).isOpen_compl
      subset := fun a ha ⟨b, hb, hab⟩ => hAB a ha b hb hab
      hP := fun hc hinc hu hcu => by
        obtain ⟨v, hv, h1, h2, h3⟩ := exists_isOpen_increasing_between hr hrefl htrans hc hu hinc hcu
        exact ⟨v, hv, h1, h2, h3, hinc⟩ }
  refine ⟨⟨fun a => 1 - c.lim a, continuous_const.sub c.continuous_lim⟩, fun a => ?_, fun a b hab => ?_, fun a ha => ?_, fun b hb => ?_⟩
  · have := c.lim_mem_Icc a
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
  · exact sub_le_sub_left (ciSup_mono (c.bddAbove_range_approx a) fun n => approx_antitone n c hab) 1
  · show 1 - c.lim a = 1
    rw [c.lim_of_mem_C a ha, sub_zero]
  · show 1 - c.lim b = 0
    rw [c.lim_of_notMem_U b fun h => h ⟨b, hb, hrefl b⟩, sub_self]

/-- **Nachbin.** `K` compact Hausdorff, `r` a preorder closed in `K × K`, not `r x y`. There is a continuous `f : K → [0, 1]`, non-decreasing for `r`, with
`f x = 1` and `f y = 0`. -/
theorem nachbin [CompactSpace K] [T2Space K] (hr : IsClosed {z : K × K | r z.1 z.2}) (hrefl : ∀ a, r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c) {x y : K} (hxy : ¬ r x y) :
    ∃ f : C(K, ℝ), (∀ a, f a ∈ Icc (0 : ℝ) 1) ∧ (∀ a b, r a b → f a ≤ f b) ∧ f x = 1 ∧ f y = 0 := by
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_monotone_separating_sets hr hrefl htrans (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
    (by rintro a rfl b rfl; exact hxy)
  exact ⟨f, h1, h2, h3 x rfl, h4 y rfl⟩

/-- A closed preorder on a compact Hausdorff space is the one given by its continuous non-decreasing functions. -/
theorem closed_preorder_iff_monotone [CompactSpace K] [T2Space K] (hr : IsClosed {z : K × K | r z.1 z.2}) (hrefl : ∀ a, r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c) {x y : K} : r x y ↔ ∀ f : C(K, ℝ), (∀ a b, r a b → f a ≤ f b) → f x ≤ f y := by
  refine ⟨fun h f hf => hf x y h, fun h => by_contra fun hxy => ?_⟩
  obtain ⟨f, -, hf, hx, hy⟩ := nachbin hr hrefl htrans hxy
  have := h f hf
  rw [hx, hy] at this
  exact absurd this (by norm_num)

end Nachbin

end Causal
