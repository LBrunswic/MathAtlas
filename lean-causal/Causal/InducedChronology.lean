import Causal.MarginMeasure
import Causal.Model.MarginTools
import Causal.OneRelation

/-!
# The chronological relations induced by a causality

Layer 1: no model. No paper label is certified. The section « causality-induced chronological relations » of the lecture notes `lectures/ett`
(DEC-395): a causality `≤` may come with a chronology `≪`, as a Lorentzian metric with its time-like curves. Independently of `≪`, `≤`
induces *openings*:

| opening | `x` opens on `y` in `U` if | name |
|---|---|---|
| to the future | `y ∈ Int J⁺_U(x)` | `C.Margin U x y` |
| to the past | `x ∈ Int J⁻_U(y)` | `C.dual.Margin U y x` |
| on one side at least | one of the two | `C.Strict` |
| on both sides at once | `(x, y)` is in the interior of `≤_U` | `C.Inner` |
| relative | `x ∈ K⁻_U(y)`, or `y ∈ K⁺_U(x)` | `C.Kminus`, `C.Kplus` |

and the same ones for the **open core** `≤°`, the largest causally open causality inside `≤` (`core`, `core_causallyOpen`, `le_core`).

## What is proved

* `lt_inner`, `Inner.mem_Kminus`, `Inner.mem_Kplus`, `Kminus_subset_MarginPast`: `≪ ⊆ Inner ⊆ K^± ⊆` the one-sided openings `⊆ ≤`.
* **`core_of_lt`, `lt_core_margin`**: every chronology contained in `≤` is contained in `≤°`, and in its openings.
* `Strict.trans`, `Strict.push_left`, `Strict.push_right`: if `≤` is causally open, `Strict` is an order with push-up on both sides.
* **Collapse of `≤°` on `≤`** (`core_eq_iff`): if and only if `≤` is causally open.
* **Collapse of the openings** (`openings_collapse`): if `≤` is causally open and each point is a limit of the interiors of its past and of its future, all the
  openings above are equal.
* **Collapse of `≪` and push-up** (`pushUp_iff_collapse`): for a chronology with a point before and a point after each point, push-up holds if
  and only if `≤ = ≤°` and `≪` is the opening of `≤°`. So push-up may fail for two reasons, and only for these two.
* `core_interiorNeighbours`: for such a chronology, the openings of `≤°` always collapse onto one relation (`openings_collapse` for `≤°`), which is the largest
  chronology contained in `≤`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace

universe u

namespace Causality
open Relation
variable {M : Type u} [TopologicalSpace M] {C D : Causality M} {U : Opens M} {x y z : M}

/-! ## One order, for a causally open causality -/

/-- `x` is before `y` with a margin on one side at least. -/
def Strict (C : Causality M) (U : Opens M) (x y : M) : Prop := C.Margin U x y ∨ C.dual.Margin U y x

theorem strict_dual : C.dual.Strict U y x ↔ C.Strict U x y := or_comm

theorem Strict.le (h : C.Strict U x y) : C.le U x y := h.elim Margin.le fun h => Margin.le (C := C.dual) h

theorem Strict.push_right (hO : C.CausallyOpen) (h : C.Strict U x y) (h' : C.le U y z) : C.Strict U x z :=
  h.elim (fun h => .inl (h.of_le_right_of_isOpen (hO.1 U) h')) fun h => .inr (Margin.of_le_left (C := C.dual) h' h)

theorem Strict.push_left (hO : C.CausallyOpen) (h' : C.le U x y) (h : C.Strict U y z) : C.Strict U x z :=
  h.elim (fun h => .inl (.of_le_left h' h)) fun h => .inr (Margin.of_le_right_of_isOpen (C := C.dual) (hO.2 U) h h')

theorem Strict.trans (hO : C.CausallyOpen) (h : C.Strict U x y) (h' : C.Strict U y z) : C.Strict U x z := h.push_right hO h'.le

/-! ## The largest causally open causality inside `≤` -/

/-- `D` is causally open and slower than `C`. -/
def OpenIn (C D : Causality M) : Prop := (∀ U V : Opens M, V ≤ U → IsOpen (D.Jplus U V) ∧ IsOpen (D.Jminus U V)) ∧
  ∀ U x y, D.le U x y → C.le U x y

/-- One step for one of these causalities. -/
def CoreStep (C : Causality M) (U : Opens M) (x y : M) : Prop := ∃ D : Causality M, C.OpenIn D ∧ D.le U x y

theorem CoreStep.mem (h : C.CoreStep U x y) : x ∈ U ∧ y ∈ U := by
  obtain ⟨D, -, h⟩ := h; exact ⟨D.le_mem_left h, D.le_mem_right h⟩

theorem CoreStep.chain_mem (h : TransGen (C.CoreStep U) x y) : x ∈ U ∧ y ∈ U := by
  induction h with
  | single h => exact h.mem
  | tail _ h ih => exact ⟨ih.1, h.mem.2⟩

theorem CoreStep.chain_le (h : TransGen (C.CoreStep U) x y) : C.le U x y := by
  induction h with
  | single h => obtain ⟨D, hD, h⟩ := h; exact hD.2 _ _ _ h
  | tail _ h ih => obtain ⟨D, hD, h⟩ := h; exact C.le_trans ih (hD.2 _ _ _ h)

/-- The causality where nothing acts on anything else. -/
def still (M : Type u) [TopologicalSpace M] : Causality M where
  le U x y := x = y ∧ x ∈ U
  lt _ _ _ := False
  le_mem_left h := h.2
  le_mem_right h := h.1 ▸ h.2
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl h := ⟨rfl, h⟩
  le_trans h h' := ⟨h.1.trans h'.1, h.2⟩
  lt_trans h _ := h.elim
  le_mono h _ _ h' := ⟨h'.1, h h'.2⟩
  lt_mono _ _ _ h := h.elim
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp
  isOpen_lt_left _ _ := by simp
  glues W S hS V hV x y := by
    refine ⟨fun h => ?_, fun h => h.elim⟩
    obtain ⟨O, hO, hx⟩ := hS x (hV h.2)
    exact .single ⟨O, hO, h.1, h.2, hx⟩

theorem still_openIn (C : Causality M) : C.OpenIn (still M) := by
  refine ⟨fun U V hV => ?_, fun U x y h => h.1 ▸ C.le_refl h.2⟩
  have h1 : (still M).Jplus U V = V := by
    ext y; exact ⟨fun ⟨x, hx, h⟩ => h.1 ▸ hx, fun hy => ⟨y, hy, rfl, hV hy⟩⟩
  have h2 : (still M).Jminus U V = V := by
    ext y; exact ⟨fun ⟨x, hx, h⟩ => h.1 ▸ hx, fun hy => ⟨y, hy, rfl, hV hy⟩⟩
  rw [h1, h2]; exact ⟨V.isOpen, V.isOpen⟩

/-- **The open core** of `C`: chains of relations of causally open causalities slower than `C`. -/
def core (C : Causality M) : Causality M where
  le U := TransGen (C.CoreStep U)
  lt _ _ _ := False
  le_mem_left h := (CoreStep.chain_mem h).1
  le_mem_right h := (CoreStep.chain_mem h).2
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl h := .single ⟨still M, C.still_openIn, rfl, h⟩
  le_trans := TransGen.trans
  lt_trans h _ := h.elim
  le_mono hVU _ _ h := h.mono fun _ _ ⟨D, hD, h⟩ => ⟨D, hD, D.le_mono hVU h⟩
  lt_mono _ _ _ h := h.elim
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp
  isOpen_lt_left _ _ := by simp
  glues W S hS V hV x y := by
    refine ⟨fun h => ?_, fun h => h.elim⟩
    induction h with
    | single h =>
      obtain ⟨D, hD, h⟩ := h
      exact ((D.glues W S hS V hV _ _).1 h).mono fun _ _ ⟨O, hO, h⟩ => ⟨O, hO, .single ⟨D, hD, h⟩⟩
    | tail _ h ih =>
      obtain ⟨D, hD, h⟩ := h
      exact ih.trans (((D.glues W S hS V hV _ _).1 h).mono fun _ _ ⟨O, hO, h⟩ => ⟨O, hO, .single ⟨D, hD, h⟩⟩)

theorem core_le (h : C.core.le U x y) : C.le U x y := CoreStep.chain_le h

/-- The core contains every causally open causality slower than `C`. -/
theorem le_core {D : Causality M} (hD : C.OpenIn D) (h : D.le U x y) : C.core.le U x y := .single ⟨D, hD, h⟩

theorem core_future_isOpen {U V : Opens M} (hV : V ≤ U) : IsOpen (C.core.Jplus U V) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, h0⟩
  have h : TransGen (C.CoreStep U) x y := h0
  clear h0
  induction h with
  | single h =>
    obtain ⟨D, hD, h⟩ := h
    filter_upwards [(hD.1 U V hV).1.mem_nhds ⟨x, hx, h⟩] with w ⟨v, hv, hw⟩
    exact ⟨v, hv, .single ⟨D, hD, hw⟩⟩
  | @tail b c _ h ih =>
    obtain ⟨D, hD, h⟩ := h
    obtain ⟨O, hOs, hO, hbO⟩ := mem_nhds_iff.1 ih
    have hOU : (⟨O, hO⟩ : Opens M) ≤ U := fun w hw => by
      obtain ⟨v, -, h⟩ := hOs hw; exact C.core.le_mem_right h
    filter_upwards [(hD.1 U ⟨O, hO⟩ hOU).1.mem_nhds ⟨b, hbO, h⟩] with w ⟨v, hv, hw⟩
    obtain ⟨v', hv', h'⟩ := hOs hv
    exact ⟨v', hv', TransGen.tail h' ⟨D, hD, hw⟩⟩

theorem OpenIn.dual {D : Causality M} (h : C.OpenIn D) : C.dual.OpenIn D.dual :=
  ⟨fun U V hV => (h.1 U V hV).symm, fun U x y h' => h.2 U y x h'⟩

theorem core_dual_le : C.dual.core.le U x y ↔ C.core.le U y x := by
  have key : ∀ (C : Causality M) (x y : M), C.dual.core.le U x y → C.core.le U y x := by
    intro C x y h
    have h : TransGen (C.dual.CoreStep U) x y := h
    exact TransGen.swap (h.mono fun a b ⟨D, hD, h⟩ => ⟨D.dual, hD.dual, h⟩)
  exact ⟨key C x y, key C.dual y x⟩

/-- **Every causality contains a largest causally open one.** -/
theorem core_causallyOpen (C : Causality M) : C.core.CausallyOpen := by
  refine ⟨fun U V hV => core_future_isOpen hV, fun U V hV => ?_⟩
  have h := core_future_isOpen (C := C.dual) hV
  have e : C.dual.core.Jplus U V = C.core.Jminus U V := by
    ext y; exact exists_congr fun x => and_congr_right fun _ => core_dual_le
  rwa [e] at h

/-- A causally open causality is its own core. -/
theorem core_eq (h : C.CausallyOpen) : C.core.le U x y ↔ C.le U x y :=
  ⟨core_le, le_core ⟨fun U V hV => ⟨h.1 U V hV, h.2 U V hV⟩, fun _ _ _ h => h⟩⟩

/-- `=` or `≪`. -/
def eqOrLt (C : Causality M) : Causality M where
  le U x y := (x = y ∧ x ∈ U) ∨ C.lt U x y
  lt _ _ _ := False
  le_mem_left h := h.elim (·.2) C.lt_mem_left
  le_mem_right h := h.elim (fun h => h.1 ▸ h.2) C.lt_mem_right
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl h := .inl ⟨rfl, h⟩
  le_trans h h' := by
    rcases h with ⟨rfl, -⟩ | h
    · exact h'
    · rcases h' with ⟨rfl, -⟩ | h'
      · exact .inr h
      · exact .inr (C.lt_trans h h')
  lt_trans h _ := h.elim
  le_mono hV _ _ h := h.imp (fun h => ⟨h.1, hV h.2⟩) (C.lt_mono hV)
  lt_mono _ _ _ h := h.elim
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp
  isOpen_lt_left _ _ := by simp
  glues W S hS V hV x y := by
    refine ⟨fun h => ?_, fun h => h.elim⟩
    rcases h with h | h
    · obtain ⟨O, hO, hx⟩ := hS x (hV h.2)
      exact .single ⟨O, hO, .inl ⟨h.1, h.2, hx⟩⟩
    · exact ((C.glues W S hS V hV x y).2 h).mono fun _ _ ⟨O, hO, h⟩ => ⟨O, hO, .inr h⟩

/-- **Every second relation `≪` is inside the core**, whatever it is. -/
theorem core_of_lt (h : C.lt U x y) : C.core.le U x y := by
  refine le_core (D := C.eqOrLt) ⟨fun U V hV => ⟨?_, ?_⟩, fun U x y h => h.elim (fun h => h.1 ▸ C.le_refl h.2) C.le_of_lt⟩ (.inr h)
  · have : C.eqOrLt.Jplus U V = (V : Set M) ∪ C.Iplus U V := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, ⟨rfl, -⟩ | h⟩
        · exact .inl hx
        · exact .inr ⟨x, hx, h⟩
      · rintro (h | ⟨x, hx, h⟩)
        · exact ⟨y, h, .inl ⟨rfl, hV h⟩⟩
        · exact ⟨x, hx, .inr h⟩
    rw [this]; exact V.isOpen.union isOpen_Iplus
  · have : C.eqOrLt.Jminus U V = (V : Set M) ∪ C.Iminus U V := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, ⟨rfl, -⟩ | h⟩
        · exact .inl hx
        · exact .inr ⟨x, hx, h⟩
      · rintro (h | ⟨x, hx, h⟩)
        · exact ⟨y, h, .inl ⟨rfl, hV h⟩⟩
        · exact ⟨x, hx, .inr h⟩
    rw [this]; exact V.isOpen.union isOpen_Iminus

/-- If `z ≪ a ≤ b ≪ y`, then `y ∈ K⁺(z)` and `z ∈ K⁻(y)`. -/
theorem mem_K_of_lt_le_lt [FirstCountableTopology M] {a b : M} (h1 : C.lt U z a) (h2 : C.le U a b) (h3 : C.lt U b y) :
    y ∈ C.Kplus U {z} ∧ z ∈ C.Kminus U {y} := by
  have hm : ∀ {p q : M}, C.lt U p q → C.Margin U p q ∧ C.dual.Margin U q p := fun {p q} h =>
    ⟨interior_maximal (fun w hw => by simpa using C.le_of_lt hw) (C.isOpen_lt_right U p) h,
      interior_maximal (fun w hw => by simpa using C.le_of_lt hw) (C.isOpen_lt_left U q) h⟩
  exact ⟨mem_Kminus_of_margin_of_margin (C := C.dual) (hm h3).1 (.of_le_left (C := C.dual) h2 (hm h1).2),
    mem_Kminus_of_margin_of_margin (hm h1).2 (.of_le_left h2 (hm h3).1)⟩


/-! ## Comparison of the openings -/

/-- **On both sides at once**: `(x, y)` is in the interior of `≤_U`. -/
def Inner (C : Causality M) (U : Opens M) (x y : M) : Prop := (x, y) ∈ interior {z : M × M | C.le U z.1 z.2}

theorem inner_iff : C.Inner U x y ↔ ∃ V W : Set M, IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ y ∈ W ∧ ∀ v ∈ V, ∀ w ∈ W, C.le U v w := by
  rw [Inner, mem_interior_iff_mem_nhds, mem_nhds_prod_iff']
  exact ⟨fun ⟨V, W, hV, hx, hW, hy, h⟩ => ⟨V, W, hV, hW, hx, hy, fun v hv w hw => h (mk_mem_prod hv hw)⟩,
    fun ⟨V, W, hV, hW, hx, hy, h⟩ => ⟨V, W, hV, hx, hW, hy, fun z hz => h z.1 hz.1 z.2 hz.2⟩⟩

theorem Inner.le (h : C.Inner U x y) : C.le U x y := (interior_subset h : (x, y) ∈ {z : M × M | C.le U z.1 z.2})

/-- It is transitive, with no hypothesis. -/
theorem Inner.trans (h : C.Inner U x y) (h' : C.Inner U y z) : C.Inner U x z := by
  obtain ⟨V, W, hV, hW, hx, hy, h1⟩ := inner_iff.1 h
  obtain ⟨V', W', hV', hW', hy', hz, h2⟩ := inner_iff.1 h'
  exact inner_iff.2 ⟨V, W', hV, hW', hx, hz, fun v hv w hw => C.le_trans (h1 v hv y hy) (h2 y hy' w hw)⟩

theorem inner_dual : C.dual.Inner U y x ↔ C.Inner U x y := by
  rw [inner_iff, inner_iff]
  exact ⟨fun ⟨V, W, hV, hW, hx, hy, h⟩ => ⟨W, V, hW, hV, hy, hx, fun v hv w hw => h w hw v hv⟩,
    fun ⟨V, W, hV, hW, hx, hy, h⟩ => ⟨W, V, hW, hV, hy, hx, fun v hv w hw => h w hw v hv⟩⟩

theorem Inner.margin (h : C.Inner U x y) : C.Margin U x y := by
  obtain ⟨V, W, -, hW, hx, hy, h⟩ := inner_iff.1 h
  exact interior_maximal (fun w hw => by simpa using h x hx w hw) hW hy

/-- `Inner ⊆ K⁻`. -/
theorem Inner.mem_Kminus (h : C.Inner U x y) : x ∈ C.Kminus U {y} := by
  obtain ⟨V, W, hV, hW, hx, hy, h⟩ := inner_iff.1 h
  rw [mem_Kminus_singleton]
  intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hW.mem_nhds hy))
  refine ⟨N, mem_interiorWithin_of_mem_nhds (by simpa using h x hx y hy) (mem_of_superset (hV.mem_nhds hx) fun v hv => ?_)⟩
  refine ⟨by simpa using h v hv y hy, ?_⟩
  simp only [mem_iInter]
  intro n hn
  simpa using h v hv (u n) (hN n hn)

/-- `Inner ⊆ K⁺`. -/
theorem Inner.mem_Kplus (h : C.Inner U x y) : y ∈ C.Kplus U {x} := Inner.mem_Kminus (C := C.dual) (inner_dual.2 h)

/-- **A chronology is inside the opening on both sides.** -/
theorem lt_inner [T1Space M] (h : C.lt U x y) : C.Inner U x y := by
  obtain ⟨w, h1, h2⟩ := C.interpolatesOn_of_absolutelyMinimalOn (C.absolutelyMinimalOn ⊤) U le_top h
  exact inner_iff.2 ⟨{v | C.lt U v w}, {v | C.lt U w v}, C.isOpen_lt_left U w, C.isOpen_lt_right U w, h1, h2,
    fun v hv v' hv' => C.le_of_lt (C.lt_trans hv hv')⟩

theorem lt_margin (h : C.lt U x y) : C.Margin U x y :=
  interior_maximal (fun w hw => by simpa using C.le_of_lt hw) (C.isOpen_lt_right U x) h

/-- It is inside the openings of `≤°` already. -/
theorem lt_core_margin (h : C.lt U x y) : C.core.Margin U x y :=
  interior_maximal (fun w hw => by simpa using core_of_lt hw) (C.isOpen_lt_right U x) h

/-! ## Collapses -/

/-- **`≤° = ≤` if and only if `≤` is causally open.** -/
theorem core_eq_iff : (∀ U x y, C.core.le U x y ↔ C.le U x y) ↔ C.CausallyOpen :=
  ⟨fun h => (causallyOpen_congr_le h).1 C.core_causallyOpen,
    fun h _ _ _ => core_eq h⟩

/-- **The openings collapse** on a causally open spacetime, each point of which is a limit of the interiors of its past and of its future. -/
theorem openings_collapse [FirstCountableTopology M] (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) :
    (C.Inner U x y ↔ C.Margin U x y) ∧ (C.dual.Margin U y x ↔ C.Margin U x y) ∧ (C.Strict U x y ↔ C.Margin U x y) ∧
      (x ∈ C.Kminus U {y} ↔ C.Margin U x y) ∧ (y ∈ C.Kplus U {x} ↔ C.Margin U x y) := by
  have h1 : C.dual.Margin U y x ↔ C.Margin U x y := (margin_iff_dual hO hI).symm
  have h2 : C.Margin U x y → C.Inner U x y := fun h => by
    obtain ⟨w, hw⟩ := (hI (U ⊓ ⟨_, C.isOpen_margin U x⟩) y ⟨C.le_mem_right h.le, h⟩).1
    have hw' : C.dual.Margin (U ⊓ ⟨_, C.isOpen_margin U x⟩) y w := hw
    have hxw : C.Margin U x w := (C.le_mem_left (show C.le _ w y from Margin.le (C := C.dual) hw')).2
    have hwy : C.Margin U w y := Margin.mono inf_le_left ((margin_iff_dual hO hI).2 hw')
    exact inner_iff.2 ⟨{v | C.dual.Margin U w v}, {v | C.Margin U w v}, C.dual.isOpen_margin U w, C.isOpen_margin U w,
      (margin_iff_dual hO hI).1 hxw, hwy, fun v hv v' hv' => C.le_trans (Margin.le (C := C.dual) hv) (Margin.le hv')⟩
  refine ⟨⟨Inner.margin, h2⟩, h1, ⟨fun h => h.elim id h1.1, .inl⟩, ⟨margin_of_mem_Kminus, fun h => (h2 h).mem_Kminus⟩,
    ⟨fun h => h1.1 (margin_of_mem_Kminus (C := C.dual) h), fun h => (h2 h).mem_Kplus⟩⟩

/-- With a chronology which has points before and after each point, `≤°` has the hypotheses of the collapse. -/
theorem core_interiorNeighbours (hN : C.ChronalNeighbours) : C.core.InteriorNeighbours := by
  intro U x hx
  obtain ⟨p, -, hp⟩ := hN.1 U x hx
  obtain ⟨q, -, hq⟩ := hN.2 U x hx
  exact ⟨⟨p, interior_maximal (fun w hw => by simpa using core_of_lt hw) (C.isOpen_lt_left U x) hp⟩, ⟨q, lt_core_margin hq⟩⟩

/-- **Push-up is the conjunction of two collapses**: `≤ = ≤°`, and `≪` is the opening of `≤°`. -/
theorem pushUp_iff_collapse (hN : C.ChronalNeighbours) :
    C.PushUp ↔ (∀ U x y, C.core.le U x y ↔ C.le U x y) ∧ ∀ U x y, C.lt U x y ↔ C.core.Margin U x y := by
  rw [core_eq_iff, pushUp_iff_causallyOpen_and_margin hN]
  refine and_congr_right fun hO => forall_congr' fun U => forall_congr' fun x => forall_congr' fun y => ?_
  have : C.Margin U x y ↔ C.core.Margin U x y :=
    margin_congr_le fun U x y => (core_eq hO).symm
  rw [this]

/-- Every chronology of a causality slower than `C` is inside the opening of `≤°`: this one is the largest. -/
theorem lt_core_margin_of_slower (h : ∀ U x y, D.le U x y → C.le U x y) (hlt : D.lt U x y) : C.core.Margin U x y := by
  refine interior_maximal (fun w hw => ?_) (D.isOpen_lt_right U x) hlt
  have h1 : D.core.le U x w := core_of_lt hw
  have h2 : C.core.le U x w := le_core (D := D.core) ⟨fun U V hV => ⟨D.core_causallyOpen.1 U V hV, D.core_causallyOpen.2 U V hV⟩,
    fun U a b hab => h U a b (core_le hab)⟩ h1
  simpa using h2

end Causality

end Causal
