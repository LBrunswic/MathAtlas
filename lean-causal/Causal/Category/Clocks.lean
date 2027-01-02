import Causal.Category.Basic
import Causal.Category.Nachbin
import Causal.GluingCausality
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Clocks: the causal maps to the line, and the causalities which they determine

Layer 1: no model. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ». Everything is on `≤`.

* **`causalMap_line_iff`**: `f : M → ℝ` is a causal map from `C` to the line iff it is continuous and `x ≤_M y` implies `f x ≤ f y`.
* `C.IsClock U f`, `f : U → ℝ`: continuous and non-decreasing for `≤_U`. `isClock_iff_causalMap`: it is a causal map from `U`, with the induced
  causality, to the line. `IsClock.res`, `isClock_of_local`, `clockSheaf`: **the clocks are a sheaf**, a subsheaf of the real functions.
* `C.DeterminedByClocks`: every causality `D` for which the clocks of `C`, on every open set, are clocks, is below `C`.
* **`determinedByClocks_of_locallyClosed`**: if `M` is Hausdorff and locally compact and `≤` is locally closed (`LeLocallyClosed`), then `C` is
  determined by its clocks (Nachbin's theorem, `Causal.Category.Nachbin`).
* The closure for the clocks: `C.clockHull` is the largest causality for which the clocks of `C` are clocks. It has the same clocks as `C`
  (`isClock_clockHull_iff`), it is determined by them (`determinedByClocks_clockHull`), and `C` is determined by its clocks iff it is its own hull
  (`determinedByClocks_iff_clockHull_below`). So a causality determined by its clocks is the largest with its clocks, and two such causalities with the
  same clocks have the same `≤` (`DeterminedByClocks.le_iff_of_same`).
* `C.clockRel U`: `f x ≤ f y` for every clock `f` of `U`. It is closed in `U × U` (`isClosed_clockRel`), and a causality has the clocks of `C` iff its
  relations are in `clockRel` (`clocksLe_iff`). So the hull is the largest causality in a family of closed relations.

## Hypothesis checklist

| the notes | here |
|---|---|
| `M` Hausdorff and locally compact, `≤` locally closed | ✓ carried by `determinedByClocks_of_locallyClosed` |
| a clock of `U`: a causal map from `U` to the line | ✓ `IsClock`, `isClock_iff_causalMap`; no hypothesis on `M` |

## SCOPE (disclosed)

* `LeLocallyClosed` asks for arbitrarily small open `U` with `≤_U` closed in `U × U`. It is not `Causality.LocallyClosedLe`
  (`Causal.GerochClosedOnly`), which reads the relation `≤_M` near each point.
* The converse of `determinedByClocks_of_locallyClosed` is false: `Causal.Model.CategoryClocks` has a causality on a locally compact
  Hausdorff space, determined by its clocks, whose `≤` is not locally closed. The same file shows that the hypothesis cannot be dropped.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Relation CategoryTheory

universe u

namespace Causal

variable {M : Type u} [TopologicalSpace M] {C D : Causality M}

/-! ## A causal map to the line -/

/-- **A map `f : M → ℝ` is a causal map to the line if and only if it is continuous and `x ≤_M y` implies `f x ≤ f y`.** -/
theorem causalMap_line_iff {f : M → ℝ} : CausalMap C lightlikeLine f ↔ Continuous f ∧ ∀ x y, C.le ⊤ x y → f x ≤ f y := by
  refine ⟨fun h => ⟨h.continuous, fun x y hxy => (h.map_le ⊤ hxy).1⟩, fun ⟨hf, hmono⟩ => ⟨hf, fun V x y hxy => ?_⟩⟩
  -- the preimages of the components of `V`
  let J : ℝ → Opens M := fun t => preimageOpens hf ⟨connectedComponentIn (V : Set ℝ) t, V.isOpen.connectedComponentIn⟩
  refine le_of_transGen_map ((C.glues _ (range J) (fun z hz => ⟨J (f z), ⟨f z, rfl⟩, mem_connectedComponentIn hz⟩) _ le_rfl x y).1 hxy) ?_
  rintro a b ⟨_, ⟨t, rfl⟩, hab⟩
  have ha : f a ∈ connectedComponentIn (V : Set ℝ) t := (C.le_mem_left hab).2
  have hb : f b ∈ connectedComponentIn (V : Set ℝ) t := (C.le_mem_right hab).2
  exact ⟨hmono a b (C.le_mono le_top hab),
    (isPreconnected_connectedComponentIn.Icc_subset ha hb).trans (connectedComponentIn_subset _ _)⟩

namespace Causality

/-! ## Clocks of an open set -/

/-- **A clock of the open set `U`**: a continuous function on `U`, non-decreasing for `≤_U`. -/
structure IsClock (C : Causality M) (U : Opens M) (f : U → ℝ) : Prop where
  continuous : Continuous f
  mono : ∀ x y : U, C.le U x y → f x ≤ f y

/-- The clocks of `M` are the causal maps to the line. -/
theorem isClock_top_iff {f : M → ℝ} : C.IsClock ⊤ (fun x => f x) ↔ CausalMap C lightlikeLine f := by
  rw [causalMap_line_iff]
  refine ⟨fun h => ⟨?_, fun x y hxy => h.mono ⟨x, trivial⟩ ⟨y, trivial⟩ hxy⟩, fun h => ⟨h.1.comp continuous_subtype_val, fun x y hxy => h.2 _ _ hxy⟩⟩
  exact h.continuous.comp (g := fun x : (⊤ : Opens M) => f x) (f := fun x => (⟨x, trivial⟩ : (⊤ : Opens M))) (by fun_prop)

/-- **The clocks of `U` are the causal maps to the line from `U`**, with the causality induced by `C`. -/
theorem isClock_iff_causalMap {U : Opens M} {f : U → ℝ} : C.IsClock U f ↔ CausalMap (GluedCausality.onOpen C U) lightlikeLine f := by
  have e : imageOpens (⊤ : Opens U) = U := by ext z; simp [imageOpens]
  rw [causalMap_line_iff]
  refine ⟨fun h => ⟨h.continuous, fun x y hxy => h.mono x y ?_⟩, fun h => ⟨h.1, fun x y hxy => h.2 x y ?_⟩⟩
  · rw [GluedCausality.onOpen_le_iff, e] at hxy; exact hxy
  · rw [GluedCausality.onOpen_le_iff, e]; exact hxy

/-- The restriction of a clock is a clock. -/
theorem IsClock.res {U V : Opens M} (h : V ≤ U) {f : U → ℝ} (hf : C.IsClock U f) : C.IsClock V (f ∘ Set.inclusion h) :=
  ⟨hf.continuous.comp (continuous_inclusion h), fun _ _ hxy => hf.mono _ _ (C.le_mono h hxy)⟩

/-- **Being a clock is local.** -/
theorem isClock_of_local {U : Opens M} {f : U → ℝ} (h : ∀ x : U, ∃ (V : Opens M) (hV : V ≤ U), x.1 ∈ V ∧ C.IsClock V (f ∘ Set.inclusion hV)) :
    C.IsClock U f := by
  choose V hV hxV hf using h
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x y hxy => ?_⟩
  · exact ((Opens.isOpenEmbedding_of_le (hV x)).continuousAt_iff (x := ⟨x.1, hxV x⟩)).1 (hf x).continuous.continuousAt
  · have key : ∀ b, TransGen (fun a b => ∃ O ∈ range V, C.le (U ⊓ O) a b) x.1 b → ∀ hb : b ∈ U, f x ≤ f ⟨b, hb⟩ := by
      intro b hb
      have step : ∀ a b, (∃ O ∈ range V, C.le (U ⊓ O) a b) → ∀ (ha : a ∈ U) (hb : b ∈ U), f ⟨a, ha⟩ ≤ f ⟨b, hb⟩ := by
        rintro a b ⟨_, ⟨z, rfl⟩, hab⟩ ha hb
        exact (hf z).mono ⟨a, (C.le_mem_left hab).2⟩ ⟨b, (C.le_mem_right hab).2⟩ (C.le_mono inf_le_right hab)
      induction hb with
      | single h => exact step _ _ h x.2
      | tail _ h ih =>
        obtain ⟨O, hO, h'⟩ := h
        exact fun hb => (ih (C.le_mem_left h').1).trans (step _ _ ⟨O, hO, h'⟩ _ hb)
    exact key y ((C.glues U (range V) (fun z hz => ⟨_, ⟨⟨z, hz⟩, rfl⟩, hxV ⟨z, hz⟩⟩) U le_rfl x y).1 hxy) y.2

/-- « To be a clock », as a local predicate on the real functions of the open sets. -/
def clockPredicate (C : Causality M) : TopCat.LocalPredicate (X := TopCat.of M) fun _ => ℝ where
  pred {U} f := C.IsClock U f
  res i _ h := h.res i.le
  locality {_} _ h := isClock_of_local fun x => by
    obtain ⟨V, hx, i, hf⟩ := h x
    exact ⟨V, i.le, hx, hf⟩

/-- **The sheaf of the clocks of `C`**: its sections on `U` are the clocks of `U`. -/
def clockSheaf (C : Causality M) : TopCat.Sheaf (Type u) (TopCat.of M) := TopCat.subsheafToTypes C.clockPredicate

/-! ## Comparing causalities by their clocks -/

/-- Every clock of `C`, on every open set, is a clock of `D`. -/
def ClocksLe (C D : Causality M) : Prop := ∀ (U : Opens M) (f : U → ℝ), C.IsClock U f → D.IsClock U f

/-- A smaller causality has more clocks. -/
theorem Below.clocksLe (h : D.Below C) : C.ClocksLe D := fun U _ hf => ⟨hf.continuous, fun _ _ hxy => hf.mono _ _ (h U hxy)⟩

/-- **`C` is determined by its clocks**: every causality for which the clocks of `C` are clocks is below `C`. -/
def DeterminedByClocks (C : Causality M) : Prop := ∀ D : Causality M, C.ClocksLe D → D.Below C

/-- A causality determined by its clocks is the largest with its clocks. -/
theorem DeterminedByClocks.below_iff (h : C.DeterminedByClocks) : D.Below C ↔ C.ClocksLe D := ⟨Below.clocksLe, h D⟩

/-- Two causalities determined by their clocks, with the same clocks, have the same `≤`. -/
theorem DeterminedByClocks.le_iff_of_same (hC : C.DeterminedByClocks) (hD : D.DeterminedByClocks) (h : ∀ U f, C.IsClock U f ↔ D.IsClock U f)
    (U : Opens M) (x y : M) : C.le U x y ↔ D.le U x y :=
  ⟨fun hxy => hD C (fun U f => (h U f).2) U hxy, fun hxy => hC D (fun U f => (h U f).1) U hxy⟩

/-! ### The relation given by the clocks -/

/-- The relation given by the clocks of `U`. -/
def clockRel (C : Causality M) (U : Opens M) (x y : U) : Prop := ∀ f : U → ℝ, C.IsClock U f → f x ≤ f y

theorem clockRel_of_le {U : Opens M} {x y : U} (h : C.le U x y) : C.clockRel U x y := fun _ hf => hf.mono x y h

/-- **It is closed.** -/
theorem isClosed_clockRel (C : Causality M) (U : Opens M) : IsClosed {z : U × U | C.clockRel U z.1 z.2} := by
  have : {z : U × U | C.clockRel U z.1 z.2} = ⋂ f : {f : U → ℝ // C.IsClock U f}, {z : U × U | f.1 z.1 ≤ f.1 z.2} := by
    ext z; simp [clockRel]
  rw [this]
  exact isClosed_iInter fun f => _root_.isClosed_le (f.2.continuous.comp continuous_fst) (f.2.continuous.comp continuous_snd)

/-- A causality has the clocks of `C` if and only if its relations are in the relations given by the clocks of `C`. -/
theorem clocksLe_iff : C.ClocksLe D ↔ ∀ (U : Opens M) (x y : U), D.le U x y → C.clockRel U x y :=
  ⟨fun h U x y hxy f hf => (h U f hf).mono x y hxy, fun h U f hf => ⟨hf.continuous, fun x y hxy => h U x y hxy f hf⟩⟩

/-! ### The largest causality with given clocks -/

/-- **The largest causality for which the clocks of `C` are clocks.** -/
def clockHull (C : Causality M) : Causality M := sup fun D : {D : Causality M // C.ClocksLe D} => D.1

theorem below_clockHull_of_clocksLe (h : C.ClocksLe D) : D.Below C.clockHull :=
  below_sup (fun D : {D : Causality M // C.ClocksLe D} => D.1) ⟨D, h⟩

theorem below_clockHull (C : Causality M) : C.Below C.clockHull := below_clockHull_of_clocksLe fun _ _ h => h

/-- The clocks of `C` are clocks of the hull. -/
theorem clocksLe_clockHull (C : Causality M) : C.ClocksLe C.clockHull := by
  rw [clocksLe_iff]
  intro U x y hxy f hf
  have key : ∀ b, TransGen (FinalLink (fun _ : {D : Causality M // C.ClocksLe D} => (id : M → M)) (fun _ => continuous_id) (fun D => D.1) U) x.1 b →
      ∀ hb : b ∈ U, f x ≤ f ⟨b, hb⟩ := by
    have step : ∀ a b, FinalLink (fun _ : {D : Causality M // C.ClocksLe D} => (id : M → M)) (fun _ => continuous_id) (fun D => D.1) U a b →
        ∀ (ha : a ∈ U) (hb : b ∈ U), f ⟨a, ha⟩ ≤ f ⟨b, hb⟩ := by
      rintro a b (⟨rfl, -⟩ | ⟨E, p, q, rfl, rfl, hpq⟩) ha hb
      · exact le_rfl
      · exact (E.2 U f hf).mono ⟨p, ha⟩ ⟨q, hb⟩ hpq
    intro b hb
    induction hb with
    | single h => exact step _ _ h x.2
    | tail _ h ih => exact fun hb => (ih h.mem.1).trans (step _ _ h _ hb)
  exact key y hxy y.2

/-- **The hull has the same clocks as `C`.** -/
theorem isClock_clockHull_iff {U : Opens M} {f : U → ℝ} : C.clockHull.IsClock U f ↔ C.IsClock U f :=
  ⟨(below_clockHull C).clocksLe U f, clocksLe_clockHull C U f⟩

/-- **The hull is determined by its clocks.** -/
theorem determinedByClocks_clockHull (C : Causality M) : C.clockHull.DeterminedByClocks :=
  fun _ h => below_clockHull_of_clocksLe fun U f hf => h U f (isClock_clockHull_iff.2 hf)

/-- `C` is determined by its clocks if and only if it is the largest causality with them. -/
theorem determinedByClocks_iff_clockHull_below : C.DeterminedByClocks ↔ C.clockHull.Below C :=
  ⟨fun h => h _ (clocksLe_clockHull C), fun h _ hD => (below_clockHull_of_clocksLe hD).trans h⟩

/-! ## Locally closed causalities are determined by their clocks -/

/-- On a compact Hausdorff subset `K` of an open `U` with `≤_U` closed, two points of `K` which are not related by `≤_U` are separated by a continuous
function of `K`, non-decreasing for `≤_U`. -/
theorem exists_separating_of_isClosed [T2Space M] {U : Opens M} (hU : IsClosed {z : U × U | C.le U z.1 z.2}) {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ U) {x y : K} (hxy : ¬ C.le U x y) : ∃ f : C(K, ℝ), (∀ a b : K, C.le U a b → f a ≤ f b) ∧ f x = 1 ∧ f y = 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : Continuous fun z : K × K => ((Set.inclusion hKU z.1, Set.inclusion hKU z.2) : U × U) :=
    ((continuous_inclusion hKU).comp continuous_fst).prodMk ((continuous_inclusion hKU).comp continuous_snd)
  obtain ⟨f, -, h1, h2, h3⟩ := Nachbin.nachbin (r := fun a b : K => C.le U a b) (hU.preimage hc) (fun a => C.le_refl (hKU a.2))
    (fun _ _ _ => C.le_trans) hxy
  exact ⟨f, h1, h2, h3⟩

/-- **If `M` is Hausdorff and locally compact and `≤` is locally closed, then `C` is determined by its clocks.** -/
theorem determinedByClocks_of_locallyClosed [T2Space M] [LocallyCompactSpace M] (hC : C.LeLocallyClosed) : C.DeterminedByClocks := by
  intro D hD V x y hxy
  have hex : ∀ p : V, ∃ U W : Opens M, ∃ K : Set M, p.1 ∈ W ∧ (W : Set M) ⊆ K ∧ K ⊆ U ∧ U ≤ V ∧ IsCompact K ∧
      IsClosed {z : U × U | C.le U z.1 z.2} := by
    intro p
    obtain ⟨U, hpU, hUV, hU⟩ := hC p V (V.isOpen.mem_nhds p.2)
    obtain ⟨K, hK, hpK, hKU⟩ := exists_compact_subset U.isOpen hpU
    exact ⟨U, ⟨interior K, isOpen_interior⟩, K, hpK, interior_subset, hKU, hUV, hK, hU⟩
  choose U W K hpW hWK hKU hUV hK hU using hex
  have h := (D.glues V (range W) (fun p hp => ⟨_, ⟨⟨p, hp⟩, rfl⟩, hpW ⟨p, hp⟩⟩) V le_rfl x y).1 hxy
  have step : ∀ a b, (∃ O ∈ range W, D.le (V ⊓ O) a b) → C.le V a b := by
    rintro a b ⟨_, ⟨p, rfl⟩, hab⟩
    have hab' : D.le (W p) a b := D.le_mono inf_le_right hab
    have ha := D.le_mem_left hab'
    have hb := D.le_mem_right hab'
    refine C.le_mono (hUV p) (by_contra fun hn => ?_)
    obtain ⟨f, hf, h1, h0⟩ := exists_separating_of_isClosed (hU p) (hK p) (hKU p) (x := ⟨a, hWK p ha⟩) (y := ⟨b, hWK p hb⟩) hn
    have hclock : C.IsClock (W p) (f ∘ Set.inclusion (hWK p)) :=
      ⟨f.continuous.comp (continuous_inclusion (hWK p)), fun c d hcd => hf _ _ (C.le_mono ((hWK p).trans (hKU p)) hcd)⟩
    have := (hD _ _ hclock).mono ⟨a, ha⟩ ⟨b, hb⟩ hab'
    have h1' : f (Set.inclusion (hWK p) ⟨a, ha⟩) = 1 := h1
    have h0' : f (Set.inclusion (hWK p) ⟨b, hb⟩) = 0 := h0
    simp only [Function.comp_apply, h1', h0'] at this
    exact absurd this (by norm_num)
  exact le_of_transGen_map (f := id) h step

end Causality

end Causal
