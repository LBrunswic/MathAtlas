import Causal.ChronalTarentin
import Causal.Cauchy
import Causal.Measure
import Causal.Morphism

/-!
# The causality of a retract

Layer 1: no metric, no model. Target `T-abs-no-splitting`. No label of ETT is certified by this file.

`N` has a causality `C`; `i : M → N` and `ρ : N → M` are continuous with `ρ ∘ i = id`. If `i ∘ ρ` preserves the relations of the
open sets `ρ⁻¹(W)`, then `M` has a causality:

> `x ≤_W y` iff `i x ≤_{ρ⁻¹W} i y`, and `x ≪_W y` iff `i x ≪_{ρ⁻¹W} i y`.

So a closed subset of a spacetime is a spacetime as soon as the ambient space retracts on it by a map which does not make a signal
faster than light. `M` is not asked to be open in `N`, nor to have the dimension of `N`.

## What is proved (no `sorry` in this file)

* `Causality.IsRetraction C i ρ`, and the causality **`IsRetraction.causality`**. Gluing: the chain given by `C` for the cover by the
  `ρ⁻¹(O)` is sent by `ρ` to a chain of `M`.
* What passes from `C` to it: push-up (`pushUp`), relations given by curves (`causallyArcConnected`), no time loop (`isCausal`),
  compact intervals (`globallyHyperbolic`, `N` Hausdorff), chronal neighbours in every open set (`chronalNeighbours`), hence
  tarentin; the time functions `T` of `N` with `T ∘ i ∘ ρ = T` (`isTimeFunction`).
* **`admissiblePast_map`**, **`admissibleFuture_map`**: the image by `ρ` of a finite measure of `N`, positive on the non-empty open
  sets and which does not charge the frontiers of the `≪`-past (`≪`-future) sets, is admissible. This is where a set `M` of variable
  dimension is no more difficult than `N`.

## SCOPE (disclosed)

* The converse, when a subset has such a retraction, is not studied.
* `IsRetraction` asks the condition for every open `W` of `M`: the gluing uses it on the members of a cover. Openness of `≪_W` does not use it.
* `IsRetraction` is about `ρ`, not about the set `i(M)`: another retraction on the same set may fail it.
* Instances: `Causal.Model.NoSplitting.Sector` (a set of variable dimension), `Causal.Model.StaticRetract` (the static spacetime of a non-expanding
  retract; a half-plane).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter MeasureTheory Relation

universe u v

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

namespace Causality

/-- `ρ : N → M` is a retraction on `i : M → N`, and `i ∘ ρ` preserves the relations of the open sets `ρ⁻¹(W)` of `N`. -/
structure IsRetraction (C : Causality N) (i : C(M, N)) (ρ : C(N, M)) : Prop where
  left_inv : ∀ x, ρ (i x) = x
  map_le : ∀ (W : Opens M) ⦃p q : N⦄, C.le (W.comap ρ) p q → C.le (W.comap ρ) (i (ρ p)) (i (ρ q))
  map_lt : ∀ (W : Opens M) ⦃p q : N⦄, C.lt (W.comap ρ) p q → C.lt (W.comap ρ) (i (ρ p)) (i (ρ q))

namespace IsRetraction

variable {C : Causality N} {i : C(M, N)} {ρ : C(N, M)}

theorem dual (h : C.IsRetraction i ρ) : C.dual.IsRetraction i ρ where
  left_inv := h.left_inv
  map_le W _ _ hpq := h.map_le W hpq
  map_lt W _ _ hpq := h.map_lt W hpq

/-- The relations of the retract. -/
def precausality (h : C.IsRetraction i ρ) : Precausality M where
  le W x y := C.le (W.comap ρ) (i x) (i y)
  lt W x y := C.lt (W.comap ρ) (i x) (i y)
  le_mem_left hxy := by simpa [h.left_inv] using C.le_mem_left hxy
  le_mem_right hxy := by simpa [h.left_inv] using C.le_mem_right hxy
  lt_mem_left hxy := by simpa [h.left_inv] using C.lt_mem_left hxy
  lt_mem_right hxy := by simpa [h.left_inv] using C.lt_mem_right hxy
  le_refl hx := C.le_refl (by simpa [h.left_inv] using hx)
  le_trans h1 h2 := C.le_trans h1 h2
  lt_trans h1 h2 := C.lt_trans h1 h2
  le_mono hUV _ _ hxy := C.le_mono (Opens.comap_mono ρ hUV) hxy
  lt_mono hUV _ _ hxy := C.lt_mono (Opens.comap_mono ρ hUV) hxy

theorem precausality_glues (h : C.IsRetraction i ρ) : h.precausality.Glues := by
  intro W S hS V hV x y
  have hS' : ∀ n ∈ W.comap ρ, ∃ O ∈ (fun O : Opens M => O.comap ρ) '' S, n ∈ O := fun n hn => by
    obtain ⟨O, hO, hnO⟩ := hS (ρ n) hn
    exact ⟨_, ⟨O, hO, rfl⟩, hnO⟩
  have key := C.glues (W.comap ρ) _ hS' (V.comap ρ) (Opens.comap_mono ρ hV) (i x) (i y)
  constructor
  · intro hxy
    have h1 := TransGen.lift (p := fun a b => ∃ O ∈ S, h.precausality.le (V ⊓ O) a b) ρ (fun a b hab => by
      obtain ⟨_, ⟨O, hO, rfl⟩, hab⟩ := hab
      exact ⟨O, hO, h.map_le (V ⊓ O) hab⟩) (key.1 hxy)
    rwa [h.left_inv, h.left_inv] at h1
  · intro hxy
    have h1 := TransGen.lift (p := fun a b => ∃ O ∈ S, h.precausality.lt (V ⊓ O) a b) ρ (fun a b hab => by
      obtain ⟨_, ⟨O, hO, rfl⟩, hab⟩ := hab
      exact ⟨O, hO, h.map_lt (V ⊓ O) hab⟩) (key.2 hxy)
    rwa [h.left_inv, h.left_inv] at h1

/-- **The causality of a retract.** -/
def causality (h : C.IsRetraction i ρ) : Causality M where
  toPrecausality := h.precausality
  le_of_lt hxy := C.le_of_lt hxy
  isOpen_lt_right U x := (C.isOpen_lt_right (U.comap ρ) (i x)).preimage i.continuous
  isOpen_lt_left U x := (C.isOpen_lt_left (U.comap ρ) (i x)).preimage i.continuous
  glues := h.precausality_glues

variable {W : Opens M} {x y : M}

theorem le_iff (h : C.IsRetraction i ρ) : h.causality.le W x y ↔ C.le (W.comap ρ) (i x) (i y) := Iff.rfl

theorem lt_iff (h : C.IsRetraction i ρ) : h.causality.lt W x y ↔ C.lt (W.comap ρ) (i x) (i y) := Iff.rfl

/-- On the whole space the relations are the induced ones. -/
theorem le_top_iff (h : C.IsRetraction i ρ) : h.causality.le ⊤ x y ↔ C.le ⊤ (i x) (i y) := Iff.rfl

theorem lt_top_iff (h : C.IsRetraction i ρ) : h.causality.lt ⊤ x y ↔ C.lt ⊤ (i x) (i y) := Iff.rfl

theorem causality_dual (h : C.IsRetraction i ρ) : h.dual.causality = h.causality.dual := rfl

theorem le_map (h : C.IsRetraction i ρ) {p q : N} (hpq : C.le (W.comap ρ) p q) : h.causality.le W (ρ p) (ρ q) :=
  h.map_le W hpq

theorem lt_map (h : C.IsRetraction i ρ) {p q : N} (hpq : C.lt (W.comap ρ) p q) : h.causality.lt W (ρ p) (ρ q) :=
  h.map_lt W hpq

/-! ### What passes to the retract -/

theorem pushUp (h : C.IsRetraction i ρ) (hP : C.PushUp) : h.causality.PushUp := by
  rw [← pushUpOn_top] at hP ⊢
  exact fun U _ x y z => hP (U.comap ρ) le_top (x := i x) (y := i y) (z := i z)

/-- The relations of the retract are given by the images by `ρ` of the curves of `N`. -/
theorem causallyArcConnected (h : C.IsRetraction i ρ) (hC : C.CausallyArcConnected) : h.causality.CausallyArcConnected := by
  intro U _ p q
  refine ⟨⟨fun hpq => ?_, fun ⟨c, hc, h0, h1⟩ => ?_⟩, ⟨fun hpq => ?_, fun ⟨c, hc, h0, h1⟩ => ?_⟩⟩
  · obtain ⟨c, hc, h0, h1⟩ := (hC (U.comap ρ) le_top (i p) (i q)).1.1 hpq
    refine ⟨fun t => ρ (c t), ⟨fun t ht => hc.mem t ht, fun t ht O hO htO => ?_⟩, by simp [h0, h.left_inv], by simp [h1, h.left_inv]⟩
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht (O.comap ρ) (Opens.comap_mono ρ hO) htO
    exact ⟨l, u, hl, hu, fun s hs s' hs' h2 h3 h4 => h.le_map (hrel s hs s' hs' h2 h3 h4)⟩
  · rw [← h0, ← h1]; exact hc.rel_of_lt h.causality.isRelFamily_le le_rfl zero_lt_one le_rfl
  · obtain ⟨c, hc, h0, h1⟩ := (hC (U.comap ρ) le_top (i p) (i q)).2.1 hpq
    refine ⟨fun t => ρ (c t), ⟨fun t ht => hc.mem t ht, fun t ht O hO htO => ?_⟩, by simp [h0, h.left_inv], by simp [h1, h.left_inv]⟩
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht (O.comap ρ) (Opens.comap_mono ρ hO) htO
    exact ⟨l, u, hl, hu, fun s hs s' hs' h2 h3 h4 => h.lt_map (hrel s hs s' hs' h2 h3 h4)⟩
  · rw [← h0, ← h1]; exact hc.rel_of_lt h.causality.isRelFamily_lt le_rfl zero_lt_one le_rfl

theorem isCausal (h : C.IsRetraction i ρ) (hC : C.IsCausal) : h.causality.IsCausal := fun x y hxy hyx => by
  have := congrArg ρ (hC (h.le_top_iff.1 hxy) (h.le_top_iff.1 hyx))
  rwa [h.left_inv, h.left_inv] at this

theorem isClosedEmbedding [T2Space N] (h : C.IsRetraction i ρ) : IsClosedEmbedding i :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap i.continuous (Function.LeftInverse.injective h.left_inv) fun S hS => by
    have : i '' S = {n | i (ρ n) = n} ∩ ρ ⁻¹' S := by
      ext n
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨congrArg i (h.left_inv x), by simpa [h.left_inv] using hx⟩
      · rintro ⟨h1, h2⟩
        exact ⟨ρ n, h2, h1⟩
    rw [this]
    exact (isClosed_eq (i.continuous.comp ρ.continuous) continuous_id).inter (hS.preimage ρ.continuous)

theorem globallyHyperbolic [T2Space N] (h : C.IsRetraction i ρ) (hC : C.GloballyHyperbolic) : h.causality.GloballyHyperbolic := by
  refine ⟨h.isCausal hC.1, fun p q => ?_⟩
  have : h.causality.diamond ⊤ p q = i ⁻¹' C.diamond ⊤ (i p) (i q) := by
    ext x
    rw [mem_diamond, mem_preimage, mem_diamond, h.le_top_iff, h.le_top_iff]
  rw [this]
  exact h.isClosedEmbedding.isCompact_preimage (hC.2 _ _)

theorem chronalFutureNeighbours (h : C.IsRetraction i ρ) (hC : C.ChronalFutureNeighbours) : h.causality.ChronalFutureNeighbours := by
  intro V v hv
  obtain ⟨p, hp, hvp⟩ := hC (V.comap ρ) (i v) (by simpa [h.left_inv] using hv)
  refine ⟨ρ p, hp, ?_⟩
  have := h.lt_map hvp
  rwa [h.left_inv] at this

theorem chronalNeighbours (h : C.IsRetraction i ρ) (hC : C.ChronalNeighbours) : h.causality.ChronalNeighbours :=
  ⟨h.dual.chronalFutureNeighbours hC.1, h.chronalFutureNeighbours hC.2⟩

/-- A time function of `N` which `i ∘ ρ` preserves is a time function of the retract. -/
theorem isTimeFunction (h : C.IsRetraction i ρ) {T : N → ℝ} (hT : C.IsTimeFunction T) (hTρ : ∀ n, T (i (ρ n)) = T n) :
    h.causality.IsTimeFunction (T ∘ i) where
  continuous := hT.continuous.comp i.continuous
  isOpenMap O hO := by
    have : (T ∘ i) '' O = T '' (ρ ⁻¹' O) := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨i x, by simpa [h.left_inv] using hx, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨ρ n, hn, hTρ n⟩
    rw [this]
    exact hT.isOpenMap _ (hO.preimage ρ.continuous)
  map_le U V hV x y hxy := hT.map_le U (V.comap ρ) (by
    ext n; change ρ n ∈ (V : Set M) ↔ _; rw [hV]; simp [hTρ]) hxy
  map_lt U V hV x y hxy := hT.map_lt U (V.comap ρ) (by
    ext n; change ρ n ∈ (V : Set M) ↔ _; rw [hV]; simp [hTρ]) hxy

end IsRetraction

/-! ### Admissible measures -/

section Measures

variable [MeasurableSpace M]

/-- With push-up and chronal past neighbours, a finite regular measure which is positive on the non-empty open sets and does not
charge the frontiers of the `I⁻(A)` is admissible in the past, if the `J⁻(p)` are closed. -/
theorem admissiblePast_of_frontier_null [FirstCountableTopology M] {D : Causality M} (hP : D.PushUp) (hZ : D.ChronalPastNeighbours) (hcaus : D.IsCausal)
    (hcl : ∀ p, IsClosed (D.Jminus ⊤ {p})) {μ : Measure M} (hreg : μ.Regular) (hfin : μ univ < ⊤)
    (hpos : ∀ O : Set M, IsOpen O → O.Nonempty → 0 < μ O) (hnull : ∀ A, μ (frontier (D.Iminus ⊤ A)) = 0) : D.AdmissiblePast μ := by
  have hmem : ∀ p, p ∈ D.Zminus := fun p U hU => by
    obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
    obtain ⟨q, hq, hqp⟩ := hZ ⟨V, hV⟩ p hpV
    exact ⟨q, Precausality.mem_Iminus_singleton.2 (D.lt_mono le_top hqp), hVU hq⟩
  refine ⟨hreg, hfin, fun p q hpq hne => ?_, fun A => ?_⟩
  · have hq : q ∈ (D.Jminus ⊤ {p})ᶜ := fun h => hne (hcaus hpq (Precausality.mem_Jminus_singleton.1 h))
    obtain ⟨z, hz1, hz2⟩ := hmem q _ ((hcl p).isOpen_compl.mem_nhds hq)
    exact (hpos _ (Causality.isOpen_Iminus.inter (hcl p).isOpen_compl) ⟨z, hz1, hz2⟩).trans_le
      (measure_mono fun w hw => ⟨Causality.Iminus_subset_Jminus hw.1, hw.2⟩)
  · refine measure_mono_null ?_ (hnull A)
    rintro x ⟨⟨a, ha, hxa⟩, hxK⟩
    have hK : D.Kminus ⊤ A = D.Iminus ⊤ A := by
      rw [Causality.Kminus_eq_biUnion, Precausality.Iminus_eq_biUnion]
      exact iUnion₂_congr fun p _ => hP.Kminus_eq_Iminus (hmem p)
    rw [hK] at hxK
    refine ⟨mem_closure_iff_nhds.2 fun U hU => ?_, by rwa [Causality.isOpen_Iminus.interior_eq]⟩
    obtain ⟨z, hz, hzU⟩ := hmem x U hU
    exact ⟨z, hzU, a, ha, hP.lt_of_lt_of_le (Precausality.mem_Iminus_singleton.1 hz) hxa⟩

namespace IsRetraction

variable {C : Causality N} {i : C(M, N)} {ρ : C(N, M)} [MeasurableSpace N] [BorelSpace N] [BorelSpace M] [FirstCountableTopology M]

omit [MeasurableSpace M] [MeasurableSpace N] [BorelSpace N] [BorelSpace M] [FirstCountableTopology M] in
/-- The inverse image by `ρ` of the frontier of `I⁻(A)` is in the frontier of a `≪`-past set of `N`. -/
theorem preimage_frontier_subset (h : C.IsRetraction i ρ) (hZ : C.ChronalPastNeighbours) (A : Set M) :
    ρ ⁻¹' frontier (h.causality.Iminus ⊤ A) ⊆ frontier (ρ ⁻¹' h.causality.Iminus ⊤ A) := by
  intro n hn
  refine ⟨mem_closure_iff_nhds.2 fun U hU => ?_, ?_⟩
  · obtain ⟨V, hVU, hV, hnV⟩ := mem_nhds_iff.1 hU
    obtain ⟨n', hn', hlt⟩ := hZ ⟨V, hV⟩ n hnV
    have h1 : h.causality.lt ⊤ (ρ n') (ρ n) := h.lt_map (C.lt_mono le_top hlt)
    obtain ⟨z, hz1, a, ha, hza⟩ := mem_closure_iff.1 hn.1 _ (h.causality.isOpen_lt_right ⊤ (ρ n')) h1
    exact ⟨n', hVU hn', a, ha, h.causality.lt_trans hz1 hza⟩
  · rw [(Causality.isOpen_Iminus.preimage ρ.continuous).interior_eq]
    intro h1
    exact hn.2 (by rwa [Causality.isOpen_Iminus.interior_eq])

/-- **An admissible measure on a retract**, for the past: the image by `ρ` of a finite measure of `N`, positive on the open sets,
null on the frontiers of the `≪`-past sets. -/
theorem admissiblePast_map (h : C.IsRetraction i ρ) (hP : C.PushUp) (hZ : C.ChronalPastNeighbours) (hcaus : C.IsCausal)
    (hcl : ∀ p, IsClosed (h.causality.Jminus ⊤ {p})) {μ : Measure N} [IsFiniteMeasure μ] (hreg : (μ.map ρ).Regular)
    (hpos : ∀ O : Set N, IsOpen O → O.Nonempty → 0 < μ O)
    (hnull : ∀ P : Set N, (∀ y ∈ P, ∀ z, C.lt ⊤ z y → z ∈ P) → μ (frontier P) = 0) : h.causality.AdmissiblePast (μ.map ρ) := by
  refine admissiblePast_of_frontier_null (h.pushUp hP) (h.dual.chronalFutureNeighbours hZ) (h.isCausal hcaus) hcl hreg
    (measure_lt_top _ _) (fun O hO ⟨x, hx⟩ => ?_) fun A => ?_
  · rw [Measure.map_apply ρ.continuous.measurable hO.measurableSet]
    exact hpos _ (hO.preimage ρ.continuous) ⟨i x, by simpa [h.left_inv] using hx⟩
  · rw [Measure.map_apply ρ.continuous.measurable isClosed_frontier.measurableSet]
    refine measure_mono_null (h.preimage_frontier_subset hZ A) (hnull _ ?_)
    rintro y ⟨a, ha, hya⟩ z hzy
    exact ⟨a, ha, h.causality.lt_trans (h.lt_map hzy) hya⟩

/-- **An admissible measure on a retract**, for the future. -/
theorem admissibleFuture_map (h : C.IsRetraction i ρ) (hP : C.PushUp) (hZ : C.ChronalFutureNeighbours) (hcaus : C.IsCausal)
    (hcl : ∀ p, IsClosed (h.causality.Jplus ⊤ {p})) {μ : Measure N} [IsFiniteMeasure μ] (hreg : (μ.map ρ).Regular)
    (hpos : ∀ O : Set N, IsOpen O → O.Nonempty → 0 < μ O)
    (hnull : ∀ P : Set N, (∀ y ∈ P, ∀ z, C.lt ⊤ y z → z ∈ P) → μ (frontier P) = 0) : h.causality.AdmissibleFuture (μ.map ρ) :=
  dual_admissiblePast.1 (h.dual.admissiblePast_map (dual_pushUp.2 hP) hZ (dual_isCausal.2 hcaus) hcl hreg hpos hnull)

end IsRetraction

end Measures

end Causality

end Causal
