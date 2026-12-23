import Causal.Morphism

/-!
# Morphisms of precausalities, and the reading of time functions by the order of `ℝ`

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). Not marked: `def:category_topological_spacetimes` — `ETT.tex:254`, `defi:fonction_temps` —
`ETT.tex:1028`.

> A time function $T$ on $M$ is a morphism of topological spacetimes
> $(M,\leq,\ll)\xrightarrow{~~T~~}(\RR,\leq,<)$. (`defi:fonction_temps`, `ETT.tex:1028`)

* **The copied predicates**, each `Causal.Precausality.X`, word for word the original:
  `StrongMorphism`, `WeakMorphism`, `LocalIsomorphism`, `IsTimeFunction`; their bridges are
  `Causality.strongMorphism_iff_toPrecausality` and `…weakMorphism…` (field by field),
  `…localIsomorphism…` and `…isTimeFunction…`.
* **`NoGluing.orderLine`** — the order of `ℝ` restricted to each open set, a precausality which does
  not glue (`NoGluing.orderLine_not_glues`, `NoGluing.OrderLine`). It is the target of
  the second reading of `defi:fonction_temps`, `Precausality.IsTimeFunctionOrder`, which therefore
  moves with it: `NoGluing.Causality.IsTimeFunctionOrder` and its three theorems.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| time function: a morphism to `(ℝ, ≤, <)` | ✓ carried, in both readings of DEC-12 |
| a causality `C` on the source | ⚠ weakened: any precausality, except in `NoGluing.Causality.isTimeFunction_iff_order` |

## SCOPE (disclosed)

* **This module imports `Causal.Morphism` only.** `Causal.Geroch` uses
  `Causality.isTimeFunctionOrder_iff`, whose statement names `orderLine`: when the old object is
  deleted, `Causal.Geroch` imports this module, so it must stay below `Causal.Geroch`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

universe u v w

variable {M : Type u} {N : Type v} {X : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]

namespace Precausality

/-! ### The predicates, copied word for word -/

/-- `def:category_topological_spacetimes`: a **strong morphism** (DEC-10). `φ` is continuous and
open, and for every open `U` of `N` it is a morphism of `𝐂` from `(φ⁻¹U, ≤_{φ⁻¹U}, ≪_{φ⁻¹U})`
to `(U, ≤_U, ≪_U)`. The open set `φ⁻¹U` is quantified as any `V` with `V = φ⁻¹U`. -/
structure StrongMorphism (P : Precausality M) (Q : Precausality N) (φ : M → N) : Prop where
  continuous : Continuous φ
  isOpenMap : IsOpenMap φ
  map_le : ∀ (U : Opens N) (V : Opens M), (V : Set M) = φ ⁻¹' U →
    ∀ ⦃x y : M⦄, P.le V x y → Q.le U (φ x) (φ y)
  map_lt : ∀ (U : Opens N) (V : Opens M), (V : Set M) = φ ⁻¹' U →
    ∀ ⦃x y : M⦄, P.lt V x y → Q.lt U (φ x) (φ y)

/-- `def:category_topological_spacetimes`: a **weak morphism**, neighbourhoods read open. -/
structure WeakMorphism (P : Precausality M) (Q : Precausality N) (φ : M → N) : Prop where
  continuous : Continuous φ
  local_mono : ∀ (x : M) (U : Opens N), φ x ∈ U → ∃ V : Opens M, x ∈ V ∧ MapsTo φ V U ∧
    (∀ ⦃y z : M⦄, P.le V y z → Q.le U (φ y) (φ z)) ∧
    (∀ ⦃y z : M⦄, P.lt V y z → Q.lt U (φ y) (φ z))

/-- A **local isomorphism** of topological spacetimes `(N, P) → (M, Q)` (`Causal.LocalIsomorphism`,
word for word): a local homeomorphism such that every point has an open neighbourhood `V` on which
`φ` is injective and matches the relations of every open `V' ⊆ V` with those of `φ(V')`. -/
def LocalIsomorphism (P : Precausality N) (Q : Precausality M) (φ : N → M) : Prop :=
  IsLocalHomeomorph φ ∧ ∀ x : N, ∃ V : Opens N, x ∈ V ∧ InjOn φ V ∧
    ∀ V' : Opens N, V' ≤ V → ∀ U : Opens M, (U : Set M) = φ '' V' → ∀ y ∈ V', ∀ z ∈ V',
      (P.le V' y z ↔ Q.le U (φ y) (φ z)) ∧ (P.lt V' y z ↔ Q.lt U (φ y) (φ z))

/-- `Causality.IsTimeFunction` (`defi:fonction_temps`, DEC-10): a strong morphism to the timelike
line `(ℝ, ≤, <)`. -/
def IsTimeFunction (P : Precausality M) (T : M → ℝ) : Prop :=
  P.StrongMorphism timelikeLine.toPrecausality T

variable {P : Precausality M} {Q : Precausality N} {R : Precausality X} {φ : M → N} {ψ : N → X}

/-! ### First consequences -/

namespace StrongMorphism

/-- A strong morphism maps the relations of every open `V` with `φ(V) ⊆ U` into those of `U`. -/
theorem le_of_mapsTo (h : StrongMorphism P Q φ) {U : Opens N} {V : Opens M}
    (hV : MapsTo φ V U) {x y : M} (hxy : P.le V x y) : Q.le U (φ x) (φ y) :=
  h.map_le U (preimageOpens h.continuous U) rfl
    (P.le_mono (show V ≤ preimageOpens h.continuous U from hV) hxy)

theorem lt_of_mapsTo (h : StrongMorphism P Q φ) {U : Opens N} {V : Opens M}
    (hV : MapsTo φ V U) {x y : M} (hxy : P.lt V x y) : Q.lt U (φ x) (φ y) :=
  h.map_lt U (preimageOpens h.continuous U) rfl
    (P.lt_mono (show V ≤ preimageOpens h.continuous U from hV) hxy)

/-- The identity is a strong morphism. -/
protected theorem id : StrongMorphism P P id where
  continuous := continuous_id
  isOpenMap := IsOpenMap.id
  map_le U V hV _ _ hxy := by
    have : V = U := SetLike.coe_injective hV
    subst this; exact hxy
  map_lt U V hV _ _ hxy := by
    have : V = U := SetLike.coe_injective hV
    subst this; exact hxy

/-- Strong morphisms compose. -/
theorem comp (hψ : StrongMorphism Q R ψ) (hφ : StrongMorphism P Q φ) :
    StrongMorphism P R (ψ ∘ φ) where
  continuous := hψ.continuous.comp hφ.continuous
  isOpenMap := hψ.isOpenMap.comp hφ.isOpenMap
  map_le W V hV _ _ hxy :=
    hψ.map_le W (preimageOpens hψ.continuous W) rfl
      (hφ.map_le (preimageOpens hψ.continuous W) V hV hxy)
  map_lt W V hV _ _ hxy :=
    hψ.map_lt W (preimageOpens hψ.continuous W) rfl
      (hφ.map_lt (preimageOpens hψ.continuous W) V hV hxy)

end StrongMorphism

end Precausality

/-! ### The bridges -/

namespace Causality

variable (C : Causality M) (D : Causality N) (φ : M → N)

theorem strongMorphism_iff_toPrecausality :
    Causal.StrongMorphism C D φ ↔ C.toPrecausality.StrongMorphism D.toPrecausality φ :=
  ⟨fun h => ⟨h.continuous, h.isOpenMap, h.map_le, h.map_lt⟩,
    fun h => ⟨h.continuous, h.isOpenMap, h.map_le, h.map_lt⟩⟩

theorem weakMorphism_iff_toPrecausality :
    Causal.WeakMorphism C D φ ↔ C.toPrecausality.WeakMorphism D.toPrecausality φ :=
  ⟨fun h => ⟨h.continuous, h.local_mono⟩, fun h => ⟨h.continuous, h.local_mono⟩⟩

theorem localIsomorphism_iff_toPrecausality :
    Causal.LocalIsomorphism C D φ ↔ C.toPrecausality.LocalIsomorphism D.toPrecausality φ := Iff.rfl

theorem isTimeFunction_iff_toPrecausality (T : M → ℝ) :
    C.IsTimeFunction T ↔ C.toPrecausality.IsTimeFunction T :=
  C.strongMorphism_iff_toPrecausality timelikeLine T

end Causality

/-! ### The order of `ℝ` on each open set, and the time functions it reads -/

namespace NoGluing

/-- The order of `ℝ`, restricted to each open set: reading (b) of DEC-12, alternative. A precausality
with an open chronology which does not glue (`NoGluing.OrderLine`). -/
def orderLine : Precausality ℝ where
  le U x y := x ≤ y ∧ x ∈ U ∧ y ∈ U
  lt U x y := x < y ∧ x ∈ U ∧ y ∈ U
  le_mem_left h := h.2.1
  le_mem_right h := h.2.2
  lt_mem_left h := h.2.1
  lt_mem_right h := h.2.2
  le_refl hx := ⟨le_rfl, hx, hx⟩
  le_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1, h₂.2.2⟩
  lt_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1, h₂.2.2⟩
  le_mono h _ _ h' := ⟨h'.1, h h'.2.1, h h'.2.2⟩
  lt_mono h _ _ h' := ⟨h'.1, h h'.2.1, h h'.2.2⟩

end NoGluing

/-- `defi:fonction_temps`, reading (b) alternative: a strong morphism to `NoGluing.orderLine`. -/
def Precausality.IsTimeFunctionOrder (P : Precausality M) (T : M → ℝ) : Prop :=
  P.StrongMorphism NoGluing.orderLine T

namespace Precausality

variable {P : Precausality M} {T : M → ℝ} {V W : Opens M} {x y : M}

/-- If `x ≤_V y` and `T(V) ⊂ O`, the segment `[T x, T y]` lies in `O`. -/
theorem IsTimeFunction.Icc_subset (h : P.IsTimeFunction T) {O : Opens ℝ} (hV : MapsTo T V O)
    (hxy : P.le V x y) : Icc (T x) (T y) ⊆ O :=
  (StrongMorphism.le_of_mapsTo h hV hxy).2

/-- A time function is a time function in the reading of the order (`orderLine`). -/
theorem IsTimeFunction.isTimeFunctionOrder (h : P.IsTimeFunction T) : P.IsTimeFunctionOrder T where
  continuous := StrongMorphism.continuous h
  isOpenMap := StrongMorphism.isOpenMap h
  map_le O V hV _ _ hxy := by
    have := StrongMorphism.map_le h O V hV hxy
    exact ⟨this.1, this.2 (left_mem_Icc.2 this.1), this.2 (right_mem_Icc.2 this.1)⟩
  map_lt O V hV _ _ hxy := by
    have := StrongMorphism.map_lt h O V hV hxy
    exact ⟨this.1, this.2 (left_mem_Icc.2 this.1.le), this.2 (right_mem_Icc.2 this.1.le)⟩

/-- In the reading of the order, a time function is a continuous open map, non-decreasing for
`≤_M` and increasing for `≪_M`. -/
theorem isTimeFunctionOrder_iff : P.IsTimeFunctionOrder T ↔ Continuous T ∧ IsOpenMap T ∧
    (∀ x y, P.le ⊤ x y → T x ≤ T y) ∧ (∀ x y, P.lt ⊤ x y → T x < T y) := by
  constructor
  · intro h
    exact ⟨h.continuous, h.isOpenMap,
      fun _ _ hxy => (h.map_le ⊤ ⊤ rfl hxy).1, fun _ _ hxy => (h.map_lt ⊤ ⊤ rfl hxy).1⟩
  · rintro ⟨hc, ho, hle, hlt⟩
    refine ⟨hc, ho, fun O V hV x y hxy => ?_, fun O V hV x y hxy => ?_⟩
    · have hx : T x ∈ O := by
        have := P.le_mem_left hxy; rw [← SetLike.mem_coe, hV] at this; exact this
      have hy : T y ∈ O := by
        have := P.le_mem_right hxy; rw [← SetLike.mem_coe, hV] at this; exact this
      exact ⟨hle x y (P.le_mono le_top hxy), hx, hy⟩
    · have hx : T x ∈ O := by
        have := P.lt_mem_left hxy; rw [← SetLike.mem_coe, hV] at this; exact this
      have hy : T y ∈ O := by
        have := P.lt_mem_right hxy; rw [← SetLike.mem_coe, hV] at this; exact this
      exact ⟨hlt x y (P.lt_mono le_top hxy), hx, hy⟩

end Precausality

namespace NoGluing

variable {C : Causality M} {T : M → ℝ}

/-- `Causality.IsTimeFunctionOrder`, restated: its target `orderLine` is a precausality. -/
def Causality.IsTimeFunctionOrder (C : Causality M) (T : M → ℝ) : Prop :=
  C.toPrecausality.IsTimeFunctionOrder T

/-- A time function is a time function in the reading of the order (`orderLine`). -/
theorem Causality.IsTimeFunction.isTimeFunctionOrder (h : C.IsTimeFunction T) :
    Causality.IsTimeFunctionOrder C T :=
  Precausality.IsTimeFunction.isTimeFunctionOrder ((C.isTimeFunction_iff_toPrecausality T).1 h)

/-- In the reading of the order, a time function is a continuous open map, non-decreasing for
`≤_M` and increasing for `≪_M`. -/
theorem Causality.isTimeFunctionOrder_iff : Causality.IsTimeFunctionOrder C T ↔
    Continuous T ∧ IsOpenMap T ∧ (∀ x y, C.le ⊤ x y → T x ≤ T y) ∧
      (∀ x y, C.lt ⊤ x y → T x < T y) :=
  Precausality.isTimeFunctionOrder_iff

/-- **The two readings (b) agree on a causally arc-connected spacetime.** -/
theorem Causality.isTimeFunction_iff_order (hC : C.CausallyArcConnected) :
    C.IsTimeFunction T ↔ Causality.IsTimeFunctionOrder C T := by
  refine ⟨Causality.IsTimeFunction.isTimeFunctionOrder, fun h => ?_⟩
  obtain ⟨hc, ho, hle, hlt⟩ := Causality.isTimeFunctionOrder_iff.1 h
  refine ⟨hc, ho, fun O V hV x y hxy => ?_, fun O V hV x y hxy => ?_⟩
  · have hmaps : MapsTo T V O := fun p hp => by
      have : p ∈ T ⁻¹' O := by rw [← hV]; exact hp
      exact this
    obtain ⟨c, hcV, rfl, rfl⟩ := ((hC V le_top _ _).1).1 hxy
    exact ⟨hle _ _ (C.le_mono le_top hxy), Causality.Icc_subset_of_curveOn C.isRelFamily_le hc hcV hmaps⟩
  · have hmaps : MapsTo T V O := fun p hp => by
      have : p ∈ T ⁻¹' O := by rw [← hV]; exact hp
      exact this
    obtain ⟨c, hcV, rfl, rfl⟩ := ((hC V le_top _ _).2).1 hxy
    exact ⟨hlt _ _ (C.lt_mono le_top hxy), Causality.Icc_subset_of_curveOn C.isRelFamily_lt hc hcV hmaps⟩

end NoGluing

end Causal
