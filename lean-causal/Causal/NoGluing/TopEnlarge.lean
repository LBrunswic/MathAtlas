import Causal.GluingGeneric.GX
import Causal.GluingModels.Tools
import Causal.NoGluing.Basic
import Causal.NoGluing.Restriction

/-!
# The relation of `M` enlarged to all pairs: two constructors of precausalities, and when they glue

Programme target `T-abs-gluing-retype-constructions` (DEC-167, DEC-309;
`lean-causal/docs/GLUING-DESIGN.md`, §§ 3–4, step 2). Not marked: `prop:GX_espace_temps_topo` —
`ETT.tex:589`. ETT-layer imports only, no model, no metric notion. It restates, on precausalities,
every theorem of `Causal.GXStructure`, `Causal.SFATransfer` and `Causal.GluingModels.Tools` on the
constructors `Causal.Causality.topEnlarge` and `Causal.SFATransfer.topTotal`.

> Let $(G,X)$ be an analytic structure and let $(M,\A)$ be a $(G,X)$-manifold. If $X$ is a
> causally arc-connected Baire topological spacetime on which $G$ acts by morphisms of topological
> spacetimes, then $M$ admits a unique topological spacetime structure such that for every chart
> (`prop:GX_espace_temps_topo`, `ETT.tex:589`)

* **`Precausality.topEnlarge`** — the relations of `P`, with every pair causally related in `M`
  itself; **`NoGluing.SFATransfer.topTotal`** — the same with every pair chronologically related in
  `M` too. Both keep an open chronology (`topEnlarge_openChronology`, `topTotal_openChronology`).
* **When they glue**, on a `T1` space: `topEnlarge P` glues iff `P` glues and already relates every
  pair in `M`, that is iff nothing was enlarged (`Precausality.topEnlarge_glues_iff`); for
  `topTotal P` the same with both relations, on a space with two points
  (`topTotal_glues_iff`; on a space with at most one point every precausality glues,
  `topTotal_glues_of_subsingleton`). The refutations on `M` are
  `Precausality.topEnlarge_not_absolutelyMinimal` and `topTotal_not_absolutelyMinimal`.
* **Uniqueness over the maximal atlas needs gluing** (DEC-309): `GX_maximal_not_unique`, whose
  gluing half is `GX_maximal_twoLines`, on causalities.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `topEnlarge`, `topTotal`: `C` a causality | ⚠ weakened: any precausality; the open chronology is a theorem |
| `topEnlarge_not_absolutelyMinimal`: `x ≠ y` | ⚠ dropped in `Precausality.topEnlarge_not_absolutelyMinimal`: `¬ x ≤_M y` gives it |
| `GX_maximal_not_unique`: the second causality | ⚠ restated: a precausality with `OpenChronology`, without `Glues` |

## SCOPE (disclosed)

* **`GX_maximal_not_unique` is split** (GLUING-DESIGN § 4, step 2). The gluing half,
  `GX_maximal_twoLines`, is stated on `Causality` and says that the natural causality of `ℝ ⊔ ℝ`
  glues and is the only absolutely minimal one. The other half keeps that causality in its statement,
  because what fails is the uniqueness: the two agree on every chart of the maximal atlas.
* `Causal.SFATransfer.chartIso_restrOpen_refl` is about any causality and is not restated.
* The instance of `topTotal` at `E₀` needs a model: `Causal.NoGluing.TopEnlargeE0`. The
  instance of `topEnlarge` under DEC-25 needs `Causal.Remarks.MassADEC25`, which imports the port:
  `Causal.NoGluing.TopEnlargeMassADEC25`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

universe u v

variable {M : Type u} [TopologicalSpace M]

namespace Precausality

/-! ### Every pair causally related in `M` -/

/-- The precausality `P` with the causal relation of `M` itself enlarged to all pairs; the relations
of the open sets `U ≠ M`, and the chronological relation of `M`, are those of `P`. It keeps an open
chronology (`topEnlarge_openChronology`), and on a `T1` space it glues only when nothing was enlarged
(`topEnlarge_glues_iff`). -/
def topEnlarge (P : Precausality M) : Precausality M where
  le U x y := U = ⊤ ∨ P.le U x y
  lt := P.lt
  le_mem_left := by
    rintro U x y (rfl | h)
    · trivial
    · exact P.le_mem_left h
  le_mem_right := by
    rintro U x y (rfl | h)
    · trivial
    · exact P.le_mem_right h
  lt_mem_left h := P.lt_mem_left h
  lt_mem_right h := P.lt_mem_right h
  le_refl hx := Or.inr (P.le_refl hx)
  le_trans := by
    rintro U x y z (rfl | h₁) h₂
    · exact Or.inl rfl
    · rcases h₂ with rfl | h₂
      · exact Or.inl rfl
      · exact Or.inr (P.le_trans h₁ h₂)
  lt_trans h₁ h₂ := P.lt_trans h₁ h₂
  le_mono := by
    rintro U V hVU x y (rfl | h)
    · exact Or.inl (top_le_iff.1 hVU)
    · exact Or.inr (P.le_mono hVU h)
  lt_mono hVU _ _ h := P.lt_mono hVU h

variable {P : Precausality M} {x y : M}

theorem topEnlarge_openChronology (h : P.OpenChronology) : P.topEnlarge.OpenChronology where
  le_of_lt h' := Or.inr (h.le_of_lt h')
  isOpen_lt_right := h.isOpen_lt_right
  isOpen_lt_left := h.isOpen_lt_left

/-- On the open sets other than `M`, `topEnlarge P` is `P`. -/
theorem topEnlarge_agree (P : Precausality M) {U : Opens M} (hU : U ≠ ⊤) (x y : M) :
    (P.topEnlarge.le U x y ↔ P.le U x y) ∧ (P.topEnlarge.lt U x y ↔ P.lt U x y) :=
  ⟨⟨fun h => (show U = ⊤ ∨ P.le U x y from h).resolve_left hU, Or.inr⟩, Iff.rfl⟩

/-! ### Gluing -/

/-- Over a cover by open sets different from `⊤`, a chain of links which are `r`-links is an
`r`-relation on `M`, for a transitive monotone family `r` (`IsRelFamily`): the common step of the two
refutations. -/
theorem rel_top_of_chain_ne_top {r r' : Opens M → M → M → Prop} (hr' : IsRelFamily r')
    {S : Set (Opens M)} (hS : ∀ O ∈ S, O ≠ ⊤)
    (hr : ∀ {N : Opens M} {a b : M}, N ≠ ⊤ → r N a b → r' N a b)
    (h : TransGen (fun a b => ∃ O ∈ S, r (⊤ ⊓ O) a b) x y) : r' ⊤ x y := by
  have link : ∀ a b, (∃ O ∈ S, r (⊤ ⊓ O) a b) → r' ⊤ a b := by
    rintro a b ⟨O, hO, hab⟩
    rw [top_inf_eq] at hab
    exact hr'.mono le_top (hr (hS O hO) hab)
  induction h with
  | single hab => exact link _ _ hab
  | tail _ hbc ih => exact hr'.trans ih (link _ _ hbc)

/-- **`topEnlarge P` is not absolutely minimal** on a `T1` space, as soon as `P` does not relate some
pair in `M` (the pair is then of two distinct points). -/
theorem topEnlarge_not_absolutelyMinimal [T1Space M] (hxy : ¬ P.le ⊤ x y) :
    ¬ P.topEnlarge.AbsolutelyMinimal := by
  intro h
  have hne : x ≠ y := by
    rintro rfl
    exact hxy (P.le_refl trivial)
  obtain ⟨hS, hS'⟩ := GluingModels.pairCover (M := M) hne
  have hc := ((Precausality.absolutelyMinimal_iff.1 h) _ hS ⊤ le_rfl x y).1 (Or.inl rfl)
  exact hxy (rel_top_of_chain_ne_top P.isRelFamily_le hS' (fun hN hab => hab.resolve_left hN) hc)

/-- **`topEnlarge P` does not glue** on a `T1` space, as soon as `P` does not relate some pair in
`M`. -/
theorem topEnlarge_not_glues [T1Space M] (hxy : ¬ P.le ⊤ x y) : ¬ P.topEnlarge.Glues :=
  not_glues_of_not_absolutelyMinimal (topEnlarge_not_absolutelyMinimal hxy)

/-- When `P` relates every pair in `M`, nothing is enlarged. -/
theorem topEnlarge_eq_self (h : ∀ x y, P.le ⊤ x y) : P.topEnlarge = P := by
  have hle : P.topEnlarge.le = P.le := by
    funext U x y
    refine propext ⟨?_, Or.inr⟩
    rintro (rfl | h')
    · exact h x y
    · exact h'
  cases P
  simp only [topEnlarge] at hle ⊢
  congr

/-- **The exact condition**: on a `T1` space `topEnlarge P` glues iff `P` glues and relates every pair
in `M`. -/
theorem topEnlarge_glues_iff [T1Space M] :
    P.topEnlarge.Glues ↔ P.Glues ∧ ∀ x y, P.le ⊤ x y := by
  constructor
  · intro h
    have ht : ∀ x y, P.le ⊤ x y := fun x y => by
      by_contra hxy
      exact topEnlarge_not_glues hxy h
    exact ⟨by rwa [topEnlarge_eq_self ht] at h, ht⟩
  · rintro ⟨h, ht⟩
    rwa [topEnlarge_eq_self ht]

end Precausality

namespace NoGluing

/-! ### Every pair causally and chronologically related in `M` -/

namespace SFATransfer

/-- **`P` with every pair related at `M`**: the relations of every open set `U ≠ M` are those of
`P`; at `U = M` every pair is causally and chronologically related. A precausality, with an open
chronology when `P` has one (`topTotal_openChronology`). -/
def topTotal (P : Precausality M) : Precausality M where
  le U x y := U = ⊤ ∨ P.le U x y
  lt U x y := U = ⊤ ∨ P.lt U x y
  le_mem_left {U x y} h := by
    rcases h with rfl | h
    · trivial
    · exact P.le_mem_left h
  le_mem_right {U x y} h := by
    rcases h with rfl | h
    · trivial
    · exact P.le_mem_right h
  lt_mem_left {U x y} h := by
    rcases h with rfl | h
    · trivial
    · exact P.lt_mem_left h
  lt_mem_right {U x y} h := by
    rcases h with rfl | h
    · trivial
    · exact P.lt_mem_right h
  le_refl hx := Or.inr (P.le_refl hx)
  le_trans {U x y z} h₁ h₂ := by
    rcases h₁ with h | h₁
    · exact Or.inl h
    · rcases h₂ with h | h₂
      · exact Or.inl h
      · exact Or.inr (P.le_trans h₁ h₂)
  lt_trans {U x y z} h₁ h₂ := by
    rcases h₁ with h | h₁
    · exact Or.inl h
    · rcases h₂ with h | h₂
      · exact Or.inl h
      · exact Or.inr (P.lt_trans h₁ h₂)
  le_mono {U V} hVU {x y} h := by
    rcases h with rfl | h
    · exact Or.inl (top_le_iff.1 hVU)
    · exact Or.inr (P.le_mono hVU h)
  lt_mono {U V} hVU {x y} h := by
    rcases h with rfl | h
    · exact Or.inl (top_le_iff.1 hVU)
    · exact Or.inr (P.lt_mono hVU h)

variable {P : Precausality M} {U : Opens M} {x y : M}

theorem topTotal_openChronology (h : P.OpenChronology) : (topTotal P).OpenChronology where
  le_of_lt h' := h'.imp id h.le_of_lt
  isOpen_lt_right U x := by
    show IsOpen ({_y | U = ⊤} ∪ {y | P.lt U x y})
    exact isOpen_const.union (h.isOpen_lt_right U x)
  isOpen_lt_left U x := by
    show IsOpen ({_y | U = ⊤} ∪ {y | P.lt U y x})
    exact isOpen_const.union (h.isOpen_lt_left U x)

theorem topTotal_le_iff (hU : U ≠ ⊤) : (topTotal P).le U x y ↔ P.le U x y := or_iff_right hU

theorem topTotal_lt_iff (hU : U ≠ ⊤) : (topTotal P).lt U x y ↔ P.lt U x y := or_iff_right hU

/-- A chart whose source is not all of `M` is an isomorphism for `topTotal P` as soon as it is one
for `P`. -/
theorem chartIso_topTotal {Y : Type v} [TopologicalSpace Y] {Q : Precausality Y}
    {e : OpenPartialHomeomorph M Y} (h : P.ChartIso Q e) (hs : chartSource e ≠ ⊤) :
    (topTotal P).ChartIso Q e := by
  intro V hV a ha b hb
  have hV' : V ≠ ⊤ := fun h' => hs (top_le_iff.1 (h' ▸ hV))
  rw [topTotal_le_iff hV', topTotal_lt_iff hV']
  exact h V hV a ha b hb

/-- Every point is strongly tarentin in the past for `topTotal P`. -/
theorem topTotal_mem_Zminus (P : Precausality M) (p : M) : p ∈ (topTotal P).Zminus :=
  fun _ hU => ⟨p, Precausality.mem_Iminus_singleton.2 (Or.inl rfl), mem_of_mem_nhds hU⟩

/-- Every point is strongly tarentin in the future for `topTotal P`. -/
theorem topTotal_mem_Zplus (P : Precausality M) (p : M) : p ∈ (topTotal P).Zplus :=
  fun _ hU => ⟨p, Precausality.mem_Iplus_singleton.2 (Or.inl rfl), mem_of_mem_nhds hU⟩

/-- `topTotal P` is tarentin: every diamond of `M` is `M`. -/
theorem topTotal_tarentin (P : Precausality M) : (topTotal P).Tarentin := by
  intro x U hU
  refine ⟨x, mem_of_mem_nhds hU, x, mem_of_mem_nhds hU, ?_⟩
  have : (topTotal P).diamond ⊤ x x = univ :=
    eq_univ_of_forall fun _ => Precausality.mem_diamond.2 ⟨Or.inl rfl, Or.inl rfl⟩
  rw [Precausality.openDiamond, this, interior_univ]
  trivial

/-! ### Gluing -/

/-- **`topTotal P` is not absolutely minimal** on a `T1` space, as soon as `P` does not relate some
pair causally in `M`. -/
theorem topTotal_not_absolutelyMinimal [T1Space M] (hxy : ¬ P.le ⊤ x y) :
    ¬ (topTotal P).AbsolutelyMinimal := by
  intro h
  have hne : x ≠ y := by
    rintro rfl
    exact hxy (P.le_refl trivial)
  obtain ⟨hS, hS'⟩ := GluingModels.pairCover (M := M) hne
  have hc := ((Precausality.absolutelyMinimal_iff.1 h) _ hS ⊤ le_rfl x y).1 (Or.inl rfl)
  exact hxy (Precausality.rel_top_of_chain_ne_top P.isRelFamily_le hS'
    (fun hN hab => hab.resolve_left hN) hc)

/-- **`topTotal P` is not absolutely minimal** on a `T1` space with two points, as soon as `P` does
not relate some pair, or some point to itself, chronologically in `M`. -/
theorem topTotal_not_absolutelyMinimal_of_not_lt [T1Space M] [Nontrivial M] (hxy : ¬ P.lt ⊤ x y) :
    ¬ (topTotal P).AbsolutelyMinimal := by
  intro h
  obtain ⟨z, hz⟩ := exists_ne x
  obtain ⟨hS, hS'⟩ := GluingModels.pairCover (M := M) hz
  have hc := ((Precausality.absolutelyMinimal_iff.1 h) _ hS ⊤ le_rfl x y).2 (Or.inl rfl)
  exact hxy (Precausality.rel_top_of_chain_ne_top P.isRelFamily_lt hS'
    (fun hN hab => hab.resolve_left hN) hc)

/-- **`topTotal P` does not glue** on a `T1` space, as soon as `P` does not relate some pair causally
in `M`. -/
theorem topTotal_not_glues [T1Space M] (hxy : ¬ P.le ⊤ x y) : ¬ (topTotal P).Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal (topTotal_not_absolutelyMinimal hxy)

/-- When `P` relates every pair in `M`, causally and chronologically, nothing is enlarged. -/
theorem topTotal_eq_self (h : ∀ x y, P.le ⊤ x y) (h' : ∀ x y, P.lt ⊤ x y) : topTotal P = P := by
  have hle : (topTotal P).le = P.le := by
    funext U x y
    refine propext ⟨?_, Or.inr⟩
    rintro (rfl | hU)
    · exact h x y
    · exact hU
  have hlt : (topTotal P).lt = P.lt := by
    funext U x y
    refine propext ⟨?_, Or.inr⟩
    rintro (rfl | hU)
    · exact h' x y
    · exact hU
  cases P
  simp only [topTotal] at hle hlt ⊢
  congr

/-- **The exact condition**: on a `T1` space with two points `topTotal P` glues iff `P` glues and
relates every pair in `M`, causally and chronologically. -/
theorem topTotal_glues_iff [T1Space M] [Nontrivial M] :
    (topTotal P).Glues ↔ P.Glues ∧ (∀ x y, P.le ⊤ x y) ∧ ∀ x y, P.lt ⊤ x y := by
  constructor
  · intro h
    have ht : ∀ x y, P.le ⊤ x y := fun x y => by
      by_contra hxy
      exact topTotal_not_glues hxy h
    have ht' : ∀ x y, P.lt ⊤ x y := fun x y => by
      by_contra hxy
      exact Precausality.not_glues_of_not_absolutelyMinimal
        (topTotal_not_absolutelyMinimal_of_not_lt hxy) h
    exact ⟨by rwa [topTotal_eq_self ht ht'] at h, ht, ht'⟩
  · rintro ⟨h, ht, ht'⟩
    rwa [topTotal_eq_self ht ht']

/-- On a space with at most one point `topTotal P` glues, as every precausality does. -/
theorem topTotal_glues_of_subsingleton [Subsingleton M] : (topTotal P).Glues :=
  Precausality.absolutelyMinimalOn_of_subsingleton _

end SFATransfer

/-- `Causal.GluingModels.topEnlarge_not_absolutelyMinimal`, on precausalities. The hypothesis `x ≠ y`
follows from the other one (`Precausality.topEnlarge_not_absolutelyMinimal`). -/
theorem GluingModels.topEnlarge_not_absolutelyMinimal [T1Space M] {P : Precausality M} {x y : M}
    (_hne : x ≠ y) (hxy : ¬ P.le ⊤ x y) : ¬ P.topEnlarge.AbsolutelyMinimal :=
  Precausality.topEnlarge_not_absolutelyMinimal hxy

/-- `Causal.GluingModels.topTotal_not_absolutelyMinimal`, on precausalities. The hypothesis `x ≠ y`
follows from the other one (`SFATransfer.topTotal_not_absolutelyMinimal`). -/
theorem GluingModels.topTotal_not_absolutelyMinimal [T1Space M] {P : Precausality M} {x y : M}
    (_hne : x ≠ y) (hxy : ¬ P.le ⊤ x y) : ¬ (SFATransfer.topTotal P).AbsolutelyMinimal :=
  SFATransfer.topTotal_not_absolutelyMinimal hxy

/-! ### `prop:GX_espace_temps_topo`: uniqueness over the maximal atlas needs gluing -/

section TwoLines

attribute [local instance] continuousConstSMul_multiplicative_real

/-- **The gluing half of `GX_maximal_not_unique`, on causalities.** `ℝ ⊔ ℝ`, a `(G,X)`-manifold for
the translations of the causally arc-connected timelike line, carries a causality making every chart
of its maximal atlas an isomorphism; it glues, and it is the only absolutely minimal one. No chart of
that atlas covers `ℝ ⊔ ℝ`. -/
theorem GX_maximal_twoLines :
    @HasGroupoid ℝ _ (ℝ ⊕ ℝ) _ twoLinesAtlas (gxGroupoid (Multiplicative ℝ) ℝ) ∧
      (∀ e ∈ @StructureGroupoid.maximalAtlas ℝ (ℝ ⊕ ℝ) _ _ twoLinesAtlas
        (gxGroupoid (Multiplicative ℝ) ℝ), e.source ≠ univ) ∧
      ∃ C : Causality (ℝ ⊕ ℝ), C.toPrecausality.Glues ∧ C.AbsolutelyMinimal ∧
        (∀ e ∈ @StructureGroupoid.maximalAtlas ℝ (ℝ ⊕ ℝ) _ _ twoLinesAtlas
          (gxGroupoid (Multiplicative ℝ) ℝ), ChartIso C timelikeLine e) ∧
        ∀ C' : Causality (ℝ ⊕ ℝ), (∀ e ∈ @StructureGroupoid.maximalAtlas ℝ (ℝ ⊕ ℝ) _ _ twoLinesAtlas
          (gxGroupoid (Multiplicative ℝ) ℝ), ChartIso C' timelikeLine e) →
          C'.AbsolutelyMinimal → C' = C := by
  letI := twoLinesAtlas
  haveI := twoLinesAtlas_hasGroupoid
  obtain ⟨C, hC, hmin, huniq⟩ := existsUnique_causality_GX_absolutelyMinimalOn_all (M := ℝ ⊕ ℝ)
    (G := Multiplicative ℝ) timelikeLine timelikeLine_causallyArcConnected
    timelikeLine_strongMorphism_translation
  exact ⟨twoLinesAtlas_hasGroupoid, fun e he => twoLines_source_ne_univ he, C, hmin,
    Precausality.absolutelyMinimal_iff.2 (hmin ⊤), hC, huniq⟩

/-- **Uniqueness fails over the maximal atlas without gluing.** On `ℝ ⊔ ℝ`, a `(G,X)`-manifold for the
translations of the causally arc-connected timelike line, the natural causality `C`
(`GX_maximal_twoLines`), which glues, and a distinct precausality `P` with an open chronology, which
does not, both make every chart of the MAXIMAL atlas an isomorphism: `P` is `C` with `≤_M` enlarged to
all pairs. No chart of the maximal atlas covers `ℝ ⊔ ℝ`, which is what lets `≤_M` vary (compare
`existsUnique_causality_GX_of_covering_chart`). -/
theorem GX_maximal_not_unique :
    @HasGroupoid ℝ _ (ℝ ⊕ ℝ) _ twoLinesAtlas (gxGroupoid (Multiplicative ℝ) ℝ) ∧
      (∀ e ∈ @StructureGroupoid.maximalAtlas ℝ (ℝ ⊕ ℝ) _ _ twoLinesAtlas
        (gxGroupoid (Multiplicative ℝ) ℝ), e.source ≠ univ) ∧
      ∃ (C : Causality (ℝ ⊕ ℝ)) (P : Precausality (ℝ ⊕ ℝ)), P.OpenChronology ∧
        C.toPrecausality ≠ P ∧ C.AbsolutelyMinimal ∧ ¬ P.AbsolutelyMinimal ∧
        C.toPrecausality.Glues ∧ ¬ P.Glues ∧
        ∀ e ∈ @StructureGroupoid.maximalAtlas ℝ (ℝ ⊕ ℝ) _ _ twoLinesAtlas
          (gxGroupoid (Multiplicative ℝ) ℝ),
          ChartIso C timelikeLine e ∧ P.ChartIso timelikeLine.toPrecausality e := by
  letI := twoLinesAtlas
  haveI := twoLinesAtlas_hasGroupoid
  obtain ⟨hG, hne, C, hglue, hmin, hC, -⟩ := GX_maximal_twoLines
  have hC' : ∀ e ∈ (gxGroupoid (Multiplicative ℝ) ℝ).maximalAtlas (ℝ ⊕ ℝ),
      C.toPrecausality.topEnlarge.ChartIso timelikeLine.toPrecausality e := by
    intro e he V hV x hx y hy
    obtain ⟨h₁, h₂⟩ := C.toPrecausality.topEnlarge_agree (U := V) (by
      rintro rfl
      exact twoLines_source_ne_univ he
        (eq_univ_of_forall fun p => hV (show p ∈ (⊤ : Opens _) from trivial))) x y
    rw [h₁, h₂]
    exact hC e he V hV x hx y hy
  have hnot : ¬ C.toPrecausality.le ⊤ (Sum.inl 1) (Sum.inl 0) :=
    twoLines_not_le (fun e he => hC e ((gxGroupoid _ ℝ).subset_maximalAtlas he)) hmin
  have hnmin := Precausality.topEnlarge_not_absolutelyMinimal hnot
  refine ⟨hG, hne, C, C.toPrecausality.topEnlarge,
    Precausality.topEnlarge_openChronology C.openChronology, fun h => ?_, hmin, hnmin, hglue,
    Precausality.not_glues_of_not_absolutelyMinimal hnmin, fun e he => ⟨hC e he, hC' e he⟩⟩
  exact hnmin (h ▸ hmin)

end TwoLines

end NoGluing

end Causal
