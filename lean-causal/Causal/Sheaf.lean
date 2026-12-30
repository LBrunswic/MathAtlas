import Causal.GluingGeneric.GX
import Causal.LocalOfOpens
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The causalities on the open sets of a space form a sheaf

Target `T-abs-causality-sheaf`, part (a); layer 1: no model, no metric. **No label is marked.** It is
Theorem `thm:gluing` of the lecture notes `lectures/ett` (Chapter 1):

> The presheaf $\mathcal C$ is a sheaf: for every open set $W$ of $M$, and every family $(O_i)_{i\in I}$ of
> open sets of $M$ with $\bigcup_{i\in I}O_i=W$, (1) *(uniqueness)* […] (2) *(gluing)* […]

A causality is `Causal.Causality`: the sheaf clause of `defi:causalite` (`ETT.tex`) is read with gluing
(DEC-167), on every open set (DEC-308). Without this axiom uniqueness is false: two different
precausalities on `ℝ` can agree near every point (`localIsomorphism_not_unique`, `Causal.NoGluing.TimelikeLineTop`).
That a causality is itself a cosheaf is `Causal.Sheaf.Cosheaf`.

## What is proved

* `Causality.res`: for `W' ⊆ W` open in `M` and `C` a causality on the space `W`, the induced causality on the
  space `W'`. `Causality.ofOpens_res`: for `U ⊆ W'` its relations in `U` are those of `C`, which is the
  definition of the notes. `Causality.res_self`, `Causality.res_res`: it is a presheaf. `Causality.res_onOpen`: from a
  causality on `M` it gives the induced causality of the library, `GluedCausality.onOpen`.
* **`Causality.eq_of_res_eq`** (uniqueness) and **`Causality.exists_res_eq`** (gluing): the two assertions, for a
  family indexed by any type, with no category.
* **`causalityPresheaf_isSheaf`**: the presheaf of types `causalityPresheaf X` on `X : TopCat` is a sheaf in the
  sense of mathlib (`TopCat.Presheaf.IsSheaf`). `causalitySheaf X : TopCat.Sheaf (Type u) X`.

## Hypothesis checklist

| the notes | here |
|---|---|
| `M` a topological space | ✓ no separation, no countability |
| `𝒞(W)`, the causalities on `W` | ✓ `Causality W`, on the subspace `W` |
| `(O_i)` a family of open sets with union `W` | ✓ `⨆ i, O i = W`, any index type; the empty family too |

## SCOPE (disclosed)

* Existence is taken from the strict `existsUnique_absolutelyMinimalOn_all_of_agree_locally`
  (`Causal.GluingGeneric.GX`), and uniqueness from `imp_of_agree_locally` (`Causal.GXStructure`), which are stated
  for causalities on the whole space which agree on open sets. What is new is the passage to the subspaces,
  the functoriality and the category language.
* `res` is defined by the pull-back along the inclusion (`Causality.pullback`).
* `𝒞(M)` is `Causality (⊤ : Opens M)`, on the subspace of all the points. For causalities on `M` itself, the two assertions are
  `Causality.eq_of_agreeOn_nhds` and `existsUnique_absolutelyMinimalOn_all_of_agree_locally`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology CategoryTheory Opposite

universe u v

namespace Causal

open GluingGeneric

variable {M : Type u} [TopologicalSpace M] {W W' W'' : Opens M}

/-! ## 1. The restriction -/

/-- An open set `V` of `W' ⊆ W`, as an open set of `W`. -/
def inclOpens (h : W' ≤ W) (V : Opens W') : Opens W :=
  ⟨Set.inclusion h '' V, (Opens.isOpenEmbedding_of_le h).isOpenMap _ V.isOpen⟩

/-- The points of `inclOpens h V`. -/
theorem mem_inclOpens {h : W' ≤ W} {V : Opens W'} {x : W} :
    x ∈ inclOpens h V ↔ ∃ hx : x.1 ∈ W', (⟨x.1, hx⟩ : W') ∈ V :=
  ⟨fun ⟨y, hy, e⟩ => ⟨e ▸ y.2, by subst e; exact hy⟩, fun ⟨hx, hV⟩ => ⟨⟨x.1, hx⟩, hV, rfl⟩⟩

namespace Causality

/-- **The causality induced by `C` on a smaller open set.** -/
def res (C : Causality W) (h : W' ≤ W) : Causality W' :=
  C.pullback (φ := Set.inclusion h) (continuous_inclusion h)
    (Opens.isOpenEmbedding_of_le h).isOpenMap

/-- `≤` of the induced causality. -/
theorem res_le_iff (C : Causality W) (h : W' ≤ W) {V : Opens W'} {x y : W'} :
    (C.res h).le V x y ↔ C.le (inclOpens h V) (Set.inclusion h x) (Set.inclusion h y) :=
  (Precausality.pullback_le_lt_iff_of_injective C.toPrecausality (Set.inclusion_injective h) rfl x y).1

/-- `≪` of the induced causality. -/
theorem res_lt_iff (C : Causality W) (h : W' ≤ W) {V : Opens W'} {x y : W'} :
    (C.res h).lt V x y ↔ C.lt (inclOpens h V) (Set.inclusion h x) (Set.inclusion h y) :=
  (Precausality.pullback_le_lt_iff_of_injective C.toPrecausality (Set.inclusion_injective h) rfl x y).2

/-- **The text's definition of the induced causality**: for `U ⊆ W'`, the relations of `C.res h` in `U` are
those of `C` in `U`. The two causalities, on the spaces `W'` and `W`, are read on the open sets of `M`
(`LocalCausality.ofOpens`). -/
theorem ofOpens_res (C : Causality W) (h : W' ≤ W) {U : Opens M} (hU : U ≤ W') (x y : M) :
    ((LocalCausality.ofOpens (C.res h)).le U x y ↔ (LocalCausality.ofOpens C).le U x y) ∧
      ((LocalCausality.ofOpens (C.res h)).lt U x y ↔ (LocalCausality.ofOpens C).lt U x y) := by
  have e : inclOpens h (preimageOpens (continuous_subtype_val (p := (· ∈ W'))) U) =
      preimageOpens (continuous_subtype_val (p := (· ∈ W))) U := by
    ext z
    exact ⟨fun hz => (mem_inclOpens.1 hz).2, fun hz => mem_inclOpens.2 ⟨hU hz, hz⟩⟩
  constructor
  · constructor
    · rintro ⟨hx, hy, h'⟩
      have := (C.res_le_iff h).1 h'
      rw [e] at this
      exact ⟨h hx, h hy, this⟩
    · rintro ⟨hx, hy, h'⟩
      have hx' : x ∈ W' := hU (C.le_mem_left h')
      have hy' : y ∈ W' := hU (C.le_mem_right h')
      refine ⟨hx', hy', (C.res_le_iff h).2 ?_⟩
      rw [e]; exact h'
  · constructor
    · rintro ⟨hx, hy, h'⟩
      have := (C.res_lt_iff h).1 h'
      rw [e] at this
      exact ⟨h hx, h hy, this⟩
    · rintro ⟨hx, hy, h'⟩
      have hx' : x ∈ W' := hU (C.lt_mem_left h')
      have hy' : y ∈ W' := hU (C.lt_mem_right h')
      refine ⟨hx', hy', (C.res_lt_iff h).2 ?_⟩
      rw [e]; exact h'

/-- A causality is determined by its relations. -/
private theorem ext_iff' {N : Type*} [TopologicalSpace N] {C D : Causality N}
    (h : ∀ V x y, (C.le V x y ↔ D.le V x y) ∧ (C.lt V x y ↔ D.lt V x y)) : C = D := by
  apply Causality.ext
  · funext V x y; exact propext (h V x y).1
  · funext V x y; exact propext (h V x y).2

/-- The causality induced on `W` itself. -/
theorem res_self (C : Causality W) : C.res le_rfl = C := by
  refine ext_iff' fun V x y => ?_
  have : inclOpens le_rfl V = V := by ext z; exact mem_inclOpens.trans ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  rw [res_le_iff, res_lt_iff, this]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Inducing twice is inducing once. -/
theorem res_res (C : Causality W) (h : W' ≤ W) (h' : W'' ≤ W') :
    (C.res h).res h' = C.res (h'.trans h) := by
  refine ext_iff' fun V x y => ?_
  have : inclOpens h (inclOpens h' V) = inclOpens (h'.trans h) V := by
    ext z
    simp only [SetLike.mem_coe, mem_inclOpens]
    exact ⟨fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨h' h2, h2, h3⟩⟩
  rw [res_le_iff, res_lt_iff, res_le_iff, res_lt_iff, res_le_iff, res_lt_iff, this]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- From a causality on `M`, inducing on `W`, then on `W' ⊆ W`, is inducing on `W'`. -/
theorem res_onOpen (C : Causality M) (h : W' ≤ W) :
    (GluedCausality.onOpen C W).res h = GluedCausality.onOpen C W' := by
  refine ext_iff' fun V x y => ?_
  have : imageOpens (inclOpens h V) = imageOpens V := by
    ext z
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩⟩
  rw [res_le_iff, res_lt_iff, GluedCausality.onOpen_le_iff, GluedCausality.onOpen_lt_iff,
    GluedCausality.onOpen_le_iff, GluedCausality.onOpen_lt_iff, this]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- `C.res h = D.res h` says that `C` and `D` have the same relations in the open sets of `W` which are
contained in `W'`. -/
theorem res_eq_res_iff {C D : Causality W} (h : W' ≤ W) :
    C.res h = D.res h ↔ AgreeOn C D (traceOpens W W') := by
  constructor
  · intro he V hV x y
    have hVe : V = inclOpens h (preimageOpens (continuous_inclusion h) V) := by
      ext z
      exact ⟨fun hz => ⟨⟨z.1, hV hz⟩, hz, rfl⟩, by rintro ⟨z', hz', rfl⟩; exact hz'⟩
    constructor
    · constructor <;> intro hxy
      · have hx := hV (C.le_mem_left hxy)
        have hy := hV (C.le_mem_right hxy)
        rw [hVe] at hxy ⊢
        exact (D.res_le_iff h (x := ⟨x.1, hx⟩) (y := ⟨y.1, hy⟩)).1 (he ▸ (C.res_le_iff h).2 hxy)
      · have hx := hV (D.le_mem_left hxy)
        have hy := hV (D.le_mem_right hxy)
        rw [hVe] at hxy ⊢
        exact (C.res_le_iff h (x := ⟨x.1, hx⟩) (y := ⟨y.1, hy⟩)).1 (he ▸ (D.res_le_iff h).2 hxy)
    · constructor <;> intro hxy
      · have hx := hV (C.lt_mem_left hxy)
        have hy := hV (C.lt_mem_right hxy)
        rw [hVe] at hxy ⊢
        exact (D.res_lt_iff h (x := ⟨x.1, hx⟩) (y := ⟨y.1, hy⟩)).1 (he ▸ (C.res_lt_iff h).2 hxy)
      · have hx := hV (D.lt_mem_left hxy)
        have hy := hV (D.lt_mem_right hxy)
        rw [hVe] at hxy ⊢
        exact (C.res_lt_iff h (x := ⟨x.1, hx⟩) (y := ⟨y.1, hy⟩)).1 (he ▸ (D.res_lt_iff h).2 hxy)
  · intro he
    refine ext_iff' fun V x y => ?_
    rw [res_le_iff, res_lt_iff, res_le_iff, res_lt_iff]
    exact he _ (fun z hz => (mem_inclOpens.1 hz).1) _ _

/-! ## 2. The two assertions -/

variable {ι : Type v} {O : ι → Opens M}

/-- **Uniqueness.** Two causalities on `W` which induce the same causality on each member of a cover of `W`
are equal. -/
theorem eq_of_res_eq (hO : ⨆ i, O i = W) {C C' : Causality W}
    (h : ∀ i, C.res (hO ▸ le_iSup O i) = C'.res (hO ▸ le_iSup O i)) : C = C' := by
  have hcov : ∀ x : W, ∃ i, x ∈ traceOpens W (O i) := fun x => by
    have hx : x.1 ∈ ⨆ i, O i := by rw [hO]; exact x.2
    exact (Opens.mem_iSup (x := x.1)).1 hx
  have h1 : ∀ x ∈ (⊤ : Opens W), ∃ O' : Opens W, x ∈ O' ∧ AgreeOn C C' O' := fun x _ => by
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨_, hi, (res_eq_res_iff _).1 (h i)⟩
  have h2 : ∀ x ∈ (⊤ : Opens W), ∃ O' : Opens W, x ∈ O' ∧ AgreeOn C' C O' := fun x _ => by
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨_, hi, (res_eq_res_iff _).1 (h i).symm⟩
  refine ext_iff' fun V x y => ?_
  have h3 := imp_of_agree_locally (C.absolutelyMinimalOn ⊤) h1 (V := V) le_top (x := x) (y := y)
  have h4 := imp_of_agree_locally (C'.absolutelyMinimalOn ⊤) h2 (V := V) le_top (x := x) (y := y)
  exact ⟨⟨h3.1, h4.1⟩, h3.2, h4.2⟩

/-- **Gluing.** Causalities on the members of a cover of `W` which induce the same causality on the
intersections are induced by a causality on `W`. -/
theorem exists_res_eq (hO : ⨆ i, O i = W) (C : ∀ i, Causality (O i))
    (hC : ∀ i j, (C i).res (inf_le_left : O i ⊓ O j ≤ O i) = (C j).res inf_le_right) :
    ∃ C₀ : Causality W, ∀ i, C₀.res (hO ▸ le_iSup O i) = C i := by
  have hle : ∀ i, O i ≤ W := fun i => hO ▸ le_iSup O i
  -- `C i`, with no other relation, as a causality on `W`
  let E : ι → Causality W := fun i => ((LocalCausality.ofOpens (C i)).extend.restrict W).toSubtype
  have hEle : ∀ i (V : Opens W), V ≤ traceOpens W (O i) → ∀ x y : W, (E i).le V x y ↔
      ∃ (hx : x.1 ∈ O i) (hy : y.1 ∈ O i),
        (C i).le (preimageOpens (continuous_inclusion (hle i)) V) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro i V hV x y
    have h1 : imageOpens V ≤ O i := by rintro _ ⟨z, hz, rfl⟩; exact hV hz
    have h2 : preimageOpens (continuous_subtype_val (p := (· ∈ O i))) (imageOpens V) =
        preimageOpens (continuous_inclusion (hle i)) V := by
      ext z; exact val_mem_imageOpens (x := Set.inclusion (hle i) z)
    refine (LocalCausality.extend_le_iff (L := LocalCausality.ofOpens (C i)) h1).trans ?_
    show (∃ _ _, (C i).le (preimageOpens _ (imageOpens V)) _ _) ↔ _
    rw [h2]
  have hElt : ∀ i (V : Opens W), V ≤ traceOpens W (O i) → ∀ x y : W, (E i).lt V x y ↔
      ∃ (hx : x.1 ∈ O i) (hy : y.1 ∈ O i),
        (C i).lt (preimageOpens (continuous_inclusion (hle i)) V) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro i V hV x y
    have h1 : imageOpens V ≤ O i := by rintro _ ⟨z, hz, rfl⟩; exact hV hz
    have h2 : preimageOpens (continuous_subtype_val (p := (· ∈ O i))) (imageOpens V) =
        preimageOpens (continuous_inclusion (hle i)) V := by
      ext z; exact val_mem_imageOpens (x := Set.inclusion (hle i) z)
    refine (LocalCausality.extend_lt_iff (L := LocalCausality.ofOpens (C i)) h1).trans ?_
    show (∃ _ _, (C i).lt (preimageOpens _ (imageOpens V)) _ _) ↔ _
    rw [h2]
  have hcompat : ∀ i j, AgreeOn (E i) (E j) (traceOpens W (O i) ⊓ traceOpens W (O j)) := by
    have key : ∀ i j (V : Opens W), V ≤ traceOpens W (O i) ⊓ traceOpens W (O j) → ∀ x y : W,
        ((E i).le V x y → (E j).le V x y) ∧ ((E i).lt V x y → (E j).lt V x y) := by
      intro i j V hV x y
      have hVi : V ≤ traceOpens W (O i) := hV.trans inf_le_left
      have hVj : V ≤ traceOpens W (O j) := hV.trans inf_le_right
      let V' : Opens (O i ⊓ O j : Opens M) :=
        preimageOpens (continuous_inclusion (inf_le_left.trans (hle i))) V
      have e1 : preimageOpens (continuous_inclusion (hle i)) V = inclOpens inf_le_left V' := by
        ext z
        exact ⟨fun hz => mem_inclOpens.2 ⟨⟨z.2, hVj hz⟩, hz⟩, fun hz => (mem_inclOpens.1 hz).2⟩
      have e2 : preimageOpens (continuous_inclusion (hle j)) V = inclOpens inf_le_right V' := by
        ext z
        exact ⟨fun hz => mem_inclOpens.2 ⟨⟨hVi hz, z.2⟩, hz⟩, fun hz => (mem_inclOpens.1 hz).2⟩
      constructor
      · intro h
        have hy' := (E i).le_mem_right h
        have hx' := (E i).le_mem_left h
        obtain ⟨hx, hy, h⟩ := (hEle i V hVi x y).1 h
        refine (hEle j V hVj x y).2 ⟨hVj hx', hVj hy', ?_⟩
        rw [e1] at h
        rw [e2]
        exact ((C j).res_le_iff inf_le_right (V := V') (x := ⟨x.1, hx, hVj hx'⟩)
          (y := ⟨y.1, hy, hVj hy'⟩)).1 (hC i j ▸ ((C i).res_le_iff inf_le_left).2 h)
      · intro h
        have hy' := (E i).lt_mem_right h
        have hx' := (E i).lt_mem_left h
        obtain ⟨hx, hy, h⟩ := (hElt i V hVi x y).1 h
        refine (hElt j V hVj x y).2 ⟨hVj hx', hVj hy', ?_⟩
        rw [e1] at h
        rw [e2]
        exact ((C j).res_lt_iff inf_le_right (V := V') (x := ⟨x.1, hx, hVj hx'⟩)
          (y := ⟨y.1, hy, hVj hy'⟩)).1 (hC i j ▸ ((C i).res_lt_iff inf_le_left).2 h)
    intro i j V hV x y
    have hV' : V ≤ traceOpens W (O j) ⊓ traceOpens W (O i) := hV.trans (le_of_eq (inf_comm _ _))
    exact ⟨⟨(key i j V hV x y).1, (key j i V hV' x y).1⟩, (key i j V hV x y).2, (key j i V hV' x y).2⟩
  obtain ⟨C₀, h₀, -⟩ := existsUnique_absolutelyMinimalOn_all_of_agree_locally
    (U := fun i => traceOpens W (O i)) (C := E) (fun x => by
      have hx : x.1 ∈ ⨆ i, O i := by rw [hO]; exact x.2
      exact (Opens.mem_iSup (x := x.1)).1 hx)
    (fun i W' _ => (E i).absolutelyMinimalOn W') fun i j x hx => ⟨_, hx, hcompat i j⟩
  refine ⟨C₀, fun i => ext_iff' fun V x y => ?_⟩
  have hV : inclOpens (hle i) V ≤ traceOpens W (O i) := fun z hz => (mem_inclOpens.1 hz).1
  have e : preimageOpens (continuous_inclusion (hle i)) (inclOpens (hle i) V) = V := by
    ext z; exact ⟨fun hz => (mem_inclOpens.1 hz).2, fun hz => ⟨z, hz, rfl⟩⟩
  rw [res_le_iff, res_lt_iff, (h₀ i _ hV _ _).1, (h₀ i _ hV _ _).2, hEle i _ hV, hElt i _ hV, e]
  exact ⟨⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.2, y.2, h⟩⟩, fun ⟨_, _, h⟩ => h, fun h => ⟨x.2, y.2, h⟩⟩

end Causality

/-! ## 3. In mathlib's words -/

/-- **The presheaf of the causalities** on the open sets of `X`, with the restrictions. -/
def causalityPresheaf (X : TopCat.{u}) : TopCat.Presheaf (Type u) X where
  obj W := Causality (W.unop : Opens X)
  map f := ↾fun C => C.res f.unop.le
  map_id _ := ConcreteCategory.hom_ext _ _ fun C => C.res_self
  map_comp f g := ConcreteCategory.hom_ext _ _ fun C => (C.res_res f.unop.le g.unop.le).symm

/-- **The causalities form a sheaf.** -/
theorem causalityPresheaf_isSheaf (X : TopCat.{u}) : (causalityPresheaf X).IsSheaf := by
  refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ fun ι U C hC => ?_
  obtain ⟨C₀, h₀⟩ := Causality.exists_res_eq rfl C hC
  exact ⟨C₀, h₀, fun C' h' => Causality.eq_of_res_eq rfl fun i => (h' i).trans (h₀ i).symm⟩

/-- **The sheaf of the causalities** on the open sets of `X`. -/
def causalitySheaf (X : TopCat.{u}) : TopCat.Sheaf (Type u) X :=
  ⟨causalityPresheaf X, causalityPresheaf_isSheaf X⟩

end Causal
