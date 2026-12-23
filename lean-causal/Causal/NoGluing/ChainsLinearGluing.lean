import Causal.GluingGeneric.Linear
import Causal.GluingModels.Tools
import Causal.NoGluing.Basic
import Causal.NoGluing.ChainsLinear

/-!
# When the order of a linearly ordered space glues, and the causality it then is

Programme target `T-abs-gluing-retype-chains` (DEC-167, DEC-308, DEC-309;
`lean-causal/docs/GLUING-DESIGN.md`, §§ 2–4). Not marked: `def:causal_chain` — `ETT.tex:329`.

> A causal chain is an embedding $c:(X,\leq) \rightarrow M$ where $(X,\leq)$ is linearly ordered
> and endowed with the order topology, and where $c$ is a causal morphism. (`ETT.tex:331`)

* **`NoGluing.linearCausality_openChronology`** — with no hypothesis on `X`.
* **`NoGluing.linearCausality_glues_iff`** — in the order topology, `linearCausality X` glues iff
  every closed interval of `X` is preconnected, iff it is absolutely minimal on `X`
  (`NoGluing.linearCausality_absolutelyMinimal_iff`). The `⇐` halves are the restatements of
  `Causal.linearCausality_absolutelyMinimalOn_all` and `…_of_dense`; the `⇒` half is new.
* **`NoGluing.connectedLinearCausality`** — the causality, kept where it glues; on `ℝ` it is the
  lightlike line (`connectedLinearCausality_real`).
* **It does not glue** on `ℕ` and `ℤ` (`linearCausality_nat_not_glues`, `…_int_not_glues`), nor on
  `ℚ` (`linearCausality_rat_not_glues`, `NoGluing.ChainsRational`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `X` linearly ordered, with the order topology | ✓ carried by the gluing theorems; not used by the open chronology |
| closed intervals preconnected | ⚠ added for the causality: necessary and sufficient |

## SCOPE (disclosed)

* When the field `glues` exists, `connectedLinearCausality` takes
  `linearCausality_absolutelyMinimalOn_all hIcc` for it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoGluing

open Set TopologicalSpace Topology Relation Filter

universe v

variable {X : Type v} [LinearOrder X] [TopologicalSpace X]

/-- The order of a linearly ordered space has an open chronology: it has none. -/
theorem linearCausality_openChronology : (linearCausality X).OpenChronology where
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp [linearCausality]
  isOpen_lt_left _ _ := by simp [linearCausality]

/-! ### Where it glues -/

/-- **The order of `X`, hereditary form**: in the order topology, with preconnected
closed intervals, `linearCausality X` is absolutely minimal on every open set. -/
theorem linearCausality_absolutelyMinimalOn_all [OrderTopology X]
    (hIcc : ∀ a b : X, IsPreconnected (Icc a b)) (W : Opens X) :
    (linearCausality X).AbsolutelyMinimalOn W := by
  intro S hS V hV x y
  refine ⟨fun hxy => ?_, fun hxy => False.elim hxy⟩
  obtain ⟨hxy, hsub⟩ := hxy
  have hP : ∀ u ∈ uIcc x y, ∀ v ∈ uIcc x y, u ≤ v →
      ReflTransGen (fun a b => ∃ O ∈ S, (linearCausality X).le (V ⊓ O) a b) u v := by
    refine (hIcc x y).induction₂' (fun a b => ∀ u ∈ uIcc a b, ∀ v ∈ uIcc a b, u ≤ v →
      ReflTransGen (fun a b => ∃ O ∈ S, (linearCausality X).le (V ⊓ O) a b) u v) ?_ ?_
      (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy)
    · intro a ha
      obtain ⟨O, hO, haO⟩ := hS a (hV (hsub ha))
      have hN : ((V ⊓ O : Opens X) : Set X) ∈ 𝓝 a := (V ⊓ O).isOpen.mem_nhds ⟨hsub ha, haO⟩
      obtain ⟨b, c, habc, hbc, hbcN⟩ := exists_Icc_mem_subset_of_mem_nhds hN
      have hloc : ∀ b' ∈ Icc b c, ∀ u ∈ uIcc a b', ∀ v ∈ uIcc a b', u ≤ v →
          ReflTransGen (fun a b => ∃ O ∈ S, (linearCausality X).le (V ⊓ O) a b) u v := by
        intro b' hb' u hu v hv huv
        have hsubbc : uIcc a b' ⊆ Icc b c := uIcc_subset_Icc habc hb'
        exact ReflTransGen.single
          ⟨O, hO, huv, (Icc_subset_Icc (hsubbc hu).1 (hsubbc hv).2).trans hbcN⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hbc] with b' hb'
      exact ⟨hloc b' hb', by rw [uIcc_comm]; exact hloc b' hb'⟩
    · intro a b c _ _ _ hab hbc u hu v hv huv
      exact GluingGeneric.reflTransGen_union ordConnected_uIcc ordConnected_uIcc right_mem_uIcc
        left_mem_uIcc hab hbc u (uIcc_subset_uIcc_union_uIcc hu) v
        (uIcc_subset_uIcc_union_uIcc hv) huv
  rcases reflTransGen_iff_eq_or_transGen.1 (hP x left_mem_uIcc y right_mem_uIcc hxy) with h | h
  · rw [h]
    have hx : x ∈ V := hsub (left_mem_Icc.2 hxy)
    obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
    refine TransGen.single ⟨O, hO, le_rfl, fun z hz => ?_⟩
    rw [Icc_self, mem_singleton_iff] at hz
    subst hz
    exact ⟨hx, hxO⟩
  · exact h

theorem linearCausality_absolutelyMinimalOn_all_of_dense {X : Type v}
    [ConditionallyCompleteLinearOrder X] [DenselyOrdered X] [TopologicalSpace X] [OrderTopology X]
    (W : Opens X) : (linearCausality X).AbsolutelyMinimalOn W :=
  linearCausality_absolutelyMinimalOn_all (fun _ _ => isPreconnected_Icc) W

/-- **Gluing forces connected intervals**: if two open sets cover `[a, b]`, a chain from `a` to `b`
with links inside one of them or inside `X ∖ [a, b]` passes through a point of both. -/
theorem isPreconnected_Icc_of_linearCausality_absolutelyMinimal [OrderTopology X]
    (h : (linearCausality X).AbsolutelyMinimal) (a b : X) : IsPreconnected (Icc a b) := by
  have key : ∀ (u v : Set X), IsOpen u → IsOpen v → ∀ x y : X, x ≤ y → Icc x y ⊆ u ∪ v →
      x ∈ u → y ∈ v → (Icc x y ∩ (u ∩ v)).Nonempty := by
    intro u v hu hv x y hxy hsub hxu hyv
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    let O₁ : Opens X := ⟨u, hu⟩
    let O₂ : Opens X := ⟨v, hv⟩
    let O₃ : Opens X := ⟨(Icc x y)ᶜ, isClosed_Icc.isOpen_compl⟩
    have hS : ∀ z ∈ (⊤ : Opens X), ∃ O ∈ ({O₁, O₂, O₃} : Set (Opens X)), z ∈ O := by
      intro z _
      by_cases hz : z ∈ Icc x y
      · rcases hsub hz with hz | hz
        · exact ⟨O₁, by simp, hz⟩
        · exact ⟨O₂, by simp, hz⟩
      · exact ⟨O₃, by simp, hz⟩
    have hc := ((Precausality.absolutelyMinimal_iff.1 h) _ hS ⊤ le_rfl x y).1
      ⟨hxy, fun _ _ => trivial⟩
    have hle : ∀ p q, TransGen (fun p q => ∃ O ∈ ({O₁, O₂, O₃} : Set (Opens X)),
        (linearCausality X).le (⊤ ⊓ O) p q) p q → p ≤ q := by
      intro p q hpq
      induction hpq with
      | single h' => obtain ⟨O, -, h'⟩ := h'; exact h'.1
      | tail _ h' ih => obtain ⟨O, -, h'⟩ := h'; exact ih.trans h'.1
    have hstay : ∀ q, TransGen (fun p q => ∃ O ∈ ({O₁, O₂, O₃} : Set (Opens X)),
        (linearCausality X).le (⊤ ⊓ O) p q) x q → q ≤ y → q ∈ u := by
      intro q hxq
      have link : ∀ p q, x ≤ p → q ≤ y → p ∈ u → (∃ O ∈ ({O₁, O₂, O₃} : Set (Opens X)),
          (linearCausality X).le (⊤ ⊓ O) p q) → q ∈ u := by
        rintro p q hxp hqy hpu ⟨O, hO, hpq, hsub'⟩
        have hp : p ∈ O := (hsub' (left_mem_Icc.2 hpq)).2
        have hq : q ∈ O := (hsub' (right_mem_Icc.2 hpq)).2
        have hpI : p ∈ Icc x y := ⟨hxp, hpq.trans hqy⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hO
        rcases hO with rfl | rfl | rfl
        · exact hq
        · exact absurd (show p ∈ Icc x y ∩ (u ∩ v) from ⟨hpI, hpu, hp⟩) (hne ▸ notMem_empty p)
        · exact absurd hpI hp
      induction hxq with
      | single h' => exact fun hqy => link x _ le_rfl hqy hxu h'
      | tail hxp h' ih =>
        intro hqy
        have hpq := h'.choose_spec.2.1
        exact link _ _ (hle _ _ hxp) hqy (ih (hpq.trans hqy)) h'
    exact notMem_empty y (hne ▸ (⟨⟨hxy, le_rfl⟩, hstay y hc le_rfl, hyv⟩ : y ∈ Icc x y ∩ (u ∩ v)))
  rintro u v hu hv hsub ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  rcases le_total x y with hxy | hyx
  · have hsub' : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    exact (key u v hu hv x y hxy (hsub'.trans hsub) hxu hyv).mono
      (inter_subset_inter_left _ hsub')
  · have hsub' : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
    rw [inter_comm u v]
    exact (key v u hv hu y x hyx ((hsub'.trans hsub).trans (union_comm u v).subset) hyv hxu).mono
      (inter_subset_inter_left _ hsub')

/-- **On `X` alone**: the order of `X` is absolutely minimal iff its closed intervals are
preconnected. -/
theorem linearCausality_absolutelyMinimal_iff [OrderTopology X] :
    (linearCausality X).AbsolutelyMinimal ↔ ∀ a b : X, IsPreconnected (Icc a b) :=
  ⟨isPreconnected_Icc_of_linearCausality_absolutelyMinimal, fun h =>
    Precausality.absolutelyMinimal_iff.2 (linearCausality_absolutelyMinimalOn_all h ⊤)⟩

/-- **The order of `X` glues iff its closed intervals are preconnected.** -/
theorem linearCausality_glues_iff [OrderTopology X] :
    (linearCausality X).Glues ↔ ∀ a b : X, IsPreconnected (Icc a b) :=
  ⟨fun h => linearCausality_absolutelyMinimal_iff.1 (Precausality.absolutelyMinimal_iff.2 (h ⊤)),
    linearCausality_absolutelyMinimalOn_all⟩

/-! ### The causality, where it glues -/

/-- **The causality of a linearly ordered space with connected intervals**: its precausality is
`linearCausality X`, which glues (`linearCausality_absolutelyMinimalOn_all`). -/
def connectedLinearCausality (X : Type v) [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    (_hIcc : ∀ a b : X, IsPreconnected (Icc a b)) : Causality X where
  toPrecausality := linearCausality X
  le_of_lt := linearCausality_openChronology.le_of_lt
  isOpen_lt_right := linearCausality_openChronology.isOpen_lt_right
  isOpen_lt_left := linearCausality_openChronology.isOpen_lt_left

@[simp] theorem connectedLinearCausality_toPrecausality [OrderTopology X]
    (hIcc : ∀ a b : X, IsPreconnected (Icc a b)) :
    (connectedLinearCausality X hIcc).toPrecausality = linearCausality X := rfl

theorem connectedLinearCausality_glues [OrderTopology X]
    (hIcc : ∀ a b : X, IsPreconnected (Icc a b)) : (connectedLinearCausality X hIcc).Glues :=
  linearCausality_absolutelyMinimalOn_all hIcc

/-- On `ℝ` the causality of the order is the lightlike line. -/
theorem connectedLinearCausality_real :
    connectedLinearCausality ℝ (fun _ _ => isPreconnected_Icc) = lightlikeLine := rfl

/-- The order of `ℝ` is the lightlike line, which glues hereditarily. -/
theorem GluingModels.linearCausality_real_hereditary :
    ∀ W : Opens ℝ, (linearCausality ℝ).AbsolutelyMinimalOn W :=
  linearCausality_absolutelyMinimalOn_all_of_dense

/-! ### `ℤ` and `ℕ` -/

/-- **Without connected intervals the order does not glue**: on `ℤ`
(discrete), `0 ≤ 1` with `[0, 1] = {0, 1}`, and no chain of steps inside `{0}` or `{1}` joins
them. -/
theorem linearCausality_int_not_absolutelyMinimal : ¬ (linearCausality ℤ).AbsolutelyMinimal := by
  intro h
  rw [Precausality.absolutelyMinimal_iff] at h
  let A : Opens ℤ := ⟨{0}, isOpen_discrete _⟩
  let B : Opens ℤ := ⟨{1}, isOpen_discrete _⟩
  have hcl : ∀ z ∈ (⊤ : Opens ℤ), z ∉ closure (A : Set ℤ) ∨ z ∉ closure (B : Set ℤ) := by
    intro z _
    have hA : closure (A : Set ℤ) = {0} := closure_discrete _
    have hB : closure (B : Set ℤ) = {1} := closure_discrete _
    rw [hA, hB]
    by_cases hz : z = 0
    · right; rw [hz]; simp
    · left; simpa using hz
  have hle : (linearCausality ℤ).le (A ⊔ B) 0 1 := by
    refine ⟨zero_le_one, fun z hz => ?_⟩
    have : z = 0 ∨ z = 1 := by
      obtain ⟨h0, h1⟩ := hz
      omega
    rcases this with rfl | rfl
    · exact Opens.mem_sup.2 (Or.inl rfl)
    · exact Opens.mem_sup.2 (Or.inr rfl)
  have h1 : (1 : ℤ) ∈ A := (h.mem_of_le_sup le_top le_top hcl (show (0 : ℤ) ∈ A from rfl)).1 hle
  exact absurd (show (1 : ℤ) = 0 from h1) (by norm_num)

theorem linearCausality_int_not_glues : ¬ (linearCausality ℤ).Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal linearCausality_int_not_absolutelyMinimal

/-- The order of `ℕ` (`def:causal_chain`, reading (a)) is not absolutely minimal: `ℕ` is discrete
and `0 ≤ 1`. -/
theorem GluingModels.linearCausality_nat_not_minimal :
    ¬ (linearCausality ℕ).AbsolutelyMinimal := by
  intro h
  have h' := isPreconnected_Icc_of_linearCausality_absolutelyMinimal h 0 1
  have := h'.subsingleton (show (0 : ℕ) ∈ Icc 0 1 by simp) (show (1 : ℕ) ∈ Icc 0 1 by simp)
  exact zero_ne_one this

theorem linearCausality_nat_not_glues : ¬ (linearCausality ℕ).Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal GluingModels.linearCausality_nat_not_minimal

end NoGluing

end Causal
