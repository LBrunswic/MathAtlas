import Causal.GluingModels.Tools
import Causal.NoGluing.Basic
import Causal.NoGluing.ChainsLinear

/-!
# The bowtie, the total line and the fan as precausalities: `rem:causal_completeness_slightly_weaker`

Programme target `T-abs-gluing-retype-chains` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). Not marked: `rem:causal_completeness_slightly_weaker` — `ETT.tex:356`,
`def:causally_complete` — `ETT.tex:353`.

> Causal completeness is slightly weaker than causal compactness. (`ETT.tex:357`)

Three precausalities made of one global relation (`Precausality.ofRelation`), none of which glues:

* **`NoGluing.bowtie`** — four discrete events, two past and two future: causal, causally compact, not
  causally complete. Hence `not_causallyCompact_imp_causallyComplete`.
* **`NoGluing.fan`** — `ℕ` discrete, `0` below and `1` above every event: causal, causally complete,
  not causally compact. Hence `not_causallyComplete_imp_causallyCompact`.
* **`NoGluing.totalLine`** — `ℝ` with any two points related: causally complete, not causally compact,
  not causal.
* For each, `…_openChronology`, `…_not_absolutelyMinimal`, `…_not_glues`, and the conjunction
  `…_separates_completeness`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the remark: a topological spacetime | restated: a precausality with an open chronology |
| Hausdorff, second countable | ✓ carried by the two refutations, as in `Causal.Chains` |

## SCOPE (disclosed)

* **The two refutations are about precausalities and say nothing about causalities**, which glue:
  on a discrete space a causality has `≤` in the diagonal
  (`Causal.AbsolutelyMinimalOn.causallyComplete_of_discrete`). In the chains' reading (maximal chains
  that are locally totally ordered) the first half of the remark is not settled in Lean for
  causalities; a witness against it that glues, two null lines through a point, is argued in the
  curation row of the remark (`papers/ett/certificate/curation.toml`), not formalized. In DEC-21's
  reading both halves are settled on causalities, in `Causal.ChainsOrder`, and the bowtie satisfies the
  first: Hausdorff and causally compact suffice there (`Causal.ChainsOrderCompact`).
* The types `Bowtie` and its topology, `Bowtie.R` and `fanRel` are those of `Causal.Chains`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoGluing

open Set TopologicalSpace Topology

/-! ### The bowtie -/

/-- The bowtie, with the restrictions of `Bowtie.R`; no chronological relation. It has an open chronology
(`bowtie_openChronology`) and does not glue (`bowtie_not_glues`). -/
def bowtie : Precausality Bowtie :=
  Precausality.ofRelation Bowtie.R (fun _ _ => False) (fun _ => Or.inl rfl)
    (fun x y z h₁ h₂ => by
      cases x <;> cases y <;> cases z <;> simp_all [Bowtie.R, Bowtie.IsPast])
    (fun _ _ _ h _ => h)

@[simp] theorem bowtie_le {U : Opens Bowtie} {x y : Bowtie} :
    bowtie.le U x y ↔ x ∈ U ∧ y ∈ U ∧ Bowtie.R x y := Iff.rfl

/-- Every subset of the bowtie is a causal chain: the topology is discrete. -/
theorem bowtie_isCausalChain (S : Set Bowtie) : bowtie.IsCausalChain S := by
  intro x _ U hU
  refine ⟨⟨{x}, isOpen_discrete _⟩, rfl, singleton_subset_iff.2 (mem_of_mem_nhds hU), ?_⟩
  rintro y ⟨-, hy⟩ z ⟨-, hz⟩
  have hy' : y = x := hy
  have hz' : z = x := hz
  subst hy' hz'
  exact Or.inl (bowtie.le_refl rfl)

theorem bowtie_isMaximalChain_univ : bowtie.IsMaximalChain univ :=
  ⟨bowtie_isCausalChain univ, fun T _ _ => subset_univ T⟩

theorem bowtie_isCausal : bowtie.IsCausal := by
  intro x y h₁ h₂
  cases x <;> cases y <;> simp_all [Bowtie.R, Bowtie.IsPast]

theorem bowtie_causallyCompact : bowtie.CausallyCompact := by
  exact fun _ _ => (Set.toFinite _).isCompact

theorem bowtie_not_causallyComplete : ¬ bowtie.CausallyComplete := by
  intro h
  have hc := Precausality.dedekindComplete_iff.1 (h univ bowtie_isMaximalChain_univ)
  let A : Set (univ : Set Bowtie) := {p | p.1 = Bowtie.a₁ ∨ p.1 = Bowtie.a₂}
  have hb : ∀ y : Bowtie, ¬ Bowtie.IsPast y → ∀ a ∈ A, bowtie.le ⊤ a.1 y := by
    rintro y hy a (ha | ha) <;>
      exact ⟨trivial, trivial, Or.inr ⟨by rw [ha]; trivial, hy⟩⟩
  obtain ⟨⟨s, hsu⟩, hs₁, hs₂⟩ := hc A ⟨⟨Bowtie.a₁, trivial⟩, Or.inl rfl⟩
    ⟨⟨Bowtie.b₁, trivial⟩, hb Bowtie.b₁ id⟩
  have h₁ := (hs₁ ⟨Bowtie.a₁, trivial⟩ (Or.inl rfl)).2.2
  have h₂ := (hs₁ ⟨Bowtie.a₂, trivial⟩ (Or.inr rfl)).2.2
  have h₃ := (hs₂ ⟨Bowtie.b₁, trivial⟩ (hb Bowtie.b₁ id)).2.2
  have h₄ := (hs₂ ⟨Bowtie.b₂, trivial⟩ (hb Bowtie.b₂ id)).2.2
  clear hs₁ hs₂ hc h
  cases s <;> simp_all [Bowtie.R, Bowtie.IsPast]

theorem bowtie_openChronology : bowtie.OpenChronology :=
  Precausality.ofRelation_openChronology (fun _ _ h => h.elim) (fun _ => by simp) (fun _ => by simp)

theorem bowtie_not_absolutelyMinimal : ¬ bowtie.AbsolutelyMinimal :=
  GluingModels.ofRelation_not_absolutelyMinimal (x := Bowtie.a₁) (y := Bowtie.b₁) (by decide) (Or.inr ⟨trivial, fun h => h⟩)

theorem bowtie_not_glues : ¬ bowtie.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal bowtie_not_absolutelyMinimal

/-- `bowtie_not_absolutelyMinimal`, under the name of the gluing inventory. -/
theorem GluingModels.bowtie_not_minimal : ¬ bowtie.AbsolutelyMinimal := bowtie_not_absolutelyMinimal

theorem GluingModels.bowtie_not_hereditary : ¬ ∀ W, bowtie.AbsolutelyMinimalOn W := bowtie_not_glues

/-- **The bowtie**: causal and causally compact, not causally complete, on a precausality with an open
chronology which does not glue. -/
theorem bowtie_separates_completeness :
    bowtie.OpenChronology ∧ ¬ bowtie.Glues ∧ bowtie.IsCausal ∧ bowtie.CausallyCompact ∧
      ¬ bowtie.CausallyComplete :=
  ⟨bowtie_openChronology, bowtie_not_glues, bowtie_isCausal, bowtie_causallyCompact,
    bowtie_not_causallyComplete⟩

/-- `rem:causal_completeness_slightly_weaker`, its first half "causally compact ⇒ causally
complete", is false **for precausalities**, even causal ones with an open chronology on a Hausdorff,
second countable space: the bowtie. It is not a statement about causalities, which glue: on a discrete
space they are causally complete (`Causal.AbsolutelyMinimalOn.causallyComplete_of_discrete`). -/
theorem not_causallyCompact_imp_causallyComplete :
    ¬ ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      (P : Precausality N), P.OpenChronology → P.IsCausal → P.CausallyCompact →
        P.CausallyComplete :=
  fun h => bowtie_not_causallyComplete
    (h Bowtie bowtie bowtie_openChronology bowtie_isCausal bowtie_causallyCompact)

/-! ### The total line -/

/-- A non-causal sanity example (kb/0014): the line on which any two points are related, with
`Precausality.ofRelation`. It is causally complete and not causally compact; `fan` is the causal
witness of the same. -/
def totalLine : Precausality ℝ :=
  Precausality.ofRelation (fun _ _ => True) (fun _ _ => False) (fun _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ h _ => h)

@[simp] theorem totalLine_le {U : Opens ℝ} {x y : ℝ} :
    totalLine.le U x y ↔ x ∈ U ∧ y ∈ U ∧ True := Iff.rfl

/-- Every subset of `totalLine` is a chain, and the line is its unique maximal chain. -/
theorem totalLine_isCausalChain (S : Set ℝ) : totalLine.IsCausalChain S := by
  intro x _ U hU
  refine ⟨⟨interior U, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hU, interior_subset, ?_⟩
  exact fun y hy z hz => Or.inl ⟨hy.2, hz.2, trivial⟩

theorem totalLine_causallyComplete : totalLine.CausallyComplete := by
  intro S _
  rw [Precausality.dedekindComplete_iff]
  rintro A ⟨a, -⟩ -
  exact ⟨a, fun _ _ => ⟨trivial, trivial, trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩

theorem totalLine_not_causallyCompact : ¬ totalLine.CausallyCompact := by
  intro h
  have heq : totalLine.diamond ⊤ 0 0 = univ :=
    eq_univ_of_forall fun _ =>
      Precausality.mem_diamond.2 ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩
  exact noncompact_univ ℝ (heq ▸ h 0 0)

theorem totalLine_openChronology : totalLine.OpenChronology :=
  Precausality.ofRelation_openChronology (fun _ _ h => h.elim) (fun _ => by simp) (fun _ => by simp)

theorem totalLine_not_absolutelyMinimal : ¬ totalLine.AbsolutelyMinimal :=
  GluingModels.ofRelation_not_absolutelyMinimal (x := 0) (y := 1) zero_ne_one trivial

theorem totalLine_not_glues : ¬ totalLine.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal totalLine_not_absolutelyMinimal

/-- `totalLine_not_absolutelyMinimal`, under the name of the gluing inventory. -/
theorem GluingModels.totalLine_not_minimal : ¬ totalLine.AbsolutelyMinimal := totalLine_not_absolutelyMinimal

theorem GluingModels.totalLine_not_hereditary : ¬ ∀ W, totalLine.AbsolutelyMinimalOn W := totalLine_not_glues

theorem totalLine_not_isCausal : ¬ totalLine.IsCausal := fun h =>
  zero_ne_one (h (x := 0) (y := 1) ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial, trivial⟩)

/-- **The total line**: causally complete, neither causally compact nor causal, on a precausality with
an open chronology which does not glue. -/
theorem totalLine_separates_completeness :
    totalLine.OpenChronology ∧ ¬ totalLine.Glues ∧ totalLine.CausallyComplete ∧
      ¬ totalLine.CausallyCompact ∧ ¬ totalLine.IsCausal :=
  ⟨totalLine_openChronology, totalLine_not_glues, totalLine_causallyComplete,
    totalLine_not_causallyCompact, totalLine_not_isCausal⟩

/-! ### The fan -/

/-- The fan: `ℕ` discrete, with the restrictions of `fanRel`; no chronological relation. -/
def fan : Precausality ℕ :=
  Precausality.ofRelation fanRel (fun _ _ => False) (fun _ => Or.inl rfl)
    (fun x y z h₁ h₂ => by unfold fanRel at *; omega)
    (fun _ _ _ h _ => h)

@[simp] theorem fan_le {U : Opens ℕ} {x y : ℕ} :
    fan.le U x y ↔ x ∈ U ∧ y ∈ U ∧ fanRel x y := Iff.rfl

theorem fan_isCausal : fan.IsCausal := by
  intro x y h₁ h₂
  have := h₁.2.2
  have := h₂.2.2
  unfold fanRel at *
  omega

theorem fan_isCausalChain (S : Set ℕ) : fan.IsCausalChain S := by
  intro x _ U hU
  refine ⟨⟨{x}, isOpen_discrete _⟩, rfl, singleton_subset_iff.2 (mem_of_mem_nhds hU), ?_⟩
  rintro y ⟨-, hy⟩ z ⟨-, hz⟩
  have hy' : y = x := hy
  have hz' : z = x := hz
  subst hy' hz'
  exact Or.inl (fan.le_refl rfl)

theorem fan_not_causallyCompact : ¬ fan.CausallyCompact := by
  intro h
  have heq : fan.diamond ⊤ 0 1 = univ :=
    eq_univ_of_forall fun _ => Precausality.mem_diamond.2 ⟨⟨trivial, trivial, Or.inr (Or.inl rfl)⟩,
      ⟨trivial, trivial, Or.inr (Or.inr rfl)⟩⟩
  have := h 0 1
  rw [heq, isCompact_iff_finite] at this
  exact Set.infinite_univ this

theorem fan_causallyComplete : fan.CausallyComplete := by
  intro S hS
  have hSu : S = univ := eq_univ_of_univ_subset (hS.2 (fan_isCausalChain univ) (subset_univ S))
  subst hSu
  rw [Precausality.dedekindComplete_iff]
  rintro A ⟨a₀, ha₀⟩ -
  by_cases h₂ : ∃ a ∈ A, ∃ b ∈ A, a.1 ≠ b.1 ∧ a.1 ≠ 0 ∧ b.1 ≠ 0
  · obtain ⟨a, ha, b, hb, hab, ha0, hb0⟩ := h₂
    refine ⟨⟨1, trivial⟩, fun x _ => ⟨trivial, trivial, Or.inr (Or.inr rfl)⟩, fun c hc => ?_⟩
    have h₁ := (hc a ha).2.2
    have h₂ := (hc b hb).2.2
    refine ⟨trivial, trivial, ?_⟩
    unfold fanRel at *
    omega
  · push Not at h₂
    by_cases h₁ : ∃ a ∈ A, a.1 ≠ 0
    · obtain ⟨a, ha, ha0⟩ := h₁
      refine ⟨a, fun x hx => ⟨trivial, trivial, ?_⟩, fun c hc => hc a ha⟩
      by_cases hxa : x.1 = a.1
      · exact Or.inl hxa
      · by_cases hx0 : x.1 = 0
        · exact Or.inr (Or.inl hx0)
        · exact absurd (h₂ x hx a ha hxa hx0) ha0
    · push Not at h₁
      refine ⟨a₀, fun x hx => ⟨trivial, trivial, ?_⟩, fun c _ =>
        ⟨trivial, trivial, Or.inr (Or.inl (h₁ a₀ ha₀))⟩⟩
      exact Or.inl ((h₁ x hx).trans (h₁ a₀ ha₀).symm)

theorem fan_openChronology : fan.OpenChronology :=
  Precausality.ofRelation_openChronology (fun _ _ h => h.elim) (fun _ => by simp) (fun _ => by simp)

theorem fan_not_absolutelyMinimal : ¬ fan.AbsolutelyMinimal :=
  GluingModels.ofRelation_not_absolutelyMinimal (x := 0) (y := 2) (by norm_num) (Or.inr (Or.inl rfl))

theorem fan_not_glues : ¬ fan.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal fan_not_absolutelyMinimal

/-- `fan_not_absolutelyMinimal`, under the name of the gluing inventory. -/
theorem GluingModels.fan_not_minimal : ¬ fan.AbsolutelyMinimal := fan_not_absolutelyMinimal

theorem GluingModels.fan_not_hereditary : ¬ ∀ W, fan.AbsolutelyMinimalOn W := fan_not_glues

/-- **The fan**: causal and causally complete, not causally compact, on a precausality with an open
chronology which does not glue. -/
theorem fan_separates_completeness :
    fan.OpenChronology ∧ ¬ fan.Glues ∧ fan.IsCausal ∧ fan.CausallyComplete ∧
      ¬ fan.CausallyCompact :=
  ⟨fan_openChronology, fan_not_glues, fan_isCausal, fan_causallyComplete,
    fan_not_causallyCompact⟩

/-- `rem:causal_completeness_slightly_weaker`, strictness half, **for precausalities**: a causal one
with an open chronology, on a Hausdorff, second countable space, is causally complete and not causally
compact: the fan. For causalities, in DEC-21's reading:
`Causal.not_causallyCompleteOrder_imp_causallyCompact`. -/
theorem not_causallyComplete_imp_causallyCompact :
    ¬ ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      (P : Precausality N), P.OpenChronology → P.IsCausal → P.CausallyComplete →
        P.CausallyCompact :=
  fun h => fan_not_causallyCompact (h ℕ fan fan_openChronology fan_isCausal fan_causallyComplete)

end NoGluing

end Causal
