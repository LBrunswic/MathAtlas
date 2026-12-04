import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# The Lindelöf count of components meeting a second countable section

Research target T-bbs-s6-component-count (`papers/bbs/NOTES-3+1.md` N33 § 2, BBS § 6.5). No
ledger label: the statement is the planner's model-free extraction of the count in lean-causal's
`Causal/Remarks/SingularRowsSecondCountable.lean` (`countable_sing_inter`, `countable_components`,
`isLindelof_sing`), whose proofs use the singular lines only through three facts. Here they are
three hypotheses on one subset `T` of a topological space `X`, and `S` (the note's `Σ`) is a
subset carrying a second countable subspace topology:

* (h₁) every `p ∈ T` has an open `W ∋ p` with `T ∩ W ⊆ connectedComponentIn T p`;
* (h₂) every component `connectedComponentIn T p`, `p ∈ T`, is Lindelöf;
* (h₃) every component `connectedComponentIn T p`, `p ∈ T`, meets `S` in exactly one point.

Declarations (namespace `GX.ComponentCount`):

* (i) `discreteTopology_preimage`: `Subtype.val ⁻¹' T` is a discrete subspace of `S`, under h₁
  and only the *uniqueness half* of h₃ (`AtMostOne`), no countability.
* (ii) `countable_inter`: `(T ∩ S).Countable` (h₁, uniqueness half of h₃, `S` second countable).
* (iii) `countable_components`: the set of components of `T` is countable (h₁, h₃).
* (iv) `isLindelof`: `IsLindelof T` (h₁, h₂, h₃); `sUnion_components` gives `T = ⋃` components.
* (v) `countable_of_pairwise_disjoint_inter` (traces `K i ∩ S` pairwise disjoint, `S` only
  separable) and its form for pairwise disjoint `K`, `countable_of_pairwise_disjoint`: an indexed
  family whose traces on `S` are open in `S` and nonempty has a countable index type.
* Instance: `lines`, the vertical lines `⋃ n : ℤ, {(n : ℝ)} ×ˢ univ` in `ℝ × ℝ` with `S` the
  horizontal axis: `lines_h₁`, `lines_h₂`, `lines_h₃`, the conclusions `lines_conclusions`, and
  `lines_components_infinite` (countably *infinitely* many components).
* Instance of (v): `strips`, the open strips `Ioo n (n + 1) ×ˢ univ`, `strips_hypotheses`.
* Necessity of the existence half of h₃ for (iv): `DiscreteLine` (`ℝ` with the discrete
  topology), `T = univ`, `S = ∅`: `necessity_exists` (h₁, h₂, uniqueness half of h₃ and second
  countability of `S` hold, `T` is not Lindelöf).

> Take `T ⊆ X` and `Σ` second countable. Suppose every component of `T` is Lindelöf, is a
> neighbourhood in `T` of each of its points, and meets `Σ` exactly once. Then `T ∩ Σ` is
> discrete in `Σ`, hence countable. Every component contains a point of `T ∩ Σ`, so there are
> countably many components. So `T` is Lindelöf.

(N33 § 2, **[r]**.)

## Hypothesis checklist

| note hypothesis | here |
|---|---|
| `Σ` second countable (subspace) | ✓ carried in (ii)–(iv); ⚠ weakened to separable in (v); unused in (i) |
| h₁ components are neighbourhoods in `T` | ✓ carried in (i)–(iv) |
| h₂ components Lindelöf | ✓ carried in (iv) only |
| h₃ exactly one point of `Σ` | ⚠ weakened to « at most one » in (i), (ii); ✓ carried in (iii), (iv) |
| (v) `K` pairwise disjoint | ⚠ weakened to the traces `K i ∩ Σ` pairwise disjoint |

## SCOPE (disclosed)

Nothing is left unproved; no `sorry`. The topology of `X` is arbitrary (no separation axiom).
`Σ` is written `S` (`Σ` is Lean notation). The necessity witness shows the existence half of h₃
cannot be dropped from (iv); it is not a refutation of anything printed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Function Topology TopologicalSpace

namespace GX

namespace ComponentCount

variable {X : Type*} [TopologicalSpace X]

/-- h₁: each component of `T` is a neighbourhood in `T` of each of its points. -/
def ComponentsNhd (T : Set X) : Prop :=
  ∀ p ∈ T, ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ T ∩ W ⊆ connectedComponentIn T p

/-- The uniqueness half of h₃: each component of `T` meets `S` in at most one point. -/
def AtMostOne (T S : Set X) : Prop :=
  ∀ p ∈ T, ∀ x ∈ connectedComponentIn T p ∩ S, ∀ y ∈ connectedComponentIn T p ∩ S, x = y

/-- h₃ gives its uniqueness half. -/
theorem atMostOne_of_existsUnique {T S : Set X}
    (h₃ : ∀ p ∈ T, ∃! x, x ∈ connectedComponentIn T p ∩ S) : AtMostOne T S :=
  fun p hp _ hx _ hy => (h₃ p hp).unique hx hy

/-- **(i)** `Subtype.val ⁻¹' T` is a discrete subspace of `S`: a point `d` of it is the only
point of `S` on its component, which some open `W ∋ d` meets `T` inside. -/
theorem discreteTopology_preimage {T S : Set X} (h₁ : ComponentsNhd T) (h₃ : AtMostOne T S) :
    DiscreteTopology (Subtype.val ⁻¹' T : Set S) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun d => ?_
  obtain ⟨W, hW, hdW, hsub⟩ := h₁ _ d.2
  have hcont : Continuous fun y : (Subtype.val ⁻¹' T : Set S) => ((y : S) : X) :=
    continuous_subtype_val.comp continuous_subtype_val
  convert hW.preimage hcont using 1
  ext y
  simp only [mem_singleton_iff, mem_preimage]
  constructor
  · rintro rfl
    exact hdW
  · intro hy
    have h1 : ((y : S) : X) ∈ connectedComponentIn T (d : S).1 ∩ S :=
      ⟨hsub ⟨y.2, hy⟩, (y : S).2⟩
    have h2 : ((d : S) : X) ∈ connectedComponentIn T (d : S).1 ∩ S :=
      ⟨mem_connectedComponentIn d.2, (d : S).2⟩
    exact Subtype.ext (Subtype.ext (h₃ _ d.2 _ h1 _ h2))

/-- **(ii)** `T ∩ S` is countable: a discrete subspace of the second countable `S`. -/
theorem countable_inter {T S : Set X} [SecondCountableTopology S] (h₁ : ComponentsNhd T)
    (h₃ : AtMostOne T S) : (T ∩ S).Countable := by
  set D : Set S := Subtype.val ⁻¹' T with hD
  haveI : DiscreteTopology D := discreteTopology_preimage h₁ h₃
  haveI : Countable D := separableSpace_iff_countable.1 inferInstance
  have hDc : D.Countable := countable_coe_iff.1 inferInstance
  have himg : T ∩ S = Subtype.val '' D := by
    rw [hD, Subtype.image_preimage_coe, inter_comm]
  rw [himg]
  exact hDc.image _

/-- **(iii)** `T` has countably many components: each contains a point of the countable
`T ∩ S`, and is the component of that point. -/
theorem countable_components {T S : Set X} [SecondCountableTopology S] (h₁ : ComponentsNhd T)
    (h₃ : ∀ p ∈ T, ∃! x, x ∈ connectedComponentIn T p ∩ S) :
    {K : Set X | ∃ p ∈ T, K = connectedComponentIn T p}.Countable := by
  refine ((countable_inter h₁ (atMostOne_of_existsUnique h₃)).image
    fun x => connectedComponentIn T x).mono ?_
  rintro K ⟨p, hp, rfl⟩
  obtain ⟨x, ⟨hxK, hxS⟩, -⟩ := h₃ p hp
  exact ⟨x, ⟨connectedComponentIn_subset _ _ hxK, hxS⟩, (connectedComponentIn_eq hxK).symm⟩

/-- `T` is the union of its components. -/
theorem sUnion_components (T : Set X) :
    T = ⋃₀ {K : Set X | ∃ p ∈ T, K = connectedComponentIn T p} := by
  ext x
  constructor
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  · rintro ⟨K, ⟨p, -, rfl⟩, hxK⟩
    exact connectedComponentIn_subset _ _ hxK

/-- **(iv)** `T` is Lindelöf: the countable union (iii) of its Lindelöf components. -/
theorem isLindelof {T S : Set X} [SecondCountableTopology S] (h₁ : ComponentsNhd T)
    (h₂ : ∀ p ∈ T, IsLindelof (connectedComponentIn T p))
    (h₃ : ∀ p ∈ T, ∃! x, x ∈ connectedComponentIn T p ∩ S) : IsLindelof T := by
  rw [sUnion_components T]
  refine (countable_components h₁ h₃).isLindelof_sUnion ?_
  rintro K ⟨p, hp, rfl⟩
  exact h₂ p hp

/-- **(v)**, general form: a family whose traces on a separable `S` are pairwise disjoint, open
in `S` and nonempty has a countable index type. -/
theorem countable_of_pairwise_disjoint_inter {S : Set X} [SeparableSpace S] {ι : Type*}
    {K : ι → Set X} (hd : Pairwise (Disjoint on fun i => K i ∩ S))
    (ho : ∀ i, IsOpen (Subtype.val ⁻¹' K i : Set S)) (hne : ∀ i, (K i ∩ S).Nonempty) :
    Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => (Subtype.val ⁻¹' K i : Set S))
    ?_ ho ?_
  · intro i j hij
    refine Set.disjoint_left.2 fun y hyi hyj => ?_
    exact Set.disjoint_left.1 (hd hij) ⟨hyi, y.2⟩ ⟨hyj, y.2⟩
  · intro i
    obtain ⟨x, hxK, hxS⟩ := hne i
    exact ⟨⟨x, hxS⟩, hxK⟩

/-- **(v)**: a pairwise disjoint family whose traces on the second countable `S` are open in
`S` and nonempty has a countable index type. -/
theorem countable_of_pairwise_disjoint {S : Set X} [SecondCountableTopology S] {ι : Type*}
    {K : ι → Set X} (hd : Pairwise (Disjoint on K))
    (ho : ∀ i, IsOpen (Subtype.val ⁻¹' K i : Set S)) (hne : ∀ i, (K i ∩ S).Nonempty) :
    Countable ι :=
  countable_of_pairwise_disjoint_inter
    (fun _ _ hij => (hd hij).mono inter_subset_left inter_subset_left) ho hne

/-! ### Instance: the vertical lines through the integers -/

/-- `⋃ n : ℤ, {(n : ℝ)} ×ˢ univ ⊆ ℝ × ℝ`. -/
def lines : Set (ℝ × ℝ) := ⋃ n : ℤ, {(n : ℝ)} ×ˢ (univ : Set ℝ)

/-- The horizontal axis `univ ×ˢ {0}`. -/
def axis : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ {0}

theorem mem_lines {p : ℝ × ℝ} : p ∈ lines ↔ ∃ n : ℤ, p.1 = n := by
  simp [lines]

/-- The component of `lines` through `p` is the vertical line through `p`. -/
theorem connectedComponentIn_lines {p : ℝ × ℝ} (hp : p ∈ lines) :
    connectedComponentIn lines p = {p.1} ×ˢ (univ : Set ℝ) := by
  obtain ⟨n, hn⟩ := mem_lines.1 hp
  apply Subset.antisymm
  · intro q hq
    have hpre : IsPreconnected (Prod.fst '' connectedComponentIn lines p) :=
      isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
    have hsub : Prod.fst '' connectedComponentIn lines p ⊆ range ((↑) : ℤ → ℝ) := by
      rintro _ ⟨r, hr, rfl⟩
      obtain ⟨m, hm⟩ := mem_lines.1 (connectedComponentIn_subset _ _ hr)
      exact ⟨m, hm.symm⟩
    have hss := (countable_range ((↑) : ℤ → ℝ)).isTotallyDisconnected _ hsub hpre
    exact ⟨hss ⟨q, hq, rfl⟩ ⟨p, mem_connectedComponentIn hp, rfl⟩, trivial⟩
  · refine (isPreconnected_singleton.prod isPreconnected_univ).subset_connectedComponentIn
      ⟨rfl, trivial⟩ ?_
    rintro q ⟨hq, -⟩
    exact mem_lines.2 ⟨n, (mem_singleton_iff.1 hq).trans hn⟩

/-- h₁ for `lines`: the open strip `|x - p.1| < 1/2` meets `lines` in the line of `p`. -/
theorem lines_h₁ : ComponentsNhd lines := by
  intro p hp
  obtain ⟨n, hn⟩ := mem_lines.1 hp
  refine ⟨Prod.fst ⁻¹' Ioo (p.1 - 1 / 2) (p.1 + 1 / 2),
    isOpen_Ioo.preimage continuous_fst, ⟨by linarith, by linarith⟩, ?_⟩
  rintro q ⟨hq, h1, h2⟩
  obtain ⟨m, hm⟩ := mem_lines.1 hq
  rw [connectedComponentIn_lines hp]
  refine ⟨?_, trivial⟩
  rw [mem_singleton_iff, hm, hn]
  rw [hm, hn] at h1 h2
  have hlt : |((m - n : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith
  have : |m - n| < 1 := by exact_mod_cast hlt
  have := Int.abs_lt_one_iff.1 this
  have : m = n := by omega
  rw [this]

/-- h₂ for `lines`: every subset of `ℝ × ℝ` is Lindelöf. -/
theorem lines_h₂ : ∀ p ∈ lines, IsLindelof (connectedComponentIn lines p) :=
  fun _ _ => HereditarilyLindelofSpace.isLindelof _

/-- h₃ for `lines`: the line through `p` meets the axis at `(p.1, 0)` only. -/
theorem lines_h₃ : ∀ p ∈ lines, ∃! x, x ∈ connectedComponentIn lines p ∩ axis := by
  intro p hp
  rw [connectedComponentIn_lines hp]
  refine ⟨(p.1, 0), ⟨⟨rfl, trivial⟩, ⟨trivial, rfl⟩⟩, ?_⟩
  rintro y ⟨⟨h1, -⟩, ⟨-, h2⟩⟩
  exact Prod.ext h1 h2

/-- The conclusions (i)–(iv) for `lines` and `axis`. -/
theorem lines_conclusions :
    DiscreteTopology (Subtype.val ⁻¹' lines : Set axis) ∧ (lines ∩ axis).Countable ∧
      {K : Set (ℝ × ℝ) | ∃ p ∈ lines, K = connectedComponentIn lines p}.Countable ∧
      IsLindelof lines :=
  ⟨discreteTopology_preimage lines_h₁ (atMostOne_of_existsUnique lines_h₃),
    countable_inter lines_h₁ (atMostOne_of_existsUnique lines_h₃),
    countable_components lines_h₁ lines_h₃, isLindelof lines_h₁ lines_h₂ lines_h₃⟩

/-- `lines` has infinitely many components: the instance is not a finite one. -/
theorem lines_components_infinite :
    {K : Set (ℝ × ℝ) | ∃ p ∈ lines, K = connectedComponentIn lines p}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℤ => ({(n : ℝ)} ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ))) ?_ ?_
  · intro m n hmn
    have h : ((m : ℝ), (0 : ℝ)) ∈ ({(n : ℝ)} ×ˢ (univ : Set ℝ) : Set (ℝ × ℝ)) := by
      simp only at hmn
      rw [← hmn]
      exact ⟨rfl, trivial⟩
    have h2 : (m : ℝ) = n := mem_singleton_iff.1 h.1
    exact_mod_cast h2
  · intro n
    have hp : ((n : ℝ), (0 : ℝ)) ∈ lines := mem_lines.2 ⟨n, rfl⟩
    exact ⟨_, hp, (connectedComponentIn_lines hp).symm⟩

/-- The open strips `Ioo n (n + 1) ×ˢ univ`, `n : ℤ`, an instance of (v)'s hypotheses. -/
def strips (n : ℤ) : Set (ℝ × ℝ) := Ioo (n : ℝ) (n + 1) ×ˢ (univ : Set ℝ)

/-- (v) on the strips and the axis: they are pairwise disjoint, their traces on the axis are open
in it and nonempty, and the count returns `Countable ℤ`. -/
theorem strips_hypotheses :
    Pairwise (Disjoint on strips) ∧ (∀ n, IsOpen (Subtype.val ⁻¹' strips n : Set axis)) ∧
      (∀ n, (strips n ∩ axis).Nonempty) ∧ Countable ℤ := by
  have hd : Pairwise (Disjoint on strips) := fun m n hmn =>
    (pairwise_disjoint_Ioo_intCast ℝ hmn).set_prod_left _ _
  have ho : ∀ n, IsOpen (Subtype.val ⁻¹' strips n : Set axis) := fun n =>
    ((isOpen_Ioo.prod isOpen_univ).preimage continuous_subtype_val)
  have hne : ∀ n, (strips n ∩ axis).Nonempty := fun n =>
    ⟨((n : ℝ) + 1 / 2, 0), ⟨⟨by linarith, by linarith⟩, trivial⟩, ⟨trivial, rfl⟩⟩
  exact ⟨hd, ho, hne, countable_of_pairwise_disjoint hd ho hne⟩

/-! ### Necessity of the existence half of h₃ for (iv) -/

/-- `ℝ` with the discrete topology. -/
def DiscreteLine : Type := ℝ

instance : TopologicalSpace DiscreteLine := ⊥

instance : DiscreteTopology DiscreteLine := ⟨rfl⟩

/-- On `DiscreteLine`, `T = univ` and `S = ∅` satisfy h₁, h₂, the uniqueness half of h₃ and
the second countability of `S`, yet `T` is not Lindelöf: (iv) needs every component to meet
`S`. -/
theorem necessity_exists :
    ComponentsNhd (univ : Set DiscreteLine) ∧
      (∀ p ∈ (univ : Set DiscreteLine), IsLindelof (connectedComponentIn univ p)) ∧
      AtMostOne (univ : Set DiscreteLine) ∅ ∧
      SecondCountableTopology (∅ : Set DiscreteLine) ∧
      ¬ IsLindelof (univ : Set DiscreteLine) := by
  refine ⟨fun p hp => ⟨{p}, isOpen_discrete _, rfl, ?_⟩, fun p _ => ?_, ?_, inferInstance, ?_⟩
  · rintro q ⟨-, hq⟩
    rw [mem_singleton_iff.1 hq]
    exact mem_connectedComponentIn hp
  · rw [connectedComponentIn_univ, connectedComponent_eq_singleton]
    exact (countable_singleton p).isLindelof
  · rintro p - x ⟨-, hx⟩
    exact absurd hx (notMem_empty x)
  · rw [isLindelof_iff_countable]
    exact Cardinal.not_countable_real

end ComponentCount

end GX
