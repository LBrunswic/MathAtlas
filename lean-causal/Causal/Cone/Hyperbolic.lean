import Causal.CompactJ
import Causal.Cone.Timelike

/-!
# Hyperbolic closed cone fields

Target `T-cone-hyperbolic`. No label of ETT is certified; cited: `def:globally_hyperbolic` — `ETT.tex:995`. Source: Bernard–Suhr,
arXiv 1512.08410, § 1.1, Lemma 5.11 and Proposition 1.6.

> (GH1) C is causal, i.e. all closed Lipschitz C-causal curves are constant, and that C does not have
> singular points.
> (GH2) The set J_C(K, K′) := J⁺_C(K) ∩ J⁻_C(K′) is compact for each compact sets K and K′.
> We say that the closed cone field C is hyperbolic if it satisfies (GH1) and (GH2).

* `ClosedConeField.causality C`: the causality of the pair without timelike vector. Its `≤` is that of the causal curves of `C`.
* **`ClosedConeField.IsHyperbolic C`**: no full cone, `≤` antisymmetric, `J(K, K')` compact. The open cones play no part.
* `ClosedConeField.isCausal_iff`: antisymmetric is « every closed causal curve is constant ».
* `IsHyperbolic.isClosed_le`, `.isClosed_Jplus`, `.isClosed_Jminus`, `.exists_exhaustion`, `.exists_tendsto_of_chain`, `.reverse`;
  `isHyperbolic_iff`, `isHyperbolic_of_exhaustion`: criteria.
* `HasOrder C D`: `D` is a causality whose `≤` on `M` is that of `C`, whatever its `≪`.
* **`isHyperbolic_iff_globallyHyperbolic`**: for a tarentin `D` with the order of `C`, `C` is hyperbolic iff it has no full cone and `D`
  is globally hyperbolic. `ConePair.isHyperbolic_iff`: so for a pair whose open cones are nowhere empty (Proposition 1.6).
* `IsHyperbolic.globallyHyperbolic`: one way, for every `D`.

## Hypothesis checklist

| Bernard–Suhr | here |
|---|---|
| Proposition 1.6: (GH3) and `C` wider than a non-degenerate open cone field give (GH2) | ✓ `ConePair.compactJ_of_causallyCompact`; ⚠ weakened: tarentin in place of the open cone field (`Causality.CausallyCompact.compactJ`) |
| `M` a complete Riemannian manifold | ⚠ weakened: Hausdorff for that; Hausdorff and locally compact for « `≤` closed » |

## SCOPE (disclosed)

* « Globally hyperbolic » is ETT's (causal, `J(p, q)` compact). Bernard–Suhr use the word for « hyperbolic and no empty cone ».
* Empty cones are allowed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace ClosedConeField

/-- The causality of the causal curves of `C`, with an empty `≪`. -/
def causality (C : ClosedConeField E M) : Causality M := (ConePair.ofClosed C).causality

theorem causality_le_iff {C : ClosedConeField E M} {U : Opens M} {x y : M} :
    C.causality.le U x y ↔ ConeLe C.withZero (U : Set M) x y := Iff.rfl

/-- **A hyperbolic closed cone field** (Bernard–Suhr, § 1.1). -/
structure IsHyperbolic (C : ClosedConeField E M) : Prop where
  /-- no full cone -/
  regular : ∀ x, IsRegularCone (coneAt C.carrier x)
  /-- (GH1) -/
  isCausal : C.causality.IsCausal
  /-- (GH2) -/
  compactJ : C.causality.CompactJ

/-- **« Causal » is « every closed causal curve is constant »**, as Bernard–Suhr word it. -/
theorem isCausal_iff {C : ClosedConeField E M} : C.causality.IsCausal ↔
    ∀ (γ : ℝ → M) (a b : ℝ), IsLipCurve C.withZero univ γ a b → γ a = γ b → ∀ t ∈ Icc a b, γ t = γ a := by
  constructor
  · intro h γ a b hγ hab t ht
    have h1 : C.causality.le ⊤ (γ a) (γ t) :=
      ⟨γ, a, t, hγ.subarc le_rfl ht.1 ht.2 fun _ _ ↦ trivial, rfl, rfl⟩
    have h2 : C.causality.le ⊤ (γ t) (γ a) :=
      ⟨γ, t, b, hγ.subarc ht.1 ht.2 le_rfl fun _ _ ↦ trivial, rfl, hab.symm⟩
    exact h h2 h1
  · intro h x y hxy hyx
    obtain ⟨γ, hγ, h0, h1⟩ := ConeLe.exists_unit hxy
    obtain ⟨γ', hγ', h0', h1'⟩ := ConeLe.exists_unit hyx
    have h2 : IsLipCurve C.withZero ((⊤ : Opens M) : Set M) (γ' ∘ fun t ↦ 1 * t + (-1)) 1 2 := by
      refine hγ'.comp_affine one_ne_zero one_le_two (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun p hp ↦ ?_
      rwa [one_smul]
    have h3 := hγ.concat h2 (by simp [h1, h0'])
    have h4 := h _ 0 2 (h3.mono Subset.rfl (subset_univ _)) (by norm_num [h0, h1']) 1 ⟨zero_le_one, one_le_two⟩
    simp only [le_refl, if_true, zero_le_one, h0, h1] at h4
    exact h4.symm

/-- `D` is a causality whose causal order on `M` is that of the curves of `C`. Its chronology is free. -/
def HasOrder (C : ClosedConeField E M) (D : Causality M) : Prop :=
  ∀ x y, D.le ⊤ x y ↔ ConeLe C.withZero univ x y

theorem hasOrder_causality (C : ClosedConeField E M) : C.HasOrder C.causality := fun _ _ ↦ Iff.rfl

theorem _root_.Causal.ConePair.hasOrder (P : ConePair E M) : P.causal.HasOrder P.causality := fun _ _ ↦ Iff.rfl

variable {C : ClosedConeField E M} {D : Causality M}

theorem HasOrder.le_iff (h : C.HasOrder D) {x y : M} : D.le ⊤ x y ↔ C.causality.le ⊤ x y := h x y

theorem HasOrder.isCausal_iff (h : C.HasOrder D) : D.IsCausal ↔ C.causality.IsCausal := by
  simp only [Causality.IsCausal, h.le_iff]

theorem HasOrder.compactJ_iff (h : C.HasOrder D) : D.CompactJ ↔ C.causality.CompactJ := by
  have h1 : ∀ K, D.Jplus ⊤ K = C.causality.Jplus ⊤ K := fun K ↦ by ext z; simp only [Precausality.mem_Jplus, h.le_iff]
  have h2 : ∀ K, D.Jminus ⊤ K = C.causality.Jminus ⊤ K := fun K ↦ by ext z; simp only [Precausality.mem_Jminus, h.le_iff]
  simp only [Causality.CompactJ, h1, h2]

/-! ### Comparison with global hyperbolicity -/

/-- **Hyperbolic gives globally hyperbolic**, for every causality with the order of `C`. -/
theorem IsHyperbolic.globallyHyperbolic (h : C.IsHyperbolic) (hD : C.HasOrder D) : D.GloballyHyperbolic :=
  (hD.compactJ_iff.2 h.compactJ).globallyHyperbolic (hD.isCausal_iff.2 h.isCausal)

/-- **For a tarentin causality with the order of `C`, hyperbolic is « no full cone and globally hyperbolic ».** -/
theorem isHyperbolic_iff_globallyHyperbolic [T2Space M] (hD : C.HasOrder D) (hT : D.Tarentin) :
    C.IsHyperbolic ↔ (∀ x, IsRegularCone (coneAt C.carrier x)) ∧ D.GloballyHyperbolic :=
  ⟨fun h ↦ ⟨h.regular, h.globallyHyperbolic hD⟩, fun h ↦
    ⟨h.1, hD.isCausal_iff.1 h.2.1, hD.compactJ_iff.1 (Causality.CausallyCompact.compactJ hT h.2.2)⟩⟩

/-- **Bernard–Suhr, Proposition 1.6**: for a cone pair whose open cones are nowhere empty, `J(p, q)` compact for all `p`, `q` gives
`J(K, K')` compact for all compact `K`, `K'`. Full cones allowed, causality not asked. -/
theorem _root_.Causal.ConePair.compactJ_of_causallyCompact [T2Space M] (P : ConePair E M)
    (ht : ∀ x, (coneAt P.timelike.carrier x).Nonempty) (h : P.causality.CausallyCompact) : P.causality.CompactJ :=
  h.compactJ (ConePair.tarentin ht)

/-- For a cone pair whose open cones are nowhere empty, hyperbolic is « no full cone and globally hyperbolic ». -/
theorem _root_.Causal.ConePair.isHyperbolic_iff [T2Space M] (P : ConePair E M)
    (ht : ∀ x, (coneAt P.timelike.carrier x).Nonempty) :
    P.causal.IsHyperbolic ↔ (∀ x, IsRegularCone (coneAt P.causal.carrier x)) ∧ P.causality.GloballyHyperbolic :=
  isHyperbolic_iff_globallyHyperbolic P.hasOrder (ConePair.tarentin ht)

/-! ### Closedness, exhaustion, chains -/

section Closed

variable [T2Space M] [LocallyCompactSpace M]

/-- **The causal order of a hyperbolic field is closed** (Bernard–Suhr, Lemma 5.11). -/
theorem IsHyperbolic.isClosed_le (h : C.IsHyperbolic) : IsClosed {z : M × M | ConeLe C.withZero univ z.1 z.2} :=
  h.compactJ.isClosed_le

theorem IsHyperbolic.isClosed_Jplus (h : C.IsHyperbolic) {K : Set M} (hK : IsCompact K) :
    IsClosed (C.causality.Jplus ⊤ K) := Causality.isClosed_Jplus_of_isCompact h.compactJ.isClosed_le hK

theorem IsHyperbolic.isClosed_Jminus (h : C.IsHyperbolic) {K : Set M} (hK : IsCompact K) :
    IsClosed (C.causality.Jminus ⊤ K) := Causality.isClosed_Jminus_of_isCompact h.compactJ.isClosed_le hK

/-- A chain of causally related points in a compact set converges. -/
theorem IsHyperbolic.exists_tendsto_of_chain (h : C.IsHyperbolic) {K : Set M} (hK : IsCompact K) {x : ℕ → M}
    (hx : ∀ n, x n ∈ K) (hchain : ∀ n, ConeLe C.withZero univ (x n) (x (n + 1))) :
    ∃ y ∈ K, Tendsto x atTop (𝓝 y) ∧ ∀ n, ConeLe C.withZero univ (x n) y :=
  h.isCausal.exists_tendsto_of_chain h.compactJ.isClosed_le hK hx hchain

/-- **Criterion**: no full cone, causal, `≤` closed, and `J(K, K)` in a compact set for each compact `K`. -/
theorem isHyperbolic_iff : C.IsHyperbolic ↔ (∀ x, IsRegularCone (coneAt C.carrier x)) ∧ C.causality.IsCausal ∧
    IsClosed {z : M × M | ConeLe C.withZero univ z.1 z.2} ∧
      ∀ K, IsCompact K → ∃ L, IsCompact L ∧ C.causality.Jplus ⊤ K ∩ C.causality.Jminus ⊤ K ⊆ L :=
  ⟨fun h ↦ ⟨h.regular, h.isCausal, Causality.compactJ_iff.1 h.compactJ⟩, fun h ↦
    ⟨h.1, h.2.1, Causality.compactJ_iff.2 h.2.2⟩⟩

omit [T2Space M] [LocallyCompactSpace M] in
/-- **Criterion on an exhaustion**: `J(K_i, K_i)` in a compact set for each `i` is enough. -/
theorem isHyperbolic_of_exhaustion (K : CompactExhaustion M) (hr : ∀ x, IsRegularCone (coneAt C.carrier x))
    (hc : C.causality.IsCausal) (hle : IsClosed {z : M × M | ConeLe C.withZero univ z.1 z.2})
    (h : ∀ i, ∃ L, IsCompact L ∧ C.causality.Jplus ⊤ (K i) ∩ C.causality.Jminus ⊤ (K i) ⊆ L) : C.IsHyperbolic :=
  ⟨hr, hc, Causality.compactJ_of_isClosed_le hle K (fun _ hL ↦ by
    obtain ⟨n, hn⟩ := hL.elim_directed_cover (fun n ↦ interior (K n)) (fun _ ↦ isOpen_interior)
      (fun x _ ↦ by
        obtain ⟨n, hn⟩ := K.exists_mem_nhds x
        exact mem_iUnion.2 ⟨n, mem_interior_iff_mem_nhds.2 hn⟩)
      (Monotone.directed_le fun _ _ hmn ↦ interior_mono (K.subset hmn))
    exact ⟨n, hn.trans interior_subset⟩) h⟩

omit [T2Space M] in
/-- **An exhaustion adapted to a hyperbolic field**: `J(K_i, K_i)` is in the interior of `K_{i+1}`. -/
theorem IsHyperbolic.exists_exhaustion [SigmaCompactSpace M] (h : C.IsHyperbolic) :
    ∃ K : CompactExhaustion M, ∀ i, C.causality.Jplus ⊤ (K i) ∩ C.causality.Jminus ⊤ (K i) ⊆ interior (K (i + 1)) :=
  h.compactJ.exists_exhaustion

end Closed

/-! ### Time reversal -/

/-- The order of the reversed field is the reversed order. -/
theorem hasOrder_reverse (C : ClosedConeField E M) : C.reverse.HasOrder C.causality.dual := fun x y ↦ by
  have h1 : (ConePair.ofClosed C).reverse.causality.le ⊤ x y ↔ C.causality.dual.le ⊤ x y := by
    rw [ConePair.reverse_causality]; rfl
  exact h1.symm

/-- **The reversed field of a hyperbolic one is hyperbolic.** -/
theorem IsHyperbolic.reverse (h : C.IsHyperbolic) : C.reverse.IsHyperbolic where
  regular x := by
    obtain ⟨p, hp⟩ := h.regular x
    exact ⟨-p, fun v hv ↦ by simpa using hp (-v) hv⟩
  isCausal := (hasOrder_reverse C).isCausal_iff.1 (Causality.dual_isCausal.2 h.isCausal)
  compactJ := (hasOrder_reverse C).compactJ_iff.1 h.compactJ.dual

end ClosedConeField

end Causal
