import Causal.Hierarchy.Steps

/-!
# Stability in the space of causalities: a wider relation without loop gives stable causality

ETT layer: no model, no metric. Target `T-abs-hierarchy-steps` (item 1), for the lecture notes `lectures/ett`, chapter « The global hierarchy ». No
label of `ETT.tex` is marked. Only the relation `≤` is used.

For a smooth metric, « stably causal » says that the cones can be opened a little without making a loop. Here a relation `W` on `M` is **wider** than
`C` if, for all `x ≠ y` with `x ≤ y`, the pair `(x, y)` is in the interior of `{(z, z') | W z z'}` (`Causality.WiderRel`); a causality `C'` is wider
than `C` on `M` if its relation `≤'` on `M` is (`Causality.Wider`).

* **`WiderRel.hull`**: `M` locally compact Hausdorff, causally arc-connected, `≤` locally closed, `W` transitive and wider than `C`. Then `W` is wider
  than the closed hull of `≤` too: if `(x, y)` is in the hull and `x ≠ y`, then `(x, y)` is in the interior of `W`. So `x = y` or `W x y`
  (`WiderRel.eq_or_of_hull`).
* **`WiderRel.stablyCausal`**, **`Wider.stablyCausal`**: if moreover `W` has no loop, `C` is stably causal.
* **`LeLocallyClosed.stablyCausal_iff_exists_widerRel`**: with a countable basis, `C` is stably causal if and only if there is a transitive relation
  without loop which is wider than `C`. The relation is given by a strict clock `T`: `x = y` or `T x < T y`.
* `timelikeLine_wider_self`: the hypotheses hold together on the timelike line.
* The relation cannot be taken to be a causality: `Causal.branching_not_exists_wider_isCausal` (`Hierarchy/ExampleFork`).

## The proof

Let `O` be open with `≤_O` closed in `O × O`, and `K ⊆ O` compact. A relation `R` *exits* (`Exits`) if, for `R x y` with `x ∈ int K`, either `y ∈ K`
and `x ≤_O y`, or there is `v ∈ ∂K` with `x ≤_O v` and `R v y`. Let `R` be *good* (`Good`) if it contains `≤`, exits, exits for the opposite relations,
and if `R x y`, `x ≠ y` put `(x, y)` in the interior of `W`. The relation `≤` is good, and a union of good relations, the transitive closure of a good
one, and the closure of a good one are good. So the union of all the good relations is good, transitive and closed, and it contains the hull. No Zorn.

## Hypothesis checklist

| the brief | here |
|---|---|
| `M` locally compact spacetime | ✓ locally compact, Hausdorff; ⚠ weakened: a countable basis only for `stablyCausal_iff_exists_widerRel` |
| causally arc-connected | ✓ carried, on `≤` alone |
| `≤` locally closed | ✓ carried: `LeLocallyClosed` |
| `C'` a causality | ⚠ weakened: a transitive relation on `M` |
| `C'` without time loop | ⚠ weakened: not used for « `x = y` or `x ≤' y` », only for « stably causal » |

## SCOPE (disclosed)

* « Wider » reads `≤` and `≤'` on `M` only, not on the smaller open sets.
* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Relation

namespace Causal.Causality

universe u

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {W R : M → M → Prop}

/-- **A relation `W` wider than `C`**: for all `x ≠ y` with `x ≤ y`, `(x, y)` is in the interior of `W`. -/
def WiderRel (C : Causality M) (W : M → M → Prop) : Prop :=
  ∀ ⦃x y : M⦄, C.le ⊤ x y → x ≠ y → (x, y) ∈ interior {z : M × M | W z.1 z.2}

/-- **A causality `C'` wider than `C`** on `M`: for all `x ≠ y` with `x ≤ y`, `(x, y)` is in the interior of `{(z, z') | z ≤' z'}`. -/
def Wider (C C' : Causality M) : Prop := C.WiderRel (C'.le ⊤)

/-! ## Relations which exit by the boundary -/

/-- `≤_O` is closed in `O × O`, with the closure in `M × M`. -/
private def ClosedOn (C : Causality M) (O : Opens M) : Prop :=
  closure {z : M × M | C.le O z.1 z.2} ∩ ((O : Set M) ×ˢ (O : Set M)) ⊆ {z : M × M | C.le O z.1 z.2}

private theorem ClosedOn.dual {O : Opens M} (h : ClosedOn C O) : ClosedOn C.dual O := by
  rintro ⟨x, y⟩ ⟨hz, hx, hy⟩
  have : (y, x) ∈ closure {z : M × M | C.le O z.1 z.2} := by
    have h1 := image_closure_subset_closure_image (s := {z : M × M | C.dual.le O z.1 z.2}) continuous_swap ⟨(x, y), hz, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    exact hab
  exact h ⟨this, hy, hx⟩

/-- `R` passes at the boundary of every small compact set `K` from the interior of which it starts, if it leaves `K`, and arrives there by `≤_O`. -/
private def Exits (C : Causality M) (R : M → M → Prop) : Prop :=
  ∀ (O : Opens M) (K : Set M), ClosedOn C O → IsCompact K → K ⊆ (O : Set M) → ∀ x y, R x y → x ∈ interior K →
    (y ∈ K ∧ C.le O x y) ∨ ∃ v ∈ frontier K, C.le O x v ∧ R v y

/-- The closure of a relation. -/
private def Clos (R : M → M → Prop) (x y : M) : Prop := (x, y) ∈ closure {z : M × M | R z.1 z.2}

private theorem exits_le [T2Space M] (hC : C.forget.CausallyArcConnected) : Exits C (C.le ⊤) := fun O K _ hK hKO x y hxy hx => by
  rcases le_opens_or_exists_frontier (C := C.forget.dual) (dual_causallyArcConnectedOn.2 hC) hK.isClosed hKO hx hxy with h | ⟨v, hv, hvy, hxv⟩
  · exact Or.inl h
  · exact Or.inr ⟨v, hv, hxv, hvy⟩

private theorem Exits.transGen (h : Exits C R) : Exits C (TransGen R) := fun O K hO hK hKO x y hxy hx => by
  induction hxy with
  | single hxy =>
    rcases h O K hO hK hKO _ _ hxy hx with h1 | ⟨v, hv, h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨v, hv, h1, .single h2⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hb, hxb⟩ | ⟨v, hv, h1, h2⟩
    · by_cases hbi : b ∈ interior K
      · rcases h O K hO hK hKO _ _ hbc hbi with ⟨hc, h1⟩ | ⟨v, hv, h1, h2⟩
        · exact Or.inl ⟨hc, C.le_trans hxb h1⟩
        · exact Or.inr ⟨v, hv, C.le_trans hxb h1, .single h2⟩
      · exact Or.inr ⟨b, ⟨subset_closure hb, hbi⟩, hxb, .single hbc⟩
    · exact Or.inr ⟨v, hv, h1, h2.tail hbc⟩

private theorem Exits.clos [T2Space M] (h : Exits C R) : Exits C (Clos R) := fun O K hO hK hKO x y hxy hx => by
  have hKc : IsClosed K := hK.isClosed
  have hF : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hKc.frontier_subset
  have hxO : x ∈ O := hKO (interior_subset hx)
  by_contra hn
  push Not at hn
  obtain ⟨hn1, hn2⟩ := hn
  -- near `(x, y)` no pair of `R` passes at the boundary
  have h1 : ∀ᶠ q : M × M in 𝓝 (x, y), ∀ v ∈ frontier K, ¬ (C.le O q.1 v ∧ R v q.2) := by
    refine hF.eventually_forall_of_forall_eventually fun v hv => ?_
    by_cases hxv : C.le O x v
    · have h3 : ∀ᶠ q : (M × M) × M in 𝓝 ((x, y), v), (q.2, q.1.2) ∉ closure {z : M × M | R z.1 z.2} :=
        (isClosed_closure.preimage (by fun_prop : Continuous fun q : (M × M) × M => (q.2, q.1.2))).isOpen_compl.mem_nhds (hn2 v hv hxv)
      exact h3.mono fun q hq hn => hq (subset_closure hn.2)
    · have h2 : (x, v) ∉ closure {z : M × M | C.le O z.1 z.2} := fun hc => hxv (hO ⟨hc, hxO, hKO (hKc.frontier_subset hv)⟩)
      have h3 : ∀ᶠ q : (M × M) × M in 𝓝 ((x, y), v), (q.1.1, q.2) ∉ closure {z : M × M | C.le O z.1 z.2} :=
        (isClosed_closure.preimage (by fun_prop : Continuous fun q : (M × M) × M => (q.1.1, q.2))).isOpen_compl.mem_nhds h2
      exact h3.mono fun q hq hn => hq (subset_closure hn.1)
  -- nor is there one which stays in `K`
  have h2 : ∀ᶠ q : M × M in 𝓝 (x, y), ¬ (q.2 ∈ K ∧ C.le O q.1 q.2) := by
    by_cases hy : y ∈ K
    · have h3 : (x, y) ∉ closure {z : M × M | C.le O z.1 z.2} := fun hc => hn1 hy (hO ⟨hc, hxO, hKO hy⟩)
      exact Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds h3) fun q hq hn => hq (subset_closure hn.2)
    · exact Filter.Eventually.mono ((hKc.preimage continuous_snd).isOpen_compl.mem_nhds hy) fun q hq hn => hq hn.1
  have h3 : ∀ᶠ q : M × M in 𝓝 (x, y), q.1 ∈ interior K := (isOpen_interior.preimage continuous_fst).mem_nhds hx
  obtain ⟨q, hqR, h4, h5, h6⟩ := ((mem_closure_iff_frequently.1 hxy).and_eventually (h1.and (h2.and h3))).exists
  rcases h O K hO hK hKO _ _ hqR h6 with h7 | ⟨v, hv, h7⟩
  · exact h5 h7
  · exact h4 v hv h7

/-! ## Good relations -/

/-- The relations of the proof: they contain `≤`, they exit at both ends, and `W` is wider than them. -/
private structure Good (C : Causality M) (W R : M → M → Prop) : Prop where
  of_le : ∀ ⦃x y⦄, C.le ⊤ x y → R x y
  exits : Exits C R
  enters : Exits C.dual fun x y => R y x
  wide : ∀ ⦃x y⦄, R x y → x ≠ y → (x, y) ∈ interior {z : M × M | W z.1 z.2}

private theorem good_le [T2Space M] (hC : C.forget.CausallyArcConnected) (hW : C.WiderRel W) : Good C W (C.le ⊤) :=
  ⟨fun _ _ h => h, exits_le hC, exits_le (C := C.dual) (dual_causallyArcConnectedOn.2 hC), hW⟩

private theorem interior_trans (hWt : ∀ x y z, W x y → W y z → W x z) {x y z : M} (h : (x, y) ∈ interior {z : M × M | W z.1 z.2})
    (h' : (y, z) ∈ interior {z : M × M | W z.1 z.2}) : (x, z) ∈ interior {z : M × M | W z.1 z.2} := by
  rw [mem_interior_iff_mem_nhds] at h h' ⊢
  have h1 : ∀ᶠ a in 𝓝 x, W a y := (Continuous.prodMk_left y).continuousAt.preimage_mem_nhds h
  have h2 : ∀ᶠ b in 𝓝 z, W y b := (Continuous.prodMk_right y).continuousAt.preimage_mem_nhds h'
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk h2] with q hq using hWt _ _ _ hq.1 hq.2

private theorem Good.transGen (hWt : ∀ x y z, W x y → W y z → W x z) (h : Good C W R) : Good C W (TransGen R) where
  of_le _ _ hxy := .single (h.of_le hxy)
  exits := h.exits.transGen
  enters := by
    have := h.enters.transGen
    rwa [show TransGen (fun x y => R y x) = fun x y => TransGen R y x from funext₂ fun x y => propext transGen_swap] at this
  wide x y hxy := by
    induction hxy with
    | single hxy => exact h.wide hxy
    | @tail b c _ hbc ih =>
      intro hne
      by_cases h1 : x = b
      · exact h.wide (h1 ▸ hbc) hne
      · by_cases h2 : b = c
        · exact h2 ▸ ih h1
        · exact interior_trans hWt (ih h1) (h.wide hbc h2)

/-- The step of the limit: near `x`, the points which follow by `≤_O` and are on the boundary of `K` follow all the points near `x` by `W`. -/
private theorem eventually_wide [T2Space M] (hW : C.WiderRel W) {O : Opens M} {K : Set M} (hO : ClosedOn C O) (hK : IsCompact K)
    (hKO : K ⊆ (O : Set M)) {x : M} (hx : x ∈ interior K) : ∀ᶠ q : M × M in 𝓝 (x, x), ∀ v ∈ frontier K, C.le O q.1 v → W q.2 v := by
  have hKc : IsClosed K := hK.isClosed
  have hF : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hKc.frontier_subset
  refine hF.eventually_forall_of_forall_eventually fun v hv => ?_
  by_cases hxv : C.le O x v
  · have hne : x ≠ v := fun e => (e ▸ hv).2 hx
    have h1 : ∀ᶠ z : M × M in 𝓝 (x, v), W z.1 z.2 := mem_interior_iff_mem_nhds.1 (hW (C.le_mono le_top hxv) hne)
    have hc : Filter.Tendsto (fun q : (M × M) × M => (q.1.2, q.2)) (𝓝 ((x, x), v)) (𝓝 (x, v)) :=
      (by fun_prop : Continuous fun q : (M × M) × M => (q.1.2, q.2)).tendsto ((x, x), v)
    have h2 : ∀ᶠ q : (M × M) × M in 𝓝 ((x, x), v), W q.1.2 q.2 := hc.eventually h1
    exact h2.mono fun q hq _ => hq
  · have h2 : (x, v) ∉ closure {z : M × M | C.le O z.1 z.2} := fun hc =>
      hxv (hO ⟨hc, hKO (interior_subset hx), hKO (hKc.frontier_subset hv)⟩)
    have h3 : ∀ᶠ q : (M × M) × M in 𝓝 ((x, x), v), (q.1.1, q.2) ∉ closure {z : M × M | C.le O z.1 z.2} :=
      (isClosed_closure.preimage (by fun_prop : Continuous fun q : (M × M) × M => (q.1.1, q.2))).isOpen_compl.mem_nhds h2
    exact h3.mono fun q hq hn => (hq (subset_closure hn)).elim

private theorem WiderRel.dual (hW : C.WiderRel W) : C.dual.WiderRel fun x y => W y x := fun x y hxy hne => by
  have h1 : ∀ᶠ z : M × M in 𝓝 (y, x), W z.1 z.2 := mem_interior_iff_mem_nhds.1 (hW (x := y) (y := x) hxy hne.symm)
  exact mem_interior_iff_mem_nhds.2 ((continuous_swap.tendsto (x, y)).eventually h1)

private theorem Good.clos [T2Space M] [LocallyCompactSpace M] (hL : C.LeLocallyClosed) (hW : C.WiderRel W)
    (hWt : ∀ x y z, W x y → W y z → W x z) (h : Good C W R) : Good C W (Clos R) where
  of_le _ _ hxy := subset_closure (h.of_le hxy)
  exits := h.exits.clos
  enters := by
    have := h.enters.clos
    rwa [show Clos (fun x y => R y x) = fun x y => Clos R y x from funext₂ fun x y => propext ?_] at this
    have hs : closure {z : M × M | R z.2 z.1} = Prod.swap ⁻¹' closure {z : M × M | R z.1 z.2} :=
      ((Homeomorph.prodComm M M).preimage_closure {z : M × M | R z.1 z.2}).symm
    exact iff_of_eq (congrArg ((x, y) ∈ ·) hs)
  wide x y hxy hne := by
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne
    obtain ⟨O₁, hxO, hO₁A, hO₁⟩ := hL.exists_closure_subset x (hA.mem_nhds hxA)
    obtain ⟨O₀, hyO, hO₀B, hO₀⟩ := hL.exists_closure_subset y (hB.mem_nhds hyB)
    obtain ⟨K₁, hK₁, hKO₁, hKc₁⟩ := local_compact_nhds (O₁.isOpen.mem_nhds hxO)
    obtain ⟨K₀, hK₀, hKO₀, hKc₀⟩ := local_compact_nhds (O₀.isOpen.mem_nhds hyO)
    have hx := mem_interior_iff_mem_nhds.2 hK₁
    have hy := mem_interior_iff_mem_nhds.2 hK₀
    have hdisj : Disjoint K₁ K₀ := hAB.mono (hKO₁.trans hO₁A) (hKO₀.trans hO₀B)
    have h1 := eventually_wide hW hO₁ hKc₁ hKO₁ hx
    have h0 := eventually_wide hW.dual (ClosedOn.dual hO₀) hKc₀ hKO₀ hy
    rw [nhds_prod_eq] at h1 h0
    obtain ⟨V₁, hV₁, hVV₁⟩ := Filter.mem_prod_self_iff.1 h1
    obtain ⟨V₀, hV₀, hVV₀⟩ := Filter.mem_prod_self_iff.1 h0
    obtain ⟨⟨a, b⟩, hab, haV, hbV⟩ := mem_closure_iff_nhds.1 hxy _
      (prod_mem_nhds (Filter.inter_mem hV₁ (interior_mem_nhds.2 hK₁)) (Filter.inter_mem hV₀ (interior_mem_nhds.2 hK₀))) |>.imp
        fun q hq => (⟨hq.2, hq.1.1, hq.1.2⟩ : R q.1 q.2 ∧ q.1 ∈ V₁ ∩ interior K₁ ∧ q.2 ∈ V₀ ∩ interior K₀)
    have hbK₁ : b ∉ K₁ := fun hb => disjoint_left.1 hdisj hb (interior_subset hbV.2)
    obtain ⟨v, hv, hav, hvb⟩ : ∃ v ∈ frontier K₁, C.le O₁ a v ∧ R v b :=
      (h.exits O₁ K₁ hO₁ hKc₁ hKO₁ _ _ hab haV.2).resolve_left fun h => hbK₁ h.1
    have hvK₁ : v ∈ K₁ := hKc₁.isClosed.frontier_subset hv
    have hvK₀ : v ∉ K₀ := fun hv => disjoint_left.1 hdisj hvK₁ hv
    obtain ⟨w, hw, hwb, hvw⟩ : ∃ w ∈ frontier K₀, C.dual.le O₀ b w ∧ R v w :=
      (h.enters O₀ K₀ (ClosedOn.dual hO₀) hKc₀ hKO₀ _ _ hvb hbV.2).resolve_left fun h => hvK₀ h.1
    have hvw' : W v w := interior_subset (s := {z : M × M | W z.1 z.2}) (h.wide hvw fun e => hvK₀ (e ▸ hKc₀.isClosed.frontier_subset hw))
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (prod_mem_nhds hV₁ hV₀) ?_)
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    exact hWt _ _ _ (hVV₁ (mk_mem_prod haV.1 hx') v hv hav) (hWt _ _ _ hvw' (hVV₀ (mk_mem_prod hbV.1 hy') w hw hwb))

/-- The union of all the good relations. -/
private def AllGood (C : Causality M) (W : M → M → Prop) (x y : M) : Prop := ∃ R, Good C W R ∧ R x y

private theorem good_allGood (h : Good C W R) : Good C W (AllGood C W) where
  of_le _ _ hxy := ⟨R, h, h.of_le hxy⟩
  exits O K hO hK hKO x y := by
    rintro ⟨S, hS, hxy⟩ hx
    exact (hS.exits O K hO hK hKO x y hxy hx).imp_right fun ⟨v, hv, h1, h2⟩ => ⟨v, hv, h1, S, hS, h2⟩
  enters O K hO hK hKO x y := by
    rintro ⟨S, hS, hxy⟩ hx
    exact (hS.enters O K hO hK hKO x y hxy hx).imp_right fun ⟨v, hv, h1, h2⟩ => ⟨v, hv, h1, S, hS, h2⟩
  wide := by
    rintro x y ⟨S, hS, hxy⟩ hne
    exact hS.wide hxy hne

/-! ## The theorems -/

/-- **A transitive relation wider than `≤` is wider than its closed hull**, on a locally compact Hausdorff spacetime which is causally arc-connected
and locally closed. -/
theorem WiderRel.hull [T2Space M] [LocallyCompactSpace M] (hW : C.WiderRel W) (hWt : ∀ x y z, W x y → W y z → W x z)
    (hC : C.forget.CausallyArcConnected) (hL : C.LeLocallyClosed) {x y : M} (h : C.hull x y) (hne : x ≠ y) :
    (x, y) ∈ interior {z : M × M | W z.1 z.2} := by
  have hG : Good C W (AllGood C W) := good_allGood (good_le hC hW)
  have hmax : ∀ {S : M → M → Prop}, Good C W S → ∀ {a b}, S a b → AllGood C W a b := fun hS _ _ hab => ⟨_, hS, hab⟩
  refine hG.wide (hull_minimal (r := AllGood C W) ?_ (fun a => hG.of_le (C.le_refl trivial)) (fun a b c hab hbc => ?_) (fun _ _ h => hG.of_le h) h) hne
  · exact closure_subset_iff_isClosed.1 fun q hq => hmax (hG.clos hL hW hWt) hq
  · exact hmax (hG.transGen hWt) (.tail (.single hab) hbc)

/-- If `(x, y)` is in the closed hull of `≤`, then `x = y` or `W x y`, for every transitive relation `W` wider than `≤`. -/
theorem WiderRel.eq_or_of_hull [T2Space M] [LocallyCompactSpace M] (hW : C.WiderRel W) (hWt : ∀ x y z, W x y → W y z → W x z)
    (hC : C.forget.CausallyArcConnected) (hL : C.LeLocallyClosed) {x y : M} (h : C.hull x y) : x = y ∨ W x y :=
  or_iff_not_imp_left.2 fun hne => interior_subset (s := {z : M × M | W z.1 z.2}) (hW.hull hWt hC hL h hne)

/-- **A transitive relation without loop, wider than `≤`, makes `M` stably causal.** -/
theorem WiderRel.stablyCausal [T2Space M] [LocallyCompactSpace M] (hW : C.WiderRel W) (hWt : ∀ x y z, W x y → W y z → W x z)
    (hWa : ∀ x y, W x y → W y x → x = y) (hC : C.forget.CausallyArcConnected) (hL : C.LeLocallyClosed) : C.StablyCausal := fun x y hxy hyx => by
  rcases hW.eq_or_of_hull hWt hC hL hxy with h | h
  · exact h
  · exact (hW.eq_or_of_hull hWt hC hL hyx).elim Eq.symm fun h' => hWa x y h h'

/-- **If there is a causality `C'` wider than `C` and without time loop, then the closed hull of `≤` is contained in `≤'`, and `C` is stably
causal.** -/
theorem Wider.stablyCausal [T2Space M] [LocallyCompactSpace M] {C' : Causality M} (hW : C.Wider C') (hC' : C'.IsCausal)
    (hC : C.forget.CausallyArcConnected) (hL : C.LeLocallyClosed) : (∀ x y, C.hull x y → x = y ∨ C'.le ⊤ x y) ∧ C.StablyCausal :=
  ⟨fun _ _ h => WiderRel.eq_or_of_hull hW (fun _ _ _ => C'.le_trans) hC hL h,
    WiderRel.stablyCausal hW (fun _ _ _ => C'.le_trans) (fun _ _ h h' => hC' h h') hC hL⟩

/-- A strict clock `T` gives a wider relation which is an order: `x = y` or `T x < T y`. -/
theorem HasTimeFunction.exists_widerRel (h : C.HasTimeFunction) : ∃ W : M → M → Prop, C.WiderRel W ∧ (∀ x, W x x) ∧
    (∀ x y z, W x y → W y z → W x z) ∧ ∀ x y, W x y → W y x → x = y := by
  obtain ⟨T, hT, hs⟩ := h
  refine ⟨fun x y => x = y ∨ T x < T y, fun x y hxy hne => ?_, fun _ => Or.inl rfl, ?_, ?_⟩
  · exact interior_maximal (fun _ h => Or.inr h) (isOpen_lt (hT.comp continuous_fst) (hT.comp continuous_snd)) (hs x y hxy hne)
  · rintro x y z (rfl | h) (rfl | h')
    exacts [Or.inl rfl, Or.inr h', Or.inr h, Or.inr (h.trans h')]
  · rintro x y (h | h) (h' | h')
    exacts [h, h, h'.symm, absurd h' h.asymm]

/-- **Stably causal iff the relation can be made wider without a loop**, as a relation on `M`: on a locally compact spacetime, causally arc-connected
and locally closed. -/
theorem LeLocallyClosed.stablyCausal_iff_exists_widerRel [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] (hL : C.LeLocallyClosed)
    (hC : C.forget.CausallyArcConnected) : C.StablyCausal ↔ ∃ W : M → M → Prop, C.WiderRel W ∧ (∀ x, W x x) ∧
      (∀ x y z, W x y → W y z → W x z) ∧ ∀ x y, W x y → W y x → x = y :=
  ⟨fun h => h.hasTimeFunction.exists_widerRel, fun ⟨_, h1, _, h2, h3⟩ => h1.stablyCausal h2 h3 hC hL⟩

/-! ### On the timelike line -/

/-- **Witness** (kb/0011): the hypotheses of `Wider.stablyCausal` hold together on the timelike line, which is wider than itself. -/
theorem timelikeLine_wider_self : timelikeLine.Wider timelikeLine ∧ timelikeLine.IsCausal ∧ timelikeLine.forget.CausallyArcConnected ∧
    timelikeLine.LeLocallyClosed := by
  refine ⟨fun x y hxy hne => ?_, timelikeLine_isCausal, timelikeLine_causallyArcConnected.forget, fun p N hN => ?_⟩
  · refine interior_maximal (t := {z : ℝ × ℝ | z.1 < z.2}) (fun z hz => timelikeLine_le.2 ⟨(show z.1 < z.2 from hz).le, subset_univ _⟩)
      (isOpen_lt continuous_fst continuous_snd) (lt_of_le_of_ne (timelikeLine_le.1 hxy).1 hne)
  · obtain ⟨a, b, hp, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
    refine ⟨⟨Ioo a b, isOpen_Ioo⟩, hp, hab, ?_⟩
    have h : IsClosed {z : Ioo a b × Ioo a b | z.1.1 ≤ z.2.1} := _root_.isClosed_le (by fun_prop) (by fun_prop)
    refine (congrArg IsClosed (Set.ext fun z => ?_)).mpr h
    exact ⟨fun h => (timelikeLine_le.1 h).1, fun h => timelikeLine_le.2 ⟨h, ordConnected_Ioo.out z.1.2 z.2.2⟩⟩

end Causal.Causality
