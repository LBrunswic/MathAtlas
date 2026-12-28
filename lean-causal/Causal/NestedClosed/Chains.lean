import Causal.NestedCausalities

/-!
# Limits of causal pairs, one convex set after the other

ETT programme, layer 1 (T-abs-nested-local-closedness). **No label is marked.** The compactness argument of
`Causal.NestedClosed`.

`C'` is wider than `C` on the open set `W`. A compact `K` is covered by the interiors of finitely many
`Q i`, with `Q i ⊆ int (V i)`, `V i` compact and causally convex in `W` for `C'`, and `V i ⊆ U i`, where a
limit in `U i × U i` of pairs `≤_{U i}` of `C` is a pair `≤_W` of `C`. Since `C` glues, `x ≤_W y` is a
chain of steps, each in a small open set. By convexity the chain leaves `V i` once and for all, at a point
`w` with `x ≤_{U i} w` (`exists_exit`). So a limit of pairs of `K` is reached in at most as many bounds as
there are indices (`le_of_tendsto_chain`), and it is a pair of `C` (`le_of_mem_closure`).

No causal curve, no metric and no countability is used, and nothing is asked of `C` but the hypothesis on
the `U i`: `C` need not be causally arc-connected.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NestedClosed

open Set TopologicalSpace Topology Filter Relation Causality

variable {M : Type*} [TopologicalSpace M] {C C' : Causality M} {W : Opens M}
  {t D : Finset M} {Q V : M → Set M} {U : M → Opens M}

/-- An open set adapted to the finite family: small beside each `V i` and each `Q i`. -/
def Adapted (t : Finset M) (Q V : M → Set M) (U : M → Opens M) (O : Opens M) : Prop :=
  ∀ i ∈ t, ((O : Set M) ⊆ U i ∨ Disjoint (O : Set M) (V i)) ∧
    ((O : Set M) ⊆ V i ∨ Disjoint (O : Set M) (Q i))

/-- The adapted open sets cover. -/
theorem exists_adapted (hV : ∀ i ∈ t, IsClosed (V i)) (hQ : ∀ i ∈ t, IsClosed (Q i))
    (hVU : ∀ i ∈ t, V i ⊆ U i) (hQV : ∀ i ∈ t, Q i ⊆ interior (V i)) (x : M) :
    ∃ O : Opens M, Adapted t Q V U O ∧ x ∈ O := by
  classical
  let A : M → Set M := fun i => (if x ∈ V i then (U i : Set M) else (V i)ᶜ) ∩
    if x ∈ Q i then interior (V i) else (Q i)ᶜ
  have hAo : ∀ i ∈ t, IsOpen (A i) := fun i hi => by
    refine IsOpen.inter ?_ ?_
    · split_ifs
      · exact (U i).isOpen
      · exact (hV i hi).isOpen_compl
    · split_ifs
      · exact isOpen_interior
      · exact (hQ i hi).isOpen_compl
  refine ⟨⟨⋂ i ∈ t, A i, isOpen_biInter_finset hAo⟩, fun i hi => ?_, ?_⟩
  · have h1 : (⋂ i ∈ t, A i) ⊆ A i := biInter_subset_of_mem hi
    constructor
    · by_cases h : x ∈ V i
      · exact Or.inl fun z hz => by simpa [h] using (h1 hz).1
      · exact Or.inr (disjoint_left.2 fun z hz => by simpa [h] using (h1 hz).1)
    · by_cases h : x ∈ Q i
      · exact Or.inl fun z hz => interior_subset (by simpa [h] using (h1 hz).2)
      · exact Or.inr (disjoint_left.2 fun z hz => by simpa [h] using (h1 hz).2)
  · refine mem_iInter₂.2 fun i hi => ⟨?_, ?_⟩
    · split_ifs with h
      · exact hVU i hi h
      · exact h
    · split_ifs with h
      · exact hQV i hi h
      · exact h

/-- One step of a chain: a relation in an adapted open set, whose end avoids the `V i`, `i ∈ D`. -/
def Step (C : Causality M) (W : Opens M) (t : Finset M) (Q V : M → Set M) (U : M → Opens M)
    (D : Finset M) (a b : M) : Prop :=
  (∃ O : Opens M, Adapted t Q V U O ∧ C.le (W ⊓ O) a b) ∧ ∀ i ∈ D, b ∉ V i

theorem Step.le {a b : M} (h : Step C W t Q V U D a b) : C.le W a b :=
  let ⟨⟨_, _, h⟩, _⟩ := h
  C.le_mono inf_le_left h

/-- A causal relation of `W` is a chain of steps: `C` glues. -/
theorem reflTransGen_step (hV : ∀ i ∈ t, IsClosed (V i)) (hQ : ∀ i ∈ t, IsClosed (Q i))
    (hVU : ∀ i ∈ t, V i ⊆ U i) (hQV : ∀ i ∈ t, Q i ⊆ interior (V i)) {x y : M}
    (h : C.le W x y) : ReflTransGen (Step C W t Q V U ∅) x y := by
  refine ((C.glues W {O | Adapted t Q V U O} (fun x _ => ?_) W le_rfl x y).1 h).to_reflTransGen.mono ?_
  · obtain ⟨O, hO, hx⟩ := exists_adapted hV hQ hVU hQV x
    exact ⟨O, hO, hx⟩
  · rintro a b ⟨O, hO, hab⟩
    exact ⟨⟨O, hO, hab⟩, by simp⟩

theorem le_of_reflTransGen {a b : M} (ha : a ∈ W) (h : ReflTransGen (Step C W t Q V U D) a b) :
    C.le W a b := by
  induction h with
  | refl => exact C.le_refl ha
  | tail _ h ih => exact C.le_trans ih h.le

/-- **The exit.** A chain from `a ∈ V i` to `y` has a point `w ∈ V i` with `a ≤_{U i} w`, which is `y`, or
is off `Q i` and after which the chain avoids `V i`. -/
theorem exists_exit [DecidableEq M] (hle : ∀ x y, C.le W x y → C'.le W x y) {i : M} (hi : i ∈ t)
    (hVU : V i ⊆ U i) (hVW : C'.CausallyConvexIn (V i) W) {a y : M}
    (h : ReflTransGen (Step C W t Q V U D) a y) (ha : a ∈ V i) :
    ∃ w ∈ V i, C.le (U i) a w ∧ C.le W a w ∧ C.le W w y ∧ (w = a ∨ ∀ j ∈ D, w ∉ V j) ∧
      (w = y ∨ w ∉ Q i ∧ ReflTransGen (Step C W t Q V U (insert i D)) w y) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨y, ha, C.le_refl (hVU ha), C.le_refl (hVW.1 ha), C.le_refl (hVW.1 ha),
      Or.inl rfl, Or.inl rfl⟩
  | @head a b hab hby ih =>
    obtain ⟨⟨O, hO, hO'⟩, hbD⟩ := hab
    have haO : a ∈ O := (C.le_mem_left hO').2
    have hbO : b ∈ O := (C.le_mem_right hO').2
    have habW : C.le W a b := C.le_mono inf_le_left hO'
    by_cases hb : b ∈ V i
    · obtain ⟨w, hw, h1, h2, h3, h4, h5⟩ := ih hb
      have hOU : (O : Set M) ⊆ U i := (hO i hi).1.resolve_right fun hd => disjoint_left.1 hd haO ha
      refine ⟨w, hw, C.le_trans (C.le_mono (inf_le_right.trans hOU) hO') h1, C.le_trans habW h2, h3,
        Or.inr ?_, h5⟩
      rcases h4 with rfl | h4
      · exact hbD
      · exact h4
    · refine ⟨a, ha, C.le_refl (hVU ha), C.le_refl (hVW.1 ha),
        C.le_trans habW (le_of_reflTransGen (C.le_mem_right habW) hby), Or.inl rfl, Or.inr ⟨?_, ?_⟩⟩
      · intro haQ
        exact hb ((hO i hi).2.resolve_right (fun hd => disjoint_left.1 hd haO haQ) hbO)
      · -- after `b` the chain does not come back to `V i`, which is convex for `C'`
        have hout : ∀ z, C.le W b z → z ∉ V i := fun z hz hzV =>
          hb (hVW.2 a ha z hzV (mem_diamond.2 ⟨hle _ _ habW, hle _ _ hz⟩))
        have hout' : ∀ z, ReflTransGen (Step C W t Q V U D) b z →
            ReflTransGen (Step C W t Q V U (insert i D)) b z := by
          intro z hz
          induction hz with
          | refl => exact .refl
          | @tail c d hbc hcd ih' =>
            refine ih'.tail ⟨hcd.1, fun j hj => ?_⟩
            rcases Finset.mem_insert.1 hj with rfl | hj
            · exact hout d (C.le_trans (le_of_reflTransGen (C.le_mem_right habW) hbc) hcd.le)
            · exact hcd.2 j hj
        refine (hout' y hby).head ⟨⟨O, hO, hO'⟩, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hb
        · exact hbD j hj

/-- **A limit of chains is a relation.** By induction on the number of `V i` still allowed. -/
theorem le_of_tendsto_chain [DecidableEq M] [T2Space M]
    (hle : ∀ x y, C.le W x y → C'.le W x y) {K : Set M}
    (hK : IsClosed K) (hKW : C'.CausallyConvexIn K W) (hcov : K ⊆ ⋃ i ∈ t, interior (Q i))
    (hV : ∀ i ∈ t, IsCompact (V i)) (hVU : ∀ i ∈ t, V i ⊆ U i)
    (hQV : ∀ i ∈ t, Q i ⊆ interior (V i)) (hVW : ∀ i ∈ t, C'.CausallyConvexIn (V i) W)
    (hL : ∀ i ∈ t, closure {z : M × M | C.le (U i) z.1 z.2} ∩ ((U i : Set M) ×ˢ (U i : Set M)) ⊆
      {z : M × M | C.le W z.1 z.2}) {α : Type*} (u : Ultrafilter α) {y : α → M} {y₀ : M}
    (hy : Tendsto y u (𝓝 y₀)) (hyK : ∀ᶠ n in (u : Filter α), y n ∈ K) :
    ∀ (n : ℕ) (D : Finset M) (x : α → M) (x₀ : M), (t \ D).card ≤ n → Tendsto x u (𝓝 x₀) →
      (∀ᶠ n in (u : Filter α), x n ∈ K ∧ (∀ j ∈ D, j ∈ t → x n ∉ Q j) ∧
        ReflTransGen (Step C W t Q V U D) (x n) (y n)) → C.le W x₀ y₀ := by
  intro n
  induction n with
  | zero =>
    intro D x x₀ hn hx h
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov (hK.mem_of_tendsto hx (h.mono fun _ h => h.1)))
    have hiD : i ∈ D := by
      by_contra hiD
      exact absurd hn (not_le.2 (Finset.card_pos.2 ⟨i, Finset.mem_sdiff.2 ⟨hi, hiD⟩⟩))
    have hxQ : ∀ᶠ m in (u : Filter α), x m ∈ interior (Q i) := hx (isOpen_interior.mem_nhds hxi)
    obtain ⟨m, h1, h2⟩ := (h.and hxQ).exists
    exact absurd (interior_subset h2) (h1.2.1 i hiD hi)
  | succ n ih =>
    intro D x x₀ hn hx h
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov (hK.mem_of_tendsto hx (h.mono fun _ h => h.1)))
    have hxQ' : ∀ᶠ m in (u : Filter α), x m ∈ interior (Q i) := hx (isOpen_interior.mem_nhds hxi)
    have hxQ : ∀ᶠ m in (u : Filter α), x m ∈ Q i := hxQ'.mono fun _ h => interior_subset h
    have hiD : i ∉ D := fun hiD => by
      obtain ⟨m, h1, h2⟩ := (h.and hxQ).exists
      exact h1.2.1 i hiD hi h2
    have hex : ∀ᶠ m in (u : Filter α), ∃ w ∈ V i, C.le (U i) (x m) w ∧ C.le W (x m) w ∧
        C.le W w (y m) ∧ (w = x m ∨ ∀ j ∈ D, w ∉ V j) ∧
        (w = y m ∨ w ∉ Q i ∧ ReflTransGen (Step C W t Q V U (insert i D)) w (y m)) := by
      filter_upwards [h, hxQ] with m h1 h2
      exact exists_exit hle hi (hVU i hi) (hVW i hi) h1.2.2 (interior_subset (hQV i hi h2))
    haveI : Nonempty M := ⟨x₀⟩
    obtain ⟨w, hw⟩ := hex.choice
    obtain ⟨w₀, hw₀V, hw₀⟩ := (hV i hi).ultrafilter_le_nhds' (u.map w) (hw.mono fun _ h => h.1)
    have hwlim : Tendsto w u (𝓝 w₀) := hw₀
    have hx₀V : x₀ ∈ V i := interior_subset (hQV i hi (interior_subset hxi))
    have hxw : C.le W x₀ w₀ := hL i hi ⟨mem_closure_of_tendsto (hx.prodMk_nhds hwlim)
      (hw.mono fun _ h => h.2.1), hVU i hi hx₀V, hVU i hi hw₀V⟩
    rcases Ultrafilter.eventually_or.1 (hw.mono fun _ h => h.2.2.2.2.2) with h' | h'
    · -- the chain ends in `V i`
      have : w₀ = y₀ := tendsto_nhds_unique (hwlim.congr' h') hy
      exact this ▸ hxw
    · refine C.le_trans hxw (ih (insert i D) w w₀ ?_ hwlim ?_)
      · have hlt : (t \ insert i D).card < (t \ D).card := Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff subset_rfl
            (Finset.subset_insert i D))).2 ⟨i, Finset.mem_sdiff.2 ⟨hi, hiD⟩, by simp⟩)
        omega
      · filter_upwards [h, hw, h', hyK] with m h1 h2 h3 h4
        refine ⟨hKW.2 _ h1.1 _ h4 (mem_diamond.2 ⟨hle _ _ h2.2.2.1, hle _ _ h2.2.2.2.1⟩),
          fun j hj hjt => ?_, h3.2⟩
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact h3.1
        · rcases h2.2.2.2.2.1 with h5 | h5
          · rw [h5]; exact h1.2.1 j hj hjt
          · exact fun h6 => h5 j hj (interior_subset (hQV j hjt h6))

/-- **A limit of pairs of a compact convex set is a pair.** `C'` is wider than `C` on `W`; `K` is compact and
causally convex in `W` for `C'`; the points of `K` have arbitrarily small compact neighbourhoods that are
causally convex in `W` for `C'`, and an open `U` such that a limit in `U × U` of pairs `≤_U` of `C` is a
pair `≤_W` of `C`. Then a limit of pairs `≤_W` of `C` with both points in `K` is a pair `≤_W` of `C`. -/
theorem le_of_mem_closure [T2Space M]
    (hle : ∀ x y, C.le W x y → C'.le W x y) {K : Set M}
    (hK : IsCompact K) (hKW : C'.CausallyConvexIn K W)
    (hconv : ∀ p ∈ K, ∀ N ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ N ∧ IsCompact V ∧ C'.CausallyConvexIn V W)
    (hL : ∀ p ∈ K, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le W z.1 z.2}) {x y : M}
    (hxy : (x, y) ∈ closure ({z : M × M | C.le W z.1 z.2} ∩ K ×ˢ K)) : C.le W x y := by
  have hdata : ∀ p ∈ K, ∃ (U : Opens M) (V Q : Set M), Q ∈ 𝓝 p ∧ IsClosed Q ∧ Q ⊆ interior V ∧
      V ⊆ U ∧ IsCompact V ∧ C'.CausallyConvexIn V W ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le W z.1 z.2} := fun p hp => by
    obtain ⟨U, hpU, hU⟩ := hL p hp
    obtain ⟨V, hV, hVU, hVc, hVW⟩ := hconv p hp U (U.isOpen.mem_nhds hpU)
    obtain ⟨Q, hQ, hQV, hQc, -⟩ := hconv p hp _ (interior_mem_nhds.2 hV)
    exact ⟨U, V, Q, hQ, hQc.isClosed, hQV, hVU, hVc, hVW, hU⟩
  classical
  haveI : Nonempty M := ⟨x⟩
  choose! U V Q hQn hQc hQV hVU hVc hVW hU using hdata
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun p => interior (Q p))
    fun p hp => interior_mem_nhds.2 (hQn p hp)
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_ultrafilter.1 hxy
  refine le_of_tendsto_chain (y := Prod.snd) hle hK.isClosed hKW hcov (fun i hi => hVc i (htK i hi))
    (fun i hi => hVU i (htK i hi)) (fun i hi => hQV i (htK i hi)) (fun i hi => hVW i (htK i hi))
    (fun i hi => hU i (htK i hi)) u ((continuous_snd.tendsto (x, y)).mono_left hlim) ?_ _ ∅ Prod.fst x
    le_rfl ((continuous_fst.tendsto (x, y)).mono_left hlim) ?_
  · filter_upwards [hu] with z hz using hz.2.2
  · filter_upwards [hu] with z hz
    exact ⟨hz.2.1, by simp, reflTransGen_step (fun i hi => (hVc i (htK i hi)).isClosed)
      (fun i hi => hQc i (htK i hi)) (fun i hi => hVU i (htK i hi)) (fun i hi => hQV i (htK i hi)) hz.1⟩

end NestedClosed

end Causal
