import CausalScaffold.GerochClosedOnly.Chains

/-!
# The step towards a closed causal relation

ETT programme, layer 1 (T-abs-cauchy-closed-order). **No label is marked.** The tools of
`CausalScaffold.CauchyClosedOrder`.

* `exists_exit`: a causal curve that ends in the interior of `N ⊆ U` lies in `N`, or has a last point
  on the frontier of `N`, from which it stays in `U`.
* `exists_frontier_of_mem_closure`: if `(x, w)` is a limit of related pairs and `x ≰ w`, the same holds
  for some `z ≤ w` on the frontier of any small compact neighbourhood `N` of `w`. « Small »: `N` lies in
  an open `U` such that limits in `U` of pairs related in `U` are related in `M` (`GoodSet`).
* `exists_antitone_chain_of_hereditary`: `GerochClosedOnly.exists_antitone_chain` for any property of
  compact sets that passes to subsets, in place of « `R` is closed on `N` ». Same proof.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace CauchyClosedOrder

open Set TopologicalSpace Topology Filter Metric Causality

variable {M : Type*} [TopologicalSpace M] {C : Causality M}

variable (C) in
/-- `N` lies in an open `U` such that a pair of points of `U` which is a limit of pairs related in `U`
is related in `M`. -/
def GoodSet (N : Set M) : Prop :=
  ∃ U : Opens M, N ⊆ U ∧ closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
    {z : M × M | C.le ⊤ z.1 z.2}

theorem GoodSet.mono ⦃A B : Set M⦄ (h : A ⊆ B) (hB : GoodSet C B) : GoodSet C A :=
  let ⟨U, hU, hR⟩ := hB
  ⟨U, h.trans hU, hR⟩

/-- **The last exit.** If `a ≤ b`, `b` in the interior of a closed `N ⊆ U`, then `a ∈ N` and `a ≤_U b`,
or some `z` of the frontier of `N` has `a ≤ z` and `z ≤_U b`. -/
theorem exists_exit (hC : C.CausallyArcConnected) {N : Set M} (hN : IsClosed N) {U : Opens M}
    (hNU : N ⊆ U) {a b : M} (hb : b ∈ interior N) (hab : C.le ⊤ a b) :
    (a ∈ N ∧ C.le U a b) ∨ ∃ z ∈ frontier N, C.le ⊤ a z ∧ C.le U z b := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := (hC ⊤ le_rfl a b).1.1 hab
  have hcont : ContinuousOn γ (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_le hγ
  have hrest : ∀ s ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc s 1, γ t ∈ N) → C.le U (γ s) (γ 1) :=
    fun s hs h =>
      have hU : C.CausalCurveOn U γ s 1 :=
        CurveOn.restrict hγ hs.1 le_rfl le_top fun t ht => hNU (h t ht)
      hU.le_of_le le_rfl hs.2 le_rfl
  set T : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (interior N)ᶜ with hT
  rcases T.eq_empty_or_nonempty with he | hne
  · have hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ N := fun t ht => by
      by_contra h
      exact (he ▸ ⟨ht, fun h' => h (interior_subset h')⟩ : t ∈ (∅ : Set ℝ))
    exact Or.inl ⟨hin 0 ⟨le_rfl, zero_le_one⟩, hrest 0 ⟨le_rfl, zero_le_one⟩ hin⟩
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl)
    inter_subset_left
  obtain ⟨s, ⟨hs, hsN⟩, hmax⟩ := hTc.exists_isGreatest hne
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h => hsN (h ▸ hb)
  have hafter : MapsTo γ (Ioc s 1) (interior N) := fun t ht => by
    by_contra h
    exact absurd (hmax ⟨⟨hs.1.trans ht.1.le, ht.2⟩, h⟩) (not_le.2 ht.1)
  have hcl : γ s ∈ closure (interior N) :=
    ((hcont s hs).mono fun t ht => ⟨hs.1.trans ht.1.le, ht.2⟩).mem_closure
      (by rw [closure_Ioc hs1.ne]; exact ⟨le_rfl, hs1.le⟩) hafter
  have hsN' : γ s ∈ N := hN.closure_subset (closure_mono interior_subset hcl)
  refine Or.inr ⟨γ s, ⟨subset_closure hsN', hsN⟩, hγ.le_of_le le_rfl hs.1 hs.2,
    hrest s hs fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with h | h
  · exact h ▸ hsN'
  · exact interior_subset (hafter ⟨h, ht.2⟩)

/-- **The step**: if `(x, w)` is a limit of related pairs and `x ≰ w`, then for every compact good `N`
with `w` in its interior some `z` of the frontier of `N` has `z ≤ w`, `(x, z)` a limit of related pairs,
and `x ≰ z`. -/
theorem exists_frontier_of_mem_closure [T2Space M] (hC : C.CausallyArcConnected) {x w : M}
    (hxw : (x, w) ∈ closure {z : M × M | C.le ⊤ z.1 z.2}) (hne : ¬ C.le ⊤ x w) {N : Set M}
    (hN : IsCompact N) (hwN : w ∈ interior N) (hG : GoodSet C N) :
    ∃ z ∈ frontier N, C.le ⊤ z w ∧ (x, z) ∈ closure {z : M × M | C.le ⊤ z.1 z.2} ∧
      ¬ C.le ⊤ x z := by
  obtain ⟨U, hNU, hR⟩ := hG
  obtain ⟨u, huR, hu⟩ := mem_closure_iff_ultrafilter.1 hxw
  have h1 : Tendsto Prod.fst (u : Filter (M × M)) (𝓝 x) := (continuous_fst.tendsto (x, w)).mono_left hu
  have h2 : Tendsto Prod.snd (u : Filter (M × M)) (𝓝 w) := (continuous_snd.tendsto (x, w)).mono_left hu
  have hwU : w ∈ (U : Set M) := hNU (interior_subset hwN)
  have hfr : frontier N ⊆ N := hN.isClosed.frontier_subset
  have hev : ∀ᶠ p in (u : Filter (M × M)), (p.1 ∈ N ∧ C.le U p.1 p.2) ∨
      ∃ z ∈ frontier N, C.le ⊤ p.1 z ∧ C.le U z p.2 := by
    filter_upwards [huR, h2 (isOpen_interior.mem_nhds hwN)] with p hp hpN
    exact exists_exit hC hN.isClosed hNU hpN hp
  rcases Ultrafilter.eventually_or.1 hev with h | h
  · -- the curves stay in `N`: then `x ≤ w`
    have hx : x ∈ N := hN.isClosed.mem_of_tendsto h1 (h.mono fun _ hp => hp.1)
    exact absurd (hR ⟨mem_closure_of_tendsto (h1.prodMk_nhds h2) (h.mono fun _ hp => hp.2),
      hNU hx, hwU⟩) hne
  · obtain ⟨p₀, z₀, -⟩ := h.exists
    haveI : Nonempty M := ⟨z₀⟩
    choose! f hf using fun (p : M × M) (hp : ∃ z ∈ frontier N, C.le ⊤ p.1 z ∧ C.le U z p.2) => hp
    have hfu : ∀ᶠ p in (u : Filter (M × M)), f p ∈ frontier N ∧ C.le ⊤ p.1 (f p) ∧ C.le U (f p) p.2 :=
      h.mono fun p hp => hf p hp
    obtain ⟨z, hz, hzu⟩ := (hN.of_isClosed_subset isClosed_frontier hfr).ultrafilter_le_nhds'
      (u.map f) (hfu.mono fun _ hp => hp.1)
    have h3 : Tendsto f (u : Filter (M × M)) (𝓝 z) := hzu
    have hzw : C.le ⊤ z w := hR ⟨mem_closure_of_tendsto (h3.prodMk_nhds h2)
      (hfu.mono fun _ hp => hp.2.2), hNU (hfr hz), hwU⟩
    exact ⟨z, hz, hzw, mem_closure_of_tendsto (h1.prodMk_nhds h3) (hfu.mono fun _ hp => hp.2.1),
      fun hxz => hne (C.le_trans hxz hzw)⟩

/-- **A chain that does not converge**, `GerochClosedOnly.exists_antitone_chain` for any property `G` of
sets that passes to subsets and holds on a compact neighbourhood of each point. -/
theorem exists_antitone_chain_of_hereditary [MetrizableSpace M] {R : Set (M × M)}
    {G : Set M → Prop} (hG : ∀ ⦃A B : Set M⦄, A ⊆ B → G B → G A)
    (hloc : ∀ p : M, ∃ K ∈ 𝓝 p, IsCompact K ∧ G K) {P : Set M}
    (hstep : ∀ y ∈ P, ∀ N : Set M, IsCompact N → y ∈ interior N → G N →
      ∃ z ∈ frontier N, (z, y) ∈ R ∧ z ∈ P) {x : M} (hx : x ∈ P) :
    ∃ z : ℕ → M, z 0 = x ∧ (∀ k, z k ∈ P) ∧ (∀ k, (z (k + 1), z k) ∈ R) ∧
      (∀ k, z (k + 1) ≠ z k) ∧ ∀ y, ¬ Tendsto z atTop (𝓝 y) := by
  letI := metrizableSpaceMetric M
  set g : M → ℝ → Prop := fun a s => IsCompact (closedBall a s) ∧ G (closedBall a s) with hg
  have hmono : ∀ {a b : M} {s t : ℝ}, g a s → closedBall b t ⊆ closedBall a s → g b t := by
    intro a b s t h hsub
    exact ⟨h.1.of_isClosed_subset isClosed_closedBall hsub,
      hG hsub h.2⟩
  have hpos : ∀ a : M, ∃ s, 0 < s ∧ s ≤ 1 ∧ g a s := by
    intro a
    obtain ⟨K, hK, hKc, hKR⟩ := hloc a
    obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1 hK
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, ?_⟩
    have hsub : closedBall a (min (ε / 2) 1) ⊆ K :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))).trans hεK
    exact ⟨hKc.of_isClosed_subset isClosed_closedBall hsub,
      hG hsub hKR⟩
  set T : M → Set ℝ := fun a => {s | 0 < s ∧ s ≤ 1 ∧ g a s} with hT
  have hTbdd : ∀ a, BddAbove (T a) := fun a => ⟨1, fun s hs => hs.2.1⟩
  have hTne : ∀ a, (T a).Nonempty := fun a => let ⟨s, hs⟩ := hpos a; ⟨s, hs⟩
  set rad : M → ℝ := fun a => sSup (T a) / 2 with hrad
  have hrad_pos : ∀ a, 0 < rad a := by
    intro a
    obtain ⟨s, hs⟩ := hTne a
    have := le_csSup (hTbdd a) hs
    simp only [hrad]
    linarith [hs.1]
  have hrad_g : ∀ a, g a (rad a) := by
    intro a
    have hlt : rad a < sSup (T a) := by
      have := hrad_pos a
      simp only [hrad] at this ⊢
      linarith
    obtain ⟨s, hs, hlt'⟩ := exists_lt_of_lt_csSup (hTne a) hlt
    exact hmono hs.2.2 (closedBall_subset_closedBall hlt'.le)
  have hrad_ge : ∀ a s, s ∈ T a → s / 2 ≤ rad a := by
    intro a s hs
    have := le_csSup (hTbdd a) hs
    simp only [hrad]
    linarith
  have hnext : ∀ a : P, ∃ b : P, b.1 ∈ sphere a.1 (rad a.1) ∧ (b.1, a.1) ∈ R := by
    rintro ⟨a, ha⟩
    obtain ⟨b, hbfr, hbR, hbP⟩ := hstep a ha (closedBall a (rad a)) (hrad_g a).1
      (ball_subset_interior_closedBall (mem_ball_self (hrad_pos a))) (hrad_g a).2
    exact ⟨⟨b, hbP⟩, frontier_closedBall_subset_sphere hbfr, hbR⟩
  choose next hnext_sphere hnext_R using hnext
  let seq : ℕ → P := fun k => Nat.rec ⟨x, hx⟩ (fun _ a => next a) k
  have hseqS : ∀ k, seq (k + 1) = next (seq k) := fun k => rfl
  refine ⟨fun k => (seq k).1, rfl, fun k => (seq k).2, fun k => ?_, fun k => ?_, fun y hy => ?_⟩
  · simp only [hseqS]
    exact hnext_R _
  · intro heq
    have hd := hnext_sphere (seq k)
    rw [← hseqS, mem_sphere] at hd
    simp only at heq
    rw [heq, dist_self] at hd
    exact (hrad_pos _).ne hd
  · obtain ⟨s₀, hs₀, hs₀1, hgs₀⟩ := hpos y
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hy) (s₀ / 8) (by positivity)
    have hk : dist (seq K).1 y < s₀ / 8 := hK K le_rfl
    have hk1 : dist (seq (K + 1)).1 y < s₀ / 8 := hK (K + 1) (Nat.le_succ K)
    have hsub : closedBall (seq K).1 (s₀ / 2) ⊆ closedBall y s₀ :=
      closedBall_subset_closedBall' (by linarith)
    have hTK : s₀ / 2 ∈ T (seq K).1 := ⟨by positivity, by linarith, hmono hgs₀ hsub⟩
    have hge := hrad_ge _ _ hTK
    have hd := hnext_sphere (seq K)
    rw [mem_sphere, ← hseqS] at hd
    have htri := dist_triangle (seq (K + 1)).1 y (seq K).1
    rw [dist_comm y] at htri
    linarith

end CauchyClosedOrder

end Causal
