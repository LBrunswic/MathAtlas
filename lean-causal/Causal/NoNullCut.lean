import Causal.ChartReentry
import Causal.FutureOneConnectedVacuous
import Causal.LscSeparations

/-!
# No null cut, and future one-connectedness

Programme target `T-abs-no-null-cut` (`programme/roadmap.toml`; layer 1: ETT-layer imports, no model). **No
label is marked.** The definition `Causal.Causality.NoNullCut` and its first lemmas are in
`Causal.LadderLocal`; the models are in `Causal.Model.NoNullCut`.

> x ≤_W y and x ≪ y give x ≪_W y, for every open W; its time reversal, its form for W ⊆ U, and one conjoined
> witness each way for the ladder. (`programme/roadmap.toml`, title)

## What is proved (no `sorry`)

1. `Causality.NoNullCut.toSubtype`: it passes to open subsets.
2. `Causality.GloballyHyperbolic.lt_of_le_of_futureOneConnected`: `M` T2, globally hyperbolic, tarentin,
   causally arc-connected, with push-up and chronal future neighbours, and **future one-connected**;
   if `x ≤_W y`, `x ≪ y` and `closure J_W(x, y) ⊆ W`, then `x ≪_W y`. Two tools: limits of causal curves of a
   compact set (`GloballyHyperbolic.closure_reachedIn_subset`) and a chronal homotopy that leaves an open
   set has a curve that touches its boundary from inside (`ChronalHomotopyOn.exists_touching`).
3. `Causality.withChronology`: `≤` of one causality with `≪` of another.
4. Two witnesses on the line: `symmRationalLine_separates_noNullCut`, `halfChronoLine_separates_noNullCut`.

## Hypothesis checklist

| `future_one_connected → no_null_cut` | here |
|---|---|
| alone | false: `wideMinkowski_separates_noNullCut`, which has every other hypothesis of 2 but push-up |
| with the hypotheses of 2 | ✓ on the pairs whose diamond `J_W(x, y)` has its closure in `W`; ⚠ not on every `W` |

## SCOPE (disclosed)

* Without `closure J_W(x, y) ⊆ W` the proof of 2 stops: the limit point `z` is in `J_W(x, y)`, and only a
  neighbourhood `V` of the whole diamond with compact closure in `W` excludes it from `∂V`. Whether 2
  holds without it is not known.
* Whether push-up is needed in 2 is not known: in `wideMinkowski` the null cut that is shown is for an open
  set that does not contain the closure of the diamond.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Function TopologicalSpace Topology Filter

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M} {U V W : Opens M} {s x y z : M}

/-! ## 1. Open subsets -/

/-- No null cut passes to every open subset, seen as a spacetime. -/
theorem NoNullCut.toSubtype (h : C.NoNullCut) (W : Opens M) :
    ((C.restrict W).toSubtype).NoNullCut := fun V _ _ h₁ h₂ =>
  h (imageOpens V) h₁ (C.lt_mono le_top h₂)

/-! ## 2. Points reached along curves of a compact set -/

theorem ReachedIn.mono {K K' : Set M} (h : C.ReachedIn ⊤ K s z) (hK : K ⊆ K') : C.ReachedIn ⊤ K' s z := by
  obtain ⟨c, a, b, hab, hc, ha, hb, hm⟩ := h
  exact ⟨c, a, b, hab, hc, ha, hb, fun t ht => hK (hm t ht)⟩

theorem ReachedIn.le (h : C.ReachedIn ⊤ (W : Set M) s z) : C.le W s z := by
  obtain ⟨c, a, b, hab, hc, rfl, rfl, hm⟩ := h
  exact (show C.CausalCurveOn W c a b from CurveOn.restrict hc le_rfl le_rfl le_top hm).le_of_le
    le_rfl hab le_rfl

theorem reachedIn_of_le (hC : C.CausallyArcConnected) (h : C.le W s z) :
    C.ReachedIn ⊤ (W : Set M) s z := by
  obtain ⟨c, hc, h0, h1⟩ := (hC W le_top s z).1.1 h
  exact ⟨c, 0, 1, zero_le_one, CurveOn.mono_opens C.isRelFamily_le hc le_top, h0, h1, hc.mem⟩

theorem ReachedIn.dual {K : Set M} (h : C.ReachedIn ⊤ K s z) : C.dual.ReachedIn ⊤ K z s := by
  obtain ⟨c, a, b, hab, hc, ha, hb, hm⟩ := h
  refine ⟨fun t => c (a + b - t), a, b, hab, CurveOn.reverse hc, by simpa using hb, by simpa using ha,
    fun t ht => hm _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

/-- **Limits of causal curves of a compact set**: in a globally hyperbolic, tarentin spacetime (T2), a limit of
points reached from `s` along causal curves of a compact `K ⊆ V`, `V` open, is in `J⁺_V(s)`. The case `W = M` of
`GloballyHyperbolicOn.closure_reachedIn_subset` (`Causal.ChartReentry`). -/
theorem GloballyHyperbolic.closure_reachedIn_subset [T2Space M] (hG : C.GloballyHyperbolic)
    (hT : C.Tarentin) {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V) (s : M) :
    closure {z | C.ReachedIn ⊤ K s z} ⊆ C.Jplus V {s} :=
  (globallyHyperbolicOn_top.2 hG).closure_reachedIn_subset (tarentinOn_top.2 hT) le_top hK hKV s

/-- The same for the points from which `s` is reached. -/
theorem GloballyHyperbolic.closure_reachedIn_subset_Jminus [T2Space M] (hG : C.GloballyHyperbolic)
    (hT : C.Tarentin) {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V) (s : M) :
    closure {z | C.ReachedIn ⊤ K z s} ⊆ C.Jminus V {s} := by
  refine (closure_mono fun z hz => ?_).trans (GloballyHyperbolic.closure_reachedIn_subset
    (C := C.dual) (dual_globallyHyperbolic.2 hG) (dual_tarentin.2 hT) hK hKV s)
  exact ReachedIn.dual hz

/-! ## 3. Future one-connectedness and null cuts -/

/-- **A chronal homotopy that leaves an open set `V` has a curve that stays in the closure of `V` and
touches its boundary**, if its first curve is in `V`. -/
theorem ChronalHomotopyOn.exists_touching {Γ : ℝ → ℝ → M} {γ₀ γ₁ : ℝ → M}
    (hΓ : C.ChronalHomotopyOn ⊤ Γ γ₀ γ₁) (h₀ : ∀ s ∈ Icc (0 : ℝ) 1, γ₀ s ∈ V)
    (h₁ : ∃ s ∈ Icc (0 : ℝ) 1, γ₁ s ∉ V) :
    ∃ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) 1, Γ t s ∈ closure (V : Set M)) ∧
      ∃ s ∈ Icc (0 : ℝ) 1, Γ t s ∈ frontier (V : Set M) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsq : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  -- the curves that leave `V`, and those that stay in its closure: two closed sets of parameters
  set A : Set ℝ := Prod.fst '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ uncurry Γ ⁻¹' (V : Set M)ᶜ)
  set B : Set ℝ := Icc (0 : ℝ) 1 ∩ {t | ∀ s ∈ Icc (0 : ℝ) 1, Γ t s ∈ closure (V : Set M)}
  have hA : IsClosed A := ((hsq.of_isClosed_subset (hΓ.continuousOn.preimage_isClosed_of_isClosed
    hsq.isClosed V.isOpen.isClosed_compl) inter_subset_left).image continuous_fst).isClosed
  have hB : IsClosed B := by
    have e : B = ⋂ s ∈ Icc (0 : ℝ) 1, Icc (0 : ℝ) 1 ∩ (fun t => Γ t s) ⁻¹' closure (V : Set M) := by
      ext t
      simp only [B, mem_iInter, mem_inter_iff, mem_setOf_eq, mem_preimage]
      exact ⟨fun h s hs => ⟨h.1, h.2 s hs⟩, fun h => ⟨(h 0 m0).1, fun s hs => (h s hs).2⟩⟩
    rw [e]
    refine isClosed_biInter fun s hs => ?_
    have : ContinuousOn (fun t => Γ t s) (Icc 0 1) :=
      hΓ.continuousOn.comp (f := fun t : ℝ => (t, s)) (by fun_prop) fun t ht => ⟨ht, hs⟩
    exact this.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  obtain ⟨t, ht, ⟨⟨t', s⟩, ⟨⟨-, hs⟩, hV⟩, rfl⟩, hB'⟩ := isPreconnected_closed_iff.1
    (isPreconnected_Icc : IsPreconnected (Icc (0 : ℝ) 1)) A B hA hB
    (fun t ht => by
      by_cases h : ∃ s ∈ Icc (0 : ℝ) 1, Γ t s ∉ V
      · obtain ⟨s, hs, h⟩ := h
        exact Or.inl ⟨(t, s), ⟨⟨ht, hs⟩, h⟩, rfl⟩
      · push Not at h
        exact Or.inr ⟨ht, fun s hs => subset_closure (h s hs)⟩)
    (by
      obtain ⟨s, hs, h⟩ := h₁
      exact ⟨1, m1, (1, s), ⟨⟨m1, hs⟩, by
        show Γ 1 s ∉ (V : Set M); rw [hΓ.eqOn_one hs]; exact h⟩, rfl⟩)
    ⟨0, m0, m0, fun s hs => subset_closure (by rw [hΓ.eqOn_zero hs]; exact h₀ s hs)⟩
  exact ⟨t', ht, hB'.2, s, hs, by rw [V.isOpen.frontier_eq]; exact ⟨hB'.2 s hs, hV⟩⟩

/-- **Future one-connectedness excludes null cuts, on the diamonds that stay in the open set.** `M` T2,
globally hyperbolic, tarentin, causally arc-connected, with push-up and chronal future neighbours. If `M`
is future one-connected, `x ≤_W y`, `x ≪ y`, and the closure of `J_W(x, y)` stays in `W`, then `x ≪_W y`.

Proof: if not, take `V` open, `J_W(x, y) ⊆ V`, `closure V ⊆ W` compact. For `y' ≫ y` near `y`, a chronal
curve of `V` from `x` to `y'` is homotopic to one through `y` that leaves `V`; a curve of the homotopy
stays in `closure V` and touches `∂V` at `z(y')`. At the limit `y' → y`, a point `z ∈ ∂V` has
`x ≤_W z ≤_W y`, and `J_W(x, y)` does not meet `∂V`. -/
theorem GloballyHyperbolic.lt_of_le_of_futureOneConnected [T2Space M] (hG : C.GloballyHyperbolic)
    (hT : C.Tarentin) (hC : C.CausallyArcConnected) (hP : C.PushUp) (hN : C.ChronalFutureNeighbours)
    (hF : C.FutureOneConnected) (hxy : C.le W x y) (hlt : C.lt ⊤ x y)
    (hcl : closure (C.diamond W x y) ⊆ W) : C.lt W x y := by
  by_contra hn
  haveI := locallyCompactSpace_of_globallyHyperbolic hT hG
  have hP' := pushUp_iff.1 hP
  have hDW : C.diamond W x y ⊆ W := subset_closure.trans hcl
  have hD : IsCompact (C.diamond W x y) := (globallyHyperbolicOn_top.2 hG).isCompact_diamond_of_closure_subset
    (tarentinOn_top.2 hT) hC le_top hcl
  obtain ⟨V₀, hV₀, hDV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure hD W.isOpen hDW
  let V : Opens M := ⟨V₀, hV₀⟩
  obtain ⟨V₂₀, hV₂₀, hVV₂, hV₂W, hV₂c⟩ := exists_open_between_and_isCompact_closure hVc W.isOpen hVW
  let V₂ : Opens M := ⟨V₂₀, hV₂₀⟩
  have hVW' : V ≤ W := fun z hz => hVW (subset_closure hz)
  have hyV : y ∈ V := hDV (mem_diamond.2 ⟨hxy, C.le_refl (C.le_mem_right hxy)⟩)
  -- `x ≤_V y`: a causal curve of `W` from `x` to `y` is in the diamond
  have hxyV : C.le V x y := by
    obtain ⟨c, hc, h0, h1⟩ := (hC W le_top x y).1.1 hxy
    have hcV : C.CausalCurveOn V c 0 1 := CurveOn.restrict hc le_rfl le_rfl hVW' fun t ht =>
      hDV (mem_diamond.2 ⟨h0 ▸ hc.le_of_le le_rfl ht.1 ht.2, h1 ▸ hc.le_of_le ht.1 ht.2 le_rfl⟩)
    have := hcV.le_of_le le_rfl zero_le_one le_rfl
    rwa [h0, h1] at this
  -- for `y' ≫_V y`, a point of the boundary between `x` and `y'`
  have key : ∀ y', C.lt V y y' → ∃ z ∈ frontier (V : Set M),
      C.ReachedIn ⊤ (closure (V : Set M)) x z ∧ C.ReachedIn ⊤ (closure (V : Set M)) z y' := by
    intro y' hyy'
    obtain ⟨γ₀, hγ₀, h00, h01⟩ := (hC V le_top x y').2.1 ((hP' V).2 hxyV hyy')
    obtain ⟨c₁, hc₁, h10, h11⟩ := (hC ⊤ le_top x y).2.1 hlt
    obtain ⟨c₂, hc₂, h20, h21⟩ := (hC ⊤ le_top y y').2.1 (C.lt_mono le_top hyy')
    obtain ⟨γ₁, hγ₁, g0, g1, gm⟩ :=
      CurveOn.exists_concat_mid C.isRelFamily_lt hc₁ hc₂ (h11.trans h20.symm)
    have hγ₁' : C.ChronalCurveOn ⊤ γ₁ 0 1 := hγ₁
    have hout : ∃ s ∈ Icc (0 : ℝ) 1, γ₁ s ∉ V := by
      by_contra hin
      push Not at hin
      have hγV : C.ChronalCurveOn V γ₁ 0 1 := CurveOn.restrict hγ₁ le_rfl le_rfl le_top hin
      have := hγV.lt_of_lt le_rfl (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      rw [g0, gm, h10, h11] at this
      exact hn (C.lt_mono hVW' this)
    obtain ⟨Γ, hΓ⟩ := hF x y' γ₀ γ₁ (CurveOn.mono_opens C.isRelFamily_lt hγ₀ le_top) h00 h01 hγ₁
      (g0.trans h10) (g1.trans h21)
    obtain ⟨t, ht, hin, s, hs, hsf⟩ := hΓ.exists_touching (V := V) hγ₀.mem hout
    have hΓt : C.CausalCurveOn ⊤ (Γ t) 0 1 := (hΓ.chronalCurveOn t ht).causalCurveOn
    refine ⟨Γ t s, hsf, ⟨Γ t, 0, s, hs.1, CurveOn.restrict hΓt le_rfl hs.2 le_rfl fun _ _ => trivial,
      (hΓ.fix_zero t ht).trans h00, rfl, fun r hr => hin r ⟨hr.1, hr.2.trans hs.2⟩⟩,
      ⟨Γ t, s, 1, hs.2, CurveOn.restrict hΓt hs.1 le_rfl le_rfl fun _ _ => trivial, rfl,
      (hΓ.fix_one t ht).trans h01, fun r hr => hin r ⟨hs.1.trans hr.1, hr.2⟩⟩⟩
  choose! f hfZ hf₁ hf₂ using key
  -- the filter of the `y' ≫_V y` near `y`
  have hycl : y ∈ closure {y' | C.lt V y y'} := by
    rw [mem_closure_iff]
    intro O hO hyO
    obtain ⟨p, hp, hyp⟩ := hN (⟨O, hO⟩ ⊓ V) y ⟨hyO, hyV⟩
    exact ⟨p, hp.1, C.lt_mono inf_le_right hyp⟩
  haveI : (𝓝[{y' | C.lt V y y'}] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hycl
  have hZc : IsCompact (frontier (V : Set M)) := hVc.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨z, hz, hzf⟩ := hZc.exists_mapClusterPt (u := f) (f := 𝓝[{y' | C.lt V y y'}] y)
    (le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin fun y' hy' => hfZ y' hy')))
  have hclus : ∀ T : Set M, (∀ᶠ y' in 𝓝[{y' | C.lt V y y'}] y, f y' ∈ T) → z ∈ closure T :=
    fun T hT' => mem_closure_iff_clusterPt.2 (hzf.clusterPt.mono (le_principal_iff.2 hT'))
  -- `x ≤_W z`
  have hxz : C.le W x z := Precausality.mem_Jplus_singleton.1
    (hG.closure_reachedIn_subset hT hVc hVW x (hclus _
      (mem_of_superset self_mem_nhdsWithin fun y' hy' => hf₁ y' hy')))
  -- `z ≤ y₁` in `V₂`, for every `y₁ ≫_V y`
  have hzy₁ : ∀ y₁, C.lt V y y₁ → C.le V₂ z y₁ := by
    intro y₁ hy₁
    refine Precausality.mem_Jminus_singleton.1 (hG.closure_reachedIn_subset_Jminus hT hVc
      (V := V₂) hVV₂ y₁ (hclus _ ?_))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((C.isOpen_lt_left V y₁).mem_nhds hy₁)] with y' hy' hy'₁
    obtain ⟨c, a, b, hab, hc, ha, hb, hm⟩ := hf₂ y' hy'
    obtain ⟨d, hd, hd0, hd1⟩ := (hC V le_top y' y₁).2.1 hy'₁
    -- `z(y') → y' → y₁`, over `[a, b + 1]`
    have hd' : CurveOn C.le ⊤ (fun t => d (1 * t + (-b))) b (b + 1) := CurveOn.comp_affine one_pos (by
      have : C.CausalCurveOn ⊤ d 0 1 :=
        CurveOn.mono_opens C.isRelFamily_le hd.causalCurveOn le_top
      rw [show (1 : ℝ) * b + -b = 0 by ring, show (1 : ℝ) * (b + 1) + -b = 1 by ring]
      exact this)
    have hcd := CurveOn.concat C.isRelFamily_le hc hd' hab (by linarith) (by simp [hb, hd0])
    refine ⟨_, a, b + 1, by linarith, hcd, by simp [hab, ha], by simp [hd1], fun t ht => ?_⟩
    by_cases h : t ≤ b
    · simp only [h, if_true]; exact hm t ⟨ht.1, h⟩
    · simp only [h, if_false]
      exact subset_closure (hd.mem _ ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩)
  -- `z ≤_W y`
  have hzy : C.le W z y := Precausality.mem_Jplus_singleton.1
    (hG.closure_reachedIn_subset hT hV₂c hV₂W z (closure_mono (fun y₁ hy₁ =>
      (reachedIn_of_le hC (hzy₁ y₁ hy₁)).mono subset_closure) hycl))
  have hzV : z ∈ V := hDV (mem_diamond.2 ⟨hxz, hzy⟩)
  rw [V.isOpen.frontier_eq] at hz
  exact hz.2 hzV

/-! ## 4. The causal relation of one causality with the chronology of another -/

/-- **`≤` of `D` with `≪` of `C`**, when `≪_C` is contained in `≤_D` on every open set. -/
def withChronology (D C : Causality M) (h : ∀ (U : Opens M) (x y : M), C.lt U x y → D.le U x y) :
    Causality M where
  le := D.le
  lt := C.lt
  le_mem_left := D.le_mem_left
  le_mem_right := D.le_mem_right
  lt_mem_left := C.lt_mem_left
  lt_mem_right := C.lt_mem_right
  le_refl := D.le_refl
  le_trans := D.le_trans
  lt_trans := C.lt_trans
  le_mono h' _ _ h'' := D.le_mono h' h''
  lt_mono h' _ _ h'' := C.lt_mono h' h''
  le_of_lt h' := h _ _ _ h'
  isOpen_lt_right := C.isOpen_lt_right
  isOpen_lt_left := C.isOpen_lt_left
  glues W S hS V hV x y := ⟨(D.glues W S hS V hV x y).1, (C.glues W S hS V hV x y).2⟩

theorem withChronology_causallyArcConnected {D C : Causality M}
    {h : ∀ (U : Opens M) (x y : M), C.lt U x y → D.le U x y} (hD : D.CausallyArcConnected)
    (hC : C.CausallyArcConnected) : (D.withChronology C h).CausallyArcConnected :=
  fun U hU p q => ⟨(hD U hU p q).1, (hC U hU p q).2⟩

end Causality

/-! ## 5. Two causalities of the line that have it -/

/-- **The symmetric rational line has no null cut and lacks 17 nodes** (`≪` is empty). It is not causal,
strongly causal in either form, locally strongly causal, globally hyperbolic, causally compact, causally
arc-connected, causally open in any of the four forms, tarentin, causally plain, with a time function,
with chronal neighbours, with a chronal neighbour at every point, nor strongly tarentin in the future.
It has push-up, also locally, and is future one-connected; curves extend. -/
theorem symmRationalLine_separates_noNullCut :
    symmRationalLine.NoNullCut ∧ T2Space ℝ ∧ SecondCountableTopology ℝ ∧
      (∀ W : Opens ℝ, symmRationalLine.AbsolutelyMinimalOn W) ∧
      symmRationalLine.AbsolutelyMinimal ∧ symmRationalLine.CurvesExtend ∧
      symmRationalLine.PushUp ∧ symmRationalLine.LocallyPushUp ∧ symmRationalLine.FutureOneConnected ∧
      ¬ symmRationalLine.IsCausal ∧ ¬ symmRationalLine.StronglyCausal ∧
      ¬ symmRationalLine.StronglyCausalOpen ∧ ¬ symmRationalLine.LocallyStronglyCausal ∧
      ¬ symmRationalLine.GloballyHyperbolic ∧ ¬ symmRationalLine.CausallyCompact ∧
      ¬ symmRationalLine.HasTimeFunction ∧ ¬ symmRationalLine.CausallyArcConnected ∧
      ¬ symmRationalLine.CausallyOpen ∧ ¬ symmRationalLine.CausallyOpenFuture ∧
      ¬ symmRationalLine.LocallyCausallyOpen ∧ ¬ symmRationalLine.LocallyCausallyOpenFuture ∧
      ¬ symmRationalLine.Tarentin ∧ ¬ symmRationalLine.CausallyPlain ∧
      ¬ symmRationalLine.ChronalNeighbours ∧ ¬ symmRationalLine.HasChronalNeighbourEverywhere ∧
      ¬ symmRationalLine.StronglyTarentinFuture := by
  obtain ⟨hF, -, hAM, hAMW, hPU, hLPU, hCE, hNC, hNSC, hNSCO, hNGH, hNTF, hNCC, hNAC, hNCOF, hNCO,
    hNLCOF, hNLCO, hNT, hNCP, hNCN, hNH⟩ := symmRationalLine_separates_futureOneConnected
  exact ⟨Causality.noNullCut_of_forall_not_lt fun _ _ h => h, inferInstance, inferInstance, hAMW, hAM,
    hCE, hPU, hLPU, hF, hNC, hNSC, hNSCO, symmRationalLine_not_locallyStronglyCausal, hNGH, hNCC, hNTF,
    hNAC, hNCO, hNCOF, hNLCO, hNLCOF, hNT, hNCP, hNCN, hNH, fun h => hNH (by causal_ladder)⟩

/-- **The half-chronological line has no null cut and lacks push-up**, also locally. Here `≪` is not
empty: `x ≪_U y` iff `-1 < x < y` and `[x, y] ⊆ U`. It is globally hyperbolic, tarentin, causally
arc-connected, causally open, future one-connected, with a time function. -/
theorem halfChronoLine_separates_noNullCut :
    halfChronoLine.NoNullCut ∧ (∃ x y, halfChronoLine.lt ⊤ x y) ∧ T2Space ℝ ∧
      SecondCountableTopology ℝ ∧ halfChronoLine.AbsolutelyMinimal ∧
      halfChronoLine.CausallyArcConnected ∧ halfChronoLine.GloballyHyperbolic ∧
      halfChronoLine.CausallyCompact ∧ halfChronoLine.IsCausal ∧
      halfChronoLine.StronglyCausal ∧ halfChronoLine.StronglyCausalOpen ∧
      halfChronoLine.LocallyStronglyCausal ∧
      halfChronoLine.CausallyOpen ∧ halfChronoLine.CausallyOpenFuture ∧
      halfChronoLine.LocallyCausallyOpenFuture ∧ halfChronoLine.LocallyCausallyOpen ∧
      halfChronoLine.Tarentin ∧ halfChronoLine.HasTimeFunction ∧ halfChronoLine.CurvesExtend ∧
      halfChronoLine.FutureOneConnected ∧
      ¬ halfChronoLine.LocallyPushUp ∧ ¬ halfChronoLine.PushUp ∧
      ¬ halfChronoLine.CausallyPlain ∧ ¬ halfChronoLine.ChronalNeighbours ∧
      ¬ halfChronoLine.HasChronalNeighbourEverywhere ∧ ¬ halfChronoLine.StronglyTarentinFuture := by
  obtain ⟨hF, -, hAM, -, hAC, hGH, hCC, hC, hSC, hSCO, hCO, hCOF, hLCOF, hLCO, hT, hTF, hCE, hNLPU,
    hNPU, hNCP, hNCN, hNH⟩ := halfChronoLine_separates_futureOneConnected
  refine ⟨fun W x y h₁ h₂ => ⟨h₂.1, h₂.2.1, h₁.2⟩, ⟨0, 1, by norm_num, by norm_num, fun _ _ => trivial⟩,
    inferInstance, inferInstance, hAM, hAC, hGH, hCC, hC, hSC, hSCO, by causal_ladder, hCO, hCOF, hLCOF,
    hLCO, hT, hTF, hCE, hF, hNLPU, hNPU, hNCP, hNCN, hNH, fun h => hNH (by causal_ladder)⟩

end Causal
