import GX.BTZ.EGeZeroCurveSpear

/-!
# btz § 2.1, l.913, for every `𝔼_{≥0}`-manifold: the arcs of an inextendible causal curve in a spear neighbourhood

Target `T-btz-egezero-curve-spear` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`, l.913–915. 0 `sorry`, standard axioms.

* **`btzrem:curve_spear`** — l.913–914: `btzrem_curve_spear_arcs`, with « that meet `Int(S)` », added by the author (DEC-392); without it the sentence is
  false (`GX.EGeZeroCurveSpear.exists_printed_false`).

> The hypotheses on the causal curve $c$ in the previous Lemmas may seem tedious but notice that they are satisfied by the connected components of the
> intersection of an inextendible causal curve of some $\mass{\geq0}$-manifold $M$ with some (blunt) spear neighborhood $\S$ in $M$. (l.913–914)

* `btzrem_curve_spear_arcs`: the sentence with « that meet `Int(S)` » and no other word added, the components being the arcs of `c`, with the converse. `isSpearCurve_spear_iff_of_inextensible`,
  `isSpearCurve_bspear_iff_of_inextensible`: the same for any isomorphism `φ`.
* Tools, `M` any `𝔼_{≥0}`-manifold: a causal curve does not fill an open set (`exists_notMem_image`); an inextensible one has no future end point
  (`hasFutureEnd_false`), and no past end point but BTZ points (`hasPastEnd_false_of_notMem`), all the points under which are then on the curve
  (`mem_image_of_hasPastEnd`).

## Hypothesis checklist

| paper | here |
|---|---|
| « some `𝔼_{≥0}`-manifold `M` » | ✓ `IsSpacetime C`, massive particles included; not asked connected, causal or globally hyperbolic |
| « some spear neighborhood `S` in `M` » | ✓ `GX.EGeZeroSpears.IsSpearNbhd` (l.611, DEC-361), with an isomorphism as in the definition |
| « (blunt) » | ✓ `GX.EGeZeroSpears.IsBluntSpearNbhd` (l.621), and `U* = reg_{>0}(U)`, the domain of the isomorphism; if `M` is an `𝔼_{>0}`-manifold, `U* = U` |
| « inextendible causal curve » | ✓ `Inextensible ⊤ I c` (DEC-11, DEC-13), `I` any interval, constant pieces allowed; future, as l.886 asks |
| « the connected components of the intersection » | ⚠ reading (DEC-392 (b)): the arcs of `c` in `U`, over the components of `{t ∈ I : c(t) ∈ U}`. For the set `c ∩ U`, the same if `M` is strongly causal (`image_component`) |
| — | ⚠ added: « that meet `Int(S)` » (DEC-392) |
| « The hypotheses […] in the previous Lemmas » | ✓ `GX.E0SpearCurves.IsSpearCurve` (DEC-360) for `φ ∘ c` |

## The proof

1. If `c` tends to `q` at its future end, and `y ∈ J⁺(q)` is not on `c`, then `c` is extensible: add `q`, then a curve from `q` to `y`. There is such a
   `y`: in a small slice `τ = const` of a chart the points of `c` are countably many. The same in the past if `q` is not a BTZ point.
2. If `c` begins at a BTZ point `q` of `U`, then `q` is on the axis; the points of the BTZ line just before `q` are on `c`, so `c` comes back to them, along
   the BTZ line. But from `q` it goes along the axis of `U`, which does not converge in `M` (`GX.EGeZeroSpears.axis_noLimit`), so it stays on it
   (`IsCoord.axis_stays`), and never comes back before `q`.
3. So `c` has no end point in `U`: `isSpearCurve_spear_iff`, `isSpearCurve_bspear_iff`.

## SCOPE (disclosed)

* By hand, `c` can have an end point in `M`, out of `U`, on a closed BTZ line.
* For an `M` that is not causal, the components of the set `c ∩ U` can be larger than the arcs: see `GX/BTZ/EGeZeroCurveSpear.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroCurveSpear

open EGeZeroBridge EGeZeroCausality EGeZeroSpears IsomFamily SingSubmanifold

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u

attribute [local instance] causalStr

/-! ## 1. A causal curve does not fill an open set -/

section Avoid

variable {M : Type u} [TopologicalSpace M] {C : Causal.Causality M}

/-- A curve that ends at the last point `s₀` of `K`, and goes on by `σ`. -/
theorem extensible_of_append {d : ℝ → M} {K : Set ℝ} {s₀ : ℝ} (hd : C.CausalCurveIn ⊤ K d) (hs : IsGreatest K s₀) {σ : ℝ → M}
    (hσ : C.CausalCurveOn ⊤ σ 0 1) (hσ0 : σ 0 = d s₀) :
    C.CausalCurveIn ⊤ (K ∪ Icc s₀ (s₀ + 1)) (fun t => if t ≤ s₀ then d t else σ (t - s₀)) := by
  have hσ' : C.CausalCurveOn ⊤ (fun t => σ (t - s₀)) s₀ (s₀ + 1) := by
    refine Causal.CurveOn.comp_strictMonoOn (c := σ) (ψ := fun t => t - s₀) ?_ (fun x _ y _ h => sub_lt_sub_right h _) (by fun_prop)
    show Causal.CurveOn C.le ⊤ σ (s₀ - s₀) (s₀ + 1 - s₀)
    rw [sub_self, add_sub_cancel_left]; exact hσ
  refine ⟨hd.nonempty.mono subset_union_left, ?_, fun a ha b hb => ?_⟩
  · refine ⟨fun a ha b hb t ht => ?_⟩
    rcases le_total s₀ t with h | h
    · refine Or.inr ⟨h, ht.2.trans ?_⟩
      rcases hb with hb | hb
      · linarith [hs.2 hb]
      · exact hb.2
    · rcases ha with ha | ha
      · exact Or.inl (hd.ordConnected.out ha hs.1 ⟨ht.1, h⟩)
      · exact Or.inl (by rw [le_antisymm h (ha.1.trans ht.1)]; exact hs.1)
  · have ha' : min a s₀ ∈ K := by
      rcases ha with ha | ha
      · rw [min_eq_left (hs.2 ha)]; exact ha
      · rw [min_eq_right ha.1]; exact hs.1
    have hb' : b ≤ s₀ + 1 := by
      rcases hb with hb | hb
      · linarith [hs.2 hb]
      · exact hb.2
    exact Causal.CurveOn.restrict (Causal.CurveOn.concat C.isRelFamily_le (hd.curve _ ha' _ hs.1) hσ' (min_le_right _ _) (by linarith)
      (by simp [hσ0])) (min_le_left _ _) hb' le_rfl fun _ _ => trivial

/-- **A causal curve with a future end point `q` is extensible as soon as `J⁺(q)` has a point that is not on it**; `M` is not asked causal. -/
theorem extensible_of_hasFutureEnd_of_notMem [T2Space M] {c : ℝ → M} {I : Set ℝ} {q y : M} (hL : Causal.NestedClosed.LocalLimitsAt C ⊤ q)
    (hC : C.CausallyArcConnected) (hc : C.CausalCurveIn ⊤ I c) (hq : HasFutureEnd c I q) (hqy : C.le ⊤ q y) (hy : ∀ t ∈ I, y ≠ c t) :
    C.Extensible ⊤ I c := by
  obtain ⟨σ, hσ, hσ0, hσ1⟩ := (hC ⊤ le_rfl q y).1.1 hqy
  have htan : ∀ t, Real.tan (Real.arctan t) = t := Real.tan_arctan
  set J₁ := Real.arctan '' I with hJ₁
  have hsub : J₁ ⊆ Ioo (-(π / 2)) (π / 2) := by
    rintro _ ⟨t, -, rfl⟩
    exact ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  have hmaps : MapsTo Real.tan J₁ I := by rintro _ ⟨t, ht, rfl⟩; rw [htan]; exact ht
  have hoc : J₁.OrdConnected := isPreconnected_iff_ordConnected.1
    (hc.ordConnected.isPreconnected.image _ Real.continuous_arctan.continuousOn)
  have hdc : C.CausalCurveIn ⊤ J₁ (c ∘ Real.tan) :=
    hc.comp (hc.nonempty.image _) hoc (Real.strictMonoOn_tan.mono hsub) (Real.continuousOn_tan_Ioo.mono hsub) hmaps
  have hbdd : BddAbove J₁ := ⟨π / 2, fun x hx => (hsub hx).2.le⟩
  set s₀ := sSup J₁ with hs₀
  have hle : ∀ t ∈ J₁, t ≤ s₀ := fun t ht => le_csSup hbdd ht
  -- the value at `s₀`, if there is one, is `q`
  have hval : s₀ ∈ J₁ → c (Real.tan s₀) = q := by
    rintro ⟨b, hb, hbs⟩
    rw [← hbs, htan]
    by_contra hne
    obtain ⟨O, O', hO, hO', h1, h2, h3⟩ := t2_separation hne
    obtain ⟨t₀, ht₀, h4⟩ := hq O' (hO'.mem_nhds h2)
    refine h3.le_bot ⟨h1, h4 b hb ?_⟩
    have := hle _ ⟨t₀, ht₀, rfl⟩
    rw [← hbs] at this
    exact Real.arctan_strictMono.le_iff_le.1 this
  set d : ℝ → M := Function.update (c ∘ Real.tan) s₀ q with hd
  have hdJ : ∀ s ∈ J₁, d s = c (Real.tan s) := fun s hs => by
    by_cases h : s = s₀
    · subst h; rw [hd, Function.update_self]; exact (hval hs).symm
    · exact Function.update_of_ne h _ _
  have hd₀ : d s₀ = q := Function.update_self _ _ _
  have hdc' : C.CausalCurveIn ⊤ J₁ d := ⟨hdc.nonempty, hoc, fun a ha b hb =>
    Causal.CurveOn.congr (hdc.curve a ha b hb) fun t ht => (hdJ t (hoc.out ha hb ht)).symm⟩
  have h3 : C.CausalCurveIn ⊤ (insert s₀ J₁) d := by
    by_cases hnot : s₀ ∈ J₁
    · rwa [insert_eq_of_mem hnot]
    have hlt : ∀ t ∈ J₁, t < s₀ := fun t ht => lt_of_le_of_ne (hle t ht) fun e => hnot (e ▸ ht)
    refine Causal.NestedClosed.causalCurveIn_of_insert_sup hdc' hlt ?_ trivial ?_ (by rw [hd₀]; exact hL)
    · refine ⟨fun x hx y hy z hz => ?_⟩
      have hz₀ : z ≤ s₀ := by
        rcases hy with rfl | hy
        · exact hz.2
        · exact hz.2.trans (hlt y hy).le
      rcases hz₀.eq_or_lt with h | h
      · exact Or.inl h
      have hxJ : x ∈ J₁ := hx.resolve_left fun hx => absurd (hx ▸ hz.1) (not_le.2 h)
      obtain ⟨j, hj, hzj⟩ := exists_lt_of_lt_csSup hdc.nonempty h
      exact Or.inr (hoc.out hxJ hj ⟨hz.1, hzj.le⟩)
    · intro N hN
      rw [hd₀] at hN
      obtain ⟨t₀, ht₀, h'⟩ := hq N hN
      rw [mem_map]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hlt _ ⟨t₀, ht₀, rfl⟩))] with s hs h2
      obtain ⟨w, hw, rfl⟩ := hs
      show d (Real.arctan w) ∈ N
      rw [hdJ _ ⟨w, hw, rfl⟩, htan]
      exact h' w hw (Real.arctan_strictMono.lt_iff_lt.1 h2).le
  have hin : ∀ t ∈ I, Real.arctan t ∈ insert s₀ J₁ := fun t ht => Or.inr ⟨t, ht, rfl⟩
  have hK : IsGreatest (insert s₀ J₁) s₀ := ⟨mem_insert _ _, fun s hs => hs.elim le_of_eq (hle s)⟩
  have h4 := extensible_of_append h3 hK hσ (by rw [hσ0, hd₀])
  refine ⟨_, _, h4, ⟨Real.arctan, Real.arctan_strictMono.strictMonoOn _, fun t ht => Or.inl (hin t ht), hoc, fun t ht => ?_⟩,
    ⟨s₀ + 1, Or.inr ⟨by linarith, le_rfl⟩, fun t ht => ?_⟩⟩
  · show (if Real.arctan t ≤ s₀ then d (Real.arctan t) else _) = c t
    rw [if_pos (hle _ ⟨t, ht, rfl⟩), hdJ _ ⟨t, ht, rfl⟩, htan]
  · show (if s₀ + 1 ≤ s₀ then _ else σ (s₀ + 1 - s₀)) ≠ c t
    rw [if_neg (by linarith), add_sub_cancel_left, hσ1]
    exact hy t ht

variable [SingularGXStructure 𝐆 𝐗 M]

/-- The translation of `𝕄` that sends `a` to `b`. -/
theorem exists_translation (a b : 𝐗) : ∃ g : 𝐆, g • a = b := by
  refine ⟨⟨AffineEquiv.constVAdd ℝ 𝐗 (b - a), ?_⟩, ?_⟩
  · show (AffineEquiv.constVAdd ℝ 𝐗 (b - a)).linear ∈ Causal.Flat.lorentz 2
    rw [show (AffineEquiv.constVAdd ℝ 𝐗 (b - a)).linear = 1 from AffineEquiv.linear_constVAdd ..]
    exact one_mem _
  · show (b - a) +ᵥ a = b
    simp

/-- Near a regular point of `M` there is a chart into `𝔼₀`. -/
theorem exists_isEChart_none_of_mem_reg {x : M} (hx : x ∈ Reg 𝐆 𝐗 M) : ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e ∧ x ∈ e.source := by
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
  obtain ⟨d, hd, hyd⟩ := mem_support.1 (mem_reg_iff0.2 (by rw [co.apply_symm_apply]; exact one_ne_zero) : co.symm (0, 1) ∈ Reg 𝐆 𝐗 Mod0)
  obtain ⟨g, hg⟩ := exists_translation (c x) (d (co.symm (0, 1)))
  obtain ⟨e, he, hxe, -⟩ := exists_isEChart_smul hc hd g hxc (hg ▸ d.map_source hyd)
  exact ⟨e, he, hxe⟩

/-- **A causal curve does not fill an open set**: in a small slice `τ = const` its points are countably many. -/
theorem exists_notMem_image (hM : IsSpacetime C) {c : ℝ → M} {I : Set ℝ} (hc : C.CausalCurveIn ⊤ I c) {O : Set M} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ y ∈ O, ∀ t ∈ I, y ≠ c t := by
  obtain ⟨x, hxO, hx⟩ := (isPortly_reg 𝐆 𝐗 M).dense.inter_open_nonempty O hO hne
  obtain ⟨e, he, hxe⟩ := exists_isEChart_none_of_mem_reg hx
  set V : Opens M := ⟨O ∩ e.source, hO.inter e.open_source⟩ with hV
  obtain ⟨V', -, hV'⟩ := le_iff_of_chart hM he (U := V) inter_subset_right
  have hcc := continuousOn_of_curve hc
  -- the times in the slice
  set T : Set ℝ := {t ∈ I | c t ∈ V ∧ (e (c t)).1 = (e x).1} with hT
  have hloc : ∀ t ∈ T, ∃ ε > 0, ∀ s ∈ T, |s - t| < ε → c s = c t := by
    rintro t ⟨htI, htV, hte⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcc t htI (V.isOpen.mem_nhds htV))
    have key : ∀ a ∈ T, ∀ b ∈ T, a ≤ b → (∀ w ∈ Icc a b, |w - t| < ε) → c a = c b := by
      rintro a ⟨haI, haV, hae⟩ b ⟨hbI, hbV, hbe⟩ hab hw
      have h1 : C.CausalCurveOn V c a b := Causal.CurveOn.restrict (hc.curve a haI b hbI) le_rfl le_rfl le_top fun w hw' =>
        hball ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hw w hw', hc.ordConnected.out haI hbI hw'⟩
      have h2 := E0.le_of_le ((hV' _ haV _ hbV).1 (h1.le_of_le le_rfl hab le_rfl))
      by_contra hne'
      have h3 := E0Surgery.fst_lt_of_le_of_ne h2 fun h => hne' (e.injOn haV.2 hbV.2 h)
      rw [hae, hbe] at h3
      exact lt_irrefl _ h3
    refine ⟨ε, hε, fun s hs hst => ?_⟩
    rcases le_total s t with h | h
    · refine key s hs t ⟨htI, htV, hte⟩ h fun w hw => ?_
      rw [abs_lt] at hst ⊢; constructor <;> linarith [hw.1, hw.2]
    · refine (key t ⟨htI, htV, hte⟩ s hs h fun w hw => ?_).symm
      rw [abs_lt] at hst ⊢; constructor <;> linarith [hw.1, hw.2]
  have hcount : (c '' T).Countable := by
    have hl : ∀ t : T, ∀ᶠ s : T in 𝓝 t, c s = c t := fun t => by
      obtain ⟨ε, hε, h⟩ := hloc t t.2
      filter_upwards [Metric.ball_mem_nhds t hε] with s hs
      exact h s s.2 (by rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs)
    have h2 : IsLocallyConstant (fun t : T => c t) := (IsLocallyConstant.iff_eventually_eq _).2 hl
    have h3 : (range fun t : T => c t).Countable := by
      obtain ⟨A, hA, hAd⟩ := exists_countable_dense T
      refine (hA.image fun t : T => c t).mono ?_
      rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs, hsA⟩ := hAd.exists_mem_open (h2.isOpen_fiber (c t)) ⟨t, rfl⟩
      exact ⟨s, hs, hsA⟩
    rwa [image_eq_range]
  -- the slice is not countable
  have hO' : IsOpen (e '' (V : Set M)) := e.isOpen_image_of_subset_source V.isOpen inter_subset_right
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO' (e x) ⟨x, ⟨hxO, hxe⟩, rfl⟩
  have huc : ¬ (Ioo (0 : ℝ) ε).Countable := fun h => by
    have := h.measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  set f : ℝ → M := fun s => e.symm ((e x).1, (e x).2 + s) with hf
  have hft : ∀ s ∈ Ioo (0 : ℝ) ε, (((e x).1, (e x).2 + s) : ℝ × ℂ) ∈ e '' (V : Set M) := fun s hs => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    exact max_lt hε hs.2)
  have hfV : ∀ s ∈ Ioo (0 : ℝ) ε, f s ∈ V ∧ e (f s) = ((e x).1, (e x).2 + s) := fun s hs => by
    obtain ⟨m, hm, hme⟩ := hft s hs
    have : f s = m := by show e.symm _ = m; rw [← hme, e.left_inv hm.2]
    exact ⟨this ▸ hm, by rw [this, hme]⟩
  have hinj : InjOn f (Ioo 0 ε) := fun s hs s' hs' h => by
    have h1 := (hfV s hs).2
    rw [h, (hfV s' hs').2] at h1
    have h2 := add_left_cancel (congrArg Prod.snd h1)
    exact_mod_cast h2.symm
  obtain ⟨_, ⟨s, hs, rfl⟩, hns⟩ : ((f '' Ioo 0 ε) \ (c '' T)).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty]
    intro h
    exact huc (countable_of_injective_of_countable_image hinj (hcount.mono h))
  refine ⟨f s, (hfV s hs).1.1, fun t ht h => hns ⟨t, ⟨ht, h ▸ (hfV s hs).1, ?_⟩, h.symm⟩⟩
  rw [← h, (hfV s hs).2]

/-- **An inextensible causal curve has no future end point**, in every `𝔼_{≥0}`-manifold, causal or not. -/
theorem hasFutureEnd_false (hM : IsSpacetime C) {c : ℝ → M} {I : Set ℝ} (hc : C.Inextensible ⊤ I c) (q : M) : ¬ HasFutureEnd c I q := fun hq => by
  haveI := hM.t2
  have hS := singularFlatAxioms hM
  obtain ⟨y, hy, hyc⟩ := exists_notMem_image hM hc.1 (C.isOpen_Iplus (U := ⊤) (A := {q}))
    (Causal.Causality.Iplus_nonempty_of_mem_Zplus (hS.mem_Zplus q))
  exact hc.2 (extensible_of_hasFutureEnd_of_notMem (localLimitsAt hM q) hS.causallyArcConnected hc.1 hq
    (C.le_of_lt (Causal.Precausality.mem_Iplus_singleton.1 hy)) hyc)

/-- With a past end point `q`, all the points under `q` are on the curve. -/
theorem mem_image_of_hasPastEnd (hM : IsSpacetime C) {c : ℝ → M} {I : Set ℝ} (hc : C.Inextensible ⊤ I c) {q y : M} (hq : HasPastEnd c I q)
    (hy : C.le ⊤ y q) : y ∈ c '' I := by
  haveI := hM.t2
  have hS := singularFlatAxioms hM
  by_contra hyc
  refine hc.dual_reverse.2 (extensible_of_hasFutureEnd_of_notMem (q := q) (y := y) (localLimitsAt hM q).dual
    (Causal.Causality.dual_causallyArcConnectedOn.2 hS.causallyArcConnected) hc.1.reverse ?_ hy fun t ht h => hyc ⟨-t, ht, h.symm⟩)
  intro N hN
  obtain ⟨t₀, ht₀, h'⟩ := hq N hN
  exact ⟨-t₀, by simpa using ht₀, fun t ht htt => h' (-t) ht (by linarith)⟩

/-- **An inextensible causal curve has no past end point that is not a BTZ point.** -/
theorem hasPastEnd_false_of_notMem (hM : IsSpacetime C) {c : ℝ → M} {I : Set ℝ} (hc : C.Inextensible ⊤ I c) {q : M} (hq0 : q ∉ singType M 0) :
    ¬ HasPastEnd c I q := fun hq => by
  have hS := singularFlatAxioms hM
  obtain ⟨y, hy, hyc⟩ := exists_notMem_image hM hc.1 (C.isOpen_Iminus (U := ⊤) (A := {q}))
    (Causal.Causality.Iminus_nonempty_of_mem_Zminus ((hS.mem_Zminus_iff q).2 hq0))
  obtain ⟨t, ht, h⟩ := mem_image_of_hasPastEnd hM hc hq (C.le_of_lt (Causal.Precausality.mem_Iminus_singleton.1 hy))
  exact hyc t ht h.symm

end Avoid

/-! ## 2. The axis of a spear is not in a closed BTZ line -/

section Axis

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
  {U : Set M} {S D : Set E0} {v R : ℝ} {F : M → E0} {Φ : E0 → M}

/-- Near a point `x = Φ(τ, 0)` of the axis, the BTZ points that are after `x` are on the axis, further. -/
theorem IsCoord.exists_after (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ) (hSs : S = E0Spear.spear v R) {τ : ℝ}
    (hτ : v ≤ τ) : ∃ W : Opens M, Φ (τ, 0) ∈ W ∧ ∀ p ∈ W, p ∈ singType M 0 → C.le W (Φ (τ, 0)) p → ∃ τ' ≥ τ, p = Φ (τ', 0) := by
  have hax : ∀ t, v ≤ t → ((t, 0) : E0) ∈ S := fun t ht => by
    rw [hSs]; exact ⟨by simpa [E0.fcoord, E0.rad] using ht, by simpa [E0.rad] using hS.pos.le⟩
  set x := Φ (τ, 0) with hx
  have hxU : x ∈ U := hF.inv_mem (hax τ hτ)
  have hFx : F x = (τ, 0) := hF.right_inv _ (hax τ hτ)
  obtain ⟨e, he, hxe, hev⟩ := hF.extendsAt_axis hM hS hxU (by rw [hFx]; simp [E0.rad])
  have hex : e x = (τ, 0) := by rw [← hFx]; exact (hev.self_of_nhdsWithin hxU).2
  -- the ray near `x`
  have hray : ∀ᶠ t in 𝓝[Ici τ] τ, Φ (t, 0) ∈ e.source ∧ e (Φ (t, 0)) = (t, 0) := by
    have h1 : Tendsto (fun t : ℝ => Φ (t, 0)) (𝓝[Ici τ] τ) (𝓝[U] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => hF.inv_mem (hax t (hτ.trans ht))⟩
      have h2 : Tendsto (fun t : ℝ => ((t, 0) : E0)) (𝓝[Ici τ] τ) (𝓝[S] (τ, 0)) := by
        have h3 : Continuous fun t : ℝ => ((t, 0) : E0) := by fun_prop
        exact tendsto_nhdsWithin_iff.2 ⟨(h3.tendsto τ).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht => hax t (hτ.trans ht)⟩
      exact (hF.inv_cont _ (hax τ hτ)).tendsto.comp h2
    filter_upwards [h1.eventually hev, self_mem_nhdsWithin] with t ht hti
    exact ⟨ht.1, by rw [ht.2, hF.right_inv _ (hax t (hτ.trans hti))]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hray
  have hc : ContinuousAt (fun p => (e p).1) x := (e.continuousAt hxe).fst
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ))
  set W : Opens M := ⟨N ∩ e.source, hNo.inter e.open_source⟩ with hW
  obtain ⟨V, -, hV⟩ := le_iff_of_chart hM he (U := W) inter_subset_right
  refine ⟨W, ⟨hxN, hxe⟩, fun p hp hp0 hxp => ⟨(e p).1, ?_, ?_⟩⟩
  all_goals
    have h1 := E0Surgery.fst_le_of_le (E0.le_of_le ((hV _ ⟨hxN, hxe⟩ _ hp).1 hxp))
    rw [hex] at h1
  · exact h1
  · have h2 : (e p).2 = 0 := (he.mem_sing_iff none_ne_twoPi hp.2).1 hp0.1
    have h3 := hN hp.1
    have h4 := hball (a := (e p).1) ⟨by have := h3; rw [mem_preimage, hex] at this; exact this, h1⟩
    refine e.injOn hp.2 h4.1 ?_
    rw [h4.2]; exact Prod.ext rfl h2

/-- **A causal curve of BTZ points that starts on the axis of a spear stays on it.** -/
theorem IsCoord.axis_stays (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ) (hSs : S = E0Spear.spear v R)
    {c : ℝ → M} {a b τ₀ : ℝ} (hab : a ≤ b) (hc : C.CausalCurveIn ⊤ (Icc a b) c) (h0 : ∀ t ∈ Icc a b, c t ∈ singType M 0) (hτ₀ : v ≤ τ₀)
    (ha : c a = Φ (τ₀, 0)) : ∃ τ ≥ τ₀, c b = Φ (τ, 0) := by
  haveI := hM.t2
  have hax : ∀ t, v ≤ t → ((t, 0) : E0) ∈ S := fun t ht => by
    rw [hSs]; exact ⟨by simpa [E0.fcoord, E0.rad] using ht, by simpa [E0.rad] using hS.pos.le⟩
  have haxi : ∀ t, v < t → ((t, 0) : E0) ∈ interior S := fun t ht => by
    rw [hSs, E0Spear.interior_spear hS.pos]
    exact ⟨by simp [E0.fcoord, E0.rad]; linarith, by simp [E0.rad, hS.pos]⟩
  have hcc := continuousOn_of_curve hc
  set Q : ℝ → Prop := fun t => ∃ τ ≥ τ₀, c t = Φ (τ, 0) with hQ
  set A : Set ℝ := {t ∈ Icc a b | ∀ u ∈ Icc a t, Q u} with hA
  have haA : a ∈ A := ⟨⟨le_rfl, hab⟩, fun u hu => by rw [le_antisymm hu.2 hu.1]; exact ⟨τ₀, le_rfl, ha⟩⟩
  have hbdd : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  set m := sSup A with hm
  have ham : a ≤ m := le_csSup hbdd haA
  have hmb : m ≤ b := csSup_le ⟨a, haA⟩ fun t ht => ht.1.2
  have hbelow : ∀ u, a ≤ u → u < m → Q u := fun u h1 h2 => by
    obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ h2
    exact ht.2 u ⟨h1, hut.le⟩
  have hmQ : Q m := by
    rcases ham.eq_or_lt with h | h
    · rw [← h]; exact ⟨τ₀, le_rfl, ha⟩
    have hJU : ∀ t ∈ Ico a m, c t ∈ U := fun t ht => by
      obtain ⟨τ, hτ, e⟩ := hbelow t ht.1 ht.2
      rw [e]; exact hF.inv_mem (hax τ (hτ₀.trans hτ))
    have hsub : Ico a m ⊆ Icc a b := fun t ht => ⟨ht.1, ht.2.le.trans hmb⟩
    have hF' : ∀ t ∈ Ico a m, (F (c t)).2 = 0 ∧ τ₀ ≤ (F (c t)).1 ∧ c t = Φ ((F (c t)).1, 0) := fun t ht => by
      obtain ⟨τ, hτ, e⟩ := hbelow t ht.1 ht.2
      have h1 : F (c t) = (τ, 0) := by rw [e]; exact hF.right_inv _ (hax τ (hτ₀.trans hτ))
      rw [h1]; exact ⟨rfl, hτ, e⟩
    have hlim : Tendsto c (𝓝[<] m) (𝓝 (c m)) := by
      have h1 := (hcc m ⟨ham, hmb⟩).mono hsub
      have h2 : 𝓝[<] m ≤ 𝓝[Ico a m] m := by rw [nhdsWithin_Ico_eq_nhdsLT h]
      exact h1.tendsto.mono_left h2
    by_cases hin : ∃ t ∈ Ico a m, c t ∈ interior U
    swap
    · -- the curve is constant
      have hconst : ∀ t ∈ Ico a m, c t = Φ (τ₀, 0) := fun t ht => by
        obtain ⟨-, h2, h3⟩ := hF' t ht
        rcases h2.eq_or_lt with h4 | h4
        · rw [h4]; exact h3
        · refine absurd ⟨t, ht, ?_⟩ hin
          rw [h3]
          exact (hF.mem_interior _ (hF.inv_mem (hax _ (hτ₀.trans h2)))).2 (by
            rw [hF.right_inv _ (hax _ (hτ₀.trans h2))]; exact haxi _ (hτ₀.trans_lt h4))
      refine ⟨τ₀, le_rfl, tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)⟩
      filter_upwards [Ioo_mem_nhdsLT h] with t ht using (hconst t ⟨ht.1.le, ht.2⟩).symm
    have hcJ : C.CausalCurveIn ⊤ (Ico a m) c := causalCurveIn_mono hc hsub ⟨a, le_rfl, h⟩ ordConnected_Ico
    obtain ⟨hFc, hle⟩ := hF.le_of_meets hM hS (Or.inl hSs) hcJ hJU hin
    have hgc : ContinuousOn (fun t => (F (c t)).1) (Ico a m) := continuous_fst.comp_continuousOn hFc
    have hmono : ∀ s ∈ Ico a m, ∀ t ∈ Ico a m, s ≤ t → (F (c s)).1 ≤ (F (c t)).1 := fun s hs t ht hst => E0Surgery.fst_le_of_le (hle s hs t ht hst)
    by_cases hb : BddAbove ((fun t => (F (c t)).1) '' Ico a m)
    · -- `τ` has a limit
      set T := sSup ((fun t => (F (c t)).1) '' Ico a m) with hT
      have hTle : ∀ t ∈ Ico a m, (F (c t)).1 ≤ T := fun t ht => le_csSup hb ⟨t, ht, rfl⟩
      have hT₀ : τ₀ ≤ T := (hF' a ⟨le_rfl, h⟩).2.1.trans (hTle a ⟨le_rfl, h⟩)
      have hTlim : Tendsto (fun t => (F (c t)).1) (𝓝[<] m) (𝓝 T) := by
        rw [tendsto_order]
        constructor
        · intro r hr
          obtain ⟨_, ⟨s, hs, rfl⟩, hrs⟩ := exists_lt_of_lt_csSup (⟨_, a, ⟨le_rfl, h⟩, rfl⟩ : ((fun t => (F (c t)).1) '' Ico a m).Nonempty) hr
          filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
          exact lt_of_lt_of_le hrs (hmono s hs t ⟨hs.1.trans ht.1.le, ht.2⟩ ht.1.le)
        · intro r hr
          filter_upwards [Ioo_mem_nhdsLT h] with t ht
          exact (hTle t ⟨ht.1.le, ht.2⟩).trans_lt hr
      refine ⟨T, hT₀, tendsto_nhds_unique hlim ?_⟩
      have h5 : Tendsto (fun t => (((F (c t)).1, 0) : E0)) (𝓝[<] m) (𝓝[S] (T, 0)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hTlim.prodMk_nhds tendsto_const_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT h] with t ht
        exact hax _ (hτ₀.trans (hF' t ⟨ht.1.le, ht.2⟩).2.1)
      refine ((hF.inv_cont _ (hax T (hτ₀.trans hT₀))).tendsto.comp h5).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT h] with t ht
      exact ((hF' t ⟨ht.1.le, ht.2⟩).2.2).symm
    · -- `τ → +∞`: the axis would converge
      exfalso
      obtain ⟨e₀, he₀, -, ht, -, h1⟩ := hF.chart
      refine axis_noLimit hM.isEManifold he₀ (a := v + 1) (fun t ht' => ht ▸ haxi t (by linarith)) (c m) ?_
      rw [tendsto_def]
      intro N hN
      obtain ⟨l, hl, hlN⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).1 (hlim hN)
      set l' := max ((l + m) / 2) a with hl'
      have hl'm : l' < m := max_lt (by linarith [show l < m from hl]) h
      have hl'J : l' ∈ Ico a m := ⟨le_max_right _ _, hl'm⟩
      have hll' : l < l' := lt_of_lt_of_le (by linarith [show l < m from hl]) (le_max_left _ _)
      filter_upwards [eventually_ge_atTop (max (F (c l')).1 (v + 1))] with t ht'
      obtain ⟨_, ⟨s, hs, rfl⟩, hts⟩ := not_bddAbove_iff.1 hb t
      have hts' : t < (F (c s)).1 := hts
      have hls : l' ≤ s := by
        by_contra h2
        exact absurd (hmono s hs l' hl'J (not_le.1 h2).le) (not_le.2 (((le_max_left _ _).trans ht').trans_lt hts'))
      obtain ⟨w, hw, hwt⟩ := intermediate_value_Icc hls (hgc.mono fun w hw => ⟨hl'J.1.trans hw.1, hw.2.trans_lt hs.2⟩)
        ⟨(le_max_left _ _).trans ht', hts'.le⟩
      have hwJ : w ∈ Ico a m := ⟨hl'J.1.trans hw.1, hw.2.trans_lt hs.2⟩
      show e₀.symm (t, 0) ∈ N
      rw [h1 _ (haxi t (by linarith [(le_max_right (F (c l')).1 (v + 1)).trans ht'])), ← hwt, ← (hF' w hwJ).2.2]
      exact hlN ⟨hll'.trans_le hw.1, hwJ.2⟩
  rcases hmb.eq_or_lt with h | h
  · rw [← h]; exact hmQ
  exfalso
  obtain ⟨τ, hτ, e⟩ := hmQ
  obtain ⟨W, hxW, hW⟩ := hF.exists_after hM hS hSs (hτ₀.trans hτ)
  rw [← e] at hxW hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcc m ⟨ham, hmb⟩ (W.isOpen.mem_nhds hxW))
  set m' := min (m + ε / 2) b with hm'
  have hmm' : m < m' := lt_min (by linarith) h
  have hm'A : m' ∈ A := by
    refine ⟨⟨ham.trans hmm'.le, min_le_right _ _⟩, fun u hu => ?_⟩
    rcases lt_trichotomy u m with h1 | h1 | h1
    · exact hbelow u hu.1 h1
    · rw [h1]; exact ⟨τ, hτ, e⟩
    have hin : ∀ w ∈ Icc m u, c w ∈ W := fun w hw => hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hw.1, hw.2, hu.2, min_le_left (m + ε / 2) b], ham.trans hw.1, (hw.2.trans hu.2).trans (min_le_right _ _)⟩
    have huI : u ∈ Icc a b := ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
    have h2 : C.CausalCurveOn W c m u := Causal.CurveOn.restrict (hc.curve m ⟨ham, hmb⟩ u huI) le_rfl le_rfl le_top hin
    obtain ⟨τ', hτ', h3⟩ := hW _ (hin u ⟨h1.le, le_rfl⟩) (h0 u huI) (h2.le_of_le le_rfl h1.le le_rfl)
    exact ⟨τ', hτ.trans hτ', h3⟩
  exact absurd (le_csSup hbdd hm'A) (not_le.2 hmm')

/-- **An inextensible causal curve has no past end point on the axis of a spear.** If it had one, `q`, it would contain the BTZ points just before
`q`, so it would come back to them along the BTZ line; but from `q` it goes along the axis, and never comes back. -/
theorem IsCoord.hasPastEnd_false_axis (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ) (hSs : S = E0Spear.spear v R)
    {c : ℝ → M} {I : Set ℝ} (hc : C.Inextensible ⊤ I c) {q : M} (hqU : q ∈ U) (h0 : E0.rad (F q) = 0) : ¬ HasPastEnd c I q := by
  intro hq
  have hSF := singularFlatAxioms hM
  have hax : ∀ t, v ≤ t → ((t, 0) : E0) ∈ S := fun t ht => by
    rw [hSs]; exact ⟨by simpa [E0.fcoord, E0.rad] using ht, by simpa [E0.rad] using hS.pos.le⟩
  obtain ⟨hq0, -⟩ := hF.mem_singType_zero hM hS hqU h0
  set τq := (F q).1 with hτq
  have hFq : F q = (τq, 0) := Prod.ext rfl (norm_eq_zero.1 h0)
  have hv : v ≤ τq := by
    have h2 := ((hS.region.mem_iff _).1 (hF.maps hqU)).1
    rw [E0.fcoord, h0] at h2; linarith
  have hΦq : q = Φ (τq, 0) := by rw [← hFq]; exact (hF.left_inv q hqU).symm
  obtain ⟨e, he, hqe, hev⟩ := hF.extendsAt_axis hM hS hqU h0
  have heq : e q = (τq, 0) := by rw [← hFq]; exact (hev.self_of_nhdsWithin hqU).2
  -- a point `y` just before `q`
  obtain ⟨N, hN, hNs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  have h1 : Tendsto (fun s : ℝ => e.symm (s, 0)) (𝓝 τq) (𝓝 q) := by
    have h2 : Continuous fun s : ℝ => ((s, 0) : ℝ × ℂ) := by fun_prop
    have h3 := (e.continuousAt_symm (e.map_source hqe)).tendsto
    rw [e.left_inv hqe, heq] at h3
    exact h3.comp (h2.tendsto τq)
  have h2 : ∀ᶠ s in 𝓝 τq, ((s, 0) : ℝ × ℂ) ∈ e.target ∧ e.symm (s, 0) ∈ N := by
    have h3 : Continuous fun s : ℝ => ((s, 0) : ℝ × ℂ) := by fun_prop
    exact (h3.continuousAt.eventually (e.open_target.mem_nhds (show ((τq, 0) : ℝ × ℂ) ∈ e.target by rw [← heq]; exact e.map_source hqe))).and (h1.eventually hN)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h2
  set s := τq - δ / 2 with hs
  have hst : ∀ x ∈ Icc s τq, ((x, 0) : ℝ × ℂ) ∈ e.target ∧ e.symm (x, 0) ∈ N := fun x hx => hball (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  set y := e.symm (s, 0) with hy
  have hsτ : s < τq := by linarith
  have hsI : s ∈ Icc s τq := ⟨le_rfl, hsτ.le⟩
  have hey : e y = (s, 0) := e.right_inv (hst s hsI).1
  have hyq : C.le ⊤ y q := by
    have := le_of_axis hM he hsτ.le fun x hx => (hst x hx).1
    rwa [← heq, e.left_inv hqe] at this
  obtain ⟨t₁, ht₁, hct₁⟩ := mem_image_of_hasPastEnd hM hc hq hyq
  have hy0 : y ∈ singType M 0 := hSF.mem_sing_zero_of_le hq0 hyq
  have hbt : ∀ t ∈ I, t ≤ t₁ → c t ∈ singType M 0 := fun t ht htt => hSF.mem_sing_zero_of_le hy0 (hct₁ ▸ hc.1.le_of_le ht ht₁ htt)
  -- the beginning of `c` is on the axis
  obtain ⟨W, hqW, hW⟩ := hF.exists_after hM hS hSs hv
  rw [← hΦq] at hqW hW
  obtain ⟨W', hqW', hWW'⟩ := localLimitsAt hM q W le_top hqW
  obtain ⟨t₀, ht₀, h3⟩ := hq W' (W'.isOpen.mem_nhds hqW')
  set t₂ := min t₀ t₁ with ht₂
  have ht₂I : t₂ ∈ I := by rcases min_choice t₀ t₁ with h | h <;> rw [ht₂, h] <;> assumption
  have hqle : (q, c t₂) ∈ {z : M × M | C.le W z.1 z.2} := by
    refine hWW' ⟨?_, hqW', h3 t₂ ht₂I (min_le_left _ _)⟩
    rw [mem_closure_iff_nhds]
    intro Z hZ
    obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hZs⟩ := mem_nhds_prod_iff.1 hZ
    obtain ⟨t₃, ht₃, h4⟩ := hq Z₁ hZ₁
    have ht₄I : min t₃ t₂ ∈ I := by rcases min_choice t₃ t₂ with h | h <;> rw [h] <;> assumption
    refine ⟨(c (min t₃ t₂), c t₂), hZs ⟨h4 _ ht₄I (min_le_left _ _), mem_of_mem_nhds hZ₂⟩, ?_⟩
    have h5 : C.CausalCurveOn W' c (min t₃ t₂) t₂ := Causal.CurveOn.restrict (hc.1.curve _ ht₄I _ ht₂I) le_rfl le_rfl le_top fun w hw =>
      h3 w (hc.1.ordConnected.out ht₄I ht₂I hw) (hw.2.trans (min_le_left _ _))
    exact h5.le_of_le le_rfl (min_le_right _ _) le_rfl
  obtain ⟨τ₂, hτ₂, h4⟩ := hW _ (C.le_mem_right hqle) (hbt t₂ ht₂I (min_le_right _ _)) hqle
  -- and so is `y`, further than `q`
  have hsubI : Icc t₂ t₁ ⊆ I := hc.1.ordConnected.out ht₂I ht₁
  obtain ⟨τ, hτ, h5⟩ := hF.axis_stays hM hS hSs (min_le_right t₀ t₁)
    (causalCurveIn_mono hc.1 hsubI ⟨t₂, le_rfl, min_le_right _ _⟩ ordConnected_Icc) (fun t ht => hbt t (hsubI ht) ht.2) (hv.trans hτ₂) h4
  rw [hct₁] at h5
  have hτv := hv.trans (hτ₂.le.trans hτ)
  have hyU : y ∈ U := h5 ▸ hF.inv_mem (hax τ hτv)
  have h6 := (hNs ⟨(hst s hsI).2, hyU⟩).2
  have h6' : (s, 0) = F y := hey.symm.trans h6
  rw [h5, hF.right_inv _ (hax τ hτv)] at h6'
  have h7 : s = τ := congrArg Prod.fst h6'
  linarith [hτ₂.le.trans hτ]

/-- **An inextensible causal curve has no end point in `U`**, `U` a spear, or a blunt spear without BTZ points: `M` is not asked causal. -/
theorem IsCoord.noEndIn (hM : IsSpacetime C) (hS : IsGoodRegion S D v R) (hF : IsCoord U S F Φ) (h0S : S = E0Spear.spear v R ∨ Disjoint U (singType M 0))
    {c : ℝ → M} {I : Set ℝ} (hc : C.Inextensible ⊤ I c) : NoEndIn c I U := fun q hqU => by
  refine ⟨?_, hasFutureEnd_false hM hc q⟩
  rcases (E0.rad_nonneg (F q)).lt_or_eq with h | h
  · exact hasPastEnd_false_of_notMem hM hc (hF.notMem_singType_zero hM hS h0S hqU h)
  rcases h0S with h0S | h0S
  · exact hF.hasPastEnd_false_axis hM hS h0S hc hqU h.symm
  · exact hasPastEnd_false_of_notMem hM hc fun h => h0S.le_bot ⟨hqU, h⟩

end Axis

/-! ## 3. The remark for every `𝔼_{≥0}`-manifold -/

section Statements

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
  {U : Set M} {v R : ℝ} {c : ℝ → M} {I : Set ℝ}

/-- **l.913 for a spear and every `𝔼_{≥0}`-manifold `M`, causal or not**: `c` an inextendible causal curve, an arc of `c` in `U`, that is a component of
`{t ∈ I : c(t) ∈ U}`, satisfies the hypotheses of l.886 if and only if it meets `Int(U)`. -/
theorem isSpearCurve_spear_iff_of_inextensible (hM : IsSpacetime C) (hR : 0 < R) {φ : U ≃ₜ spear v R} (hφ : IsSingIso φ) (hc : C.Inextensible ⊤ I c)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h₀ : c t₀ ∈ U) :
    E0SpearCurves.IsSpearCurve (E0Spear.spear v R) (coord φ ∘ c) (connectedComponentIn (I ∩ c ⁻¹' U) t₀) ↔
      ∃ t ∈ connectedComponentIn (I ∩ c ⁻¹' U) t₀, c t ∈ interior U := by
  have hne : (interior (E0Spear.spear v R)).Nonempty :=
    closure_nonempty_iff.1 ⟨_, (isGoodRegion_spear v hR).dense (φ ⟨c t₀, h₀⟩).2⟩
  obtain ⟨Φ, hF⟩ := exists_isCoord (S := E0Spear.spear v R) hM hφ hne
  exact isSpearCurve_spear_iff hM hR hφ hc.1 (hF.noEndIn hM (isGoodRegion_spear v hR) (Or.inl rfl) hc) ht₀ h₀

/-- **l.913 for a blunt spear and every `𝔼_{≥0}`-manifold `M`, causal or not**, `U` without BTZ point (`disjoint_inter_regType`). -/
theorem isSpearCurve_bspear_iff_of_inextensible (hM : IsSpacetime C) (h0 : Disjoint U (singType M 0)) (hR : 0 < R) {φ : U ≃ₜ bspear v R}
    (hφ : IsSingIso φ) (hc : C.Inextensible ⊤ I c) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h₀ : c t₀ ∈ U) :
    E0SpearCurves.IsSpearCurve (E0BluntSpear.bspear v R) (coord φ ∘ c) (connectedComponentIn (I ∩ c ⁻¹' U) t₀) ↔
      ∃ t ∈ connectedComponentIn (I ∩ c ⁻¹' U) t₀, c t ∈ interior U :=
  isSpearCurve_bspear_iff hM h0 hR hφ hc.1 (fun q hqU => ⟨hasPastEnd_false_of_notMem hM hc fun h => h0.le_bot ⟨hqU, h⟩, hasFutureEnd_false hM hc q⟩) ht₀ h₀

/-- **The sentence of l.913 with « that meet `Int(S)` » and nothing else**: `M` any `𝔼_{≥0}`-manifold, neither globally hyperbolic nor causal, `S` any
spear or blunt spear neighbourhood (l.611, l.621) in `M`, `c` any inextendible causal curve; the components are the arcs of `c` in `S`. -/
theorem btzrem_curve_spear_arcs (hM : IsSpacetime C) :
    (∀ (Δ : Set M) (p : M) (R : ℝ) (U : Set M), IsSpearNbhd C Δ p R U → ∃ (v : ℝ) (φ : U ≃ₜ spear v R), IsSingIso φ ∧
      (∃ h : p ∈ U, (φ ⟨p, h⟩ : Mod0) = vertex v) ∧ ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → ∀ t₀ ∈ I ∩ c ⁻¹' U,
        (E0SpearCurves.IsSpearCurve (E0Spear.spear v R) (coord φ ∘ c) (connectedComponentIn (I ∩ c ⁻¹' U) t₀) ↔
          (c '' connectedComponentIn (I ∩ c ⁻¹' U) t₀ ∩ interior U).Nonempty)) ∧
    ∀ (R : ℝ) (U : Set M), IsBluntSpearNbhd R U → ∃ (v : ℝ) (φ : (U ∩ regType M {β | 0 < β} : Set M) ≃ₜ bspear v R), IsSingIso φ ∧
      ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → ∀ t₀ ∈ I ∩ c ⁻¹' (U ∩ regType M {β | 0 < β}),
        (E0SpearCurves.IsSpearCurve (E0BluntSpear.bspear v R) (coord φ ∘ c) (connectedComponentIn (I ∩ c ⁻¹' (U ∩ regType M {β | 0 < β})) t₀) ↔
          (c '' connectedComponentIn (I ∩ c ⁻¹' (U ∩ regType M {β | 0 < β})) t₀ ∩ interior (U ∩ regType M {β | 0 < β})).Nonempty) := by
  have key : ∀ (J : Set ℝ) (c : ℝ → M) (A : Set M), (∃ t ∈ J, c t ∈ A) ↔ (c '' J ∩ A).Nonempty := fun J c A =>
    ⟨fun ⟨t, ht, h⟩ => ⟨_, ⟨t, ht, rfl⟩, h⟩, fun ⟨_, ⟨t, ht, e⟩, h⟩ => ⟨t, ht, e ▸ h⟩⟩
  refine ⟨fun Δ p R U h => ?_, fun R U h => ?_⟩
  · obtain ⟨v, φ, hφ, hp, -⟩ := h.iso
    exact ⟨v, φ, hφ, hp, fun I c hc t₀ ht₀ => (isSpearCurve_spear_iff_of_inextensible hM h.pos hφ hc ht₀.1 ht₀.2).trans (key _ _ _)⟩
  · obtain ⟨v, φ, hφ⟩ := h.iso
    exact ⟨v, φ, hφ, fun I c hc t₀ ht₀ =>
      (isSpearCurve_bspear_iff_of_inextensible hM (disjoint_inter_regType hM U) h.pos hφ hc ht₀.1 ht₀.2).trans (key _ _ _)⟩

end Statements

end EGeZeroCurveSpear
end GX
