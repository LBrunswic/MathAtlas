import Causal.NestedCausalities
import Causal.LadderLocal

/-!
# A curve with a limit goes on, for a locally closed causality

ETT programme, layer 1 (T-abs-nested-local-closedness). **No label is marked.** The curve half of
`Causal.NestedClosed`.

* `causalCurveIn_of_insert_sup`: if a map is a causal curve of `C` before a point `s₀` and continuous at `s₀`,
  it is a causal curve of `C` up to `s₀`, as soon as limits of pairs near its value at `s₀` are pairs
  nearby. No global hyperbolicity, no strong causality.
* `futureExtensible_of_isGreatest`: a causal curve with a last point `p` is extensible at the future end
  when a causal curve that is not constant leaves `p`.
* `futureExtensible_of_wider`: a causal curve of `C` which a wider causality extends at the future end is
  extensible there for `C`.
* `exists_curve_of_noFutureEndpoint`: in a causally arc-connected causality, `J⁺(p) ≠ {p}` in `M` gives in
  every open `W ∋ p` a causal curve from `p` that does not end at `p`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NestedClosed

open Set TopologicalSpace Topology Filter Causality

variable {M : Type*} [TopologicalSpace M] {C C' : Causality M} {W : Opens M} {I J : Set ℝ} {c : ℝ → M}

variable (C) in
/-- Limits of pairs near `p` are pairs nearby: every open `N ∋ p` of `W` has an open `U ∋ p` such that a
limit in `U × U` of pairs `≤_U` is a pair `≤_N`. -/
def LocalLimitsAt (W : Opens M) (p : M) : Prop :=
  ∀ N : Opens M, N ≤ W → p ∈ N → ∃ U : Opens M, p ∈ U ∧
    closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le N z.1 z.2}

theorem LocalLimitsAt.dual {p : M} (h : LocalLimitsAt C W p) : LocalLimitsAt C.dual W p :=
  fun N hN hp => by
    obtain ⟨U, hpU, hU⟩ := h N hN hp
    refine ⟨U, hpU, ?_⟩
    rintro ⟨a, b⟩ ⟨hcl, ha, hb⟩
    have h' : Prod.swap ((a, b) : M × M) ∈ closure {z : M × M | C.le U z.1 z.2} :=
      map_mem_closure continuous_swap hcl fun z hz => hz
    exact hU ⟨h', hb, ha⟩

/-- **The limit point is on the curve.** `c` is a causal curve of `C` over the interval `J`, whose upper end
`s₀` is not in `J`; it is continuous at `s₀` along `J`. If limits of pairs near `c s₀` are pairs nearby, `c`
is a causal curve of `C` over `J ∪ {s₀}`. -/
theorem causalCurveIn_of_insert_sup {s₀ : ℝ} (hc : C.CausalCurveIn W J c) (hJ : ∀ s ∈ J, s < s₀)
    (hins : (insert s₀ J).OrdConnected) (hs₀ : c s₀ ∈ W) (hcont : ContinuousWithinAt c J s₀)
    (hL : LocalLimitsAt C W (c s₀)) : C.CausalCurveIn W (insert s₀ J) c := by
  have hmem : ∀ t ∈ insert s₀ J, c t ∈ W := by
    rintro t (rfl | ht)
    · exact hs₀
    · exact hc.mem ht
  have hle₀ : ∀ t ∈ insert s₀ J, t ≤ s₀ := by
    rintro t (rfl | ht)
    · exact le_rfl
    · exact (hJ t ht).le
  have hin : ∀ s ∈ insert s₀ J, ∀ t, s ≤ t → t < s₀ → t ∈ J := fun s hs t h1 h2 =>
    (hins.out hs (mem_insert s₀ J) ⟨h1, h2.le⟩).resolve_left h2.ne
  refine ⟨⟨s₀, mem_insert s₀ J⟩, hins, fun a ha b hb => ?_⟩
  refine ⟨fun t ht => hmem t (hins.out ha hb ht), fun t ht N hN htN => ?_⟩
  have htJ' : t ∈ insert s₀ J := hins.out ha hb ht
  rcases (hle₀ t htJ').lt_or_eq with hlt | rfl
  · -- before the limit
    set e := (t + s₀) / 2 with he
    have hte : t < e := by rw [he]; linarith
    have hes : e < s₀ := by rw [he]; linarith
    have heJ : e ∈ J := hin t htJ' e hte.le hes
    have haJ : a ∈ J := hin a ha a le_rfl (ht.1.trans_lt hlt)
    obtain ⟨l, u, hl, hu, hrel⟩ := (hc.curve a haJ e heJ).rel t ⟨ht.1, hte.le⟩ N hN htN
    refine ⟨l, min u e, hl, lt_min hu hte, fun s hs s' hs' h1 h2 h3 => ?_⟩
    have h4 : s' < e := h3.trans_le (min_le_right _ _)
    exact hrel s ⟨hs.1, h2.le.trans h4.le⟩ s' ⟨hs'.1, h4.le⟩ h1 h2 (h3.trans_le (min_le_left _ _))
  · -- at the limit
    obtain ⟨U, hpU, hU⟩ := hL N hN htN
    have hUN : ∀ x y, C.le U x y → C.le N x y := fun x y h =>
      show (x, y) ∈ {z : M × M | C.le N z.1 z.2} from
        hU ⟨subset_closure h, C.le_mem_left h, C.le_mem_right h⟩
    have hUW : U ≤ W := fun x hx => hN (C.le_mem_left (hUN x x (C.le_refl hx)))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hcont (U.isOpen.mem_nhds hpU))
    have hnear : ∀ s ∈ J, t - δ < s → c s ∈ U := fun s hs h => hsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hJ s hs], hs⟩
    have hrel : ∀ s ∈ J, ∀ s' ∈ J, t - δ < s → s ≤ s' → C.le U (c s) (c s') :=
      fun s hs s' hs' h1 h2 =>
        have hUc : C.CausalCurveOn U c s s' := CurveOn.restrict (hc.curve s hs s' hs') le_rfl le_rfl hUW
          fun r hr => hnear r (hc.ordConnected.out hs hs' hr) (h1.trans_le hr.1)
        hUc.le_of_le le_rfl h2 le_rfl
    refine ⟨t - δ, t + 1, by linarith, by linarith, fun s hs s' hs' h1 h2 _ => ?_⟩
    have hs't : s' ≤ t := hle₀ s' (hins.out ha hb hs')
    have hsJ : s ∈ J := hin s (hins.out ha hb hs) s le_rfl (h2.trans_le hs't)
    rcases hs't.lt_or_eq with h | rfl
    · exact hUN _ _ (hrel s hsJ s' (hin s (hins.out ha hb hs) s' h2.le h) h1 h2.le)
    · refine (show (c s, c s') ∈ {z : M × M | C.le N z.1 z.2} from hU ⟨?_, hnear s hsJ h1, hpU⟩)
      have hIoo : Ioo s s' ⊆ J := fun r hr => hin s (hins.out ha hb hs) r hr.1.le hr.2
      haveI : (𝓝[Ioo s s'] s').NeBot := right_nhdsWithin_Ioo_neBot h2
      have h3 : Tendsto c (𝓝[Ioo s s'] s') (𝓝 (c s')) := hcont.mono_left (nhdsWithin_mono _ hIoo)
      exact mem_closure_of_tendsto (tendsto_const_nhds.prodMk_nhds h3)
        (eventually_nhdsWithin_of_forall fun r hr => hrel s hsJ r (hIoo hr) h1 hr.1.le)

/-- **A last point which is no causal end.** -/
theorem futureExtensible_of_isGreatest (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y) {s₀ : ℝ}
    (hc : C.CausalCurveIn W I c) (hs₀ : IsGreatest I s₀) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : C.CausalCurveOn W γ a b) (hγa : γ a = c s₀) (hγb : γ b ≠ c s₀) : C.FutureExtensible W I c := by
  have hlt : a < b := lt_of_le_of_ne hab fun h => hγb (h ▸ hγa)
  have hγI : C.CausalCurveIn W (Icc a b) γ := ⟨⟨a, le_rfl, hab⟩, ordConnected_Icc, fun s hs s' hs' =>
    CurveOn.restrict hγ hs.1 hs'.2 le_rfl fun t ht => hγ.mem t ⟨hs.1.trans ht.1, ht.2.trans hs'.2⟩⟩
  refine futureExtensible_of_final_on (J := {s₀}) (φ := fun _ => a) (t' := b) hcaus hc
    (singleton_subset_iff.2 hs₀.1) (mem_singleton s₀) (fun t ht s hs hst => ?_) hγI
    (subsingleton_singleton.strictMonoOn _) (fun _ _ => ⟨le_rfl, hab⟩) ?_ ?_ ?_ ⟨hab, le_rfl⟩
    (fun _ _ => hlt) ?_
  · rw [mem_singleton_iff] at hs ⊢
    exact le_antisymm (hs₀.2 ht) (hs ▸ hst)
  · rw [image_singleton]; exact ordConnected_singleton
  · rintro t rfl; exact hγa
  · rintro t - t' ht' h
    rw [image_singleton]; exact le_antisymm h ht'.1
  · rintro t rfl; exact hγb

/-- **What a wider causality extends at the future end, `C` extends there.** `C` is antisymmetric on `W`;
limits of pairs near each point of `W` are pairs nearby; from each point of `W` leaves a causal curve of `W`
that does not end there. The wider `C'` is used for the continuity of its curves only. -/
theorem futureExtensible_of_wider (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y)
    (hL : ∀ p ∈ W, LocalLimitsAt C W p)
    (hend : ∀ p ∈ W, ∃ (γ : ℝ → M) (a b : ℝ), a ≤ b ∧ C.CausalCurveOn W γ a b ∧ γ a = p ∧ γ b ≠ p)
    (hc : C.CausalCurveIn W I c) (h : C'.FutureExtensible W I c) : C.FutureExtensible W I c := by
  obtain ⟨I', c', hc', ⟨φ, hφ, hmaps, hoc, heq, hinit⟩, ⟨t', ht', hnew⟩⟩ := h
  have hlt : ∀ t ∈ I, φ t < t' := fun t ht => lt_of_not_ge fun hle => by
    obtain ⟨s, hs, hse⟩ := hinit t ht t' ht' hle
    exact hnew s hs (hse ▸ heq s hs)
  obtain ⟨t₀, ht₀⟩ := hc.nonempty
  have hne : (φ '' I).Nonempty := ⟨φ t₀, t₀, ht₀, rfl⟩
  have hbdd : BddAbove (φ '' I) := ⟨t', by rintro _ ⟨t, ht, rfl⟩; exact (hlt t ht).le⟩
  set s₀ := sSup (φ '' I) with hs₀
  have hle : ∀ t ∈ I, φ t ≤ s₀ := fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
  have hs₀t' : s₀ ≤ t' := csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact (hlt t ht).le)
  have hs₀I' : s₀ ∈ I' := hc'.ordConnected.out (hmaps ht₀) ht' ⟨hle t₀ ht₀, hs₀t'⟩
  by_cases hmem : s₀ ∈ φ '' I
  · -- a last point
    obtain ⟨b, hb, hφb⟩ := hmem
    obtain ⟨γ, u, v, huv, hγ, hγu, hγv⟩ := hend (c b) (hc.mem hb)
    exact futureExtensible_of_isGreatest hcaus hc
      ⟨hb, fun t ht => (hφ.le_iff_le ht hb).1 (hφb ▸ hle t ht)⟩ huv hγ hγu hγv
  -- a limit: add it, then go on
  have hJc : C.CausalCurveIn W (φ '' I) c' := causalCurveIn_image_of_comp hc hφ hoc heq
  have hJlt : ∀ s ∈ φ '' I, s < s₀ := fun s hs =>
    lt_of_le_of_ne (le_csSup hbdd hs) fun h => hmem (h ▸ hs)
  have hins : (insert s₀ (φ '' I)).OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    have hz₀ : z ≤ s₀ := by
      rcases hy with rfl | hy
      · exact hz.2
      · exact hz.2.trans (hJlt y hy).le
    rcases hz₀.eq_or_lt with h | h
    · exact Or.inl h
    refine Or.inr ?_
    have hxJ : x ∈ φ '' I := hx.resolve_left fun hx => absurd (hx ▸ hz.1) (not_le.2 h)
    obtain ⟨j, hj, hzj⟩ := exists_lt_of_lt_csSup hne h
    exact hoc.out hxJ hj ⟨hz.1, hzj.le⟩
  have hφt₀ : φ t₀ < s₀ := hJlt _ ⟨t₀, ht₀, rfl⟩
  have hcont : ContinuousWithinAt c' (φ '' I) s₀ := by
    have h1 := hc'.continuousOn_Icc (hmaps ht₀) hs₀I' s₀ ⟨hφt₀.le, le_rfl⟩
    refine h1.mono_left ?_
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hφt₀)] with s hs h2
    exact ⟨h2.le, (hJlt s hs).le⟩
  have hp : c' s₀ ∈ W := hc'.mem hs₀I'
  have hJ₁ := causalCurveIn_of_insert_sup hJc hJlt hins hp hcont (hL _ hp)
  obtain ⟨γ, u, v, huv, hγ, hγu, hγv⟩ := hend _ hp
  obtain ⟨I'', d, hd, ⟨ψ, hψ, hψmaps, -, hdψ, hψinit⟩, ⟨r, hr, hrnew⟩⟩ :=
    futureExtensible_of_isGreatest hcaus hJ₁ ⟨mem_insert _ _, fun s hs => hs.elim le_of_eq
      fun hs => (hJlt s hs).le⟩ huv hγ hγu hγv
  have hin : ∀ t ∈ I, φ t ∈ insert s₀ (φ '' I) := fun t ht => Or.inr ⟨t, ht, rfl⟩
  have hinit' : ∀ t ∈ I, ∀ r ∈ I'', r ≤ ψ (φ t) → r ∈ (fun t => ψ (φ t)) '' I := by
    intro t ht r hr hrt
    obtain ⟨s, hs, rfl⟩ := hψinit _ (hin t ht) r hr hrt
    have hst : s ≤ φ t := (hψ.le_iff_le hs (hin t ht)).1 hrt
    rcases hs with rfl | ⟨w, hw, rfl⟩
    · exact absurd hst (not_le.2 (hJlt _ ⟨t, ht, rfl⟩))
    · exact ⟨w, hw, rfl⟩
  refine ⟨I'', d, hd, ⟨fun t => ψ (φ t), fun s hs t ht hst => hψ (hin s hs) (hin t ht) (hφ hs ht hst),
    fun t ht => hψmaps (hin t ht), ⟨?_⟩, fun t ht => (hdψ _ (hin t ht)).trans (heq t ht), hinit'⟩,
    ⟨r, hr, fun t ht => (heq t ht) ▸ hrnew _ (hin t ht)⟩⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ z hz
  exact hinit' t ht z (hd.ordConnected.out (hψmaps (hin s hs)) (hψmaps (hin t ht)) hz) hz.2

/-- **No end in `M` is no end in `W`**, with curves: `C` causally arc-connected on a T1 space, `J⁺(p) ≠ {p}`. -/
theorem exists_curve_of_noFutureEndpoint [T1Space M] (hC : C.CausallyArcConnected)
    (hE : C.NoFutureEndpoint) {p : M} (hp : p ∈ W) :
    ∃ (γ : ℝ → M) (a b : ℝ), a ≤ b ∧ C.CausalCurveOn W γ a b ∧ γ a = p ∧ γ b ≠ p := by
  obtain ⟨q, hqp, hpq⟩ := noFutureEndpoint_iff.1 hE p
  obtain ⟨γ, hγ, h0, h1⟩ := (hC ⊤ le_rfl p q).1.1 hpq
  have hcont : ContinuousOn γ (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_le hγ
  -- the last time at `p`
  have hT : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' {p}) := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨s, ⟨hs, hsp⟩, hmax⟩ := hT.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have hsp : γ s = p := hsp
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h => hqp (by rw [← h1, ← h, hsp])
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hcont s hs (W.isOpen.mem_nhds (hsp ▸ hp)))
  set b := min (s + δ / 2) 1 with hb
  have hsb : s < b := lt_min (by linarith) hs1
  refine ⟨γ, s, b, hsb.le, CurveOn.restrict hγ hs.1 (min_le_right _ _) le_top fun t ht => hsub ⟨?_, ?_⟩,
    hsp, fun h => ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left (s + δ / 2) (1 : ℝ)]
  · exact ⟨hs.1.trans ht.1, ht.2.trans (min_le_right _ _)⟩
  · exact absurd (hmax ⟨⟨hs.1.trans hsb.le, min_le_right _ _⟩, h⟩) (not_le.2 hsb)

end NestedClosed

end Causal
