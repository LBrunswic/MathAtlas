import Causal.Inextensible
import Causal.Flat.Cosmological

/-!
# A causal curve with a causal end point is extensible

Model-free part of target T-loc-quasilinear-timelike-lines (`programme/roadmap.toml`). No label.

* `Causal.Causality.IsCausalFutureEnd C W I c y`: `c(s) ≤_N y` for all late `s ∈ I`, for each open
  neighbourhood `N ⊆ W` of `y`.
* `CausalCurveIn.insert_end`: the end can be added to the curve.
* `futureExtensible_of_isCausalFutureEnd`: if a causal curve of `W` leaves `y`, and `W` is causal,
  then `c` is extensible at the future end.
* `exists_isFutureEnd_of_futureExtensible`: conversely a curve which is extensible at the future end, for
  any causality, has a limit in `W`.

## Hypothesis checklist

| `Causal.Causality.futureExtensible_of_tendsto_opens` | here |
|---|---|
| `J^+(x)` closed, `C` strongly causal | ⚠ replaced by the one thing they give at `y`, `IsCausalFutureEnd` |
| `C` causally arc-connected | ⚠ weakened: one causal curve from `y` |
| `C` causal | ⚠ weakened: `≤_W` antisymmetric |

## SCOPE (disclosed)

* `CausalCurveIn.continuousOn` is `Causal.Causality.CausalCurveIn.continuousOn_interval` (`Causal.ExtensibleAlongCurve`)
  again, proved here so as not to import that module.
* The future end only; the past end is the future end of the reversed curve for the dual causality.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology

universe v

namespace Causal

namespace Causality

variable {M : Type v} [TopologicalSpace M] {C : Causality M} {W : Opens M} {I : Set ℝ} {c : ℝ → M}
  {b : ℝ} {y q : M}

variable (C) in
/-- `y` is a **causal future end point** of `c` over `I`, in `W`: in each open neighbourhood `N ⊆ W` of
`y`, the late points of the curve are `≤_N y`. -/
def IsCausalFutureEnd (W : Opens M) (I : Set ℝ) (c : ℝ → M) (y : M) : Prop :=
  ∀ N : Opens M, N ≤ W → y ∈ N → ∃ t ∈ I, ∀ s ∈ I, t ≤ s → C.le N (c s) y

/-- **Adding a causal end point** `y` at the time `b`. -/
theorem CausalCurveIn.insert_end (hc : C.CausalCurveIn W I c) (hbI : ∀ t ∈ I, t ≤ b)
    (hins : (insert b I).OrdConnected) (hyW : y ∈ W) (hb : b ∈ I → c b = y)
    (hy : C.IsCausalFutureEnd W I c y) :
    C.CausalCurveIn W (insert b I) (fun t ↦ if t < b then c t else y) := by
  set d : ℝ → M := fun t ↦ if t < b then c t else y with hd
  have hdlt : ∀ {t}, t < b → d t = c t := fun h ↦ if_pos h
  have hdb : d b = y := if_neg (lt_irrefl b)
  by_cases hbmem : b ∈ I
  · rw [insert_eq_of_mem hbmem]
    refine ⟨hc.nonempty, hc.ordConnected, fun a ha b' hb' ↦ (hc.curve a ha b' hb').congr ?_⟩
    intro t ht
    have htI := hc.ordConnected.out ha hb' ht
    rcases (hbI t htI).lt_or_eq with h | h
    · exact (hdlt h).symm
    · subst h; exact (hb hbmem).trans hdb.symm
  have hlt : ∀ t ∈ I, t < b := fun t ht ↦ (hbI t ht).lt_of_ne fun h ↦ hbmem (h ▸ ht)
  have hle : ∀ t ∈ insert b I, t ≤ b := by
    rintro t (rfl | ht)
    exacts [le_rfl, hbI t ht]
  have hmemI : ∀ t ∈ insert b I, t < b → t ∈ I := fun t ht h ↦ ht.resolve_left h.ne
  refine ⟨⟨b, mem_insert b I⟩, hins, fun a ha b' hb' ↦ ⟨fun t ht ↦ ?_, fun t ht N hN htN ↦ ?_⟩⟩
  · have ht' := hins.out ha hb' ht
    rcases (hle t ht').lt_or_eq with h | h
    · rw [hdlt h]; exact hc.mem (hmemI t ht' h)
    · rw [h, hdb]; exact hyW
  have ht' := hins.out ha hb' ht
  rcases (hle t ht').lt_or_eq with h | h
  · -- before the end
    have htI := hmemI t ht' h
    have haI := hmemI a ha (ht.1.trans_lt h)
    obtain ⟨t₂, ht₂, htt₂⟩ : ∃ t₂ ∈ I, t < t₂ := by
      by_contra hcon
      push Not at hcon
      have h1 : (t + b) / 2 ∈ insert b I :=
        hins.out ht' (mem_insert b I) ⟨by linarith, by linarith⟩
      linarith [hcon _ (hmemI _ h1 (by linarith))]
    rw [hdlt h] at htN
    obtain ⟨l, u, hl, hu, hrel⟩ := (hc.curve a haI t₂ ht₂).rel t ⟨ht.1, htt₂.le⟩ N hN htN
    refine ⟨l, min u t₂, hl, lt_min hu htt₂, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
    have h4 := h3.trans_le (min_le_right _ _)
    rw [hdlt (h2.trans (h4.trans (hlt _ ht₂))), hdlt (h4.trans (hlt _ ht₂))]
    exact hrel s ⟨hs.1, (h2.trans h4).le⟩ s' ⟨hs'.1, h4.le⟩ h1 h2 (h3.trans_le (min_le_left _ _))
  · -- at the end
    subst h
    rw [hdb] at htN
    obtain ⟨t₁, ht₁, hrel⟩ := hy N hN htN
    refine ⟨t₁, t + 1, hlt t₁ ht₁, by linarith, fun s hs s' hs' h1 h2 _ ↦ ?_⟩
    have hsm := hins.out ha hb' hs
    have hsm' := hins.out ha hb' hs'
    have hst : s < t := h2.trans_le (hle _ hsm')
    have hsI := hmemI s hsm hst
    rw [hdlt hst]
    rcases (hle s' hsm').lt_or_eq with h | h
    · have hsI' := hmemI s' hsm' h
      rw [hdlt h]
      have h5 : ∀ r ∈ Icc s s', c r ∈ N := fun r hr ↦
        C.le_mem_left (hrel r (hc.ordConnected.out hsI hsI' hr) (h1.le.trans hr.1))
      exact CausalCurveOn.le_of_le (CurveOn.restrict (hc.curve s hsI s' hsI') le_rfl le_rfl hN h5)
        le_rfl h2.le le_rfl
    · rw [h, hdb]; exact hrel s hsI h1.le

/-- **Appending a causal curve** from the last point. -/
theorem CausalCurveIn.append (hc : C.CausalCurveIn W I c) (hb : IsGreatest I b) {e : ℝ → M}
    (he : C.CausalCurveOn W e 0 1) (he0 : e 0 = c b) :
    ∃ d : ℝ → M, C.CausalCurveIn W (I ∪ Icc b (b + 1)) d ∧ (∀ t ∈ I, d t = c t) ∧ d (b + 1) = e 1 := by
  set e' : ℝ → M := fun t ↦ e (1 * t + -b) with he'
  have hec : C.CausalCurveOn W e' b (b + 1) := CurveOn.comp_affine (k := 1) (m := -b) one_pos (by
    have h1 : (1 : ℝ) * b + -b = 0 := by ring
    have h2 : (1 : ℝ) * (b + 1) + -b = 1 := by ring
    rw [h1, h2]; exact he)
  have heb : c b = e' b := by simp [he', he0]
  set d : ℝ → M := fun t ↦ if t ≤ b then c t else e' t with hd
  have hdle : ∀ {t}, t ≤ b → d t = c t := fun h ↦ if_pos h
  have hdgt : ∀ {t}, b < t → d t = e' t := fun h ↦ if_neg (not_le.2 h)
  have hmemI : ∀ t ∈ I ∪ Icc b (b + 1), t ≤ b → t ∈ I := by
    rintro t (h | h) ht
    · exact h
    · rw [le_antisymm ht h.1]; exact hb.1
  have hmemE : ∀ t ∈ I ∪ Icc b (b + 1), b ≤ t → t ∈ Icc b (b + 1) := by
    rintro t (h | h) ht
    · rw [le_antisymm (hb.2 h) ht]; exact ⟨le_rfl, by linarith⟩
    · exact h
  refine ⟨d, ⟨⟨b, .inl hb.1⟩, ⟨fun x hx y hy z hz ↦ ?_⟩, fun s hs s' hs' ↦ ?_⟩,
    fun t ht ↦ hdle (hb.2 ht), ?_⟩
  · rcases le_total z b with h | h
    · exact .inl (hc.ordConnected.out (hmemI x hx (hz.1.trans h)) hb.1 ⟨hz.1, h⟩)
    · exact .inr ⟨h, hz.2.trans (hmemE y hy (h.trans hz.2)).2⟩
  · rcases lt_or_ge s' s with h | h
    · exact CurveOn.of_lt h
    rcases le_or_gt s' b with h1 | h1
    · exact (hc.curve s (hmemI s hs (h.trans h1)) s' (hmemI s' hs' h1)).congr
        fun t ht ↦ (hdle (ht.2.trans h1)).symm
    have h2 := (hmemE s' hs' h1.le).2
    rcases le_or_gt s b with h3 | h3
    · exact CurveOn.concat C.isRelFamily_le (hc.curve s (hmemI s hs h3) b hb.1)
        (CurveOn.restrict hec le_rfl h2 le_rfl fun t ht ↦ hec.mem t ⟨ht.1, ht.2.trans h2⟩)
        h3 h1.le heb
    · exact (CurveOn.restrict hec h3.le h2 le_rfl fun t ht ↦
        hec.mem t ⟨h3.le.trans ht.1, ht.2.trans h2⟩).congr
        fun t ht ↦ (hdgt (h3.trans_le ht.1)).symm
  · rw [hdgt (by linarith)]
    simp [he']

/-- **A causal curve with a causal end point `y ∈ W` is extensible there**, if some causal curve of `W`
leaves `y` and `W` is causal. -/
theorem futureExtensible_of_isCausalFutureEnd [T1Space M]
    (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y) (hc : C.CausalCurveIn W I c)
    (hyW : y ∈ W) (hy : C.IsCausalFutureEnd W I c y) {e : ℝ → M} (he : C.CausalCurveOn W e 0 1)
    (he0 : e 0 = y) (he1 : e 1 ≠ y) : C.FutureExtensible W I c := by
  obtain ⟨hc', hsub, htan, -, hext⟩ := hc.arctanReparam
  refine hext ?_
  have hy' : C.IsCausalFutureEnd W (Real.arctan '' I) (c ∘ Real.tan) y := by
    intro N hN hyN
    obtain ⟨t, ht, h⟩ := hy N hN hyN
    refine ⟨_, mem_image_of_mem _ ht, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ hts
    simpa [Real.tan_arctan] using h s hs (Real.arctan_strictMono.le_iff_le.1 hts)
  generalize Real.arctan '' I = J, c ∘ Real.tan = γ at *
  have hbdd : BddAbove J := ⟨Real.pi / 2, fun t ht ↦ (hsub ht).2.le⟩
  set b := sSup J
  have hle : ∀ t ∈ J, t ≤ b := fun t ht ↦ le_csSup hbdd ht
  have hb : b ∈ J → γ b = y := fun hbJ ↦ by
    by_contra hne
    let N : Opens M := ⟨{γ b}ᶜ, isOpen_compl_singleton⟩ ⊓ W
    obtain ⟨t, ht, h⟩ := hy' N inf_le_right ⟨fun h ↦ hne h.symm, hyW⟩
    exact (C.le_mem_left (h b hbJ (hle t ht))).1 rfl
  have hins : (insert b J).OrdConnected := by
    refine ⟨fun x hx z hz r hr ↦ ?_⟩
    have hzb : z ≤ b := by rcases hz with rfl | hz; exacts [le_rfl, hle z hz]
    rcases (hr.2.trans hzb).lt_or_eq with h | h
    · have hxJ : x ∈ J := hx.resolve_left (hr.1.trans_lt h).ne
      obtain ⟨j, hj, hrj⟩ := exists_lt_of_lt_csSup hc'.nonempty h
      exact .inr (hc'.ordConnected.out hxJ hj ⟨hr.1, hrj.le⟩)
    · exact .inl h
  have h1 := hc'.insert_end hle hins hyW hb hy'
  have hγ : ∀ t ∈ J, (if t < b then γ t else y) = γ t := fun t ht ↦ by
    rcases (hle t ht).lt_or_eq with h | h
    · exact if_pos h
    · rw [if_neg h.not_lt, h, hb (h ▸ ht)]
  have hgr : IsGreatest (insert b J) b := ⟨mem_insert b J, by
    rintro t (rfl | ht)
    exacts [le_rfl, hle t ht]⟩
  obtain ⟨d, hd, hdc, hd1⟩ := h1.append hgr he (by simp [he0])
  have hdJ : ∀ t ∈ J, d t = γ t := fun t ht ↦ (hdc t (.inr ht)).trans (hγ t ht)
  have hdb : d b = y := (hdc b (.inl rfl)).trans (by simp)
  have hyq : C.le W y (e 1) := he0 ▸ CausalCurveOn.le_of_le he le_rfl zero_le_one le_rfl
  refine ⟨_, d, hd, ⟨id, strictMonoOn_id, fun t ht ↦ .inl (.inr ht), by rw [image_id]; exact hc'.2,
    hdJ, ?_⟩, b + 1, .inr ⟨by linarith, le_rfl⟩, fun t ht heq ↦ ?_⟩
  · rintro t ht t' (ht' | ht') htt'
    · rw [image_id]
      rcases ht' with rfl | ht'
      · exact le_antisymm (hle t ht) htt' ▸ ht
      · exact ht'
    · rw [image_id, show t' = t from le_antisymm htt' ((hle t ht).trans ht'.1)]; exact ht
  · have h2 : C.le W (γ t) y := by
      have := hd.le_of_le (s := t) (s' := b) (.inl (.inr ht)) (.inl (.inl rfl)) (hle t ht)
      rwa [hdJ t ht, hdb] at this
    rw [hd1] at heq
    rw [← heq] at h2
    exact he1 (hcaus h2 hyq)

/-- A causal curve over an interval is continuous. -/
theorem CausalCurveIn.continuousOn (hc : C.CausalCurveIn W I c) : ContinuousOn c I := by
  intro r hr
  have hL : ContinuousWithinAt c (I ∩ Iic r) r := by
    by_cases h0 : ∃ q ∈ I, q < r
    · obtain ⟨q, hq, hqr⟩ := h0
      refine (CurveOn.continuousOn C.isRelFamily_le (hc.curve q hq r hr) r
        ⟨hqr.le, le_rfl⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hqr)] with x hx hx'
      exact ⟨(mem_Ioi.1 hx').le, hx.2⟩
    · push Not at h0
      exact continuousWithinAt_singleton.mono fun x hx ↦ le_antisymm hx.2 (h0 x hx.1)
  have hR : ContinuousWithinAt c (I ∩ Ici r) r := by
    by_cases h0 : ∃ q ∈ I, r < q
    · obtain ⟨q, hq, hqr⟩ := h0
      refine (CurveOn.continuousOn C.isRelFamily_le (hc.curve r hr q hq) r
        ⟨le_rfl, hqr.le⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqr)] with x hx hx'
      exact ⟨hx.2, (mem_Iio.1 hx').le⟩
    · push Not at h0
      exact continuousWithinAt_singleton.mono fun x hx ↦ le_antisymm (h0 x hx.1) hx.2
  refine (hL.union hR).mono fun x hx ↦ ?_
  rcases le_total x r with h1 | h1
  exacts [.inl ⟨hx, h1⟩, .inr ⟨hx, h1⟩]

/-- **A curve extensible at the future end has a limit in `W`** there, for any causality. -/
theorem exists_isFutureEnd_of_futureExtensible (hI : I.Nonempty) (h : C.FutureExtensible W I c) :
    ∃ y ∈ W, ∀ O ∈ 𝓝 y, ∃ t ∈ I, ∀ s ∈ I, t ≤ s → c s ∈ O := by
  obtain ⟨I', c', hc', ⟨φ, hφ, hφI, hφo, hφc, hin⟩, t', ht', hnew⟩ := h
  have hs : ∀ t ∈ I, φ t < t' := fun t ht ↦ by
    by_contra hn
    obtain ⟨r, hr, hrt⟩ := hin t ht t' ht' (not_lt.1 hn)
    exact hnew r hr (hrt ▸ hφc r hr)
  obtain ⟨t₀, ht₀⟩ := hI
  have hbdd : BddAbove (φ '' I) := ⟨t', by rintro _ ⟨t, ht, rfl⟩; exact (hs t ht).le⟩
  have hne : (φ '' I).Nonempty := ⟨_, mem_image_of_mem φ ht₀⟩
  set b := sSup (φ '' I) with hb
  have hub : ∀ t ∈ I, φ t ≤ b := fun t ht ↦ le_csSup hbdd (mem_image_of_mem φ ht)
  have hbI : b ∈ I' := hc'.ordConnected.out (hφI ht₀) ht'
    ⟨hub t₀ ht₀, csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact (hs t ht).le)⟩
  refine ⟨c' b, hc'.mem hbI, fun O hO ↦ ?_⟩
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hc'.continuousOn b hbI hO)
  obtain ⟨_, ⟨t, ht, rfl⟩, h4⟩ := exists_lt_of_lt_csSup hne (show b - ε < sSup (φ '' I) by
    rw [← hb]; linarith)
  refine ⟨t, ht, fun s hs hts ↦ ?_⟩
  rw [← hφc s hs]
  refine h3 ⟨?_, hφI hs⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hφ.monotoneOn ht hs hts], by linarith [hub s hs]⟩

end Causality

end Causal
