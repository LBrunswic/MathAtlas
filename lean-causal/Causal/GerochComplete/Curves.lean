import Causal.Complete
import Causal.Cauchy
import Causal.CurvesExtendOneEnd
import Causal.NestedClosed

/-!
# Complete spacetimes: bounded curves, and Cauchy time functions

Target `T-abs-geroch-complete` (DEC-376), parts (B) and (C); layer 1: no model, no measure. **No label is marked**:
the paper states `theo:geroch` — `ETT.tex:1256` — for compact diamonds. `Causality.Complete` is in `Causal.Complete`.

> every monotone sequence for ≤ that is bounded converges (DEC-376)

## What is proved

* `PastComplete.exists_tendsto_nhdsGT`, `.exists_tendsto_atBot`: a monotone map of the parameter which is bounded below has a
  limit at its open beginning (two sequences are interlaced).
* `AttachesPast C p`, `LimitsAttach C`: **what is asked of a causality near a point**: a causal curve which tends to `p` at its
  beginning, completed by `p`, is a causal curve (`attachesPast_iff`). Suppliers are in `GerochComplete.Attach`.
* **`IsCauchyTimeFunction.limitsAttach`: it is necessary**. If there is a Cauchy time function, limits attach: Hausdorff and a
  countable basis, nothing on the causality.
* `PastComplete.pastExtensible_of_forall_le`: complete towards the past, a curve bounded below is extensible at its past end,
  over any interval.
* `pastComplete_iff`, `futureComplete_iff`, **`complete_iff`**: complete iff no past-inextensible curve is bounded below and no
  future-inextensible one is bounded above. From right to left only the arcs are used
  (`pastComplete_of_forall_pastInextensible`, by a curve through all the points of a sequence,
  `exists_causalCurveIn_of_antitone`).
* **`IsCauchyTimeFunction.complete`**: a Cauchy time function gives completeness, with causal arcs only. Not strict, `≤` not
  closed, end points allowed.
* `Inextensible.exists_univ`: every inextensible curve is one over `ℝ`, up to a monotone change of parameter.
  `IsCauchyTimeFunction.isCauchySurface_level_of_strict`: the levels of a strict Cauchy time function are Cauchy surfaces, in
  every causality.

## Hypothesis checklist

| the target | here |
|---|---|
| (B) causally arc-connected | ✓ carried |
| (B) strict Cauchy time function | ⚠ weakened: a Cauchy time function |
| Hausdorff, countable basis | (B) ✓ T1 and a countable basis (a curve is prolonged at its other end); (C) ⚠ weakened: Hausdorff only |
| (C) without end point | ✓ carried, on the side of time considered |
| (C) `≤` closed, `≤_V` closed for small `V` | ⚠ weakened: `LimitsAttach` |

## SCOPE (disclosed)

* `LimitsAttach` cannot be dropped from `complete_iff`, from left to right: a counter-example by hand is in
  `campaign/T-abs-geroch-complete` (REPORT, hand_proofs, 1; read again in AUDIT-1).
* A Cauchy time function, in the library, is a time function which tends to `±∞` along the inextensible curves over `ℝ`.
* Completeness is on the whole of `M`; no form for an open `W` is given.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter

universe u

namespace Causal.Causality

open NestedClosed

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {I J : Set ℝ} {c γ : ℝ → M} {T : M → ℝ}

/-! ### A monotone bounded map has a limit -/

/-- **A monotone map of the parameter which is bounded below has a limit at its open lower end**, if `C` is
complete towards the past. Nothing is asked of `≤`, nor is the map a curve. -/
theorem PastComplete.exists_tendsto_nhdsGT [T2Space M] (hP : C.PastComplete) {d : ℝ → M} {a b : ℝ} (hab : a < b)
    (hd : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t → C.le ⊤ (d s) (d t)) {q : M} (hq : ∀ s ∈ Ioo a b, C.le ⊤ q (d s)) :
    ∃ p, Tendsto d (𝓝[>] a) (𝓝 p) := by
  obtain ⟨u, hu, hum, hut⟩ := exists_seq_strictAnti_tendsto' hab
  obtain ⟨p, hp⟩ := hP (d ∘ u) q (fun n => hd _ (hum _) _ (hum _) (hu.antitone n.le_succ)) fun n => hq _ (hum n)
  refine ⟨p, fun O hO => ?_⟩
  obtain ⟨O', hO'O, hO', hpO'⟩ := mem_nhds_iff.1 hO
  refine mem_map.2 (mem_of_superset ?_ (preimage_mono hO'O))
  by_contra hnot
  have hfreq : ∀ δ > a, ∃ t, a < t ∧ t < δ ∧ d t ∉ O' := fun δ hδ => by
    by_contra h
    push Not at h
    exact hnot (mem_of_superset (Ioo_mem_nhdsGT hδ) fun t ht => h t ht.1 ht.2)
  -- a decreasing sequence of parameters which visits `u` and the bad ones in turn
  have step : ∀ (n : ℕ) (t : Ioo a b), ∃ t' : Ioo a b, t'.1 ≤ t ∧ (Even n → ∃ k ≥ n, t'.1 = u k) ∧
      (¬ Even n → d t' ∉ O') := fun n t => by
    by_cases hn : Even n
    · obtain ⟨k, hk1, hk2⟩ := ((hut.eventually (gt_mem_nhds t.2.1)).and (eventually_ge_atTop n)).exists
      exact ⟨⟨u k, hum k⟩, hk1.le, fun _ => ⟨k, hk2, rfl⟩, fun h => absurd hn h⟩
    · obtain ⟨s, h1, h2, h3⟩ := hfreq t t.2.1
      exact ⟨⟨s, h1, h2.trans t.2.2⟩, h2.le, fun h => absurd h hn, fun _ => h3⟩
  choose f hf1 hf2 hf3 using step
  let y : ℕ → Ioo a b := fun n => Nat.rec ⟨u 0, hum 0⟩ (fun n v => f n v) n
  have hy : ∀ n, y (n + 1) = f n (y n) := fun _ => rfl
  obtain ⟨l, hl⟩ := hP (fun n => d (y n).1) q (fun n => hd (y (n + 1)).1 (y (n + 1)).2 (y n).1 (y n).2 (by rw [hy]; exact hf1 _ _))
    (fun n => hq (y n).1 (y n).2)
  have e1 : Tendsto (fun n => d (y (2 * n + 1))) atTop (𝓝 p) := fun Q hQ => by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hp.eventually hQ)
    refine mem_map.2 (mem_atTop_sets.2 ⟨K, fun n hn => ?_⟩)
    obtain ⟨k, hk, hke⟩ := hf2 (2 * n) (y (2 * n)) ⟨n, by omega⟩
    show d (y (2 * n + 1)) ∈ Q
    rw [hy, hke]
    exact hK k (by omega)
  have h1 := hl.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 1)) tendsto_id)
  have h2 := hl.comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n + 2)) tendsto_id)
  have hlp : l = p := tendsto_nhds_unique h1 e1
  obtain ⟨n, hn⟩ := (h2.eventually (hO'.mem_nhds (hlp ▸ hpO'))).exists
  refine hf3 (2 * n + 1) (y (2 * n + 1)) (fun ⟨m, hm⟩ => by omega) ?_
  rw [← hy]; exact hn

/-- The same at `-∞`, for a map of `ℝ`. -/
theorem PastComplete.exists_tendsto_atBot [T2Space M] (hP : C.PastComplete) {d : ℝ → M}
    (hd : ∀ s t, s ≤ t → C.le ⊤ (d s) (d t)) {q : M} (hq : ∀ s, C.le ⊤ q (d s)) : ∃ p, Tendsto d atBot (𝓝 p) := by
  obtain ⟨p, hp⟩ := hP.exists_tendsto_nhdsGT (d := d ∘ Real.log) (zero_lt_one' ℝ)
    (fun s hs t _ hst => hd _ _ (Real.log_le_log hs.1 hst)) fun s _ => hq _
  exact ⟨p, (hp.comp Real.tendsto_exp_atBot_nhdsGT).congr fun t => by simp⟩

/-! ### Complete: a bounded curve can be prolonged -/

variable (C) in
/-- **A curve which converges is prolonged by its limit**, at a lower end: if a causal curve tends to `p` at its open
beginning, `p` is before the points of the curve close to it, by relations close to `p`. This is what the prolongation
of curves asks of a causality near a point. It holds with `≤_V` closed for small `V` (`LocalLimitsAt.attachesPast`), with
strong causality and `≤` closed, on locally compact spaces with `≤` closed, and with push-up
(`GerochComplete.Attach`). -/
def AttachesPast (p : M) : Prop := ∀ (c : ℝ → M) (a b : ℝ), a < b → C.CausalCurveIn ⊤ (Ioc a b) c →
  Tendsto c (𝓝[>] a) (𝓝 p) → ∀ N : Opens M, p ∈ N → ∀ᶠ t in 𝓝[>] a, C.le N p (c t)

variable (C) in
/-- **Limits attach**: a causal curve which converges at an end is prolonged by its limit, at each end. -/
def LimitsAttach : Prop := ∀ p, C.AttachesPast p ∧ C.dual.AttachesPast p

/-- **What the definition says**: a causal curve on `]a, b]` which tends to `p` at `a`, and has the value `p` at `a`, is a causal
curve on `[a, b]`. -/
theorem attachesPast_iff {p : M} : C.AttachesPast p ↔ ∀ (c : ℝ → M) (a b : ℝ), a < b → C.CausalCurveIn ⊤ (Ioc a b) c →
    Tendsto c (𝓝[>] a) (𝓝 p) → c a = p → C.CausalCurveOn ⊤ c a b := by
  constructor
  · intro h c a b hab hc hlim hca
    refine ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩
    rcases ht.1.eq_or_lt with rfl | hat
    · obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h c a b hab hc hlim N (hca ▸ htN))
      obtain ⟨δ', hδ', hrel⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hlim (N.isOpen.mem_nhds (hca ▸ htN)))
      refine ⟨a - 1, min δ (min δ' b), by linarith, lt_min hδ (lt_min hδ' hab), fun u hu v hv _ huv hvu => ?_⟩
      have h1 := hvu.trans_le (min_le_left _ _)
      have h2 := hvu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      rcases hu.1.eq_or_lt with rfl | h
      · rw [hca]; exact hsub ⟨huv, h1⟩
      · have h3 : C.CausalCurveOn N c u v := CurveOn.restrict (hc.curve u ⟨h, hu.2⟩ v ⟨h.trans huv, hv.2⟩)
          le_rfl le_rfl le_top fun w hw => hrel ⟨h.trans_le hw.1, hw.2.trans_lt h2⟩
        exact h3.le_of_le le_rfl huv.le le_rfl
    · obtain ⟨m, hm1, hm2⟩ := exists_between hat
      obtain ⟨l, u, hl, hu, hrel⟩ := (hc.curve m ⟨hm1, hm2.le.trans ht.2⟩ b ⟨hab, le_rfl⟩).rel t ⟨hm2.le, ht.2⟩ N le_top htN
      exact ⟨max l m, u, max_lt hl hm2, hu, fun v hv w hw h1 h2 h3 => hrel v ⟨((le_max_right _ _).trans_lt h1).le, hv.2⟩ w
        ⟨((le_max_right _ _).trans_lt (h1.trans h2)).le, hw.2⟩ ((le_max_left _ _).trans_lt h1) h2 h3⟩
  · intro h c a b hab hc hlim N hN
    let d : ℝ → M := fun t => if t = a then p else c t
    have hd : ∀ t, a < t → d t = c t := fun t ht => if_neg ht.ne'
    have hda : d a = p := if_pos rfl
    have h1 : C.CausalCurveIn ⊤ (Ioc a b) d := ⟨hc.nonempty, hc.ordConnected, fun s hs t ht =>
      (hc.curve s hs t ht).congr fun u hu => (hd u (hs.1.trans_le hu.1)).symm⟩
    have h2 := h d a b hab h1 (hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hd t ht).symm)) hda
    obtain ⟨l, u, hl, hu, hrel⟩ := h2.rel a ⟨le_rfl, hab.le⟩ N le_top (by rwa [hda])
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu hab)] with t ht
    have h3 := hrel a ⟨le_rfl, hab.le⟩ t ⟨ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩ hl ht.1
      (ht.2.trans_le (min_le_left _ _))
    rwa [hda, hd t ht.1] at h3

theorem LimitsAttach.dual (h : C.LimitsAttach) : C.dual.LimitsAttach := fun p => (h p).symm

/-- Along a curve which tends to `p` at its beginning, the relations are close to `p`. -/
theorem eventually_le_of_tendsto {p : M} {a b : ℝ} (hab : a < b) (hc : C.CausalCurveIn ⊤ (Ioc a b) c)
    (hlim : Tendsto c (𝓝[>] a) (𝓝 p)) (N : Opens M) (hp : p ∈ N) :
    ∃ δ > a, δ ≤ b ∧ ∀ s t, a < s → s ≤ t → t < δ → C.le N (c s) (c t) := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hlim (N.isOpen.mem_nhds hp))
  refine ⟨min δ b, lt_min hδ hab, min_le_right _ _, fun s t hs hst ht => ?_⟩
  have htb : t < b := ht.trans_le (min_le_right _ _)
  have h1 : C.CausalCurveOn N c s t := CurveOn.restrict (hc.curve s ⟨hs, hst.trans htb.le⟩ t ⟨hs.trans_le hst, htb.le⟩)
    le_rfl le_rfl le_top fun u hu => hsub ⟨hs.trans_le hu.1, hu.2.trans_lt (ht.trans_le (min_le_left _ _))⟩
  exact h1.le_of_le le_rfl hst le_rfl

/-- Limits attach at `p` if limits of related pairs near `p` are related nearby. -/
theorem _root_.Causal.NestedClosed.LocalLimitsAt.attachesPast {p : M} (h : LocalLimitsAt C ⊤ p) :
    C.AttachesPast p := by
  intro c a b hab hc hlim N hp
  obtain ⟨U, hpU, hU⟩ := h N le_top hp
  obtain ⟨δ, hδ, -, hrel⟩ := eventually_le_of_tendsto hab hc hlim U hpU
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hle : ∀ᶠ s in 𝓝[>] a, C.le U (c s) (c t) := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs using hrel s t hs.1 hs.2.le ht.2
  refine hU ⟨mem_closure_of_tendsto (hlim.prodMk_nhds tendsto_const_nhds) hle, hpU, ?_⟩
  exact C.le_mem_left (hrel t t ht.1 le_rfl ht.2)

theorem limitsAttach_of_localLimits (h : ∀ p, LocalLimitsAt C ⊤ p) : C.LimitsAttach := fun p =>
  ⟨(h p).attachesPast, (h p).dual.attachesPast⟩

/-- **A curve which has a limit at its open lower end is extensible there**, if limits attach. Beside
`Causality.pastExtensible_of_tendsto`: neither closed pasts nor strong causality. -/
theorem AttachesPast.pastExtensible (hC : C.CausallyArcConnected) (hcaus : C.IsCausal)
    (hc : C.CausalCurveIn ⊤ I c) {a : ℝ} {p : M} (haI : ∀ t ∈ I, a < t) (hins : (insert a I).OrdConnected)
    (hlim : Tendsto c (𝓝[>] a) (𝓝 p)) (hA : C.AttachesPast p) (hp : C.Jminus ⊤ {p} ≠ {p}) :
    C.PastExtensible ⊤ I c := by
  set c₀ : ℝ → M := fun t => if t ≤ a then p else c t with hc₀
  have hc₀a : c₀ a = p := by simp [hc₀]
  have hc₀gt : ∀ {t}, a < t → c₀ t = c t := fun h => by simp [hc₀, not_le.2 h]
  have hmemI : ∀ {b t}, b ∈ insert a I → a < t → t ≤ b → t ∈ I := fun hb hat htb => by
    rcases hins.out (mem_insert a I) hb ⟨hat.le, htb⟩ with h | h
    · exact absurd h hat.ne'
    · exact h
  have h₀ : C.CausalCurveIn ⊤ (insert a I) c₀ := by
    refine ⟨⟨a, mem_insert a I⟩, hins, fun s hs s' hs' => ?_⟩
    rcases lt_or_ge s' s with h | hss'
    · exact CurveOn.of_lt h
    rcases hs with rfl | hs
    swap
    · exact (hc.curve s hs s' (hmemI hs' ((haI s hs).trans_le hss') le_rfl)).congr fun t ht =>
        (hc₀gt ((haI s hs).trans_le ht.1)).symm
    rcases hss'.eq_or_lt with h | hss'
    · subst h
      exact (causalCurveOn_const (C := C) (p := p) (W := ⊤) trivial).congr fun t ht => by
        rw [le_antisymm ht.2 ht.1, hc₀a]
    have hs'I : s' ∈ I := hmemI hs' hss' le_rfl
    have hc' : C.CausalCurveIn ⊤ (Ioc s s') c := ⟨⟨s', hss', le_rfl⟩, ordConnected_Ioc, fun u hu v hv =>
      hc.curve u (hmemI hs' hu.1 hu.2) v (hmemI hs' hv.1 hv.2)⟩
    refine ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩
    rcases ht.1.eq_or_lt with h | hst
    · subst h
      rw [hc₀a] at htN
      obtain ⟨δ, hδ, -, hrel⟩ := eventually_le_of_tendsto hss' hc' hlim N htN
      obtain ⟨δ', hδ', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hA c s s' hss' hc' hlim N htN)
      refine ⟨s - 1, min δ δ', by linarith, lt_min hδ hδ', fun u hu v hv _ huv hvu => ?_⟩
      have hv' : s < v := hu.1.trans_lt huv
      rw [hc₀gt hv']
      rcases hu.1.eq_or_lt with h | h
      · rw [← h, hc₀a]; exact hsub ⟨hv', hvu.trans_le (min_le_right _ _)⟩
      · rw [hc₀gt h]; exact hrel u v h huv.le (hvu.trans_le (min_le_left _ _))
    · obtain ⟨m, hm1, hm2⟩ := exists_between hst
      rw [hc₀gt hst] at htN
      obtain ⟨l, u, hl, hu, hrel⟩ := (hc.curve m (hmemI hs' hm1 (hm2.le.trans ht.2)) s' hs'I).rel t
        ⟨hm2.le, ht.2⟩ N le_top htN
      refine ⟨max l m, u, max_lt hl hm2, hu, fun v hv w hw h1 h2 h3 => ?_⟩
      have hmv : m < v := (le_max_right _ _).trans_lt h1
      rw [hc₀gt (hm1.trans hmv), hc₀gt (hm1.trans (hmv.trans h2))]
      exact hrel v ⟨hmv.le, hv.2⟩ w ⟨(hmv.trans h2).le, hw.2⟩ ((le_max_left _ _).trans_lt h1) h2 h3
  obtain ⟨q, hqJ, hqne⟩ := exists_ne_of_ne_singleton
    (by simpa using C.le_refl (show p ∈ (⊤ : Opens M) from trivial) : p ∈ C.Jminus ⊤ {p}) hp
  have hq : C.le ⊤ q p := by simpa using hqJ
  have hleast : IsLeast (insert a I) a := ⟨mem_insert a I, fun t ht => by
    rcases ht with h | h
    · exact h.ge
    · exact (haI t h).le⟩
  obtain ⟨c', hc', heq, h0⟩ := exists_prepend hC h₀ hleast (q := q) (by rwa [hc₀a])
  have hcI : ∀ t ∈ I, c' t = c t := fun t ht => by rw [heq t (mem_insert_of_mem a ht), hc₀gt (haI t ht)]
  refine ⟨_, c', hc', ⟨id, strictMonoOn_id, fun t ht => Or.inr (mem_insert_of_mem a ht), by
    rw [image_id]; exact hc.ordConnected, hcI, ?_⟩, ⟨a - 1, Or.inl ⟨le_rfl, by linarith⟩, fun t ht hqt => ?_⟩⟩
  · intro t ht t' ht' htt'
    have hat' : a < t' := (haI t ht).trans_le htt'
    rcases ht' with ht' | ht'
    · exact absurd ht'.2 (not_le.2 hat')
    · rcases ht' with h | h
      · exact absurd h (ne_of_gt hat')
      · exact ⟨t', h, rfl⟩
  · rw [h0] at hqt
    have h1 := h₀.le_of_le (mem_insert a I) (mem_insert_of_mem a ht) (haI t ht).le
    rw [hc₀a, hc₀gt (haI t ht), ← hqt] at h1
    exact hqne (hcaus hq h1)

/-- **A curve bounded below is extensible at its past end**, over any interval, if `C` is complete towards the past. No
hypothesis of closedness on `M`, no strong causality, no local compactness. -/
theorem PastComplete.pastExtensible_of_forall_le [T2Space M] (hP : C.PastComplete) (hC : C.CausallyArcConnected)
    (hL : ∀ p, C.AttachesPast p) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hc : C.CausalCurveIn ⊤ I c) {q : M}
    (hq : ∀ s ∈ I, C.le ⊤ q (c s)) : C.PastExtensible ⊤ I c := by
  have hcaus := hP.isCausal
  by_cases hmin : ∃ a, IsLeast I a
  · obtain ⟨a, ha⟩ := hmin
    exact pastExtensible_of_isLeast hC hcaus hc ha (hJm _)
  -- the parameters are carried above `0` by the exponential
  set K : Set ℝ := Real.exp '' I with hK
  have hKpos : ∀ s ∈ K, 0 < s := by rintro _ ⟨t, -, rfl⟩; exact Real.exp_pos t
  have hlogK : ∀ s ∈ K, Real.log s ∈ I := by rintro _ ⟨t, ht, rfl⟩; rwa [Real.log_exp]
  have hKoc : K.OrdConnected := by
    refine ⟨fun x hx y hy z hz => ⟨Real.log z, hc.ordConnected.out (hlogK x hx) (hlogK y hy) ⟨?_, ?_⟩, ?_⟩⟩
    · exact Real.log_le_log (hKpos x hx) hz.1
    · exact Real.log_le_log ((hKpos x hx).trans_le hz.1) hz.2
    · exact Real.exp_log ((hKpos x hx).trans_le hz.1)
  have hKne : K.Nonempty := hc.nonempty.image _
  have hd : C.CausalCurveIn ⊤ K (c ∘ Real.log) := hc.comp hKne hKoc
    (Real.strictMonoOn_log.mono hKpos) (Real.continuousOn_log.mono fun x hx => (hKpos x hx).ne') hlogK
  have hbdd : BddBelow K := ⟨0, fun s hs => (hKpos s hs).le⟩
  set a := sInf K with ha
  have haK : ∀ t ∈ K, a < t := fun t ht => lt_of_le_of_ne (csInf_le hbdd ht) fun h => by
    refine hmin ⟨Real.log t, hlogK t ht, fun s hs => ?_⟩
    rw [Real.log_le_iff_le_exp (hKpos t ht), ← h]
    exact csInf_le hbdd ⟨s, hs, rfl⟩
  obtain ⟨b, hb⟩ := hKne
  have hsub : ∀ t, a < t → t ≤ b → t ∈ K := fun t h1 h2 => by
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨b, hb⟩ h1
    exact hKoc.out hs hb ⟨hst.le, h2⟩
  have hins : (insert a K).OrdConnected := by
    refine ⟨?_⟩
    rintro x hx y hy z ⟨hz1, hz2⟩
    rcases hy with rfl | hy
    · rcases hx with rfl | hx
      · exact Or.inl (le_antisymm hz2 hz1)
      · exact absurd (hz1.trans hz2) (not_le.2 (haK x hx))
    · rcases hx with rfl | hx
      · rcases eq_or_lt_of_le hz1 with h | h
        · exact Or.inl h.symm
        · obtain ⟨s, hs, hsz⟩ := exists_lt_of_csInf_lt ⟨b, hb⟩ h
          exact Or.inr (hKoc.out hs hy ⟨hsz.le, hz2⟩)
      · exact Or.inr (hKoc.out hx hy ⟨hz1, hz2⟩)
  obtain ⟨p, hp⟩ := hP.exists_tendsto_nhdsGT (d := c ∘ Real.log) (haK b hb)
    (fun s hs t ht hst => hd.le_of_le (hsub s hs.1 hs.2.le) (hsub t ht.1 ht.2.le) hst)
    (q := q) fun s hs => hq _ (hlogK s (hsub s hs.1 hs.2.le))
  have hext := (hL p).pastExtensible hC hcaus hd haK hins hp (hJm p)
  exact hext.of_comp (ψ := Real.exp) (Real.exp_strictMono.strictMonoOn _) (fun t ht => ⟨t, ht, rfl⟩)
    (fun y hy => ⟨Real.log y, hlogK y hy, Real.exp_log (hKpos y hy)⟩) (fun t _ => by simp [Real.log_exp])

/-! ### From a chain to a curve -/

/-- **A curve through all the points of a decreasing sequence**, over `]-∞, 0]`, with the `n`-th point at `-n`. -/
theorem exists_causalCurveIn_of_antitone (hC : C.CausallyArcConnected) {x : ℕ → M}
    (hx : ∀ n, C.le ⊤ (x (n + 1)) (x n)) : ∃ c : ℝ → M, C.CausalCurveIn ⊤ (Iic 0) c ∧ ∀ n : ℕ, c (-n) = x n := by
  choose g hg hg0 hg1 using fun n => (hC ⊤ le_rfl (x (n + 1)) (x n)).1.1 (hx n)
  set c : ℝ → M := fun t => g ⌊-t⌋₊ (t + (⌊-t⌋₊ + 1)) with hcdef
  have hcn : ∀ n : ℕ, c (-n) = x n := fun n => by
    simp only [hcdef, neg_neg, Nat.floor_natCast]
    rw [show -(n : ℝ) + (n + 1) = 1 by ring, hg1]
  have hcI : ∀ (n : ℕ) (t : ℝ), -(n + 1 : ℝ) ≤ t → t ≤ -n → c t = g n (t + (n + 1)) := fun n t h1 h2 => by
    rcases h1.eq_or_lt with h | h
    · rw [← h, show -(n + 1 : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring, hcn,
        show -((n + 1 : ℕ) : ℝ) + (n + 1) = 0 by push_cast; ring, hg0]
    · have : ⌊-t⌋₊ = n := (Nat.floor_eq_iff (by have := n.cast_nonneg (α := ℝ); linarith)).2
        ⟨by linarith, by linarith⟩
      simp only [hcdef, this]
  have hcurve : ∀ n : ℕ, C.CausalCurveOn ⊤ c (-n) 0 := fun n => by
    induction n with
    | zero => 
      have h0 := hcn 0
      refine (causalCurveOn_const (C := C) (p := x 0) (W := ⊤) trivial).congr fun t ht => ?_
      have : t = -((0 : ℕ) : ℝ) := le_antisymm (by simpa using ht.2) ht.1
      rw [this, h0]
    | succ n ih =>
      have h1 : C.CausalCurveOn ⊤ (fun t => g n (1 * t + (n + 1))) (-((n + 1 : ℕ) : ℝ)) (-n) :=
        CurveOn.comp_affine (k := 1) (m := n + 1) one_pos (by
          have e1 : (1 : ℝ) * (-((n + 1 : ℕ) : ℝ)) + (n + 1) = 0 := by push_cast; ring
          have e2 : (1 : ℝ) * (-(n : ℝ)) + (n + 1) = 1 := by ring
          rw [e1, e2]; exact hg n)
      refine (CurveOn.concat C.isRelFamily_le h1 ih (by push_cast; linarith) (by simp) ?_).congr fun t ht => ?_
      · rw [hcn, show (1 : ℝ) * (-(n : ℝ)) + (n + 1) = 1 by ring, hg1]
      · by_cases h : t ≤ -n
        · simp only [h, if_true]
          rw [hcI n t (by have := ht.1; push_cast at this; linarith) h, one_mul]
        · simp only [h, if_false]
  refine ⟨c, ⟨⟨0, mem_Iic.2 le_rfl⟩, ordConnected_Iic, fun a ha b hb => ?_⟩, hcn⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact CurveOn.restrict (hcurve n) (by linarith) hb le_rfl fun _ _ => trivial

/-- An extension at the past end of a curve over `]-∞, 0]` gives it a limit. -/
theorem PastExtensible.exists_tendsto_atBot (h : C.PastExtensible ⊤ (Iic 0) c) : ∃ p, Tendsto c atBot (𝓝 p) := by
  obtain ⟨I', c', hc', ⟨φ, hφ, hm, -, he, hend⟩, t', ht', hnew⟩ := h
  have hlt : ∀ t ≤ (0 : ℝ), t' < φ t := fun t ht => by
    by_contra hle
    obtain ⟨s, hs, hse⟩ := hend t ht t' ht' (not_lt.1 hle)
    exact hnew s hs (hse ▸ he s hs)
  -- `φ` made monotone on `ℝ`
  set ψ : ℝ → ℝ := fun t => φ (min t 0) with hψ
  have hψm : Monotone ψ := fun s t hst => hφ.monotoneOn (mem_Iic.2 (min_le_right s 0)) (mem_Iic.2 (min_le_right t 0)) (min_le_min_right 0 hst)
  have hψb : BddBelow (range ψ) := ⟨t', by rintro _ ⟨t, rfl⟩; exact (hlt _ (min_le_right _ _)).le⟩
  have hψl : Tendsto ψ atBot (𝓝 (⨅ t, ψ t)) := tendsto_atBot_ciInf hψm hψb
  set a := ⨅ t, ψ t with ha
  have ha1 : t' ≤ a := le_ciInf fun t => (hlt _ (min_le_right _ _)).le
  have ha2 : ∀ t, a ≤ ψ t := fun t => ciInf_le hψb t
  have hmem : ∀ t, ψ t ∈ I' := fun t => hm (min_le_right t 0)
  have haI : a ∈ I' := hc'.ordConnected.out ht' (hmem 0) ⟨ha1, ha2 0⟩
  have hcont := CurveOn.continuousOn C.isRelFamily_le (hc'.curve a haI (ψ 0) (hmem 0)) a ⟨le_rfl, ha2 0⟩
  have h1 : Tendsto ψ atBot (𝓝[Icc a (ψ 0)] a) := tendsto_nhdsWithin_iff.2 ⟨hψl, by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using ⟨ha2 t, hψm ht⟩⟩
  refine ⟨c' a, (hcont.tendsto.comp h1).congr' ?_⟩
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  simp only [Function.comp, hψ, min_eq_left ht]
  exact he t ht

/-- **If no past-inextensible curve is bounded below, `C` is complete towards the past.** -/
theorem pastComplete_of_forall_pastInextensible (hC : C.CausallyArcConnected)
    (h : ∀ (I : Set ℝ) (c : ℝ → M), C.PastInextensible ⊤ I c → ∀ q, ¬ ∀ t ∈ I, C.le ⊤ q (c t)) : C.PastComplete := by
  intro x q hx hq
  obtain ⟨c, hc, hcn⟩ := exists_causalCurveIn_of_antitone hC hx
  have hext : C.PastExtensible ⊤ (Iic 0) c := by
    by_contra hne
    refine h _ c ⟨hc, hne⟩ q fun t ht => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    exact C.le_trans (hq n) (hcn n ▸ hc.le_of_le (show -(n : ℝ) ≤ 0 by simp) ht (by linarith))
  obtain ⟨p, hp⟩ := hext.exists_tendsto_atBot
  refine ⟨p, (hp.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).congr fun n => ?_⟩
  exact hcn n

/-- **Complete towards the past: no past-inextensible curve is bounded below.** -/
theorem pastComplete_iff [T2Space M] (hC : C.CausallyArcConnected) (hL : C.LimitsAttach)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) : C.PastComplete ↔
      ∀ (I : Set ℝ) (c : ℝ → M), C.PastInextensible ⊤ I c → ∀ q, ¬ ∀ t ∈ I, C.le ⊤ q (c t) :=
  ⟨fun hP _ _ hc _ hq => hc.2 (hP.pastExtensible_of_forall_le hC (fun p => (hL p).1) hJm hc.1 hq),
    pastComplete_of_forall_pastInextensible hC⟩

/-- **Complete towards the future: no future-inextensible curve is bounded above.** -/
theorem futureComplete_iff [T2Space M] (hC : C.CausallyArcConnected) (hL : C.LimitsAttach)
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) : C.FutureComplete ↔
      ∀ (I : Set ℝ) (c : ℝ → M), C.FutureInextensible ⊤ I c → ∀ q, ¬ ∀ t ∈ I, C.le ⊤ (c t) q := by
  rw [← dual_pastComplete, pastComplete_iff (dual_causallyArcConnectedOn.2 hC) hL.dual hJp]
  constructor
  · intro h I c hc q hq
    exact h (-I) (fun t => c (-t)) (dual_pastInextensible_iff.2 hc) q fun t ht => hq (-t) ht
  · intro h I c hc q hq
    refine h (-I) (fun t => c (-t)) ?_ q fun t ht => hq (-t) ht
    exact dual_pastInextensible_iff.1 (by simpa using hc)

/-- **Complete: an inextensible curve leaves every past and every future.** The form of « an inextensible curve leaves
every compact set » for a complete spacetime; both sides of time, for the ends of the curve one by one. -/
theorem complete_iff [T2Space M] (hC : C.CausallyArcConnected) (hL : C.LimitsAttach)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) : C.Complete ↔
      (∀ (I : Set ℝ) (c : ℝ → M), C.PastInextensible ⊤ I c → ∀ q, ¬ ∀ t ∈ I, C.le ⊤ q (c t)) ∧
      ∀ (I : Set ℝ) (c : ℝ → M), C.FutureInextensible ⊤ I c → ∀ q, ¬ ∀ t ∈ I, C.le ⊤ (c t) q :=
  and_congr (pastComplete_iff hC hL hJm) (futureComplete_iff hC hL hJp)

/-! ### A Cauchy time function gives completeness -/

/-- A causal curve read along a continuous monotone map is a causal curve: it may stop for a while. -/
theorem CausalCurveIn.comp_monotone (hc : C.CausalCurveIn ⊤ I c) {ρ : ℝ → ℝ} (hρ : Monotone ρ) (hρc : Continuous ρ)
    (hJ : J.Nonempty) (hJc : J.OrdConnected) (hm : MapsTo ρ J I) : C.CausalCurveIn ⊤ J (c ∘ ρ) := by
  refine ⟨hJ, hJc, fun a ha b hb => ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩⟩
  have hab := ht.1.trans ht.2
  have hmem : ∀ s ∈ Icc a b, ρ s ∈ Icc (ρ a) (ρ b) := fun s hs => ⟨hρ hs.1, hρ hs.2⟩
  have hcur := hc.curve (ρ a) (hm ha) (ρ b) (hm hb)
  obtain ⟨l, u, hl, hu, hrel⟩ := hcur.rel (ρ t) (hmem t ht) N le_top htN
  have hcont : ContinuousWithinAt (c ∘ ρ) (Icc a b) t :=
    (CurveOn.continuousOn C.isRelFamily_le hcur (ρ t) (hmem t ht)).comp hρc.continuousWithinAt hmem
  have hev : ∀ᶠ s in 𝓝 t, l < ρ s ∧ ρ s < u ∧ (s ∈ Icc a b → c (ρ s) ∈ N) :=
    (hρc.continuousAt.eventually (Ioo_mem_nhds hl hu)).mp ((eventually_nhdsWithin_iff.1
      (hcont.eventually (N.isOpen.mem_nhds htN))).mono fun s h1 h2 => ⟨h2.1, h2.2, h1⟩)
  obtain ⟨l', u', ht', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  refine ⟨l', u', ht'.1, ht'.2, fun s hs s' hs' h1 h2 h3 => ?_⟩
  have e := hsub (show s ∈ Ioo l' u' from ⟨h1, h2.trans h3⟩)
  have e' := hsub (show s' ∈ Ioo l' u' from ⟨h1.trans h2, h3⟩)
  rcases (hρ h2.le).eq_or_lt with h | h
  · show C.le N (c (ρ s)) (c (ρ s'))
    rw [← h]; exact C.le_refl (e.2.2 hs)
  · exact hrel _ (hmem s hs) _ (hmem s' hs') e.1 h e'.2.1

/-- An inextensible curve, prolonged by constants, is inextensible. -/
theorem Inextensible.comp_retraction (hc : C.Inextensible ⊤ I c) {ρ : ℝ → ℝ} (hρ : Monotone ρ) (hρc : Continuous ρ)
    (hJc : J.OrdConnected) (hIJ : I ⊆ J) (hm : MapsTo ρ J I) (hid : ∀ t ∈ I, ρ t = t) :
    C.Inextensible ⊤ J (c ∘ ρ) := by
  refine ⟨hc.1.comp_monotone hρ hρc (hc.1.nonempty.mono hIJ) hJc hm, fun h => hc.2 ?_⟩
  obtain ⟨I', c', hc', ⟨φ, hφ, hφm, hφo, hφe⟩, t', ht', hnew⟩ := h
  refine ⟨I', c', hc', ⟨φ, hφ.mono hIJ, hφm.mono_left hIJ, ⟨?_⟩, fun t ht => ?_⟩, t', ht', fun t ht => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ z hz
    obtain ⟨w, hw, rfl⟩ := hφo.out ⟨s, hIJ hs, rfl⟩ ⟨s', hIJ hs', rfl⟩ hz
    exact ⟨w, hc.1.ordConnected.out hs hs' ⟨(hφ.le_iff_le (hIJ hs) hw).1 hz.1, (hφ.le_iff_le hw (hIJ hs')).1 hz.2⟩, rfl⟩
  · rw [hφe t (hIJ ht), Function.comp, hid t ht]
  · have := hnew t (hIJ ht)
    rwa [Function.comp, hid t ht] at this

/-- **Every inextensible curve is one over `ℝ`**, up to a monotone change of parameter: an end which is on the curve
is prolonged by a constant. Without « no end point » and « no time loop », beside `Inextensible.reparam`. -/
theorem Inextensible.exists_univ (hc : C.Inextensible ⊤ I c) :
    ∃ ρ : ℝ → ℝ, Monotone ρ ∧ (∀ s, ρ s ∈ I) ∧ (∀ t ∈ I, ∃ s, ρ s = t) ∧ C.Inextensible ⊤ univ (c ∘ ρ) := by
  classical
  -- `σ` is the retraction on `I` of `I` with a half-line added at each end which is in `I`
  have hI := hc.1.ordConnected
  let lo : ℝ → ℝ := fun t => if h : ∃ a, IsLeast I a then max h.choose t else t
  let hi : ℝ → ℝ := fun t => if h : ∃ b, IsGreatest I b then min h.choose t else t
  have hlo1 : Monotone lo ∧ Continuous lo := by
    by_cases h : ∃ a, IsLeast I a
    · have : lo = fun t => max h.choose t := funext fun t => dif_pos h
      rw [this]; exact ⟨fun s t hst => max_le_max_left _ hst, by fun_prop⟩
    · have : lo = fun t => t := funext fun t => dif_neg h
      rw [this]; exact ⟨fun s t hst => hst, by fun_prop⟩
  have hhi1 : Monotone hi ∧ Continuous hi := by
    by_cases h : ∃ b, IsGreatest I b
    · have : hi = fun t => min h.choose t := funext fun t => dif_pos h
      rw [this]; exact ⟨fun s t hst => min_le_min_left _ hst, by fun_prop⟩
    · have : hi = fun t => t := funext fun t => dif_neg h
      rw [this]; exact ⟨fun s t hst => hst, by fun_prop⟩
  have hlo2 : ∀ t ∈ I, lo t = t := fun t ht => by
    by_cases h : ∃ a, IsLeast I a
    · simp only [lo, dif_pos h]; exact max_eq_right (h.choose_spec.2 ht)
    · simp only [lo, dif_neg h]
  have hhi2 : ∀ t ∈ I, hi t = t := fun t ht => by
    by_cases h : ∃ b, IsGreatest I b
    · simp only [hi, dif_pos h]; exact min_eq_right (h.choose_spec.2 ht)
    · simp only [hi, dif_neg h]
  set σ : ℝ → ℝ := lo ∘ hi with hσ
  have hσm : Monotone σ := hlo1.1.comp hhi1.1
  have hσc : Continuous σ := hlo1.2.comp hhi1.2
  have hσi : ∀ t ∈ I, σ t = t := fun t ht => by rw [hσ, Function.comp, hhi2 t ht, hlo2 t ht]
  set J : Set ℝ := σ ⁻¹' I with hJ
  have hIJ : I ⊆ J := fun t ht => by show σ t ∈ I; rwa [hσi t ht]
  have hJc : J.OrdConnected := ⟨fun x hx y hy z hz => hI.out hx hy ⟨hσm hz.1, hσm hz.2⟩⟩
  have hJmin : ∀ t ∈ J, ∃ s ∈ J, s < t := fun t ht => by
    by_cases h : ∃ a, IsLeast I a
    · refine ⟨min t h.choose - 1, ?_, by have := min_le_left t h.choose; linarith⟩
      have h1 : min t h.choose - 1 ≤ h.choose := by have := min_le_right t h.choose; linarith
      have h2 : hi (min t h.choose - 1) ≤ h.choose := (hhi1.1 h1).trans (hhi2 _ h.choose_spec.1).le
      show lo (hi (min t h.choose - 1)) ∈ I
      simp only [lo, dif_pos h, max_eq_left h2]
      exact h.choose_spec.1
    · by_contra hne
      push Not at hne
      exact h ⟨σ t, ht, fun s hs => by
        have := hσm (hne s (hIJ hs)); rwa [hσi s hs] at this⟩
  have hJmax : ∀ t ∈ J, ∃ s ∈ J, t < s := fun t ht => by
    by_cases h : ∃ b, IsGreatest I b
    · refine ⟨max t h.choose + 1, ?_, by have := le_max_left t h.choose; linarith⟩
      have h1 : h.choose ≤ max t h.choose + 1 := by have := le_max_right t h.choose; linarith
      show lo (hi (max t h.choose + 1)) ∈ I
      simp only [hi, dif_pos h, min_eq_left h1]
      rw [hlo2 _ h.choose_spec.1]; exact h.choose_spec.1
    · by_contra hne
      push Not at hne
      exact h ⟨σ t, ht, fun s hs => by
        have := hσm (hne s (hIJ hs)); rwa [hσi s hs] at this⟩
  have hd := hc.comp_retraction hσm hσc hJc hIJ (fun t ht => ht) hσi
  obtain ⟨ψ, hψ, hψc, hψr⟩ := exists_strictMono_range (hc.1.nonempty.mono hIJ) hJc hJmin hJmax
  have hψJ : ∀ s, ψ s ∈ J := fun s => hψr ▸ mem_range_self s
  refine ⟨σ ∘ ψ, hσm.comp hψ.monotone, hψJ, fun t ht => ?_, ?_⟩
  · obtain ⟨s, hs⟩ : t ∈ range ψ := hψr ▸ hIJ ht
    exact ⟨s, by rw [Function.comp, hs, hσi t ht]⟩
  · refine ⟨hd.1.comp ⟨0, trivial⟩ ordConnected_univ (hψ.strictMonoOn _) hψc.continuousOn fun s _ => hψJ s,
      fun h => hd.2 ?_⟩
    -- the inverse of `ψ` on `J`
    set θ : ℝ → ℝ := Function.invFun ψ with hθ
    have hθl : ∀ s, θ (ψ s) = s := Function.leftInverse_invFun hψ.injective
    have hθr : ∀ t ∈ J, ψ (θ t) = t := fun t ht => by
      obtain ⟨s, rfl⟩ : t ∈ range ψ := hψr ▸ ht
      rw [hθl]
    exact h.of_comp (ψ := θ) (fun s hs t ht hst => by
      by_contra hle
      have := hψ.monotone (not_lt.1 hle)
      rw [hθr s hs, hθr t ht] at this
      exact absurd hst (not_lt.2 this)) (fun _ _ => trivial) (fun s _ => ⟨ψ s, hψJ s, hθl s⟩)
      fun t ht => by simp only [Function.comp, hθr t ht]

theorem dual_isCauchyTimeFunction (hT : C.IsCauchyTimeFunction T) : C.dual.IsCauchyTimeFunction fun x => -T x := by
  refine ⟨dual_isTimeFunction.2 hT.1, fun c hc => ?_⟩
  have hc' : C.Inextensible ⊤ univ fun t => c (-t) := by simpa using hc.dual_reverse
  obtain ⟨h1, h2⟩ := hT.2 _ hc'
  constructor
  · have := tendsto_neg_atTop_atBot.comp (h2.comp tendsto_neg_atBot_atTop)
    exact this.congr fun t => by simp
  · have := tendsto_neg_atBot_atTop.comp (h1.comp tendsto_neg_atTop_atBot)
    exact this.congr fun t => by simp

/-- **A Cauchy time function is not bounded below along a past-inextensible curve**, over any interval. The curve is
prolonged at its other end, because « Cauchy » is about curves with two inextensible ends. -/
theorem IsCauchyTimeFunction.not_forall_le_apply [T1Space M] [SecondCountableTopology M] (hT : C.IsCauchyTimeFunction T)
    (hc : C.PastInextensible ⊤ I c) (m : ℝ) : ¬ ∀ t ∈ I, m ≤ T (c t) := by
  intro hq
  obtain ⟨J, γ, hγ, -, φ, hφ, hφm, hφo, hφe, hφi⟩ := exists_futureInextensible_of_t1_secondCountable hc.1
  have hin : C.Inextensible ⊤ J γ := inextensible_iff.2 ⟨⟨hγ.1, fun h => hc.2 ?_⟩, hγ⟩
  · have hmono : ∀ {x y : M}, C.le ⊤ x y → T x ≤ T y := fun h => (timelikeLine_le.1 (hT.1.map_le ⊤ ⊤ rfl h)).1
    obtain ⟨ρ, -, hρ, -, hρi⟩ := hin.exists_univ
    obtain ⟨s, hs⟩ := ((hT.2 _ hρi).1.eventually (eventually_lt_atBot m)).exists
    obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
    have hall : ∀ u ∈ J, m ≤ T (γ u) := fun u hu => by
      rcases le_total u (φ t₀) with h | h
      · obtain ⟨t, ht, rfl⟩ := hφi t₀ ht₀ u hu h
        rw [hφe t ht]; exact hq t ht
      · exact (hφe t₀ ht₀ ▸ hq t₀ ht₀).trans (hmono (hγ.1.le_of_le (hφm ht₀) hu h))
    exact absurd (hall _ (hρ s)) (not_le.2 hs)
  · refine PastExtensible.of_dual_reverse (FutureExtensible.of_subArc (C := C.dual) (J := -J) (γ := fun t => γ (-t))
      (φ := fun t => -φ (-t)) hc.1.nonempty.neg ?_ ?_ ?_ ?_ ?_)
    · intro s hs t ht hst
      exact neg_lt_neg (hφ ht hs (neg_lt_neg hst))
    · intro t ht; simpa using hφm ht
    · refine ⟨?_⟩
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ z hz
      obtain ⟨w, hw, hwz⟩ := hφo.out ⟨_, ht, rfl⟩ ⟨_, hs, rfl⟩ (show -z ∈ Icc (φ (-t)) (φ (-s)) from
        ⟨by have := hz.2; simp only at this; linarith, by have := hz.1; simp only at this; linarith⟩)
      exact ⟨-w, by simpa using hw, by simp [hwz]⟩
    · intro t ht; simpa using hφe (-t) ht
    · exact FutureExtensible.of_dual_reverse (C := C.dual) (by simpa using h)

/-- **With a Cauchy time function, no past-inextensible curve is bounded below.** The time function is not asked to be
strict. -/
theorem IsCauchyTimeFunction.not_forall_le [T1Space M] [SecondCountableTopology M] (hT : C.IsCauchyTimeFunction T)
    (hc : C.PastInextensible ⊤ I c) (q : M) : ¬ ∀ t ∈ I, C.le ⊤ q (c t) := fun hq =>
  hT.not_forall_le_apply hc (T q) fun t ht => (timelikeLine_le.1 (hT.1.map_le ⊤ ⊤ rfl (hq t ht))).1

/-- **A curve on `]a, b]` which is extensible at its beginning, and has a limit there, is completed by its limit.** -/
theorem PastExtensible.eventually_le [T2Space M] {a b : ℝ} {p : M} (hab : a < b) (h : C.PastExtensible ⊤ (Ioc a b) c)
    (hlim : Tendsto c (𝓝[>] a) (𝓝 p)) (N : Opens M) (hN : p ∈ N) : ∀ᶠ t in 𝓝[>] a, C.le N p (c t) := by
  obtain ⟨I', c', hc', ⟨φ, hφ, hm, -, he, hend⟩, t', ht', hnew⟩ := h
  have hlt : ∀ t ∈ Ioc a b, t' < φ t := fun t ht => by
    by_contra hle
    obtain ⟨s, hs, hse⟩ := hend t ht t' ht' (not_lt.1 hle)
    exact hnew s hs (hse ▸ he s hs)
  -- the parameters tend to their infimum `m`, where the longer curve is at `p`
  set m := sInf (φ '' Ioc a b) with hmdef
  have hne : (φ '' Ioc a b).Nonempty := ⟨_, b, ⟨hab, le_rfl⟩, rfl⟩
  have hbd : BddBelow (φ '' Ioc a b) := ⟨t', by rintro _ ⟨t, ht, rfl⟩; exact (hlt t ht).le⟩
  have h1 : t' ≤ m := le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact (hlt t ht).le)
  have h2 : ∀ t ∈ Ioc a b, m < φ t := fun t ht => by
    obtain ⟨s, hs1, hs2⟩ := exists_between ht.1
    exact (csInf_le hbd ⟨s, ⟨hs1, hs2.le.trans ht.2⟩, rfl⟩).trans_lt (hφ ⟨hs1, hs2.le.trans ht.2⟩ ht hs2)
  have hφl : Tendsto φ (𝓝[>] a) (𝓝[>] m) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hab] with t ht using hx.trans (h2 t ⟨ht.1, ht.2.le⟩)
    · obtain ⟨_, ⟨s, hs, rfl⟩, hsx⟩ := exists_lt_of_csInf_lt hne hx
      filter_upwards [Ioo_mem_nhdsGT hs.1] with t ht
      exact (hφ ⟨ht.1, ht.2.le.trans hs.2⟩ hs ht.2).trans hsx
    · filter_upwards [Ioo_mem_nhdsGT hab] with t ht using h2 t ⟨ht.1, ht.2.le⟩
  have hbI : b ∈ Ioc a b := ⟨hab, le_rfl⟩
  have hmI : m ∈ I' := hc'.ordConnected.out ht' (hm hbI) ⟨h1, (h2 b hbI).le⟩
  have hcur := hc'.curve m hmI (φ b) (hm hbI)
  have hcont := CurveOn.continuousOn C.isRelFamily_le hcur m ⟨le_rfl, (h2 b hbI).le⟩
  have hev : ∀ᶠ t in 𝓝[>] a, φ t ∈ Icc m (φ b) := by
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact ⟨(h2 t ⟨ht.1, ht.2.le⟩).le, (hφ ⟨ht.1, ht.2.le⟩ hbI ht.2).le⟩
  have hp : c' m = p := by
    refine tendsto_nhds_unique ((hcont.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hφl.mono_right nhdsWithin_le_nhds, hev⟩)).congr' ?_) hlim
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht using he t ⟨ht.1, ht.2.le⟩
  obtain ⟨l, u, hl, hu, hrel⟩ := hcur.rel m ⟨le_rfl, (h2 b hbI).le⟩ N le_top (hp ▸ hN)
  filter_upwards [Ioo_mem_nhdsGT hab, hev, hφl (Ioo_mem_nhdsGT hu)] with t ht h3 h4
  have h5 := hrel m ⟨le_rfl, (h2 b hbI).le⟩ (φ t) h3 hl h4.1 h4.2
  rwa [hp, he t ⟨ht.1, ht.2.le⟩] at h5

/-- **If there is a Cauchy time function, limits attach**: a curve which converges at its beginning has a bounded time there, so it
is extensible. The condition of the theorem of Geroch for complete spacetimes is necessary. -/
theorem IsCauchyTimeFunction.limitsAttach [T2Space M] [SecondCountableTopology M] (hT : C.IsCauchyTimeFunction T) :
    C.LimitsAttach := by
  have key : ∀ {C : Causality M} {T : M → ℝ}, C.IsCauchyTimeFunction T → ∀ p, C.AttachesPast p := by
    intro C T hT p c a b hab hc hlim
    refine PastExtensible.eventually_le hab ?_ hlim
    by_contra hne
    refine hT.not_forall_le_apply ⟨hc, hne⟩ (T p) fun t ht => ?_
    refine _root_.le_of_tendsto (hT.1.continuous.continuousAt.tendsto.comp hlim) ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact (timelikeLine_le.1 (hT.1.map_le ⊤ ⊤ rfl (hc.le_of_le ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2.le))).1
  exact fun p => ⟨key hT p, key (dual_isCauchyTimeFunction hT) p⟩

/-- **A Cauchy time function gives completeness**, if causal relations are given by curves. The time function need not be
strict; nothing else is asked of the causality: `≤` need not be closed, and there may be end points. -/
theorem IsCauchyTimeFunction.complete [T1Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    (hT : C.IsCauchyTimeFunction T) : C.Complete :=
  ⟨pastComplete_of_forall_pastInextensible hC fun _ _ hc q => hT.not_forall_le hc q,
    dual_pastComplete.1 (pastComplete_of_forall_pastInextensible (dual_causallyArcConnectedOn.2 hC) fun _ _ hc q =>
      (dual_isCauchyTimeFunction hT).not_forall_le hc q)⟩

/-- **Every level of a strict Cauchy time function is a Cauchy surface**, in every causality. Beside
`IsCauchyTimeFunction.isCauchySurface_level`: no causal arcs, no strong causality, no condition on end points. -/
theorem IsCauchyTimeFunction.isCauchySurface_level_of_strict (hT : C.IsCauchyTimeFunction T)
    (hstrict : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (s : ℝ) : C.IsCauchySurface (T ⁻¹' {s}) := by
  intro I c hc
  obtain ⟨ρ, -, hρ, -, hρi⟩ := hc.exists_univ
  obtain ⟨h1, h2⟩ := hT.2 _ hρi
  obtain ⟨a, ha⟩ := (h1.eventually (eventually_le_atBot s)).exists
  obtain ⟨b, hb⟩ := (h2.eventually (eventually_ge_atTop s)).exists
  obtain ⟨t, ht⟩ := intermediate_value_univ a b (hT.1.continuous.comp hρi.1.continuous) ⟨ha, hb⟩
  refine ⟨c (ρ t), ⟨⟨ρ t, hρ t, rfl⟩, ht⟩, ?_⟩
  rintro _ ⟨⟨u, hu, rfl⟩, hus⟩
  by_contra hne
  have e : T (c u) = T (c (ρ t)) := (show T (c u) = s from hus).trans ht.symm
  rcases le_total u (ρ t) with h | h
  · exact absurd e (hstrict _ _ (hc.1.le_of_le hu (hρ t) h) hne).ne
  · exact absurd e (hstrict _ _ (hc.1.le_of_le (hρ t) hu h) (Ne.symm hne)).ne'

end Causal.Causality
