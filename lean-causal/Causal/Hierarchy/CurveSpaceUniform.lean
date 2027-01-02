import Causal.Hierarchy.CurveSpace

/-!
# The causal segments with a clock as parameter: uniform convergence

Lecture notes `lectures/ett`, Chapter 4, target T-abs-curve-space, item 2. Layer 1: no metric and no model. **No label is marked**: there is no
paper label.

A *strict clock* is a continuous `T : M → ℝ` with `T x < T y` if `x ≤ y`, `x ≠ y` (`IsStrictClock`). A causal segment from `p` to `q` has one and only
one parameter `c : [0,1] → M` with `T (c s) = T p + s (T q - T p)` (`IsClockCurve`, `IsCausalSegment.exists_isClockCurve`, `IsClockCurve.eqOn`).

## What is proved

* `tendsto_segments_iff_tendstoUniformlyOn`: the segments `Γ_i` and their end points converge to `G` and its end points if and only if the curves,
  with the clock as parameter, converge uniformly on `[0,1]`. So the topology of the space of the causal segments is the one of uniform convergence.
* `exists_subseq_tendstoUniformlyOn`: under the hypotheses of item 1, along one subsequence the segments converge, and the curves converge uniformly.
* `exists_isStrictClock`: under these hypotheses there is a strict clock.

## Hypothesis checklist

| the notes | here |
|---|---|
| the hypotheses of item 1 | ✓ carried in `exists_subseq_tendstoUniformlyOn`; the equivalence uses only Hausdorff, locally compact and the clock |
| `T` the clock given by the theorem of Levin | ⚠ weakened: any strict clock |
| uniformly for a distance of `M` | ⚠ weakened: for every uniform structure which gives the topology of `M`, in particular for every distance |

## SCOPE (disclosed)

* The curves are maps `ℝ → M`, and only their values on `[0,1]` are considered.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter Uniformity

universe u

namespace Causal.Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {p q : M}

variable (C) in
/-- **A strict clock**: a continuous function `T` with `T x < T y` if `x ≤ y` and `x ≠ y`. `C.HasTimeFunction` says that there is one. -/
structure IsStrictClock (T : M → ℝ) : Prop where
  continuous : Continuous T
  lt : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y

theorem hasTimeFunction_iff : C.HasTimeFunction ↔ ∃ T, C.IsStrictClock T :=
  exists_congr fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- With `≤` closed and without time loop, a locally compact spacetime has a strict clock. -/
theorem exists_isStrictClock [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] (hc : C.IsCausal)
    (hcl : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) : ∃ T, C.IsStrictClock T :=
  hasTimeFunction_iff.1 (stablyCausal_of_isClosed_le hcl hc).hasTimeFunction

variable (C) in
/-- **The causal segment `Γ` from `p` to `q`, with the clock `T` as its parameter**: a causal curve `c` over `[0,1]` from `p` to `q`, with image
`Γ`, such that `T (c s) = T p + s (T q - T p)`. -/
structure IsClockCurve (T : M → ℝ) (p q : M) (Γ : Set M) (c : ℝ → M) : Prop where
  curve : C.CausalCurveOn ⊤ c 0 1
  left : c 0 = p
  right : c 1 = q
  image : c '' Icc 0 1 = Γ
  clock : ∀ s ∈ Icc (0 : ℝ) 1, T (c s) = T p + s * (T q - T p)

section

variable {T : M → ℝ} {Γ : Set M} {c c' : ℝ → M}

theorem IsClockCurve.isCausalSegment (h : C.IsClockCurve T p q Γ c) : C.IsCausalSegment p q Γ := ⟨c, h.curve, h.left, h.right, h.image⟩

theorem IsClockCurve.mem (h : C.IsClockCurve T p q Γ c) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : c s ∈ Γ := h.image ▸ mem_image_of_mem c hs

/-- The parameter given by the clock is unique. -/
theorem IsClockCurve.eqOn (hT : C.IsStrictClock T) (h : C.IsClockCurve T p q Γ c) (h' : C.IsClockCurve T p q Γ c') : EqOn c c' (Icc 0 1) :=
  fun s hs => injOn_of_strict hT.lt h.isCausalSegment.order.2.1 (h.mem hs) (h'.mem hs) ((h.clock s hs).trans (h'.clock s hs).symm)

/-- **Every causal segment has the clock as a parameter.** No other hypothesis on `C` is asked. -/
theorem IsCausalSegment.exists_isClockCurve [T2Space M] (hT : C.IsStrictClock T) (hΓ : C.IsCausalSegment p q Γ) :
    ∃ c, C.IsClockCurve T p q Γ c := by
  obtain ⟨hco, ho, hp, hq, hb⟩ := hΓ.order
  have hi := injOn_of_strict hT.lt ho
  obtain ⟨c, hcc, h0, h1, him, hTc⟩ := exists_param hT.continuous hΓ.isCompact hi hp hq (le_of_strict hT.lt (hb q hq).1)
    (image_clock_eq_Icc hT.continuous hT.lt hco hp hq hb)
  have hcΓ : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Γ := fun s hs => him ▸ mem_image_of_mem c hs
  have hpq : T p ≤ T q := le_of_strict hT.lt (hb q hq).1
  refine ⟨c, ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩, h0, h1, him, hTc⟩
  obtain ⟨d, hd, -, -, hdΓ⟩ := hΓ
  have hdm : ∀ τ ∈ Icc (0 : ℝ) 1, d τ ∈ Γ := fun τ hτ => hdΓ ▸ mem_image_of_mem d hτ
  obtain ⟨O, hO, hOV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hcc t ht (N.isOpen.mem_nhds htN))
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
  refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
  have hN : ∀ r ∈ Icc s s', c r ∈ N := fun r hr => hOV ⟨hlu ⟨h1.trans_le hr.1, hr.2.trans_lt h3⟩, hs.1.trans hr.1, hr.2.trans hs'.2⟩
  have hle : T (c s) ≤ T (c s') := by rw [hTc s hs, hTc s' hs']; nlinarith
  by_cases e : c s = c s'
  · rw [← e]; exact C.le_refl (hN s ⟨le_rfl, h2.le⟩)
  obtain ⟨τ, hτ, hτs⟩ : c s ∈ d '' Icc 0 1 := hdΓ ▸ hcΓ s hs
  obtain ⟨τ', hτ', hτs'⟩ : c s' ∈ d '' Icc 0 1 := hdΓ ▸ hcΓ s' hs'
  have hdT : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → T (d a) ≤ T (d b) := fun a ha b hb hab =>
    le_of_strict hT.lt (hd.le_of_le ha.1 hab hb.2)
  have hττ : τ ≤ τ' := by
    by_contra hn
    refine e (hi (hcΓ s hs) (hcΓ s' hs') (le_antisymm hle ?_))
    rw [← hτs, ← hτs']
    exact hdT _ hτ' _ hτ (not_le.1 hn).le
  have hsub : ∀ r ∈ Icc τ τ', d r ∈ N := fun r hr => by
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hr.1, hr.2.trans hτ'.2⟩
    obtain ⟨v, hv, hvr⟩ : d r ∈ c '' Icc 0 1 := him ▸ hdm r hr'
    have g1 : T (c s) ≤ T (d r) := hτs ▸ hdT _ hτ _ hr' hr.1
    have g2 : T (d r) ≤ T (c s') := hτs' ▸ hdT _ hr' _ hτ' hr.2
    have g3 : T (c s) < T (c s') := lt_of_le_of_ne hle fun h => e (hi (hcΓ s hs) (hcΓ s' hs') h)
    rw [← hvr, hTc v hv, hTc s hs] at g1
    rw [← hvr, hTc v hv, hTc s' hs'] at g2
    rw [hTc s hs, hTc s' hs'] at g3
    have g4 : 0 < T q - T p := by nlinarith
    rw [← hvr]
    exact hN v ⟨le_of_mul_le_mul_right (by linarith) g4, le_of_mul_le_mul_right (by linarith) g4⟩
  have hdN : C.CausalCurveOn N d τ τ' := CurveOn.restrict hd hτ.1 hτ'.2 le_top hsub
  have hle' := hdN.le_of_le le_rfl hττ le_rfl
  rwa [hτs, hτs'] at hle'

end

/-! ## 2. Uniform convergence -/

section Uniform

variable {X : Type u} [UniformSpace X] {C : Causality X} {T : X → ℝ} {p q : X}

/-- **2, the topology.** `X` is a locally compact Hausdorff space and `T` a strict clock. The causal segments `Γ_i`, with the clock as parameter, and
their end points converge to those of `G` if and only if the curves converge uniformly. This holds for every uniform structure which gives the
topology of `X`, in particular for every distance. -/
theorem tendsto_segments_iff_tendstoUniformlyOn [T2Space X] [LocallyCompactSpace X] (hT : C.IsStrictClock T) {ι : Type*} {l : Filter ι}
    {a b : ι → X} {Γ : ι → NonemptyCompacts X} {c : ι → ℝ → X} {G : NonemptyCompacts X} {g : ℝ → X}
    (hc : ∀ i, C.IsClockCurve T (a i) (b i) (Γ i) (c i)) (hg : C.IsClockCurve T p q G g) :
    (Tendsto a l (𝓝 p) ∧ Tendsto b l (𝓝 q) ∧ Tendsto Γ l (𝓝 G)) ↔ TendstoUniformlyOn c g l (Icc 0 1) := by
  have hgc : ContinuousOn g (Icc 0 1) := hg.curve.continuousOn C.isRelFamily_le
  constructor
  · rintro ⟨ha, hb, hΓ⟩
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc, tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro s hs
    have hfst : Tendsto (Prod.fst : ι × ℝ → ι) (l ×ˢ 𝓝[Icc 0 1] s) l := tendsto_fst
    have hsnd : Tendsto (Prod.snd : ι × ℝ → ℝ) (l ×ˢ 𝓝[Icc 0 1] s) (𝓝[Icc 0 1] s) := tendsto_snd
    have hev : ∀ᶠ y : ι × ℝ in l ×ˢ 𝓝[Icc 0 1] s, y.2 ∈ Icc (0 : ℝ) 1 := hsnd.eventually self_mem_nhdsWithin
    have h1 : Tendsto (fun y : ι × ℝ => c y.1 y.2) (l ×ˢ 𝓝[Icc 0 1] s) (𝓝 (g s)) := by
      refine tendsto_of_mem_of_tendsto (hΓ.comp hfst) (hev.mono fun y hy => (hc y.1).mem hy) hT.continuous
        (injOn_of_strict hT.lt hg.isCausalSegment.order.2.1) (hg.mem hs) ?_
      rw [hg.clock s hs]
      have hTa := (hT.continuous.tendsto p).comp (ha.comp hfst)
      have hTb := (hT.continuous.tendsto q).comp (hb.comp hfst)
      have hs' : Tendsto (Prod.snd : ι × ℝ → ℝ) (l ×ˢ 𝓝[Icc 0 1] s) (𝓝 s) := hsnd.mono_right nhdsWithin_le_nhds
      exact (hTa.add (hs'.mul (hTb.sub hTa))).congr' (hev.mono fun y hy => ((hc y.1).clock y.2 hy).symm)
    have h2 : Tendsto (fun y : ι × ℝ => g y.2) (l ×ˢ 𝓝[Icc 0 1] s) (𝓝 (g s)) := (hgc s hs).tendsto.comp hsnd
    exact (h2.prodMk_nhds h1).mono_right (nhds_le_uniformity (g s))
  · intro h
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    refine ⟨?_, ?_, ?_⟩
    · have := h.tendsto_at h0
      rw [hg.left] at this
      exact this.congr fun i => (hc i).left
    · have := h.tendsto_at h1
      rw [hg.right] at this
      exact this.congr fun i => (hc i).right
    · letI : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
      rw [NonemptyCompacts.isEmbedding_coe.isInducing.tendsto_nhds_iff]
      refine tendsto_nhds_generateFrom_iff.2 ?_
      rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩) hGU
      · obtain ⟨V, hV, -, hVU⟩ := lebesgue_number_of_compact_open G.isCompact hU hGU
        filter_upwards [h V hV] with i hi x hx
        obtain ⟨s, hs, rfl⟩ : x ∈ c i '' Icc 0 1 := (hc i).image ▸ hx
        exact hVU (g s) (hg.mem hs) (hi s hs)
      · obtain ⟨x, hxG, hxU⟩ := hGU
        obtain ⟨s, hs, rfl⟩ : x ∈ g '' Icc 0 1 := hg.image ▸ hxG
        filter_upwards [(h.tendsto_at hs).eventually (hU.mem_nhds hxU)] with i hi using ⟨c i s, (hc i).mem hs, hi⟩

/-- **2. Uniform convergence along a subsequence.** Under the hypotheses of `exists_subseq_tendsto_causalSegment`, let `T` be a strict clock, and let
the causal segments `Γ_n`, from `p_n` to `q_n`, have the clock as parameter. Then along one subsequence the sets `Γ_n` converge to a causal
segment `G` from `p` to `q`, and the curves converge uniformly to the curve of `G` with the clock as parameter. -/
theorem exists_subseq_tendstoUniformlyOn [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (hC : C.forget.CausallyArcConnected) (hc : C.IsCausal) (hcl : IsClosed {z : X × X | C.le ⊤ z.1 z.2})
    (hT : C.IsStrictClock T) {K : Set X} (hK : IsCompact K) {a b : ℕ → X}
    (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q)) {Γ : ℕ → NonemptyCompacts X} {c : ℕ → ℝ → X}
    (hΓ : ∀ n, C.IsClockCurve T (a n) (b n) (Γ n) (c n)) (hΓK : ∀ n, (Γ n : Set X) ⊆ K) :
    ∃ (G : NonemptyCompacts X) (g : ℝ → X) (φ : ℕ → ℕ), C.IsClockCurve T p q G g ∧ StrictMono φ ∧
      Tendsto (Γ ∘ φ) atTop (𝓝 G) ∧ TendstoUniformlyOn (c ∘ φ) g atTop (Icc 0 1) := by
  obtain ⟨G, hG, φ, hφ, hlim⟩ := (exists_subseq_tendsto_causalSegment hC hc hcl hK ha hb (fun n => (hΓ n).isCausalSegment) hΓK).1
  obtain ⟨g, hg⟩ := IsCausalSegment.exists_isClockCurve hT hG
  exact ⟨G, g, φ, hg, hφ, hlim, (tendsto_segments_iff_tendstoUniformlyOn hT (fun n => hΓ (φ n)) hg).1
    ⟨ha.comp hφ.tendsto_atTop, hb.comp hφ.tendsto_atTop, hlim⟩⟩

end Uniform

end Causal.Causality
