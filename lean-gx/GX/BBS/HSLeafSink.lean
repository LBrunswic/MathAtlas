import GX.BBS.HSBTZSpiral
import GX.BBS.HSLeafEndsRegular
import GX.Lorentz.ThierryCrunch

/-!
# The ends of the isotropic half-leaves at a BTZ-like point

Research target `T-bbs-leaf-sink-btz` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 1): the
half-leaves that accumulate at a BTZ-like point, in `bbscor:Lclosed`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2046–2053). **No label is marked**: the corollary claims more
(SCOPE (a)). 0 `sorry`, standard axioms only.

> Besides, in the neighborhood of every BTZ-like singularity $x$, the leaves of each of these foliations spiral around
> $x$. (l.2029–2030)
>
> For every leaf $L$ of $\cF_{1}$ or  $\cF_{2}$, oriented by its time orientation, the $\alpha$-limit set
> (resp. $\omega$-limit set) of $L$ is either empty or a past (resp. future) BTZ-like singularity.
> (l.2048–2049)

## Main declarations

`A` is a singular HS-structure on `M`, `ε = ±1` the foliation, `x →⁺ y` is `A.IsoFutLeafRel ε x y`; the
future half-leaf of `p` is `{w | p →⁺ w}`, the past one `{w | w →⁺ p}`. `FutureEnd A ε p z` and
`PastEnd A ε p z` (`GX.BBS.HSLeafEndsRegular`): the future, resp. past, half-leaf of `p` converges to
`z`. `M` is Hausdorff.

* **(1) The sink property.** `sink_btzFuture`: if `x` has a link of type `.btzFuture`, then for every
  neighbourhood `V` of `x`, every regular de Sitter point `q` near `x` has a future half-leaf contained
  in `V` and convergent to a point of `V` outside `A.regDeSitter`. This point is `x`:
  `futureEnd_near_btzFuture`. For `.btzPast` and the past half-leaves: `sink_btzPast`,
  `pastEnd_near_btzPast`.
* **(2) The general part**, for an arbitrary point `x`, the property being a hypothesis written out:
  `futureEnd_of_sink` (a future half-leaf with `x` in its closure converges to `x`),
  `notMem_closure_past_of_sink` (`x` is not in the closure of a past half-leaf); for the property of the
  past half-leaves, `pastEnd_of_sink` and `notMem_closure_future_of_sink`. That `x ∉ A.regDeSitter`
  follows from the property (`notMem_regDeSitter_of_sink`).
* **(3) At a BTZ-like point.** `futureEnd_of_mem_closure_btzFuture`, `notMem_closure_past_btzFuture`;
  `pastEnd_of_mem_closure_btzPast`, `notMem_closure_future_btzPast`. With the limit sets of
  `GX.BBS.HSLeafEndsRegular`: `limitSet_eq_btzFuture`, `limitSet_eq_btzPast`. Such half-leaves exist:
  `exists_futureEnd_btzFuture`, `exists_pastEnd_btzPast`.
* **Tools.** `futureEnd_of_rel`: if `p →⁺ q` and the future half-leaf of `q` converges to
  `z ∉ A.regDeSitter`, so does that of `p`. `IsLeafRay`: a ray read by the charts on the `ε`-leaves, with
  no condition on its parameter; `IsLeafRay.map` (transport by an HS-isomorphism),
  `IsLeafRay.futureEnd` (a future leaf ray that converges outside `A.regDeSitter` is the whole future
  half-leaf of its origin). `exists_isLeafRay_susp`, `exists_isLeafRay_near`: the ray to `p̄` in `𝔢(L)`,
  and in `M` through a link.
* **Instances.** `leafSink_instance_btzFuture`, `leafSink_instance_btzPast`: a circle of each type at
  `isoBasePt`, every developing data (there is one), both `ε`, both singular points `p̄` and `−p̄` of the
  suspension: (1), (3), and a half-leaf that converges there.

## Hypothesis checklist

| roadmap (T-bbs-leaf-sink-btz) | here |
|---|---|
| `A : SingularHSStructure M`, `M` Hausdorff | ✓ carried; `[T1Space M]` in `notMem_closure_past_of_sink` and `notMem_closure_future_of_sink` |
| « `x` with a link of type `.btzFuture` » | ✓ `A.IsApexLink x C`, `C.HasType .btzFuture` |
| `ε² = 1`, every `V ∈ 𝓝 x`, `∀ᶠ q in 𝓝 x` | ✓ |
| `∃ z ∈ V`, `z ∉ A.regDeSitter` | ✓, and stronger: `z = x` |
| (2) « for any `x ∉ A.regDeSitter` » | ⚠ weakened: not a hypothesis, it follows from the property |
| « for `.btzPast` the same », « the dual for the past » | ✓ |
| the suspensions of `btzSpiral_instance_btzFuture`, `_btzPast`, both `ε`, at `p̄` and `−p̄` | ✓ circles of these types at `isoBasePt`, obtained as in those theorems (`exists_hasType_btzFuture`, `exists_hasType_btzPast`) |
| no closed causal curve in `T` (l.2044); positive, causal, compact (l.1862) | ⚠ weakened: not used |

## SCOPE (disclosed)

* **(a) Not the corollary.** The hypothesis of (3) is that `x` is in the closure of the half-leaf. Some
  half-leaf accumulates at every BTZ-like point (`exists_futureEnd_btzFuture`, `exists_pastEnd_btzPast`),
  but it is not proved that a half-leaf with a non-empty limit set accumulates at a BTZ-like point, nor
  that one with an empty limit set accumulates at a photon (both are in `GX.BBS.HSLeafEndsNoTachyon`, for a
  region whose singular points are BTZ-like). The light-like points and the extreme
  BTZ-like points (l.2051–2052), and the space-like points of degree `2`, through which the paper
  continues the leaves (l.2027–2028) while `A.IsoFutLeafRel` stops, are not treated.
* **(b) Links.** « BTZ-like » is the type of a link at `p̄` (`GX.SingularHSStructure.IsApexLink`,
  `GX.LinkType`). The point `−p̄` of a suspension is covered by its own link, `C.antipode`, of the same
  type.
* **(c) Half-leaves and limit sets.** The statements are about the two half-leaves of a point `p`, not
  about a parametrisation of the leaf by `ℝ`. `limitSet` is taken in `M` along the order of the
  half-leaf; l.2042–2043 use sequences and points of `T`.
* **(d) The spiral** (l.2029–2030) is not restated: that the leaf turns infinitely often around `x` is
  `GX.GammaLinkCircle.DevData.IsGaugeBand.spiral_btzFuture`, `…spiral_btzPast`, in `𝔢(L)` at `p̄`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSBTZSpiral`, `GX.BBS.HSLeafEndsRegular` and `GX.Lorentz.ThierryCrunch` (for `dsLe_neg_iff`);
lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular

namespace GX

namespace LeafSink

/-! ## 1. The forward half-leaf, and a convergent half-leaf started earlier -/

section Extend

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {p q x z : M}

/-- The future `ε`-half-leaf of `q` is right-open: from each of its points a standard arc of positive
length stays in it. -/
theorem rightOpen_future (hε : ε ^ 2 = 1) (q : M) :
    RightOpen A ε {w | A.IsoFutLeafRel ε q w} := by
  intro u hu
  obtain ⟨e, he, hue, hd⟩ := (SingularHSStructure.isoLeafRel_regDeSitter hε
    (show A.IsoFutLeafRel ε q u from hu).isoLeafRel).2
  have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve ε (e u) s ∈ e.target :=
    (continuous_isoCurve hε hd).continuousAt.eventually
      (e.open_target.mem_nhds (by rw [isoCurve_zero]; exact e.map_source hue))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h0
  have hstd : A.IsoStdArc ε e (e u) (r / 2) := ⟨he, hd, by linarith, fun s hs => h (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])⟩
  have hu0 : e.symm (isoCurve ε (e u) 0) = u := by rw [isoCurve_zero, e.left_inv hue]
  refine ⟨e, e u, r / 2, by linarith, hstd, hu0, fun s hs => ?_⟩
  refine SingularHSStructure.isoFutLeafRel_trans (show A.IsoFutLeafRel ε q u from hu) ?_
  have := Relation.TransGen.single (hstd.isoFutArc hε ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1)
  rwa [hu0] at this

/-- **A convergent future half-leaf can be started earlier, by one arc**: if `p` is the origin of a
future `ε`-arc to `q` and the future half-leaf of `q` converges to `z ∉ A.regDeSitter`, that of `p`
converges to `z`. -/
theorem futureEnd_of_isoFutArc [T2Space M] (hε : ε ^ 2 = 1) (hz : z ∉ A.regDeSitter)
    (h : A.IsoFutArc ε p q) (hq : FutureEnd A ε q z) : FutureEnd A ε p z := by
  obtain ⟨e, σ, L, hstd, hp0, hL⟩ := h.exists_isoStdArc hε
  have hL0 := hstd.2.2.1
  have hcl : closure {w | A.IsoFutLeafRel ε q w} = insert z {w | A.IsoFutLeafRel ε q w} :=
    ConvergesTo.closure_eq hq
  have hcyc : ∀ w, A.IsoFutLeafRel ε q w → A.IsoFutLeafRel ε w q → w = q :=
    fun w h₁ h₂ => ConvergesTo.eq_of_cycle hq h₁ h₂
  obtain ⟨c, hc, hc0, hle, him, hlim⟩ := hq
  have hqq : A.IsoFutLeafRel ε q q := by
    have := (hle 0 le_rfl 0 le_rfl).2 le_rfl
    rwa [hc0] at this
  set γ : ℝ → M := fun s => e.symm (isoCurve ε σ s) with hγ
  have hγc : ContinuousOn γ (Icc 0 L) :=
    e.continuousOn_symm.comp (continuous_isoCurve hε hstd.2.1).continuousOn hstd.2.2.2
  have hγinj : InjOn γ (Icc 0 L) := fun s hs s' hs' h =>
    isoCurve_injective hε hstd.2.1 (e.symm.injOn (hstd.2.2.2 s hs) (hstd.2.2.2 s' hs') h)
  have hγrel : ∀ s ∈ Icc 0 L, ∀ s' ∈ Icc 0 L, s ≤ s' → A.IsoFutLeafRel ε (γ s) (γ s') :=
    fun s hs s' hs' hss => Relation.TransGen.single (hstd.isoFutArc hε hs hs' hss)
  have hγL : γ L = q := hL
  -- the future half-leaf of a point of the arc
  have hfwd : ∀ s ∈ Icc 0 L, ∀ w, A.IsoFutLeafRel ε (γ s) w →
      w ∈ γ '' Icc s L ∪ {w | A.IsoFutLeafRel ε q w} := by
    intro s hs w hw
    refine RightOpen.stable hε (K := γ '' Icc s L ∪ {w | A.IsoFutLeafRel ε q w}) ?_ ?_
      (Or.inl ⟨s, ⟨le_rfl, hs.2⟩, rfl⟩) hw
    · rintro u (⟨t, ht, rfl⟩ | hu)
      · rcases ht.2.lt_or_eq with htL | rfl
        · obtain ⟨k, hk, hka⟩ := exists_isoCurve_add hε hstd.2.1 t
          have key : ∀ r ∈ Icc 0 (k * (L - t)), t + r / k ∈ Icc t L ∧
              isoCurve ε (isoCurve ε σ t) r = isoCurve ε σ (t + r / k) := fun r hr => by
            refine ⟨⟨by linarith [div_nonneg hr.1 hk.le], ?_⟩, ?_⟩
            · have : r / k ≤ L - t := (div_le_iff₀ hk).2 (by linarith [hr.2])
              linarith
            · rw [hka, mul_div_cancel₀ _ hk.ne']
          have h0t : 0 ≤ t := hs.1.trans ht.1
          refine ⟨e, isoCurve ε σ t, k * (L - t), mul_pos hk (sub_pos.2 htL),
            ⟨hstd.1, isoCurve_mem_deSitter hε hstd.2.1 _, (mul_pos hk (sub_pos.2 htL)).le,
              fun r hr => ?_⟩, by rw [isoCurve_zero], fun r hr => Or.inl ?_⟩
          · rw [(key r hr).2]
            exact hstd.2.2.2 _ ⟨h0t.trans (key r hr).1.1, (key r hr).1.2⟩
          · rw [(key r hr).2]
            exact ⟨_, ⟨ht.1.trans (key r hr).1.1, (key r hr).1.2⟩, rfl⟩
        · obtain ⟨e', σ', L', h1, h2, h3, h4⟩ := rightOpen_future hε q _ hqq
          exact ⟨e', σ', L', h1, h2, h3.trans hγL.symm, fun r hr => Or.inr (h4 r hr)⟩
      · obtain ⟨e', σ', L', h1, h2, h3, h4⟩ := rightOpen_future hε q u hu
        exact ⟨e', σ', L', h1, h2, h3, fun r hr => Or.inr (h4 r hr)⟩
    · rintro u ⟨hu, hud⟩
      have hcomp : IsClosed (γ '' Icc s L) :=
        (isCompact_Icc.image_of_continuousOn
          (hγc.mono (Icc_subset_Icc_left hs.1))).isClosed
      rw [closure_union, hcomp.closure_eq, hcl] at hu
      rcases hu with hu | rfl | hu
      · exact Or.inl hu
      · exact absurd hud hz
      · exact Or.inr hu
  set c' : ℝ → M := fun t => if t ≤ L then γ t else c (t - L) with hc'
  have h1 : ∀ t, t ≤ L → c' t = γ t := fun t ht => if_pos ht
  have h2 : ∀ t, L ≤ t → c' t = c (t - L) := fun t ht => by
    rcases ht.lt_or_eq with h | rfl
    · exact if_neg (not_le.2 h)
    · rw [h1 _ le_rfl, sub_self, hγL, hc0]
  have hqc : ∀ t, 0 ≤ t → A.IsoFutLeafRel ε q (c t) := fun t ht => by
    have := (hle 0 le_rfl t ht).2 ht
    rwa [hc0] at this
  have hmono : ∀ s, 0 ≤ s → ∀ s', s ≤ s' → A.IsoFutLeafRel ε (c' s) (c' s') := by
    intro s hs s' hss
    rcases le_total s' L with h | h
    · rw [h1 s (hss.trans h), h1 s' h]
      exact hγrel s ⟨hs, hss.trans h⟩ s' ⟨hs.trans hss, h⟩ hss
    · rcases le_total s L with h' | h'
      · rw [h1 s h', h2 s' h]
        refine SingularHSStructure.isoFutLeafRel_trans
          (hγrel s ⟨hs, h'⟩ L ⟨hL0, le_rfl⟩ h') ?_
        rw [hγL]
        exact hqc _ (sub_nonneg.2 h)
      · rw [h2 s h', h2 s' h]
        exact (hle _ (sub_nonneg.2 h') _ (sub_nonneg.2 h)).2 (by linarith)
  refine ⟨c', ?_, (h1 0 hL0).trans hp0, fun s hs s' hs' => ⟨fun hr => ?_, hmono s hs s'⟩, ?_, ?_⟩
  · rw [← Icc_union_Ici_eq_Ici hL0]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · exact hγc.congr fun t ht => h1 t ht.2
    · refine ContinuousOn.congr (f := fun t => c (t - L)) ?_ fun t ht => h2 t ht
      exact hc.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht => mem_Ici.2 (sub_nonneg.2 (mem_Ici.1 ht))
  · -- `c' s →⁺ c' s'` with `s' < s` is impossible
    by_contra hlt
    rw [not_le] at hlt
    rcases le_or_gt L s' with h | h
    · rw [h2 s (h.trans hlt.le), h2 s' h] at hr
      have := (hle _ (sub_nonneg.2 (h.trans hlt.le)) _ (sub_nonneg.2 h)).1 hr
      linarith
    · have hs'I : s' ∈ Icc 0 L := ⟨hs', h.le⟩
      have hback : A.IsoFutLeafRel ε (γ s') q := hγL ▸ hγrel s' hs'I L ⟨hL0, le_rfl⟩ h.le
      have hne : γ s' ≠ q := fun he => h.ne (hγinj hs'I ⟨hL0, le_rfl⟩ (he.trans hγL.symm))
      rw [h1 s' h.le] at hr
      rcases le_total s L with hsL | hsL
      · rw [h1 s hsL] at hr
        rcases hfwd s ⟨hs, hsL⟩ _ hr with ⟨t, ht, he⟩ | hq'
        · have := hγinj ⟨hs.trans ht.1, ht.2⟩ hs'I he
          linarith [ht.1]
        · exact hne (hcyc _ hq' hback)
      · rw [h2 s hsL] at hr
        exact hne (hcyc _ (SingularHSStructure.isoFutLeafRel_trans
          (hqc _ (sub_nonneg.2 hsL)) hr) hback)
  · refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨t, ht, rfl⟩
      have := hmono 0 le_rfl t ht
      rwa [h1 0 hL0, show γ 0 = p from hp0] at this
    · rw [← hp0] at hw
      rcases hfwd 0 ⟨le_rfl, hL0⟩ w hw with ⟨t, ht, rfl⟩ | hw'
      · exact ⟨t, ht.1, h1 t ht.2⟩
      · rw [← him] at hw'
        obtain ⟨t, ht, rfl⟩ := hw'
        refine ⟨t + L, add_nonneg ht hL0, ?_⟩
        rw [h2 _ (by linarith [mem_Ici.1 ht]), add_sub_cancel_right]
  · refine (hlim.comp (tendsto_atTop_add_const_right _ (-L) tendsto_id)).congr' ?_
    filter_upwards [eventually_ge_atTop L] with t ht
    exact (h2 t ht).symm

/-- **A convergent future half-leaf can be started earlier on its leaf.** -/
theorem futureEnd_of_rel [T2Space M] (hε : ε ^ 2 = 1) (hz : z ∉ A.regDeSitter)
    (h : A.IsoFutLeafRel ε p q) (hq : FutureEnd A ε q z) : FutureEnd A ε p z := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact futureEnd_of_isoFutArc hε hz h hq
  | head h _ ih => exact futureEnd_of_isoFutArc hε hz h ih

end Extend

/-! ## 2. The half-leaves near a point with the sink property (an arbitrary point `x`) -/

section General

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {p x : M}

/-- A point with the sink property (for any family of ends and half-leaves) is not in
`A.regDeSitter`, which is open. -/
theorem notMem_regDeSitter_of_sink {E : M → M → Prop} {S : M → Set M}
    (hsink : ∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ E q z ∧ S q ⊆ V) : x ∉ A.regDeSitter := fun hx => by
  obtain ⟨z, hz, hzd, -⟩ :=
    (hsink _ (A.isOpen_regDeSitter.mem_nhds hx)).self_of_nhds hx
  exact hzd hz

/-- **A future half-leaf that accumulates at a point `x` with the sink property converges to `x`.**
The property (`hsink`): for every neighbourhood `V` of `x`, every regular de Sitter point `q` near `x`
has a future `ε`-half-leaf contained in `V`, convergent to a point of `V` outside `A.regDeSitter`.
`M` Hausdorff; no compactness, no causality. -/
theorem futureEnd_of_sink [T2Space M] (hε : ε ^ 2 = 1)
    (hsink : ∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ FutureEnd A ε q z ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V)
    (h : x ∈ closure {w | A.IsoFutLeafRel ε p w}) : FutureEnd A ε p x := by
  have hx := notMem_regDeSitter_of_sink hsink
  obtain ⟨q, hq, hpq⟩ := mem_closure_iff_nhds.1 h _ (hsink univ univ_mem)
  replace hpq : A.IsoFutLeafRel ε p q := hpq
  obtain ⟨z, -, hz, hqz, -⟩ :=
    hq (SingularHSStructure.isoLeafRel_regDeSitter hε hpq.isoLeafRel).2
  have hconv := futureEnd_of_rel hε hz hpq hqz
  have hxz : x = z := by
    refine ((ConvergesTo.closure_eq hconv) ▸ h).resolve_right fun hr => hx ?_
    exact (SingularHSStructure.isoLeafRel_regDeSitter hε
      (show A.IsoFutLeafRel ε p x from hr).isoLeafRel).2
  exact hxz ▸ hconv

/-- **A past half-leaf does not accumulate at a point `x` with the sink property for the future.** -/
theorem notMem_closure_past_of_sink [T1Space M] (hε : ε ^ 2 = 1)
    (hsink : ∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ FutureEnd A ε q z ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V) :
    x ∉ closure {w | A.IsoFutLeafRel ε w p} := by
  intro h
  have hx := notMem_regDeSitter_of_sink hsink
  have hp : p ≠ x := by
    obtain ⟨q, -, hq⟩ := mem_closure_iff_nhds.1 h _ univ_mem
    rintro rfl
    exact hx (SingularHSStructure.isoLeafRel_regDeSitter hε
      (show A.IsoFutLeafRel ε q p from hq).isoLeafRel).2
  obtain ⟨q, hq, hqp⟩ := mem_closure_iff_nhds.1 h _
    (hsink _ (isOpen_compl_singleton.mem_nhds (show x ∈ ({p}ᶜ : Set M) from hp.symm)))
  replace hqp : A.IsoFutLeafRel ε q p := hqp
  obtain ⟨z, -, -, -, hV⟩ :=
    hq (SingularHSStructure.isoLeafRel_regDeSitter hε hqp.isoLeafRel).1
  exact hV hqp rfl

/-- The past ends of the `ε`-half-leaves are the future ends of the `(−ε)`-half-leaves of the
antipodal structure. -/
theorem pastEnd_eq (hε : ε ^ 2 = 1) :
    PastEnd A ε = FutureEnd (antipodal A) (-ε) := by
  unfold PastEnd FutureEnd
  rw [isoFutLeafRel_antipodal hε]

/-- The sink property for the past is the one for the future on the antipodal structure. -/
theorem sink_antipodal (hε : ε ^ 2 = 1)
    (hsink : ∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ PastEnd A ε q z ∧ {w | A.IsoFutLeafRel ε w q} ⊆ V) :
    ∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ (antipodal A).regDeSitter →
      ∃ z ∈ V, z ∉ (antipodal A).regDeSitter ∧ FutureEnd (antipodal A) (-ε) q z ∧
        {w | (antipodal A).IsoFutLeafRel (-ε) q w} ⊆ V := by
  rw [regDeSitter_antipodal, ← pastEnd_eq hε, isoFutLeafRel_antipodal hε]
  exact hsink

/-- **A past half-leaf that accumulates at a point `x` with the sink property for the past converges
to `x`.** -/
theorem pastEnd_of_sink [T2Space M] (hε : ε ^ 2 = 1)
    (hsink : ∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ PastEnd A ε q z ∧ {w | A.IsoFutLeafRel ε w q} ⊆ V)
    (h : x ∈ closure {w | A.IsoFutLeafRel ε w p}) : PastEnd A ε p x := by
  rw [pastEnd_eq hε]
  exact futureEnd_of_sink (neg_sq_eq_one hε) (sink_antipodal hε hsink) (by rw [isoFutLeafRel_antipodal hε]; exact h)

/-- **A future half-leaf does not accumulate at a point `x` with the sink property for the past.** -/
theorem notMem_closure_future_of_sink [T1Space M] (hε : ε ^ 2 = 1)
    (hsink : ∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ PastEnd A ε q z ∧ {w | A.IsoFutLeafRel ε w q} ⊆ V) :
    x ∉ closure {w | A.IsoFutLeafRel ε p w} := by
  have := notMem_closure_past_of_sink (A := antipodal A) (p := p) (neg_sq_eq_one hε)
    (sink_antipodal hε hsink)
  rwa [isoFutLeafRel_antipodal hε] at this

end General

/-! ## 3. Rays read in the charts, without a condition on the parameter -/

section Rays

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M}
  {B : SingularHSStructure N} {κ ε : ℝ} {c : ℝ → M} {z : M}

/-- **A leaf ray**, future for `κ = −1` and past for `κ = 1`: `c` on `[0, ∞[`, continuous, injective,
which near each `s` is read by one chart on one `ε`-leaf, in the increasing (`κ = −1`) or decreasing
(`κ = 1`) order. No condition on the parameter, where `GX.LeafEndsRegular.IsRay` asks for the affine
parameter of `isoCurve`. -/
structure IsLeafRay (A : SingularHSStructure M) (κ ε : ℝ) (c : ℝ → M) : Prop where
  cont : ContinuousOn c (Ici 0)
  inj : InjOn c (Ici 0)
  arc : ∀ s, 0 ≤ s → ∃ e ∈ A.atlas, c s ∈ e.source ∧ e (c s) ∈ HS.piece 2 .deSitter ∧
    ∃ δ > 0, ∀ t, 0 ≤ t → |t - s| < δ → c t ∈ e.source ∧ e (c t) ∈ isoLeaf ε (e (c s)) ∧
      ∀ t', t ≤ t' → |t' - s| < δ →
        (κ = -1 → DSLe (e (c t)) (e (c t'))) ∧ (κ = 1 → DSLe (e (c t')) (e (c t)))

theorem IsLeafRay.mem (hc : IsLeafRay A κ ε c) {s : ℝ} (hs : 0 ≤ s) : c s ∈ A.regDeSitter := by
  obtain ⟨e, he, h1, h2, -⟩ := hc.arc s hs
  exact ⟨e, he, h1, h2⟩

/-- An HS-isomorphism carries a leaf ray contained in its source to a leaf ray. -/
theorem IsLeafRay.map (hε : ε ^ 2 = 1) (hc : IsLeafRay A κ ε c) {ψ : OpenPartialHomeomorph M N}
    (hψ : A.IsIso B ψ) (hs : ∀ s, 0 ≤ s → c s ∈ ψ.source) : IsLeafRay B κ ε (ψ ∘ c) := by
  refine ⟨ψ.continuousOn.comp hc.cont fun s h => hs s h,
    fun s h s' h' he => hc.inj h h' (ψ.injOn (hs s h) (hs s' h') he), fun s h => ?_⟩
  obtain ⟨e, he, hse, hd, δ, hδ, hin⟩ := hc.arc s h
  have hns : c s ∉ A.sing := ((A.mem_regDeSitter_iff).1 ⟨e, he, hse, hd⟩).1
  obtain ⟨e', he', hse'⟩ := B.exists_chart fun h' => hns ((hψ.1 _ (hs s h)).1 h')
  obtain ⟨g, hg⟩ := hψ.2 _ (hs s h) hns e he hse e' he' hse'
  have hev : ∀ᶠ y in 𝓝 (c s), ψ y ∈ e'.source ∧ e' (ψ y) = g • e y :=
    ((ψ.continuousAt (hs s h)).eventually (e'.open_source.mem_nhds hse')).and hg
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc.cont s h) hev)
  have key : ∀ t, 0 ≤ t → |t - s| < min δ δ' → |t - s| < δ ∧
      ψ (c t) ∈ e'.source ∧ e' (ψ (c t)) = g • e (c t) := fun t ht hts =>
    ⟨hts.trans_le (min_le_left _ _), hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq]; exact hts.trans_le (min_le_right _ _), ht⟩⟩
  have hs0 := key s h (by rw [sub_self, abs_zero]; exact lt_min hδ hδ')
  refine ⟨e', he', hse', ?_, min δ δ', lt_min hδ hδ', fun t ht hts => ?_⟩
  · show e' (ψ (c s)) ∈ _
    rw [hs0.2.2]; exact (HS.smul_mem_piece_iff g).2 hd
  · obtain ⟨h1, h2, h3⟩ := key t ht hts
    obtain ⟨-, h5, h6⟩ := hin t ht h1
    refine ⟨h2, ?_, fun t' htt hts' => ?_⟩
    · show e' (ψ (c t)) ∈ isoLeaf ε (e' (ψ (c s)))
      rw [hs0.2.2, h3, ← smul_isoLeaf hε g hd]
      exact mem_image_of_mem _ h5
    · obtain ⟨h1', h2', h3'⟩ := key t' (ht.trans htt) hts'
      show (κ = -1 → DSLe (e' (ψ (c t))) (e' (ψ (c t')))) ∧
        (κ = 1 → DSLe (e' (ψ (c t'))) (e' (ψ (c t))))
      rw [h3, h3', dsLe_smul_iff, dsLe_smul_iff]
      exact h6 t' htt h1'

/-- A past ray of the `ε`-foliation of `A` is a future ray of the `(−ε)`-foliation of `antipodal A`. -/
theorem IsLeafRay.antipodal (hε : ε ^ 2 = 1) (hc : IsLeafRay A 1 ε c) :
    IsLeafRay (antipodal A) (-1) (-ε) c := by
  refine ⟨hc.cont, hc.inj, fun s h => ?_⟩
  obtain ⟨e, he, hse, hd, δ, hδ, hin⟩ := hc.arc s h
  refine ⟨_, ⟨e, he, rfl⟩, by simpa using hse, neg_mem_deSitter_iff'.2 hd, δ, hδ,
    fun t ht hts => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hin t ht hts
  refine ⟨by simpa using h1, ?_, fun t' htt hts' => ⟨fun _ => ?_, fun h => by norm_num at h⟩⟩
  · show -(e (c t)) ∈ isoLeaf (-ε) (-(e (c s)))
    rw [isoLeaf_eq_range_isoCurve] at h2 ⊢
    obtain ⟨u, hu⟩ := h2
    exact ⟨-u, by rw [← hu, ← neg_isoCurve hε hd]⟩
  · show DSLe (-(e (c t))) (-(e (c t')))
    exact dsLe_neg_iff.2 ((h3 t' htt hts').2 rfl)

/-- A future leaf ray is monotone for the oriented leaf relation. -/
theorem IsLeafRay.mono (hε : ε ^ 2 = 1) (hc : IsLeafRay A (-1) ε c) {s s' : ℝ} (hs : 0 ≤ s)
    (hss : s ≤ s') : A.IsoFutLeafRel ε (c s) (c s') := by
  refine rel_of_local_Icc (R := A.IsoFutLeafRel ε) (f := c)
    (fun h₁ h₂ => SingularHSStructure.isoFutLeafRel_trans h₁ h₂) hss fun t ht => ?_
  obtain ⟨e, he, hse, hd, δ, hδ, hin⟩ := hc.arc t (hs.trans ht.1)
  refine ⟨δ, hδ, fun u hu v hv hut hvt huv => Relation.TransGen.single ?_⟩
  have hI : ∀ r ∈ Icc u v, 0 ≤ r ∧ |r - t| < δ := fun r hr =>
    ⟨hs.trans (hu.1.trans hr.1), abs_lt.2 ⟨by linarith [(abs_lt.1 hut).1, hr.1],
      by linarith [(abs_lt.1 hvt).2, hr.2]⟩⟩
  have hu' := hin u (hI u ⟨le_rfl, huv⟩).1 hut
  refine ⟨e, he, isoLeaf_subset_deSitter hε hd hu'.2.1, c, u, v, huv,
    hc.cont.mono fun r hr => (hI r hr).1, rfl, rfl, fun r hr => ?_, fun r hr r' hr' hrr => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hin r (hI r hr).1 (hI r hr).2
    exact ⟨h1, by rw [isoLeaf_eq_of_mem hε hd hu'.2.1]; exact h2⟩
  · exact ((hin r (hI r hr).1 (hI r hr).2).2.2 r' hrr (hI r' hr').2).1 rfl

/-- A future leaf ray contains, from each of its points, a standard arc of positive length. -/
theorem IsLeafRay.exists_isoStdArc (hε : ε ^ 2 = 1) (hc : IsLeafRay A (-1) ε c) {s : ℝ}
    (hs : 0 ≤ s) : ∃ e σ L, 0 < L ∧ A.IsoStdArc ε e σ L ∧ e.symm (isoCurve ε σ 0) = c s ∧
      ∀ r ∈ Icc 0 L, e.symm (isoCurve ε σ r) ∈ c '' Ici s := by
  obtain ⟨e, he, hse, hd, δ, hδ, hin⟩ := hc.arc s hs
  set σ := e (c s) with hσ
  have hI : ∀ t ∈ Icc s (s + δ / 2), 0 ≤ t ∧ |t - s| < δ := fun t ht =>
    ⟨hs.trans ht.1, abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hsb : s ≤ s + δ / 2 := by linarith
  set f : ℝ → ℝ := fun t => isoParam σ (e (c t)) with hf
  have hfe : ∀ t ∈ Icc s (s + δ / 2), isoCurve ε σ (f t) = e (c t) := fun t ht =>
    isoCurve_isoParam hε hd (hin t (hI t ht).1 (hI t ht).2).2.1
  have hfc : ContinuousOn f (Icc s (s + δ / 2)) :=
    (continuousOn_isoParam σ).comp (e.continuousOn.comp
      (hc.cont.mono fun t ht => (hI t ht).1) fun t ht => (hin t (hI t ht).1 (hI t ht).2).1)
      fun t ht => isoLeaf_subset_deSitter hε hd (hin t (hI t ht).1 (hI t ht).2).2.1
  have hsI : s ∈ Icc s (s + δ / 2) := ⟨le_rfl, hsb⟩
  have hbI : s + δ / 2 ∈ Icc s (s + δ / 2) := ⟨hsb, le_rfl⟩
  have hf0 : f s = 0 := by
    have := isoParam_isoCurve hε hd 0
    rwa [isoCurve_zero] at this
  have hfpos : 0 < f (s + δ / 2) := by
    have h1 : DSLe (e (c s)) (e (c (s + δ / 2))) :=
      ((hin s hs (by simpa using hδ)).2.2 _ hsb (hI _ hbI).2).1 rfl
    rw [← hfe _ hbI, ← hfe s hsI, dsLe_isoCurve_iff hε hd, hf0] at h1
    refine lt_of_le_of_ne h1 fun h0 => ?_
    have h2 : e (c s) = e (c (s + δ / 2)) := by rw [← hfe _ hbI, ← hfe s hsI, hf0, ← h0]
    have h3 := hc.inj hs (hI _ hbI).1 (e.injOn hse (hin _ (hI _ hbI).1 (hI _ hbI).2).1 h2)
    linarith
  have hiv : ∀ r ∈ Icc 0 (f (s + δ / 2)), ∃ t ∈ Icc s (s + δ / 2), f t = r := fun r hr =>
    intermediate_value_Icc hsb hfc (by rwa [hf0])
  refine ⟨e, σ, f (s + δ / 2), hfpos, ⟨he, hd, hfpos.le, fun r hr => ?_⟩, ?_, fun r hr => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hiv r hr
    rw [hfe t ht]; exact e.map_source (hin t (hI t ht).1 (hI t ht).2).1
  · rw [isoCurve_zero, e.left_inv hse]
  · obtain ⟨t, ht, rfl⟩ := hiv r hr
    rw [hfe t ht, e.left_inv (hin t (hI t ht).1 (hI t ht).2).1]
    exact mem_image_of_mem c ht.1

/-- **The future half-leaf of a point of a future leaf ray that converges outside `A.regDeSitter` is
contained in the rest of the ray.** -/
theorem IsLeafRay.mem_image_of_rel [T2Space M] (hε : ε ^ 2 = 1) (hc : IsLeafRay A (-1) ε c)
    (hz : Tendsto c atTop (𝓝 z)) (hzd : z ∉ A.regDeSitter) {s : ℝ} (hs : 0 ≤ s) {w : M}
    (hw : A.IsoFutLeafRel ε (c s) w) : w ∈ c '' Ici s := by
  refine RightOpen.stable hε (K := c '' Ici s) ?_ ?_ (mem_image_of_mem _ self_mem_Ici) hw
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨e, σ, L, h1, h2, h3, h4⟩ := hc.exists_isoStdArc hε (hs.trans ht)
    exact ⟨e, σ, L, h1, h2, h3, fun r hr => image_mono (Ici_subset_Ici.2 ht) (h4 r hr)⟩
  · rintro u ⟨hu, hud⟩
    rcases closure_image_Ici_subset hc.cont hz hs hu with rfl | h
    · exact absurd hud hzd
    · exact h

/-- **A future leaf ray that converges outside `A.regDeSitter` is the whole future half-leaf of its
origin**, so this half-leaf converges to the limit of the ray. -/
theorem IsLeafRay.futureEnd [T2Space M] (hε : ε ^ 2 = 1) (hc : IsLeafRay A (-1) ε c)
    (hz : Tendsto c atTop (𝓝 z)) (hzd : z ∉ A.regDeSitter) : FutureEnd A ε (c 0) z := by
  have himg : ∀ s, 0 ≤ s → ∀ w, A.IsoFutLeafRel ε (c s) w → w ∈ c '' Ici s :=
    fun s hs w hw => hc.mem_image_of_rel hε hz hzd hs hw
  refine ⟨c, hc.cont, rfl, fun s hs s' hs' => ⟨fun hr => ?_, hc.mono hε hs⟩, ?_, hz⟩
  · obtain ⟨t, ht, he⟩ := himg s hs _ hr
    rw [← hc.inj (hs.trans ht) hs' he]
    exact ht
  · refine Subset.antisymm ?_ fun w hw => himg 0 le_rfl w hw
    rintro _ ⟨t, ht, rfl⟩
    exact hc.mono hε le_rfl ht

end Rays

/-! ## 4. The leaf ray at a BTZ-like apex -/

section Apex

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

open GammaLinkCircle GammaLinkCircle.DevData

/-- **The ray to `p̄` in `𝔢(L)`, read in the charts** (`GX.GammaLinkCircle.DevData.IsGaugeBand.exists_leafRay`
with the chart reading kept). -/
theorem exists_isLeafRay_susp {Δ : C.DevData} {κ t₀ : ℝ} (hb : Δ.IsGaugeBand κ t₀)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hκ : κ ^ 2 = 1)
    (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    (hsurj : ∀ σ : Link C.pt, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt σ) → σ ∈ range Δ.d)
    {ε : ℝ} (hε : ε ^ 2 = 1) {x : BiSusp L} (hx0 : 0 < BiSusp.ht x) (hx1 : BiSusp.ht x < t₀) :
    ∃ c : ℝ → BiSusp L, Continuous c ∧ c 0 = x ∧ IsLeafRay Δ.suspStructure κ ε c ∧
      (∀ r, 0 < BiSusp.ht (c r)) ∧ StrictAnti (fun r => Δ.btzGauge (c r)) ∧
      Tendsto c atTop (𝓝 C.apexNorth) := by
  obtain ⟨s₀, t, hts, rfl⟩ := Δ.exists_eq_mk x
  have ht0 : 0 < (t : ℝ) := hts ▸ hx0
  have htπ : (t : ℝ) < Real.pi := by
    rw [hts]; linarith [hb.lt_pi_div_two, Real.pi_pos]
  obtain ⟨e, he, hx⟩ := Δ.suspStructure.exists_chart (Δ.mk_notMem_sing s₀ ht0 htπ)
  obtain ⟨g, hg⟩ := Δ.exists_eq_smul_arcPt he ht0 htπ hx
  have hed : e (BiSusp.mk (Δ.E s₀) t) ∈ HS.piece 2 .deSitter :=
    ((Δ.suspStructure.mem_regDeSitter_iff).1 (hb.regDeSitter _ hx0 hx1)).2 e he hx
  have hread := hb.read _ hx0 hx1 e he hx
  set σ₀ := arcPt C.pt (Δ.vlift s₀) t with hσ₀
  have hσeq : ((g⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) • e (BiSusp.mk (Δ.E s₀) t) = σ₀ := by
    rw [hg, Subgroup.coe_inv, inv_smul_smul]
  have hσd : σ₀ ∈ HS.piece 2 .deSitter := by
    rw [← hσeq]; exact (HS.smul_mem_piece_iff _).2 hed
  have hσ : Causal.Flat.IsFutureTimelike (κ • (dsHat σ₀ - dsHat C.pt)) := by
    rw [← hσeq]; exact isFutureTimelike_smul_dsHat_sub hed g⁻¹ hread
  obtain ⟨S, T, hSc, hTc, hT, hS0, hT0, hS⟩ :=
    Δ.exists_cone_lift hp hκ hε hdir hsurj ht0 htπ hσd hσ (s₀ := s₀)
  set V := spiralEnd C.pt κ ε σ₀ with hV
  have hV0 : 0 < V := spiralEnd_pos hκ hε hp hσd hσ
  have hk := spiralSlope_pos (p := C.pt) hε hσd hσ
  have hmono := (spiralParam_strictMono hV0).monotone
  set c : ℝ → BiSusp L := fun r => BiSusp.mk (Δ.E (S r)) ⟨T r, (hT r).1.le, (hT r).2.le⟩
    with hcdef
  have hc : Continuous c := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp hSc).prodMk (hTc.subtype_mk _))
  have hgauge : ∀ r, Δ.btzGauge (c r) =
      dsGauge C.pt σ₀ - spiralParam V r * (κ * spiralSlope C.pt ε σ₀) := fun r => by
    rw [hcdef, Δ.btzGauge_mk (S r) (t := ⟨T r, (hT r).1.le, (hT r).2.le⟩) (hT r).1 (hT r).2]
    show dsGauge C.pt (arcPt C.pt (Δ.vlift (S r)) (T r)) = _
    rw [hS r, dsGauge_isoCurve_neg hε hσd]
  have hanti : StrictAnti (fun r => Δ.btzGauge (c r)) := fun r r' hrr => by
    simp only [hgauge]
    have := spiralParam_strictMono hV0 hrr
    nlinarith
  have hcone := fun r => isoCurve_cone hκ hε hp hσd hσ (spiralParam_lt hV0 r)
  have hTlim : Tendsto T atTop (𝓝 0) := by
    refine Δ.tendsto_zero_of_gauge hp hκ hdir hT (fun r => by rw [hS r]; exact (hcone r).1)
      (fun r => by rw [hS r]; exact (hcone r).2.2) ?_
    have h1 := (tendsto_const_nhds (x := dsGauge C.pt σ₀)).sub
      ((tendsto_spiralParam V).mul (tendsto_const_nhds (x := κ * spiralSlope C.pt ε σ₀)))
    have h2 : dsGauge C.pt σ₀ - V * (κ * spiralSlope C.pt ε σ₀) = 1 := by
      rw [hV, spiralEnd, div_mul_cancel₀ _ hk.ne']; ring
    rw [h2] at h1
    refine h1.congr fun r => ?_
    rw [hS r, dsGauge_isoCurve_neg hε hσd]
  refine ⟨c, hc, ?_, ⟨hc.continuousOn, fun r _ r' _ h => hanti.injective (congrArg _ h),
    fun r _ => ?_⟩, fun r => (hT r).1, hanti, C.tendsto_apexNorth_of_ht hTlim⟩
  · show BiSusp.mk (Δ.E (S 0)) _ = _
    rw [hS0]
    congr 1
    exact Subtype.ext hT0
  · obtain ⟨e, he, g, η, hη, h⟩ := Δ.exists_chart_ray hSc hTc hT r
    have heq : ∀ r', |r' - r| < η → e (c r') =
        (g : Causal.Flat.lorentz 2) • isoCurve ε σ₀ (-κ * spiralParam V r') := fun r' hr' => by
      rw [← hS r']; exact (h r' hr').2
    have hrr : |r - r| < η := by simpa using hη
    have hdr : ∀ u, isoCurve ε σ₀ u ∈ HS.piece 2 .deSitter := isoCurve_mem_deSitter hε hσd
    refine ⟨e, he, (h r hrr).1, by rw [heq r hrr]; exact (HS.smul_mem_piece_iff _).2 (hdr _),
      η, hη, fun t _ ht => ⟨(h t ht).1, ?_, fun t' htt ht' => ?_⟩⟩
    · rw [heq r hrr, heq t ht, ← smul_isoLeaf hε _ (hdr _),
        isoLeaf_eq_of_mem hε hσd (isoCurve_mem_isoLeaf ε σ₀ _)]
      exact ⟨_, isoCurve_mem_isoLeaf ε σ₀ _, rfl⟩
    · rw [heq t ht, heq t' ht', dsLe_smul_iff, dsLe_smul_iff, dsLe_isoCurve_iff hε hσd,
        dsLe_isoCurve_iff hε hσd]
      have := hmono htt
      exact ⟨fun h => by rw [h]; linarith, fun h => by rw [h]; linarith⟩

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M}

/-- **The rays near a point `x` linked at `p̄` to a circle with a gauge band** (`κ = −1`: future,
`κ = 1`: past): for every neighbourhood `V` of `x`, every regular de Sitter point near `x` is the
origin of a leaf ray contained in `V` that converges to `x`. -/
theorem exists_isLeafRay_near {Δ : C.DevData} {φ : OpenPartialHomeomorph M (BiSusp L)}
    (hx : x ∈ φ.source) (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0)
    {κ t₀ : ℝ} (hb : Δ.IsGaugeBand κ t₀)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hκ : κ ^ 2 = 1)
    (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    (hsurj : ∀ σ : Link C.pt, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt σ) → σ ∈ range Δ.d)
    {ε : ℝ} (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter → ∃ c, IsLeafRay A κ ε c ∧ c 0 = q ∧
      (∀ s, 0 ≤ s → c s ∈ V) ∧ Tendsto c atTop (𝓝 x) := by
  haveI := C.nonempty
  haveI : CompactSpace L := (Classical.choice C.isCircle).symm.compactSpace
  obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.1 hV
  have hN : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  obtain ⟨δ, hδ, -, hδU⟩ := BiSusp.exists_ht_lt_subset (φ.isOpen_inter_preimage_symm hWo)
    (show BiSusp.north L ∈ φ.target ∩ φ.symm ⁻¹' W by
      rw [← hN]; exact ⟨φ.map_source hx, by rw [mem_preimage, φ.left_inv hx]; exact hxW⟩)
  have hU : ∀ y : BiSusp L, BiSusp.ht y < δ → y ∈ φ.target ∩ φ.symm ⁻¹' W := fun y hy => by
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    exact hδU σ t hy
  set δ₃ := min δ (t₀ / 2) with hδ₃
  have hδ₃0 : 0 < δ₃ := lt_min hδ (by linarith [hb.pos])
  have hδ₃t : δ₃ < t₀ := (min_le_right _ _).trans_lt (by linarith [hb.pos])
  obtain ⟨η, hη, hη'⟩ := hb.ht_lt δ₃ hδ₃0
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hb.lt_one_add η hη
  have hht : ∀ᶠ q in 𝓝 x, BiSusp.ht (φ q) < min δ₁ δ₃ :=
    ((BiSusp.continuous_ht.continuousAt (x := φ x)).comp (φ.continuousAt hx)).eventually
      (gt_mem_nhds (by show BiSusp.ht (φ x) < _; rw [h0]; exact lt_min hδ₁ hδ₃0))
  filter_upwards [φ.open_source.mem_nhds hx, hht] with q hq hqt hqd
  have hqs : φ q ∉ BiSusp.poles L := fun h =>
    ((A.mem_regDeSitter_iff).1 hqd).1 ((hφ.1 q hq).1 h)
  have hq0 := (BiSusp.notMem_poles_iff.1 hqs).1
  have hq1 := hqt.trans_le (min_le_left _ _)
  have hq3 := hqt.trans_le (min_le_right _ _)
  obtain ⟨c, hc, hc0, hray, hpos, hanti, hlim⟩ :=
    exists_isLeafRay_susp hb hp hκ hdir hsurj hε hq0 (hq3.trans hδ₃t)
  have hlow : ∀ r, 0 ≤ r → BiSusp.ht (c r) < δ₃ := by
    intro r hr
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨r', hr', he⟩ := intermediate_value_Icc hr
      (BiSusp.continuous_ht.comp hc).continuousOn
      (show δ₃ ∈ Icc (BiSusp.ht (c 0)) (BiSusp.ht (c r)) from ⟨by rw [hc0]; exact hq3.le, hge⟩)
    replace he : BiSusp.ht (c r') = δ₃ := he
    refine (hη' (c r') (hpos r') (by rw [he]; exact hδ₃t) ?_).ne he
    refine (hanti.antitone hr'.1).trans_lt ?_
    show Δ.btzGauge (c 0) < _
    rw [hc0]; exact hδ₁' _ hq0 hq1
  have hin := fun r hr => hU (c r) ((hlow r hr).trans_le (min_le_left _ _))
  refine ⟨φ.symm ∘ c, hray.map hε hφ.symm fun r hr => (hin r hr).1, ?_,
    fun r hr => hWV (hin r hr).2, ?_⟩
  · show φ.symm (c 0) = q
    rw [hc0, φ.left_inv hq]
  · have h1 : Tendsto φ.symm (𝓝 C.apexNorth) (𝓝 x) := by
      have := (φ.continuousAt_symm (φ.map_source hx)).tendsto
      rw [φ.left_inv hx, hN] at this
      exact this
    exact h1.comp hlim

/-- A point with a BTZ-like link is a limit of regular de Sitter points. -/
theorem mem_closure_regDeSitter {Δ : C.DevData} {φ : OpenPartialHomeomorph M (BiSusp L)}
    (hx : x ∈ φ.source) (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0)
    {κ t₀ : ℝ} (hb : Δ.IsGaugeBand κ t₀) : x ∈ closure A.regDeSitter := by
  haveI := C.nonempty
  haveI : CompactSpace L := (Classical.choice C.isCircle).symm.compactSpace
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.1 hV
  have hN : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  obtain ⟨δ, hδ, hδπ, hδU⟩ := BiSusp.exists_ht_lt_subset (φ.isOpen_inter_preimage_symm hWo)
    (show BiSusp.north L ∈ φ.target ∩ φ.symm ⁻¹' W by
      rw [← hN]; exact ⟨φ.map_source hx, by rw [mem_preimage, φ.left_inv hx]; exact hxW⟩)
  set t := min δ t₀ / 2 with ht
  have hm : 0 < min δ t₀ := lt_min hδ hb.pos
  have ht1 : t < δ := by linarith [min_le_left δ t₀]
  have ht2 : t < t₀ := by linarith [min_le_right δ t₀]
  set y := BiSusp.mk (Δ.E 0) (⟨t, by linarith, by linarith⟩ : Icc (0 : ℝ) Real.pi) with hy
  have hyU := hδU (Δ.E 0) ⟨t, by linarith, by linarith⟩ ht1
  exact ⟨φ.symm y, hWV hyU.2, mem_regDeSitter_of_isIso hφ (φ.map_target hyU.1)
    (by rw [φ.right_inv hyU.1]; exact hb.regDeSitter y (by show 0 < t; linarith) ht2)⟩

end Apex

/-! ## 5. The ends of the half-leaves at a BTZ-like point -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {p x : M}
  {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- A point with a link at `p̄` is singular, so not in `A.regDeSitter`. -/
theorem notMem_regDeSitter_of_isApexLink (h : A.IsApexLink x C) : x ∉ A.regDeSitter := fun hd =>
  ((A.mem_regDeSitter_iff).1 hd).1 h.mem_sing

/-- **The half-leaves near a BTZ-like future point `x`**: for every neighbourhood `V` of `x`, every
regular de Sitter point `q` near `x` has a future `ε`-half-leaf contained in `V` and convergent to `x`
itself (`ε = ±1`). -/
theorem futureEnd_near_btzFuture [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType .btzFuture)
    (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      FutureEnd A ε q x ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V := by
  have hxd := notMem_regDeSitter_of_isApexLink h
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  obtain ⟨hdir, hsurj⟩ := Δ.dirs_btzFuture hC
  obtain ⟨t₀, hb⟩ := Δ.exists_isGaugeBand_btzFuture hC
  filter_upwards [exists_isLeafRay_near hx hφ h0 hb (GammaLinkCircle.btz_data (Or.inr hC)).1
    (by norm_num) hdir hsurj hε hV] with q hq hqd
  obtain ⟨c, hc, rfl, hcV, hlim⟩ := hq hqd
  refine ⟨hc.futureEnd hε hlim hxd, fun w hw => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hc.mem_image_of_rel hε hlim hxd le_rfl hw
  exact hcV t ht

/-- **The half-leaves near a BTZ-like past point `x`**: the same for the past half-leaves. -/
theorem pastEnd_near_btzPast [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType .btzPast)
    (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      PastEnd A ε q x ∧ {w | A.IsoFutLeafRel ε w q} ⊆ V := by
  have hxd : x ∉ (antipodal A).regDeSitter := by
    rw [regDeSitter_antipodal]; exact notMem_regDeSitter_of_isApexLink h
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  obtain ⟨hdir, hsurj⟩ := Δ.dirs_btzPast hC
  obtain ⟨t₀, hb⟩ := Δ.exists_isGaugeBand_btzPast hC
  filter_upwards [exists_isLeafRay_near hx hφ h0 hb (GammaLinkCircle.btz_data (Or.inl hC)).1
    (by norm_num) hdir hsurj hε hV] with q hq hqd
  obtain ⟨c, hc, rfl, hcV, hlim⟩ := hq hqd
  have hc' := hc.antipodal hε
  refine ⟨by rw [pastEnd_eq hε]; exact hc'.futureEnd hε' hlim hxd, fun w hw => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hc'.mem_image_of_rel hε' hlim hxd le_rfl
    (show (antipodal A).IsoFutLeafRel (-ε) (c 0) w from
      (isoFutLeafRel_antipodal_iff hε).2 (show A.IsoFutLeafRel ε w (c 0) from hw))
  exact hcV t ht

/-- **(1) The sink property at a BTZ-like future point**, in the form of the hypothesis of
`futureEnd_of_sink` (the end `z` is `x`: `futureEnd_near_btzFuture`). -/
theorem sink_btzFuture [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType .btzFuture)
    (hε : ε ^ 2 = 1) : ∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ FutureEnd A ε q z ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V :=
  fun _ hV => (futureEnd_near_btzFuture h hC hε hV).mono fun _ hq hqd =>
    ⟨x, mem_of_mem_nhds hV, notMem_regDeSitter_of_isApexLink h, hq hqd⟩

/-- **(1) The sink property at a BTZ-like past point**, for the past half-leaves. -/
theorem sink_btzPast [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType .btzPast)
    (hε : ε ^ 2 = 1) : ∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ PastEnd A ε q z ∧ {w | A.IsoFutLeafRel ε w q} ⊆ V :=
  fun _ hV => (pastEnd_near_btzPast h hC hε hV).mono fun _ hq hqd =>
    ⟨x, mem_of_mem_nhds hV, notMem_regDeSitter_of_isApexLink h, hq hqd⟩

/-- **(3) At a BTZ-like future point `x`**: a future `ε`-half-leaf that accumulates at `x` converges to
`x`. -/
theorem futureEnd_of_mem_closure_btzFuture [T2Space M] (h : A.IsApexLink x C)
    (hC : C.HasType .btzFuture) (hε : ε ^ 2 = 1)
    (hp : x ∈ closure {w | A.IsoFutLeafRel ε p w}) : FutureEnd A ε p x :=
  futureEnd_of_sink hε (sink_btzFuture h hC hε) hp

/-- **(3) At a BTZ-like future point `x`** no past `ε`-half-leaf accumulates. -/
theorem notMem_closure_past_btzFuture [T2Space M] (h : A.IsApexLink x C)
    (hC : C.HasType .btzFuture) (hε : ε ^ 2 = 1) : x ∉ closure {w | A.IsoFutLeafRel ε w p} :=
  notMem_closure_past_of_sink hε (sink_btzFuture h hC hε)

/-- **(3) At a BTZ-like past point `x`**: a past `ε`-half-leaf that accumulates at `x` converges to
`x`. -/
theorem pastEnd_of_mem_closure_btzPast [T2Space M] (h : A.IsApexLink x C)
    (hC : C.HasType .btzPast) (hε : ε ^ 2 = 1)
    (hp : x ∈ closure {w | A.IsoFutLeafRel ε w p}) : PastEnd A ε p x :=
  pastEnd_of_sink hε (sink_btzPast h hC hε) hp

/-- **(3) At a BTZ-like past point `x`** no future `ε`-half-leaf accumulates. -/
theorem notMem_closure_future_btzPast [T2Space M] (h : A.IsApexLink x C)
    (hC : C.HasType .btzPast) (hε : ε ^ 2 = 1) : x ∉ closure {w | A.IsoFutLeafRel ε p w} :=
  notMem_closure_future_of_sink hε (sink_btzPast h hC hε)

/-- **The limit set** of a future `ε`-half-leaf that accumulates at a BTZ-like future point `x` is
`{x}`. -/
theorem limitSet_eq_btzFuture [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType .btzFuture)
    (hε : ε ^ 2 = 1) (hp : x ∈ closure {w | A.IsoFutLeafRel ε p w}) :
    limitSet (A.IsoFutLeafRel ε) p = {x} :=
  ConvergesTo.limitSet_eq (futureEnd_of_mem_closure_btzFuture h hC hε hp)
    SingularHSStructure.isoFutLeafRel_trans

/-- **The limit set** of a past `ε`-half-leaf that accumulates at a BTZ-like past point `x` is
`{x}`. -/
theorem limitSet_eq_btzPast [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType .btzPast)
    (hε : ε ^ 2 = 1) (hp : x ∈ closure {w | A.IsoFutLeafRel ε w p}) :
    limitSet (fun x y => A.IsoFutLeafRel ε y x) p = {x} :=
  ConvergesTo.limitSet_eq (pastEnd_of_mem_closure_btzPast h hC hε hp)
    fun h₁ h₂ => SingularHSStructure.isoFutLeafRel_trans h₂ h₁

/-- A BTZ-like future point is the end of a future `ε`-half-leaf, and is in its closure. -/
theorem exists_futureEnd_btzFuture [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType .btzFuture)
    (hε : ε ^ 2 = 1) : ∃ p ∈ A.regDeSitter, FutureEnd A ε p x ∧
      x ∈ closure {w | A.IsoFutLeafRel ε p w} := by
  have hcl : x ∈ closure A.regDeSitter := by
    obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
    exact mem_closure_regDeSitter hx hφ h0 (Δ.exists_isGaugeBand_btzFuture hC).choose_spec
  obtain ⟨p, hp, hpd⟩ :=
    mem_closure_iff_nhds.1 hcl _ (futureEnd_near_btzFuture h hC hε univ_mem)
  exact ⟨p, hpd, (hp hpd).1, by
    rw [ConvergesTo.closure_eq (hp hpd).1]; exact mem_insert _ _⟩

/-- A BTZ-like past point is the end of a past `ε`-half-leaf, and is in its closure. -/
theorem exists_pastEnd_btzPast [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType .btzPast)
    (hε : ε ^ 2 = 1) : ∃ p ∈ A.regDeSitter, PastEnd A ε p x ∧
      x ∈ closure {w | A.IsoFutLeafRel ε w p} := by
  have hcl : x ∈ closure A.regDeSitter := by
    obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
    exact mem_closure_regDeSitter hx hφ h0 (Δ.exists_isGaugeBand_btzPast hC).choose_spec
  obtain ⟨p, hp, hpd⟩ :=
    mem_closure_iff_nhds.1 hcl _ (pastEnd_near_btzPast h hC hε univ_mem)
  exact ⟨p, hpd, (hp hpd).1, by
    rw [ConvergesTo.closure_eq (hp hpd).1]; exact mem_insert _ _⟩

end Main

/-! ## 6. Instances -/

section Instances

/-- **The instance `.btzFuture`**: a circle `C` of this type at `isoBasePt`, which has developing data;
for every one, `𝔢(L)` is a singular HS-surface, and at each of its two singular points `p̄`, `−p̄`, for
both `ε`: there is a link of type `.btzFuture`, the sink property holds, some future half-leaf has the
point in its closure and converges to it, every future one with the point in its closure converges to
it, and no past one has the point in its closure. -/
theorem leafSink_instance_btzFuture :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType .btzFuture ∧ Nonempty C.DevData ∧
      ∀ Δ : C.DevData, IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
        Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ∧
        ∀ ε ∈ ({1, -1} : Set ℝ), ∀ x ∈ Δ.suspStructure.sing,
          (∃ C' : GammaLinkCircle L, Δ.suspStructure.IsApexLink x C' ∧ C'.HasType .btzFuture) ∧
          (∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ Δ.suspStructure.regDeSitter →
            ∃ z ∈ V, z ∉ Δ.suspStructure.regDeSitter ∧ FutureEnd Δ.suspStructure ε q z ∧
              {w | Δ.suspStructure.IsoFutLeafRel ε q w} ⊆ V) ∧
          (∃ p ∈ Δ.suspStructure.regDeSitter, FutureEnd Δ.suspStructure ε p x ∧
            x ∈ closure {w | Δ.suspStructure.IsoFutLeafRel ε p w}) ∧
          ∀ p, (x ∈ closure {w | Δ.suspStructure.IsoFutLeafRel ε p w} →
              FutureEnd Δ.suspStructure ε p x) ∧
            x ∉ closure {w | Δ.suspStructure.IsoFutLeafRel ε w p} := by
  obtain ⟨L, _, C, hCp, hC⟩ := exists_hasType_btzFuture SingularHSStructure.isoBasePt_mem
  refine ⟨L, inferInstance, C, hCp, hC, C.nonempty_devData, fun Δ => ?_⟩
  obtain ⟨h1, -, -, -, -, h2, hN, hS, -, hC'⟩ := Δ.btz_hsSphere (Or.inr rfl) hC
  haveI := h1.1.t2Space
  refine ⟨h1, h2, fun ε hε x hx => ?_⟩
  have hε' : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have key : ∃ C' : GammaLinkCircle L, Δ.suspStructure.IsApexLink x C' ∧ C'.HasType .btzFuture := by
    rw [h2] at hx
    rcases hx with rfl | rfl
    · exact ⟨C, hN, hC⟩
    · exact ⟨C.antipode, hS, hC'⟩
  refine ⟨key, ?_⟩
  obtain ⟨C', hx', hC''⟩ := key
  exact ⟨sink_btzFuture hx' hC'' hε', exists_futureEnd_btzFuture hx' hC'' hε', fun p =>
    ⟨futureEnd_of_mem_closure_btzFuture hx' hC'' hε', notMem_closure_past_btzFuture hx' hC'' hε'⟩⟩

/-- **The instance `.btzPast`**: the same with past and future exchanged. -/
theorem leafSink_instance_btzPast :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType .btzPast ∧ Nonempty C.DevData ∧
      ∀ Δ : C.DevData, IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
        Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ∧
        ∀ ε ∈ ({1, -1} : Set ℝ), ∀ x ∈ Δ.suspStructure.sing,
          (∃ C' : GammaLinkCircle L, Δ.suspStructure.IsApexLink x C' ∧ C'.HasType .btzPast) ∧
          (∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ Δ.suspStructure.regDeSitter →
            ∃ z ∈ V, z ∉ Δ.suspStructure.regDeSitter ∧ PastEnd Δ.suspStructure ε q z ∧
              {w | Δ.suspStructure.IsoFutLeafRel ε w q} ⊆ V) ∧
          (∃ p ∈ Δ.suspStructure.regDeSitter, PastEnd Δ.suspStructure ε p x ∧
            x ∈ closure {w | Δ.suspStructure.IsoFutLeafRel ε w p}) ∧
          ∀ p, (x ∈ closure {w | Δ.suspStructure.IsoFutLeafRel ε w p} →
              PastEnd Δ.suspStructure ε p x) ∧
            x ∉ closure {w | Δ.suspStructure.IsoFutLeafRel ε p w} := by
  obtain ⟨L, _, C, hCp, hC⟩ := exists_hasType_btzPast SingularHSStructure.isoBasePt_mem
  refine ⟨L, inferInstance, C, hCp, hC, C.nonempty_devData, fun Δ => ?_⟩
  obtain ⟨h1, -, -, -, -, h2, hN, hS, -, hC'⟩ := Δ.btz_hsSphere (Or.inl rfl) hC
  haveI := h1.1.t2Space
  refine ⟨h1, h2, fun ε hε x hx => ?_⟩
  have hε' : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have key : ∃ C' : GammaLinkCircle L, Δ.suspStructure.IsApexLink x C' ∧ C'.HasType .btzPast := by
    rw [h2] at hx
    rcases hx with rfl | rfl
    · exact ⟨C, hN, hC⟩
    · exact ⟨C.antipode, hS, hC'⟩
  refine ⟨key, ?_⟩
  obtain ⟨C', hx', hC''⟩ := key
  exact ⟨sink_btzPast hx' hC'' hε', exists_pastEnd_btzPast hx' hC'' hε', fun p =>
    ⟨pastEnd_of_mem_closure_btzPast hx' hC'' hε', notMem_closure_future_btzPast hx' hC'' hε'⟩⟩

end Instances

end LeafSink

end GX
