import Causal.CauchyClosedOrder.Step
import Causal.GerochClosedOnly
import Causal.StrongCausalityCriteria

/-!
# A Cauchy surface closes the causal relation: in the Geroch theorem, causal is enough

ETT programme, layer 1 (T-abs-cauchy-closed-order). Cited, **not marked**: `theo:geroch` —
`ETT.tex:1256`, whose hypothesis « locally causally convex » is weakened here to « causal ». The form
the author ruled (DEC-148) is `geroch_of_locallyClosedLe` (`GerochClosedOnly`), which `geroch_of_isCausal`
implies. The printed hypothesis is not an error: less suffices.

> Assume moreover that $M$ is tarentin, causally arc-connected and locally causally convex [...]
> the following are equivalent: (i) $M$ is globally hyperbolic; (ii) $M$ admits a Cauchy time
> function; (iii) $M$ admits a Cauchy hypersurface.

## What is proved

`M` is metrizable, locally compact and second countable; `C` is causal and causally arc-connected; `≤`
is closed near every point, in the sense of `LocalLimitsLe` below; `S` is a Cauchy surface.

* `IsCauchySurface.isClosed_le_of_isClosed`: if `J^±(S)` are closed, then **`≤_M` is closed**.
* `IsCauchySurface.isClosed_le_of_tarentin`: the same for a tarentin `M`, where `J^±(S)` are closed.
* `IsCauchySurface.stronglyCausal_of_localLimitsLe`,
  `IsCauchySurface.globallyHyperbolic_of_localLimitsLe`: then `M` is strongly causal and globally
  hyperbolic; `globallyHyperbolic_of_isClosed_of_isCausal`, without tarentin, when `J^±(S)` are closed.
* `geroch_of_isCausal`: (i) ⇔ (ii) ⇔ « causal, and (iii) », under the hypotheses of `theo:geroch`
  without « locally causally convex », and local causal closedness. (ii) gives causality by itself,
  because its time function increases strictly along `≤` (DEC-15).
* `IsCauchySurface.tfae_closed_near`: **the readings of DEC-148 are equivalent here**, with no strong
  causality assumed; each is equivalent to `≤_M` closed.

## Which local closedness

`LocalLimitsLe`: every point is in an open `U` such that a limit in `U × U` of pairs related *in `U`* is
related *in `M`*. Both readings of DEC-148 imply it, with no other hypothesis: `≤_M` closed near every
point (`LocallyClosedLe.localLimitsLe`), and one `U ∋ p` with `≤_U` closed in `U × U`
(`localLimitsLe_of_forall_exists_closedOn`). Without strong causality and without a Cauchy surface with
`J^±(S)` closed, the first can fail where the second holds (SCOPE): it also speaks of the curves that
leave `U` and come back.

## The argument

Let `(x, w)` be a limit of related pairs, with `x ≰ w`. The curves cannot stay in a small compact
neighbourhood of `w`, so their last exits have a limit `z ≤ w` on its frontier, and `(x, z)` is again
such a pair (`CauchyClosedOrder.exists_frontier_of_mem_closure`). This gives a strictly decreasing chain
without limit, which cannot stay in `J⁺(S)` (`exists_tendsto_of_chain_mem_Jplus`): so `w` may be taken
off `J⁺(S)`. Near `w` everything is then in `J⁻(S)`, and so is every `v` such that `(v, w)` is a limit
of related pairs. The dual chain, from `x`, is in `J⁻(S)`: a contradiction.

A causal, closed relation on a locally compact Hausdorff space is strongly causal
(`stronglyCausal_of_isClosed_le`).

## Hypothesis checklist (`geroch_of_isCausal`)

| `theo:geroch` | here |
|---|---|
| metrizable, locally compact; Hausdorff, second countable (`ETT.tex:255`) | ✓ carried |
| tarentin, causally arc-connected, `J^±(p) ≠ {p}`, the pair of measures | ✓ carried |
| locally causally convex | ⚠ weakened: causal, written in (iii); (i) and (ii) contain it |
| — | ⚠ strengthened, as ruled (DEC-148): `LocalLimitsLe`, weaker than its two readings |
| (ii) DEC-15; (iii) DEC-14 | ✓ carried |

## SCOPE (disclosed)

* **What cannot be dropped.** *Causal*, for strong causality and global
  hyperbolicity: the timelike circle, `S` a point, where `≤` is closed (`Causal.CauchyCausal.Instances`). *Local causal closedness*: chronological Minkowski space, strongly causal and not globally hyperbolic
  (`CausalScaffold.GerochCauchy`; `Causal.Model.GerochComplete` in the strict library). *Tarentin, or `J^±(S)` closed*, by hand, not in Lean: on the 2-torus foliated by lines of
  irrational slope, with `≤` the order of each line (`x ≤_U y` when the segment lies in `U`) and `≪`
  empty, a set `S` with one point on each line is a Cauchy surface; it is causal, causally arc-connected
  and `≤_U` is closed for `U` a small flow box, but `≤` is not closed and it is not strongly causal. Its
  diamonds are segments, so it is globally hyperbolic: whether (iii)⇒(i) can fail without tarentin is
  not settled.
* On that torus the two readings of DEC-148 differ: `≤_M` is closed near no point.
* The witness is the timelike line, with `≤` closed read from its formula.
* `causal_ladder` is not used: no node for a Cauchy surface, nor for local closedness.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter MeasureTheory GerochClosedOnly CauchyClosedOrder

universe u

namespace Causality

/-! ### Local closedness, in the weakest form used -/

section LocalLimits

variable {M : Type*} [TopologicalSpace M] {C : Causality M}

variable (C) in
/-- **Local limits are related**: every point is in an open `U` such that a pair of points of `U` which
is a limit of pairs related in `U` is related in `M`. Implied by both readings of DEC-148. -/
def LocalLimitsLe : Prop :=
  ∀ p : M, ∃ U : Opens M, p ∈ U ∧
    closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
      {z : M × M | C.le ⊤ z.1 z.2}

/-- From `≤_U` closed in `U × U`, for one open `U` around each point. -/
theorem localLimitsLe_of_forall_exists_closedOn
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2}) : C.LocalLimitsLe := fun p =>
  let ⟨U, hp, hU⟩ := hL p
  ⟨U, hp, fun _ hz => C.le_mono le_top (hU hz)⟩

/-- From `≤_M` closed near every point. -/
theorem LocallyClosedLe.localLimitsLe (hL : C.LocallyClosedLe) : C.LocalLimitsLe := fun p => by
  obtain ⟨W, hW, hWR⟩ := hL p
  refine ⟨⟨interior W, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hW, ?_⟩
  exact fun z hz => hWR ⟨closure_mono (fun y hy => C.le_mono le_top hy) hz.1,
    interior_subset hz.2.1, interior_subset hz.2.2⟩

/-- Time reversal. -/
theorem LocalLimitsLe.dual (hL : C.LocalLimitsLe) : C.dual.LocalLimitsLe := fun p => by
  obtain ⟨U, hp, hU⟩ := hL p
  refine ⟨U, hp, ?_⟩
  rintro ⟨a, b⟩ ⟨hcl, ha, hb⟩
  have h' : Prod.swap ((a, b) : M × M) ∈ closure {z : M × M | C.le U z.1 z.2} :=
    map_mem_closure continuous_swap hcl fun z hz => hz
  exact hU ⟨h', hb, ha⟩

theorem LocalLimitsLe.exists_isCompact [LocallyCompactSpace M] (hL : C.LocalLimitsLe) (p : M) :
    ∃ K ∈ 𝓝 p, IsCompact K ∧ GoodSet C K := by
  obtain ⟨U, hp, hU⟩ := hL p
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (U.isOpen.mem_nhds hp)
  exact ⟨K, hK, hKc, U, hKU, hU⟩

end LocalLimits

/-! ### `≤_M` is closed -/

section Closed

variable {M : Type*} [TopologicalSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [MetrizableSpace M] {C : Causality M} {S : Set M}

/-- If `(x, w)` is a limit of related pairs and `x ≰ w`, there is such a `w` off `J⁺(S)`. -/
theorem IsCauchySurface.exists_mem_closure_notMem_Jplus (hS : C.IsCauchySurface S)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hL : C.LocalLimitsLe) {x w : M}
    (hxw : (x, w) ∈ closure {z : M × M | C.le ⊤ z.1 z.2}) (hne : ¬ C.le ⊤ x w) :
    ∃ v, (x, v) ∈ closure {z : M × M | C.le ⊤ z.1 z.2} ∧ ¬ C.le ⊤ x v ∧ v ∉ C.Jplus ⊤ S := by
  obtain ⟨z, -, hzP, hzR, hzne, hzlim⟩ :=
    exists_antitone_chain_of_hereditary (R := {z : M × M | C.le ⊤ z.1 z.2}) (G := GoodSet C)
      GoodSet.mono hL.exists_isCompact
      (P := {v | (x, v) ∈ closure {z : M × M | C.le ⊤ z.1 z.2} ∧ ¬ C.le ⊤ x v})
      (fun y hy N hN hyN hG => exists_frontier_of_mem_closure hC hy.1 hy.2 hN hyN hG) ⟨hxw, hne⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨y, -, hy⟩ := exists_tendsto_of_chain_mem_Jplus hC hcaus hS hzR hzne
    fun k => hcon _ (hzP k).1 (hzP k).2
  exact hzlim y hy

/-- **A Cauchy surface closes the causal relation**, when `J^±(S)` are closed and local limits are
related. No strong causality, no tarentin. -/
theorem IsCauchySurface.isClosed_le_of_isClosed (hS : C.IsCauchySurface S)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hL : C.LocalLimitsLe)
    (hSp : IsClosed (C.Jplus ⊤ S)) (hSm : IsClosed (C.Jminus ⊤ S)) :
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} := by
  refine isClosed_of_closure_subset ?_
  rintro ⟨x, w₀⟩ hxw₀
  by_contra hne₀
  obtain ⟨w, hxw, hne, hwS⟩ := hS.exists_mem_closure_notMem_Jplus hC hcaus hL hxw₀ hne₀
  have hswap : Prod.swap (x, w) ∈ closure {z : M × M | C.dual.le ⊤ z.1 z.2} :=
    map_mem_closure continuous_swap hxw fun z hz => hz
  obtain ⟨v, hwv, -, hvS⟩ := IsCauchySurface.exists_mem_closure_notMem_Jplus (C := C.dual)
    (dual_isCauchySurfaceOn.2 hS) (dual_causallyArcConnectedOn.2 hC) (dual_isCausal.2 hcaus) hL.dual
    hswap hne
  -- near `w` every point is in `J⁻(S)`, so `v`, a limit of points below them, is too
  refine hvS (hSm.closure_subset (mem_closure_iff_nhds.2 fun N hN => ?_))
  obtain ⟨⟨b, a⟩, ⟨hb, ha⟩, hab⟩ := mem_closure_iff_nhds.1 hwv _
    (prod_mem_nhds (hSp.isOpen_compl.mem_nhds hwS) hN)
  obtain ⟨σ, hσ, hbσ⟩ := (hS.cover_of_t1_secondCountable b).resolve_left hb
  exact ⟨a, ha, σ, hσ, C.le_trans hab hbσ⟩

/-- **A Cauchy surface closes the causal relation** of a tarentin, causally arc-connected, causal
spacetime in which local limits are related. -/
theorem IsCauchySurface.isClosed_le_of_tarentin (hS : C.IsCauchySurface S) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hL : C.LocalLimitsLe) :
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} :=
  hS.isClosed_le_of_isClosed hC hcaus hL (hS.isClosed_Jplus_of_tarentin hT hC hcaus)
    (hS.isClosed_Jminus_of_tarentin hT hC hcaus)

/-- **Global hyperbolicity from a Cauchy surface with `J^±(S)` closed**, causal in place of strongly
causal, without tarentin. -/
theorem IsCauchySurface.globallyHyperbolic_of_isClosed_of_isCausal (hS : C.IsCauchySurface S)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hL : C.LocalLimitsLe)
    (hSp : IsClosed (C.Jplus ⊤ S)) (hSm : IsClosed (C.Jminus ⊤ S)) : C.GloballyHyperbolic :=
  have hle := hS.isClosed_le_of_isClosed hC hcaus hL hSp hSm
  hS.globallyHyperbolic_of_isClosed hC (stronglyCausal_of_isClosed_le hC hcaus hle)
    (locallyClosedLe_of_isClosed_le hle) hSp hSm

/-- **A causal, tarentin, causally arc-connected spacetime with a Cauchy surface is strongly causal**,
when local limits are related. -/
theorem IsCauchySurface.stronglyCausal_of_localLimitsLe (hS : C.IsCauchySurface S)
    (hT : C.Tarentin) (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hL : C.LocalLimitsLe) :
    C.StronglyCausal :=
  stronglyCausal_of_isClosed_le hC hcaus (hS.isClosed_le_of_tarentin hT hC hcaus hL)

/-- **`theo:geroch`, (iii)⇒(i), with causal in place of locally causally convex.** -/
theorem IsCauchySurface.globallyHyperbolic_of_localLimitsLe (hS : C.IsCauchySurface S)
    (hT : C.Tarentin) (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hL : C.LocalLimitsLe) :
    C.GloballyHyperbolic :=
  hS.globallyHyperbolic_of_isClosed_of_isCausal hC hcaus hL
    (hS.isClosed_Jplus_of_tarentin hT hC hcaus) (hS.isClosed_Jminus_of_tarentin hT hC hcaus)

/-- **The readings of DEC-148 are equivalent in the presence of a Cauchy surface**, on a tarentin,
causally arc-connected, causal spacetime: local limits are related; `≤_M` is closed near every point;
every point has an open `U` with `≤_U` closed in `U × U`; `≤_M` is closed. -/
theorem IsCauchySurface.tfae_closed_near (hS : C.IsCauchySurface S) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) :
    List.TFAE [C.LocalLimitsLe, C.LocallyClosedLe,
      ∀ p : M, ∃ U : Opens M, p ∈ U ∧
        closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
          {z : M × M | C.le U z.1 z.2},
      IsClosed {z : M × M | C.le ⊤ z.1 z.2}] := by
  tfae_have 1 → 4 := hS.isClosed_le_of_tarentin hT hC hcaus
  tfae_have 4 → 3 := fun h _ => ⟨⊤, trivial, fun _ hz => h.closure_subset hz.1⟩
  tfae_have 3 → 1 := localLimitsLe_of_forall_exists_closedOn
  tfae_have 4 → 2 := locallyClosedLe_of_isClosed_le
  tfae_have 2 → 1 := fun h => h.localLimitsLe
  tfae_finish

end Closed

/-! ### `theo:geroch` without strong causality -/

section Geroch

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-- **`theo:geroch`, (ii)⇒(iii), without strong causality** (`geroch_ii_imp_iii` asks for it and uses
causality only): a Cauchy time function strictly increasing along `≤` makes `M` causal, and its zero set
is a Cauchy surface. -/
theorem IsCauchyTimeFunction.isCausal_and_isCauchySurface [T1Space M] (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) {T : M → ℝ}
    (hT : C.IsCauchyTimeFunction T) (hstrict : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) :
    C.IsCausal ∧ C.IsCauchySurface (T ⁻¹' {0}) := by
  have hcaus : C.IsCausal := fun x y hxy hyx => by
    by_contra hne
    exact lt_asymm (hstrict x y hxy hne) (hstrict y x hyx (Ne.symm hne))
  refine ⟨hcaus, fun I c hc => ?_⟩
  obtain ⟨ψ, -, -, hψr, hcψ⟩ := hc.reparam hC hcaus hJm hJp
  obtain ⟨hbot, htop⟩ := hT.2 _ hcψ
  obtain ⟨s₁, hs₁⟩ := (hbot.eventually (eventually_le_atBot 0)).exists
  obtain ⟨s₂, hs₂⟩ := (htop.eventually (eventually_ge_atTop 0)).exists
  obtain ⟨s, hs⟩ := intermediate_value_univ s₁ s₂ (hT.1.continuous.comp hcψ.1.continuous)
    ⟨hs₁, hs₂⟩
  have hsI : ψ s ∈ I := hψr ▸ mem_range_self s
  have hs0 : T (c (ψ s)) = 0 := hs
  refine ⟨c (ψ s), ⟨⟨ψ s, hsI, rfl⟩, hs0⟩, ?_⟩
  rintro y ⟨⟨t, ht, rfl⟩, hy0⟩
  have hy0' : T (c t) = 0 := hy0
  by_contra hne
  rcases le_total (ψ s) t with h | h
  · have := hstrict _ _ (hc.1.le_of_le hsI ht h) (Ne.symm hne)
    linarith
  · have := hstrict _ _ (hc.1.le_of_le ht hsI h) hne
    linarith

/-- **`theo:geroch` with « causal » in place of « locally causally convex »**, and local causal
closedness (DEC-148) in its weakest form: (i) ⇔ (ii) ⇔ `M` is causal and has a Cauchy surface. -/
theorem geroch_of_isCausal [MetrizableSpace M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] {μp μm : Measure M} (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.AdmissibleFuture μp)
    (hμm : C.AdmissiblePast μm) (hL : C.LocalLimitsLe) :
    List.TFAE [C.GloballyHyperbolic,
      ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y,
      C.IsCausal ∧ ∃ S : Set M, C.IsCauchySurface S] := by
  tfae_have 1 → 2 := geroch_i_imp_ii hμp hμm hT hC hJm hJp
  tfae_have 2 → 3 := fun ⟨_, hT', hstrict⟩ =>
    let h := hT'.isCausal_and_isCauchySurface hC hJm hJp hstrict
    ⟨h.1, _, h.2⟩
  tfae_have 3 → 1 := fun ⟨hcaus, _, hS⟩ => hS.globallyHyperbolic_of_localLimitsLe hT hC hcaus hL
  tfae_finish

end Geroch

end Causality

/-- **The hypotheses are met together**: the timelike line, with `{0}` as Cauchy surface. No hypothesis
of `IsCauchySurface.globallyHyperbolic_of_localLimitsLe` is taken here from global hyperbolicity, except
through the library's proof that `{0}` is a Cauchy surface. -/
theorem timelikeLine_cauchyClosedOrder :
    timelikeLine.IsCauchySurface ({0} : Set ℝ) ∧ timelikeLine.Tarentin ∧
      timelikeLine.CausallyArcConnected ∧ timelikeLine.IsCausal ∧ timelikeLine.LocalLimitsLe ∧
      timelikeLine.StronglyCausal := by
  have hL : timelikeLine.LocalLimitsLe := by
    refine Causality.LocallyClosedLe.localLimitsLe (Causality.locallyClosedLe_of_isClosed_le ?_)
    have : {z : ℝ × ℝ | timelikeLine.le ⊤ z.1 z.2} = {z | z.1 ≤ z.2} := by
      ext z; simp [timelikeLine_le]
    rw [this]
    exact isClosed_le continuous_fst continuous_snd
  exact ⟨timelikeLine_isCauchySurface_zero, timelikeLine_tarentin, timelikeLine_causallyArcConnected,
    timelikeLine_isCausal, hL, timelikeLine_isCauchySurface_zero.stronglyCausal_of_localLimitsLe
      timelikeLine_tarentin timelikeLine_causallyArcConnected timelikeLine_isCausal hL⟩

end Causal
