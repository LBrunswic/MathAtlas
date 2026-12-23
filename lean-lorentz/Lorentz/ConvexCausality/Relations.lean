import Lorentz.GaussLemma
import Lorentz.GloballyHyperbolic
import Causal.StrongCausalityCriteria

/-!
# The causality of a convex neighbourhood

O'Neill Ch. 14, Lemma 2; the hub has no copy of the book, the number is from memory.

`V` is an open set of `M`, convex for the geodesics of a C² metric (`Metric.IsConvexNormal g m V w`), and
`w x y` is the initial velocity of the geodesic of `V` from `x` to `y`. Everything is read off `w`.

* `Metric.IsConvexNormal.lt_iff`: **`x ≪_V y` if and only if `w x y` is timelike and future-directed**.
  `Metric.IsConvexNormal.le_iff`: **`x ≤_V y` if and only if `y = x` or `w x y` is causal and
  future-directed**. `Metric.IsConvexNormal.le_iff_nonpos`: the same by two closed conditions. The past
  forms are `lt_iff_past` and `le_iff_past`.
* The same on the **spacetime `V`**, with the metric `g.restrict V` and the orientation `τ.restrict V`:
  `Metric.IsConvexNormal.restrict_lt_iff`, `Metric.IsConvexNormal.restrict_le_iff`.
* `Metric.IsConvexNormal.isClosed_le`: **`≤_V` is closed in `V × V`**; `isClosed_Jplus`, `isClosed_Jminus`.
* `Metric.IsConvexNormal.isCausal`, `Metric.IsConvexNormal.stronglyCausal`: the spacetime `V` is **causal**
  and **strongly causal**. `Metric.IsConvexNormal.eq_of_le_of_le`,
  `Metric.IsConvexNormal.stronglyCausalOn`: the same for `τ.causality` on the open `V`
  (`Causal.Causality.StronglyCausalOn`). `Metric.causality_locallyStronglyCausal`: so a C² metric is
  locally strongly causal (ladder `locally_strongly_causal`).
* `Metric.IsConvexNormal.noCausalEndpoint`: `J^±_V(x) ≠ {x}` (`Causal.Causality.NoCausalEndpoint`), hence
  `Metric.causality_noCausalEndpoint` on `M`.
* `Metric.IsConvexNormal.forall_notMem_of_isCompact`: an inextensible causal curve of `V` is eventually
  outside every compact subset of `V`, in the future and in the past; `exists_notMem_of_isCompact`.
* `Metric.IsConvexNormal.isArc_of_lt`: **short geodesics are timelike arcs**: for `x ≪_V y` the geodesic
  `t ↦ exp (t w x y)` is a future-directed timelike arc of `V` from `x` to `y`; `lt_exp_smul`,
  `chronalCurveOn_of_lt`: it is chronal, hence a chronal curve of ETT. `isArc_of_le` for the causal case.
  `continuousOn_exp_smul`: it depends continuously on `(x, y, t)`.
* `Metric.IsConvexNormal.nestedLocal_facts`: the hypotheses of T-abs-inextensible-nested-local for `V`,
  in one statement. `Metric.exists_nestedLocal_nhds`: every point has such a `V`, in every neighbourhood;
  `Metric.exists_nestedLocal_nhds_toSubtype` with lean-causal's `(τ.causality.restrict V).toSubtype`.
  `Metric.IsConvexNormal.inextensibleNestedOn_restrict`: their use on `V`.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `g` of class C², `M` of class C³, `M` Hausdorff | ✓ carried |
| `E` finite-dimensional | ⚠ weakened to `g.IsStrong` for `≪_V` and for the arcs; ✓ carried for `≤_V`, whose proof uses push-up, and for what follows from it |
| `V` with `IsConvexNormal g m V w` | ✓ carried, `m ≠ 0` |
| second countable, connected | ⚠ weakened: not used |

## SCOPE (disclosed)

* `V` itself need not be globally hyperbolic (`Lorentz.disc_not_globallyHyperbolic`), nor causally convex
  in `M`. Smaller convex sets that are globally hyperbolic are in `ConvexCausality.GloballyHyperbolic`.
* `≤` is that of piecewise C¹ causal curves (docs/DESIGN.md, § 4).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The multiplication of a tangent vector by a real number is continuous on `TM`. -/
theorem continuous_smul_tangentBundle [IsManifold 𝓘(ℝ, E) 1 M] :
    Continuous fun q : TangentBundle 𝓘(ℝ, E) M × ℝ ↦
      (⟨q.1.1, q.2 • q.1.2⟩ : TangentBundle 𝓘(ℝ, E) M) := by
  have hp : Continuous fun q : TangentBundle 𝓘(ℝ, E) M × ℝ ↦ q.1.1 :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) (M := M))).comp continuous_fst
  rw [continuous_iff_continuousAt]
  intro q₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hp.continuousAt, ?_⟩
  set T := trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := M)) q₀.1.1
  have h1 : ContinuousAt (fun q : TangentBundle 𝓘(ℝ, E) M × ℝ ↦ q.2 • (T q.1).2) q₀ :=
    continuousAt_snd.smul ((FiberBundle.continuousAt_totalSpace E _).1
      continuousAt_fst).2
  refine h1.congr ?_
  filter_upwards [hp.continuousAt.preimage_mem_nhds (T.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' q₀.1.1))] with q hq
  exact ((T.linear ℝ hq).map_smul q.2 q.1.2).symm

/-! ### The spacetime `V` and the open set `V` -/

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g) {V : Opens M}

/-- `≤` on the whole spacetime `V` is `≤_V`. -/
theorem restrict_le_top_iff (x y : V) :
    (τ.restrict V).causality.le ⊤ x y ↔ τ.causality.le V x.1 y.1 := by
  have h := τ.restrict_precausality_le_iff (W := V) ⊤ x y
  rwa [show Causal.imageOpens (⊤ : Opens V) = V from Opens.ext (by
    simp [Causal.imageOpens])] at h

/-- `≪` on the whole spacetime `V` is `≪_V`. -/
theorem restrict_lt_top_iff (x y : V) :
    (τ.restrict V).causality.lt ⊤ x y ↔ τ.causality.lt V x.1 y.1 := by
  have h := τ.restrict_precausality_lt_iff (W := V) ⊤ x y
  rwa [show Causal.imageOpens (⊤ : Opens V) = V from Opens.ext (by
    simp [Causal.imageOpens])] at h

/-- **Strong causality of the spacetime `V`** is `StronglyCausalOn V` for the causality of `M`. -/
theorem restrict_stronglyCausal_iff :
    (τ.restrict V).causality.StronglyCausal ↔ τ.causality.StronglyCausalOn V := by
  constructor
  · intro h p hp U hU
    obtain ⟨N, hN, hNU, -, hc⟩ := h ⟨p, hp⟩ (Subtype.val ⁻¹' U)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
    refine ⟨Subtype.val '' N, V.isOpen.isOpenMap_subtype_val.image_mem_nhds hN,
      image_subset_iff.2 hNU, ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩; exact x.2
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z hz
      rw [Causal.Causality.mem_diamond] at hz
      have hzV : z ∈ V := τ.causality.le_mem_right hz.1
      exact ⟨⟨z, hzV⟩, hc a ha b hb (Causal.Causality.mem_diamond.2
        ⟨(τ.restrict_le_top_iff a ⟨z, hzV⟩).2 hz.1, (τ.restrict_le_top_iff ⟨z, hzV⟩ b).2 hz.2⟩), rfl⟩
  · intro h p U hU
    obtain ⟨U', hU', hsub⟩ := (mem_nhds_subtype _ _ _).1 hU
    obtain ⟨N, hN, hNU, hc⟩ := h p.1 p.2 U' hU'
    refine ⟨Subtype.val ⁻¹' N, continuous_subtype_val.continuousAt.preimage_mem_nhds hN,
      (preimage_mono hNU).trans hsub, fun _ _ ↦ trivial, fun a ha b hb z hz ↦ ?_⟩
    rw [Causal.Causality.mem_diamond, restrict_le_top_iff, restrict_le_top_iff] at hz
    exact hc.2 a.1 ha b.1 hb (Causal.Causality.mem_diamond.2 hz)

end TimeOrientation

namespace Metric

variable {g : Metric E M} {τ : TimeOrientation g} {m : ℕ∞ω} {V : Opens M}
  {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {x y z : M}

/-- « Causal and future-directed, or zero » by two closed conditions. -/
theorem zero_or_isFutureCausal_iff {x : M} (v : TangentSpace 𝓘(ℝ, E) x) :
    v = 0 ∨ τ.IsFutureCausal v ↔ g.val x v v ≤ 0 ∧ g.val x (τ.field x) v ≤ 0 := by
  constructor
  · rintro (rfl | hv)
    · constructor <;> simp
    · exact ⟨hv.1.2, le_of_lt hv.2⟩
  · rintro ⟨h1, h2⟩
    rcases eq_or_ne v 0 with h0 | h0
    · exact .inl h0
    · have hc : g.IsCausalVector v := ⟨h0, h1⟩
      exact .inr ⟨hc, lt_of_le_of_ne h2 (τ.val_field_ne_zero hc)⟩

namespace IsConvexNormal

/-! ### The relations -/

section Strong

variable [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] in
/-- `w x y = 0` only on the diagonal. -/
theorem eq_zero_iff (h : g.IsConvexNormal m V w) (hx : x ∈ V) (hy : y ∈ V) : w x y = 0 ↔ y = x :=
  ⟨fun h1 ↦ h.injOn hx hy hx (h1.trans (h.self hx).symm), fun h1 ↦ by rw [h1]; exact h.self hx⟩

/-- **`x ≪_V y` if and only if `w x y` is timelike and future-directed.** -/
theorem lt_iff (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (hx : x ∈ V)
    (hy : y ∈ V) : τ.causality.lt V x y ↔ τ.IsFutureTimelike (w x y) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h.exists_isNormalNbhd hm hx
  rw [h1.lt_iff hg h2 h3 hy, h4 y hy]

/-- **`y ≪_V x` if and only if `-w x y` is timelike and future-directed.** -/
theorem lt_iff_past (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (hx : x ∈ V)
    (hy : y ∈ V) : τ.causality.lt V y x ↔ τ.IsFutureTimelike (-w x y) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h.exists_isNormalNbhd hm hx
  rw [h1.lt_iff_past hg h2 h3 hy, h4 y hy]
  rfl

/-- **A geodesic of `V` with a timelike future-directed initial velocity is a timelike arc**, `x ≪_V y`
being read off its ends: `t ↦ exp (t w x y)` goes from `x` to `y` in `V`. -/
theorem isArc_of_lt (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hxy : τ.causality.lt V x y) :
    TimeOrientation.IsArc (fun v ↦ τ.IsFutureTimelike v) V
      (fun t : ℝ ↦ g.exp ⟨x, t • w x y⟩) x y := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hx : x ∈ V := τ.causality.lt_mem_left hxy
  have hy : y ∈ V := τ.causality.lt_mem_right hxy
  obtain ⟨h1, h2, h3⟩ := h.isGeodesicOn hg hx hy
  exact ⟨(h1.contMDiffOn (hg.of_le (by norm_num)) uniqueDiffOn_Icc_zero_one).of_le (by norm_num),
    h.exp_smul_mem x hx y hy, fun t ht ↦ isFutureTimelike_exp_smul hg (h.exp_eq x hx y hy).1
      ((h.lt_iff hm hg hx hy).1 hxy) ht, h2, h3⟩

/-- The geodesic from `x` to `y` is a chronal curve of ETT, for `x ≪_V y`. -/
theorem chronalCurveOn_of_lt (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hxy : τ.causality.lt V x y) :
    τ.causality.ChronalCurveOn V (fun t : ℝ ↦ g.exp ⟨x, t • w x y⟩) 0 1 :=
  (h.isArc_of_lt hm hg hxy).chronalCurveOn

/-- Two points of the geodesic from `x` to `y` are in the relation `≪_V`, in the order of the times. -/
theorem lt_exp_smul (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hxy : τ.causality.lt V x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    τ.causality.lt V (g.exp ⟨x, s • w x y⟩) (g.exp ⟨x, t • w x y⟩) :=
  (h.chronalCurveOn_of_lt hm hg hxy).lt_of_lt hs hst ht

/-- **The geodesic between two points of `V` depends continuously on its ends and on the time.** -/
theorem continuousOn_exp_smul (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    ContinuousOn (fun q : (M × M) × ℝ ↦ g.exp ⟨q.1.1, q.2 • w q.1.1 q.1.2⟩)
      (((V : Set M) ×ˢ (V : Set M)) ×ˢ Icc 0 1) := by
  have h1 : ContinuousOn (fun q : (M × M) × ℝ ↦
      (⟨q.1.1, q.2 • w q.1.1 q.1.2⟩ : TangentBundle 𝓘(ℝ, E) M))
        (((V : Set M) ×ˢ (V : Set M)) ×ˢ Icc 0 1) :=
    continuous_smul_tangentBundle.comp_continuousOn
      ((h.contMDiffOn.continuousOn.comp continuousOn_fst fun _ hq ↦ hq.1).prodMk continuousOn_snd)
  exact (contMDiffOn_exp (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num)
    hg).continuousOn.comp h1 fun q hq ↦
      smul_mem_expDomain hg (h.exp_eq _ hq.1.1 _ hq.1.2).1 hq.2

end Strong

section Finite

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]

/-- **`x ≤_V y` if and only if `y = x` or `w x y` is causal and future-directed.** -/
theorem le_iff (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (hx : x ∈ V)
    (hy : y ∈ V) : τ.causality.le V x y ↔ y = x ∨ τ.IsFutureCausal (w x y) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h.exists_isNormalNbhd hm hx
  rw [h1.le_iff hg h2 h3 hy, h4 y hy]

/-- **`y ≤_V x` if and only if `y = x` or `-w x y` is causal and future-directed.** -/
theorem le_iff_past (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (hx : x ∈ V)
    (hy : y ∈ V) : τ.causality.le V y x ↔ y = x ∨ τ.IsFutureCausal (-w x y) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h.exists_isNormalNbhd hm hx
  rw [h1.le_iff_past hg h2 h3 hy, h4 y hy]
  rfl

/-- `≤_V` by two closed conditions on `w x y`. -/
theorem le_iff_nonpos (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (hx : x ∈ V)
    (hy : y ∈ V) : τ.causality.le V x y ↔
      g.val x (w x y) (w x y) ≤ 0 ∧ g.val x (τ.field x) (w x y) ≤ 0 := by
  rw [h.le_iff hm hg hx hy, ← h.eq_zero_iff hx hy, zero_or_isFutureCausal_iff]

/-- **`≪` of the spacetime `V`.** -/
theorem restrict_lt_iff (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (x y : V) :
    (τ.restrict V).causality.lt ⊤ x y ↔ τ.IsFutureTimelike (w x.1 y.1) :=
  (τ.restrict_lt_top_iff x y).trans (h.lt_iff hm hg x.2 y.2)

/-- **`≤` of the spacetime `V`.** -/
theorem restrict_le_iff (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (x y : V) :
    (τ.restrict V).causality.le ⊤ x y ↔ y = x ∨ τ.IsFutureCausal (w x.1 y.1) :=
  (τ.restrict_le_top_iff x y).trans ((h.le_iff hm hg x.2 y.2).trans (or_congr_left Subtype.ext_iff.symm))

/-- The geodesic from `x` to `y`, for `x ≤_V y` and `x ≠ y`, is a future-directed causal arc of `V`. -/
theorem isArc_of_le (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hxy : τ.causality.le V x y) (hne : y ≠ x) :
    TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V
      (fun t : ℝ ↦ g.exp ⟨x, t • w x y⟩) x y := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hx : x ∈ V := τ.causality.le_mem_left hxy
  have hy : y ∈ V := τ.causality.le_mem_right hxy
  obtain ⟨h1, h2, h3⟩ := h.isGeodesicOn hg hx hy
  exact ⟨(h1.contMDiffOn (hg.of_le (by norm_num)) uniqueDiffOn_Icc_zero_one).of_le (by norm_num),
    h.exp_smul_mem x hx y hy, fun t ht ↦ isFutureCausal_exp_smul hg (h.exp_eq x hx y hy).1
      (((h.le_iff hm hg hx hy).1 hxy).resolve_left hne) ht, h2, h3⟩

/-! ### Closedness -/

/-- **`≤_V` is closed in `V × V`.** -/
theorem isClosed_le (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    IsClosed {p : V × V | (τ.restrict V).causality.le ⊤ p.1 p.2} := by
  have h1 : Continuous fun p : V × V ↦ (⟨p.1.1, w p.1.1 p.2.1⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    h.contMDiffOn.continuousOn.comp_continuous
      (by fun_prop : Continuous fun p : V × V ↦ (p.1.1, p.2.1)) fun p ↦ ⟨p.1.2, p.2.2⟩
  have h2 : {p : V × V | (τ.restrict V).causality.le ⊤ p.1 p.2} =
      {p | g.val p.1.1 (w p.1.1 p.2.1) (w p.1.1 p.2.1) ≤ 0} ∩
        {p | g.val p.1.1 (τ.field p.1.1) (w p.1.1 p.2.1) ≤ 0} := by
    ext p
    exact (τ.restrict_le_top_iff p.1 p.2).trans (h.le_iff_nonpos hm hg p.1.2 p.2.2)
  rw [h2]
  exact (_root_.isClosed_le (g.continuous_val_self.comp h1) continuous_const).inter
    (_root_.isClosed_le (τ.continuous_val_field.comp h1) continuous_const)

/-- `≤_V` is closed: a limit in `V × V` of pairs `x_n ≤_V y_n` is such a pair. -/
theorem le_of_mem_closure (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hx : x ∈ V) (hy : y ∈ V)
    (hxy : (x, y) ∈ closure {p : M × M | τ.causality.le V p.1 p.2}) : τ.causality.le V x y := by
  have h1 := (h.isClosed_le (τ := τ) hm hg)
  rw [← τ.restrict_le_top_iff ⟨x, hx⟩ ⟨y, hy⟩]
  refine h1.closure_subset (?_ : ((⟨x, hx⟩, ⟨y, hy⟩) : V × V) ∈ _)
  have h2 : IsInducing (Prod.map Subtype.val Subtype.val : V × V → M × M) :=
    IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
  rw [h2.closure_eq_preimage_closure_image]
  refine closure_mono ?_ hxy
  rintro ⟨a, b⟩ hab
  exact ⟨(⟨a, τ.causality.le_mem_left hab⟩, ⟨b, τ.causality.le_mem_right hab⟩),
    (τ.restrict_le_top_iff _ _).2 hab, rfl⟩

/-- **`J⁺_V(x)` is closed in `V`.** -/
theorem isClosed_Jplus (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (x : V) :
    IsClosed ((τ.restrict V).causality.Jplus ⊤ {x}) := by
  have h1 := (h.isClosed_le (τ := τ) hm hg).preimage (by fun_prop : Continuous fun y : V ↦ (x, y))
  convert h1 using 1
  ext y
  exact Causal.Precausality.mem_Jplus_singleton

/-- **`J⁻_V(x)` is closed in `V`.** -/
theorem isClosed_Jminus (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (x : V) :
    IsClosed ((τ.restrict V).causality.Jminus ⊤ {x}) := by
  have h1 := (h.isClosed_le (τ := τ) hm hg).preimage (by fun_prop : Continuous fun y : V ↦ (y, x))
  convert h1 using 1
  ext y
  exact Causal.Precausality.mem_Jminus_singleton

/-! ### Causal, strongly causal -/

/-- **`≤_V` is antisymmetric.** -/
theorem eq_of_le_of_le (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hxy : τ.causality.le V x y) (hyx : τ.causality.le V y x) : x = y := by
  have hx : x ∈ V := τ.causality.le_mem_left hxy
  have hy : y ∈ V := τ.causality.le_mem_right hxy
  rcases (h.le_iff hm hg hx hy).1 hxy with h1 | h1
  · exact h1.symm
  rcases (h.le_iff_past hm hg hx hy).1 hyx with h2 | h2
  · exact h2.symm
  have h3 := h2.2
  rw [map_neg] at h3
  linarith [h1.2]

/-- **The spacetime `V` is causal** (ladder `is_causal`). -/
theorem isCausal (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    (τ.restrict V).causality.IsCausal := fun x y hxy hyx ↦
  Subtype.ext (h.eq_of_le_of_le hm hg ((τ.restrict_le_top_iff x y).1 hxy)
    ((τ.restrict_le_top_iff y x).1 hyx))

/-- **The spacetime `V` is strongly causal** (ladder `strongly_causal`). -/
theorem stronglyCausal (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    (τ.restrict V).causality.StronglyCausal := by
  haveI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  haveI : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  exact Causal.Causality.stronglyCausal_of_isClosed_le (τ.restrict V).causality_causallyArcConnected
    (h.isCausal hm hg) (h.isClosed_le hm hg)

/-- **`V` is strongly causal** as an open set of `M` (`Causal.Causality.StronglyCausalOn`). -/
theorem stronglyCausalOn (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    τ.causality.StronglyCausalOn V :=
  τ.restrict_stronglyCausal_iff.1 (h.stronglyCausal hm hg)

/-- No point of `V` is in its own chronological future. -/
theorem not_lt_self (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    ¬ τ.causality.lt V x x := fun h1 ↦ by
  have hx : x ∈ V := τ.causality.lt_mem_left h1
  have h2 := ((h.lt_iff hm hg hx hx).1 h1).1
  rw [h.self hx] at h2
  exact h2.isCausalVector.1 rfl

/-- **The spacetime `V` has no causal end point** (`Causal.Causality.NoCausalEndpoint`): `J^±_V(x) ≠ {x}`. -/
theorem noCausalEndpoint (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) :
    (τ.restrict V).causality.NoCausalEndpoint := by
  constructor
  · rw [Causal.Causality.noPastEndpoint_iff]
    intro x
    obtain ⟨p, -, hp⟩ := (τ.restrict V).causality_chronalPastNeighbours ⊤ x trivial
    refine ⟨p, ?_, (τ.restrict V).causality.le_of_lt hp⟩
    rintro rfl
    exact h.not_lt_self (τ := τ) hm hg ((τ.restrict_lt_top_iff _ _).1 hp)
  · rw [Causal.Causality.noFutureEndpoint_iff]
    intro x
    obtain ⟨p, -, hp⟩ := (τ.restrict V).causality_chronalFutureNeighbours ⊤ x trivial
    refine ⟨p, ?_, (τ.restrict V).causality.le_of_lt hp⟩
    rintro rfl
    exact h.not_lt_self (τ := τ) hm hg ((τ.restrict_lt_top_iff _ _).1 hp)

/-! ### Curves of `V` -/

/-- **An inextensible causal curve of `V` is not imprisoned**: it is eventually outside every compact subset
of `V`, at both ends. -/
theorem forall_notMem_of_isCompact (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    {I : Set ℝ} {c : ℝ → V} (hc : (τ.restrict V).causality.Inextensible ⊤ I c) {K : Set V}
    (hK : IsCompact K) :
    (∃ t₁ ∈ I, ∀ t ∈ I, t₁ ≤ t → c t ∉ K) ∧ ∃ t₁ ∈ I, ∀ t ∈ I, t ≤ t₁ → c t ∉ K :=
  hc.forall_notMem_of_isCompact (τ.restrict V).causality_causallyArcConnected (h.isCausal hm hg)
    (h.stronglyCausal hm hg) (h.isClosed_Jplus hm hg) (h.isClosed_Jminus hm hg)
    (h.noCausalEndpoint hm hg).1 (h.noCausalEndpoint hm hg).2 hK

/-- An inextensible causal curve of `V` leaves every compact subset of `V`, after and before each of its
times. Corollary of `forall_notMem_of_isCompact`. -/
theorem exists_notMem_of_isCompact (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    {I : Set ℝ} {c : ℝ → V} (hc : (τ.restrict V).causality.Inextensible ⊤ I c) {K : Set V}
    (hK : IsCompact K) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    (∃ t ∈ I, t₀ ≤ t ∧ c t ∉ K) ∧ ∃ t ∈ I, t ≤ t₀ ∧ c t ∉ K :=
  hc.exists_notMem_of_isCompact (τ.restrict V).causality_causallyArcConnected (h.isCausal hm hg)
    (h.stronglyCausal hm hg) (h.isClosed_Jplus hm hg) (h.isClosed_Jminus hm hg)
    (h.noCausalEndpoint hm hg).1 (h.noCausalEndpoint hm hg).2 hK ht₀

/-- **The hypotheses of T-abs-inextensible-nested-local on `V`**: causally arc-connected, causal, strongly
causal, `J^±_V(x)` closed and different from `{x}`. -/
theorem nestedLocal_facts (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (τ : TimeOrientation g) :
    (τ.restrict V).causality.CausallyArcConnected ∧ (τ.restrict V).causality.IsCausal ∧
      (τ.restrict V).causality.StronglyCausal ∧
      (∀ x, IsClosed ((τ.restrict V).causality.Jplus ⊤ {x})) ∧
      (∀ x, IsClosed ((τ.restrict V).causality.Jminus ⊤ {x})) ∧
      (∀ x, (τ.restrict V).causality.Jminus ⊤ {x} ≠ {x}) ∧
      ∀ x, (τ.restrict V).causality.Jplus ⊤ {x} ≠ {x} :=
  ⟨(τ.restrict V).causality_causallyArcConnected, h.isCausal hm hg, h.stronglyCausal hm hg,
    h.isClosed_Jplus hm hg, h.isClosed_Jminus hm hg, (h.noCausalEndpoint hm hg).1,
    (h.noCausalEndpoint hm hg).2⟩

/-- **Inextensibility is nested on `V`**: if the causal curves of `V` for `g` are causal curves of a
causality `C'` of `V`, then so are the inextensible ones. -/
theorem inextensibleNestedOn_restrict (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    {C' : Causal.Causality V} (hnest : Causal.Causality.CurveNestedOn (τ.restrict V).causality C' ⊤) :
    Causal.Causality.InextensibleNestedOn (τ.restrict V).causality C' ⊤ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.nestedLocal_facts hm hg τ
  exact Causal.Causality.inextensibleNestedOn_top hnest h1 h2 h3 h4 h5 h6 h7

end Finite

end IsConvexNormal

section Existence

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]

/-- **A C² metric is locally strongly causal** (ladder `locally_strongly_causal`), and `M` need not be
strongly causal. Continuity is enough: `TimeOrientation.causality_locallyStronglyCausal` (`Lorentz.C0ConeSandwich`). -/
theorem causality_locallyStronglyCausal (hg : g.IsCkMetric 2) (τ : TimeOrientation g) :
    τ.causality.LocallyStronglyCausal := fun p ↦ by
  obtain ⟨V, -, hp, -, w, h⟩ := exists_isConvexNormal (m := 1) one_ne_zero (n := 2) (k := 3)
    (by norm_num) (by norm_num) hg (x₀ := p) univ_mem
  exact ⟨⟨V, h.isOpen⟩, hp, IsConvexNormal.stronglyCausalOn (V := ⟨V, h.isOpen⟩) (m := 1) one_ne_zero h hg⟩

/-- **A C² metric has no causal end point** (`Causal.Causality.NoCausalEndpoint`): `J^±(x) ≠ {x}`.
`M` need not be connected nor causal. -/
theorem causality_noCausalEndpoint (hg : g.IsCkMetric 2) (τ : TimeOrientation g) :
    τ.causality.NoCausalEndpoint := by
  have key : ∀ p : M, (∃ y, y ≠ p ∧ τ.causality.le ⊤ p y) ∧ ∃ y, y ≠ p ∧ τ.causality.le ⊤ y p := by
    intro p
    obtain ⟨V, -, hp, -, w, h⟩ := exists_isConvexNormal (m := 1) one_ne_zero (n := 2) (k := 3)
      (by norm_num) (by norm_num) hg (x₀ := p) univ_mem
    have h1 := IsConvexNormal.noCausalEndpoint (V := ⟨V, h.isOpen⟩) (m := 1) (τ := τ) one_ne_zero h hg
    obtain ⟨y, hy, hy'⟩ := Causal.Causality.noFutureEndpoint_iff.1 h1.2 ⟨p, hp⟩
    obtain ⟨z, hz, hz'⟩ := Causal.Causality.noPastEndpoint_iff.1 h1.1 ⟨p, hp⟩
    exact ⟨⟨y, fun h ↦ hy (Subtype.ext h),
      τ.causality.le_mono le_top ((τ.restrict_le_top_iff _ _).1 hy')⟩, z, fun h ↦ hz (Subtype.ext h),
      τ.causality.le_mono le_top ((τ.restrict_le_top_iff _ _).1 hz')⟩
  exact ⟨Causal.Causality.noPastEndpoint_iff.2 fun p ↦ (key p).2,
    Causal.Causality.noFutureEndpoint_iff.2 fun p ↦ (key p).1⟩

/-- **Every point has arbitrarily small open neighbourhoods with the hypotheses of
T-abs-inextensible-nested-local.** -/
theorem exists_nestedLocal_nhds (hg : g.IsCkMetric 2) (τ : TimeOrientation g) (p : M) {U : Set M}
    (hU : U ∈ 𝓝 p) : ∃ V : Opens M, p ∈ V ∧ (V : Set M) ⊆ U ∧
      (τ.restrict V).causality.CausallyArcConnected ∧ (τ.restrict V).causality.IsCausal ∧
      (τ.restrict V).causality.StronglyCausal ∧
      (∀ x, IsClosed ((τ.restrict V).causality.Jplus ⊤ {x})) ∧
      (∀ x, IsClosed ((τ.restrict V).causality.Jminus ⊤ {x})) ∧
      (∀ x, (τ.restrict V).causality.Jminus ⊤ {x} ≠ {x}) ∧
      ∀ x, (τ.restrict V).causality.Jplus ⊤ {x} ≠ {x} := by
  obtain ⟨V, hVU, hp, -, w, h⟩ := exists_isConvexNormal (m := 1) one_ne_zero (n := 2) (k := 3)
    (by norm_num) (by norm_num) hg hU
  exact ⟨⟨V, h.isOpen⟩, hp, hVU, IsConvexNormal.nestedLocal_facts (V := ⟨V, h.isOpen⟩) (m := 1)
    one_ne_zero h hg τ⟩

/-- `exists_nestedLocal_nhds` for the causality of `M` restricted to `V` in lean-causal's sense. -/
theorem exists_nestedLocal_nhds_toSubtype (hg : g.IsCkMetric 2) (τ : TimeOrientation g) (p : M) {U : Set M}
    (hU : U ∈ 𝓝 p) : ∃ V : Opens M, p ∈ V ∧ (V : Set M) ⊆ U ∧
      (τ.causality.restrict V).toSubtype.CausallyArcConnected ∧
      (τ.causality.restrict V).toSubtype.IsCausal ∧ (τ.causality.restrict V).toSubtype.StronglyCausal ∧
      (∀ x, IsClosed ((τ.causality.restrict V).toSubtype.Jplus ⊤ {x})) ∧
      (∀ x, IsClosed ((τ.causality.restrict V).toSubtype.Jminus ⊤ {x})) ∧
      (∀ x, (τ.causality.restrict V).toSubtype.Jminus ⊤ {x} ≠ {x}) ∧
      ∀ x, (τ.causality.restrict V).toSubtype.Jplus ⊤ {x} ≠ {x} := by
  simp only [← TimeOrientation.restrict_causality]
  exact exists_nestedLocal_nhds hg τ p hU

end Existence

end Metric

end Lorentz
