import Lorentz.LipschitzPushUp
import Lorentz.OpenFields
import Causal.CBG.Geometry
import Causal.CurvesExtendSecondCountable
import Causal.Geroch
import Causal.LevinTimeFunction
import Causal.StronglyTarentin

/-!
# Global hyperbolicity of a continuous Lorentzian metric, and the A2 facts of the CBG geometry

Programme target `T-loc-c0-globally-hyperbolic` (layer 3, model `C0`). No label is marked. Source:
Sbierski (arXiv 1309.7591), Definition 2.1 (`mghddef:globally_hyperbolic_development_ghd`):

> A globally hyperbolic development (GHD) $(M,g,\iota)$ of initial data […] is a time oriented,
> globally hyperbolic Lorentzian manifold $(M,g)$ […] together with an embedding $\iota$ such that
> […] $\iota(\overline{M})$ is a Cauchy surface in $(M,g)$.

« Globally hyperbolic » is O'Neill's (*Semi-Riemannian geometry*, Def. 14.20): strongly causal, and
`J⁺(p) ∩ J⁻(q)` compact for `p < q`. ETT's `Causal.Causality.GloballyHyperbolic` asks causal in
place of strongly causal, and every diamond compact. For a time-oriented **continuous** metric:

1. **The two agree** on a Hausdorff manifold: `TimeOrientation.globallyHyperbolic_iff`,
   `globallyHyperbolic_iff_oNeill` (O'Neill's strong causality spelled out by causal curves, and
   only the pairs `p < q`). Consequences, as the ladder's definitions:
   `stronglyCausal_of_globallyHyperbolic`,
   `isClosed_le_of_globallyHyperbolic`, `hasTimeFunction_of_globallyHyperbolic`,
   `causality_curvesExtend`. A non-empty globally hyperbolic manifold is finite-dimensional
   (`finiteDimensional_of_globallyHyperbolic`).
2. **The facts at an empty singular set**, by name: `causality_stronglyTarentinFuture`,
   `causality_stronglyTarentinPastOff`, `causality_chronalPastEmptyOn`, `causality_kPastOn`,
   `causality_kPastDenseOn`. `causality_geometryFacts` collects, for a locally Lipschitz metric in
   finite dimension, the field `absolutelyMinimalOn` and the fields A2 of `Causal.CBG.Geometry` that
   name no Cauchy surface.
3. **Abstract theorems applied**: `alexandrovTopology_eq_of_globallyHyperbolic` (the Alexandrov
   topology is the manifold's), `not_forall_le_of_inextensible` (no inextensible causal curve is
   trapped), `isAcausal_of_isCauchySurface`, `causality_Kminus_subset_of_le`.

**Instances.** `minkowskiTime_globallyHyperbolic_iff`: `ℝ × F` is globally hyperbolic exactly when
`F` is finite-dimensional, by `minkowskiTime_le_iff`; the slice `t = 0` is then a Cauchy surface
(`minkowskiTime_isCauchySurface`). `puncturedPlane_not_globallyHyperbolic`: the
Minkowski plane without its origin is strongly causal and has a diamond that is not compact.

## Hypothesis checklist

| hypothesis of the setting | here |
|---|---|
| `M` smooth, `g` smooth | ⚠ weakened: C¹ and continuous; C² and locally Lipschitz where push-up enters |
| Hausdorff | ✓ carried for the comparison and what follows from it; T1 for `causality_curvesExtend` |
| second countable | ✓ carried where used: the time function and the extension of curves |
| connected | ⚠ weakened: used by `not_forall_le_of_inextensible` only, with two points |
| finite-dimensional | ⚠ weakened: used for push-up and for Minkowski space (`F`) only |
| time-oriented | ✓ carried: a continuous timelike field |
| satisfies the vacuum equations, data `(ḡ, k̄)` | not here: no geometry of structures is built |

## SCOPE (disclosed)

* **Definition 2.1's Cauchy surface is not treated.** Which curves it counts is open (OQ-184; OQ-114
  for timelike curves). `isAcausal_of_isCauchySurface` and `minkowskiTime_isCauchySurface` use ETT's
  `IsCauchySurface`, which counts all inextensible ETT causal curves; Sbierski's counts the
  inextendible piecewise smooth ones. For a C² metric, timelike curves and a spacelike
  hypersurface of a globally hyperbolic open set the two agree (`Lorentz.CauchyNotions`).
* O'Neill's strong causality speaks of piecewise smooth causal curves. The points of the piecewise
  C¹ ones from `a` to `b` are the `z` with `a ≤ z ≤ b`, by the definition of `≤`, so
  `Causal.Causality.stronglyCausal_iff_diamond_subset` is the form for them, and
  `globallyHyperbolic_iff_oNeill` the form for ETT's causal curves. That piecewise smooth and piecewise
  C¹ causal curves give the same `≤`, and the same global hyperbolicity, for a smooth metric is proved in
  `Lorentz.SmoothCausal.SmoothCurves` (`causality_le_iff_leOfClass`, `globallyHyperbolic_iff_ofClass`).
* `≤` is that of piecewise C¹ causal curves at every regularity (OQ-180, open). For a metric that is
  not smooth, compact diamonds are asked of that relation.
* Fields A2 of `Causal.CBG.Geometry` that are not here, all about a Cauchy surface:
  `isCompact_Jplus_inter_Jminus`, `isCompact_Jminus_inter_Jplus` (`Lorentz.SmoothCausal.Facts`,
  `causality_a2Facts`) and `secondCountable_of_cauchy` (`Lorentz.SecondCountable`, for a C² metric).
* `minkowskiTime_le_iff` and `minkowskiTime_lt_iff` compute the relations of `Lorentz.minkowskiTime`
  on the whole space. They are not a comparison with lean-causal's `Causal.minkowski`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

universe u v

/-! ## Model-free lemmas -/

namespace Causal.Causality

variable {X : Type u} [TopologicalSpace X] {C : Causality X}

/-- **O'Neill's strong causality is ETT's**: it is enough that the diamonds with vertices in `V`
stay in `U`, `V` itself not being asked causally convex. The union of those diamonds is. -/
theorem stronglyCausal_iff_diamond_subset : C.StronglyCausal ↔
    ∀ p : X, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ a ∈ V, ∀ b ∈ V, C.diamond ⊤ a b ⊆ U := by
  refine ⟨fun h p U hU ↦ ?_, fun h p U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVU, hc⟩ := h p U hU
    exact ⟨V, hV, hVU, fun a ha b hb ↦ (hc.2 a ha b hb).trans hVU⟩
  · obtain ⟨V, hV, -, hc⟩ := h p U hU
    refine ⟨{z | ∃ a ∈ V, ∃ b ∈ V, z ∈ C.diamond ⊤ a b}, ?_, ?_, fun _ _ ↦ trivial, ?_⟩
    · exact Filter.mem_of_superset hV fun x hx ↦
        ⟨x, hx, x, hx, mem_diamond.2 ⟨C.le_refl trivial, C.le_refl trivial⟩⟩
    · rintro z ⟨a, ha, b, hb, hz⟩
      exact hc a ha b hb hz
    · rintro x ⟨a, ha, b', _, hx⟩ y ⟨a', _, b, hb, hy⟩ z hz
      rw [mem_diamond] at hx hy hz
      exact ⟨a, ha, b, hb, mem_diamond.2 ⟨C.le_trans hx.1 hz.1, C.le_trans hz.2 hy.2⟩⟩

/-- **The same with curves**, in a causally arc-connected space: every causal curve with end points
in `V` stays in `U`. This is O'Neill's wording. -/
theorem CausallyArcConnected.stronglyCausal_iff_curve (hC : C.CausallyArcConnected) :
    C.StronglyCausal ↔ ∀ p : X, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ c : ℝ → X,
      C.CausalCurveOn ⊤ c 0 1 → c 0 ∈ V → c 1 ∈ V → ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U := by
  rw [stronglyCausal_iff_diamond_subset]
  refine forall₃_congr fun p U _ ↦ exists_congr fun V ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h c hc h0 h1 t ht ↦ ?_, fun h a ha b hb z hz ↦ ?_⟩
  · exact h _ h0 _ h1 (mem_diamond.2 ⟨hc.le_of_le le_rfl ht.1 ht.2, hc.le_of_le ht.1 ht.2 le_rfl⟩)
  · rw [mem_diamond] at hz
    obtain ⟨c₁, hc₁, h0, h1⟩ := (hC ⊤ le_rfl a z).1.1 hz.1
    obtain ⟨c₂, hc₂, h0', h1'⟩ := (hC ⊤ le_rfl z b).1.1 hz.2
    -- `c₁` over `[0, 1]`, then `c₂` over `[1, 2]`, brought back over `[0, 1]`: `z` is at `1 / 2`
    have h₂ : CurveOn C.le ⊤ (fun t ↦ c₂ (1 * t + (-1))) 1 2 :=
      CurveOn.comp_affine one_pos (by norm_num; exact hc₂)
    have h₃ := CurveOn.concat C.isRelFamily_le hc₁ h₂ zero_le_one one_le_two
      (by simp [h1, h0'])
    have h₄ := CurveOn.comp_affine (k := 2) (m := 0) (a' := 0) (b' := 1) two_pos
      (by norm_num; exact h₃)
    have h₅ := h _ h₄ (by simpa [h0] using ha) (by norm_num; rwa [h1']) (1 / 2)
      ⟨by norm_num, by norm_num⟩
    norm_num at h₅
    rwa [h1] at h₅

/-- A space whose causality is causal has compact diamonds as soon as those of the pairs `p < q` are
compact: the others are empty or a point. -/
theorem isCompact_diamond_of_lt (hC : C.IsCausal)
    (h : ∀ p q : X, C.le ⊤ p q → p ≠ q → IsCompact (C.diamond ⊤ p q)) (p q : X) :
    IsCompact (C.diamond ⊤ p q) := by
  by_cases hpq : C.le ⊤ p q
  · by_cases hne : p = q
    · subst hne
      have : C.diamond ⊤ p p = {p} := by
        ext z
        rw [mem_diamond, mem_singleton_iff]
        exact ⟨fun hz ↦ hC hz.2 hz.1, fun hz ↦ by rw [hz]; exact ⟨hpq, hpq⟩⟩
      rw [this]
      exact isCompact_singleton
    · exact h p q hpq hne
  · have : C.diamond ⊤ p q = ∅ := by
      ext z
      rw [mem_diamond]
      exact ⟨fun hz ↦ hpq (C.le_trans hz.1 hz.2), False.elim⟩
    rw [this]
    exact isCompact_empty

end Causal.Causality

namespace Lorentz

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-! ## 1. ETT's global hyperbolicity and O'Neill's -/

/-- **ETT's global hyperbolicity is O'Neill's**, for a continuous Lorentzian metric on a Hausdorff
manifold: strongly causal, with compact `J⁺(p) ∩ J⁻(q)`. -/
theorem globallyHyperbolic_iff [T2Space M] : τ.causality.GloballyHyperbolic ↔
    τ.causality.StronglyCausal ∧
      ∀ p q : M, IsCompact (τ.causality.Jplus ⊤ {p} ∩ τ.causality.Jminus ⊤ {q}) := by
  refine ⟨fun h ↦ ⟨h.stronglyCausal τ.causality_tarentin, fun p q ↦ ?_⟩,
    fun h ↦ ⟨h.1.isCausal, fun p q ↦ ?_⟩⟩
  · rw [inter_comm]; exact h.2 p q
  · have := h.2 p q
    rwa [inter_comm] at this

/-- **O'Neill's Definition 14.20, spelled out**: every neighbourhood `U` of a point contains a
neighbourhood `V` such that the causal curves with end points in `V` stay in `U`; and
`J⁺(p) ∩ J⁻(q)` is compact for `p < q`. -/
theorem globallyHyperbolic_iff_oNeill [T2Space M] : τ.causality.GloballyHyperbolic ↔
    (∀ p : M, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ c : ℝ → M,
      τ.causality.CausalCurveOn ⊤ c 0 1 → c 0 ∈ V → c 1 ∈ V → ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U) ∧
      ∀ p q : M, τ.causality.le ⊤ p q → p ≠ q →
        IsCompact (τ.causality.Jplus ⊤ {p} ∩ τ.causality.Jminus ⊤ {q}) := by
  rw [← τ.causality_causallyArcConnected.stronglyCausal_iff_curve, globallyHyperbolic_iff]
  refine and_congr_right fun h ↦ ⟨fun h2 p q _ _ ↦ h2 p q, fun h2 p q ↦ ?_⟩
  rw [inter_comm]
  refine Causal.Causality.isCompact_diamond_of_lt h.isCausal (fun p q h3 h4 ↦ ?_) p q
  have := h2 p q h3 h4
  rwa [inter_comm] at this

section Consequences

variable {τ}

/-- A globally hyperbolic continuous metric is strongly causal (ladder `strongly_causal`). -/
theorem stronglyCausal_of_globallyHyperbolic [T2Space M] (h : τ.causality.GloballyHyperbolic) :
    τ.causality.StronglyCausal :=
  h.stronglyCausal τ.causality_tarentin

/-- **`≤` is closed** for a globally hyperbolic continuous metric, and so are `J^±(K)`, `K` compact
(O'Neill 14.22). -/
theorem isClosed_le_of_globallyHyperbolic [T2Space M] (h : τ.causality.GloballyHyperbolic) :
    IsClosed {z : M × M | τ.causality.le ⊤ z.1 z.2} ∧
      ∀ K : Set M, IsCompact K →
        IsClosed (τ.causality.Jplus ⊤ K) ∧ IsClosed (τ.causality.Jminus ⊤ K) :=
  h.isClosed_le_and_isClosed_J τ.causality_tarentin

/-- **A globally hyperbolic continuous metric has a time function** (ladder `time_function`): a
continuous function strictly increasing along `≤`. -/
theorem hasTimeFunction_of_globallyHyperbolic [T2Space M] [SecondCountableTopology M]
    (h : τ.causality.GloballyHyperbolic) : τ.causality.HasTimeFunction :=
  h.hasTimeFunction τ.causality_tarentin

omit τ in
/-- **A non-empty Hausdorff manifold with a globally hyperbolic continuous metric has finite
dimension**: a diamond is a compact neighbourhood. -/
theorem finiteDimensional_of_globallyHyperbolic {τ : TimeOrientation g} [T2Space M] [Nonempty M]
    (h : τ.causality.GloballyHyperbolic) : FiniteDimensional ℝ E :=
  haveI := Causal.Causality.locallyCompactSpace_of_globallyHyperbolic τ.causality_tarentin h
  FiniteDimensional.of_locallyCompact_manifold (M := M) 𝓘(ℝ, E)

end Consequences

/-- Causal curves extend to inextensible ones (ladder `curves_extend`); no global hyperbolicity. -/
theorem causality_curvesExtend [T1Space M] [SecondCountableTopology M] :
    τ.causality.CurvesExtend :=
  Causal.Causality.curvesExtend_of_t1_secondCountable _

/-! ## 2. The facts at an empty singular set -/

/-- `Z⁺(M) = M` (ladder `strongly_tarentin_future`), for a continuous metric. -/
theorem causality_stronglyTarentinFuture : τ.causality.StronglyTarentinFuture :=
  τ.causality_chronalNeighbours.stronglyTarentinFuture

/-- `Z⁻(M) = M`, as the edge hypothesis `strongly_tarentin_past_off` at any set `S`: no point is
singular. -/
theorem causality_stronglyTarentinPastOff (S : Set M) :
    τ.causality.StronglyTarentinPastOff S :=
  fun p _ ↦ τ.causality_chronalPastNeighbours.mem_Zminus p

/-- `chronal_past_empty_on` at `∅`: vacuous. -/
theorem causality_chronalPastEmptyOn : τ.causality.ChronalPastEmptyOn ∅ :=
  fun _ h ↦ h.elim

/-- `k_past_on` at `∅`: vacuous. -/
theorem causality_kPastOn : τ.causality.KPastOn ∅ :=
  fun _ h ↦ h.elim

/-- `k_past_dense_on` at `∅`: vacuous. -/
theorem causality_kPastDenseOn : τ.causality.KPastDenseOn ∅ :=
  fun _ h ↦ h.elim

/-- **A continuous metric has no singular point**: `chronal_past_empty_on` holds at `∅` only. So `∅`
is the only singular set the facts allow. -/
theorem chronalPastEmptyOn_iff {S : Set M} : τ.causality.ChronalPastEmptyOn S ↔ S = ∅ := by
  refine ⟨fun h ↦ eq_empty_of_forall_notMem fun p hp ↦ ?_,
    fun h ↦ h ▸ τ.causality_chronalPastEmptyOn⟩
  have := Causal.Causality.Iminus_nonempty_of_mem_Zminus
    (τ.causality_chronalPastNeighbours.mem_Zminus p)
  rw [h p hp] at this
  exact this.ne_empty rfl

/-- **The field `absolutelyMinimalOn` of `Causal.CBG.Geometry` and its fields A2 that name no Cauchy
surface**, for a locally Lipschitz
metric on a Hausdorff, second countable C² manifold of finite dimension. In the order of the fields:
`absolutelyMinimalOn`, `causallyArcConnected`, `tarentin`, `pushUp`, `stronglyTarentinFuture`,
`stronglyTarentinPast`, `chronalPastEmpty`, `kPast`, `kPastDense` (at `sing₀ = ∅`), `timeFunction`.
Only the last uses global hyperbolicity, the Hausdorff property and second countability. -/
theorem causality_geometryFacts [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M] [T2Space M]
    [SecondCountableTopology M] (hg : g.IsLocallyLipschitz) :
    (∀ W : Opens M, τ.causality.AbsolutelyMinimalOn W) ∧
    τ.causality.CausallyArcConnected ∧
    τ.causality.Tarentin ∧
    τ.causality.PushUp ∧
    τ.causality.StronglyTarentinFuture ∧
    τ.causality.StronglyTarentinPastOff ∅ ∧
    τ.causality.ChronalPastEmptyOn ∅ ∧
    τ.causality.KPastOn ∅ ∧
    τ.causality.KPastDenseOn ∅ ∧
    (τ.causality.GloballyHyperbolic →
      ∃ T : M → ℝ, Continuous T ∧ ∀ x y, τ.causality.le ⊤ x y → x ≠ y → T x < T y) :=
  ⟨τ.causality_absolutelyMinimalOn, τ.causality_causallyArcConnected, τ.causality_tarentin,
    τ.causality_pushUp hg, τ.causality_stronglyTarentinFuture,
    τ.causality_stronglyTarentinPastOff ∅, τ.causality_chronalPastEmptyOn, τ.causality_kPastOn,
    τ.causality_kPastDenseOn,
    fun h ↦ hasTimeFunction_of_globallyHyperbolic h⟩

/-! ## 3. Abstract theorems applied -/

section Applications

variable {τ}

/-- **The Alexandrov topology of a globally hyperbolic continuous metric is the topology of the
manifold**: lean-causal's `StronglyCausal.alexandrovTopology_eq`, its hypotheses discharged. The
open diamonds are the interiors of the `J⁺(p) ∩ J⁻(q)`. -/
theorem alexandrovTopology_eq_of_globallyHyperbolic [T2Space M]
    (h : τ.causality.GloballyHyperbolic) :
    τ.causality.alexandrovTopology = ‹TopologicalSpace M› :=
  (stronglyCausal_of_globallyHyperbolic h).alexandrovTopology_eq τ.causality_tarentin

/-- **A Cauchy surface (ETT's) of a continuous metric is acausal**: lean-causal's
`IsCauchySurface.isAcausal`, its hypotheses discharged. -/
theorem isAcausal_of_isCauchySurface [T1Space M] [SecondCountableTopology M] {S : Set M}
    (hS : τ.causality.IsCauchySurface S) : τ.causality.IsAcausal S :=
  hS.isAcausal τ.causality_causallyArcConnected τ.causality_curvesExtend

/-- **No inextensible causal curve is trapped**: for a globally hyperbolic continuous metric on a
connected Hausdorff manifold with two points, an inextensible causal curve lies in no `J⁻(b)` and in
no `J⁺(a)`. This is the extension step of ETT's `theo:geroch`
(`futureExtensible_of_forall_ge`, `pastExtensible_of_forall_le`), its hypotheses discharged. -/
theorem not_forall_le_of_inextensible [T2Space M] [ConnectedSpace M] [Nontrivial M]
    (h : τ.causality.GloballyHyperbolic) {I : Set ℝ} {c : ℝ → M}
    (hc : τ.causality.Inextensible ⊤ I c) :
    (∀ b, ¬ ∀ t ∈ I, τ.causality.le ⊤ (c t) b) ∧ ∀ a, ¬ ∀ t ∈ I, τ.causality.le ⊤ a (c t) := by
  have hT := τ.causality_tarentin
  have hC := τ.causality_causallyArcConnected
  have hJp : ∀ p : M, τ.causality.Jplus ⊤ {p} ≠ {p} :=
    τ.causality_stronglyTarentinFuture.Jplus_ne_singleton
  have hJm : ∀ p : M, τ.causality.Jminus ⊤ {p} ≠ {p} :=
    τ.causality_kPastDenseOn.Jminus_ne_singleton (τ.causality_stronglyTarentinPastOff ∅)
      τ.causality_kPastOn
  obtain ⟨ψ, -, -, hψ, hd⟩ := hc.reparam hC h.1 hJm hJp
  have hm : ∀ s, ψ s ∈ I := fun s ↦ hψ ▸ mem_range_self s
  exact ⟨fun b hb ↦ hd.2 (Causal.Causality.futureExtensible_of_forall_ge hT h hC hJp hd.1 (q := b)
      fun s ↦ hb _ (hm s)).extensible,
    fun a ha ↦ hd.2 (Causal.Causality.pastExtensible_of_forall_le hT h hC hJm hd.1 (q := a)
      fun s ↦ ha _ (hm s)).extensible⟩

/-- **`K⁻` is monotone** for a causal, locally Lipschitz metric: the `K`-calculus of the CBG proofs
(`KPastDenseOn.Kminus_subset_of_le`), its five facts discharged at `S = ∅`. -/
theorem causality_Kminus_subset_of_le [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M]
    (hg : g.IsLocallyLipschitz) (hc : τ.causality.IsCausal) {q p : M}
    (hqp : τ.causality.le ⊤ q p) : τ.causality.Kminus ⊤ {q} ⊆ τ.causality.Kminus ⊤ {p} := by
  haveI : FirstCountableTopology M := ⟨fun x ↦ by
    rw [← (chartAt E x).symm_map_nhds_eq (mem_chart_source E x)]; infer_instance⟩
  exact τ.causality_kPastDenseOn.Kminus_subset_of_le hc (τ.causality_pushUp hg)
    (τ.causality_stronglyTarentinPastOff ∅) τ.causality_chronalPastEmptyOn τ.causality_kPastOn hqp

/-- **Strong causality passes to an open subset** seen as a manifold. -/
theorem restrict_stronglyCausal (h : τ.causality.StronglyCausal) (W : Opens M) :
    (τ.restrict W).causality.StronglyCausal := by
  have hle : ∀ {x y : W}, (τ.restrict W).causality.le ⊤ x y → τ.causality.le ⊤ x.1 y.1 :=
    fun {x y} hxy ↦ τ.causality.le_mono le_top ((τ.restrict_precausality_le_iff ⊤ x y).1 hxy)
  intro p N hN
  obtain ⟨N', hN', hsub⟩ := mem_nhds_subtype _ _ _ |>.1 hN
  obtain ⟨V, hV, hVN, hc⟩ := h p.1 N' hN'
  refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV,
    (preimage_mono hVN).trans hsub, fun _ _ ↦ trivial, fun a ha b hb z hz ↦ ?_⟩
  rw [Causal.Causality.mem_diamond] at hz
  exact hc.2 a.1 ha b.1 hb (Causal.Causality.mem_diamond.2 ⟨hle hz.1, hle hz.2⟩)

end Applications

end TimeOrientation

/-! ## Instances -/

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The velocity of the segment from `x` to `y`. -/
theorem velocity_segment (x y : ℝ × F) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (velocity (E := ℝ × F) (fun t : ℝ ↦ x + t • (y - x)) t : ℝ × F) = y - x := by
  refine velocity_eq_of_hasDerivWithinAt ht (HasDerivAt.hasDerivWithinAt ?_)
  simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x

/-- A segment of `U` in the solid light cone gives `x ≤_U y`. -/
theorem minkowskiTime_le_of_norm_le {U : Opens (ℝ × F)} {x y : ℝ × F}
    (h : ‖y.2 - x.2‖ ≤ y.1 - x.1) (hU : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ U) :
    (minkowskiTime F).causality.le U x y := by
  by_cases hxy : x = y
  · exact Or.inl ⟨hxy, by simpa using hU 0 (by simp)⟩
  have hpos : 0 < y.1 - x.1 := by
    refine lt_of_le_of_ne ((norm_nonneg _).trans h) fun h0 ↦ hxy ?_
    rw [← h0, norm_le_zero_iff, sub_eq_zero] at h
    exact Prod.ext (sub_eq_zero.1 h0.symm).symm h.symm
  refine Or.inr (TransGen.single ⟨fun t ↦ x + t • (y - x),
    contMDiffOn_iff_contDiffOn.2 (by fun_prop), hU, fun t ht ↦ ?_, by simp, by simp⟩)
  have hv := velocity_segment x y ht
  refine ⟨⟨fun h0 ↦ hxy (sub_eq_zero.1 (hv.symm.trans h0)).symm, ?_⟩, ?_⟩
  · change minkowskiForm F (velocity (E := ℝ × F) _ t : ℝ × F)
      (velocity (E := ℝ × F) _ t : ℝ × F) ≤ 0
    rw [hv]
    simp only [minkowskiForm_apply, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_mul_norm]
    nlinarith [norm_nonneg (y.2 - x.2)]
  · change minkowskiForm F (1, 0) (velocity (E := ℝ × F) _ t : ℝ × F) < 0
    rw [hv]
    simpa using hpos

/-- **The causal future of Minkowski space is the solid light cone.** -/
theorem minkowskiTime_le_iff {x y : ℝ × F} :
    (minkowskiTime F).causality.le ⊤ x y ↔ ‖y.2 - x.2‖ ≤ y.1 - x.1 :=
  ⟨minkowskiTime_norm_le_of_le, fun h ↦ minkowskiTime_le_of_norm_le h fun _ _ ↦ trivial⟩

/-- **The chronological future of Minkowski space is the open light cone.** -/
theorem minkowskiTime_lt_iff {x y : ℝ × F} :
    (minkowskiTime F).causality.lt ⊤ x y ↔ ‖y.2 - x.2‖ < y.1 - x.1 := by
  refine ⟨minkowskiTime_norm_lt_of_lt, fun h ↦ TransGen.single ⟨fun t ↦ x + t • (y - x),
    contMDiffOn_iff_contDiffOn.2 (by fun_prop), fun _ _ ↦ trivial, fun t ht ↦ ?_, by simp,
    by simp⟩⟩
  have hv := velocity_segment x y ht
  constructor
  · change minkowskiForm F (velocity (E := ℝ × F) _ t : ℝ × F)
      (velocity (E := ℝ × F) _ t : ℝ × F) < 0
    rw [hv]
    simp only [minkowskiForm_apply, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_mul_norm]
    nlinarith [norm_nonneg (y.2 - x.2)]
  · change minkowskiForm F (1, 0) (velocity (E := ℝ × F) _ t : ℝ × F) < 0
    rw [hv]
    simpa using (norm_nonneg _).trans_lt h

/-- **Minkowski space `ℝ × F` is globally hyperbolic**, `F` of finite dimension: a diamond is closed
and bounded. -/
theorem minkowskiTime_globallyHyperbolic [FiniteDimensional ℝ F] :
    (minkowskiTime F).causality.GloballyHyperbolic := by
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  refine ⟨fun x y h1 h2 ↦ ?_, fun p q ↦ ?_⟩
  · rcases minkowskiTime_eq_or_fst_lt h1 with h | h
    · exact h
    · rcases minkowskiTime_eq_or_fst_lt h2 with h' | h'
      · exact h'.symm
      · exact absurd h h'.not_gt
  · have hd : (minkowskiTime F).causality.diamond ⊤ p q =
        {z : ℝ × F | ‖z.2 - p.2‖ ≤ z.1 - p.1 ∧ ‖q.2 - z.2‖ ≤ q.1 - z.1} := by
      ext z
      rw [Causal.Causality.mem_diamond, minkowskiTime_le_iff, minkowskiTime_le_iff]
      rfl
    rw [hd]
    have hcl : IsClosed {z : ℝ × F | ‖z.2 - p.2‖ ≤ z.1 - p.1 ∧ ‖q.2 - z.2‖ ≤ q.1 - z.1} :=
      IsClosed.and (isClosed_le (f := fun z : ℝ × F ↦ ‖z.2 - p.2‖) (g := fun z ↦ z.1 - p.1)
          (by fun_prop) (by fun_prop))
        (isClosed_le (f := fun z : ℝ × F ↦ ‖q.2 - z.2‖) (g := fun z ↦ q.1 - z.1)
          (by fun_prop) (by fun_prop))
    refine ((isCompact_Icc (a := p.1) (b := q.1)).prod
      (isCompact_closedBall p.2 (q.1 - p.1))).of_isClosed_subset hcl fun z hz ↦ ?_
    have h1 := norm_nonneg (z.2 - p.2)
    have h2 := norm_nonneg (q.2 - z.2)
    refine ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
    rw [mem_closedBall_iff_norm]
    linarith [hz.1, hz.2]

/-- **Minkowski space `ℝ × F` is globally hyperbolic exactly when `F` has finite dimension.** -/
theorem minkowskiTime_globallyHyperbolic_iff :
    (minkowskiTime F).causality.GloballyHyperbolic ↔ FiniteDimensional ℝ F := by
  refine ⟨fun h ↦ ?_, fun _ ↦ minkowskiTime_globallyHyperbolic⟩
  haveI := TimeOrientation.finiteDimensional_of_globallyHyperbolic h
  exact Module.Finite.of_surjective (LinearMap.snd ℝ ℝ F) LinearMap.snd_surjective

/-- **The slice `t = 0` is a Cauchy surface of Minkowski space**, in ETT's sense: every inextensible
ETT causal curve meets it exactly once. A curve that stays on one side would be trapped in `J^∓` of
a point. -/
theorem minkowskiTime_isCauchySurface [FiniteDimensional ℝ F] :
    (minkowskiTime F).causality.IsCauchySurface {z : ℝ × F | z.1 = 0} := by
  intro I c hc
  obtain ⟨h1, h2⟩ :=
    TimeOrientation.not_forall_le_of_inextensible minkowskiTime_globallyHyperbolic hc
  have hle : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (minkowskiTime F).causality.le ⊤ (c s) (c t) :=
    fun s hs t ht h ↦ hc.1.le_of_le hs ht h
  have hle' : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1 :=
    fun s hs t ht h ↦ minkowskiTime_norm_le_of_le (hle s hs t ht h)
  -- the curve reaches `t ≥ 0` and `t ≤ 0`
  have hpos : ∃ t ∈ I, 0 ≤ (c t).1 := by
    by_contra hn
    push Not at hn
    obtain ⟨s, hs⟩ := hc.1.nonempty
    refine h1 (-(c s).1, (c s).2) fun t ht ↦ minkowskiTime_le_iff.2 ?_
    have h3 := hn s hs
    have h4 := hn t ht
    rcases le_total s t with h | h
    · have := hle' s hs t ht h
      rw [norm_sub_rev] at this
      change ‖(c s).2 - (c t).2‖ ≤ -(c s).1 - (c t).1
      linarith
    · have := hle' t ht s hs h
      change ‖(c s).2 - (c t).2‖ ≤ -(c s).1 - (c t).1
      linarith
  have hneg : ∃ t ∈ I, (c t).1 ≤ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨s, hs⟩ := hc.1.nonempty
    refine h2 (-(c s).1, (c s).2) fun t ht ↦ minkowskiTime_le_iff.2 ?_
    have h3 := hn s hs
    have h4 := hn t ht
    rcases le_total s t with h | h
    · have := hle' s hs t ht h
      change ‖(c t).2 - (c s).2‖ ≤ (c t).1 - -(c s).1
      linarith
    · have := hle' t ht s hs h
      rw [norm_sub_rev] at this
      change ‖(c t).2 - (c s).2‖ ≤ (c t).1 - -(c s).1
      linarith
  obtain ⟨a, ha, ha0⟩ := hneg
  obtain ⟨b, hb, hb0⟩ := hpos
  -- it crosses `t = 0` between the two
  have hex : ∃ t ∈ I, (c t).1 = 0 := by
    rcases le_total a b with h | h
    · have hcont : ContinuousOn (fun t ↦ (c t).1) (Icc a b) := continuous_fst.comp_continuousOn
        ((hc.1.curve a ha b hb).continuousOn (minkowskiTime F).causality.isRelFamily_le)
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc h hcont (show (0 : ℝ) ∈ _ from ⟨ha0, hb0⟩)
      exact ⟨t, hc.1.ordConnected.out ha hb ht, ht0⟩
    · have := (norm_nonneg _).trans (hle' b hb a ha h)
      exact ⟨a, ha, by linarith⟩
  obtain ⟨t, ht, ht0⟩ := hex
  refine ⟨c t, ⟨mem_image_of_mem c ht, ht0⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩
  have hs0 : (c s).1 = 0 := hs0
  rcases le_total s t with h | h
  · rcases minkowskiTime_eq_or_fst_lt (hle s hs t ht h) with h' | h'
    · exact h'
    · linarith
  · rcases minkowskiTime_eq_or_fst_lt (hle t ht s hs h) with h' | h'
    · exact h'.symm
    · linarith

/-- **The instance**: Minkowski space is globally hyperbolic, hence strongly causal, with a time
function, extension of curves, push-up, and the Alexandrov topology. -/
theorem minkowskiTime_geometryFacts [FiniteDimensional ℝ F] :
    (minkowskiTime F).causality.GloballyHyperbolic ∧ (minkowskiTime F).causality.StronglyCausal ∧
      (minkowskiTime F).causality.HasTimeFunction ∧ (minkowskiTime F).causality.CurvesExtend ∧
      (minkowskiTime F).causality.PushUp ∧
      (minkowskiTime F).causality.alexandrovTopology =
        (inferInstance : TopologicalSpace (ℝ × F)) := by
  haveI : SecondCountableTopology F :=
    haveI : ProperSpace F := FiniteDimensional.proper ℝ F
    inferInstance
  have h := minkowskiTime_globallyHyperbolic (F := F)
  exact ⟨h, TimeOrientation.stronglyCausal_of_globallyHyperbolic h,
    TimeOrientation.hasTimeFunction_of_globallyHyperbolic h,
    (minkowskiTime F).causality_curvesExtend,
    (minkowskiTime F).causality_pushUp
      ((minkowski_isCkMetric F 1).isLocallyLipschitz_of_one_le le_rfl),
    TimeOrientation.alexandrovTopology_eq_of_globallyHyperbolic h⟩

end Minkowski

section Punctured

/-- The Minkowski plane without its origin. -/
def puncturedPlane : Opens (ℝ × ℝ) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- **An instance that is not globally hyperbolic**: the Minkowski plane without its origin. It is
strongly causal, hence causal, its metric is analytic, and some diamond is not compact: the light
ray from `(-1, -1)` to `(1, 1)` is cut, though `(-1, -1) ≤ (1 + s, 1)` for every `s > 0`. -/
theorem puncturedPlane_not_globallyHyperbolic :
    ¬ ((minkowskiTime ℝ).restrict puncturedPlane).causality.GloballyHyperbolic ∧
      ((minkowskiTime ℝ).restrict puncturedPlane).causality.StronglyCausal ∧
      ∃ p q, ¬ IsCompact
        (((minkowskiTime ℝ).restrict puncturedPlane).causality.diamond ⊤ p q) := by
  set τ := (minkowskiTime ℝ).restrict puncturedPlane with hτ
  have hsc : τ.causality.StronglyCausal := TimeOrientation.restrict_stronglyCausal
    (TimeOrientation.stronglyCausal_of_globallyHyperbolic minkowskiTime_globallyHyperbolic) _
  have hle : ∀ x y : puncturedPlane, τ.causality.le ⊤ x y ↔
      (minkowskiTime ℝ).causality.le puncturedPlane x.1 y.1 := fun x y ↦ by
    have := (minkowskiTime ℝ).precausality_le_iff_restrict puncturedPlane le_rfl x y
    rw [show Causal.preimageOpens (continuous_subtype_val (p := (· ∈ puncturedPlane)))
      puncturedPlane = ⊤ from Opens.ext (eq_univ_of_forall fun x ↦ x.2)] at this
    exact this.symm
  have hn : ¬ τ.causality.GloballyHyperbolic := by
    intro h
    let p : puncturedPlane := ⟨(-1, -1), fun h ↦ by simpa using congrArg Prod.fst h⟩
    let f : ℝ → puncturedPlane := fun s ↦ ⟨(1 + s, 1), fun h ↦ by simpa using congrArg Prod.snd h⟩
    have hf : Continuous f := by fun_prop
    have hcl : IsClosed (f ⁻¹' τ.causality.Jplus ⊤ {p}) :=
      (h.isClosed_Jplus_singleton τ.causality_tarentin p).preimage hf
    have hsub : Ioi (0 : ℝ) ⊆ f ⁻¹' τ.causality.Jplus ⊤ {p} := by
      intro s hs
      have hs : 0 < s := hs
      rw [mem_preimage, Causal.Precausality.mem_Jplus_singleton, hle]
      refine minkowskiTime_le_of_norm_le ?_ fun t ht h0 ↦ ?_
      · change ‖(1 : ℝ) - (-1)‖ ≤ 1 + s - (-1)
        rw [Real.norm_of_nonneg (by norm_num)]; linarith
      · have h1 : -1 + t * (1 + s - (-1)) = 0 := congrArg Prod.fst h0
        have h2 : -1 + t * (1 - (-1)) = 0 := congrArg Prod.snd h0
        have h3 : t = 1 / 2 := by linarith
        rw [h3] at h1
        linarith
    have h0 : (0 : ℝ) ∈ f ⁻¹' τ.causality.Jplus ⊤ {p} :=
      hcl.closure_subset_iff.2 hsub (by rw [closure_Ioi]; exact self_mem_Ici)
    rw [mem_preimage, Causal.Precausality.mem_Jplus_singleton, hle] at h0
    obtain ⟨c, hc, hc0, hc1⟩ := ((minkowskiTime ℝ).le_iff_exists_curveOn _ _ _).1 h0
    have hcont : ContinuousOn c (Icc 0 1) :=
      Causal.CurveOn.continuousOn (minkowskiTime ℝ).precausality.isRelFamily_le hc
    have hcC : (minkowskiTime ℝ).causality.CausalCurveOn puncturedPlane c 0 1 := hc
    have hc0' : c 0 = (-1, -1) := hc0
    have hc1' : c 1 = (1 + 0, 1) := hc1
    obtain ⟨t, ht, hct⟩ : (0 : ℝ) ∈ (fun t ↦ (c t).2) '' Icc 0 1 := by
      refine intermediate_value_Icc zero_le_one (continuous_snd.comp_continuousOn hcont) ?_
      simp [hc0', hc1']
    have h1 : (minkowskiTime ℝ).causality.le puncturedPlane (c 0) (c t) :=
      hcC.le_of_le le_rfl ht.1 ht.2
    have h2 : (minkowskiTime ℝ).causality.le puncturedPlane (c t) (c 1) :=
      hcC.le_of_le ht.1 ht.2 le_rfl
    have h1' := minkowskiTime_norm_le_of_le h1
    have h2' := minkowskiTime_norm_le_of_le h2
    have hct : (c t).2 = 0 := hct
    rw [hc0', hct] at h1'
    rw [hc1', hct] at h2'
    norm_num at h1' h2'
    exact hc.mem t ht (Prod.ext (by simp; linarith) hct)
  refine ⟨hn, hsc, ?_⟩
  by_contra hcon
  push Not at hcon
  exact hn ⟨hsc.isCausal, hcon⟩

end Punctured

end Lorentz
