import Lorentz.ExtendIsometry.MaximalGeodesic

/-!
# The causal relations do not depend on the regularity of the curves

Target T-loc-smooth-causal-ladder (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). **No label is marked.**
The package defines `≪` and `≤` by piecewise C¹ curves (docs/DESIGN.md, § 3); O'Neill (Ch. 14), to whom Sbierski
refers (arXiv:1309.7591, l. 556), uses piecewise smooth ones. For a C^n metric the piecewise C^m curves, `m + 1 ≤ n`, give the same relations:

* `TimeOrientation.causality_le_iff_leOfClass`, `causality_lt_iff_ofClass`: on every open set;
* `globallyHyperbolic_iff_ofClass`: O'Neill's global hyperbolicity, by curves of class C^m, is ETT's;
* `Metric.contMDiffOn_exp_smul`: a geodesic segment is of class C^m, whatever its causal character.

In a convex set two points in the relation `≤` or `≪` are joined by a geodesic, which is of class C^m.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| smooth | ⚠ weakened: C^n metric on a C^{n+1} manifold, `m + 1 ≤ n`, `m ≠ 0`; `m = n = ∞` is the smooth case |
| Hausdorff, finite dimension | ✓ carried |

## SCOPE (disclosed)

* A piecewise C^m causal curve is a chain of C^m arcs, `TransGen` of `CausalStepOfClass`, with one-sided velocities
  future-directed causal at the breaks.
* Metrics below C² are not treated. Locally Lipschitz causal curves are in `Lorentz.MetricCone`: the same `≤` for a C² metric.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

/-! ## The causal arcs of class C^m -/

section Def

variable {g : Metric E M} (τ : TimeOrientation g) (m : ℕ∞ω)

/-- A future-directed causal arc of `U`, of class C^m, goes from `x` to `y`. -/
def CausalStepOfClass (U : Opens M) (x y : M) : Prop :=
  ∃ γ : ℝ → M, IsArc (fun v ↦ τ.IsFutureCausal v) U γ x y ∧
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m γ (Icc 0 1)

/-- A future-directed timelike arc of `U`, of class C^m, goes from `x` to `y`. -/
def TimelikeStepOfClass (U : Opens M) (x y : M) : Prop :=
  ∃ γ : ℝ → M, IsArc (fun v ↦ τ.IsFutureTimelike v) U γ x y ∧
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m γ (Icc 0 1)

/-- `x ≤_U y` by causal curves that are piecewise of class C^m. -/
def LeOfClass (U : Opens M) (x y : M) : Prop :=
  (x = y ∧ x ∈ U) ∨ TransGen (τ.CausalStepOfClass m U) x y

end Def

variable {g : Metric E M} {τ : TimeOrientation g}

theorem CausalStepOfClass.causalStep {m : ℕ∞ω} {U : Opens M} {x y : M}
    (h : τ.CausalStepOfClass m U x y) : τ.CausalStep U x y := h.imp fun _ h ↦ h.1

theorem TimelikeStepOfClass.timelikeStep {m : ℕ∞ω} {U : Opens M} {x y : M}
    (h : τ.TimelikeStepOfClass m U x y) : τ.TimelikeStep U x y := h.imp fun _ h ↦ h.1

private theorem isRelFamily_leOfClass (m : ℕ∞ω) : Causal.IsRelFamily (τ.LeOfClass m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro U x y (⟨-, h⟩ | h)
    exacts [h, (transGen_mem (fun h ↦ h.causalStep.mem_left) (fun h ↦ h.causalStep.mem_right) h).1]
  · rintro U x y (⟨rfl, h⟩ | h)
    exacts [h, (transGen_mem (fun h ↦ h.causalStep.mem_left) (fun h ↦ h.causalStep.mem_right) h).2]
  · rintro U x y z (⟨rfl, -⟩ | h) (⟨rfl, h'⟩ | h')
    exacts [Or.inl ⟨rfl, h'⟩, Or.inr h', Or.inr h, Or.inr (h.trans h')]
  · rintro U V hVU x y (⟨rfl, h⟩ | h)
    exacts [Or.inl ⟨rfl, hVU h⟩, Or.inr (h.mono fun _ _ ⟨γ, h1, h2⟩ ↦
      ⟨γ, ⟨h1.contMDiffOn, fun t ht ↦ hVU (h1.mem t ht), h1.velocity, h1.source, h1.target⟩, h2⟩)]

private theorem isRelFamily_ltOfClass (m : ℕ∞ω) :
    Causal.IsRelFamily fun U ↦ TransGen (τ.TimelikeStepOfClass m U) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h h' ↦ h.trans h', fun hVU _ _ h ↦ ?_⟩
  · exact (transGen_mem (fun h ↦ h.timelikeStep.causalStep.mem_left)
      (fun h ↦ h.timelikeStep.causalStep.mem_right) h).1
  · exact (transGen_mem (fun h ↦ h.timelikeStep.causalStep.mem_left)
      (fun h ↦ h.timelikeStep.causalStep.mem_right) h).2
  · exact h.mono fun _ _ ⟨γ, h1, h2⟩ ↦
      ⟨γ, ⟨h1.contMDiffOn, fun t ht ↦ hVU (h1.mem t ht), h1.velocity, h1.source, h1.target⟩, h2⟩

variable [FiniteDimensional ℝ E] [T2Space M]
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n)
include hm hmn hk hg

/-- **A geodesic segment `t ↦ exp (t v)` is of class C^m**, for a C^n metric, `m + 1 ≤ n`, whatever its
causal character. -/
theorem _root_.Lorentz.Metric.contMDiffOn_exp_smul {x : M} {v : TangentSpace 𝓘(ℝ, E) x} {J : Set ℝ}
    (hJ : ∀ t ∈ J, (⟨x, t • v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) J := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) (m + 1) M := .of_le (hmn.trans (le_self_add.trans hk))
  have h6 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E).tangent m
      (fun t : ℝ ↦ (⟨x, t • v⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
    intro t
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_const, ?_⟩
    set T := trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := M)) x
    have hb : x ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have h7 : (fun t : ℝ ↦ (T ⟨x, t • v⟩).2) = fun t ↦ t • (T ⟨x, v⟩).2 :=
      funext fun t ↦ (T.linear ℝ hb).map_smul t v
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun t : ℝ ↦ t • (T ⟨x, v⟩).2) ?_
      (Eventually.of_forall fun t ↦ congrFun h7 t)
    exact contMDiffAt_iff_contDiffAt.2 (by fun_prop)
  exact (Metric.contMDiffOn_exp hm hmn hk hg).comp h6.contMDiffOn hJ

/-- The geodesic between two points of a convex set is of class C^m. -/
private theorem contMDiffOn_geodesic {V : Opens M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x}
    (hw : g.IsConvexNormal m (V : Set M) w) {x y : M} (hx : x ∈ V) (hy : y ∈ V) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m (fun t : ℝ ↦ g.exp ⟨x, t • w x y⟩) (Icc 0 1) := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  have hg2 := hg.of_le (two_le_of_succ_le hm hmn)
  have h1 : (⟨x, w x y⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain := (hw.exp_eq x hx y hy).1
  have h2 : (1 : ℝ) ∈ g.geodesicTimes x (w x y) := by
    change (⟨x, (1 : ℝ) • w x y⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain
    rwa [one_smul]
  exact Metric.contMDiffOn_exp_smul hm hmn hk hg fun t ht ↦
    (Metric.isGeodesicOn_geodesicTimes hg2 (x := x) (v := w x y)).1.out
      (Metric.zero_mem_geodesicTimes hg2) h2 ht

/-- **`≤` does not depend on the regularity of the causal curves**: for a C^n metric, `m + 1 ≤ n`, the piecewise C¹
causal curves and the piecewise C^m ones give the same relation, on every open set. For a smooth metric, `m = ∞`:
the relation of the package is the one of the piecewise smooth curves. -/
theorem causality_le_iff_leOfClass {W : Opens M} {x y : M} :
    τ.causality.le W x y ↔ τ.LeOfClass m W x y := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  have hg2 := hg.of_le (two_le_of_succ_le hm hmn)
  refine ⟨fun hxy ↦ ?_, fun h ↦ h.imp_right fun h ↦ h.mono fun _ _ h ↦ h.causalStep⟩
  obtain ⟨c, hc, rfl, rfl⟩ := (τ.causality_causallyArcConnected W le_top x y).1.1 hxy
  refine Causal.CurveOn.rel_of_lt (a := 0) (b := 1) (isRelFamily_leOfClass (m : ℕ∞ω))
    ⟨hc.mem, fun t ht N hNW htN ↦ ?_⟩ le_rfl zero_lt_one le_rfl
  obtain ⟨V, hVN, htV, -, w, hw⟩ := Metric.exists_isConvexNormal hm hmn hk hg (x₀ := c t)
    (N.isOpen.mem_nhds htN)
  let V₀ : Opens M := ⟨V, hw.isOpen⟩
  have hw₀ : g.IsConvexNormal m (V₀ : Set M) w := hw
  have hVN : V₀ ≤ N := hVN
  obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht V₀ (hVN.trans hNW) htV
  refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
  have h4 := hrel s hs s' hs' h1 h2 h3
  have hsV : c s ∈ V₀ := τ.causality.le_mem_left h4
  by_cases hne : c s' = c s
  · exact .inl ⟨hne.symm, hVN hsV⟩
  · have h5 := hw₀.isArc_of_le hm0 hg2 h4 hne
    exact .inr (.single ⟨_, ⟨h5.contMDiffOn, fun r hr ↦ hVN (h5.mem r hr), h5.velocity, h5.source,
      h5.target⟩, contMDiffOn_geodesic hm hmn hk hg hw₀ hsV (τ.causality.le_mem_right h4)⟩)

/-- **`≪` does not depend on the regularity of the timelike curves.** -/
theorem causality_lt_iff_ofClass {W : Opens M} {x y : M} :
    τ.causality.lt W x y ↔ TransGen (τ.TimelikeStepOfClass m W) x y := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  have hg2 := hg.of_le (two_le_of_succ_le hm hmn)
  refine ⟨fun hxy ↦ ?_, fun h ↦ h.mono fun _ _ h ↦ h.timelikeStep⟩
  obtain ⟨c, hc, rfl, rfl⟩ := (τ.causality_causallyArcConnected W le_top x y).2.1 hxy
  refine Causal.CurveOn.rel_of_lt (a := 0) (b := 1) (isRelFamily_ltOfClass (m : ℕ∞ω))
    ⟨hc.mem, fun t ht N hNW htN ↦ ?_⟩ le_rfl zero_lt_one le_rfl
  obtain ⟨V, hVN, htV, -, w, hw⟩ := Metric.exists_isConvexNormal hm hmn hk hg (x₀ := c t)
    (N.isOpen.mem_nhds htN)
  let V₀ : Opens M := ⟨V, hw.isOpen⟩
  have hw₀ : g.IsConvexNormal m (V₀ : Set M) w := hw
  have hVN : V₀ ≤ N := hVN
  obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht V₀ (hVN.trans hNW) htV
  refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
  have h4 := hrel s hs s' hs' h1 h2 h3
  have h5 := hw₀.isArc_of_lt hm0 hg2 h4
  exact .single ⟨_, ⟨h5.contMDiffOn, fun r hr ↦ hVN (h5.mem r hr), h5.velocity, h5.source, h5.target⟩,
    contMDiffOn_geodesic hm hmn hk hg hw₀ (τ.causality.lt_mem_left h4) (τ.causality.lt_mem_right h4)⟩

/-- **Global hyperbolicity with the causal curves of class C^m** (O'Neill, Def. 14.20; `m = ∞`: piecewise
smooth curves, the paper's): every neighbourhood `U` of a point contains a neighbourhood `V` such that the
points of the causal curves with ends in `V` are in `U`; and `J⁺(p) ∩ J⁻(q)` is compact for `p < q`. -/
theorem globallyHyperbolic_iff_ofClass : τ.causality.GloballyHyperbolic ↔
    (∀ p : M, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ a ∈ V, ∀ b ∈ V, ∀ z, τ.LeOfClass m ⊤ a z →
      τ.LeOfClass m ⊤ z b → z ∈ U) ∧
      ∀ p q : M, τ.LeOfClass m ⊤ p q → p ≠ q →
        IsCompact {z | τ.LeOfClass m ⊤ p z ∧ τ.LeOfClass m ⊤ z q} := by
  have h1 : ∀ x y : M, τ.LeOfClass m ⊤ x y ↔ τ.causality.le ⊤ x y := fun x y ↦
    (causality_le_iff_leOfClass hm hmn hk hg).symm
  have h2 : ∀ p q : M, {z | τ.causality.le ⊤ p z ∧ τ.causality.le ⊤ z q} = τ.causality.diamond ⊤ p q := by
    intro p q
    ext z
    exact Causal.Causality.mem_diamond.symm
  simp only [h1, h2]
  rw [globallyHyperbolic_iff, Causal.Causality.stronglyCausal_iff_diamond_subset]
  have h3 : ∀ p q : M, τ.causality.Jplus ⊤ {p} ∩ τ.causality.Jminus ⊤ {q} = τ.causality.diamond ⊤ p q :=
    fun p q ↦ inter_comm _ _
  simp only [h3]
  have h4 : ∀ (V U : Set M), (∀ a ∈ V, ∀ b ∈ V, τ.causality.diamond ⊤ a b ⊆ U) ↔
      ∀ a ∈ V, ∀ b ∈ V, ∀ z, τ.causality.le ⊤ a z → τ.causality.le ⊤ z b → z ∈ U := fun V U ↦
    forall₄_congr fun a _ b _ ↦ ⟨fun h z h5 h6 ↦ h (Causal.Causality.mem_diamond.2 ⟨h5, h6⟩),
      fun h z hz ↦ h z (Causal.Causality.mem_diamond.1 hz).1 (Causal.Causality.mem_diamond.1 hz).2⟩
  simp only [h4]
  refine and_congr_right fun h5 ↦ ⟨fun h p q _ _ ↦ h p q, fun h ↦
    Causal.Causality.isCompact_diamond_of_lt
      (Causal.Causality.stronglyCausal_iff_diamond_subset.2 ?_).isCausal h⟩
  simpa only [h4] using h5

end TimeOrientation

end Lorentz
