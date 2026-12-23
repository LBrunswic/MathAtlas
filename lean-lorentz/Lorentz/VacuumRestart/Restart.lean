import Lorentz.VacuumRestart.LocalUniqueness
import Lorentz.VacuumRestart.Foot

/-!
# The restart at a corresponding boundary point, and Sbierski's Theorem 3.6 for a class with local uniqueness

Target T-loc-vacuum-restart (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). **No label is marked.**
Source: Sbierski (arXiv:1309.7591), `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`, Thm 3.6 (`:537–540`), proof
`:662–702`; label `mghdthm:NotMCGHD`:

> Let $M$ and $M'$ be GHDs of the same initial data, and say $U$ is a CGHD of $M$ and $M'$. If there are corresponding
> boundary points of $U$ in $M$ and $M'$, then there exists a strictly larger extension of $U$ that is also a CGHD of $M$
> and $M'$. In particular, $U$ is not the MCGHD of $M$ and $M'$.

`P` is a class of metrics with `LocalUniqueness E K P`, and the metrics of the two spacetimes are in `P`. In the namespace
`TimeOrientation.IsCommonDevelopment`:

* `exists_isMorOn_of_localUniqueness`: at a corresponding boundary point with (3.10) there are a point `r₀ ∈ ∂U`, again with
  (3.10), and a morphism `f` on a neighbourhood `O` of `r₀` with `f = ψ` on `O ∩ U`.
* `sbierski_theorem_3_6`: **Theorem 3.6**, for the Cauchy surfaces of the timelike curves. `exists_larger_future`, `_past`: the
  same from a given point with (3.10).
* `restart_future`, `restart_past`: **the restart for ETT's Cauchy surfaces**, the form of the fields `restart_future`,
  `restart_past` of `Causal.CBG.Geometry`; `VacuumRestart/Structure` has them for `LorentzStructure`.

The proof is Sbierski's: Lemma 3.9 gives `p` with (3.10); Lemma 3.8 the smooth extension `φ` of `ψ` near `p`, isometric with
all derivatives at the points of `closure U`; the slice `S'` is a level of the time separation, in `closure U`, through
`r₀ ∈ ∂U`; local uniqueness gives `f` with the first jet of `φ` along `S'`; `f = ψ` in `U` near `r₀`
(`VacuumRestart/Foot`); then `ψ` and `f` together on a larger globally hyperbolic open set.

## Hypothesis checklist

| paper | here |
|---|---|
| `M`, `M'` GHDs of the same data, `U` a CGHD | ✓ `IsCommonDevelopment`: smooth, time oriented, globally hyperbolic, `S` a Cauchy surface of `M` and `U`, `ψ(S)` one of `M'`, `ψ` an injective morphism |
| the vacuum equation | replaced by a class `P` of metrics |
| Thm 2.6 | ⚠ replaced by the named hypothesis `LocalUniqueness E K P`; for `Ric = 0` a theorem, `vacuumLocalUniqueness` |
| corresponding boundary points `p ∈ ∂U`, `p' ∈ ∂ψ(U)` | ✓ carried |
| the same dimension | ✓ carried: both modelled on `E`, of finite dimension; `dim K + 1 = dim E`, which only names a model for the slices |
| `M`, `M'` connected, Hausdorff | ✓ carried; second countable is not asked, except in the ETT forms (`M` only) |

## SCOPE (disclosed)

* `U'` is not the paper's `U ∪ N`: it is `U ∪ (I⁻(q) ∩ I⁺(S))` for a `q` close to `r₀`
  (`IsTimelikeCauchyOn.slice_future`, `causality_slice_future`).
* That the metric of `U'` is in the class (for the paper: that `U'` is vacuum) is not stated. It holds for a class that
  passes to open subsets.
* `M` and `M'` are in one universe, as in `LocalUniqueness`.

## What the source leaves unsaid

* l. 695: that neighbourhoods of `S'` and of `ψ(S')` are globally hyperbolic with these Cauchy surfaces.
  `exists_doubleCone` has it near one point, which is enough. Nor is `S'` shown to be connected, as the data of Thm 2.6
  are; the piece used here is a ball of a chart.
* l. 697: « the same continuity argument […] applied to `N ∩ closure U` »: it uses that the points of `N ∩ closure U` are
  joined to `S'` by curves of `closure U`. `IsSlice.eventually_exists_foot` has it near `r₀`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {gM : Metric E M} {gN : Metric E N} {τM : TimeOrientation gM} {τN : TimeOrientation gN}

/-- The derivative of `φ` at a point of `closure U`, where `φ` is the restriction of a morphism on `U` and is isometric at
the points of `closure U`, preserves the time orientation. -/
theorem isFutureTimelike_mfderiv_of_mem_closure {U : Opens M} {ψ φ : M → N} (hψ : τM.IsMorOn τN ∞ U ψ) {s : Set M}
    (hs : IsOpen s) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ s) (hφψ : EqOn φ ψ (s ∩ U)) {x : M} (hx : x ∈ s)
    (hxU : x ∈ closure (U : Set M)) (hi : ∀ v w : TangentSpace 𝓘(ℝ, E) x,
      gN.val (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x w) = gM.val x v w) :
    τN.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (τM.field x)) := by
  have h1 : gN.IsTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (τM.field x)) := by
    change gN.val _ _ _ < 0
    rw [hi]; exact τM.timelike x
  refine ⟨h1, lt_of_le_of_ne ?_ (τN.val_field_ne_zero h1.isCausalVector)⟩
  have hj := TimeOrientation.continuousOn_val_field_mfderiv τM τN hs hφ
  have hcl : x ∈ closure (s ∩ (U : Set M)) := hs.inter_closure ⟨hx, hxU⟩
  haveI : NeBot (𝓝[s ∩ (U : Set M)] x) := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine le_of_tendsto ((hj x hx).mono_left (nhdsWithin_mono x (inter_subset_left (t := (U : Set M))))) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h3 : φ =ᶠ[𝓝 z] ψ := eventually_of_mem ((hs.inter U.isOpen).mem_nhds hz) hφψ
  have h4 : φ z = ψ z := h3.self_of_nhds
  have h5 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ z : E →L[ℝ] E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ z := h3.mfderiv_eq
  have key : ∀ (a b : N) (v : E), a = b → gN.form a (τN.field a) v = gN.form b (τN.field b) v := by
    rintro a _ v rfl; rfl
  change gN.form (φ z) (τN.field (φ z)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ z (τM.field z) : E) ≤ 0
  rw [key _ _ _ h4]
  refine le_of_lt ((congrArg (fun L : E →L[ℝ] E ↦ gN.form (ψ z) (τN.field (ψ z)) (L (τM.field z))) h5).trans_lt ?_)
  exact hψ.val_field_neg z hz.2

namespace TimeOrientation.IsCommonDevelopment

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}
  {U : Opens M} {ψ : M → N} {S : Set M}

/-- **The restart, before the enlargement of `U`** (Sbierski, Thm 3.6, l. 662–697). `U` is a common development of `M` and `N`,
with the isometric embedding `ψ`, both metrics in a class with local uniqueness. The point `p ∈ ∂U` has a corresponding point
and satisfies (3.10), `J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}`. Then some `r₀ ∈ ∂U` satisfies (3.10) and has a neighbourhood `O` with a morphism
`f : O → N` that agrees with `ψ` on `O ∩ U`. -/
theorem exists_isMorOn_of_localUniqueness [PreconnectedSpace M] (hP : LocalUniqueness.{u, v, w} E K P)
    (hK : finrank ℝ K + 1 = finrank ℝ E) (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞) (hPM : P M gM)
    (hPN : P N gN) (h : τM.IsCommonDevelopment τN ∞ ∞ U ψ S) {p : M} {q : N} (hp : p ∈ frontier (U : Set M))
    (hpq : Causal.CBG.Corresponds (U : Set M) ψ p q)
    (h310 : τM.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τM.causality.Jplus ⊤ S = {p}) :
    ∃ r₀ ∈ frontier (U : Set M),
      τM.causality.Jminus ⊤ {r₀} ∩ frontier (U : Set M) ∩ τM.causality.Jplus ⊤ S = {r₀} ∧
      ∃ (O : Opens M) (f : M → N), r₀ ∈ O ∧ τM.IsMorOn τN ∞ O f ∧ EqOn f ψ (O ⊓ U : Opens M) := by
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1i : (1 : ℕ∞ω) ≤ ∞ := ENat.one_le_iff_ne_zero_withTop.2 hi
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have hgM2 := hgM.of_le h2i
  have hgN2 := hgN.of_le h2i
  -- Lemma 3.8: the smooth extension `φ` of `ψ` near `p`
  obtain ⟨-, Ψ, hΨψ, -, -, -, hΨ⟩ := h.sbierski_lemma_3_8 rfl hgM hgN
  obtain ⟨φ, hpφ, hφ, hφ', hφΨ, -, hφi, hφj⟩ := hΨ p (.inr ⟨hp, q, hpq⟩)
  have hφψ : EqOn φ ψ (φ.source ∩ U) := fun x hx ↦ (hφΨ ⟨hx.1, .inl hx.2⟩).trans (hΨψ hx.2)
  -- the slice
  obtain ⟨V, W, w, q', r₀, c, hVφ, hsl, h310'⟩ := exists_isSlice_of_isTimelikeCauchyOn (m := ⊤) (by simp)
    (n := ∞) (k := ∞) (by simp) (by simp) hgM h.globallyHyperbolic h.subset h.cauchy h.cauchyOn hp
    (h310.symm.subset rfl).2 h310.subset (φ.open_source.mem_nhds hpφ)
  have hWV : W ≤ V := subset_closure.trans hsl.closure_subset
  have hWφ : (W : Set M) ⊆ φ.source := fun x hx ↦ hVφ (subset_closure (hWV hx))
  have hjet : FirstJetAgree τM τN φ (φ.source ∩ closure (U : Set M)) := by
    have key : ∀ x ∈ φ.source ∩ closure (U : Set M), ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, x ∈ e.source →
        gN.pullCoordIn φ e (e x) = gM.coordIn e (e x) ∧
          fderiv ℝ (gN.pullCoordIn φ e) (e x) = fderiv ℝ (gM.coordIn e) (e x) := fun x hx e he hxe ↦
      eq_and_fderiv_eq_of_iteratedFDeriv_eq (hφj e he x hx hxe 0) (hφj e he x hx hxe 1)
    exact ⟨fun x hx e he hxe ↦ (key x hx e he hxe).1, fun x hx e he hxe ↦ (key x hx e he hxe).2, fun x hx ↦
      isFutureTimelike_mfderiv_of_mem_closure h.isMorOn φ.open_source (hφ.of_le h1i) hφψ hx.1 hx.2 (hφi x hx)⟩
  -- the level set, with a function that increases to the future
  have hV1 := hsl.convex.of_le (m' := 1) (by exact_mod_cast le_top)
  have hVi : (((⊤ : ℕ∞) : ℕ∞ω)) ≠ 0 := by simp
  let U₁ : Opens M := ⟨{r | τM.causality.lt V r q'}, τM.isOpen_setOf_lt V q'⟩ ⊓ (W ⊓
    ⟨τM.causality.Iplus ⊤ S, Causal.Causality.isOpen_Iplus⟩)
  let F : M → ℝ := fun x ↦ -τM.pastTimeSep V w q' x
  have hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F U₁ :=
    ((hsl.convex.contMDiffOn_succ_pastTimeSep (τ := τM) hVi hgM2 hgM (k := ∞) le_rfl q').mono
      fun x hx ↦ hx.1).neg
  have hgrad : ∀ x ∈ U₁, F x = -c → ∃ v, τM.IsFutureTimelike (x := x) (-v) ∧ gM.HasGradient F x v := by
    intro x hx _
    have hd := hsl.convex.hasMFDerivAt_pastTimeSep (τ := τM) hVi hgM2 hx.1
    refine ⟨-((τM.pastTimeSep V w q' x)⁻¹ • w x q'), ?_, fun v ↦ ?_⟩
    · rw [neg_neg]; exact hsl.convex.isFutureTimelike_gradient hVi hgM2 hx.1
    · have h2 := hV1.hasGradient_pastTimeSep hgM2 hx.1 v
      have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F x : E →L[ℝ] ℝ) =
          -(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (τM.pastTimeSep V w q') x : E →L[ℝ] ℝ) := hd.mdifferentiableAt.hasMFDerivAt.neg.mfderiv
      rw [map_neg]
      refine (congrArg Neg.neg h2).trans ?_
      exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h3).symm
  have hsub : {x | x ∈ U₁ ∧ F x = -c} ⊆ φ.source ∩ closure (U : Set M) := fun x hx ↦
    ⟨hWφ hx.1.2.1, hsl.mem_closure x hx.1.2.1 (Causal.Causality.Iplus_subset_Jplus hx.1.2.2) (neg_inj.1 hx.2)⟩
  have hr₀ : r₀ ∈ U₁ := ⟨TimeOrientation.lt_of_pastTimeSep_pos (hsl.pos.trans_eq hsl.point_eq.symm),
    hsl.point_mem, hsl.point_mem_Iplus⟩
  -- local uniqueness
  obtain ⟨O, f, hrO, hOφ, hf, hfφ⟩ := hP.exists_isMorOn hgM hgN hPM hPN hK hF hgrad hφ hφ' (hjet.mono hsub) hr₀
    (neg_inj.2 hsl.point_eq) (hWφ hsl.point_mem)
  -- `f = ψ` in `U` near `r₀`
  have hcv := h.cauchy.causallyConvexIn (m := ⊤) (by simp) (n := ∞) (k := ∞) (by simp) (by simp) hgM h.cauchyOn
    h.globallyHyperbolic.1
  have hfoot := hsl.eventually_exists_foot hVi hgM2 hcv
    (inter_mem (O.isOpen.mem_nhds hrO) (U₁.isOpen.mem_nhds hr₀))
  obtain ⟨O', hO', hO'o, hrO'⟩ := mem_nhds_iff.1 (inter_mem hfoot (O.isOpen.mem_nhds hrO))
  refine ⟨r₀, hsl.point_mem_frontier, h310'.antisymm ?_, ⟨O', hO'o⟩, f, hrO', hf.mono fun x hx ↦ (hO' hx).2,
    fun x hx ↦ ?_⟩
  · rintro _ rfl
    exact ⟨⟨Causal.Precausality.mem_Jminus_singleton.2 (τM.causality.le_refl trivial), hsl.point_mem_frontier⟩,
      Causal.Causality.Iplus_subset_Jplus hsl.point_mem_Iplus⟩
  · obtain ⟨γ, hγ, hγO, hγ1, -, -, hγ0, hγU⟩ := (hO' hx.1).1 hx.2
    have h0 := hγO (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    have h2 := Metric.eq_of_firstOrderEqAt_foot rfl hgM2 hgN2 h2i φ.open_source h.isMorOn.1 hf.1 (hφ.of_le h1i) hφψ hγ
      (fun t ht ↦ (hγO ht).1) (fun t ht ↦ hOφ (hγO ht).1) hγU (hfφ _ h0.1 h0.2 (neg_inj.2 hγ0))
    rwa [hγ1] at h2

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N] [FiniteDimensional ℝ E] in
/-- `ψ` on `U` and a morphism `f` on `O` that agrees with `ψ` on `O ∩ U` give a morphism on every open `U' ⊆ U ∪ O`. -/
theorem _root_.Lorentz.TimeOrientation.IsMorOn.exists_union {l : ℕ∞ω} {O U' : Opens M} {f : M → N}
    (hψ : τM.IsMorOn τN l U ψ) (hf : τM.IsMorOn τN l O f) (heq : EqOn f ψ (O ⊓ U : Opens M))
    (hU' : (U' : Set M) ⊆ U ∪ O) : ∃ ψ' : M → N, τM.IsMorOn τN l U' ψ' ∧ EqOn ψ' ψ U := by
  classical
  refine ⟨(U : Set M).piecewise ψ f, .of_locally fun x hx ↦ ?_, piecewise_eqOn _ _ _⟩
  by_cases hxU : x ∈ (U : Set M)
  · exact ⟨U ⊓ U', inf_le_right, ⟨hxU, hx⟩, (hψ.mono inf_le_left).congr
      fun y hy ↦ (piecewise_eq_of_mem _ _ _ hy.1).symm⟩
  · refine ⟨O ⊓ U', inf_le_right, ⟨(hU' hx).resolve_left hxU, hx⟩, (hf.mono inf_le_left).congr fun y hy ↦ ?_⟩
    by_cases hyU : y ∈ (U : Set M)
    · rw [piecewise_eq_of_mem _ _ _ hyU]; exact heq ⟨hy.1, hyU⟩
    · rw [piecewise_eq_of_notMem _ _ _ hyU]

section Restart

variable [ConnectedSpace M] (hP : LocalUniqueness.{u, v, w} E K P) (hK : finrank ℝ K + 1 = finrank ℝ E)
  (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞) (hPM : P M gM) (hPN : P N gN)
include hP hK hgM hgN hPM hPN

/-! ### The restart, for the Cauchy surfaces of the timelike curves -/

/-- **The restart at a future corresponding boundary point**, for the Cauchy surfaces of the timelike curves: at a
corresponding `p ∈ ∂U` with `J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}`, the common development `U` has a strictly larger one `U'`, whose
embedding extends `ψ`. -/
theorem exists_larger_future (h : τM.IsCommonDevelopment τN ∞ ∞ U ψ S) {p : M} {q : N}
    (hp : p ∈ frontier (U : Set M)) (hpq : Causal.CBG.Corresponds (U : Set M) ψ p q)
    (h310 : τM.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τM.causality.Jplus ⊤ S = {p}) :
    ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ EqOn ψ' ψ U ∧ τM.causality.GloballyHyperbolicOn U' ∧
      τM.IsCommonDevelopment τN ∞ ∞ U' ψ' S := by
  obtain ⟨r₀, hr₀, h310', O, f, hrO, hf, hfψ⟩ := h.exists_isMorOn_of_localUniqueness hP hK hgM hgN hPM hPN hp hpq h310
  obtain ⟨U', -, hlt, hU'O, -, hGH, hC⟩ := h.cauchy.slice_future (m := ⊤) (by simp) (n := ∞) (k := ∞) (by simp)
    (by simp) hgM h.globallyHyperbolic h.subset h.cauchyOn hr₀ h310' (O.isOpen.mem_nhds hrO)
  obtain ⟨ψ', hψ', heq⟩ := h.isMorOn.exists_union hf hfψ hU'O
  have himg : ψ' '' S = ψ '' S := image_congr fun x hx ↦ heq (h.subset hx)
  have hinj : InjOn ψ' U' := by
    have h1 := TimeOrientation.injective_of_mapsTo_isTimelikeCauchyOn (m := ⊤) (S := (Subtype.val ⁻¹' S : Set U'))
      (S' := ψ '' S) rfl (by simp) (n := ∞) (k := ∞) (by simp) (by simp) (hgM.restrict U') hgN
      (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
      ((TimeOrientation.IsMorOn.restrict_iff (by simp)).1 hψ') h.globallyHyperbolic'.1 (hC.restrict (by simp))
      h.cauchy' (fun x hx ↦ ⟨x.1, hx, (heq (h.subset hx)).symm⟩) fun x hx y hy hxy ↦ Subtype.ext
        (h.injOn (h.subset hx) (h.subset hy) ((heq (h.subset hx)).symm.trans (hxy.trans (heq (h.subset hy)))))
    exact fun x hx y hy hxy ↦ congrArg Subtype.val (@h1 ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  exact ⟨U', ψ', hlt, heq, hGH, hψ', hinj, h.globallyHyperbolic, h.globallyHyperbolic', h.subset.trans hlt.le,
    h.cauchy, hC, himg ▸ h.cauchy'⟩

/-- **The restart at a past corresponding boundary point**: `J⁺(p) ∩ ∂U ∩ J⁻(S) = {p}`. -/
theorem exists_larger_past (h : τM.IsCommonDevelopment τN ∞ ∞ U ψ S) {p : M} {q : N}
    (hp : p ∈ frontier (U : Set M)) (hpq : Causal.CBG.Corresponds (U : Set M) ψ p q)
    (h310 : τM.causality.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ τM.causality.Jminus ⊤ S = {p}) :
    ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ EqOn ψ' ψ U ∧ τM.causality.GloballyHyperbolicOn U' ∧
      τM.IsCommonDevelopment τN ∞ ∞ U' ψ' S := by
  obtain ⟨U', ψ', h1, h2, h3, h4⟩ := (h.reverse (by simp)).exists_larger_future hP hK hgM hgN hPM hPN hp hpq
    (by rw [reverse_causality]; exact h310)
  rw [reverse_causality] at h3
  have h5 := h4.reverse (by simp)
  rw [reverse_reverse, reverse_reverse] at h5
  exact ⟨U', ψ', h1, h2, Causal.Causality.dual_globallyHyperbolicOn.1 h3, h5⟩

/-- **Sbierski 1309.7591, Theorem 3.6** (`Maximal_GHD2.tex:537–540`), **for a class of metrics with local uniqueness** in place of
the vacuum equation. `U` is a common globally hyperbolic development of `M` and `N`, with the isometric embedding `ψ : U → N`.
If it has corresponding boundary points `p ∈ ∂U` and `q ∈ ∂ψ(U)`, there is a strictly larger common globally hyperbolic
development `U'` of `M` and `N`, whose embedding `ψ'` extends `ψ`. In particular `U` does not contain every common development
with the values of `ψ` on `S`: it is not the maximal one. -/
theorem sbierski_theorem_3_6 [ConnectedSpace N] (h : τM.IsCommonDevelopment τN ∞ ∞ U ψ S)
    (hc : ∃ p ∈ frontier (U : Set M), ∃ q ∈ frontier (ψ '' U), Causal.CBG.Corresponds (U : Set M) ψ p q) :
    (∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ EqOn ψ' ψ U ∧ τM.causality.GloballyHyperbolicOn U' ∧
      τM.IsCommonDevelopment τN ∞ ∞ U' ψ' S) ∧
    ¬ ∀ (V : Opens M) (χ : M → N), τM.IsCommonDevelopment τN ∞ ∞ V χ S → EqOn χ ψ S → V ≤ U := by
  have key : ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ EqOn ψ' ψ U ∧ τM.causality.GloballyHyperbolicOn U' ∧
      τM.IsCommonDevelopment τN ∞ ∞ U' ψ' S := by
    obtain ⟨p, hp, q, hq, hpq⟩ := hc
    have hpU : p ∉ U := fun h1 ↦ by rw [U.isOpen.frontier_eq] at hp; exact hp.2 h1
    rcases h.cauchy.mem_or (m := ⊤) (by simp) (n := ∞) (k := ∞) (by simp) (by simp) hgM p with h1 | h1 | h1
    · exact absurd (h.subset h1) hpU
    · obtain ⟨p', ⟨hp', q', -, hpq'⟩, h310⟩ := h.sbierski_lemma_3_9 rfl hgM hgN
        ⟨p, ⟨hp, q, hq, hpq⟩, Causal.Causality.Iplus_subset_Jplus h1⟩
      exact h.exists_larger_future hP hK hgM hgN hPM hPN hp' hpq' h310
    · obtain ⟨p', ⟨hp', q', -, hpq'⟩, h310⟩ := h.sbierski_lemma_3_9_past rfl hgM hgN
        ⟨p, ⟨hp, q, hq, hpq⟩, Causal.Causality.Iminus_subset_Jminus h1⟩
      exact h.exists_larger_past hP hK hgM hgN hPM hPN hp' hpq' h310
  refine ⟨key, fun hmax ↦ ?_⟩
  obtain ⟨U', ψ', hlt, heq, -, h'⟩ := key
  exact not_le_of_gt hlt (hmax U' ψ' h' (heq.mono h.subset))

/-! ### The restart, for the Cauchy surfaces of ETT -/

/-- **The restart at a future corresponding boundary point**, for ETT's Cauchy surfaces: the field `restart_future` of
`Causal.CBG.Geometry`, whose hypotheses on `U` and `ψ(U)` that are not used are left out. -/
theorem restart_future [SecondCountableTopology M] (hψ : τM.IsMorOn τN ∞ U ψ) (hinj : InjOn ψ U)
    (hGM : τM.causality.GloballyHyperbolic) (hGN : τN.causality.GloballyHyperbolic) (hSU : S ⊆ U)
    (hS : τM.causality.IsCauchySurface S) (hSU' : τM.causality.IsCauchySurfaceOn U S)
    (hS' : τN.causality.IsCauchySurface (ψ '' S)) {p : M} {q : N} (hp : p ∈ frontier (U : Set M))
    (h310 : τM.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τM.causality.Jplus ⊤ S = {p})
    (hpq : MapClusterPt q (𝓝[(U : Set M)] p) ψ) :
    ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ τM.IsMorOn τN ∞ U' ψ' ∧ EqOn ψ' ψ U ∧
      τM.causality.GloballyHyperbolicOn U' ∧ τM.causality.IsCauchySurfaceOn U' S := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have h : τM.IsCommonDevelopment τN ∞ ∞ U ψ S := .of_isCauchySurface (by simp) hψ hinj hGM hGN hSU hS hSU' hS'
  obtain ⟨r₀, hr₀, h310', O, f, hrO, hf, hfψ⟩ := h.exists_isMorOn_of_localUniqueness hP hK hgM hgN hPM hPN hp
    (Causal.CBG.corresponds_iff_mapClusterPt.2 hpq) h310
  obtain ⟨U', hlt, hU'O, hGH, hC⟩ := τM.causality_slice_future (hgM.isLocallyLipschitz_of_one_le (by simp)) U S hGM
    hSU hS hSU' r₀ hr₀ (h310'.symm.subset rfl).2 h310' O hrO
  obtain ⟨ψ', hψ', heq⟩ := hψ.exists_union hf hfψ hU'O
  exact ⟨U', ψ', hlt, hψ', heq, hGH, hC⟩

/-- **The restart at a past corresponding boundary point**, for ETT's Cauchy surfaces: the field `restart_past`. -/
theorem restart_past [SecondCountableTopology M] (hψ : τM.IsMorOn τN ∞ U ψ) (hinj : InjOn ψ U)
    (hGM : τM.causality.GloballyHyperbolic) (hGN : τN.causality.GloballyHyperbolic) (hSU : S ⊆ U)
    (hS : τM.causality.IsCauchySurface S) (hSU' : τM.causality.IsCauchySurfaceOn U S)
    (hS' : τN.causality.IsCauchySurface (ψ '' S)) {p : M} {q : N} (hp : p ∈ frontier (U : Set M))
    (h310 : τM.causality.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ τM.causality.Jminus ⊤ S = {p})
    (hpq : MapClusterPt q (𝓝[(U : Set M)] p) ψ) :
    ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ τM.IsMorOn τN ∞ U' ψ' ∧ EqOn ψ' ψ U ∧
      τM.causality.GloballyHyperbolicOn U' ∧ τM.causality.IsCauchySurfaceOn U' S := by
  obtain ⟨U', ψ', h1, h2, h3, h4, h5⟩ := restart_future (τM := τM.reverse) (τN := τN.reverse) hP hK hgM hgN hPM hPN
    hψ.reverse hinj (by rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hGM)
    (by rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hGN) hSU
    (by rw [reverse_causality]; exact Causal.Causality.dual_isCauchySurfaceOn.2 hS)
    (by rw [reverse_causality]; exact Causal.Causality.dual_isCauchySurfaceOn.2 hSU')
    (by rw [reverse_causality]; exact Causal.Causality.dual_isCauchySurfaceOn.2 hS') hp
    (by rw [reverse_causality]; exact h310) hpq
  rw [reverse_causality] at h4 h5
  have h6 := h2.reverse
  rw [reverse_reverse, reverse_reverse] at h6
  exact ⟨U', ψ', h1, h6, h3, Causal.Causality.dual_globallyHyperbolicOn.1 h4,
    Causal.Causality.dual_isCauchySurfaceOn.1 h5⟩

end Restart

end TimeOrientation.IsCommonDevelopment

end Lorentz
