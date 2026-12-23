import Lorentz.QuasilinearEquation
import Lorentz.SliceLevel
import Lorentz.SmoothCausal
import Lorentz.QuasilinearSlice.Region

/-!
# The restart for the solutions of (4.61): ERS, Theorem 4.64, Steps 3 to 5

Programme target T-loc-quasilinear-slice (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:889–912`.

> Since $u_1$ and $u_2$ agree on $V_0$, by continuity they (and their derivatives) also agree on
> $\Sigma \subseteq \overline{V}_0 \cap U_1 \cap U_2$. (`:909`)

* `TimeOrientation.restrictOfLE_isCauchySurfaceOn_iff`, `restrictOfLE_globallyHyperbolic_iff`: a spacetime `U` restricted to `W ⊆ U`.
* `eq_and_fderiv_eq_of_mem_closure`: the sentence quoted.
* `exists_larger_future`: **the restart**. `u₁` solves (4.61) on `U₁`, `u₂` on `L ⊆ U₁`; `O ⊆ L` is open, `u₁ = u₂` on `O`, `S ∩ L ⊆ O` and `S` is a
  Cauchy surface of `O`; `p ∈ ∂O ∩ L` is in the future of `S`, with (4.65). Then there is an open `O'`, `O ⊊ O' ⊆ L`, on which `u₁ = u₂`,
  globally hyperbolic, causally convex in `U₁`, with Cauchy surface `S`. `exists_larger`: at a future or past point with (4.65).
* `sliceRestart_isDevelopmentIn`, `sliceRestart_isCommonDevelopment`: `Causal.Causality.SliceRestart`, in the forms of Theorem 4.75
  (the field `step` of `Causal.Causality.RestartsIn`, `L` a component of the overlap) and of Theorem 4.64 (`L = U₁ ∩ U₂`).
* `IsCausalityOf.sliceRestart`: the same for a causality of `V` that is that of `g(u₁, du₁)` on `U₁` only: Theorems 4.79, 4.80, 4.82.

## The proof

In the spacetime `U₁`, Steps 3 and 4 are `Lorentz.TimeOrientation.exists_isSlice`: a level `{τ = c}` of the time separation from a point
`q`, in `closure O`, through `r₀ ∈ ∂O`, with (4.65) at `r₀`. On the level `u₁ = u₂` and `du₁ = du₂`, and `τ` is smooth with timelike
gradient, so `UniqueNear g F` gives `u₁ = u₂` near `r₀`. The enlargement of `O` near `r₀` is `Causal.Causality.exists_cauchy_slice_future`,
which knows no metric. When `S ⊄ O` (Theorem 4.75) the spacetime `U₁` is first replaced by the part where `S ∩ L` is the Cauchy surface
(`Region`).

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth | ✓ carried; Lorentzian along the solutions only |
| `F` smooth, `F(0, 0) = 0` | ⚠ not asked: they enter through `UniqueNear` only |
| `u₁ : U₁ → ℝ`, `u₂ : U₂ → ℝ` developments | ⚠ weakened: `u₁` solves on `U₁`, `u₂` on `L`; `(U₁, g(u₁, du₁))` globally hyperbolic with Cauchy surface `S` in ETT's sense. Of `(U₂, g(u₂, du₂))` nothing is asked; no data |
| Prop. 4.63 on `Σ` (`:911`) | ⚠ named: `UniqueNear g F`, uniqueness near one point; proved for `g` and `F` smooth (`Lorentz.WaveUniqueness`) |
| `U₁ ∩ U₂` connected | not used here |

## SCOPE (disclosed)

* `UniqueNear g F` is a hypothesis. For `g` and `F` smooth it is a theorem, `Lorentz.Quasilinear.smoothUniqueNear` (`Lorentz.WaveUniqueness`); see
  `Smooth`.
* `O'` is not the paper's `V₀ ∪ O`, `O` a neighbourhood of the slice in its two domains of dependence: no domain of dependence is used.

## Differences from the paper's proof

* `:911` uses the domains of dependence of `Σ_W` for `g(u₁)` and `g(u₂)`. The corollary of O'Neill cited at `:909` makes `Σ_W` acausal for both,
  `W` being simply connected and the two metrics equal on `Σ_W`. With uniqueness near one point neither domain is needed.
* `:911`: an inextendible curve of `V₀ ∪ O` that enters `O` meets `Σ_W`, enters `V₀`, and meets `S`; it does so once, `S` being a Cauchy surface of
  `U₁`. Here the enlargement is `O ∪ (I⁻(q) ∩ I⁺(S))` and the statement is `exists_cauchy_slice_future`.
* `:1012–1021`: for Theorem 4.75 see the SCOPE of `Region`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open Causal.GluingGeneric (traceOpens)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

/-! ### The restriction of a spacetime `U` to an open `W ⊆ U`, read in the ambient space -/

namespace TimeOrientation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] {U W : Opens M} {k : Metric E U} (σ : TimeOrientation k) (hW : W ≤ U)

/-- The Cauchy surfaces of the open subsets of `W` are the same for the metric restricted to `W`. -/
theorem restrictOfLE_isCauchySurfaceOn_iff {N : Opens M} (hN : N ≤ W) {S : Set M} :
    (σ.restrictOfLE hW).ambientCausality.IsCauchySurfaceOn N S ↔ σ.ambientCausality.IsCauchySurfaceOn N S :=
  ⟨Causal.Causality.isCauchySurfaceOn_of_agree fun _ h x y ↦ (σ.restrictOfLE_ambientCausality_iff hW (h.trans hN) x y).1,
    Causal.Causality.isCauchySurfaceOn_of_agree fun _ h x y ↦
      (σ.restrictOfLE_ambientCausality_iff hW (h.trans hN) x y).1.symm⟩

theorem restrictOfLE_diamond (x y : M) :
    (σ.restrictOfLE hW).ambientCausality.diamond W x y = σ.ambientCausality.diamond W x y := by
  ext z
  rw [Causal.Causality.mem_diamond, Causal.Causality.mem_diamond, (σ.restrictOfLE_ambientCausality_iff hW le_rfl x z).1,
    (σ.restrictOfLE_ambientCausality_iff hW le_rfl z y).1]

/-- The spacetime `W` with the restricted metric is globally hyperbolic iff the open `W` is, in the ambient reading. -/
theorem restrictOfLE_globallyHyperbolic_iff :
    (σ.restrictOfLE hW).causality.GloballyHyperbolic ↔ σ.ambientCausality.GloballyHyperbolicOn W := by
  have h := fun x y ↦ (σ.restrictOfLE_ambientCausality_iff hW le_rfl x y).1
  rw [← ambientCausality_globallyHyperbolicOn_iff]
  exact ⟨Causal.Causality.globallyHyperbolicOn_of_agree h, Causal.Causality.globallyHyperbolicOn_of_agree fun x y ↦ (h x y).symm⟩

end TimeOrientation

/-! ### The restart -/

namespace Quasilinear

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ} {u₁ u₂ : V → ℝ}

/-- **Two C¹ functions equal on `O` have the same value and the same differential at the points of `closure O`** (`ghd_02_19.tex`, Step 5,
« by continuity they (and their derivatives) also agree on `Σ ⊆ closure V₀` »). -/
theorem eq_and_fderiv_eq_of_mem_closure {L O : Opens V} (h₁ : ContDiffOn ℝ 1 u₁ L) (h₂ : ContDiffOn ℝ 1 u₂ L)
    (hu : EqOn u₁ u₂ O) {x : V} (hx : x ∈ L) (hxO : x ∈ closure (O : Set V)) :
    u₁ x = u₂ x ∧ fderiv ℝ u₁ x = fderiv ℝ u₂ x := by
  have hd : EqOn (fderiv ℝ u₁) (fderiv ℝ u₂) O := fun y hy ↦
    (eventuallyEq_of_mem (O.isOpen.mem_nhds hy) hu).fderiv_eq
  haveI : (𝓝[(O : Set V)] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxO
  have key : ∀ {E : Type u} [TopologicalSpace E] [T2Space E] {a b : V → E}, ContinuousAt a x → ContinuousAt b x →
      EqOn a b O → a x = b x := fun ha hb hab ↦
    tendsto_nhds_unique (ha.mono_left nhdsWithin_le_nhds)
      ((hb.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hab hy).symm))
  have hn := L.isOpen.mem_nhds hx
  refine ⟨tendsto_nhds_unique ((h₁.continuousOn.continuousAt hn).mono_left nhdsWithin_le_nhds)
      (((h₂.continuousOn.continuousAt hn).mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hu hy).symm)), ?_⟩
  exact key ((h₁.continuousOn_fderiv_of_isOpen L.isOpen le_rfl).continuousAt hn)
    ((h₂.continuousOn_fderiv_of_isOpen L.isOpen le_rfl).continuousAt hn) hd

variable [FiniteDimensional ℝ V] {U₁ L O : Opens V} {S : Set V} {h₁ : IsHyperbolicOn g u₁ U₁}
  (hU : UniqueNear g F) (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
  (hs₁ : IsSolution g F U₁ u₁) (hs₂ : IsSolution g F L u₂)
include hU hg hs₁ hs₂

/-- The restart when `S ∩ U₁ ⊆ O`. -/
theorem exists_larger_future_of_subset (σ₁ : TimeOrientation (metric h₁)) (hG₁ : σ₁.causality.GloballyHyperbolic)
    (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hLU : L ≤ U₁) (hOL : O ≤ L) (hSO : S ∩ U₁ ⊆ O)
    (hO : σ₁.ambientCausality.IsCauchySurfaceOn O S) (hu : EqOn u₁ u₂ O) {p : V}
    (hp : p ∈ frontier (O : Set V)) (hpL : p ∈ L) (hpS : p ∈ σ₁.ambientCausality.Jplus U₁ S)
    (h465 : σ₁.ambientCausality.Jminus U₁ {p} ∩ frontier (O : Set V) ∩ σ₁.ambientCausality.Jplus U₁ S ⊆ {p}) :
    ∃ O' : Opens V, O < O' ∧ O' ≤ L ∧ EqOn u₁ u₂ O' ∧ σ₁.ambientCausality.CausallyConvexIn (O' : Set V) U₁ ∧
      σ₁.ambientCausality.GloballyHyperbolicOn O' ∧ σ₁.ambientCausality.IsCauchySurfaceOn O' S := by
  haveI := FiniteDimensional.proper ℝ V
  have hi : (((⊤ : ℕ∞) : ℕ∞ω)) ≠ 0 := by simp
  have hn : ∀ n : ℕ, (n : ℕ∞ω) ≤ ∞ := fun n ↦ by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, V) ∞ U₁ := inferInstance
  haveI : IsManifold 𝓘(ℝ, V) 3 U₁ := .of_le (n := ∞) (hn 3)
  haveI : IsManifold 𝓘(ℝ, V) 2 U₁ := .of_le (n := ∞) (hn 2)
  have hk : (metric h₁).IsCkMetric ∞ := metric_isCkMetric h₁ hg (hs₁.contDiffOn.of_le (by rfl))
  have hk2 := hk.of_le (hn 2)
  have hlip := hk.isLocallyLipschitz_of_one_le (hn 1)
  have hOU := hOL.trans hLU
  have hpU := hLU hpL
  have e := σ₁.ambientCausality_restrict_toSubtype
  -- everything in the space `U₁`
  have hfr : frontier (traceOpens U₁ O : Set U₁) = Subtype.val ⁻¹' frontier (O : Set V) :=
    (U₁.isOpen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val _).symm
  have hsing : (Subtype.val ⁻¹' {p} : Set U₁) = {⟨p, hpU⟩} := by
    ext x; exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hO₁ := (Causal.Causality.isCauchySurfaceOn_iff_traceOpens hOU).1 hO
  rw [e] at hO₁
  have hJp : Subtype.val ⁻¹' σ₁.ambientCausality.Jplus U₁ S = σ₁.causality.Jplus ⊤ (Subtype.val ⁻¹' S) := by
    rw [Causal.Causality.preimage_Jplus_toSubtype, e]
  have hJm : Subtype.val ⁻¹' σ₁.ambientCausality.Jminus U₁ {p} = σ₁.causality.Jminus ⊤ {⟨p, hpU⟩} := by
    rw [Causal.Causality.preimage_Jminus_toSubtype, e, hsing]
  have hSO₁ : (Subtype.val ⁻¹' S : Set U₁) ⊆ traceOpens U₁ O := fun x hx ↦ hSO ⟨hx, x.2⟩
  obtain ⟨Vc, W, w, q, r₀, c, hVL, hsl, h465'⟩ := TimeOrientation.exists_isSlice (m := ⊤) (by simp) (n := ∞) (k := ∞)
    (by simp) (by simp) hk (U := traceOpens U₁ O) hG₁ hSO₁
    (TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn hi hS₁)
    (TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn hi hO₁) (σ₁.causality_compactSlabs hlip hG₁ hS₁)
    (p := ⟨p, hpU⟩) (by rw [hfr]; exact hp) (by rw [← hJp]; exact hpS)
    (by rw [← hJm, ← hJp, hfr]; exact fun x hx ↦ Subtype.ext (h465 hx))
    (O := Subtype.val ⁻¹' (L : Set V)) ((L.isOpen.preimage continuous_subtype_val).mem_nhds hpL)
  have hWL : ∀ x ∈ W, x.1 ∈ L := fun x hx ↦ hVL (subset_closure (hsl.closure_subset (subset_closure hx)))
  -- the part `A` of `I⁺(S) ∩ W` where the time separation from `q` is smooth, and the function of the slice
  let A : Opens U₁ := ⟨{r | σ₁.causality.lt Vc r q}, σ₁.isOpen_setOf_lt Vc q⟩ ⊓ (W ⊓
    ⟨σ₁.causality.Iplus ⊤ (Subtype.val ⁻¹' S), Causal.Causality.isOpen_Iplus⟩)
  classical
  let f : V → ℝ := fun x ↦ if hx : x ∈ U₁ then σ₁.pastTimeSep Vc w q ⟨x, hx⟩ - c else 0
  have hf : (fun y : U₁ ↦ f y) = fun y ↦ σ₁.pastTimeSep Vc w q y - c := funext fun y ↦ dif_pos y.2
  have hAL : Causal.imageOpens A ≤ L := by rintro _ ⟨x, hx, rfl⟩; exact hWL x hx.2.1
  have hr₀ : r₀ ∈ A := ⟨TimeOrientation.lt_of_pastTimeSep_pos (hsl.pos.trans_eq hsl.point_eq.symm),
    hsl.point_mem, hsl.point_mem_Iplus⟩
  have hfs : ContDiffOn ℝ ∞ f (Causal.imageOpens A) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 ?_))
    rw [hf]
    exact (((hsl.convex.contMDiffOn_succ_pastTimeSep (τ := σ₁) hi hk2 hk (k := ∞) le_rfl q).contMDiffAt
      ((σ₁.isOpen_setOf_lt Vc q).mem_nhds hx.1)).sub contMDiffAt_const)
  -- the 1-jets of `u₁` and `u₂` agree along the slice
  have hle1 : (1 : ℕ∞ω) ≤ ∞ := hn 1
  have hjet : ∀ x ∈ Causal.imageOpens A, f x = 0 → u₁ x = u₂ x ∧ fderiv ℝ u₁ x = fderiv ℝ u₂ x := by
    rintro _ ⟨x, hx, rfl⟩ hx0
    have h1 : σ₁.pastTimeSep Vc w q x = c := sub_eq_zero.1 ((congrFun hf x).symm.trans hx0)
    have h2 := hsl.mem_closure x hx.2.1 (Causal.Causality.Iplus_subset_Jplus hx.2.2) h1
    refine eq_and_fderiv_eq_of_mem_closure ((hs₁.contDiffOn.mono hLU).of_le hle1) (hs₂.contDiffOn.of_le hle1) hu
      (hWL x hx.2.1) ?_
    exact map_mem_closure continuous_subtype_val h2 fun _ h ↦ h
  -- local uniqueness across the slice, at `r₀`
  have hgrad : ∃ v, field g u₁ r₀ v v < 0 ∧ field g u₁ r₀ v = fderiv ℝ f r₀ := by
    refine ⟨((σ₁.pastTimeSep Vc w q r₀)⁻¹ • w r₀ q : TangentSpace 𝓘(ℝ, V) r₀),
      (hsl.convex.isFutureTimelike_gradient hi hk2 hr₀.1).1, ?_⟩
    refine (metric_hasGradient_iff h₁ r₀ ((hfs.contDiffAt ((Causal.imageOpens A).isOpen.mem_nhds
      ⟨r₀, hr₀, rfl⟩)).differentiableAt (by simp)) _).1 fun v ↦ ?_
    rw [hf]
    have hd := (hsl.convex.hasMFDerivAt_pastTimeSep (τ := σ₁) hi hk2 hr₀.1).sub (hasMFDerivAt_const c r₀)
    refine Eq.trans ?_ (congrArg (fun T : V →L[ℝ] ℝ ↦ T v) hd.mfderiv).symm
    rw [map_smul]
    exact (sub_zero _).symm
  have hloc := hU (Causal.imageOpens A) u₁ u₂ f (hs₁.mono (hAL.trans hLU)) (hs₂.mono hAL) hfs hjet r₀
    ⟨r₀, hr₀, rfl⟩ ((congrFun hf r₀).trans (sub_eq_zero.2 hsl.point_eq)) hgrad
  obtain ⟨N, hN, hNo, hrN⟩ := mem_nhds_iff.1 hloc
  -- the enlargement
  obtain ⟨O', -, hlt, hO'N, hconv, -, hC⟩ := Causal.Causality.exists_cauchy_slice_future_of_isCauchySurface hG₁
    σ₁.causality_causallyArcConnected (σ₁.causality_pushUp hlip) σ₁.causality_chronalNeighbours hSO₁ hS₁ hO₁
    hsl.point_mem_frontier (Causal.Causality.Iplus_subset_Jplus hsl.point_mem_Iplus) h465'
    (((hNo.inter L.isOpen).preimage continuous_subtype_val).mem_nhds ⟨hrN, hWL r₀ hsl.point_mem⟩)
  have hconv' : σ₁.ambientCausality.CausallyConvexIn (Causal.imageOpens O' : Set V) U₁ :=
    Causal.Causality.causallyConvexIn_imageOpens (by rw [e]; exact hconv)
  have e' : traceOpens U₁ (Causal.imageOpens O') = O' := by ext z; exact Causal.val_mem_imageOpens
  refine ⟨Causal.imageOpens O', lt_of_le_of_ne (fun x hx ↦ ⟨⟨x, hOU hx⟩, hlt.le hx, rfl⟩) ?_, ?_, ?_, hconv',
    .of_causallyConvexIn (σ₁.ambientCausality_causallyArcConnectedOn U₁)
      (σ₁.ambientCausality_globallyHyperbolicOn_iff.2 hG₁) hconv',
    (Causal.Causality.isCauchySurfaceOn_iff_traceOpens (Causal.imageOpens_le O')).2 (by rw [e, e']; exact hC)⟩
  · intro h
    rw [h, e'] at hlt
    exact lt_irrefl _ hlt
  · rintro _ ⟨x, hx, rfl⟩
    exact (hO'N hx).elim (fun h ↦ hOL h) fun h ↦ h.2
  · rintro _ ⟨x, hx, rfl⟩
    exact (hO'N hx).elim (fun h ↦ hu h) fun h ↦ hN h.1

/-- **The restart at a future point with (4.65)** (Theorem 4.64, Steps 3 to 5), in an open `L ⊆ U₁` on which `u₂` solves, with
`S ∩ L ⊆ O`. -/
theorem exists_larger_future (σ₁ : TimeOrientation (metric h₁)) (hG₁ : σ₁.causality.GloballyHyperbolic)
    (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hLU : L ≤ U₁) (hOL : O ≤ L) (hSO : S ∩ L ⊆ O)
    (hO : σ₁.ambientCausality.IsCauchySurfaceOn O S) (hu : EqOn u₁ u₂ O) {p : V}
    (hp : p ∈ frontier (O : Set V)) (hpL : p ∈ L) (hpS : p ∈ σ₁.ambientCausality.Jplus U₁ S)
    (h465 : σ₁.ambientCausality.Jminus U₁ {p} ∩ frontier (O : Set V) ∩ σ₁.ambientCausality.Jplus U₁ S ⊆ {p}) :
    ∃ O' : Opens V, O < O' ∧ O' ≤ L ∧ EqOn u₁ u₂ O' ∧ σ₁.ambientCausality.CausallyConvexIn (O' : Set V) U₁ ∧
      σ₁.ambientCausality.GloballyHyperbolicOn O' ∧ σ₁.ambientCausality.IsCauchySurfaceOn O' S := by
  haveI := FiniteDimensional.proper ℝ V
  have hlip := (metric_isCkMetric h₁ hg (hs₁.contDiffOn.of_le (by rfl))).isLocallyLipschitz_of_one_le
    (show ((1 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  have hGA := σ₁.ambientCausality_globallyHyperbolicOn_iff.2 hG₁
  have hCA := σ₁.ambientCausality_causallyArcConnectedOn U₁
  obtain ⟨W, hW, hOW, hpJ, hSW, hSc⟩ := Causal.Causality.exists_regionOn hGA σ₁.ambientCausality_tarentinOn hCA
    (σ₁.ambientCausality_pushUpOn hlip U₁) σ₁.ambientCausality_chronalNeighboursOn
    (σ₁.ambientCausality_isCauchySurfaceOn_iff.2 hS₁) hOL hLU hSO hO hp hpL hpS h465
  have hWU : W ≤ U₁ := hW.1
  -- the spacetime `W`
  let h₁' : IsHyperbolicOn g u₁ W := ⟨fun x hx ↦ h₁.lorentz x (hWU hx), h₁.continuousOn.mono hWU⟩
  let σ : TimeOrientation (metric h₁') := σ₁.restrictOfLE hWU
  have hag : ∀ N : Opens V, N ≤ W → ∀ x y, σ.ambientCausality.le N x y ↔ σ₁.ambientCausality.le N x y :=
    fun N hN x y ↦ (σ₁.restrictOfLE_ambientCausality_iff hWU hN x y).1
  have hG : σ.causality.GloballyHyperbolic :=
    (σ₁.restrictOfLE_globallyHyperbolic_iff hWU).2 (.of_causallyConvexIn hCA hGA hW)
  obtain ⟨s₀, hs₀, hsp⟩ := hpJ
  have hpW := σ₁.ambientCausality.le_mem_right hsp
  have hJ : p ∈ σ.ambientCausality.Jplus W S := ⟨s₀, hs₀, (hag W le_rfl s₀ p).2 hsp⟩
  obtain ⟨O', h1, h2, h3, h4, h5, h6⟩ := exists_larger_future_of_subset (L := L ⊓ W) (h₁ := h₁') hU hg
    (hs₁.mono hWU) (hs₂.mono inf_le_left) σ hG (σ.ambientCausality_isCauchySurfaceOn_iff.1
      ((σ₁.restrictOfLE_isCauchySurfaceOn_iff hWU le_rfl).2 hSc)) inf_le_right
    (le_inf hOL hOW) hSW ((σ₁.restrictOfLE_isCauchySurfaceOn_iff hWU hOW).2 hO) hu hp ⟨hpL, hpW⟩ hJ (by
      rintro x ⟨⟨⟨_, rfl, h⟩, hx⟩, s, hs, h'⟩
      exact h465 ⟨⟨⟨_, rfl, σ₁.ambientCausality.le_mono hWU ((hag W le_rfl _ _).1 h)⟩, hx⟩, s, hs,
        σ₁.ambientCausality.le_mono hWU ((hag W le_rfl _ _).1 h')⟩)
  have h2' := h2.trans inf_le_right
  have hconv : σ₁.ambientCausality.CausallyConvexIn (O' : Set V) U₁ := by
    refine Causal.Causality.CausallyConvexIn.trans hCA ⟨h4.1, fun x hx y hy ↦ ?_⟩ hW
    rw [← σ₁.restrictOfLE_diamond hWU]; exact h4.2 x hx y hy
  exact ⟨O', h1, h2.trans inf_le_left, h3, hconv, .of_causallyConvexIn hCA hGA hconv,
    (σ₁.restrictOfLE_isCauchySurfaceOn_iff hWU h2').1 h6⟩

/-- **The restart at a point with (4.65)**, in the future or in the past of `S`. -/
theorem exists_larger (σ₁ : TimeOrientation (metric h₁)) (hG₁ : σ₁.causality.GloballyHyperbolic)
    (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hLU : L ≤ U₁) (hOL : O ≤ L) (hSO : S ∩ L ⊆ O)
    (hO : σ₁.ambientCausality.IsCauchySurfaceOn O S) (hu : EqOn u₁ u₂ O) {p : V}
    (hp : p ∈ frontier (O : Set V)) (hpL : p ∈ L)
    (h465 : σ₁.ambientCausality.IsSpacelikeBoundaryPoint U₁ S (frontier (O : Set V)) p) :
    ∃ O' : Opens V, O < O' ∧ O' ≤ L ∧ EqOn u₁ u₂ O' ∧ σ₁.ambientCausality.CausallyConvexIn (O' : Set V) U₁ ∧
      σ₁.ambientCausality.GloballyHyperbolicOn O' ∧ σ₁.ambientCausality.IsCauchySurfaceOn O' S := by
  rcases h465 with h | h
  · exact exists_larger_future hU hg hs₁ hs₂ σ₁ hG₁ hS₁ hLU hOL hSO hO hu hp hpL (h.symm.subset rfl).2 h.subset
  · have e := σ₁.reverse_ambientCausality
    obtain ⟨O', h1, h2, h3, h4, h5, h6⟩ := exists_larger_future hU hg hs₁ hs₂ σ₁.reverse
      (by rw [σ₁.reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hG₁)
      (by rw [σ₁.reverse_causality]; exact Causal.Causality.dual_isCauchySurfaceOn.2 hS₁) hLU hOL hSO
      (by rw [e]; exact Causal.Causality.dual_isCauchySurfaceOn.2 hO) hu hp hpL
      (by rw [e]; exact (h.symm.subset rfl).2) (by rw [e]; exact h.subset)
    rw [e] at h4 h5 h6
    exact ⟨O', h1, h2, h3, Causal.Causality.dual_causallyConvexIn.1 h4,
      Causal.Causality.dual_globallyHyperbolicOn.1 h5, Causal.Causality.dual_isCauchySurfaceOn.1 h6⟩

/-- **The restart in a region `L`** (ERS, Theorem 4.75): the field `step` of `Causal.Causality.RestartsIn`, for `L` a component of the
overlap of two local developments; `S` need not be in `L`. -/
theorem sliceRestart_isDevelopmentIn (σ₁ : TimeOrientation (metric h₁)) (hG₁ : σ₁.causality.GloballyHyperbolic)
    (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hLU : L ≤ U₁)
    (hO : σ₁.ambientCausality.IsDevelopmentIn S L (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    σ₁.ambientCausality.SliceRestart U₁ S O L (fun _ ↦ ∃ O',
      σ₁.ambientCausality.IsDevelopmentIn S L (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O') := fun _ hp h ↦ by
  obtain ⟨O', h1, h2, h3, -, -, h4⟩ := exists_larger hU hg hs₁ hs₂ σ₁ hG₁ hS₁ hLU hO.le hO.subset hO.cauchy hO.agree hp.1 hp.2 h
  exact ⟨O', ⟨h2, hO.subset.trans h1.le, h3, h4⟩, h1⟩

omit hs₂ in
/-- **The restart of ERS, Theorem 4.64**: the hypothesis `hstep` of `Lorentz.Quasilinear.ers_theorem_4_64`, for `u₂` a solution on
`U₂`. -/
theorem sliceRestart_isCommonDevelopment {U₂ : Opens V} (hs₂ : IsSolution g F U₂ u₂) (σ₁ : TimeOrientation (metric h₁))
    (hG₁ : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hO : σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
      σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O') := fun _ hp h ↦ by
  obtain ⟨O', h1, h2, h3, -, -, h4⟩ := exists_larger hU hg hs₁ (hs₂.mono inf_le_right) σ₁ hG₁ hS₁ inf_le_left hO.le
    (inter_subset_left.trans hO.subset) hO.cauchy hO.agree hp.1 hp.2 h
  exact ⟨O', ⟨h2, hO.subset.trans h1.le, h3, h4⟩, h1⟩

omit hs₂ in
/-- **The restart for a causality `D₁` of `V` that is on `U₁` that of `g(u₁, du₁)`**, the hypothesis `hstep` of Theorems 4.79 and 4.80 and,
for `U₂` replaced by the component of `U₁ ∩ U₂` that contains `S`, `hstep₄₆₄` of Theorem 4.82. -/
theorem IsCausalityOf.sliceRestart {D₁ : Causal.Causality V} {U₂ : Opens V} (hD₁ : IsCausalityOf g D₁ u₁ U₁)
    (hs₂ : IsSolution g F U₂ u₂) (hG₁ : D₁.GloballyHyperbolicOn U₁) (hS₁ : D₁.IsCauchySurfaceOn U₁ S)
    (hO : D₁.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    D₁.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
      D₁.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O') := by
  obtain ⟨h₁, σ₁, e₁⟩ := hD₁
  rw [Causal.Causality.globallyHyperbolicOn_iff_toSubtype, e₁] at hG₁
  rw [Causal.Causality.isCauchySurfaceOn_iff_toSubtype, e₁] at hS₁
  have e := (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).1 e₁
  have hc : ∀ {N : Opens V}, N ≤ U₁ ⊓ U₂ → (D₁.IsCauchySurfaceOn N S ↔ σ₁.ambientCausality.IsCauchySurfaceOn N S) :=
    fun hN ↦ ⟨Causal.Causality.isCauchySurfaceOn_of_agree fun N' hN' x y ↦ (e N' (hN'.trans (hN.trans inf_le_left)) x y).1,
      Causal.Causality.isCauchySurfaceOn_of_agree fun N' hN' x y ↦ (e N' (hN'.trans (hN.trans inf_le_left)) x y).1.symm⟩
  have hJ : ∀ A : Set V, D₁.Jplus U₁ A = σ₁.ambientCausality.Jplus U₁ A ∧
      D₁.Jminus U₁ A = σ₁.ambientCausality.Jminus U₁ A := fun A ↦
    ⟨by ext z; exact exists_congr fun x ↦ and_congr_right fun _ ↦ (e U₁ le_rfl x z).1,
      by ext z; exact exists_congr fun x ↦ and_congr_right fun _ ↦ (e U₁ le_rfl z x).1⟩
  intro p hp h
  obtain ⟨O', h1, h2⟩ := sliceRestart_isCommonDevelopment hU hg hs₁ hs₂ σ₁ hG₁ hS₁
    ⟨hO.le, hO.subset, hO.agree, (hc hO.le).1 hO.cauchy⟩ p hp (by
      rw [Causal.Causality.IsSpacelikeBoundaryPoint, ← (hJ _).1, ← (hJ _).2, ← (hJ _).1, ← (hJ _).2]; exact h)
  exact ⟨O', ⟨h1.le, h1.subset, h1.agree, (hc h1.le).2 h1.cauchy⟩, h2⟩

end Quasilinear

end Lorentz
