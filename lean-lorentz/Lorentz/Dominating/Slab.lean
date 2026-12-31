import Lorentz.Dominating.Transport
import Causal.Model.DominatingSlab

/-!
# Domination on a slab, for a symmetric system of bounded speed

Target `T-loc-dominating-energy` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. Lecture notes:
`lectures/ett/16-dominating.tex`; their labels are given between brackets.

> Consider a symmetric system on $M$, and a solution $u\in\mathrm{Sol}(M)$ such that, for all $y=(t,x)\in M$ and $w\in W\setminus\{0\}$, the energy current $E=E_{y,u(y)}(w)$
> satisfies $dt(E)>0$ and $|dx(E)|_h\leq\lambda(t)\,\omega(\rho(x))\,dt(E)$. Let $a\in I$. If $v\in\mathrm{Sol}(M)$ is equal to $u$ on a neighbourhood of $\{a\}\times N$, then $v=u$
> on $M$. (`thm:slab` (3))

* `speedCone_dominates_normedSlab`, `speedCone_dominates_manifoldSlab`: the bound of speed says that the energy currents are in the cones `C_{λ,ω}`, so they dominate the system at `u`.
* **`eq_of_speed_le_normedSlab`**: `thm:slab` (3) on `I × E`, `E` a normed space of finite dimension.
* **`eq_of_speed_le_manifoldSlab`**: `thm:slab` (3) as in the text, on `I × N`, `N` a complete Riemannian manifold.
* `burgersOn_eq`: an instance, quasilinear, whose speed is not bounded on a slice: `u = x / t` for Burgers' equation on `]0, ∞[ × ℝ`, `λ(t) = 1/t`, `ω(r) = 1 + r`.
* `verticalSystem_eq`: an instance on every complete Riemannian manifold, `∂ₜ u = 0`.

## Hypothesis checklist

| the text | here |
|---|---|
| `I` an open interval; `λ`, `ω` continuous and positive; `∫₀^∞ 1/ω = ∞` | ✓ `hI`, `hlam`, `hpos`, `SlowGrowth gr`; `gr` is `ω`, whose name is a notation of mathlib |
| `N` connected, with a complete Riemannian metric, class `C^∞` | ✓ a `MetricSpace` with `IsRiemannianManifold`, complete, as in `Causal.DominatingSlab.Riemannian`; ⚠ the metric is only continuous |
| the bound of speed, for `w ≠ 0` | ✓ carried, for the solution `u` only |
| `v = u` on a neighbourhood of the slice | ✓ carried |

## SCOPE (disclosed)

* On `ℝ × N` the product atlas is a local instance (`Causal.prodSelfChartedSpace`), as in `Causal.DominatingSlab.Riemannian`; the theorems name it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module
open scoped Manifold ContDiff RealInnerProductSpace
open Causal (ConePair IsRegularCone coneAt slabOpens normedSlab manifoldSlab SpeedNorm SlowGrowth)

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

universe u v w

/-- An open set of a locally compact space with a countable basis is σ-compact. -/
theorem sigmaCompactSpace_opens {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] (O : Opens X) :
    SigmaCompactSpace O := by
  haveI : LocallyCompactSpace O := O.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact sigmaCompactSpace_of_locallyCompact_secondCountable

/-- The two components of the derivative of a chart with values in a product. -/
theorem chartD_prod {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (F × F') M] [IsManifold 𝓘(ℝ, F × F') 1 M] (x₀ : M) {q : F × F'} (hq : q ∈ (chartAt (F × F') x₀).target) (z : F × F') :
    chartD x₀ q z = (dMap (fun y ↦ (chartAt (F × F') x₀ y).1) ((chartAt (F × F') x₀).symm q) z,
      dMap (fun y ↦ (chartAt (F × F') x₀ y).2) ((chartAt (F × F') x₀).symm q) z) := by
  have hc := (Causal.contMDiffAt_chart (E := F × F') ((chartAt (F × F') x₀).map_target hq)).mdifferentiableAt one_ne_zero
  refine Prod.ext ?_ ?_
  · have e := mfderiv_comp ((chartAt (F × F') x₀).symm q) (g := (Prod.fst : F × F' → F)) differentiableAt_fst.mdifferentiableAt hc
    rw [mfderiv_eq_fderiv, fderiv_fst] at e
    exact (congrArg (fun L : F × F' →L[ℝ] F ↦ L z) e).symm
  · have e := mfderiv_comp ((chartAt (F × F') x₀).symm q) (g := (Prod.snd : F × F' → F')) differentiableAt_snd.mdifferentiableAt hc
    rw [mfderiv_eq_fderiv, fderiv_snd] at e
    exact (congrArg (fun L : F × F' →L[ℝ] F' ↦ L z) e).symm

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {I : Opens ℝ} {lam gr : ℝ → ℝ} {a : ℝ}

/-! ### `N` a normed space -/

section Normed

variable {S : SymmetricSystem (ℝ × E) (slabOpens E I) W} {u v : slabOpens E I → W} {x₀ : E}

/-- **The cones of bounded speed dominate**, on `I × E`: if the energy currents of `u` satisfy the bound of speed, the causality of `C_{λ,ω}` dominates the system
at `u`. -/
theorem speedCone_dominates_normedSlab (hlam : ContinuousOn lam I) (hg : SlowGrowth gr) (hu : S.equation.IsSolution u)
    (hE : ∀ (y : slabOpens E I) (w : W), w ≠ 0 → 0 < (S.energyCurrent y (u y) w : ℝ × E).1 ∧
      ‖(S.energyCurrent y (u y) w : ℝ × E).2‖ ≤ lam y.1.1 * gr ‖y.1.2 - x₀‖ * (S.energyCurrent y (u y) w : ℝ × E).1) :
    (ConePair.ofClosed ((normedSlab E I).speedCone (.ofNormed E) hlam hg x₀)).causality.Dominates S.equation u := by
  haveI := FiniteDimensional.proper_real E
  haveI := sigmaCompactSpace_opens (slabOpens E I)
  refine SymmetricSystem.dominates (fun y ↦ ?_) hu fun y w hw ↦ (Causal.mem_speedCone_normedSlab hlam hg x₀ y _).2 (hE y w hw)
  exact ⟨mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (normedSlab E I).time y, fun _ hz ↦ hz.1⟩

/-- **`thm:slab` (3), for `N` a normed space of finite dimension.** `I` is an open interval, `λ` is continuous and positive on `I`, `gr` is the function `ω` of the text, continuous and
positive on `[0, ∞[`, with `∫₀^∞ 1/ω = ∞`. Let `u` be a solution of a symmetric system on `I × E` whose energy currents `e = E_{y,u(y)}(w)`, `w ≠ 0`, satisfy `dt(e) > 0` and
`|dx(e)| ≤ λ(t) ω(|x - x₀|) dt(e)`. A solution `v` which is equal to `u` on a neighbourhood of one slice `{a} × E` is `u`. -/
theorem eq_of_speed_le_normedSlab (hI : (I : Set ℝ).OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t) (hg : SlowGrowth gr)
    (hu : S.equation.IsSolution u) (hE : ∀ (y : slabOpens E I) (w : W), w ≠ 0 → 0 < (S.energyCurrent y (u y) w : ℝ × E).1 ∧
      ‖(S.energyCurrent y (u y) w : ℝ × E).2‖ ≤ lam y.1.1 * gr ‖y.1.2 - x₀‖ * (S.energyCurrent y (u y) w : ℝ × E).1)
    (ha : a ∈ I) (hv : S.equation.IsSolution v) {O : Set (slabOpens E I)} (hO : O ∈ 𝓝ˢ {y : slabOpens E I | y.1.1 = a}) (huv : EqOn v u O) :
    v = u :=
  have h := speedCone_dominates_normedSlab hlam hg hu hE
  Causal.eq_of_determined_normedSlab hI hlam hpos hg x₀ ha (.ofClosed ((normedSlab E I).speedCone (.ofNormed E) hlam hg x₀))
    (fun y z hz ↦ (Causal.mem_speedCone_normedSlab hlam hg x₀ y z).1 hz)
    ((normedSlab E I).speedCone_nonempty (.ofNormed E) hg x₀ hlam hpos) h.1 h.2 hv hO huv

end Normed

/-! ### `N` a complete Riemannian manifold -/

section Riemannian

open Causal (prodSelfChartedSpace isManifold_prodSelf)

attribute [local instance] prodSelfChartedSpace isManifold_prodSelf

variable {N : Type v} [MetricSpace N] [ChartedSpace E N]

omit [FiniteDimensional ℝ E] in
/-- The product manifold is of class `C^∞`. -/
theorem isManifold_infty_prodSelf [IsManifold 𝓘(ℝ, E) ∞ N] : IsManifold 𝓘(ℝ, ℝ × E) ∞ (ℝ × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) ℝ N

attribute [local instance] isManifold_infty_prodSelf

variable [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E) ∞ N] [RiemannianBundle fun x : N ↦ TangentSpace 𝓘(ℝ, E) x]
  [IsContinuousRiemannianBundle E fun x : N ↦ TangentSpace 𝓘(ℝ, E) x] [IsRiemannianManifold 𝓘(ℝ, E) N] [CompleteSpace N]
  {S : SymmetricSystem (ℝ × E) (slabOpens N I) W} {u v : slabOpens N I → W} {x₀ : N}

/-- **The cones of bounded speed dominate**, on `I × N`. -/
theorem speedCone_dominates_manifoldSlab (hlam : ContinuousOn lam I) (hg : SlowGrowth gr) (hu : S.equation.IsSolution u)
    (hE : ∀ (y : slabOpens N I) (w : W), w ≠ 0 →
      0 < (manifoldSlab E N I).dt (⟨y, S.energyCurrent y (u y) w⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I)) ∧
      ‖((manifoldSlab E N I).dx (⟨y, S.energyCurrent y (u y) w⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I))).2‖ ≤
        lam y.1.1 * gr (dist y.1.2 x₀) * (manifoldSlab E N I).dt (⟨y, S.energyCurrent y (u y) w⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I))) :
    (ConePair.ofClosed ((manifoldSlab E N I).speedCone (.ofRiemannian E N) hlam hg x₀)).causality.Dominates S.equation u := by
  haveI := Causal.properSpace_of_riemannian E N
  haveI := sigmaCompactSpace_opens (slabOpens N I)
  refine SymmetricSystem.dominates (fun y ↦ ?_) hu fun y w hw ↦ hE y w hw
  exact ⟨mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (manifoldSlab E N I).time y, fun _ hz ↦ hz.1⟩

/-- **`thm:slab` (3), as in the text**: `N` is a complete Riemannian manifold, `ρ(x) = d(x, x₀)`. Let `u` be a solution of a symmetric system on `I × N` whose energy
currents `e = E_{y,u(y)}(w)`, `w ≠ 0`, satisfy `dt(e) > 0` and `|dx(e)| ≤ λ(t) ω(ρ(x)) dt(e)`. A solution `v` which is equal to `u` on a neighbourhood of one slice
`{a} × N` is `u`. -/
theorem eq_of_speed_le_manifoldSlab (hI : (I : Set ℝ).OrdConnected) (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t) (hg : SlowGrowth gr)
    (hu : S.equation.IsSolution u) (hE : ∀ (y : slabOpens N I) (w : W), w ≠ 0 →
      0 < (manifoldSlab E N I).dt (⟨y, S.energyCurrent y (u y) w⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I)) ∧
      ‖((manifoldSlab E N I).dx (⟨y, S.energyCurrent y (u y) w⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I))).2‖ ≤
        lam y.1.1 * gr (dist y.1.2 x₀) * (manifoldSlab E N I).dt (⟨y, S.energyCurrent y (u y) w⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I)))
    (ha : a ∈ I) (hv : S.equation.IsSolution v) {O : Set (slabOpens N I)} (hO : O ∈ 𝓝ˢ {y : slabOpens N I | y.1.1 = a}) (huv : EqOn v u O) :
    v = u :=
  have h := speedCone_dominates_manifoldSlab hlam hg hu hE
  Causal.eq_of_determined_manifoldSlab hI hlam hpos hg x₀ ha (.ofClosed ((manifoldSlab E N I).speedCone (.ofRiemannian E N) hlam hg x₀))
    Subset.rfl ((manifoldSlab E N I).speedCone_nonempty (.ofRiemannian E N) hg x₀ hlam hpos) h.1 h.2 hv hO huv

/-! An instance on every `N`: the equation `∂ₜ u = 0`. -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [RiemannianBundle fun x : N ↦ TangentSpace 𝓘(ℝ, E) x]
  [IsContinuousRiemannianBundle E fun x : N ↦ TangentSpace 𝓘(ℝ, E) x] [IsRiemannianManifold 𝓘(ℝ, E) N] [CompleteSpace N] in
/-- The vector `∂ₜ` of the slab is `(1, 0)` in the charts. -/
theorem chartD_eq_of_dt_dx (x₀ : slabOpens N I) {q : ℝ × E} (hq : q ∈ (chartAt (ℝ × E) x₀).target)
    {z : ℝ × E}
    (h1 : (manifoldSlab E N I).dt (⟨(chartAt (ℝ × E) x₀).symm q, z⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I)) = 1)
    (h2 : ((manifoldSlab E N I).dx (⟨(chartAt (ℝ × E) x₀).symm q, z⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I))).2 = 0) :
    chartD x₀ q z = (1, 0) := by
  set y := (chartAt (ℝ × E) x₀).symm q with hy
  have hy1 : y ∈ (chartAt (ℝ × E) x₀).source := (chartAt (ℝ × E) x₀).map_target hq
  have hy2 : y.1.2 ∈ (chartAt E x₀.1.2).source := by
    have h : y ∈ ((chartAt (ℝ × E) x₀.1).subtypeRestr ⟨x₀⟩).source := hy1
    rw [OpenPartialHomeomorph.subtypeRestr_source] at h
    exact h.2
  refine (chartD_prod x₀ hq z).trans (Prod.ext h1 ?_)
  have e' := mfderiv_comp y (g := chartAt E x₀.1.2) (f := (manifoldSlab E N I).pos)
    ((Causal.contMDiffAt_chart hy2).mdifferentiableAt one_ne_zero) ((manifoldSlab E N I).contMDiff_pos.mdifferentiable one_ne_zero y)
  refine (congrArg (fun L : ℝ × E →L[ℝ] E ↦ L z) e').trans ?_
  exact (congrArg (fun w : E ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀.1.2) y.1.2 : E →L[ℝ] E) w) h2).trans (map_zero _)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [RiemannianBundle fun x : N ↦ TangentSpace 𝓘(ℝ, E) x]
  [IsContinuousRiemannianBundle E fun x : N ↦ TangentSpace 𝓘(ℝ, E) x] [IsRiemannianManifold 𝓘(ℝ, E) N] [CompleteSpace N] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem exists_timeVector (y : slabOpens N I) : ∃ z : TangentSpace 𝓘(ℝ, ℝ × E) y,
    (manifoldSlab E N I).dt (⟨y, z⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I)) = 1 ∧
    ((manifoldSlab E N I).dx (⟨y, z⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I))).2 = 0 := by
  obtain ⟨z, hz⟩ := ((manifoldSlab E N I).bijective y).2 ((1 : ℝ), 0)
  exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩

variable (E) in
/-- The vector `∂ₜ` at a point of `I × N`. -/
def timeVector (y : slabOpens N I) : ℝ × E := (exists_timeVector y).choose

variable (W E I N) in
/-- **The system `∂ₜ u = 0`** on `I × N`. -/
def verticalSystem : SymmetricSystem (ℝ × E) (slabOpens N I) W where
  symbol y _ := (ContinuousLinearMap.apply ℝ ℝ (timeVector E y)).smulRight (ContinuousLinearMap.id ℝ W)
  source _ _ := 0
  isSymmetric y z σ w w' := by
    change ⟪(σ : ℝ × E →L[ℝ] ℝ) (timeVector E y) • w, w'⟫ = ⟪w, (σ : ℝ × E →L[ℝ] ℝ) (timeVector E y) • w'⟫
    rw [real_inner_smul_left, real_inner_smul_right]
  contDiffOn_symbol x₀ := by
    refine (contDiffOn_const (c := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × E)).smulRight (ContinuousLinearMap.id ℝ W))).congr fun p hp ↦ ?_
    ext σ w
    have h := (exists_timeVector (E := E) ((chartAt (ℝ × E) x₀).symm p.1)).choose_spec
    exact congrArg (fun v : ℝ × E ↦ σ v • w) (chartD_eq_of_dt_dx x₀ hp.1 h.1 h.2)
  contMDiff_source := contMDiff_const

/-- **An instance of `thm:slab` (3)**, on every complete Riemannian manifold `N`: the system `∂ₜ u = 0`, whose energy currents are the `|w|² ∂ₜ`. -/
theorem verticalSystem_eq (hI : (I : Set ℝ).OrdConnected) {u v : slabOpens N I → W} (hu : (verticalSystem W E I N).equation.IsSolution u)
    (hv : (verticalSystem W E I N).equation.IsSolution v) (ha : a ∈ I) {O : Set (slabOpens N I)} (hO : O ∈ 𝓝ˢ {y : slabOpens N I | y.1.1 = a})
    (huv : EqOn v u O) : v = u := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨x₀⟩⟩
  · exact funext fun y ↦ (hN.false y.1.2).elim
  refine eq_of_speed_le_manifoldSlab (lam := fun _ ↦ 1) (gr := fun r ↦ 1 + r) (x₀ := x₀) hI continuousOn_const (fun _ _ ↦ one_pos)
    Causal.Growing.slowGrowth hu (fun y w hw ↦ ?_) ha hv hO huv
  have h := (exists_timeVector (E := E) y).choose_spec
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : (verticalSystem W E I N).energyCurrent y (u y) w = ‖w‖ ^ 2 • timeVector E y := by
    refine Eq.symm (((verticalSystem W E I N).eq_energyCurrent_iff y (u y) w _).2 fun σ ↦ ?_)
    refine (map_smul (σ : ℝ × E →L[ℝ] ℝ) (‖w‖ ^ 2) (timeVector E y)).trans ?_
    change _ = ⟪(σ : ℝ × E →L[ℝ] ℝ) (timeVector E y) • w, w⟫
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, smul_eq_mul]
    exact mul_comm (‖w‖ ^ 2) _
  have h3 : (manifoldSlab E N I).dt (⟨y, ‖w‖ ^ 2 • timeVector E y⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I)) = ‖w‖ ^ 2 := by
    refine (map_smul (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (manifoldSlab E N I).time y) (‖w‖ ^ 2) (timeVector E y)).trans ?_
    exact (congrArg (fun s : ℝ ↦ ‖w‖ ^ 2 * s) h.1).trans (mul_one _)
  have h4 : ((manifoldSlab E N I).dx (⟨y, ‖w‖ ^ 2 • timeVector E y⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (slabOpens N I))).2 = 0 := by
    refine (map_smul (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) (manifoldSlab E N I).pos y) (‖w‖ ^ 2) (timeVector E y)).trans ?_
    exact (congrArg (fun s : E ↦ ‖w‖ ^ 2 • s) h.2).trans (smul_zero (A := E) _)
  rw [h1, h3, h4]
  refine ⟨by positivity, ?_⟩
  rw [norm_zero]
  have := dist_nonneg (x := y.1.2) (y := x₀)
  positivity

end Riemannian

/-! ### An instance: Burgers' equation for `t > 0` -/

section Burgers

/-- The half line `]0, ∞[`. -/
def positiveTimes : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

/-- **Burgers' equation** `∂ₜ u + u ∂ₓ u = 0` on `]0, ∞[ × ℝ`. -/
def burgersOn : SymmetricSystem (ℝ × ℝ) (slabOpens ℝ positiveTimes) ℝ :=
  transportSystemOn (slabOpens ℝ positiveTimes) (fun _ z ↦ (1, z)) (fun _ _ ↦ 0) (contDiff_const.prodMk contDiff_snd).contDiffOn contDiffOn_const

/-- `x / t` is a solution of Burgers' equation, for `t > 0`. Its speed is not bounded on a slice. -/
theorem burgersOn_isSolution : burgersOn.equation.IsSolution fun y ↦ y.1.2 / y.1.1 := by
  have hne : ∀ p ∈ slabOpens ℝ positiveTimes, p.1 ≠ 0 := fun p hp ↦ ne_of_gt hp.1
  refine transportSystemOn_isSolution (u := fun p : ℝ × ℝ ↦ p.2 / p.1) (contDiffOn_snd.div contDiffOn_fst hne) fun p hp ↦ ?_
  have hp0 := hne p hp
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1⁻¹) _ p := (hasDerivAt_inv hp0).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 / p.1) _ p := hasFDerivAt_snd.mul h1
  rw [h.fderiv]
  simp
  field_simp
  simp

/-- **An instance of `thm:slab` (3)**, quasilinear: `u = x / t`, `λ(t) = 1/t`, `ω(r) = 1 + r`. A solution of class `C¹` of Burgers' equation on `]0, ∞[ × ℝ` which is
`x / t` near one slice `{a} × ℝ` is `x / t`. -/
theorem burgersOn_eq {v : slabOpens ℝ positiveTimes → ℝ} (hv : burgersOn.equation.IsSolution v) {a : ℝ} (ha : 0 < a)
    {O : Set (slabOpens ℝ positiveTimes)} (hO : O ∈ 𝓝ˢ {y : slabOpens ℝ positiveTimes | y.1.1 = a}) (huv : EqOn v (fun y ↦ y.1.2 / y.1.1) O) :
    v = fun y ↦ y.1.2 / y.1.1 := by
  refine eq_of_speed_le_normedSlab (lam := fun t ↦ t⁻¹) (gr := fun r ↦ 1 + r) (x₀ := (0 : ℝ)) ordConnected_Ioi
    (continuousOn_inv₀.mono fun t ht ↦ ne_of_gt ht) (fun t ht ↦ inv_pos.2 ht) Causal.Growing.slowGrowth burgersOn_isSolution (fun y w hw ↦ ?_) ha hv hO huv
  have h1 : (burgersOn.energyCurrent y (y.1.2 / y.1.1) w : ℝ × ℝ) = ‖w‖ ^ 2 • ((1 : ℝ), y.1.2 / y.1.1) := transportSystemOn_energyCurrent y _ w
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have ht : 0 < y.1.1 := y.2.1
  rw [h1]
  refine ⟨by simp; positivity, ?_⟩
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one, norm_mul, norm_pow, norm_div, Real.norm_eq_abs, abs_abs, sub_zero, abs_of_pos ht]
  rw [div_eq_inv_mul, mul_comm (|w| ^ 2)]
  have := inv_pos.2 ht
  gcongr
  linarith

end Burgers

end SymmetricHyperbolic
