import Causal.Model.DominatingBridge
import Causal.Cone.DominatingConverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Plane waves: what a cone field which dominates a linear equation has to contain

Target `T-loc-dominating-converse` (`programme/roadmap.toml`); layer 3: models are imported. **No label is marked**: no label of `ETT.tex`.
The bridge is `thm:bridge` of the lecture notes, `lectures/ett/16-dominating.tex`; the statements are the « only if » half of R2, and R3 for the
wave equation, of the author's notes on the catalogue of equations.

> *Let P(D) have constant coefficients, and C be a constant closed cone, C ≠ ∅. Its causality dominates P(D)u = 0 (smooth solutions, or
> distributions) if and only if no real characteristic covector is positive on C.* (R2)

> *Γ\* dominates, and each constant closed cone on which t increases and which dominates contains Γ\*.* (R3)

**Plane waves**, on a space of finite dimension, for a cone field which need not be constant:

* `not_determined_of_add_planeWave`: if `u + f(σ) r` is a solution for every `f` of class `C^∞`, with `r ≠ 0`, and `σ > 0` on `C(p)` for one `p`, then
  `u` is determined neither by the past nor by the future.
* `Equation.IsLinear`; **`Equation.IsLinear.not_dominates_of_planeWave`**: a linear equation with the solutions `f(σ) r`, at any solution;
  `not_dominates_zero_of_planeWave`: at `0`, without linearity.

**The wave equation** `∂ₜ²u = Δu` on `ℝ × F`, `F` Euclidean of finite dimension, solutions of class `C^k`, `2 ≤ k ≤ ∞` (`waveEquation F k`):

* `isSolution_planeWave`: `f(σ)` is a solution for `σ` light-like, `σ(1, 0)² = ‖σ|F‖²` (`IsLightForm`).
* **`waveEquation_not_dominates`**, `exists_nonpos_of_waveEquation_dominates`: no light-like covector is positive on a cone field which dominates.
* **`rayCausality_not_dominates_waveEquation`**: no half-line dominates, `F ≠ 0`; `rayCausality_not_dominates_waveEquation_euclidean`: `F = ℝⁿ`, `n ≥ 1`.
* **`slopeClosed_subset_of_determinedByPast_waveEquation`** (and `…ByFuture`): if `t` increases along `C(p)`, and `u` is determined, then `C(p)` contains
  the light cone `‖x‖ ≤ t`; `lightCone_leNested_of_dominates`: so the causality of the light cones is slower than that of `C`;
  `lightCone_subset_of_constPair_dominates`: a constant cone.
* **`lightCone_dominates_waveEquation_real`, `dominates_waveEquation_real_iff`**: on `ℝ × ℝ` the light cones dominate, and a cone field along which `t` increases
  dominates iff its fibres contain them. So there the light cones are the slowest.

**Instances**: `planeWave_example` (the hypotheses of the plane waves), `dominates_iff_example` (the equivalence, with one side true and with both sides false),
`negative_criterion_example`; `slowest_example` for the light cones; `fullCone_uniqueAcross_not_dominates`: a full fibre cannot be allowed in the equivalence.

## Hypothesis checklist

| the notes | here |
|---|---|
| `C` a constant closed cone, not empty | ⚠ weakened: a closed cone field, and one point `p`; an empty fibre is allowed |
| `P(D)` with constant coefficients, `σ` a real characteristic covector | ⚠ in place of it, the hypothesis « `f(σ) r` is a solution for every `f` of class `C^∞` »: true for `P` homogeneous |
| `σ ≠ 0` | ⚠ weakened: not used; if `σ = 0`, `σ > 0` on `C(p)` says that `C(p)` is empty |
| `t` increases along `C` | ✓ carried, at one point `p` |

## SCOPE (disclosed)

* The operators `P(D)` are not defined, and the « if » half of R2 (Holmgren's theorem) is not treated.
* That the light cones dominate the wave equation is proved on `ℝ × ℝ` only (d'Alembert). For `F` of any dimension it is the energy lemma, which is in
  `lean-lorentz` (`SymmetricHyperbolic.eventuallyEq_zero_of_norm_le`) and cannot be imported here: target `T-loc-dominating-energy`.
* `k = ω` is excluded where plane waves are used: `f(σ)` is not analytic.
* R3 is about cone fields only, not about the causalities which are invariant by translation.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Metric
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Causal

universe u v

/-! ### Plane waves -/

private theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top

/-- **A linear equation**: on each open set, the solutions are a vector space. -/
structure Equation.IsLinear {M : Type u} {B : Type v} [TopologicalSpace M] [AddCommGroup B] [Module ℝ B] (𝓔 : Equation M B) :
    Prop where
  zero_mem : ∀ U : Opens M, (fun _ ↦ 0 : U → B) ∈ 𝓔.Sol U
  add_mem : ∀ {U : Opens M} {v w : U → B}, v ∈ 𝓔.Sol U → w ∈ 𝓔.Sol U → (fun x ↦ v x + w x) ∈ 𝓔.Sol U
  smul_mem : ∀ {U : Opens M} (c : ℝ) {v : U → B}, v ∈ 𝓔.Sol U → (fun x ↦ c • v x) ∈ 𝓔.Sol U

/-- The map `0` is a solution of a linear equation. -/
theorem Equation.IsLinear.isSolution_zero {M : Type u} {B : Type v} [TopologicalSpace M] [AddCommGroup B] [Module ℝ B] {𝓔 : Equation M B}
    (h : 𝓔.IsLinear) : 𝓔.IsSolution fun _ ↦ 0 := h.zero_mem ⊤

/-- An equation given by a linear condition near each point is linear. -/
theorem localEquation_isLinear {M : Type u} {B : Type v} [TopologicalSpace M] [AddCommGroup B] [Module ℝ B]
    {P : (M → B) → M → Prop} {hP : ∀ f g p, f =ᶠ[𝓝 p] g → P f p → P g p} (h0 : ∀ p, P (fun _ ↦ 0) p)
    (hadd : ∀ f g p, P f p → P g p → P (fun z ↦ f z + g z) p) (hsmul : ∀ (c : ℝ) f p, P f p → P (fun z ↦ c • f z) p) :
    (localEquation P hP).IsLinear where
  zero_mem _ := mem_localEquation_iff.2 fun p _ ↦ h0 p
  add_mem hv hw p hp := hP _ _ _ (by
    filter_upwards [(Opens.isOpen _).mem_nhds hp] with z hz
    simp only [zeroExt_of_mem hz]) (hadd _ _ p (hv p hp) (hw p hp))
  smul_mem c v hv p hp := hP _ _ _ (by
    filter_upwards [(Opens.isOpen _).mem_nhds hp] with z hz
    simp only [zeroExt_of_mem hz]) (hsmul c _ p (hv p hp))

section PlaneWave

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a normed space, the derivative is the usual one. -/
theorem dAt_eq_fderiv (φ : V → ℝ) (p w : V) : dAt φ (⟨p, w⟩ : TangentBundle 𝓘(ℝ, V) V) = fderiv ℝ φ p w := by
  unfold dAt; rw [mfderiv_eq_fderiv]; rfl

variable [FiniteDimensional ℝ V] {B : Type v} [AddCommGroup B] [Module ℝ B] {𝓔 : Equation V B} {u : V → B} {P : ConePair V V} {p : V}
  {σ : V →L[ℝ] ℝ} {r : B}

/-- **Plane waves added to `u`**: if `u + f(σ) r` is a solution for every `f` of class `C^∞`, with `r ≠ 0`, and `σ` is positive on one fibre
of the cone field, then `u` is determined neither by the past nor by the future. -/
theorem not_determined_of_add_planeWave (hr : r ≠ 0)
    (hw : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → 𝓔.IsSolution fun z ↦ u z + f (σ z) • r)
    (hσ : ∀ w ∈ coneAt P.causal.carrier p, 0 < σ w) :
    ¬ P.causality.DeterminedByPast 𝓔 u ∧ ¬ P.causality.DeterminedByFuture 𝓔 u := by
  have hφ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 1 σ p := contMDiffAt_iff_contDiffAt.2 σ.contDiff.contDiffAt
  have hinc : IncAt P.causal σ p := fun w hw' ↦ by
    rw [dAt_eq_fderiv, σ.fderiv]; exact hσ w hw'
  -- a function of class `C^∞` which is `0` on one side of `σ p`, and not near `σ p`
  have key : ∀ ε : ℝ, ε ≠ 0 → ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, ε * (σ z - σ p) < 0 → f (σ z) = 0) ∧
      ¬ ∀ᶠ z in 𝓝 p, f (σ z) = 0 := by
    intro ε hε
    by_cases h0 : σ = 0
    · refine ⟨fun _ ↦ 1, contDiff_const, fun z hz ↦ ?_, fun h ↦ one_ne_zero h.self_of_nhds⟩
      simp [h0] at hz
    obtain ⟨d, hd⟩ : ∃ d, σ d ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (ContinuousLinearMap.ext hc)
    refine ⟨fun s ↦ expNegInvGlue (ε * (s - σ p)), expNegInvGlue.contDiff.comp (by fun_prop),
      fun z hz ↦ expNegInvGlue.zero_of_nonpos hz.le, fun h ↦ ?_⟩
    have hc : Tendsto (fun s : ℝ ↦ p + s • ((ε * σ d)⁻¹ • d)) (𝓝[>] 0) (𝓝 p) := by
      have := (by fun_prop : Continuous fun s : ℝ ↦ p + s • ((ε * σ d)⁻¹ • d)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
    have h1 : ε * (σ (p + s • ((ε * σ d)⁻¹ • d)) - σ p) = s := by
      simp only [map_add, map_smul, smul_eq_mul]
      field_simp
      ring
    simp only [h1] at hs
    exact (expNegInvGlue.pos_of_pos hs0).ne' hs
  have fin : ∀ f : ℝ → ℝ, (¬ ∀ᶠ z in 𝓝 p, f (σ z) = 0) →
      ¬ ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ (⊤ : Opens V), (fun x : (⊤ : Opens V) ↦ u x + f (σ x) • r) ⟨z, hz⟩ = u z := by
    intro f hf h
    refine hf (h.mono fun z hz ↦ ?_)
    have h1 : f (σ z) • r = 0 := by simpa using hz trivial
    exact (smul_eq_zero.1 h1).resolve_right hr
  constructor
  · obtain ⟨f, h1, h2, h3⟩ := key 1 one_ne_zero
    refine not_determinedByPast_of_eq_of_lt (V := ⊤) (p := p) trivial (hw f h1) σ.continuous.continuousOn hφ hinc (fun z hz ↦ ?_)
      (fin f h3)
    simp only [h2 z (by linarith), zero_smul, add_zero]
  · obtain ⟨f, h1, h2, h3⟩ := key (-1) (by norm_num)
    refine not_determinedByFuture_of_eq_of_gt (V := ⊤) (p := p) trivial (hw f h1) σ.continuous.continuousOn hφ hinc (fun z hz ↦ ?_)
      (fin f h3)
    simp only [h2 z (by linarith), zero_smul, add_zero]

/-- **The necessary condition of the plane waves.** Let the equation be linear, with the solutions `f(σ) r` for every `f` of class `C^∞`. A closed
cone field on which `σ` is positive at one point dominates it at no solution. -/
theorem Equation.IsLinear.not_dominates_of_planeWave (hlin : 𝓔.IsLinear) (hr : r ≠ 0)
    (hw : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → 𝓔.IsSolution fun z ↦ f (σ z) • r)
    (hσ : ∀ w ∈ coneAt P.causal.carrier p, 0 < σ w) (hu : 𝓔.IsSolution u) :
    ¬ P.causality.DeterminedByPast 𝓔 u ∧ ¬ P.causality.DeterminedByFuture 𝓔 u ∧ ¬ P.causality.Dominates 𝓔 u :=
  have h := not_determined_of_add_planeWave (𝓔 := 𝓔) (u := u) hr (fun f hf ↦ hlin.add_mem hu (hw f hf)) hσ
  ⟨h.1, h.2, fun h' ↦ h.1 h'.1⟩

/-- **The same at the solution `0`**, where the equation need not be linear. -/
theorem not_dominates_zero_of_planeWave (hr : r ≠ 0) (hw : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → 𝓔.IsSolution fun z ↦ f (σ z) • r)
    (hσ : ∀ w ∈ coneAt P.causal.carrier p, 0 < σ w) :
    ¬ P.causality.DeterminedByPast 𝓔 (fun _ ↦ 0) ∧ ¬ P.causality.DeterminedByFuture 𝓔 (fun _ ↦ 0) ∧
      ¬ P.causality.Dominates 𝓔 fun _ ↦ 0 :=
  have h := not_determined_of_add_planeWave (𝓔 := 𝓔) (u := fun _ ↦ 0) (P := P) hr
    (fun f hf ↦ by simpa only [zero_add] using hw f hf) hσ
  ⟨h.1, h.2, fun h' ↦ h.1 h'.1⟩

end PlaneWave

/-! ### The wave equation -/

section Wave

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ∞ω}

/-- `f` is of class `C^k` at `p` (`ContDiffAt ℝ k f p`), and `∂ₜ²f = Δf` at `p`, with `Δ` the Laplacian of `F` in the variable `x`. -/
def WaveAt (k : ℕ∞ω) (f : ℝ × F → ℝ) (p : ℝ × F) : Prop :=
  ContDiffAt ℝ k f p ∧ iteratedDeriv 2 (fun s ↦ f (s, p.2)) p.1 = Laplacian.laplacian (fun x ↦ f (p.1, x)) p.2

theorem WaveAt.congr (f g : ℝ × F → ℝ) (p : ℝ × F) (h : f =ᶠ[𝓝 p] g) (hf : WaveAt k f p) : WaveAt k g p := by
  have h1 : (fun s ↦ f (s, p.2)) =ᶠ[𝓝 p.1] fun s ↦ g (s, p.2) :=
    (by fun_prop : Continuous fun s : ℝ ↦ (s, p.2)).continuousAt.eventually h
  have h2 : (fun x ↦ f (p.1, x)) =ᶠ[𝓝 p.2] fun x ↦ g (p.1, x) :=
    (by fun_prop : Continuous fun x : F ↦ (p.1, x)).continuousAt.eventually h
  refine ⟨hf.1.congr_of_eventuallyEq h.symm, ?_⟩
  rw [← (h1.iteratedDeriv 2).self_of_nhds, hf.2]
  exact (InnerProductSpace.laplacian_congr_nhds h2).self_of_nhds

variable (F k) in
/-- **The wave equation** `∂ₜ²u = Δu` on `ℝ × F`, with the solutions of class `C^k`. It is meant for `2 ≤ k`, and the theorems on domination ask it:
for `k < 2` the second derivatives may have no meaning. -/
def waveEquation : Equation (ℝ × F) ℝ := localEquation (WaveAt k) WaveAt.congr

theorem waveEquation_isSolution_iff {f : ℝ × F → ℝ} : (waveEquation F k).IsSolution f ↔ ContDiff ℝ k f ∧
    ∀ t x, iteratedDeriv 2 (fun s ↦ f (s, x)) t = Laplacian.laplacian (fun y ↦ f (t, y)) x :=
  localEquation_isSolution_iff.trans ⟨fun h ↦ ⟨contDiff_iff_contDiffAt.2 fun p ↦ (h p).1, fun t x ↦ (h (t, x)).2⟩,
    fun h p ↦ ⟨h.1.contDiffAt, h.2 p.1 p.2⟩⟩

/-- On `ℝ × ℝⁿ`, `Δ` is the sum of the second derivatives in the directions of the basis. -/
theorem waveEquation_isSolution_iff_euclidean {n : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} :
    (waveEquation (EuclideanSpace ℝ (Fin n)) k).IsSolution f ↔ ContDiff ℝ k f ∧
    ∀ t x, iteratedDeriv 2 (fun s ↦ f (s, x)) t =
      ∑ i, iteratedFDeriv ℝ 2 (fun y ↦ f (t, y)) x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  rw [waveEquation_isSolution_iff]
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ),
    EuclideanSpace.basisFun_apply]

omit [FiniteDimensional ℝ F] in
/-- The restriction to a line `x = const` of a function of class `C²`. -/
theorem contDiffAt_slice_fst {f : ℝ × F → ℝ} {p : ℝ × F} (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun s ↦ f (s, p.2)) p.1 :=
  ContDiffAt.comp (g := f) p.1 hf (contDiffAt_id.prodMk contDiffAt_const)

omit [FiniteDimensional ℝ F] in
/-- The restriction to a slice `t = const` of a function of class `C²`. -/
theorem contDiffAt_slice_snd {f : ℝ × F → ℝ} {p : ℝ × F} (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 2 (fun x ↦ f (p.1, x)) p.2 :=
  ContDiffAt.comp (g := f) p.2 hf (contDiffAt_const.prodMk contDiffAt_id)

/-- **The wave equation is linear.** -/
theorem waveEquation_isLinear (hk : 2 ≤ k) : (waveEquation F k).IsLinear := by
  refine localEquation_isLinear (fun p ↦ ⟨contDiffAt_const, ?_⟩) (fun f g p hf hg ↦ ⟨hf.1.add hg.1, ?_⟩)
    fun c f p hf ↦ ⟨hf.1.const_smul c, ?_⟩
  · rw [iteratedDeriv_const, InnerProductSpace.laplacian_const]; simp
  · rw [iteratedDeriv_fun_add (contDiffAt_slice_fst (hf.1.of_le hk)) (contDiffAt_slice_fst (hg.1.of_le hk)), hf.2, hg.2]
    exact ((contDiffAt_slice_snd (hf.1.of_le hk)).laplacian_add (contDiffAt_slice_snd (hg.1.of_le hk))).symm
  · have h1 := iteratedDeriv_const_smul (contDiffAt_slice_fst (hf.1.of_le hk)) c
    have h2 := InnerProductSpace.laplacian_smul c (contDiffAt_slice_snd (hf.1.of_le hk))
    refine (Eq.trans h1 ?_).trans h2.symm
    rw [hf.2]

/-- **A light-like covector** of `ℝ × F`: `σ(1, 0)² = ‖σ|F‖²`. The covector `0` satisfies it. -/
def IsLightForm (σ : ℝ × F →L[ℝ] ℝ) : Prop := σ (1, 0) ^ 2 = ‖σ.comp (ContinuousLinearMap.inr ℝ ℝ F)‖ ^ 2

omit [FiniteDimensional ℝ F] in
private theorem form_apply (σ : ℝ × F →L[ℝ] ℝ) (z : ℝ × F) : σ z = σ (1, 0) * z.1 + σ.comp (ContinuousLinearMap.inr ℝ ℝ F) z.2 := by
  have h : z = z.1 • ((1, 0) : ℝ × F) + (0, z.2) := Prod.ext (by simp) (by simp)
  conv_lhs => rw [h, map_add, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- **Plane waves**: `f(σ)` is a solution of the wave equation, for `σ` light-like and `f` of class `C^∞`. -/
theorem isSolution_planeWave (hk : k ≤ ∞) {σ : ℝ × F →L[ℝ] ℝ} (hσ : IsLightForm σ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    (waveEquation F k).IsSolution fun z ↦ f (σ z) := by
  refine waveEquation_isSolution_iff.2 ⟨(hf.comp σ.contDiff).of_le hk, fun t x ↦ ?_⟩
  set a := σ (1, 0) with ha
  set τ := σ.comp (ContinuousLinearMap.inr ℝ ℝ F) with hτ
  have hf2 : ContDiff ℝ 2 f := hf.of_le two_le_infty
  have e1 : (fun s ↦ f (σ (s, x))) = fun s ↦ (fun s' ↦ f (s' + τ x)) (a * s) := by
    funext s
    exact congrArg f (form_apply σ (s, x))
  have e2 : (fun y ↦ f (σ (t, y))) = (fun s ↦ f (a * t + s)) ∘ τ := by
    funext y
    exact congrArg f (form_apply σ (t, y))
  have hg1 : ContDiff ℝ 2 fun s' ↦ f (s' + τ x) := hf2.comp (contDiff_id.add contDiff_const)
  have hg2 : ContDiff ℝ 2 fun s ↦ f (a * t + s) := hf2.comp (contDiff_const.add contDiff_id)
  have h1 : iteratedDeriv 2 (fun s ↦ f (σ (s, x))) t = a ^ 2 * iteratedDeriv 2 f (a * t + τ x) := by
    rw [e1]
    refine (congrFun (iteratedDeriv_comp_const_mul (n := 2) hg1 a) t).trans ?_
    simp only [iteratedDeriv_comp_add_const]
  have h2 : Laplacian.laplacian (fun y ↦ f (σ (t, y))) x = ‖τ‖ ^ 2 * iteratedDeriv 2 f (a * t + τ x) := by
    rw [e2, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have h3 : ∑ i, τ (stdOrthonormalBasis ℝ F i) ^ 2 = ‖τ‖ ^ 2 := by
      have h4 := (stdOrthonormalBasis ℝ F).sum_sq_inner_left ((InnerProductSpace.toDual ℝ F).symm τ)
      simpa only [InnerProductSpace.toDual_symm_apply, LinearIsometryEquiv.norm_map] using h4
    rw [← h3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [τ.iteratedFDeriv_comp_right hg2 x (by norm_num), ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_comp_const_add]
    simp [Fin.prod_univ_two, sq]
  rw [h1, h2, ← hσ]

variable {P : ConePair (ℝ × F) (ℝ × F)} {p : ℝ × F} {σ : ℝ × F →L[ℝ] ℝ} {u : ℝ × F → ℝ}

/-- **A light-like covector which is positive on one fibre**: the causality of the cone field dominates the wave equation at no solution; neither
half holds. -/
theorem waveEquation_not_dominates (hk : 2 ≤ k) (hk' : k ≤ ∞) (hσ : IsLightForm σ)
    (hpos : ∀ w ∈ coneAt P.causal.carrier p, 0 < σ w) (hu : (waveEquation F k).IsSolution u) :
    ¬ P.causality.DeterminedByPast (waveEquation F k) u ∧ ¬ P.causality.DeterminedByFuture (waveEquation F k) u ∧
      ¬ P.causality.Dominates (waveEquation F k) u :=
  (waveEquation_isLinear hk).not_dominates_of_planeWave one_ne_zero
    (fun f hf ↦ by simpa only [smul_eq_mul, mul_one] using isSolution_planeWave hk' hσ hf) hpos hu

/-- **No light-like covector is positive on a closed cone field which dominates the wave equation**, at any point. In particular no fibre
is empty (`σ = 0`). -/
theorem exists_nonpos_of_waveEquation_dominates (hk : 2 ≤ k) (hk' : k ≤ ∞) (hu : (waveEquation F k).IsSolution u)
    (h : P.causality.Dominates (waveEquation F k) u) (p : ℝ × F) (hσ : IsLightForm σ) :
    ∃ w ∈ coneAt P.causal.carrier p, σ w ≤ 0 := by
  by_contra hc
  push Not at hc
  exact (waveEquation_not_dominates hk hk' hσ hc hu).2.2 h

/-- The covector `a dt + ⟨b, ·⟩`. -/
def lightForm (a : ℝ) (b : F) : ℝ × F →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ F + (innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ ℝ F)

omit [FiniteDimensional ℝ F] in
theorem lightForm_apply (a : ℝ) (b : F) (z : ℝ × F) : lightForm a b z = a * z.1 + ⟪b, z.2⟫_ℝ := rfl

omit [FiniteDimensional ℝ F] in
theorem isLightForm_lightForm {a : ℝ} {b : F} (h : a ^ 2 = ‖b‖ ^ 2) : IsLightForm (lightForm a b) := by
  have h1 : (lightForm a b).comp (ContinuousLinearMap.inr ℝ ℝ F) = innerSL ℝ b := by
    ext x; simp [lightForm_apply]
  rw [IsLightForm, h1, innerSL_apply_norm, lightForm_apply]
  simpa using h

/-- **No half-line dominates the wave equation** if the space has dimension at least `1`, at any solution; neither half holds. -/
theorem rayCausality_not_dominates_waveEquation [Nontrivial F] (hk : 2 ≤ k) (hk' : k ≤ ∞) {e : ℝ × F} (he : e ≠ 0)
    (hu : (waveEquation F k).IsSolution u) :
    ¬ (rayCausality e he).DeterminedByPast (waveEquation F k) u ∧ ¬ (rayCausality e he).DeterminedByFuture (waveEquation F k) u ∧
      ¬ (rayCausality e he).Dominates (waveEquation F k) u := by
  obtain ⟨a, b, hab, hpos⟩ : ∃ (a : ℝ) (b : F), a ^ 2 = ‖b‖ ^ 2 ∧ 0 < lightForm a b e := by
    obtain ⟨a, ha, hae⟩ : ∃ a : ℝ, a ^ 2 = 1 ∧ a * e.1 = |e.1| := by
      rcases le_total 0 e.1 with h | h
      · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
      · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h, neg_one_mul]⟩
    by_cases hx : e.2 = 0
    · obtain ⟨b, hb⟩ := exists_norm_eq F zero_le_one
      refine ⟨a, b, by rw [ha, hb]; norm_num, ?_⟩
      rw [lightForm_apply, hx, inner_zero_right, add_zero, hae]
      exact abs_pos.2 fun h ↦ he (Prod.ext h hx)
    · have hn : 0 < ‖e.2‖ := norm_pos_iff.2 hx
      refine ⟨a, ‖e.2‖⁻¹ • e.2, by rw [ha, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']; norm_num, ?_⟩
      rw [lightForm_apply, hae, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn.ne']
      have := abs_nonneg e.1
      linarith
  refine waveEquation_not_dominates (P := rayPair e he) (p := 0) hk hk' (isLightForm_lightForm hab) ?_ hu
  rintro _ ⟨c, hc, rfl⟩
  rw [map_smul]
  exact smul_pos hc hpos

/-- **No half-line dominates the wave equation on `ℝ × ℝⁿ`, `n ≥ 1`.** -/
theorem rayCausality_not_dominates_waveEquation_euclidean {n : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hk' : k ≤ ∞)
    {e : ℝ × EuclideanSpace ℝ (Fin n)} (he : e ≠ 0) {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : (waveEquation (EuclideanSpace ℝ (Fin n)) k).IsSolution u) :
    ¬ (rayCausality e he).Dominates (waveEquation (EuclideanSpace ℝ (Fin n)) k) u := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (rayCausality_not_dominates_waveEquation hk hk' he hu).2.2

/-! ### The light cones are contained in the cones which dominate -/

/-- A fibre of a closed cone field on a normed space is closed, with `0`. -/
theorem isClosed_coneAt_union_zero {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : ClosedConeField V V) (p : V) :
    IsClosed ((coneAt C.carrier p : Set V) ∪ {0}) := by
  have hc : Continuous fun v : V ↦ (⟨p, v⟩ : TangentBundle 𝓘(ℝ, V) V) :=
    FiberBundle.continuous_totalSpaceMk V (TangentSpace 𝓘(ℝ, V)) p
  exact C.isClosed.preimage hc

omit [FiniteDimensional ℝ F] in
/-- **Separation**: a closed cone on which `t` is positive, and which does not contain the light cone, has a light-like covector which is
positive on it. -/
theorem exists_lightForm_pos {K : Set (ℝ × F)} (hK : IsCone K) (hcl : IsClosed (K ∪ {0})) (ht : ∀ w ∈ K, 0 < w.1)
    (hsub : ¬ slopeClosed F 1 ⊆ K) : ∃ σ : ℝ × F →L[ℝ] ℝ, IsLightForm σ ∧ ∀ w ∈ K, 0 < σ w := by
  obtain ⟨z, hz, hzK⟩ := not_subset.1 hsub
  obtain ⟨q, hq, hqz⟩ := exists_form_neg hK hcl (Or.inr ⟨ContinuousLinearMap.fst ℝ ℝ F, ht⟩)
    (v := z) (fun h ↦ h.elim hzK hz.1)
  -- on the segment from `dt` to `q`, the covectors are positive on `K`
  set G : ℝ → ℝ × F →L[ℝ] ℝ := fun s ↦ (1 - s) • ContinuousLinearMap.fst ℝ ℝ F + s • q with hG
  have hGc : Continuous G := by fun_prop
  set g : ℝ → ℝ := fun s ↦ G s (1, 0) - ‖(G s).comp (ContinuousLinearMap.inr ℝ ℝ F)‖ with hg
  have hgc : Continuous g :=
    (hGc.clm_apply continuous_const).sub (hGc.clm_comp continuous_const).norm
  have hg0 : 0 ≤ g 0 := by
    simp [hg, hG]
  have hg1 : g 1 ≤ 0 := by
    have h1 : G 1 = q := by simp [hG]
    simp only [hg, h1]
    by_contra hc
    rw [not_le] at hc
    have hz1 : 0 < z.1 := fst_pos_of_slopeClosed one_pos hz
    have h2 := (q.comp (ContinuousLinearMap.inr ℝ ℝ F)).le_opNorm z.2
    have h3 := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ h2)).1
    have h4 := form_apply q z
    have h5 : ‖z.2‖ ≤ z.1 := by simpa using hz.2
    have h6 := mul_le_mul_of_nonneg_left h5 (norm_nonneg (q.comp (ContinuousLinearMap.inr ℝ ℝ F)))
    nlinarith [mul_pos hc hz1]
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' zero_le_one hgc.continuousOn ⟨hg1, hg0⟩
  refine ⟨G s, ?_, fun w hw ↦ ?_⟩
  · rw [IsLightForm, sub_eq_zero.1 hgs]
  · have h1 : G s w = (1 - s) * w.1 + s * q w := by simp [hG]
    rw [h1]
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using ht w hw
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (ht w hw).le) (mul_pos hs0 (hq w hw))

/-- **A cone field along which `t` increases, and for which a solution of the wave equation is determined by the past, contains the light
cones**, fibre by fibre: `t > 0` on `C(p)` gives `{‖x‖ ≤ t} ⊆ C(p)`. -/
theorem slopeClosed_subset_of_determinedByPast_waveEquation (hk : 2 ≤ k) (hk' : k ≤ ∞) (hu : (waveEquation F k).IsSolution u)
    (h : P.causality.DeterminedByPast (waveEquation F k) u) (ht : ∀ w : ℝ × F, w ∈ coneAt P.causal.carrier p → 0 < w.1) :
    slopeClosed F 1 ⊆ coneAt P.causal.carrier p := by
  by_contra hc
  obtain ⟨σ, hσ, hpos⟩ := exists_lightForm_pos (P.causal.isCone p) (isClosed_coneAt_union_zero P.causal p) ht hc
  exact (waveEquation_not_dominates hk hk' hσ hpos hu).1 h

/-- **The same with « determined by the future ».** -/
theorem slopeClosed_subset_of_determinedByFuture_waveEquation (hk : 2 ≤ k) (hk' : k ≤ ∞) (hu : (waveEquation F k).IsSolution u)
    (h : P.causality.DeterminedByFuture (waveEquation F k) u) (ht : ∀ w : ℝ × F, w ∈ coneAt P.causal.carrier p → 0 < w.1) :
    slopeClosed F 1 ⊆ coneAt P.causal.carrier p := by
  by_contra hc
  obtain ⟨σ, hσ, hpos⟩ := exists_lightForm_pos (P.causal.isCone p) (isClosed_coneAt_union_zero P.causal p) ht hc
  exact (waveEquation_not_dominates hk hk' hσ hpos hu).2.1 h

/-- **So the causality of the light cones is slower** than that of any cone field along which `t` increases and which dominates the wave
equation at one solution. For `F = ℝⁿ` it is that of Minkowski space (`slopePair_one_one_causality`). -/
theorem lightCone_leNested_of_dominates (hk : 2 ≤ k) (hk' : k ≤ ∞) (hu : (waveEquation F k).IsSolution u)
    (h : P.causality.Dominates (waveEquation F k) u) (ht : ∀ p w : ℝ × F, w ∈ coneAt P.causal.carrier p → 0 < w.1) :
    (slopePair F 1 1 one_pos le_rfl).causality.LeNested P.causality := fun _ _ _ hxy ↦
  ConeLe.mono hxy (union_subset_union_left _ fun z hz ↦
    slopeClosed_subset_of_determinedByPast_waveEquation (p := z.1) hk hk' hu h.1 (ht z.1) hz) Subset.rfl

/-- **A constant closed cone along which `t` increases and which dominates the wave equation contains the light cone.** -/
theorem lightCone_subset_of_constPair_dominates (hk : 2 ≤ k) (hk' : k ≤ ∞) (hu : (waveEquation F k).IsSolution u) {Ω K : Set (ℝ × F)}
    {hΩ : IsCone Ω} {ho : IsOpen Ω} {hK : IsCone K} {hr : K = univ ∨ IsRegularCone K} {hcl : IsClosed (K ∪ {0})} {hΩK : Ω ⊆ K}
    (h : (constPair Ω K hΩ ho hK hr hcl hΩK).causality.Dominates (waveEquation F k) u) (ht : ∀ w ∈ K, 0 < w.1) :
    slopeClosed F 1 ⊆ K :=
  slopeClosed_subset_of_determinedByPast_waveEquation (p := 0) hk hk' hu h.1 ht

end Wave

/-! ### On `ℝ × ℝ`, the light cones dominate -/

section Alembert

/-- The derivative of `s ↦ L s e`, for a linear form `L s` which depends on `s`. -/
private theorem hasDerivAt_clm_apply {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : ℝ → V →L[ℝ] ℝ} {L' : V →L[ℝ] ℝ} {s : ℝ}
    (h : HasDerivAt L L' s) (e : V) : HasDerivAt (fun s ↦ L s e) (L' e) s := by
  simpa using h.clm_apply (hasDerivAt_const s e)

/-- The second derivative along a line. -/
theorem iteratedDeriv_two_line {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V → ℝ} {c : ℝ → V} {e : V} {s : ℝ}
    (hc : ∀ s, HasDerivAt c e s) (hg : ContDiffAt ℝ 2 g (c s)) :
    iteratedDeriv 2 (fun s ↦ g (c s)) s = fderiv ℝ (fderiv ℝ g) (c s) e e := by
  have h1 : ∀ᶠ z in 𝓝 (c s), DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
  have h2 : deriv (fun s ↦ g (c s)) =ᶠ[𝓝 s] fun s ↦ fderiv ℝ g (c s) e := by
    filter_upwards [(hc s).continuousAt.eventually h1] with s' hs'
    exact (hs'.hasFDerivAt.comp_hasDerivAt s' (hc s')).deriv
  have h3 : DifferentiableAt ℝ (fderiv ℝ g) (c s) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h4 : HasDerivAt (fun s ↦ fderiv ℝ g (c s) e) (fderiv ℝ (fderiv ℝ g) (c s) e e) s :=
    hasDerivAt_clm_apply (h3.hasFDerivAt.comp_hasDerivAt s (hc s)) e
  rw [iteratedDeriv_succ, iteratedDeriv_one, h2.deriv_eq, h4.deriv]

/-- **Two families of characteristics**: `w` is of class `C²` on a ball, `∂_{d₁}∂_{d₂} w = 0` there, `d₁` and `d₂` generate, and `w = 0` on an open set which
contains the points `p + s d₁` and `p + s d₂`, `s > 0` small. Then `w = 0` near `p`. -/
theorem eventually_eq_zero_of_characteristics {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : V → ℝ} {p d₁ d₂ : V} {r : ℝ}
    (hr : 0 < r) (hw : ∀ z ∈ ball p r, ContDiffAt ℝ 2 w z)
    (h12 : ∀ z ∈ ball p r, fderiv ℝ (fderiv ℝ w) z d₁ d₂ = 0) (h21 : ∀ z ∈ ball p r, fderiv ℝ (fderiv ℝ w) z d₂ d₁ = 0)
    (hd : ∀ L : V →L[ℝ] ℝ, L d₁ = 0 → L d₂ = 0 → L = 0) {O : Set V} (hO : IsOpen O) (hO0 : ∀ z ∈ O, w z = 0)
    (h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • d₁ ∈ O) (h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • d₂ ∈ O) : ∀ᶠ z in 𝓝 p, w z = 0 := by
  have hOd : ∀ z ∈ O, fderiv ℝ w z = 0 := fun z hz ↦ by
    have : w =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [hO.mem_nhds hz] with y hy using hO0 y hy
    rw [this.fderiv_eq]; simp
  have hball : ∀ (d : V) (r' : ℝ), 0 < r' → ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • d ∈ ball p r' := fun d r' hr' ↦ by
    have hc := (by fun_prop : Continuous fun s : ℝ ↦ p + s • d).tendsto 0
    rw [zero_smul, add_zero] at hc
    exact (hc.eventually (ball_mem_nhds p hr')).filter_mono nhdsWithin_le_nhds
  -- `∂_d w` is constant along `d'`
  have key : ∀ d d' : V, (∀ z ∈ ball p r, fderiv ℝ (fderiv ℝ w) z d' d = 0) → (∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • d' ∈ O) →
      ∀ᶠ z in 𝓝 p, fderiv ℝ w z d = 0 := by
    intro d d' h hO'
    obtain ⟨s, hsO, hsb⟩ := (hO'.and (hball d' r hr)).exists
    have hc : Tendsto (fun z ↦ z + s • d') (𝓝 p) (𝓝 (p + s • d')) := (by fun_prop : Continuous fun z ↦ z + s • d').tendsto p
    filter_upwards [hc.eventually (hO.mem_nhds hsO), hc.eventually (isOpen_ball.mem_nhds hsb), ball_mem_nhds p hr] with z hz1 hz2 hz3
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (s • d') ∈ ball p r := fun t ht ↦ by
      have := (convex_ball p r).add_smul_sub_mem hz3 hz2 ht
      rwa [add_sub_cancel_left] at this
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ fderiv ℝ w (z + t • (s • d')) d) 0 (Icc 0 1) t := fun t ht ↦ by
      have h3 : DifferentiableAt ℝ (fderiv ℝ w) (z + t • (s • d')) :=
        ((hw _ (hseg t ht)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have h4 : HasDerivAt (fun t : ℝ ↦ z + t • (s • d')) (s • d') t := by
        simpa using ((hasDerivAt_id t).smul_const (s • d')).const_add z
      have h5 := hasDerivAt_clm_apply (h3.hasFDerivAt.comp_hasDerivAt t h4) d
      rw [map_smul, smul_apply, h _ (hseg t ht), smul_zero] at h5
      exact h5.hasDerivWithinAt
    have h6 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder (fun _ _ ↦ by simp)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    rw [zero_mul, norm_le_zero_iff, one_smul, zero_smul, add_zero, hOd _ hz1, zero_apply, zero_sub, neg_eq_zero] at h6
    exact h6
  obtain ⟨r', hr', hb⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (key d₁ d₂ h21 h2) (key d₂ d₁ h12 h1)) (ball_mem_nhds p hr))
  have hzero : ∀ z ∈ ball p r', fderiv ℝ w z = 0 := fun z hz ↦ hd _ (hb hz).1.1 (hb hz).1.2
  obtain ⟨s, hsO, hsb⟩ := (h1.and (hball d₁ r' hr')).exists
  filter_upwards [ball_mem_nhds p hr'] with z hz
  rw [← hO0 _ hsO]
  exact isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball p r').isPreconnected
    (fun y hy ↦ ((hw y (hb hy).2).differentiableAt (by simp)).differentiableWithinAt) hzero hz hsb

/-- `φ` increases to the right of `p` in a direction where its derivative is positive. -/
theorem eventually_lt_add_smul {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → ℝ} {p e : V} (hφ : DifferentiableAt ℝ φ p)
    (h : 0 < fderiv ℝ φ p e) : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ p < φ (p + s • e) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ p + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have h0 : p + (0 : ℝ) • e = p := by simp
  have h2 : HasDerivAt (fun s : ℝ ↦ φ (p + s • e)) (fderiv ℝ φ p e) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ p + s • e) 0 (by rw [h0]; exact hφ.hasFDerivAt) h1
  have h3 := ((hasDerivAt_iff_tendsto_slope.1 h2).eventually (lt_mem_nhds h)).filter_mono
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ h ↦ ne_of_gt h)
  filter_upwards [h3, self_mem_nhdsWithin] with s hs hs0
  rw [slope_def_field, h0, sub_zero] at hs
  exact sub_pos.1 ((div_pos_iff_of_pos_right hs0).1 hs)

variable {k : ℕ∞ω} {u : ℝ × ℝ → ℝ}

/-- On `ℝ × ℝ`, the wave equation with the second derivative of `f`. -/
theorem WaveAt.fderiv_eq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hk : 2 ≤ k) (hf : WaveAt k f p) :
    fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1) := by
  have h := hf.2
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real] at h
  rwa [iteratedDeriv_two_line (g := f) (c := fun s ↦ (s, p.2)) (fun s ↦ (hasDerivAt_id s).prodMk (hasDerivAt_const s p.2))
      (hf.1.of_le hk), iteratedDeriv_two_line (g := f) (c := fun x ↦ (p.1, x))
      (fun s ↦ (hasDerivAt_const s p.1).prodMk (hasDerivAt_id s)) (hf.1.of_le hk)] at h

/-- **Uniqueness from the light cones of one side** (d'Alembert): `ε = 1` or `-1`. -/
theorem wave_eventuallyEq (hk : 2 ≤ k) (hu : (waveEquation ℝ k).IsSolution u) {V : Opens (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ V) {v : V → ℝ}
    (hv : v ∈ (waveEquation ℝ k).Sol V) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOV : O ⊆ V) (hvu : ∀ z : V, (z : ℝ × ℝ) ∈ O → v z = u z)
    {ε : ℝ} (hε : ε ≠ 0) (h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • ((ε, ε) : ℝ × ℝ) ∈ O)
    (h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • ((ε, -ε) : ℝ × ℝ) ∈ O) : ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 V.isOpen p hp
  have hwave : ∀ z ∈ V, WaveAt k (fun y ↦ zeroExt V v y + (-1 : ℝ) • u y) z := fun z hz ↦ by
    have h3 := (waveEquation_isLinear hk).add_mem hv
      ((waveEquation_isLinear hk).smul_mem (-1) ((Equation.IsSolution.restrict hu V)))
    refine WaveAt.congr _ _ z ?_ (h3 z hz)
    filter_upwards [V.isOpen.mem_nhds hz] with y hy
    rw [zeroExt_of_mem hy, zeroExt_of_mem hy]
  have hC : ∀ z ∈ ball p r, ContDiffAt ℝ 2 (fun y ↦ zeroExt V v y + (-1 : ℝ) • u y) z := fun z hz ↦ (hwave z (hb hz)).1.of_le hk
  have hmix : ∀ z ∈ ball p r, ∀ D, D = fderiv ℝ (fderiv ℝ fun y ↦ zeroExt V v y + (-1 : ℝ) • u y) z →
      D (ε, ε) (ε, -ε) = 0 ∧ D (ε, -ε) (ε, ε) = 0 := by
    intro z hz D hD
    have h3 : D (1, 0) (1, 0) = D (0, 1) (0, 1) := hD ▸ (hwave z (hb hz)).fderiv_eq hk
    have h4 : D (1, 0) (0, 1) = D (0, 1) (1, 0) := hD ▸ (hC z hz).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    have h5 : ((ε, ε) : ℝ × ℝ) = ε • (1, 0) + ε • (0, 1) := by simp
    have h6 : ((ε, -ε) : ℝ × ℝ) = ε • (1, 0) - ε • (0, 1) := by simp
    rw [h5, h6]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply,
      smul_apply, smul_eq_mul, h3, h4]
    constructor <;> ring
  have h7 := eventually_eq_zero_of_characteristics (d₁ := (ε, ε)) (d₂ := (ε, -ε)) hr hC (fun z hz ↦ (hmix z hz _ rfl).1)
    (fun z hz ↦ (hmix z hz _ rfl).2) (fun L hL1 hL2 ↦ ?_) hO (fun z hz ↦ ?_) h1 h2
  · filter_upwards [h7] with z hz hzV
    rw [zeroExt_of_mem hzV, neg_one_smul] at hz
    linarith
  · have h5 : ((ε, ε) : ℝ × ℝ) = ε • (1, 0) + ε • (0, 1) := by simp
    have h6 : ((ε, -ε) : ℝ × ℝ) = ε • (1, 0) - ε • (0, 1) := by simp
    rw [h5, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hL1
    rw [h6, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hL2
    have h8 : L (1, 0) = 0 := (mul_eq_zero.1 (by linarith : ε * L (1, 0) = 0)).resolve_left hε
    have h9 : L (0, 1) = 0 := (mul_eq_zero.1 (by linarith : ε * L (0, 1) = 0)).resolve_left hε
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have h10 : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • (0, 1) := by simp
    rw [h10, map_add, map_smul, map_smul, h8, h9]; simp
  · rw [zeroExt_of_mem (hOV hz), hvu ⟨z, hOV hz⟩ hz, neg_one_smul, add_neg_cancel]

/-- **On `ℝ × ℝ`, every solution of the wave equation is unique across the hypersurfaces of the light cones.** -/
theorem waveEquation_real_uniqueAcross (hk : 2 ≤ k) (hu : (waveEquation ℝ k).IsSolution u) :
    UniqueAcross (slopePair ℝ 1 1 one_pos le_rfl).causal (waveEquation ℝ k) u := by
  have hinc : ∀ {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}, IncAt (slopePair ℝ 1 1 one_pos le_rfl).causal φ p →
      0 < fderiv ℝ φ p (1, 1) ∧ 0 < fderiv ℝ φ p (1, -1) := fun {φ p} h ↦ by
    have h1 := h ((1, 1) : ℝ × ℝ) (show ((1, 1) : ℝ × ℝ) ∈ slopeClosed ℝ 1 by simp [slopeClosed])
    have h2 := h ((1, -1) : ℝ × ℝ) (show ((1, -1) : ℝ × ℝ) ∈ slopeClosed ℝ 1 by simp [slopeClosed])
    rw [dAt_eq_fderiv] at h1 h2
    exact ⟨h1, h2⟩
  have hVs : ∀ {V : Opens (ℝ × ℝ)} {p : ℝ × ℝ}, p ∈ V → ∀ e : ℝ × ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • e ∈ V := fun {V p} hp e ↦ by
    have hc := (by fun_prop : Continuous fun s : ℝ ↦ p + s • e).tendsto 0
    rw [zero_smul, add_zero] at hc
    exact (hc.eventually (V.isOpen.mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  have hd : ∀ {V : Opens (ℝ × ℝ)} {p : ℝ × ℝ} {φ : ℝ × ℝ → ℝ}, p ∈ V → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ φ V → DifferentiableAt ℝ φ p :=
    fun {V p φ} hp hφ ↦ mdifferentiableAt_iff_differentiableAt.1
      ((hφ.contMDiffAt (V.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
  constructor
  · intro V p hp v hv φ hφ hi h
    obtain ⟨i1, i2⟩ := hinc hi
    have hneg : ∀ e : ℝ × ℝ, 0 < fderiv ℝ φ p e → ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (p + s • (-e)) < φ p := fun e he ↦ by
      have h3 := eventually_lt_add_smul (φ := fun z ↦ -φ z) (e := -e) (hd hp hφ).neg (by
        rw [fderiv_fun_neg]; simpa using he)
      exact h3.mono fun s hs ↦ neg_lt_neg_iff.1 hs
    refine wave_eventuallyEq hk hu hp hv (O := V ∩ φ ⁻¹' Iio (φ p)) (hφ.continuousOn.isOpen_inter_preimage V.isOpen isOpen_Iio)
      inter_subset_left (fun z hz ↦ h z hz.2) (ε := -1) (by norm_num) ?_ ?_
    · have h4 : ((-1, -1) : ℝ × ℝ) = -(1, 1) := by simp
      rw [h4]
      exact (hVs hp _).and (hneg _ i1)
    · have h4 : ((-1, - -1) : ℝ × ℝ) = -(1, -1) := by simp
      rw [h4]
      exact (hVs hp _).and (hneg _ i2)
  · intro V p hp v hv φ hφ hi h
    obtain ⟨i1, i2⟩ := hinc hi
    exact wave_eventuallyEq hk hu hp hv (O := V ∩ φ ⁻¹' Ioi (φ p)) (hφ.continuousOn.isOpen_inter_preimage V.isOpen isOpen_Ioi)
      inter_subset_left (fun z hz ↦ h z hz.2) (ε := 1) one_ne_zero ((hVs hp _).and (eventually_lt_add_smul (hd hp hφ) i1))
      ((hVs hp _).and (eventually_lt_add_smul (hd hp hφ) i2))

/-- **On `ℝ × ℝ`, the light cones dominate the wave equation.** -/
theorem lightCone_dominates_waveEquation_real (hk : 2 ≤ k) :
    (slopePair ℝ 1 1 one_pos le_rfl).causality.DominatesEquation (waveEquation ℝ k) := fun _ hu ↦
  (waveEquation_real_uniqueAcross hk hu).dominates fun _ ↦ slopeClosed_isRegular (F := ℝ) one_pos

/-- **On `ℝ × ℝ`, the light cones are the slowest**: a cone field along which `t` increases dominates the wave equation at a solution if and only if
each of its fibres contains the light cone. -/
theorem dominates_waveEquation_real_iff (hk : 2 ≤ k) (hk' : k ≤ ∞) (hu : (waveEquation ℝ k).IsSolution u) {P : ConePair (ℝ × ℝ) (ℝ × ℝ)}
    (ht : ∀ p w : ℝ × ℝ, w ∈ coneAt P.causal.carrier p → 0 < w.1) :
    P.causality.Dominates (waveEquation ℝ k) u ↔ ∀ p : ℝ × ℝ, slopeClosed ℝ 1 ⊆ coneAt P.causal.carrier p := by
  refine ⟨fun h p ↦ slopeClosed_subset_of_determinedByPast_waveEquation hk hk' hu h.1 (ht p), fun h ↦ ?_⟩
  refine (lightCone_dominates_waveEquation_real hk u hu).of_faster fun U x y hxy ↦ ?_
  exact ConeLe.mono hxy (union_subset_union_left _ fun z hz ↦ h z.1 hz) Subset.rfl

end Alembert

/-! ### Instances -/

section Instances

/-- The covector `dt + dx` of `ℝ × ℝ` is light-like. -/
theorem isLightForm_one_one : IsLightForm (lightForm (1 : ℝ) (1 : ℝ)) := isLightForm_lightForm (by simp)

/-- `u(t, x) = t x` is a solution of the wave equation on `ℝ × ℝ`. -/
theorem isSolution_mul (k : ℕ∞ω) : (waveEquation ℝ k).IsSolution fun p ↦ p.1 * p.2 := by
  refine waveEquation_isSolution_iff.2 ⟨contDiff_fst.mul contDiff_snd, fun t x ↦ ?_⟩
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have e1 : deriv (fun s : ℝ ↦ s * x) = fun _ ↦ x := by funext s; simp
  have e2 : deriv (fun y : ℝ ↦ t * y) = fun _ ↦ t := by funext s; simp
  change deriv (deriv fun s : ℝ ↦ s * x) t = deriv (deriv fun y : ℝ ↦ t * y) x
  rw [e1, e2]; simp

/-- **An instance of the hypotheses of the plane waves**: the wave equation on `ℝ × ℝ` with solutions of class `C²`, `σ = dt + dx`, `r = 1`, and the half-line of
`(1, 0)`. The conclusion, at the solution `u(t, x) = t x`. -/
theorem planeWave_example :
    let P := rayPair ((1, 0) : ℝ × ℝ) (one_zero_ne_zero ℝ)
    let σ : ℝ × ℝ →L[ℝ] ℝ := lightForm (1 : ℝ) (1 : ℝ)
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
    ((waveEquation ℝ 2).IsLinear ∧ (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (waveEquation ℝ 2).IsSolution fun z ↦ f (σ z) • (1 : ℝ)) ∧
      (∀ w ∈ coneAt P.causal.carrier (0 : ℝ × ℝ), 0 < σ w) ∧ (waveEquation ℝ 2).IsSolution u) ∧
    ¬ P.causality.Dominates (waveEquation ℝ 2) u := by
  intro P σ u
  have h2 := two_le_infty
  have hw : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (waveEquation ℝ 2).IsSolution fun z ↦ f (σ z) • (1 : ℝ) := fun f hf ↦ by
    simpa only [smul_eq_mul, mul_one] using isSolution_planeWave h2 isLightForm_one_one hf
  have hσ : ∀ w ∈ coneAt P.causal.carrier (0 : ℝ × ℝ), 0 < σ w := by
    rintro _ ⟨c, hc, rfl⟩
    rw [map_smul, lightForm_apply]
    simpa using hc
  have hu : (waveEquation ℝ 2).IsSolution u := isSolution_mul 2
  exact ⟨⟨waveEquation_isLinear le_rfl, hw, hσ, hu⟩,
    ((waveEquation_isLinear le_rfl).not_dominates_of_planeWave one_ne_zero hw hσ hu).2.2⟩

/-- **An instance of the hypotheses of the inclusion of the light cones**: on `ℝ × ℝ`, `t` increases along the light cones and they dominate the wave
equation, at the solution `u(t, x) = t x`; the half-line of `(1, 0)`, along which `t` increases too, does not. -/
theorem slowest_example :
    (∀ p w : ℝ × ℝ, w ∈ coneAt (slopePair ℝ 1 1 one_pos le_rfl).causal.carrier p → 0 < w.1) ∧
      (slopePair ℝ 1 1 one_pos le_rfl).causality.Dominates (waveEquation ℝ 2) (fun p ↦ p.1 * p.2) ∧
      (∀ p w : ℝ × ℝ, w ∈ coneAt (rayPair ((1, 0) : ℝ × ℝ) (one_zero_ne_zero ℝ)).causal.carrier p → 0 < w.1) ∧
      ¬ (rayCausality ((1, 0) : ℝ × ℝ) (one_zero_ne_zero ℝ)).Dominates (waveEquation ℝ 2) fun p ↦ p.1 * p.2 :=
  ⟨fun _ _ hw ↦ fst_pos_of_slopeClosed one_pos hw, lightCone_dominates_waveEquation_real le_rfl _ (isSolution_mul 2),
    fun _ _ hw ↦ (mem_rayCone_one_zero.1 hw).1,
    (rayCausality_not_dominates_waveEquation le_rfl two_le_infty (one_zero_ne_zero ℝ) (isSolution_mul 2)).2.2⟩

/-- **Instances of the equivalence**, for the constant half-line of `(1, 0)` on `ℝ × ℝ`, whose fibres are regular: both sides hold for `∂ₜu = 0` at
`u(t, x) = x`, and none of them for the wave equation at `0`. -/
theorem dominates_iff_example :
    let P := rayPair ((1, 0) : ℝ × ℝ) (one_zero_ne_zero ℝ)
    (∀ x, IsRegularCone (coneAt P.causal.carrier x)) ∧
      (P.causality.Dominates (verticalEquation ℝ ℝ) (fun p ↦ p.2) ∧ UniqueAcross P.causal (verticalEquation ℝ ℝ) fun p ↦ p.2) ∧
      ¬ P.causality.Dominates (waveEquation ℝ 2) (fun _ ↦ 0) ∧ ¬ UniqueAcross P.causal (waveEquation ℝ 2) fun _ ↦ 0 := by
  intro P
  have h1 : P.causality.Dominates (verticalEquation ℝ ℝ) fun p ↦ p.2 :=
    verticalEquation_dominates _ fun p ↦ Eventually.of_forall fun s _ ↦ rfl
  have h2 : ¬ P.causality.Dominates (waveEquation ℝ 2) fun _ ↦ 0 :=
    (rayCausality_not_dominates_waveEquation le_rfl two_le_infty (one_zero_ne_zero ℝ)
      (waveEquation_isLinear le_rfl).isSolution_zero).2.2
  exact ⟨rayPair_regular, ⟨h1, uniqueAcross_of_dominates h1⟩, h2, fun h ↦ h2 ((dominates_iff_uniqueAcross rayPair_regular).2 h)⟩

/-- **An instance of the negative criterion**: the wave equation on `ℝ × ℝ`, `V = ℝ × ℝ`, `p = 0`, `φ = t + x`, and the solution
`v = exp(-1/(t + x))` for `t + x > 0`, `0` elsewhere; the half-line of `(1, 0)`. All the hypotheses hold, at `u = 0`. -/
theorem negative_criterion_example :
    let P := rayPair ((1, 0) : ℝ × ℝ) (one_zero_ne_zero ℝ)
    let φ : ℝ × ℝ → ℝ := fun z ↦ z.1 + z.2
    let v : (⊤ : Opens (ℝ × ℝ)) → ℝ := fun z ↦ expNegInvGlue (φ z)
    (v ∈ (waveEquation ℝ 2).Sol ⊤ ∧ ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 φ 0 ∧ IncAt P.causal φ 0 ∧ (∀ z : (⊤ : Opens (ℝ × ℝ)), φ z < φ 0 → v z = 0) ∧
      ¬ ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ hz : z ∈ (⊤ : Opens (ℝ × ℝ)), v ⟨z, hz⟩ = 0) ∧
    ¬ P.causality.Dominates (waveEquation ℝ 2) fun _ ↦ 0 := by
  intro P φ v
  have hφσ : φ = lightForm (1 : ℝ) (1 : ℝ) := by
    funext z; rw [lightForm_apply]; simp [φ]
  have h1 : v ∈ (waveEquation ℝ 2).Sol ⊤ := by
    have := isSolution_planeWave (k := 2) two_le_infty isLightForm_one_one expNegInvGlue.contDiff
    rw [← hφσ] at this
    exact this
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 φ 0 := contMDiffAt_iff_contDiffAt.2 (by fun_prop)
  have h3 : IncAt P.causal φ 0 := by
    rintro _ ⟨c, hc, rfl⟩
    rw [dAt_eq_fderiv, hφσ, ContinuousLinearMap.fderiv, map_smul, lightForm_apply]
    simpa using hc
  have h4 : ∀ z : (⊤ : Opens (ℝ × ℝ)), φ z < φ 0 → v z = 0 := fun z hz ↦ expNegInvGlue.zero_of_nonpos (by simpa [φ] using hz.le)
  have h5 : ¬ ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∀ hz : z ∈ (⊤ : Opens (ℝ × ℝ)), v ⟨z, hz⟩ = 0 := fun h ↦ by
    have hc : Tendsto (fun s : ℝ ↦ ((s, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ ((s, 0) : ℝ × ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
    have := hs trivial
    simp only [v, φ, add_zero] at this
    exact (expNegInvGlue.pos_of_pos hs0).ne' this
  exact ⟨⟨h1, h2, h3, h4, h5⟩, not_dominates_of_eq_of_lt (V := ⊤) trivial h1 (by fun_prop) h2 h3 h4 h5⟩

/-- The equation on `ℝ` whose solutions are all the maps. -/
def allMapsEquation : Equation ℝ ℝ where
  Sol _ := univ
  restrict _ _ _ := trivial
  glue _ _ _ _ _ := trivial

/-- **A full fibre cannot be allowed in the equivalence**: on `ℝ`, with the full cone at each point, every `u` is unique across the hypersurfaces, for every
equation with values in `ℝ`, as there is none; and the causality does not dominate the equation whose solutions are all the maps. -/
theorem fullCone_uniqueAcross_not_dominates : ∃ P : ConePair ℝ ℝ, (∀ x, coneAt P.causal.carrier x = univ) ∧
    (∀ (𝓔 : Equation ℝ ℝ) (u : ℝ → ℝ), UniqueAcross P.causal 𝓔 u) ∧ ¬ P.causality.Dominates allMapsEquation fun _ ↦ 0 := by
  let P : ConePair ℝ ℝ := constPair ∅ univ ⟨fun _ _ _ h ↦ h.elim, fun _ _ h _ ↦ h.elim⟩ isOpen_empty
    ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩ (Or.inl rfl) (by simp) (empty_subset _)
  have hno : ∀ (φ : ℝ → ℝ) (p : ℝ), ¬ IncAt P.causal φ p := fun φ p h ↦ by
    have := h (0 : ℝ) trivial
    rw [dAt_eq_fderiv, map_zero] at this
    exact lt_irrefl _ this
  refine ⟨P, fun _ ↦ rfl, fun _ _ ↦ ⟨fun _ _ _ _ _ _ _ h ↦ absurd h (hno _ _), fun _ _ _ _ _ _ _ h ↦ absurd h (hno _ _)⟩, fun h ↦ ?_⟩
  obtain ⟨U, h0, -, hU⟩ := h.1 0 univ univ_mem
  have h1 := hU (fun x ↦ if (x : ℝ) = 0 then 1 else 0) trivial fun y _ hy ↦ by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz _
    exact if_neg hz
  have h2 := h1.self_of_nhds h0
  simp at h2

end Instances

end Causal
