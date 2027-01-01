import Lorentz.Dominating.LinearWave
import Lorentz.GaussLemma.Causal
import Lorentz.BornInfeldCausal.StablyCausal
import Causal.Cone.DominatingConverse

/-!
# A dominating cone field contains the light cones: the order half, in every dimension

Target `T-lor-waves-slowest` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`. The statement is R4 of the author's catalogue of equations, `programme/pde/atlas.toml`:

> *For a smooth linear wave equation, a dominating closed cone field on which t increases, dt time-like, contains the light cones.*

This file has step 1 of the argument, and the conclusion from it. The analysis, steps 2–4 (a progressing wave, and one linear Cauchy problem), is the predicate `TimeOrientation.HasNullSolutions`, a
**named hypothesis**; it is proved in `Plane` and `Conformal` in the cases listed in `Lorentz.WavesSlowest`.

* `TimeOrientation.IsPastNull`, `TimeOrientation.exists_isPastNull_pos`: **step 1**. `K` is a closed convex cone of `T_x M`, a covector `θ` is positive on `K` and on the future causal vectors, and `K`
  does not contain all of these: there is a past null vector `n` with `g(n, ·) > 0` on `K`. No regularity of `g`.
* `LinearWaveAt.add`, `add_mem_linearWaveEquation`: the equation is affine, so `h` is arbitrary.
* `HasSolutionAcross g X a k p σ`: near `p`, a solution of the homogeneous equation, `0` where `φ < φ(p)`, not `0` near `p`, with `dφ_p = σ`.
* `not_determinedByPast_of_hasSolutionAcross`, `not_determinedByFuture_of_hasSolutionAcross`: the negative criterion, at any solution.
* `futureCausal_subset_of_determinedByPast`, `futureCausal_subset_of_determinedByFuture`: at one point `p`, each half alone.
* **`futureCausal_subset_of_dominates_of_hasNullSolutions`**: R4, conditional. **`dominates_linearWaveEquation_iff_of_hasNullSolutions`**: with the energy criterion, the equivalence, conditional.
* `dominates_of_futureCausal_subset`: the converse, unconditional.

## Hypothesis checklist

| R4 | here |
|---|---|
| `g`, `X`, `a` smooth | ⚠ weakened: `M` of class `C²` and `g` continuous for the conditional inclusion; `g` of class `C¹`, `X`, `a` continuous for the converse. The regularity is in the predicate |
| `C` closed cone field | ✓ carried (`Causal.ConePair`; an empty or a full fibre is allowed by the type, a full one is excluded by `θ`) |
| `t` increases on `C`, `dt` time-like | ⚠ weakened: at each `p` a covector `θ` positive on `C(p)` and on the future causal vectors, `θ` need not be closed; `IsTemporal.exists_covector` gives it from `t` |
| `C` dominates | ⚠ weakened: one solution is determined by the past, or by the future |
| the solutions of steps 2–4 | ✗ **added as a hypothesis**, `HasNullSolutions` |
| dimension | `1 < dim M`. In R4 it is not said; see SCOPE |

## SCOPE (disclosed)

* **The inclusion in dimension `1 + n`, `n ≥ 2`, for a general metric is conditional on `HasNullSolutions`**. Its proof needs the local solution of a linear Cauchy problem with variable coefficients, in class
  `C^k`, which is not in the library.
* `C(p) = ∅`: the segment of R4 from `dt` to `σ₁` may cross the null covectors at `0` only. Then `C(p)` is empty and any null covector is positive on it; here this case is separate, and it
  needs `1 < dim M`. In dimension `1` there is no null vector, the predicate is empty, and the inclusion for an empty fibre would use the solutions of an ordinary differential equation.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Causal (ConePair Equation coneAt IsCone IsRegularCone IncAt dAt ConeLe zeroExt zeroExt_of_mem mem_localEquation_iff localEquation_isSolution_iff)

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ### A null covector positive on a closed cone -/

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} {x : M}

/-- A past timelike vector has positive products with the future causal vectors. -/
theorem val_pos_of_past {n z : TangentSpace 𝓘(ℝ, E) x} (hn : τ.IsFutureTimelike (-n)) (hz : τ.IsFutureCausal z) : 0 < g.val x n z := by
  have h : g.val x (-n) z < 0 := g.val_neg_of_val_neg (τ.timelike x) hn.1 hn.2 hz.1 hz.2
  rw [map_neg] at h
  exact neg_lt_zero.1 h

/-- `g(n, n) = 0` and `n` is past-directed: `n` is not `0`, and `g(n, ·)` is a null covector, not `0`, non-negative on the future causal vectors. -/
def IsPastNull (τ : TimeOrientation g) (n : TangentSpace 𝓘(ℝ, E) x) : Prop := τ.IsFutureCausal (-n) ∧ g.val x n n = 0

/-- In dimension at least `2` there is a past null vector. -/
theorem exists_isPastNull [FiniteDimensional ℝ E] (hdim : 1 < finrank ℝ E) (τ : TimeOrientation g) (x : M) :
    ∃ n : TangentSpace 𝓘(ℝ, E) x, τ.IsPastNull n := by
  let l' : E →L[ℝ] ℝ := g.val x (τ.field x)
  let l : E →ₗ[ℝ] ℝ := l'
  obtain ⟨e, he, he0⟩ : ∃ e ∈ LinearMap.ker l, e ≠ 0 := by
    refine (Submodule.ne_bot_iff _).1 fun h ↦ ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker l
    rw [h, finrank_bot] at h1
    have h2 : finrank ℝ (LinearMap.range l) ≤ finrank ℝ ℝ := Submodule.finrank_le _
    rw [finrank_self] at h2
    omega
  let e' : TangentSpace 𝓘(ℝ, E) x := e
  have h0 : g.val x (τ.field x) e' = 0 := he
  have h0' : g.val x e' (τ.field x) = 0 := by rw [g.symm]; exact h0
  have hT : g.val x (τ.field x) (τ.field x) < 0 := τ.timelike x
  have h1 : 0 < g.val x e' e' := (τ.timelike x).pos_of_orthogonal h0 he0
  set c := Real.sqrt (-(g.val x (τ.field x) (τ.field x)) / g.val x e' e') with hc
  have hc2 : c ^ 2 * g.val x e' e' = -(g.val x (τ.field x) (τ.field x)) := by
    rw [hc, Real.sq_sqrt (div_nonneg (by linarith) h1.le)]
    field_simp
  have hnn : g.val x (-(τ.field x) + c • e') (-(τ.field x) + c • e') = 0 := by
    simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul, h0, h0']
    linarith
  have hTn : g.val x (τ.field x) (-(-(τ.field x) + c • e')) < 0 := by
    simp only [map_add, map_neg, map_smul, smul_eq_mul, h0]
    linarith
  refine ⟨-(τ.field x) + c • e', ⟨⟨fun h ↦ ?_, ?_⟩, hTn⟩, hnn⟩
  · rw [h, map_zero] at hTn; exact lt_irrefl _ hTn
  · rw [map_neg (g.val x), neg_apply, map_neg, neg_neg, hnn]

/-- **Separation by a null covector** (R4, step 1). Let `K` be a closed cone of `T_x M`, not empty, on which a covector `θ` is positive, `θ` being positive on the future causal
vectors too. If `K` does not contain all the future causal vectors, there is a past null vector `n` with `g(n, ·) > 0` on `K`. -/
theorem exists_isPastNull_pos_of_nonempty [FiniteDimensional ℝ E] {K : Set (TangentSpace 𝓘(ℝ, E) x)} (hK : IsCone K) (hcl : IsClosed (K ∪ {0}))
    {θ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hθK : ∀ w ∈ K, 0 < θ w) (hθ : ∀ z, τ.IsFutureCausal z → 0 < θ z) (hne : K.Nonempty)
    (hsub : ¬ {z | τ.IsFutureCausal z} ⊆ K) : ∃ n : TangentSpace 𝓘(ℝ, E) x, τ.IsPastNull n ∧ ∀ w ∈ K, 0 < g.val x n w := by
  obtain ⟨z, hz, hzK⟩ := not_subset.1 hsub
  have hz : τ.IsFutureCausal z := hz
  obtain ⟨q, hq, hqz⟩ : ∃ q : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ, (∀ w ∈ K, 0 < q w) ∧ q z < 0 :=
    Causal.exists_form_neg (V := E) (C := K) hK hcl (Or.inr ⟨θ, hθK⟩) (v := z) (fun h ↦ h.elim hzK hz.1.1)
  obtain ⟨a, ha, haθ⟩ := exists_past_gradient hθ
  obtain ⟨b, hbq⟩ : ∃ b : TangentSpace 𝓘(ℝ, E) x, ∀ v, g.val x b v = q v := by
    obtain ⟨A, hA⟩ := Metric.IsStrong.isInvertible (g := g) x
    let q' : E →L[ℝ] ℝ := q
    have h1 : g.form x (A.symm q') = q' := by rw [← hA]; exact A.apply_symm_apply q'
    exact ⟨A.symm q', fun v ↦ congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h1⟩
  -- the segment from `a`, the gradient of `θ`, to `b`, that of `q`
  set m : ℝ → TangentSpace 𝓘(ℝ, E) x := fun s ↦ (1 - s) • a + s • b with hm
  have hmv : ∀ s v, g.val x (m s) v = (1 - s) * θ v + s * q v := fun s v ↦ by
    simp only [hm, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, haθ, hbq]
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, 0 < g.val x (m s) w := fun s hs w hw ↦ by
    rw [hmv]
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using hθK w hw
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) (hθK w hw).le) (mul_pos hs0 (hq w hw))
  set H : ℝ → ℝ := fun s ↦ g.val x (m s) (m s) with hH
  set c : ℝ → ℝ := fun s ↦ g.val x (τ.field x) (m s) with hcdef
  have hHe : ∀ s, H s = (1 - s) ^ 2 * g.val x a a + (1 - s) * s * (g.val x a b + g.val x b a) + s ^ 2 * g.val x b b := fun s ↦ by
    simp only [hH, hm, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have hce : ∀ s, c s = (1 - s) * g.val x (τ.field x) a + s * g.val x (τ.field x) b := fun s ↦ by
    simp only [hcdef, hm, map_add, map_smul, smul_eq_mul]
  have hHc : Continuous H := by rw [funext hHe]; fun_prop
  have hcc : Continuous c := by rw [funext hce]; fun_prop
  have hm0 : m 0 = a := by simp [hm]
  have hm1 : m 1 = b := by simp [hm]
  have hH0 : H 0 < 0 := by
    have h1 : g.val x (-a) (-a) < 0 := ha.1
    rw [map_neg (g.val x), neg_apply, map_neg, neg_neg] at h1
    simpa only [hH, hm0] using h1
  have hc0 : 0 < c 0 := by
    have h1 : g.val x (τ.field x) (-a) < 0 := ha.2
    rw [map_neg] at h1
    simp only [hcdef, hm0]
    exact neg_lt_zero.1 h1
  -- where `H < 0`, `c` has no zero
  have hc_ne : ∀ s, H s < 0 → c s ≠ 0 := fun s hs ↦ τ.val_field_ne_zero (Metric.IsTimelike.isCausalVector hs)
  set S := Icc (0 : ℝ) 1 ∩ {s | 0 ≤ H s} with hS
  have hSne : S.Nonempty := by
    by_contra hemp
    have hneg : ∀ s ∈ Icc (0 : ℝ) 1, H s < 0 := fun s hs ↦ by
      by_contra hcon
      exact hemp ⟨s, hs, not_lt.1 hcon⟩
    have hc1 : 0 < c 1 := by
      by_contra hcon
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hcc.continuousOn ⟨not_lt.1 hcon, hc0.le⟩
      exact hc_ne s (hneg s hs) hs0
    have hb : τ.IsFutureTimelike (-b) := by
      refine ⟨?_, ?_⟩
      · have h1 := hneg 1 (right_mem_Icc.2 zero_le_one)
        simp only [hH, hm1] at h1
        change g.val x (-b) (-b) < 0
        rwa [map_neg (g.val x), neg_apply, map_neg, neg_neg]
      · rw [map_neg]
        simp only [hcdef, hm1] at hc1
        exact neg_lt_zero.2 hc1
    have h1 := val_pos_of_past hb hz
    rw [hbq] at h1
    exact lt_asymm h1 hqz
  have hScl : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hHc)
  obtain ⟨s, ⟨hs, hsH⟩, hmin⟩ := hScl.exists_isLeast hSne
  have hsH : 0 ≤ H s := hsH
  have hlt : ∀ t ∈ Ico 0 s, H t < 0 := fun t ht ↦ by
    by_contra hcon
    exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans hs.2⟩, not_lt.1 hcon⟩) (not_le.2 ht.2)
  have hs0 : 0 < s := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h] at hsH; exact absurd hH0 (not_lt.2 hsH)
    · exact h
  have hmem : Ico 0 s ∈ 𝓝[<] s := by
    filter_upwards [Ioo_mem_nhdsLT hs0] with t ht using ⟨ht.1.le, ht.2⟩
  have hHs : H s = 0 := by
    refine le_antisymm (le_of_tendsto ((hHc.tendsto s).mono_left (nhdsWithin_le_nhds (s := Iio s))) ?_) hsH
    filter_upwards [hmem] with t ht using (hlt t ht).le
  have hcs : 0 ≤ c s := by
    refine ge_of_tendsto ((hcc.tendsto s).mono_left (nhdsWithin_le_nhds (s := Iio s))) ?_
    filter_upwards [hmem] with t ht
    by_contra hcon
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' ht.1 hcc.continuousOn ⟨(not_le.1 hcon).le, hc0.le⟩
    exact hc_ne r (hlt r ⟨hr.1, hr.2.trans_lt ht.2⟩) hr0
  obtain ⟨w, hw⟩ := hne
  have hms : m s ≠ 0 := fun h ↦ by
    have := hpos s hs w hw
    rw [h, map_zero] at this
    exact lt_irrefl _ this
  have hcaus : g.IsCausalVector (m s) := ⟨hms, hHs.le⟩
  have hcs' : 0 < c s := lt_of_le_of_ne hcs (τ.val_field_ne_zero hcaus).symm
  refine ⟨m s, ⟨⟨⟨neg_ne_zero.2 hms, ?_⟩, ?_⟩, hHs⟩, hpos s hs⟩
  · rw [map_neg (g.val x), neg_apply, map_neg, neg_neg]
    exact hHs.le
  · rw [map_neg]
    exact neg_lt_zero.2 hcs'

/-- The same, with `K` empty or not, in dimension at least `2`. -/
theorem exists_isPastNull_pos [FiniteDimensional ℝ E] {K : Set (TangentSpace 𝓘(ℝ, E) x)} (hK : IsCone K) (hcl : IsClosed (K ∪ {0}))
    {θ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ} (hθK : ∀ w ∈ K, 0 < θ w) (hθ : ∀ z, τ.IsFutureCausal z → 0 < θ z)
    (hdim : 1 < finrank ℝ E ∨ K.Nonempty) (hsub : ¬ {z | τ.IsFutureCausal z} ⊆ K) :
    ∃ n : TangentSpace 𝓘(ℝ, E) x, τ.IsPastNull n ∧ ∀ w ∈ K, 0 < g.val x n w := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨n, hn⟩ := τ.exists_isPastNull (hdim.resolve_right not_nonempty_empty) x
    exact ⟨n, hn, fun _ h ↦ h.elim⟩
  · exact exists_isPastNull_pos_of_nonempty hK hcl hθK hθ hne hsub

end TimeOrientation

/-! ### The equation is affine -/

section Affine

variable {g : Metric E M} {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {a h h' : M → ℝ} {k : ℕ∞ω} {f f' : M → ℝ} {x : M}

theorem Metric.dAlembert_add [IsManifold 𝓘(ℝ, E) 2 M] (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f x) (hf' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f' x) :
    g.dAlembert (fun z ↦ f z + f' z) x = g.dAlembert f x + g.dAlembert f' x := by
  set e := chartAt E x with he
  have hx : e.symm (e x) = x := e.left_inv (mem_chart_source E x)
  have c1 : ContDiffAt ℝ 2 (f ∘ e.symm) (e x) :=
    contDiffAt_comp_symm (IsManifold.chart_mem_maximalAtlas x) (mem_chart_target E x) (by rwa [← he, hx])
  have c2 : ContDiffAt ℝ 2 (f' ∘ e.symm) (e x) :=
    contDiffAt_comp_symm (IsManifold.chart_mem_maximalAtlas x) (mem_chart_target E x) (by rwa [← he, hx])
  have d1 : fderiv ℝ ((fun z ↦ f z + f' z) ∘ e.symm) =ᶠ[𝓝 (e x)] fderiv ℝ (f ∘ e.symm) + fderiv ℝ (f' ∘ e.symm) := by
    filter_upwards [c1.eventually (by simp), c2.eventually (by simp)] with y y1 y2
    exact fderiv_add (y1.differentiableAt two_ne_zero) (y2.differentiableAt two_ne_zero)
  have d2 : fderiv ℝ (fderiv ℝ ((fun z ↦ f z + f' z) ∘ e.symm)) (e x) = fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x) + fderiv ℝ (fderiv ℝ (f' ∘ e.symm)) (e x) := by
    rw [d1.fderiv_eq]
    exact fderiv_add ((c1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have h1 : g.hessianIn e (fun z ↦ f z + f' z) (e x) = g.hessianIn e f (e x) + g.hessianIn e f' (e x) := by
    ext v w
    simp only [hessianIn_apply, add_apply, d2, d1.self_of_nhds, Pi.add_apply]
    ring
  rw [dAlembert, dAlembert, dAlembert, dAlembertIn, dAlembertIn, dAlembertIn, ← he, h1, formTrace_add]

/-- **The sum of a solution for `h` and one for `h'` is a solution for `h + h'`.** -/
theorem LinearWaveAt.add [IsManifold 𝓘(ℝ, E) 2 M] (hk : 2 ≤ k) (hf : LinearWaveAt g X a h k f x) (hf' : LinearWaveAt g X a h' k f' x) :
    LinearWaveAt g X a (fun z ↦ h z + h' z) k (fun z ↦ f z + f' z) x := by
  refine ⟨hf.1.add hf'.1, ?_⟩
  have h2 : (2 : ℕ∞ω) ≠ 0 := two_ne_zero
  have d1 := (hf.1.of_le hk).mdifferentiableAt h2
  have d2 := (hf'.1.of_le hk).mdifferentiableAt h2
  have e1 := hf.2
  have e2 := hf'.2
  rw [Metric.dAlembert_add (hf.1.of_le hk) (hf'.1.of_le hk), Causal.dAt_add d1 d2]
  linear_combination e1 + e2

end Affine

/-! ### The analysis, as a predicate -/

section Predicate

variable (g : Metric E M) (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (a : M → ℝ) (k : ℕ∞ω)

/-- **A solution of the homogeneous equation which starts on a hypersurface of conormal `σ` at `p`**: near `p` there are a function `φ`, continuous, of class `C¹` at `p`, with
`dφ_p = σ`, and a solution `v` of class `C^k` of `□_g v + X(v) + a v = 0`, which is `0` where `φ < φ(p)`, and is not `0` near `p`. -/
def HasSolutionAcross (p : M) (σ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ) : Prop :=
  ∃ (V : Opens M) (φ : M → ℝ) (v : V → ℝ), p ∈ V ∧ v ∈ (linearWaveEquation g X a (fun _ ↦ 0) k).Sol V ∧ ContinuousOn φ V ∧
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p ∧ (∀ z : TangentSpace 𝓘(ℝ, E) p, dAt φ (⟨p, z⟩ : TangentBundle 𝓘(ℝ, E) M) = σ z) ∧
    (∀ z : V, φ z < φ p → v z = 0) ∧ ¬ ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = 0

variable {g} in
/-- **The analysis which R4 uses**: at each point `p`, and for each past null vector `n` at `p`, there is a solution of the homogeneous equation which starts on a hypersurface of
conormal `g(n, ·)`. It is a hypothesis of the theorems for a general `(M, g)`, and it is proved here in dimension `1 + 1` and for coefficients which depend on the time only. -/
def TimeOrientation.HasNullSolutions (τ : TimeOrientation g) : Prop :=
  ∀ (p : M) (n : TangentSpace 𝓘(ℝ, E) p), τ.IsPastNull n → HasSolutionAcross g X a k p (g.val p n)

end Predicate

/-! ### The cone fields which dominate -/

section Main

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M] {g : Metric E M} {τ : TimeOrientation g} {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {a h : M → ℝ} {k : ℕ∞ω}
  {P : ConePair E M} {p : M} {u : M → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A solution on `M` for `h` plus a solution of the homogeneous equation on `V`. -/
theorem add_mem_linearWaveEquation (hk : 2 ≤ k) (hu : (linearWaveEquation g X a h k).IsSolution u) {V : Opens M} {v : V → ℝ}
    (hv : v ∈ (linearWaveEquation g X a (fun _ ↦ 0) k).Sol V) : (fun z : V ↦ u z + v z) ∈ (linearWaveEquation g X a h k).Sol V := by
  intro p hp
  have h1 : LinearWaveAt g X a h k (fun z ↦ u z + zeroExt V v z) p := by
    have := (localEquation_isSolution_iff.1 hu p).add hk (hv p hp)
    simpa only [add_zero] using this
  refine LinearWaveAt.congr g X a h k _ _ p ?_ h1
  filter_upwards [V.isOpen.mem_nhds hp] with z hz
  rw [zeroExt_of_mem hz, zeroExt_of_mem hz]

/-- **The negative criterion, past**: a covector `σ` positive on `C(p)`, and a solution of the homogeneous equation which starts on a hypersurface of conormal `σ`. -/
theorem not_determinedByPast_of_hasSolutionAcross (hk : 2 ≤ k) {σ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ} (hσ : ∀ w ∈ coneAt P.causal.carrier p, 0 < σ w)
    (hs : HasSolutionAcross g X a k p σ) (hu : (linearWaveEquation g X a h k).IsSolution u) :
    ¬ P.causality.DeterminedByPast (linearWaveEquation g X a h k) u := by
  obtain ⟨V, φ, v, hp, hv, hφ, hφp, hd, h0, hne⟩ := hs
  refine Causal.not_determinedByPast_of_eq_of_lt hp (add_mem_linearWaveEquation hk hu hv) hφ hφp (fun w hw ↦ (hσ w hw).trans_eq (hd w).symm)
    (fun z hz ↦ by simp only [h0 z hz, add_zero]) fun H ↦ hne ?_
  filter_upwards [H] with z hz hzV
  simpa using hz hzV

/-- **The negative criterion, future**: here `σ < 0` on `C(p)`. -/
theorem not_determinedByFuture_of_hasSolutionAcross (hk : 2 ≤ k) {σ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ} (hσ : ∀ w ∈ coneAt P.causal.carrier p, σ w < 0)
    (hs : HasSolutionAcross g X a k p σ) (hu : (linearWaveEquation g X a h k).IsSolution u) :
    ¬ P.causality.DeterminedByFuture (linearWaveEquation g X a h k) u := by
  obtain ⟨V, φ, v, hp, hv, hφ, hφp, hd, h0, hne⟩ := hs
  refine Causal.not_determinedByFuture_of_eq_of_gt (φ := fun z ↦ -φ z) hp (add_mem_linearWaveEquation hk hu hv) hφ.neg hφp.neg (fun w hw ↦ ?_)
    (fun z hz ↦ by simp only [h0 z (neg_lt_neg_iff.1 hz), add_zero]) fun H ↦ hne ?_
  · rw [Causal.dAt_neg (hφp.mdifferentiableAt one_ne_zero), hd w]
    exact neg_pos.2 (hσ w hw)
  · filter_upwards [H] with z hz hzV
    simpa using hz hzV

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M] in
/-- A fibre of a closed cone field is closed, with `0`. -/
theorem isClosed_fibre_union_zero (C : Causal.ClosedConeField E M) (p : M) : IsClosed (coneAt C.carrier p ∪ {0}) := by
  have hc : Continuous fun v : TangentSpace 𝓘(ℝ, E) p ↦ (⟨p, v⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    FiberBundle.continuous_totalSpaceMk E (TangentSpace 𝓘(ℝ, E)) p
  exact C.isClosed.preimage hc

/-- **At one point.** Let `θ` be a covector at `p` positive on `C(p)` and on the future causal vectors, and let `C(p)` not contain all of these. If the homogeneous equation has
solutions which start on hypersurfaces of null conormal at `p`, no solution is determined by the past for the causality of `C`. -/
theorem futureCausal_subset_of_determinedByPast (hk : 2 ≤ k) {θ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ} (hθC : ∀ w ∈ coneAt P.causal.carrier p, 0 < θ w)
    (hθ : ∀ z, τ.IsFutureCausal z → 0 < θ z) (hdim : 1 < finrank ℝ E ∨ (coneAt P.causal.carrier p).Nonempty)
    (hs : ∀ n : TangentSpace 𝓘(ℝ, E) p, τ.IsPastNull n → HasSolutionAcross g X a k p (g.val p n))
    (hu : (linearWaveEquation g X a h k).IsSolution u) (hd : P.causality.DeterminedByPast (linearWaveEquation g X a h k) u) :
    {z : TangentSpace 𝓘(ℝ, E) p | τ.IsFutureCausal z} ⊆ coneAt P.causal.carrier p := by
  by_contra hsub
  obtain ⟨n, hn, hpos⟩ := TimeOrientation.exists_isPastNull_pos (P.causal.isCone p) (isClosed_fibre_union_zero P.causal p) hθC hθ hdim hsub
  exact not_determinedByPast_of_hasSolutionAcross hk hpos (hs n hn) hu hd

/-- **The same with « determined by the future »**: there the conormals are `-g(n, ·)`, the solutions are `0` in the future. -/
theorem futureCausal_subset_of_determinedByFuture (hk : 2 ≤ k) {θ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ} (hθC : ∀ w ∈ coneAt P.causal.carrier p, 0 < θ w)
    (hθ : ∀ z, τ.IsFutureCausal z → 0 < θ z) (hdim : 1 < finrank ℝ E ∨ (coneAt P.causal.carrier p).Nonempty)
    (hs : ∀ n : TangentSpace 𝓘(ℝ, E) p, τ.IsPastNull n → HasSolutionAcross g X a k p (-(g.val p n)))
    (hu : (linearWaveEquation g X a h k).IsSolution u) (hd : P.causality.DeterminedByFuture (linearWaveEquation g X a h k) u) :
    {z : TangentSpace 𝓘(ℝ, E) p | τ.IsFutureCausal z} ⊆ coneAt P.causal.carrier p := by
  by_contra hsub
  obtain ⟨n, hn, hpos⟩ := TimeOrientation.exists_isPastNull_pos (P.causal.isCone p) (isClosed_fibre_union_zero P.causal p) hθC hθ hdim hsub
  exact not_determinedByFuture_of_hasSolutionAcross hk (fun w hw ↦ neg_lt_zero.2 (hpos w hw)) (hs n hn) hu hd

/-- **A dominating cone field along which time increases contains the light cones, if the null solutions exist** (R4, conditional on `TimeOrientation.HasNullSolutions`).
« Time increases »: at each point a covector is positive on `C(p)` and on the future causal vectors of `g`. It is enough that one solution be determined by the past. -/
theorem futureCausal_subset_of_dominates_of_hasNullSolutions (hdim : 1 < finrank ℝ E) (hk : 2 ≤ k) (hN : τ.HasNullSolutions X a k)
    (hθ : ∀ p, ∃ θ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ, (∀ w ∈ coneAt P.causal.carrier p, 0 < θ w) ∧ ∀ z, τ.IsFutureCausal z → 0 < θ z)
    (hu : (linearWaveEquation g X a h k).IsSolution u) (hd : P.causality.Dominates (linearWaveEquation g X a h k) u) :
    τ.conePair.causal.carrier ⊆ P.causal.carrier := by
  rintro ⟨p, z⟩ hz
  obtain ⟨θ, h1, h2⟩ := hθ p
  exact futureCausal_subset_of_determinedByPast hk h1 h2 (Or.inl hdim) (hN p) hu hd.1 hz

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [IsManifold 𝓘(ℝ, E) 2 M] in
/-- **The converse, unconditional**: a cone field which contains the light cones dominates, `g` of class `C¹`, `X` and `a` continuous. -/
theorem dominates_of_futureCausal_subset (hg : g.IsCkMetric 1) (hk : 2 ≤ k) (hX : Continuous fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (ha : Continuous a) (hsub : τ.conePair.causal.carrier ⊆ P.causal.carrier) : P.causality.DominatesEquation (linearWaveEquation g X a h k) :=
  (coneCausality_dominates_linearWaveEquation hg τ hk hX ha).of_faster fun _ _ _ hxy ↦
    ConeLe.mono hxy (union_subset_union_left _ hsub) Subset.rfl

omit [IsManifold 𝓘(ℝ, E) 2 M] in
/-- **Which cone fields dominate, if the null solutions exist** (conditional on `TimeOrientation.HasNullSolutions`): let time increase along the closed cone field. Its causality
dominates `□_g u + X(u) + a u = h` at a solution `u` if and only if the cones contain the light cones. -/
theorem dominates_linearWaveEquation_iff_of_hasNullSolutions (hdim : 1 < finrank ℝ E) (hg : g.IsCkMetric 1) (hk : 2 ≤ k)
    (hX : Continuous fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) (ha : Continuous a) (hN : τ.HasNullSolutions X a k)
    (hθ : ∀ p, ∃ θ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ, (∀ w ∈ coneAt P.causal.carrier p, 0 < θ w) ∧ ∀ z, τ.IsFutureCausal z → 0 < θ z)
    (hu : (linearWaveEquation g X a h k).IsSolution u) :
    P.causality.Dominates (linearWaveEquation g X a h k) u ↔ τ.conePair.causal.carrier ⊆ P.causal.carrier :=
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (by norm_cast)
  ⟨futureCausal_subset_of_dominates_of_hasNullSolutions hdim hk hN hθ hu, fun hsub ↦ dominates_of_futureCausal_subset hg hk hX ha hsub u hu⟩

omit [IsManifold 𝓘(ℝ, E) 2 M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **With a time function**: `dt > 0` on the future causal vectors (`TimeOrientation.IsTemporal`) and `t` increases along the cones. -/
theorem _root_.Lorentz.TimeOrientation.IsTemporal.exists_covector {t : M → ℝ} (ht : τ.IsTemporal t) (hinc : ∀ p, IncAt P.causal t p) (p : M) :
    ∃ θ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ, (∀ w ∈ coneAt P.causal.carrier p, 0 < θ w) ∧ ∀ z, τ.IsFutureCausal z → 0 < θ z :=
  ⟨mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) t p, hinc p, ht.pos p⟩

end Main

end Lorentz
