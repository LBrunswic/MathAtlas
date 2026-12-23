import Lorentz.GaussLemma.Manifold

/-!
# The radial function of a normal neighbourhood

* `Metric.IsExpDiffeo g x Φ`: `Φ` is the restriction of `exp_x` to an open set of vectors where it is a
  diffeomorphism. `Metric.IsNormalNbhd g x Φ`: this open set moreover contains `0` and is star-shaped, so
  that `Φ.target` is a normal neighbourhood of `x`. `Metric.exists_isNormalNbhd`: they exist, as small as
  wanted; `Metric.isNormalNbhd_of_starConvex`: a constructor.
* `Metric.radialSq g x Φ`, the function `q ↦ g_x(v, v)`, and `Metric.radial g x Φ`, the field
  `P(q) = d(exp_x)_v v`, for `v = exp_x⁻¹ q`.
* `Metric.IsExpDiffeo.hasMFDerivAt_radialSq`: **the gradient of `radialSq` is `2 P`**: its derivative at `q`
  is `u ↦ 2 g_q(P(q), u)`.
* `Metric.IsExpDiffeo.radial_eq_velocityOn`: `P(q)` is the velocity at `q` of the geodesic from `x` to `q`.
  `IsExpDiffeo.isTimelike_radial_iff`, `IsExpDiffeo.isCausalVector_radial_iff`,
  `IsExpDiffeo.isFutureTimelike_radial_iff`, `IsExpDiffeo.isFutureCausal_radial_iff`: its causal character is
  that of `exp_x⁻¹ q`.
* `Metric.contMDiffOn_radialSq`: `radialSq` is as regular as `exp_x⁻¹`.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| a C² metric on a C³ manifold, `M` Hausdorff | ✓ carried |
| `exp_x` a diffeomorphism from a neighbourhood of `0` | ⚠ weakened for the gradient: from any open set of vectors, the inverse being differentiable |

## SCOPE (disclosed)

* No gradient operator is used or defined: the statement is on the derivative.
* `radialSq` and `radial` are junk values outside `Φ.target`.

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

namespace Metric

variable {g : Metric E M} {x : M} {Φ : OpenPartialHomeomorph E M}

/-- `Φ` is the restriction of `exp_x` to an open set of vectors where it is a diffeomorphism onto an
open set. Nothing is asked of the shape of the set of vectors. -/
structure IsExpDiffeo (g : Metric E M) (x : M) (Φ : OpenPartialHomeomorph E M) : Prop where
  subset : Φ.source ⊆ g.expDomainAt x
  eqOn : EqOn Φ (g.expAt x) Φ.source
  mdifferentiableAt_symm : ∀ q ∈ Φ.target, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm q

/-- `Φ.target` is a **normal neighbourhood** of `x`: `Φ` is the restriction of `exp_x` to an open set of
vectors, star-shaped about `0`, where it is a diffeomorphism onto an open set. -/
structure IsNormalNbhd (g : Metric E M) (x : M) (Φ : OpenPartialHomeomorph E M) : Prop
    extends IsExpDiffeo g x Φ where
  zero_mem : (0 : E) ∈ Φ.source
  smul_mem : ∀ v ∈ Φ.source, ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ Φ.source

/-- A constructor of `IsNormalNbhd`, from the form in which the convex neighbourhoods give it. -/
theorem isNormalNbhd_of_starConvex {n : ℕ∞ω} (hn : n ≠ 0) (h0 : (0 : E) ∈ Φ.source)
    (hs : StarConvex ℝ 0 Φ.source) (heq : EqOn (g.expAt x) Φ Φ.source)
    (hD : Φ.source ⊆ g.expDomainAt x) (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n Φ.symm Φ.target) :
    g.IsNormalNbhd x Φ where
  subset := hD
  eqOn := heq.symm
  mdifferentiableAt_symm _ hq := (hc.contMDiffAt (Φ.open_target.mem_nhds hq)).mdifferentiableAt hn
  zero_mem := h0
  smul_mem _ hv _ ht := hs.smul_mem hv ht.1 ht.2

/-- The **radial function** `q ↦ g_x(exp_x⁻¹ q, exp_x⁻¹ q)`. -/
def radialSq (g : Metric E M) (x : M) (Φ : OpenPartialHomeomorph E M) (q : M) : ℝ :=
  g.form x (Φ.symm q) (Φ.symm q)

/-- The **radial field** `P(q) = d(exp_x)_v v`, `v = exp_x⁻¹ q`: the velocity at the time `1` of the
geodesic from `x` to `q` (`IsExpDiffeo.radial_eq_velocityOn`). -/
def radial (g : Metric E M) (x : M) (Φ : OpenPartialHomeomorph E M) (q : M) : TangentSpace 𝓘(ℝ, E) q :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) (Φ.symm q) (Φ.symm q) : E)

section Diffeo

variable [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] {q : M}

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] in
theorem IsExpDiffeo.mem (h : g.IsExpDiffeo x Φ) (hq : q ∈ Φ.target) :
    Φ.symm q ∈ g.expDomainAt x := h.subset (Φ.map_target hq)

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] in
theorem IsExpDiffeo.expAt_symm (h : g.IsExpDiffeo x Φ) (hq : q ∈ Φ.target) :
    g.expAt x (Φ.symm q) = q := by
  rw [← h.eqOn (Φ.map_target hq), Φ.right_inv hq]

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] in
/-- The radial vector as an element of the tangent bundle. -/
theorem IsExpDiffeo.radial_eq (h : g.IsExpDiffeo x Φ) (hq : q ∈ Φ.target) :
    (⟨q, g.radial x Φ q⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨g.expAt x (Φ.symm q),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) (Φ.symm q) (Φ.symm q)⟩ := by
  have key : ∀ (y : M) (w : E), y = q → (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨y, w⟩ := by
    rintro y w rfl; rfl
  exact key _ _ (h.expAt_symm hq)

/-- The radial vector at `q` is the velocity at the time `1` of `t ↦ exp_x (t v)`, `v = exp_x⁻¹ q`. -/
theorem IsExpDiffeo.radial_eq_velocityOn (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    (hq : q ∈ Φ.target) :
    (⟨q, g.radial x Φ q⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨g.expAt x ((1 : ℝ) • Φ.symm q),
      velocityOn (fun s : ℝ ↦ g.expAt x (s • Φ.symm q)) (Icc 0 1) 1⟩ :=
  (h.radial_eq hq).trans (Lorentz.Metric.radial_eq_velocityOn hg (h.mem hq))

/-- `d(exp_x) ∘ d(exp_x⁻¹) = 1`. -/
theorem IsExpDiffeo.mfderiv_comp_symm (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    (hq : q ∈ Φ.target) (u : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) (Φ.symm q)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm q u) : E) = u := by
  have h1 := HasMFDerivAt.comp q (hasMFDerivAt_expAt hg (h.mem hq))
    (h.mdifferentiableAt_symm q hq).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x ∘ Φ.symm) q (.id ℝ E) :=
    (hasMFDerivAt_id q).congr_of_eventuallyEq
      (eventually_of_mem (Φ.open_target.mem_nhds hq) fun r hr ↦ h.expAt_symm hr)
  exact congrArg (fun L : E →L[ℝ] E ↦ L u) (hasMFDerivAt_unique h1 h2)

/-- **The gradient of the radial function is twice the radial field**: at every point `q` of the
image, `d(radialSq)_q(u) = 2 g_q(P(q), u)`. -/
theorem IsExpDiffeo.hasMFDerivAt_radialSq (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    (hq : q ∈ Φ.target) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (g.radialSq x Φ) q
      ((2 : ℝ) • g.val q (g.radial x Φ q) : TangentSpace 𝓘(ℝ, E) q →L[ℝ] ℝ) := by
  set v := Φ.symm q with hv
  have h1 : HasFDerivAt (fun w : E ↦ g.form x w w) (g.form x v + (g.form x).flip v) v := by
    have h2 := (g.form x).hasFDerivAt (x := v) |>.clm_apply (hasFDerivAt_id v)
    refine h2.congr_fderiv ?_
    ext w
    simp
  have h2 := HasMFDerivAt.comp q h1.hasMFDerivAt (h.mdifferentiableAt_symm q hq).hasMFDerivAt
  refine h2.congr_mfderiv ?_
  ext u
  have h3 := gauss_lemma hg (h.mem hq) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm q u)
  have h4 : g.form (g.expAt x v) = g.form q := by rw [h.expAt_symm hq]
  have h5 : g.form x v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm q u) = g.form q (g.radial x Φ q) u := by
    refine h3.symm.trans ?_
    change g.form (g.expAt x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v : E)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm q u) : E) = _
    rw [h4, h.mfderiv_comp_symm hg hq]
    rfl
  change g.form x v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm q u) +
    g.form x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm q u) v = 2 * g.form q (g.radial x Φ q) u
  have h6 : g.form x (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm q u) v =
      g.form x v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm q u) := g.symm x _ _
  rw [h6, h5]
  ring

/-- `d(radialSq)_q(u) = 2 g_q(P(q), u)`. -/
theorem IsExpDiffeo.mfderiv_radialSq (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    (hq : q ∈ Φ.target) (u : TangentSpace 𝓘(ℝ, E) q) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (g.radialSq x Φ) q u : ℝ) = 2 * g.val q (g.radial x Φ q) u := by
  rw [(h.hasMFDerivAt_radialSq hg hq).mfderiv]
  rfl

/-- `g_q(P(q), P(q)) = g_x(v, v)`, `v = exp_x⁻¹ q`. -/
theorem IsExpDiffeo.val_radial (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2) (hq : q ∈ Φ.target) :
    g.val q (g.radial x Φ q) (g.radial x Φ q) = g.radialSq x Φ q := by
  have key : ∀ p p' : TangentBundle 𝓘(ℝ, E) M, p = p' → g.val p.1 p.2 p.2 = g.val p'.1 p'.2 p'.2 := by
    rintro p _ rfl; rfl
  exact (key _ _ (h.radial_eq hq)).trans (val_mfderiv_expAt_self hg (h.mem hq))

variable {τ : TimeOrientation g}

/-- **The radial field is timelike at `q` exactly when `exp_x⁻¹ q` is.** -/
theorem IsExpDiffeo.isTimelike_radial_iff (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    (hq : q ∈ Φ.target) : g.IsTimelike (g.radial x Φ q) ↔ g.IsTimelike (x := x) (Φ.symm q) := by
  rw [IsTimelike, h.val_radial hg hq]
  rfl

/-- **The radial field is causal at `q` exactly when `exp_x⁻¹ q` is.** -/
theorem IsExpDiffeo.isCausalVector_radial_iff (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    (hq : q ∈ Φ.target) :
    g.IsCausalVector (g.radial x Φ q) ↔ g.IsCausalVector (x := x) (Φ.symm q) := by
  have key : ∀ p p' : TangentBundle 𝓘(ℝ, E) M, p = p' →
      (g.IsCausalVector p.2 ↔ g.IsCausalVector p'.2) := by rintro p _ rfl; rfl
  exact (key _ _ (h.radial_eq hq)).trans (Lorentz.Metric.isCausalVector_radial_iff hg (h.mem hq))

/-- **It is timelike and future-directed exactly when `exp_x⁻¹ q` is.** -/
theorem IsExpDiffeo.isFutureTimelike_radial_iff (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    (hq : q ∈ Φ.target) :
    τ.IsFutureTimelike (g.radial x Φ q) ↔ τ.IsFutureTimelike (x := x) (Φ.symm q) :=
  (isFutureTimelike_congr (h.radial_eq hq)).trans
    (Lorentz.Metric.isFutureTimelike_radial_iff hg (h.mem hq))

/-- **It is causal and future-directed exactly when `exp_x⁻¹ q` is.** -/
theorem IsExpDiffeo.isFutureCausal_radial_iff (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    (hq : q ∈ Φ.target) :
    τ.IsFutureCausal (g.radial x Φ q) ↔ τ.IsFutureCausal (x := x) (Φ.symm q) :=
  (isFutureCausal_congr (h.radial_eq hq)).trans
    (Lorentz.Metric.isFutureCausal_radial_iff hg (h.mem hq))

end Diffeo

/-- The radial function is as regular as the inverse of `exp_x`. -/
theorem contMDiffOn_radialSq {n : ℕ∞ω} {s : Set M} (h : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n Φ.symm s) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n (g.radialSq x Φ) s := by
  have h1 : ContDiff ℝ n fun w : E ↦ g.form x w w := (g.form x).contDiff.clm_apply contDiff_id
  exact h1.contMDiff.comp_contMDiffOn h

/-! ### Existence -/

/-- **Normal neighbourhoods exist**, in every neighbourhood of `x`: the image by `exp_x` of a ball of
`T_x M`, with an inverse of class C^m for a C^n metric on a C^{n+1} manifold, `m + 1 ≤ n`. -/
theorem exists_isNormalNbhd [g.IsStrong] [T2Space M] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω}
    (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n) (x : M)
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ Φ : OpenPartialHomeomorph E M, g.IsNormalNbhd x Φ ∧ x ∈ Φ.target ∧ Φ.target ⊆ U ∧
      (∃ ρ > 0, Φ.source = _root_.Metric.ball 0 ρ) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m Φ.symm Φ.target := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  have hg2 := h.of_le h2
  obtain ⟨Θ, h4, h5⟩ := isLocalDiffeomorphAt_expAt hm hmn hk h x
  have hx : Θ.toOpenPartialHomeomorph 0 = x := (h5 h4).symm.trans (exp_zero hg2 x).2
  have hN : Θ.source ∩ Θ.toOpenPartialHomeomorph ⁻¹' U ∩ g.expDomainAt x ∈ 𝓝 (0 : E) := by
    refine inter_mem (inter_mem (Θ.open_source.mem_nhds h4) ?_)
      ((isOpen_expDomainAt hg2 x).mem_nhds (exp_zero hg2 x).1)
    exact (Θ.toOpenPartialHomeomorph.continuousAt h4).preimage_mem_nhds (by rwa [hx])
  obtain ⟨ρ, hρ, hball⟩ := _root_.Metric.mem_nhds_iff.1 hN
  set Φ := Θ.toOpenPartialHomeomorph.restrOpen (_root_.Metric.ball 0 ρ) _root_.Metric.isOpen_ball
    with hΦ
  have hs : Φ.source = _root_.Metric.ball 0 ρ := inter_eq_right.2 fun v hv ↦ (hball hv).1.1
  have ht : Φ.target ⊆ Θ.target := fun q hq ↦ hq.1
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m Φ.symm Φ.target := Θ.contMDiffOn_invFun.mono ht
  have h0 : (0 : E) ∈ Φ.source := by rw [hs]; exact _root_.Metric.mem_ball_self hρ
  refine ⟨Φ, ⟨⟨fun v hv ↦ (hball (hs ▸ hv)).2, fun v hv ↦ (h5 (hball (hs ▸ hv)).1.1).symm,
    fun q hq ↦ (hc.contMDiffAt (Φ.open_target.mem_nhds hq)).mdifferentiableAt
      (by exact_mod_cast hm)⟩, h0, fun v hv t ht ↦ ?_⟩, ?_, fun q hq ↦ ?_, ⟨ρ, hρ, hs⟩, hc⟩
  · rw [hs, mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  · exact hx ▸ Φ.map_source h0
  · have h6 := (hball (hs ▸ Φ.map_target hq)).1.2
    have h7 : Θ.toOpenPartialHomeomorph (Φ.symm q) = q := Φ.right_inv hq
    rwa [mem_preimage, h7] at h6

end Metric

end Lorentz
