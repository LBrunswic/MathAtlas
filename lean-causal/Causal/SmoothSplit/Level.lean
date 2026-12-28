import Causal.SmoothSplit.Flow

/-!
# The level of a function as a manifold, and the splitting along a field of unit speed

Target `T-loc-singular-smooth-splitting`. No label of ETT is certified. `M` is a manifold of class `C^∞` with model `ℝ × F`, `T : M → ℝ`; near each point of the level `Σ = T⁻¹(s)` there is a chart whose first coordinate
is `T - s` (`HasSlices`; `exists_chart_fst_eq` gives them). mathlib has no embedded submanifold at the pin; the construction is that of `GX.SplittingSmooth.levelStructure` in `lean-gx` (`F = ℂ` there), which depends on this package.

* `levelStructure`: the charts of `Σ` are the second coordinates of these charts. `isManifold_level`: `Σ` is a manifold of class `C^∞`. `contMDiff_val`: the inclusion is `C^∞`; **`contMDiffAt_of_val`**: a continuous map to
  `Σ` is `C^∞` if it is so as a map to `M`. So the structure of `Σ` is the induced one: its `C^∞` maps are those of `M`.
* **`exists_diffeomorph`**: `T` of class `C^∞`, `w` a field of class `C^∞` with global integral curves `t ↦ Φ t x` and `dT(w) = 1`. Then `ψ (x, t) = Φ t x` is a diffeomorphism `Σ × ℝ → M`, and `T (ψ (x, t)) = s + t`. Its inverse is
  `y ↦ (Φ (s - T y) y, T y - s)`.

## SCOPE (disclosed)

* The level has the topology of a subset of `M`. The inclusion is `z ↦ (0, z)` in the charts, so an immersion; `Manifold.IsSmoothEmbedding` is not stated here (it is in `GX.SplittingSmooth`).
* lean-lorentz has regular levels too (`Lorentz.Hypersurface.LevelSet`), for a finite-dimensional model given with its dimension. Both packages are downstream.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

namespace SmoothSplit

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {M : Type v} [TopologicalSpace M] [ChartedSpace (ℝ × F) M] {T : M → ℝ} {s : ℝ}

/-- `h` is a chart of class `C^∞` whose first coordinate is `T - s`. -/
def IsSlice (T : M → ℝ) (s : ℝ) (h : OpenPartialHomeomorph M (ℝ × F)) : Prop :=
  h ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × F) ∞ M ∧ ∀ y ∈ h.source, (h y).1 = T y - s

variable (F) in
/-- Near each point of the level there is a chart whose first coordinate is `T - s`. -/
def HasSlices (T : M → ℝ) (s : ℝ) : Prop := ∀ x ∈ T ⁻¹' {s}, ∃ h : OpenPartialHomeomorph M (ℝ × F), IsSlice T s h ∧ x ∈ h.source

omit [NormedSpace ℝ F] [ChartedSpace (ℝ × F) M] in
theorem symm_mem_level {h : OpenPartialHomeomorph M (ℝ × F)} (hh : ∀ y ∈ h.source, (h y).1 = T y - s) {z : F} (hz : ((0, z) : ℝ × F) ∈ h.target) :
    h.symm (0, z) ∈ T ⁻¹' {s} := by
  have := hh _ (h.map_target hz)
  rw [h.right_inv hz] at this
  exact sub_eq_zero.1 this.symm

omit [NormedSpace ℝ F] [ChartedSpace (ℝ × F) M] in
theorem eq_zero_snd {h : OpenPartialHomeomorph M (ℝ × F)} (hh : ∀ y ∈ h.source, (h y).1 = T y - s) {x : M} (hx : x ∈ T ⁻¹' {s}) (hxs : x ∈ h.source) :
    h x = (0, (h x).2) := Prod.ext ((hh _ hxs).trans (sub_eq_zero.2 hx)) rfl

/-- **The chart of the level** given by a chart `h = (T - s, z)` of `M`: it is `z`, with inverse `z ↦ h⁻¹(0, z)`. The point `x₀` is only the value of the inverse outside the target. -/
def levelChart (h : OpenPartialHomeomorph M (ℝ × F)) (hh : ∀ y ∈ h.source, (h y).1 = T y - s) (x₀ : (T ⁻¹' {s} : Set M)) :
    OpenPartialHomeomorph (T ⁻¹' {s} : Set M) F := by
  classical
  exact
  { toFun := fun x ↦ (h x).2
    invFun := fun z ↦ if hz : ((0, z) : ℝ × F) ∈ h.target then ⟨h.symm (0, z), symm_mem_level hh hz⟩ else x₀
    source := Subtype.val ⁻¹' h.source
    target := (fun z : F ↦ ((0, z) : ℝ × F)) ⁻¹' h.target
    map_source' := fun x hx ↦ by
      change ((0, (h x).2) : ℝ × F) ∈ h.target
      rw [← eq_zero_snd hh x.2 hx]; exact h.map_source hx
    map_target' := fun z hz ↦ by
      rw [dif_pos (show ((0, z) : ℝ × F) ∈ h.target from hz)]; exact h.map_target hz
    left_inv' := fun x hx ↦ by
      have h1 : ((0, (h x).2) : ℝ × F) ∈ h.target := by rw [← eq_zero_snd hh x.2 hx]; exact h.map_source hx
      rw [dif_pos h1]
      exact Subtype.ext (by change h.symm (0, (h x).2) = x; rw [← eq_zero_snd hh x.2 hx]; exact h.left_inv hx)
    right_inv' := fun z hz ↦ by
      rw [dif_pos (show ((0, z) : ℝ × F) ∈ h.target from hz)]
      change (h (h.symm (0, z))).2 = z
      rw [h.right_inv hz]
    open_source := h.open_source.preimage continuous_subtype_val
    open_target := h.open_target.preimage (by fun_prop)
    continuousOn_toFun := continuous_snd.comp_continuousOn (h.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx ↦ hx)
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_restrict]
      refine continuous_induced_rng.2 ?_
      have h1 : ContinuousOn (fun z : F ↦ h.symm (0, z)) ((fun z : F ↦ ((0, z) : ℝ × F)) ⁻¹' h.target) :=
        h.continuousOn_symm.comp (by fun_prop) fun _ hz ↦ hz
      refine (continuousOn_iff_continuous_restrict.1 h1).congr fun z ↦ ?_
      change h.symm (0, (z : F)) = _
      simp only [Function.comp_apply, restrict_apply]
      rw [dif_pos (show ((0, (z : F)) : ℝ × F) ∈ h.target from z.2)] }

section Chart

variable {h : OpenPartialHomeomorph M (ℝ × F)} {hh : ∀ y ∈ h.source, (h y).1 = T y - s} {x₀ : (T ⁻¹' {s} : Set M)}

omit [NormedSpace ℝ F] [ChartedSpace (ℝ × F) M] in
theorem levelChart_symm {z : F} (hz : z ∈ (levelChart h hh x₀).target) : ((levelChart h hh x₀).symm z : M) = h.symm (0, z) :=
  congrArg Subtype.val (dif_pos (show ((0, z) : ℝ × F) ∈ h.target from hz))

end Chart

/-- **The level as a manifold**: the charts are the second coordinates of all the charts `(T - s, z)` of the maximal atlas of `M`. -/
@[reducible] def levelStructure (hT : HasSlices F T s) : ChartedSpace F (T ⁻¹' {s} : Set M) where
  atlas := {e | ∃ (h : OpenPartialHomeomorph M (ℝ × F)) (hh : IsSlice T s h) (x₀ : _), e = levelChart h hh.2 x₀}
  chartAt x := levelChart (hT x x.2).choose (hT x x.2).choose_spec.1.2 x
  mem_chart_source x := (hT x x.2).choose_spec.2
  chart_mem_atlas x := ⟨_, (hT x x.2).choose_spec.1, x, rfl⟩

variable (hT : HasSlices F T s)

/-- **The level is a manifold of class `C^∞`.** -/
theorem isManifold_level : letI := levelStructure hT; IsManifold 𝓘(ℝ, F) ∞ (T ⁻¹' {s} : Set M) := by
  letI := levelStructure hT
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' ↦ ?_
  obtain ⟨h, hh, x₀, rfl⟩ := he
  obtain ⟨h', hh', x₀', rfl⟩ := he'
  rintro z ⟨hz, -⟩
  have hz : z ∈ ((levelChart h hh.2 x₀).symm.trans (levelChart h' hh'.2 x₀')).source := hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  have h1 : ((0, z) : ℝ × F) ∈ h.target := hz.1
  have h2 : h.symm (0, z) ∈ h'.source := by
    have : (((levelChart h hh.2 x₀).symm z : (T ⁻¹' {s} : Set M)) : M) ∈ h'.source := hz.2
    rwa [levelChart_symm hz.1] at this
  have h3 : ContDiffAt ℝ ∞ (fun q ↦ h' (h.symm q)) (0, z) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact ContMDiffAt.comp (g := h') _ (contMDiffAt_of_mem_maximalAtlas hh'.1 h2) (contMDiffAt_symm_of_mem_maximalAtlas hh.1 h1)
  have h4 : ContDiffAt ℝ ∞ (fun z : F ↦ (h' (h.symm (0, z))).2) z :=
    contDiffAt_snd.comp z (ContDiffAt.comp (g := fun q ↦ h' (h.symm q)) z h3 (contDiffAt_const.prodMk contDiffAt_id))
  refine (h4.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(levelChart h hh.2 x₀).open_target.mem_nhds hz.1] with w hw
  change (h' ((levelChart h hh.2 x₀).symm w)).2 = _
  rw [levelChart_symm hw]

/-- **The inclusion of the level is `C^∞`.** -/
theorem contMDiff_val : letI := levelStructure hT; ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) ∞ (Subtype.val : (T ⁻¹' {s} : Set M) → M) := by
  letI := levelStructure hT
  haveI := isManifold_level hT
  intro x
  obtain ⟨h, hh, hx⟩ := hT x x.2
  have he : levelChart h hh.2 x ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ (T ⁻¹' {s} : Set M) := IsManifold.subset_maximalAtlas ⟨h, hh, x, rfl⟩
  have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) ∞ (fun y : (T ⁻¹' {s} : Set M) ↦ ((0, levelChart h hh.2 x y) : ℝ × F)) x :=
    contMDiffAt_const.prodMk_space (contMDiffAt_of_mem_maximalAtlas he hx)
  have h2 : ((0, levelChart h hh.2 x x) : ℝ × F) ∈ h.target := (levelChart h hh.2 x).map_source hx
  refine (ContMDiffAt.comp (g := h.symm) x (contMDiffAt_symm_of_mem_maximalAtlas hh.1 h2) h1).congr_of_eventuallyEq ?_
  filter_upwards [(levelChart h hh.2 x).open_source.mem_nhds hx] with y hy
  change (y : M) = h.symm (0, (h y).2)
  rw [← eq_zero_snd hh.2 y.2 hy]; exact (h.left_inv hy).symm

/-- **A continuous map to the level is `C^∞` if it is so as a map to `M`.** -/
theorem contMDiffAt_of_val {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] {g : N → (T ⁻¹' {s} : Set M)} {y : N} (hg : ContMDiffAt J 𝓘(ℝ, ℝ × F) ∞ (fun z ↦ (g z : M)) y) :
    letI := levelStructure hT; ContMDiffAt J 𝓘(ℝ, F) ∞ g y := by
  letI := levelStructure hT
  haveI := isManifold_level hT
  obtain ⟨h, hh, hx⟩ := hT (g y) (g y).2
  have he : levelChart h hh.2 (g y) ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ (T ⁻¹' {s} : Set M) := IsManifold.subset_maximalAtlas ⟨h, hh, g y, rfl⟩
  have h1 : ContMDiffAt J 𝓘(ℝ, F) ∞ (fun z ↦ (h (g z)).2) y :=
    ContMDiffAt.comp (g := fun q : ℝ × F ↦ q.2) y contDiff_snd.contMDiff.contMDiffAt
      (ContMDiffAt.comp (g := h) y (contMDiffAt_of_mem_maximalAtlas hh.1 hx) hg)
  refine (ContMDiffAt.comp (g := (levelChart h hh.2 (g y)).symm) y
    (contMDiffAt_symm_of_mem_maximalAtlas he ((levelChart h hh.2 (g y)).map_source hx)) h1).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.eventually_mem (h.open_source.mem_nhds hx)] with z hz
  exact ((levelChart h hh.2 (g y)).left_inv (show g z ∈ (levelChart h hh.2 (g y)).source from hz)).symm

variable [IsManifold 𝓘(ℝ, ℝ × F) ∞ M] [CompleteSpace F] [T2Space M]

/-- **The splitting along a field of unit speed**: `ψ (x, t) = Φ t x` is a diffeomorphism `T⁻¹(s) × ℝ → M`, with `T (ψ (x, t)) = s + t`. -/
theorem exists_diffeomorph (hTs : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ) ∞ T) {w : (x : M) → TangentSpace 𝓘(ℝ, ℝ × F) x}
    (hw : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F).tangent ∞ (fun x ↦ (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, ℝ × F) M)))
    (hunit : ∀ x, dAt T (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, ℝ × F) M) = 1) {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) w) :
    letI := levelStructure hT
    ∃ ψ : Diffeomorph (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × F) ((T ⁻¹' {s} : Set M) × ℝ) M ∞,
      (∀ (x : (T ⁻¹' {s} : Set M)) (t : ℝ), ψ (x, t) = Φ t x) ∧ ∀ (x : (T ⁻¹' {s} : Set M)) (t : ℝ), T (ψ (x, t)) = s + t := by
  letI := levelStructure hT
  have hsm := contMDiff_uncurry_of_isMIntegralCurve hw h0 hΦ
  have hw1 : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F).tangent 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, ℝ × F) M)) := hw.of_le (by norm_cast)
  have hadd : ∀ a b x, Φ (a + b) x = Φ a (Φ b x) := fun a b x ↦
    congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hw1 (IsMIntegralCurve.comp_add (hΦ x) b) (hΦ (Φ b x))
      (by simp only [Function.comp_apply, zero_add, h0])) a
  -- `T` grows at unit speed
  have hTΦ : ∀ x t, T (Φ t x) = T x + t := fun x t ↦ by
    have h1 : ∀ r, HasDerivAt (fun r ↦ T (Φ r x) - r) 0 r := fun r ↦ by
      have h2 := hasDerivAt_comp_integralCurve (hΦ x) (fun y ↦ (hTs y).mdifferentiableAt (by simp)) r
      rw [hunit] at h2
      exact (h2.sub (hasDerivAt_id r)).congr_deriv (sub_self 1)
    have h3 := is_const_of_deriv_eq_zero (fun r ↦ (h1 r).differentiableAt) (fun r ↦ (h1 r).deriv) t 0
    simp only [h0, sub_zero] at h3
    linarith
  let p : M → (T ⁻¹' {s} : Set M) := fun y ↦ ⟨Φ (s - T y) y, by
    change T (Φ (s - T y) y) = s
    rw [hTΦ]; ring⟩
  have hp : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, F) ∞ p := fun y ↦ contMDiffAt_of_val hT
    ((hsm _).comp y (((contMDiffAt_const (c := s)).sub (hTs y)).prodMk contMDiffAt_id))
  refine ⟨
    { toFun := fun q ↦ Φ q.2 q.1
      invFun := fun y ↦ (p y, T y - s)
      left_inv := fun ⟨x, t⟩ ↦ ?_
      right_inv := fun y ↦ ?_
      contMDiff_toFun := hsm.comp (contMDiff_snd.prodMk ((contMDiff_val hT).comp contMDiff_fst))
      contMDiff_invFun := hp.prodMk (hTs.sub contMDiff_const) }, fun _ _ ↦ rfl, fun x t ↦ ?_⟩
  · have hx : T x = s := x.2
    refine Prod.ext (Subtype.ext ?_) ?_
    · change Φ (s - T (Φ t x)) (Φ t x) = x
      rw [← hadd, hTΦ, hx, show s - (s + t) + t = 0 by ring, h0]
    · change T (Φ t x) - s = t
      rw [hTΦ, hx]; ring
  · change Φ (T y - s) (Φ (s - T y) y) = y
    rw [← hadd, show T y - s + (s - T y) = 0 by ring, h0]
  · have hx : T x = s := x.2
    change T (Φ t x) = s + t
    rw [hTΦ, hx]

end SmoothSplit

end Causal
