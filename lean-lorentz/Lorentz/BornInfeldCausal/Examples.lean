import Lorentz.BornInfeldCausal.Theorems
import Lorentz.QuasilinearSlice.Region

/-!
# The causality of Born–Infeld solutions: instances for `c = 1` and `c = -1`

Programme target T-loc-born-infeld-causal (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/labeled/ghd_02_19.tex` (same line numbers as `legacy/orig`).

With `Φ₁ = Φ₂ = k arctan (sinh x)` (`Lorentz.BornInfeld.Examples`):

1. `k = 1/2`, the global solution: `instance_ers_lemma_3_39`, globally hyperbolic, `{x⁰ = 0}` a Cauchy surface for `c = 1` and `{ρ + σ = 0}` for `c = -1`.
2. Lemma 3.29: `instance_ers_lemma_3_29_lt` (`k = 1/2`, `c = -1`, both fields future-directed), `instance_ers_lemma_3_29_gt` (`k = 2`, `c = -1`, both
   past-directed), `instance_ers_lemma_3_29_sub` (`k = 1/2`, `c = 1`).
3. Lemma 3.31: `instance_ers_lemma_3_31_super`, `k = 1/2`, `c = -1`, `V = {ρ + σ > 0}`: globally hyperbolic with Cauchy surface `Ψ(ρ + σ = 2)`.
   `instance_ers_lemma_3_31`, `k = 1`, `c = 1`, `V` the quadrant, whose image `U` has a singular boundary point: globally hyperbolic with Cauchy
   surface `Ψ(ρ = σ)`. `instance_not_globallyHyperbolic`, `k = 1/2`, `c = 1`, `V = {ρ + σ > 0}` again: neither side is globally hyperbolic.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| all the hypotheses of the theorems applied | ✓ proved |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

/-- `Ψ` is a diffeomorphism of `ℝ²` for `k = 1/2`. -/
theorem gdProfile_half_isDiffeoOn : IsDiffeoOn (hodograph (gdProfile (1 / 2)) (gdProfile (1 / 2))) ⊤ ⊤ :=
  (isProfile_gdProfile (1 / 2) (1 / 2)).isDiffeoOn_top gdProfile_half_lt

theorem globalSolution_isHodographSolution : IsHodographSolution (gdProfile (1 / 2)) (gdProfile (1 / 2)) ⊤ globalSolution :=
  gdProfile_half_isDiffeoOn.isHodographSolution

/-- The spacetime of the global solution, `k = 1/2`. -/
def globalMetric {c : ℝ} (hc : c ≠ 0) : Metric (ℝ × ℝ) (inMink ⊤) :=
  (isProfile_gdProfile (1 / 2) (1 / 2)).solutionMetric gdProfile_half_isDiffeoOn globalSolution_isHodographSolution hc

/-- **Lemma 3.39 applied**: the global solution is globally hyperbolic, for `c = 1` with Cauchy surface `{x⁰ = 0}`, for `c = -1` with Cauchy surface
`{ρ + σ = 0}`. -/
theorem instance_ers_lemma_3_39 :
    (∃ τ : TimeOrientation (globalMetric one_ne_zero), τ.causality.GloballyHyperbolic ∧ τ.causality.IsCauchySurface {x | x.1.1 = 0}) ∧
    ∃ τ : TimeOrientation (globalMetric (neg_ne_zero.2 one_ne_zero)), τ.causality.GloballyHyperbolic ∧
      τ.causality.IsCauchySurface {x | ∃ p : ℝ × ℝ, hodographPt (gdProfile (1 / 2)) (gdProfile (1 / 2)) p = x ∧ p.1 + p.2 = 0} := by
  have h := isProfile_gdProfile (1 / 2) (1 / 2)
  constructor
  · obtain ⟨τ, -⟩ := h.exists_isStandard gdProfile_half_isDiffeoOn globalSolution_isHodographSolution one_ne_zero
    have h1 := h.ers_lemma_3_39 gdProfile_half_lt τ
    exact ⟨τ, h1.1, (h1.2.1 one_pos 0).1⟩
  · obtain ⟨τ, -⟩ := h.exists_isStandard gdProfile_half_isDiffeoOn globalSolution_isHodographSolution (neg_ne_zero.2 one_ne_zero)
    have h1 := h.ers_lemma_3_39 gdProfile_half_lt τ
    exact ⟨τ, h1.1, (h1.2.2 (by norm_num) 0).1⟩

/-- **Lemma 3.29 applied, `c = 1`**: on the global solution `∂/∂ρ` is past-directed, `∂/∂σ` future-directed, and the spacetime is stably causal. -/
theorem instance_ers_lemma_3_29_sub : ∃ τ : TimeOrientation (globalMetric one_ne_zero), (∀ x, 0 < (τ.field x : ℝ × ℝ).1) ∧
    (∀ p : (⊤ : Opens (ℝ × ℝ)),
      τ.reverse.IsFutureCausal (x := (isProfile_gdProfile _ _).hodographDiffeo gdProfile_half_isDiffeoOn p)
        (dRho (gdProfile (1 / 2)) (gdProfile (1 / 2)) p) ∧
      τ.IsFutureCausal (x := (isProfile_gdProfile _ _).hodographDiffeo gdProfile_half_isDiffeoOn p)
        (dSigma (gdProfile (1 / 2)) (gdProfile (1 / 2)) p)) ∧
    (globalMetric one_ne_zero).IsStablyCausal ∞ := by
  obtain ⟨τ, hτ, -⟩ := (isProfile_gdProfile (1 / 2) (1 / 2)).exists_isStandard gdProfile_half_isDiffeoOn globalSolution_isHodographSolution one_ne_zero
  have h1 := IsProfile.ers_lemma_3_29 isPreconnected_univ hτ
  exact ⟨τ, hτ.sub one_pos, h1.1 one_pos, h1.2.2.1⟩

/-- **Lemma 3.29 applied, `c = -1`, `Φ₁'²Φ₂'² < 1`**: on the global solution both fields are future-directed. -/
theorem instance_ers_lemma_3_29_lt : ∃ τ : TimeOrientation (globalMetric (neg_ne_zero.2 one_ne_zero)),
    (∀ x, τ.IsFutureTimelike (x := x) ((0, 1) : ℝ × ℝ)) ∧
    (∀ p : (⊤ : Opens (ℝ × ℝ)),
      τ.IsFutureCausal (x := (isProfile_gdProfile _ _).hodographDiffeo gdProfile_half_isDiffeoOn p)
        (dRho (gdProfile (1 / 2)) (gdProfile (1 / 2)) p) ∧
      τ.IsFutureCausal (x := (isProfile_gdProfile _ _).hodographDiffeo gdProfile_half_isDiffeoOn p)
        (dSigma (gdProfile (1 / 2)) (gdProfile (1 / 2)) p)) ∧
    (globalMetric (neg_ne_zero.2 one_ne_zero)).IsStablyCausal ∞ := by
  obtain ⟨τ, hτ, -⟩ := (isProfile_gdProfile (1 / 2) (1 / 2)).exists_isStandard gdProfile_half_isDiffeoOn globalSolution_isHodographSolution
    (neg_ne_zero.2 one_ne_zero)
  have h1 := IsProfile.ers_lemma_3_29 isPreconnected_univ hτ
  exact ⟨τ, hτ.super (by norm_num), fun p ↦ (h1.2.1 (by norm_num) p).1 (gdProfile_half_lt _ _), h1.2.2.1⟩

/-- **Lemma 3.29 applied, `c = -1`, `Φ₁'²Φ₂'² > 1`**: for `k = 2`, on a neighbourhood `V` of `(0, 0)`, both fields are past-directed. -/
theorem instance_ers_lemma_3_29_gt : ∃ (V U : Opens (ℝ × ℝ)) (hd : IsDiffeoOn (hodograph (gdProfile 2) (gdProfile 2)) V U)
    (τ : TimeOrientation ((isProfile_gdProfile 2 2).solutionMetric hd hd.isHodographSolution (neg_ne_zero.2 (one_ne_zero (α := ℝ))))),
    (V : Set (ℝ × ℝ)).Nonempty ∧ (∀ x, τ.IsFutureTimelike (x := x) ((0, 1) : ℝ × ℝ)) ∧
    ∀ p : V, τ.reverse.IsFutureCausal (x := (isProfile_gdProfile 2 2).hodographDiffeo hd p) (dRho (gdProfile 2) (gdProfile 2) p) ∧
      τ.reverse.IsFutureCausal (x := (isProfile_gdProfile 2 2).hodographDiffeo hd p) (dSigma (gdProfile 2) (gdProfile 2) p) := by
  obtain ⟨V, U, hV, hd, hgt⟩ := instance_ers_lemma_3_23_gt
  obtain ⟨τ, hτ, -⟩ := (isProfile_gdProfile 2 2).exists_isStandard hd hd.isHodographSolution (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
  have h1 := IsProfile.ers_lemma_3_29 hV.isPreconnected hτ
  exact ⟨V, U, hd, τ, hV.nonempty, hτ.super (by norm_num), fun p ↦ (h1.2.1 (by norm_num) p).2 (hgt p p.2)⟩

/-! ### Lemma 3.31 -/

theorem quadrant_isPreconnected : IsPreconnected (quadrant : Set (ℝ × ℝ)) :=
  ((convex_halfSpace_gt (f := Prod.fst) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ (0 : ℝ)).inter
    (convex_halfSpace_gt (f := Prod.snd) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ (0 : ℝ))).isPreconnected

/-- The quadrant with `dρ dσ` is the wedge `x > |t|` of the Minkowski plane: it is globally hyperbolic with Cauchy surface `ρ = σ`. -/
theorem flat_quadrant (σ : TimeOrientation (flatMetric (one_ne_zero (α := ℝ)) quadrant)) :
    σ.causality.GloballyHyperbolic ∧ σ.causality.IsCauchySurface (Subtype.val ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) := by
  have hconv : (minkowskiTime ℝ).causality.CausallyConvexIn (linPreimage nullCoord quadrant : Set (ℝ × ℝ)) ⊤ := by
    refine ⟨subset_univ _, fun p hp q hq z hz ↦ ?_⟩
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
    have h1 := abs_le.1 (minkowskiTime_le_iff.1 h1)
    have h2 := abs_le.1 (minkowskiTime_le_iff.1 h2)
    have hp' : 0 < p.2 - p.1 ∧ 0 < p.2 + p.1 := hp
    have hq' : 0 < q.2 - q.1 ∧ 0 < q.2 + q.1 := hq
    change 0 < z.2 - z.1 ∧ 0 < z.2 + z.1
    constructor <;> linarith [h1.1, h2.2, hp'.2, hq'.1]
  refine ⟨(flat_globallyHyperbolic_iff _ one_pos (mhat_nullCoord 1) quadrant_isPreconnected σ).2
    (.of_causallyConvexIn (minkowskiTime ℝ).causality_causallyArcConnected minkowskiTime_globallyHyperbolic hconv),
    (flat_isCauchySurface_iff _ one_pos (mhat_nullCoord 1) quadrant_isPreconnected σ _).2 ?_⟩
  have e : nullCoord ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {z : ℝ × ℝ | z.1 = 0} := by
    ext z
    simp only [mem_preimage, nullCoord_apply, mem_setOf_eq]
    constructor <;> intro H <;> linarith
  rw [e]
  refine Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn_of_related (B := ⊤) minkowskiTime_isCauchySurface hconv ?_
  rintro ⟨t, y⟩ (rfl : t = 0) x hx hr
  have hx' : 0 < x.2 - x.1 ∧ 0 < x.2 + x.1 := hx
  change 0 < y - 0 ∧ 0 < y + 0
  rcases hr with hr | hr <;> have h1 := abs_le.1 (minkowskiTime_le_iff.1 hr) <;> simp only at h1 <;>
    constructor <;> linarith [h1.1, h1.2, hx'.1, hx'.2]

/-- **Lemma 3.31 applied, `c = 1`**: `k = 1`, `V` the quadrant `ρ, σ > 0`. The solution on `U = Ψ(V)`, whose gradient is not bounded (Lemma 3.25,
`instance_ers_lemma_3_25`), is globally hyperbolic with Cauchy surface `Ψ(ρ = σ)`. -/
theorem instance_ers_lemma_3_31 : ∃ (U : Opens (ℝ × ℝ)) (hd : IsDiffeoOn (hodograph (gdProfile 1) (gdProfile 1)) quadrant U),
    ∀ τ : TimeOrientation ((isProfile_gdProfile 1 1).solutionMetric hd hd.isHodographSolution (one_ne_zero (α := ℝ))),
      τ.causality.GloballyHyperbolic ∧
        τ.causality.IsCauchySurface (Subtype.val ⁻¹' (hodographPt (gdProfile 1) (gdProfile 1) '' {p | p ∈ quadrant ∧ p.1 = p.2})) := by
  obtain ⟨U, hd, -⟩ := instance_ers_lemma_3_25
  refine ⟨U, hd, fun τ ↦ (IsProfile.ers_lemma_3_31 quadrant_isPreconnected τ (flatTime _ _) _).1.2 ?_⟩
  have h1 := flat_quadrant (flatTime one_ne_zero quadrant)
  refine ⟨h1.1, ?_⟩
  convert h1.2 using 1
  ext p
  refine ⟨fun ⟨q, hq, e⟩ ↦ ?_, fun hp ↦ ⟨p, ⟨p.2, hp⟩, rfl⟩⟩
  have : q = p := hd.injOn hq.1 p.2 (nullCoord.symm.injective e)
  change p.1.1 = p.1.2
  rw [← this]; exact hq.2

/-- The half-plane `ρ + σ > 0`. -/
def halfPlane : Opens (ℝ × ℝ) := ⟨{p | 0 < p.1 + p.2}, isOpen_lt continuous_const (continuous_fst.add continuous_snd)⟩

theorem halfPlane_isPreconnected : IsPreconnected (halfPlane : Set (ℝ × ℝ)) :=
  (convex_halfSpace_gt (f := fun p : ℝ × ℝ ↦ p.1 + p.2) ((LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear) (0 : ℝ)).isPreconnected

/-- `{x > 0}` is not globally hyperbolic in the Minkowski plane: a diamond has points tending to its boundary. -/
theorem not_globallyHyperbolicOn_halfPlane :
    ¬ (minkowskiTime ℝ).causality.GloballyHyperbolicOn (linPreimage nullCoord halfPlane) := by
  intro hG
  have hmem : ∀ z : ℝ × ℝ, z ∈ linPreimage nullCoord halfPlane ↔ 0 < z.2 := fun z ↦ by
    change 0 < z.2 - z.1 + (z.2 + z.1) ↔ _
    constructor <;> intro <;> linarith
  have hcl := (hG.2 (-2, 1) (2, 1)).isClosed
  have hseg : ∀ {a b : ℝ × ℝ}, 0 < a.2 → 0 < b.2 → ∀ t ∈ Icc (0 : ℝ) 1, a + t • (b - a) ∈ linPreimage nullCoord halfPlane := by
    intro a b ha hb t ht
    rw [hmem]
    change 0 < a.2 + t * (b.2 - a.2)
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; simpa using ha
    · nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.2 ht.2) ha.le]
  have hin : ∀ ε ∈ Ioo (0 : ℝ) 1, ((0, ε) : ℝ × ℝ) ∈
      (minkowskiTime ℝ).causality.diamond (linPreimage nullCoord halfPlane) (-2, 1) (2, 1) := fun ε hε ↦ by
    refine Causal.Causality.mem_diamond.2 ⟨minkowskiTime_le_of_norm_le ?_ (hseg one_pos hε.1), minkowskiTime_le_of_norm_le ?_ (hseg hε.1 one_pos)⟩
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> simp only <;> linarith [hε.1, hε.2]
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> simp only <;> linarith [hε.1, hε.2]
  have hlim : Tendsto (fun ε : ℝ ↦ ((0, ε) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (0, 0)) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ ((0, ε) : ℝ × ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 := hcl.mem_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using hin ε hε)
  have h1 := (hmem _).1 (Causal.Precausality.le_mem_right _ (Causal.Causality.mem_diamond.1 h0).1)
  exact lt_irrefl _ h1

/-- **Lemma 3.31, a solution that is not globally hyperbolic**, `c = 1`: the solution with `k = 1/2`, on the image of the half-plane `ρ + σ > 0`. -/
theorem instance_not_globallyHyperbolic : ∃ (U : Opens (ℝ × ℝ))
    (hd : IsDiffeoOn (hodograph (gdProfile (1 / 2)) (gdProfile (1 / 2))) halfPlane U),
    ∀ τ : TimeOrientation ((isProfile_gdProfile (1 / 2) (1 / 2)).solutionMetric hd hd.isHodographSolution (one_ne_zero (α := ℝ))),
      ¬ τ.causality.GloballyHyperbolic := by
  have h := isProfile_gdProfile (1 / 2) (1 / 2)
  obtain ⟨U, hd⟩ := h.isDiffeoOn_of_injOn (V := halfPlane) (h.bijective_hodograph gdProfile_half_lt).1.injOn fun p _ ↦ (gdProfile_half_lt _ _).ne
  refine ⟨U, hd, fun τ hG ↦ ?_⟩
  have h1 := (IsProfile.causal_properties_iff halfPlane_isPreconnected τ (flatTime _ _) univ).1.1 hG
  exact not_globallyHyperbolicOn_halfPlane
    ((flat_globallyHyperbolic_iff _ one_pos (mhat_nullCoord 1) halfPlane_isPreconnected _).1 h1)

/-- **Lemma 3.31 applied, `c = -1`**: the solution with `k = 1/2` on the image of the same half-plane `ρ + σ > 0` is globally hyperbolic for the superluminal
equation, with Cauchy surface `Ψ(ρ + σ = 2)`. For `c = 1` it is not, `instance_not_globallyHyperbolic`. -/
theorem instance_ers_lemma_3_31_super : ∃ (U : Opens (ℝ × ℝ))
    (hd : IsDiffeoOn (hodograph (gdProfile (1 / 2)) (gdProfile (1 / 2))) halfPlane U),
    ∀ τ : TimeOrientation ((isProfile_gdProfile (1 / 2) (1 / 2)).solutionMetric hd hd.isHodographSolution (neg_ne_zero.2 (one_ne_zero (α := ℝ)))),
      τ.causality.GloballyHyperbolic ∧ τ.causality.IsCauchySurface
        (Subtype.val ⁻¹' (hodographPt (gdProfile (1 / 2)) (gdProfile (1 / 2)) '' {p | p ∈ halfPlane ∧ p.1 + p.2 = 2})) := by
  have h := isProfile_gdProfile (1 / 2) (1 / 2)
  obtain ⟨U, hd⟩ := h.isDiffeoOn_of_injOn (V := halfPlane) (h.bijective_hodograph gdProfile_half_lt).1.injOn fun p _ ↦ (gdProfile_half_lt _ _).ne
  have hc : (-1 : ℝ) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hmem : ∀ z : ℝ × ℝ, z ∈ linPreimage nullCoordSwap halfPlane ↔ 0 < z.1 := fun z ↦ by
    change 0 < z.1 - z.2 + (z.1 + z.2) ↔ _
    constructor <;> intro <;> linarith
  have hconv : (minkowskiTime ℝ).causality.CausallyConvexIn (linPreimage nullCoordSwap halfPlane : Set (ℝ × ℝ)) ⊤ :=
    ⟨subset_univ _, fun p hp q _ z hz ↦ (hmem z).2 (by
      have h1 := (norm_nonneg _).trans (minkowskiTime_le_iff.1 (Causal.Causality.mem_diamond.1 hz).1)
      linarith [(hmem p).1 hp])⟩
  have hL : ∀ v w : ℝ × ℝ, mhat (-1) (nullCoordSwap v) (nullCoordSwap w) = 1 * minkowskiForm ℝ v w := fun v w ↦ by
    rw [mhat_nullCoordSwap, neg_neg]
  have hG : (flatTime hc halfPlane).causality.GloballyHyperbolic :=
    (flat_globallyHyperbolic_iff hc one_pos hL halfPlane_isPreconnected _).2
      (.of_causallyConvexIn (minkowskiTime ℝ).causality_causallyArcConnected minkowskiTime_globallyHyperbolic hconv)
  have hC : (flatTime hc halfPlane).causality.IsCauchySurface (Subtype.val ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 2}) := by
    refine (flat_isCauchySurface_iff hc one_pos hL halfPlane_isPreconnected _ _).2 ?_
    have e : nullCoordSwap ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 2} = {z : ℝ × ℝ | z.1 = 1} := by
      ext z
      simp only [mem_preimage, nullCoordSwap_apply, mem_setOf_eq]
      constructor <;> intro H <;> linarith
    rw [e]
    exact .of_causallyConvexIn (B := ⊤) (minkowskiTime_isCauchySurface_slice 1) hconv fun z hz ↦
      (hmem z).2 ((show z.1 = 1 from hz) ▸ one_pos)
  refine ⟨U, hd, fun τ ↦ (IsProfile.ers_lemma_3_31 halfPlane_isPreconnected τ (flatTime _ _) _).1.2 ⟨hG, ?_⟩⟩
  convert hC using 1
  ext p
  refine ⟨fun ⟨q, hq, e⟩ ↦ ?_, fun hp ↦ ⟨p, ⟨p.2, hp⟩, rfl⟩⟩
  have : q = p := hd.injOn hq.1 p.2 (nullCoord.symm.injective e)
  change p.1.1 + p.1.2 = 2
  rw [← this]; exact hq.2

end BornInfeld

end Quasilinear

end Lorentz
