import Lorentz.WavesSlowest.Plane
import Lorentz.WavesSlowest.Conformal
import Lorentz.GaussLemma.Examples

/-!
# The light cones are the slowest along which time increases: the theorems, and instances

Target `T-lor-waves-slowest` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`. R4 of `programme/pde/atlas.toml` with the energy criterion
(`Lorentz.coneCausality_dominates_linearWaveEquation`): « it dominates if and only if it contains the light cones ». In each theorem four statements are equivalent, for a closed cone field `C` along which time increases
and a solution `u` of `□_g u + X(u) + a u = h`, `h` any function: `C` dominates at `u`; `u` is determined by the past; `u` is determined by the future; `C` contains the light cones.

* `linearWaveEquation_tfae_of_forall_null`: every dimension, **conditional** on the solutions of R4.
* **`linearWaveEquation_tfae_of_finrank_two`**, `dominates_linearWaveEquation_iff_of_finrank_two`: every time-oriented surface, **unconditional**; `hasNullSolutions_of_finrank_two`.
* **`conformalSlab_linearWaveEquation_tfae`**: `e^{2 f(t)} (-dt² + |dx|²)` on `J × F`, every dimension, `X` and `a` functions of `t`, **unconditional**.
* **`minkowski_linearWaveEquation_tfae`**: Minkowski space, the same; `dominates_waveEquation_iff_of_minkowski` recovers `SymmetricHyperbolic.dominates_waveEquation_iff` from it.

**Instances**: `surface_example` (`e^{2x²} (-dt² + dx²)`, lower order terms which depend on `(t, x)`), `kleinGordon_ray_not_dominates` (every dimension), `radiation_example` (dimension `1 + 3`),
`reverse_dominates_not_subset` (« time increases » cannot be omitted).

## Hypothesis checklist

| R4 and the energy criterion | here |
|---|---|
| `M` of class `C^∞`, Hausdorff, with a countable basis, time-oriented | ✓ carried (σ-compact, finite dimension) |
| `g`, `X`, `a` smooth, smooth solutions | ⚠ weakened: `C^{m+1}`, `C^m`, `C^m`, and `C^k` with `2 ≤ k ≤ m + 1`, `1 ≤ m ≤ ∞` |
| `t` increases along `C`, `dt` time-like | ⚠ weakened: one covector at each point; a time function in `dominates_linearWaveEquation_iff_of_finrank_two` |
| `C` dominates | ⚠ weakened: one half, at one solution |
| every dimension, every metric | ✗ unconditional for surfaces, and for `e^{2 f(t)} (-dt² + |dx|²)` with `X`, `a` functions of `t`; otherwise conditional |

## SCOPE (disclosed)

* For a general metric of dimension `1 + n`, `n ≥ 2`, the inclusion rests on a hypothesis (`hN`, or `TimeOrientation.HasNullSolutions` in `Order`). R4 proves it on paper for smooth coefficients.
* « Slowest » is meant among the cone fields, not among all the causalities which dominate (`Causal.Causality.not_exists_slowest_dominatesEquation_of_isCausal`).
* That the metric of `surface_example` is not flat is not stated in Lean.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Causal (ConePair coneAt IncAt dAt rayPair rayCone slopeClosed waveEquation)

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ### The four statements -/

section General

variable {g : Metric E M} {τ : TimeOrientation g} {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {a h : M → ℝ} {k : ℕ∞ω}

/-- The null vectors of one sign are enough for `HasNullSolutions`. -/
theorem hasNullSolutions_of_forall_null (hN : ∀ (p : M) (n : TangentSpace 𝓘(ℝ, E) p), n ≠ 0 → g.val p n n = 0 → HasSolutionAcross g X a k p (g.val p n)) :
    τ.HasNullSolutions X a k := fun p n hn ↦ hN p n (fun h ↦ hn.1.1.1 (by rw [h, neg_zero])) hn.2

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] {P : ConePair E M} {u : M → ℝ}

/-- **The two halves, and both**, if the null solutions exist for all the null vectors: for a cone field along which time increases, these are equivalent: it dominates at `u`; `u` is
determined by the past; `u` is determined by the future; it contains the light cones. -/
theorem linearWaveEquation_tfae_of_forall_null (hdim : 1 < finrank ℝ E) (hg : g.IsCkMetric 1) (hk : 2 ≤ k)
    (hX : Continuous fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) (ha : Continuous a)
    (hN : ∀ (p : M) (n : TangentSpace 𝓘(ℝ, E) p), n ≠ 0 → g.val p n n = 0 → HasSolutionAcross g X a k p (g.val p n))
    (hθ : ∀ p, ∃ θ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ, (∀ w ∈ coneAt P.causal.carrier p, 0 < θ w) ∧ ∀ z, τ.IsFutureCausal z → 0 < θ z)
    (hu : (linearWaveEquation g X a h k).IsSolution u) :
    List.TFAE [P.causality.Dominates (linearWaveEquation g X a h k) u, P.causality.DeterminedByPast (linearWaveEquation g X a h k) u,
      P.causality.DeterminedByFuture (linearWaveEquation g X a h k) u, τ.conePair.causal.carrier ⊆ P.causal.carrier] := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (by norm_cast)
  tfae_have 1 → 2 := fun h ↦ h.1
  tfae_have 1 → 3 := fun h ↦ h.2
  tfae_have 4 → 1 := fun h ↦ dominates_of_futureCausal_subset hg hk hX ha h u hu
  tfae_have 2 → 4 := fun hd ↦ by
    rintro ⟨p, z⟩ hz
    obtain ⟨θ, h1, h2⟩ := hθ p
    exact futureCausal_subset_of_determinedByPast hk h1 h2 (Or.inl hdim) (hasNullSolutions_of_forall_null hN p) hu hd hz
  tfae_have 3 → 4 := fun hd ↦ by
    rintro ⟨p, z⟩ hz
    obtain ⟨θ, h1, h2⟩ := hθ p
    refine futureCausal_subset_of_determinedByFuture hk h1 h2 (Or.inl hdim) (fun n hn ↦ ?_) hu hd hz
    have h3 := hN p (-n) hn.1.1.1 (by rw [map_neg (g.val p), neg_apply, map_neg, neg_neg, hn.2])
    rwa [map_neg] at h3
  tfae_finish

end General

/-! ### Dimension `1 + 1` -/

section Plane

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] {g : Metric E M} {τ : TimeOrientation g} {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {a h : M → ℝ} {k : ℕ∞ω} {m : ℕ∞}

/-- **In dimension `1 + 1` the analysis of R4 is a theorem**: `g` of class `C^{m+1}`, `X` and `a` of class `C^m`, `1 ≤ m ≤ ∞`, solutions of class `C^k`, `2 ≤ k ≤ m + 1`. -/
theorem hasNullSolutions_of_finrank_two (hdim : finrank ℝ E = 2) (hk : 2 ≤ k) (hkm : k ≤ m + 1) (hg : g.IsCkMetric (m + 1))
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))) (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m a) :
    τ.HasNullSolutions X a k := hasNullSolutions_of_forall_null fun p _ hn hnn ↦ hasSolutionAcross_of_finrank_two hdim hk hkm hg hX ha p hn hnn

variable [T2Space M] [SigmaCompactSpace M] {P : ConePair E M} {u : M → ℝ}

/-- **Linear waves in dimension `1 + 1`** (R4 and the energy criterion, unconditional). Let `(M, g)` be a time-oriented Lorentzian surface, `g` of class `C^{m+1}`, `X` and `a` of class
`C^m`, `1 ≤ m ≤ ∞`, `h` any function, `u` a solution of class `C^k` of `□_g u + X(u) + a u = h`, `2 ≤ k ≤ m + 1`, and `C` a closed cone field along which time increases. These are
equivalent: the causality of `C` dominates the equation at `u`; `u` is determined by the past; `u` is determined by the future; `C` contains the light cones of `g`. -/
theorem linearWaveEquation_tfae_of_finrank_two (hdim : finrank ℝ E = 2) (hk : 2 ≤ k) (hkm : k ≤ m + 1) (hg : g.IsCkMetric (m + 1))
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))) (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m a)
    (hθ : ∀ p, ∃ θ : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ, (∀ w ∈ coneAt P.causal.carrier p, 0 < θ w) ∧ ∀ z, τ.IsFutureCausal z → 0 < θ z)
    (hu : (linearWaveEquation g X a h k).IsSolution u) :
    List.TFAE [P.causality.Dominates (linearWaveEquation g X a h k) u, P.causality.DeterminedByPast (linearWaveEquation g X a h k) u,
      P.causality.DeterminedByFuture (linearWaveEquation g X a h k) u, τ.conePair.causal.carrier ⊆ P.causal.carrier] :=
  linearWaveEquation_tfae_of_forall_null (by rw [hdim]; norm_num) (hg.of_le le_add_self) hk hX.continuous ha.continuous
    (fun p _ hn hnn ↦ hasSolutionAcross_of_finrank_two hdim hk hkm hg hX ha p hn hnn) hθ hu

/-- **Which cone fields dominate the linear waves of a surface**, with a time function `t`: `dt > 0` on the future causal vectors and along the cones. -/
theorem dominates_linearWaveEquation_iff_of_finrank_two (hdim : finrank ℝ E = 2) (hk : 2 ≤ k) (hkm : k ≤ m + 1) (hg : g.IsCkMetric (m + 1))
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent m (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))) (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m a) {t : M → ℝ}
    (ht : τ.IsTemporal t) (hinc : ∀ p, IncAt P.causal t p) (hu : (linearWaveEquation g X a h k).IsSolution u) :
    P.causality.Dominates (linearWaveEquation g X a h k) u ↔ τ.conePair.causal.carrier ⊆ P.causal.carrier :=
  (linearWaveEquation_tfae_of_finrank_two hdim hk hkm hg hX ha (ht.exists_covector hinc) hu).out 0 3

end Plane

/-! ### Spatially flat FLRW spacetimes, in every dimension -/

section Slab

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : Opens ℝ} {f : ℝ → ℝ} {hf : ContinuousOn f J} {X₁ : ℝ → ℝ × F}
  {a₁ : ℝ → ℝ} {h : timeSlab F J → ℝ} {k : ℕ∞ω} {m : ℕ∞} {P : ConePair (ℝ × F) (timeSlab F J)} {u : timeSlab F J → ℝ}

/-- **Linear waves of a spatially flat FLRW spacetime, in every dimension** `1 + n`, `n ≥ 1`: on `J × F` with the metric `e^{2 f(t)} (-dt² + |dx|²)`, `f` of class `C^{m+1}`, let `X` and `a`
depend on `t` only, of class `C^m`. A closed cone field along which `t` increases dominates `□_g u + X(u) + a u = h` at a solution `u` of class `C^k`, `2 ≤ k ≤ m + 1`, if and only
if its fibres contain the light cone `‖x‖ ≤ t`. Each half alone is equivalent too. -/
theorem conformalSlab_linearWaveEquation_tfae [Nontrivial F] (hk : 2 ≤ k) (hkm : k ≤ m + 1) (hfC : ContDiffOn ℝ (m + 1) f J) (hX : ContDiffOn ℝ m X₁ J)
    (ha : ContDiffOn ℝ m a₁ J) (ht : ∀ (p : timeSlab F J) (w : TangentSpace 𝓘(ℝ, ℝ × F) p), w ∈ coneAt P.causal.carrier p → 0 < (show ℝ × F from w).1)
    (hu : (linearWaveEquation (conformalSlab F J hf) (fun x ↦ X₁ x.1.1) (fun x ↦ a₁ x.1.1) h k).IsSolution u) :
    List.TFAE [P.causality.Dominates (linearWaveEquation (conformalSlab F J hf) (fun x ↦ X₁ x.1.1) (fun x ↦ a₁ x.1.1) h k) u,
      P.causality.DeterminedByPast (linearWaveEquation (conformalSlab F J hf) (fun x ↦ X₁ x.1.1) (fun x ↦ a₁ x.1.1) h k) u,
      P.causality.DeterminedByFuture (linearWaveEquation (conformalSlab F J hf) (fun x ↦ X₁ x.1.1) (fun x ↦ a₁ x.1.1) h k) u,
      ∀ (p : timeSlab F J) (w : TangentSpace 𝓘(ℝ, ℝ × F) p), (w : ℝ × F) ∈ slopeClosed F 1 → w ∈ coneAt P.causal.carrier p] := by
  haveI : LocallyCompactSpace (timeSlab F J) := (timeSlab F J).isOpen.locallyCompactSpace
  haveI : SigmaCompactSpace (timeSlab F J) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hdim : 1 < finrank ℝ (ℝ × F) := by rw [finrank_prod, finrank_self]; have := finrank_pos (R := ℝ) (M := F); omega
  have hc : Continuous fun x : timeSlab F J ↦ X₁ x.1.1 :=
    hX.continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val) fun x ↦ x.2
  have hXc : Continuous fun x : timeSlab F J ↦ (⟨x, X₁ x.1.1⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (timeSlab F J)) :=
    (contMDiff_zero_iff (I := 𝓘(ℝ, ℝ × F)) (I' := 𝓘(ℝ, ℝ × F).tangent)).1 fun x ↦
      (contMDiffAt_field_opens_model (fun x : timeSlab F J ↦ X₁ x.1.1) 0 x).2 (contMDiff_zero_iff.2 hc x)
  have hac : Continuous fun x : timeSlab F J ↦ a₁ x.1.1 := ha.continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val) fun x ↦ x.2
  have key := linearWaveEquation_tfae_of_forall_null (τ := conformalSlabTime F J hf) (P := P) hdim ((conformalSlab_isCkMetric hfC).of_le le_add_self) hk hXc hac
    (fun p _ hn hnn ↦ conformalSlab_hasSolutionAcross hk hkm hfC hX ha p hn hnn)
    (fun p ↦ ⟨(ContinuousLinearMap.fst ℝ ℝ F : ℝ × F →L[ℝ] ℝ), fun w hw ↦ ht p w hw, fun z hz ↦
      Causal.fst_pos_of_slopeClosed one_pos (conformalSlabTime_isFutureCausal_iff.1 hz)⟩) hu
  have h4 : ((conformalSlabTime F J hf).conePair.causal.carrier ⊆ P.causal.carrier) ↔
      ∀ (p : timeSlab F J) (w : TangentSpace 𝓘(ℝ, ℝ × F) p), (w : ℝ × F) ∈ slopeClosed F 1 → w ∈ coneAt P.causal.carrier p :=
    ⟨fun H p w hw ↦ H (show (⟨p, w⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (timeSlab F J)) ∈ _ from conformalSlabTime_isFutureCausal_iff.2 hw),
      fun H ⟨p, w⟩ hw ↦ H p w (conformalSlabTime_isFutureCausal_iff.1 hw)⟩
  rw [h4] at key
  exact key

end Slab

/-! ### Minkowski space -/

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The future causal vectors of Minkowski space are the vectors of the light cone `‖x‖ ≤ t`, without `0`. -/
theorem minkowskiTime_isFutureCausal_iff {p : ℝ × F} {z : TangentSpace 𝓘(ℝ, ℝ × F) p} :
    (minkowskiTime F).IsFutureCausal z ↔ (z : ℝ × F) ∈ slopeClosed F 1 := by
  let z' : ℝ × F := z
  have h1 : (minkowski F).val p z z = -(z'.1 * z'.1) + ‖z'.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; exact minkowskiForm_apply F z' z'
  have h2 : (minkowski F).val p ((minkowskiTime F).field p) z = -z'.1 :=
    (minkowskiForm_apply F (1, 0) z').trans (by rw [inner_zero_left, one_mul, add_zero])
  change ((z ≠ 0 ∧ (minkowski F).val p z z ≤ 0) ∧ (minkowski F).val p ((minkowskiTime F).field p) z < 0) ↔ (z' ≠ 0 ∧ ‖z'.2‖ ≤ 1 * z'.1)
  rw [h1, h2, one_mul]
  have h0 := norm_nonneg z'.2
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    exact ⟨h3, (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2⟩
  · rintro ⟨h3, h4⟩
    have h6 : 0 < z'.1 := lt_of_le_of_ne (h0.trans h4) fun h ↦ h3 (Prod.ext h.symm (norm_le_zero_iff.1 (h4.trans h.symm.le)))
    exact ⟨⟨h3, by nlinarith⟩, by linarith⟩

variable [FiniteDimensional ℝ F] {X₁ : ℝ → ℝ × F} {a₁ : ℝ → ℝ} {h : ℝ × F → ℝ} {k : ℕ∞ω} {m : ℕ∞} {P : ConePair (ℝ × F) (ℝ × F)} {u : ℝ × F → ℝ}

/-- **The solutions of R4 in Minkowski space**, in every dimension, for `X` and `a` which depend on `t` only. -/
theorem minkowski_hasSolutionAcross (hk : 2 ≤ k) (hkm : k ≤ m + 1) (hX : ContDiff ℝ m X₁) (ha : ContDiff ℝ m a₁) (p : ℝ × F)
    {n : TangentSpace 𝓘(ℝ, ℝ × F) p} (hn : n ≠ 0) (hnn : (minkowski F).val p n n = 0) :
    HasSolutionAcross (minkowski F) (fun x ↦ X₁ x.1) (fun x ↦ a₁ x.1) k p ((minkowski F).val p n) := by
  have hnT : ∀ z : ℝ × F, minkowskiForm F ((-1, 0) : ℝ × F) z = z.1 := fun z ↦ by simp
  let n₁ : ℝ × F := n
  have hnn' : minkowskiForm F n₁ n₁ = 0 := hnn
  have hn1 : n₁.1 ≠ 0 := fun h ↦ hn (by
    rw [minkowskiForm_apply, h, mul_zero, neg_zero, zero_add, real_inner_self_eq_norm_sq] at hnn'
    exact Prod.ext h (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hnn')))
  have he : chartAt (ℝ × F) p = OpenPartialHomeomorph.refl (ℝ × F) := chartAt_self_eq
  have hcc : ∀ x : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F), Causal.chartCoord p x = x.2 := fun x ↦ by
    have h1 : mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (chartAt (ℝ × F) p) x.1 = .id ℝ (ℝ × F) := mfderiv_id
    exact congrArg (fun L : ℝ × F →L[ℝ] ℝ × F ↦ L x.2) h1
  refine hasSolutionAcross_of_conformallyFlat (T := (-1, 0)) (n := n₁) (f := fun _ ↦ 0) (a₁ := a₁) (X₁ := X₁) (minkowski_isCkMetric F 1) hk hkm
    (isLorentzForm_minkowskiForm (F := F)).isInvertible (isLorentzForm_minkowskiForm (F := F)).symm hnn' (by rw [hnT]; exact hn1)
    (Eventually.of_forall fun _ ↦ contDiffAt_const) (Eventually.of_forall fun _ ↦ hX.contDiffAt) (Eventually.of_forall fun _ ↦ ha.contDiffAt)
    (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ ?_) fun z ↦ ?_
  · rw [he, minkowski_coordIn_refl, mul_zero, Real.exp_zero, one_smul]
  · rw [chartField, hcc, hnT]; rfl
  · rw [hnT]; rfl
  · rw [hcc]; rfl

/-- **Linear waves of Minkowski space, in every dimension** `1 + n`, `n ≥ 1`, with lower order terms which depend on `t` only, of class `C^m`; in particular with constant coefficients, as
the equation of Klein and Gordon. The case `X = 0`, `a = 0`, `h = 0` is `SymmetricHyperbolic.dominates_waveEquation_iff` for `n ≥ 1`. -/
theorem minkowski_linearWaveEquation_tfae [Nontrivial F] (hk : 2 ≤ k) (hkm : k ≤ m + 1) (hX : ContDiff ℝ m X₁) (ha : ContDiff ℝ m a₁)
    (ht : ∀ p w : ℝ × F, w ∈ coneAt P.causal.carrier p → 0 < w.1)
    (hu : (linearWaveEquation (minkowski F) (fun x ↦ X₁ x.1) (fun x ↦ a₁ x.1) h k).IsSolution u) :
    List.TFAE [P.causality.Dominates (linearWaveEquation (minkowski F) (fun x ↦ X₁ x.1) (fun x ↦ a₁ x.1) h k) u,
      P.causality.DeterminedByPast (linearWaveEquation (minkowski F) (fun x ↦ X₁ x.1) (fun x ↦ a₁ x.1) h k) u,
      P.causality.DeterminedByFuture (linearWaveEquation (minkowski F) (fun x ↦ X₁ x.1) (fun x ↦ a₁ x.1) h k) u,
      ∀ p : ℝ × F, slopeClosed F 1 ⊆ coneAt P.causal.carrier p] := by
  have hdim : 1 < finrank ℝ (ℝ × F) := by rw [finrank_prod, finrank_self]; have := finrank_pos (R := ℝ) (M := F); omega
  have hXc : Continuous fun x : ℝ × F ↦ (⟨x, X₁ x.1⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × F)).symm.continuous.comp (f := fun x : ℝ × F ↦ ((x, X₁ x.1) : ModelProd (ℝ × F) (ℝ × F)))
      (continuous_id.prodMk (hX.continuous.comp continuous_fst))
  have key := linearWaveEquation_tfae_of_forall_null (τ := minkowskiTime F) (P := P) hdim (minkowski_isCkMetric F 1) hk hXc (ha.continuous.comp continuous_fst)
    (fun p _ hn hnn ↦ minkowski_hasSolutionAcross hk hkm hX ha p hn hnn)
    (fun p ↦ ⟨(ContinuousLinearMap.fst ℝ ℝ F : ℝ × F →L[ℝ] ℝ), fun w hw ↦ ht p w hw, fun z hz ↦
      Causal.fst_pos_of_slopeClosed one_pos (minkowskiTime_isFutureCausal_iff.1 hz)⟩) hu
  have h4 : ((minkowskiTime F).conePair.causal.carrier ⊆ P.causal.carrier) ↔ ∀ p : ℝ × F, slopeClosed F 1 ⊆ coneAt P.causal.carrier p :=
    ⟨fun H p w hw ↦ H (show (⟨p, w⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) ∈ _ from minkowskiTime_isFutureCausal_iff.2 hw),
      fun H ⟨p, w⟩ hw ↦ H p (minkowskiTime_isFutureCausal_iff.1 hw)⟩
  rw [h4] at key
  exact key

end Minkowski

/-! ### Instances -/

section Instances

/-- The half-line of `∂ₜ` does not contain the light cone. -/
theorem not_slopeClosed_subset_rayCone {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F] :
    ¬ slopeClosed F 1 ⊆ rayCone ((1, 0) : ℝ × F) := fun H ↦ by
  obtain ⟨x, hx⟩ := exists_norm_eq F zero_le_one
  obtain ⟨c, -, hc⟩ := H (show ((1, x) : ℝ × F) ∈ slopeClosed F 1 from ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), by simp [hx]⟩)
  have h1 : x = c • (0 : F) := congrArg Prod.snd hc
  rw [h1, smul_zero, norm_zero] at hx
  exact zero_ne_one hx

theorem contMDiff_field_space {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ∞ω} {X : V → V} (hX : ContDiff ℝ n X) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent n (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, V) V)) := contMDiff_vectorSpace_iff_contDiff.2 hX

/-- `0` is a solution of the homogeneous equation. -/
theorem linearWaveEquation_isSolution_zero [FiniteDimensional ℝ E] {g : Metric E M} {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {a : M → ℝ} {k : ℕ∞ω} :
    (linearWaveEquation g X a (fun _ ↦ 0) k).IsSolution fun _ ↦ 0 :=
  linearWaveEquation_isSolution_iff.2 ⟨contMDiff_const, fun x ↦ by rw [dAlembert_const, Causal.dAt_const]; simp⟩

/-- The field `X = sin(x) ∂ₜ + t ∂ₓ` of the plane. -/
def testField (p : ℝ × ℝ) : ℝ × ℝ := (Real.sin p.2, p.1)

/-- **An instance in dimension `1 + 1`, with a metric which is not flat and with lower order terms which depend on `(t, x)`**: `g = e^{2x²} (-dt² + dx²)`, `X = sin(x) ∂ₜ + t ∂ₓ`, `a = cos(tx)`, smooth
solutions. The null solutions exist; the light cones dominate; the half-line of `∂ₜ`, along which `t` increases, does not, and neither half holds for it, at the solution `0`. -/
theorem surface_example :
    let g := conformalMinkowski ℝ (fun p ↦ p.2 ^ 2) (by fun_prop)
    let τ := conformalTime ℝ (fun p ↦ p.2 ^ 2) (by fun_prop)
    let 𝓔 := linearWaveEquation g testField (fun p ↦ Real.cos (p.1 * p.2)) (fun _ ↦ 0) ∞
    let P := rayPair ((1, 0) : ℝ × ℝ) (Causal.one_zero_ne_zero ℝ)
    τ.HasNullSolutions testField (fun p ↦ Real.cos (p.1 * p.2)) ∞ ∧ τ.coneCausality.Dominates 𝓔 (fun _ ↦ 0) ∧
      (∀ p w : ℝ × ℝ, w ∈ coneAt P.causal.carrier p → 0 < w.1) ∧ ¬ P.causality.DeterminedByPast 𝓔 (fun _ ↦ 0) ∧ ¬ P.causality.DeterminedByFuture 𝓔 fun _ ↦ 0 := by
  intro g τ 𝓔 P
  have hg : g.IsCkMetric ∞ := conformalMinkowski_isCkMetric _ (by fun_prop)
  have hXd : ContDiff ℝ ∞ testField := (Real.contDiff_sin.comp contDiff_snd).prodMk contDiff_fst
  have hX := contMDiff_field_space hXd
  have ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ ↦ Real.cos (p.1 * p.2) :=
    contMDiff_iff_contDiff.2 (Real.contDiff_cos.comp (contDiff_fst.mul contDiff_snd))
  have hk : (2 : ℕ∞ω) ≤ ∞ := by norm_cast
  have hkm : (∞ : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) + 1 := le_self_add
  have hg' : g.IsCkMetric (((⊤ : ℕ∞) : ℕ∞ω) + 1) := hg
  have hdim : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hu : 𝓔.IsSolution fun _ ↦ 0 := linearWaveEquation_isSolution_zero
  have hP : ∀ p w : ℝ × ℝ, w ∈ coneAt P.causal.carrier p → 0 < w.1 := fun _ _ hw ↦ (Causal.mem_rayCone_one_zero.1 hw).1
  have hτ : ∀ (p : ℝ × ℝ) (z : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), τ.IsFutureCausal z ↔ (z : ℝ × ℝ) ∈ slopeClosed ℝ 1 := fun p z ↦ by
    have hc : 0 < Real.exp (2 * p.2 ^ 2) := Real.exp_pos _
    rw [← minkowskiTime_isFutureCausal_iff (F := ℝ) (p := p)]
    refine and_congr (and_congr Iff.rfl ?_) ?_
    · exact ⟨fun h ↦ by by_contra hh; exact absurd h (not_le.2 (mul_pos hc (not_le.1 hh))), fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc.le h⟩
    · exact ⟨fun h ↦ by by_contra hh; exact absurd h (not_lt.2 (mul_nonneg hc.le (not_lt.1 hh))), fun h ↦ mul_neg_of_pos_of_neg hc h⟩
  have key := linearWaveEquation_tfae_of_finrank_two (τ := τ) (P := P) hdim hk hkm hg' hX ha
    (fun p ↦ ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ), fun w hw ↦ hP p w hw, fun z hz ↦ Causal.fst_pos_of_slopeClosed one_pos ((hτ p z).1 hz)⟩) hu
  have hno : ¬ τ.conePair.causal.carrier ⊆ P.causal.carrier := fun H ↦ not_slopeClosed_subset_rayCone (F := ℝ) fun w hw ↦
    H (show (⟨0, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ _ from (hτ 0 w).2 hw)
  exact ⟨hasNullSolutions_of_finrank_two hdim hk hkm hg' hX ha,
    coneCausality_dominates_linearWaveEquation (hg.of_le (by norm_cast)) τ hk hX.continuous ha.continuous _ hu, hP,
    fun h ↦ hno ((key.out 1 3).1 h), fun h ↦ hno ((key.out 2 3).1 h)⟩

/-- **The equation of Klein and Gordon on `ℝ × F`, in every dimension**: `-∂ₜ²u + Δu - μ² u = h`. The half-line of `∂ₜ` dominates it at no solution. -/
theorem kleinGordon_ray_not_dominates {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] (μ : ℝ) {h u : ℝ × F → ℝ}
    (hu : (linearWaveEquation (minkowski F) (fun _ ↦ 0) (fun _ ↦ -μ ^ 2) h ∞).IsSolution u) :
    ¬ (rayPair ((1, 0) : ℝ × F) (Causal.one_zero_ne_zero F)).causality.Dominates (linearWaveEquation (minkowski F) (fun _ ↦ 0) (fun _ ↦ -μ ^ 2) h ∞) u := fun H ↦ by
  have key := minkowski_linearWaveEquation_tfae (P := rayPair ((1, 0) : ℝ × F) (Causal.one_zero_ne_zero F)) (m := ⊤) (X₁ := fun _ ↦ 0) (a₁ := fun _ ↦ -μ ^ 2)
    (by norm_cast) le_self_add contDiff_const contDiff_const (fun _ _ hw ↦ (Causal.mem_rayCone_one_zero.1 hw).1) hu
  have h3 : _ ↔ ∀ p : ℝ × F, slopeClosed F 1 ⊆ rayCone ((1, 0) : ℝ × F) := key.out 0 3
  exact not_slopeClosed_subset_rayCone (h3.1 H 0)

/-- **An instance on a curved spacetime of dimension `1 + 3`**: the radiation universe in conformal time, `t² (-dt² + |dx|²)` for `t > 0`, and the equation `□_g u = u`, at `u = 0`. The
half-line of `∂ₜ` does not dominate it, and the light cones do. -/
theorem radiation_example :
    let J : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
    let F := EuclideanSpace ℝ (Fin 3)
    ∀ hf : ContinuousOn Real.log J,
    let 𝓔 := linearWaveEquation (conformalSlab F J hf) (fun _ ↦ 0) (fun _ ↦ -1) (fun _ ↦ 0) ∞
    (∀ p : timeSlab F J, ∀ v, (conformalSlab F J hf).val p v v = p.1.1 ^ 2 * minkowskiForm F v v) ∧
      (conformalSlabTime F J hf).coneCausality.Dominates 𝓔 (fun _ ↦ 0) ∧
      ¬ ((rayPair ((1, 0) : ℝ × F) (Causal.one_zero_ne_zero F)).onOpen (timeSlab F J)).causality.Dominates 𝓔 fun _ ↦ 0 := by
  intro J F hf 𝓔
  have hfC : ContDiffOn ℝ (((⊤ : ℕ∞) : ℕ∞ω) + 1) Real.log J := fun t ht ↦ (Real.contDiffAt_log.2 (ne_of_gt ht)).contDiffWithinAt
  haveI : LocallyCompactSpace (timeSlab F J) := (timeSlab F J).isOpen.locallyCompactSpace
  haveI : SigmaCompactSpace (timeSlab F J) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hu : 𝓔.IsSolution fun _ ↦ 0 := linearWaveEquation_isSolution_zero
  refine ⟨fun p v ↦ ?_, ?_, fun H ↦ ?_⟩
  · have hp : 0 < p.1.1 := p.2
    rw [conformalSlab_val, mul_comm 2, Real.exp_mul, Real.exp_log hp]
    norm_num
  · refine coneCausality_dominates_linearWaveEquation ((conformalSlab_isCkMetric hfC).of_le le_add_self) _ (by norm_cast) ?_ continuous_const _ hu
    exact (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ × F) : timeSlab F J → Type _) (n := 0) (IB := 𝓘(ℝ, ℝ × F)) (F := ℝ × F)).continuous
  · have hc : ∀ (p : timeSlab F J) (w : TangentSpace 𝓘(ℝ, ℝ × F) p),
        w ∈ coneAt ((rayPair ((1, 0) : ℝ × F) (Causal.one_zero_ne_zero F)).onOpen (timeSlab F J)).causal.carrier p ↔ (w : ℝ × F) ∈ rayCone ((1, 0) : ℝ × F) := fun p w ↦ by
      have h1 := Causal.mfderiv_subtype_val_apply (timeSlab F J) p w
      change (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (Subtype.val : timeSlab F J → ℝ × F) p w : ℝ × F) ∈ rayCone ((1, 0) : ℝ × F) ↔ _
      rw [h1]
      exact Iff.rfl
    have key := conformalSlab_linearWaveEquation_tfae (F := F) (J := J) (hf := hf) (m := ⊤) (X₁ := fun _ ↦ 0) (a₁ := fun _ ↦ -1)
      (P := (rayPair ((1, 0) : ℝ × F) (Causal.one_zero_ne_zero F)).onOpen (timeSlab F J)) (by norm_cast) le_self_add hfC contDiffOn_const contDiffOn_const
      (fun p w hw ↦ (Causal.mem_rayCone_one_zero.1 ((hc p w).1 hw)).1) hu
    have h3 : _ ↔ ∀ (p : timeSlab F J) (w : TangentSpace 𝓘(ℝ, ℝ × F) p), (w : ℝ × F) ∈ slopeClosed F 1 →
      w ∈ coneAt ((rayPair ((1, 0) : ℝ × F) (Causal.one_zero_ne_zero F)).onOpen (timeSlab F J)).causal.carrier p := key.out 0 3
    exact not_slopeClosed_subset_rayCone (F := F) fun w hw ↦ (hc _ w).1 (h3.1 H ⟨(1, 0), show (0 : ℝ) < 1 from one_pos⟩ w hw)

/-- **« Time increases » cannot be omitted**: the opposite light cones dominate too, on every time-oriented manifold, and contain no future causal vector. -/
theorem reverse_dominates_not_subset [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] {g : Metric E M} (hg : g.IsCkMetric 1)
    (τ : TimeOrientation g) {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {a h : M → ℝ} {k : ℕ∞ω} (hk : 2 ≤ k)
    (hX : Continuous fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) (ha : Continuous a) :
    τ.reverse.conePair.causality.DominatesEquation (linearWaveEquation g X a h k) ∧
      ∀ p, ∀ z ∈ coneAt τ.conePair.causal.carrier p, z ∉ coneAt τ.reverse.conePair.causal.carrier p := by
  refine ⟨coneCausality_dominates_linearWaveEquation hg τ.reverse hk hX ha, fun p z hz hz' ↦ ?_⟩
  have h1 : g.val p (τ.field p) z < 0 := hz.2
  have h2 : g.val p (-(τ.field p)) z < 0 := hz'.2
  rw [map_neg, neg_apply] at h2
  linarith

/-- **The theorem for the wave equation of `lean-causal`** is the case `X = 0`, `a = 0`, `h = 0`: another proof of `SymmetricHyperbolic.dominates_waveEquation_iff`, for `F ≠ 0`. -/
theorem dominates_waveEquation_iff_of_minkowski {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] {k : ℕ∞ω} {m : ℕ∞}
    (hk : 2 ≤ k) (hkm : k ≤ m + 1) {u : ℝ × F → ℝ} (hu : (waveEquation F k).IsSolution u) {P : ConePair (ℝ × F) (ℝ × F)}
    (ht : ∀ p w : ℝ × F, w ∈ coneAt P.causal.carrier p → 0 < w.1) :
    P.causality.Dominates (waveEquation F k) u ↔ ∀ p : ℝ × F, slopeClosed F 1 ⊆ coneAt P.causal.carrier p := by
  have h1 : linearWaveEquation (minkowski F) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) k = waveEquation F k := by
    have h2 := funext (linearWaveEquation_minkowski_sol (F := F) hk)
    generalize linearWaveEquation (minkowski F) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) k = A at h2
    generalize waveEquation F k = B at h2
    cases A; cases B; cases h2; rfl
  rw [← h1] at hu ⊢
  exact (minkowski_linearWaveEquation_tfae (m := m) (X₁ := fun _ ↦ 0) (a₁ := fun _ ↦ 0) hk hkm contDiff_const contDiff_const ht hu).out 0 3

end Instances

end Lorentz
