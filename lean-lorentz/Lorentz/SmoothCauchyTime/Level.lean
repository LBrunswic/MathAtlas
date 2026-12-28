import Lorentz.SmoothCauchyTime.Order
import Lorentz.Hypersurface.LevelSet
import Lorentz.C0Extension.Cauchy

/-!
# Time functions with `dT > 0` on the causal cones: the gradient, and the levels

Programme target `T-loc-c0-smooth-cauchy-time`. No label. `g` is a time-oriented continuous metric.

* `exists_past_gradient`: a linear form positive on the future causal vectors is `g(w, ·)` for a past-directed timelike `w`. So the gradient of
  `T` exists at each point, for a continuous metric, and is timelike; its regularity is that of `g`.
* `smoothLevel`: the level `{T = s}` as a manifold, for `T` of class C^n. `isSpacelikeHypersurface_smoothLevel`, `isEmbeddedHypersurface_smoothLevel`.
* `isCauchyHypersurface_of_isCauchySurface_cone`: a smooth embedded hypersurface that is a Cauchy surface of `D` is a Cauchy hypersurface of
  Sbierski (1507.00601, Definition 2.12), for a continuous metric.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module Causal
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz.TimeOrientation

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {τ : TimeOrientation g}

/-! ### The gradient -/

/-- **A linear form positive on the future causal vectors is `g(w, ·)` for a past-directed timelike vector `w`.** -/
theorem exists_past_gradient [FiniteDimensional ℝ E] {x : M} {l : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ}
    (hl : ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v → 0 < l v) :
    ∃ w : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureTimelike (-w) ∧ ∀ v, g.val x w v = l v := by
  -- a vector in the kernel of `l` is spacelike
  have hker : ∀ v : TangentSpace 𝓘(ℝ, E) x, l v = 0 → v ≠ 0 → 0 < g.val x v v := fun v h0 hv ↦ by
    by_contra hn
    have hc : g.IsCausalVector v := ⟨hv, not_lt.1 hn⟩
    rcases (τ.val_field_ne_zero hc).lt_or_gt with h | h
    · exact (hl v ⟨hc, h⟩).ne' h0
    · have h1 : τ.IsFutureCausal (-v) := ⟨⟨neg_ne_zero.2 hv, by simpa using hc.2⟩, by simpa using h⟩
      have h2 := hl _ h1
      rw [map_neg, h0, neg_zero] at h2
      exact lt_irrefl _ h2
  -- `g` is non-degenerate
  let A : E →ₗ[ℝ] (E →ₗ[ℝ] ℝ) := LinearMap.mk₂ ℝ (fun a b : E ↦ g.form x a b) (by simp) (by simp) (by simp) (by simp)
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv ↦ ?_
    by_contra h0
    have h1 : ∀ u : E, g.form x v u = 0 := fun u ↦ congrArg (fun L : E →ₗ[ℝ] ℝ ↦ L u) hv
    have h2 : g.val x (τ.field x) v = 0 := by rw [g.symm]; exact h1 _
    have h3 := (τ.timelike x).pos_of_orthogonal h2 h0
    exact h3.ne' (h1 v)
  obtain ⟨w, hw⟩ : ∃ w : TangentSpace 𝓘(ℝ, E) x, ∀ v, g.val x w v = l v := by
    let l' : E →L[ℝ] ℝ := l
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm).1 hA
      (l' : E →ₗ[ℝ] ℝ)
    exact ⟨w, fun v ↦ congrArg (fun L : E →ₗ[ℝ] ℝ ↦ L v) hw⟩
  have hT : 0 < l (τ.field x) := hl _ (τ.isFutureTimelike_field x).isFutureCausal
  refine ⟨w, ⟨?_, ?_⟩, hw⟩
  · -- otherwise a vector of the kernel would be timelike
    change g.val x (-w) (-w) < 0
    rw [map_neg, g.symm x (-w) w, map_neg, neg_neg]
    by_contra hn
    have hn := not_lt.1 hn
    have hw0 : (w : TangentSpace 𝓘(ℝ, E) x) ≠ 0 := fun h ↦ by
      have := hw (τ.field x)
      rw [h, map_zero] at this
      exact hT.ne this
    rcases hn.eq_or_lt with h0 | h0
    · exact (hker w (by rw [← hw]; exact h0.symm) hw0).ne h0
    · set T := τ.field x
      set k := l T / g.val x w w with hk
      have h1 : l (T - k • w) = 0 := by
        rw [map_sub, map_smul, ← hw w, smul_eq_mul, hk, div_mul_cancel₀ _ h0.ne', sub_self]
      have h2 : g.val x (T - k • w) (T - k • w) = g.val x T T - k * l T := by
        have h3 : g.val x T w = l T := by rw [g.symm]; exact hw T
        have h4 : k * g.val x w w = l T := div_mul_cancel₀ _ h0.ne'
        simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, h3, hw T]
        linear_combination k * h4
      have h5 : 0 < k := div_pos hT h0
      have h6 : g.val x (T - k • w) (T - k • w) < 0 := by
        rw [h2]; have := τ.timelike x; have h7 : g.val x T T < 0 := this; nlinarith [mul_pos h5 hT]
      have h7 : T - k • w ≠ 0 := fun h ↦ by rw [h, map_zero] at h6; exact lt_irrefl _ h6
      exact lt_asymm h6 (hker _ h1 h7)
  · change g.val x (τ.field x) (-w) < 0
    rw [map_neg, g.symm, hw, neg_lt_zero]
    exact hT

/-! ### The levels -/

section Level

variable [FiniteDimensional ℝ E] {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] {n : ℕ∞ω} {T : M → ℝ}

/-- **The level `{T = s}` as a manifold**, for `T` of class C^n with `dT > 0` on the future causal vectors. `K` is a model space of dimension
`dim M - 1`. -/
def smoothLevel (τ : TimeOrientation g) (hn : n ≠ 0) (hK : finrank ℝ K + 1 = finrank ℝ E) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T)
    (hpos : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x v) (s : ℝ) : RegularLevel E M K n where
  U := ⊤
  f := T
  c := s
  ne_zero := hn
  finrank_add_one := hK
  contMDiffOn := hT.contMDiffOn
  mfderiv_ne_zero x _ _ h0 := by
    have h := hpos x _ (τ.isFutureTimelike_field x).isFutureCausal
    rw [h0] at h
    exact lt_irrefl _ h

variable (hn : n ≠ 0) (hK : finrank ℝ K + 1 = finrank ℝ E) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T)
  (hpos : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x v) (s : ℝ)

omit [FiniteDimensional ℝ E] in
theorem range_smoothLevel : range (τ.smoothLevel hn hK hT hpos s).val = T ⁻¹' {s} := by
  rw [RegularLevel.range_val]
  ext x
  simp [smoothLevel]

variable [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ, E) n M]

/-- **The levels are spacelike hypersurfaces.** -/
theorem isSpacelikeHypersurface_smoothLevel : g.IsSpacelikeHypersurface K (τ.smoothLevel hn hK hT hpos s).val :=
  RegularLevel.isSpacelikeHypersurface _ g fun x _ _ ↦ by
    obtain ⟨w, h1, h2⟩ := exists_past_gradient (hpos x)
    refine ⟨w, ?_, h2⟩
    have := h1.1
    simpa [Metric.IsTimelike] using this

end Level

theorem isEmbeddedHypersurface_smoothLevel [FiniteDimensional ℝ E] {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [IsManifold 𝓘(ℝ, E) ∞ M] {T : M → ℝ} (hK : finrank ℝ K + 1 = finrank ℝ E) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ T)
    (hpos : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x v) (s : ℝ) :
    IsEmbeddedHypersurface E K (τ.smoothLevel (by simp) hK hT hpos s).val :=
  (isSpacelikeHypersurface_smoothLevel (by simp) hK hT hpos s).isEmbeddedHypersurface (RegularLevel.contMDiff_val _) (RegularLevel.isEmbedding_val _)

/-! ### Timelike curves -/

variable (τ)

/-- **A Cauchy surface of `D` is met exactly once by every inextendible timelike curve**, piecewise of class C^n, for a continuous metric. -/
theorem isTimelikeCauchyOn_of_isCauchySurface_cone {n : ℕ∞ω} (hn : n ≠ 0) {S : Set M} (h : τ.coneCausality.IsCauchySurface S) :
    τ.IsTimelikeCauchyOn n ⊤ S := fun I c hc ↦ by
  have h1 := hc.toIsPiecewiseTimelike.causalCurveIn hn hc.mapsTo hc.nonempty
  refine h I c (inextensible_of_not_isEnd ⟨h1.nonempty, h1.ordConnected, fun a ha b hb ↦ ?_⟩ hc.not_isFutureEnd hc.not_isPastEnd)
  exact Causal.CurveOn.imp (fun _ _ _ hxy ↦ le_coneCausality hxy) (h1.curve a ha b hb)

variable {τ}

/-- **A smooth embedded hypersurface that is a Cauchy surface of `D` is a Cauchy hypersurface in the sense of Sbierski** (1507.00601, Definition 2.12),
for a continuous metric in dimension at least 2. -/
theorem isCauchyHypersurface_of_isCauchySurface_cone [IsManifold 𝓘(ℝ, E) ∞ M] (hE : 2 ≤ finrank ℝ E) {F : Type w} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig] {ι : Sig → M} (h : IsEmbeddedHypersurface E F ι)
    (hS : τ.coneCausality.IsCauchySurface (range ι)) : τ.IsCauchyHypersurface F ι :=
  (isCauchyHypersurface_iff hE).2 ⟨h, τ.isTimelikeCauchyOn_of_isCauchySurface_cone (by simp) hS⟩

end Lorentz.TimeOrientation
