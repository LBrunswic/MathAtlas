import Lorentz.SmoothCauchyTime.Level
import Lorentz.SmoothGeroch.Hypersurface

/-!
# Smooth Cauchy time functions of globally hyperbolic Lorentzian metrics

Programme target `T-loc-c0-smooth-cauchy-time`. No label. The statements are listed in `Lorentz.SmoothCauchyTime`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module Causal
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz.TimeOrientation

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}

/-- **`T` is a Cauchy time function of class C^n for the causality `C`, with `dT > 0` on the future causal vectors of the metric.** `C` is
`τ.causality` or `τ.coneCausality`. -/
structure IsSmoothCauchyTime (τ : TimeOrientation g) (C : Causality M) (n : ℕ∞ω) (T : M → ℝ) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T
  mfderiv_pos : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x v
  lt_of_le : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y
  isCauchyTimeFunction : C.IsCauchyTimeFunction T
  isCauchySurface : ∀ s, C.IsCauchySurface (T ⁻¹' {s})

namespace IsSmoothCauchyTime

variable {τ : TimeOrientation g} {C : Causality M} {n : ℕ∞ω} {T : M → ℝ}

/-- **The gradient of `T` is timelike and past-directed**, for a continuous metric. -/
theorem exists_hasGradient [FiniteDimensional ℝ E] (h : τ.IsSmoothCauchyTime C n T) (x : M) :
    ∃ w, τ.IsFutureTimelike (x := x) (-w) ∧ g.HasGradient T x w := exists_past_gradient (h.mfderiv_pos x)

/-- **The vectors tangent to the levels are spacelike.** -/
theorem val_pos_of_mfderiv_eq_zero [FiniteDimensional ℝ E] (h : τ.IsSmoothCauchyTime C n T) {x : M} {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x v = (0 : ℝ)) (h0 : v ≠ 0) : 0 < g.val x v v := by
  obtain ⟨w, h1, h2⟩ := h.exists_hasGradient x
  have h3 : g.IsTimelike w := by simpa [Metric.IsTimelike] using h1.1
  exact h3.pos_of_orthogonal ((h2 v).trans hv) h0

/-- **Each level of a smooth `T` is a smooth embedded spacelike hypersurface and a Cauchy surface.** `K` is any model space of dimension
`dim M - 1`. -/
theorem level [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (h : τ.IsSmoothCauchyTime C ∞ T) (hK : finrank ℝ K + 1 = finrank ℝ E) (s : ℝ) :
    ∃ (S : Type v) (_ : TopologicalSpace S) (_ : ChartedSpace K S) (ι : S → M), range ι = T ⁻¹' {s} ∧ IsEmbeddedHypersurface E K ι ∧
      g.IsSpacelikeHypersurface K ι ∧ C.IsCauchySurface (range ι) :=
  ⟨(τ.smoothLevel (by simp) hK h.contMDiff h.mfderiv_pos s).Carrier, inferInstance, inferInstance,
    (τ.smoothLevel (by simp) hK h.contMDiff h.mfderiv_pos s).val, range_smoothLevel _ _ _ _ _,
    isEmbeddedHypersurface_smoothLevel hK h.contMDiff h.mfderiv_pos s, isSpacelikeHypersurface_smoothLevel _ _ _ _ _, by
      rw [range_smoothLevel]; exact h.isCauchySurface s⟩

end IsSmoothCauchyTime

variable {τ : TimeOrientation g} {n : ℕ∞ω}

section Main

variable [FiniteDimensional ℝ E] [T2Space M]

/-- A steep function for a proper one is a Cauchy time function of `D`. -/
theorem isSmoothCauchyTime_of_isSteep [SecondCountableTopology M] {ρ T : M → ℝ} (hn : 1 ≤ n) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) (hprop : IsProperMap ρ) (h : IsSteep τ.conePair.causal ρ T) :
    τ.coneCausality.GloballyHyperbolic ∧ τ.IsSmoothCauchyTime τ.coneCausality n T := by
  haveI := sigmaCompactSpace_of_secondCountable (E := E) (M := M)
  have hT1 := hT.of_le hn
  have hne : ∀ x, (coneAt τ.conePair.causal.carrier x).Nonempty := fun x ↦ (τ.conePair_nonempty x).mono fun _ hv ↦ τ.conePair.subset hv
  exact ⟨coneCausality_globallyHyperbolic_iff.2 (h.isHyperbolic hT1 hρ hprop), hT, fun x v hv ↦ h.incAt x v hv,
    fun x y hxy hn ↦ h.lt_of_coneLe hT1 hxy hn, h.isCauchyTimeFunction hT1 hρ hprop hne, h.isCauchySurface_level hT1 hρ hprop hne⟩

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ, E) n M]

/-- **A continuous Lorentzian metric whose `D` (locally Lipschitz causal curves) is globally hyperbolic has a Cauchy time function of class C^n**,
`1 ≤ n ≤ ∞` the class of the manifold, with `dT > 0` on the future causal vectors. -/
theorem exists_isSmoothCauchyTime_cone (hn1 : 1 ≤ n) (hn : n ≤ ∞) (τ : TimeOrientation g) (hG : τ.coneCausality.GloballyHyperbolic) :
    ∃ T, τ.IsSmoothCauchyTime τ.coneCausality n T := by
  haveI := sigmaCompactSpace_of_secondCountable (E := E) (M := M)
  obtain ⟨ρ, T, hρ, hprop, hT, h⟩ := (ClosedConeField.isHyperbolic_iff_exists_isSteep hn1 hn).1 (coneCausality_globallyHyperbolic_iff.1 hG)
  exact ⟨T, (isSmoothCauchyTime_of_isSteep hn1 hT (hρ.of_le hn1) hprop h).2⟩

/-- **The same for the causality of the package** (piecewise C¹ curves), for a locally Lipschitz metric: global hyperbolicity makes the two
causalities equal. -/
theorem exists_isSmoothCauchyTime [IsManifold 𝓘(ℝ, E) 2 M] (hn1 : 1 ≤ n) (hn : n ≤ ∞) (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz)
    (hG : τ.causality.GloballyHyperbolic) : ∃ T, τ.IsSmoothCauchyTime τ.causality n T := by
  have h := causality_eq_coneCausality_of_globallyHyperbolic hg hG
  rw [h] at hG ⊢
  exact τ.exists_isSmoothCauchyTime_cone hn1 hn hG

/-! ### Stability -/

/-- **Global hyperbolicity is stable, and one smooth function serves all the near metrics.** If `D` is globally hyperbolic there are an open cone
field `Ω` that contains the future causal vectors, and a function `T` of class C^n with `dT > 0` on `Ω`, such that every time-oriented continuous
metric whose future causal vectors are in `Ω` has a globally hyperbolic `D`, with `T` a Cauchy time function. -/
theorem exists_stable (hn1 : 1 ≤ n) (hn : n ≤ ∞) (τ : TimeOrientation g) (hG : τ.coneCausality.GloballyHyperbolic) :
    ∃ (Ω : OpenConeField E M) (T : M → ℝ), τ.conePair.causal.carrier ⊆ Ω.carrier ∧ (∀ x, ∀ v ∈ coneAt Ω.carrier x, (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x v) ∧
      ∀ (k : Metric E M) (σ : TimeOrientation k), σ.conePair.causal.carrier ⊆ Ω.carrier →
        σ.coneCausality.GloballyHyperbolic ∧ σ.IsSmoothCauchyTime σ.coneCausality n T := by
  haveI := sigmaCompactSpace_of_secondCountable (E := E) (M := M)
  obtain ⟨Ω, hΩ, hhyp⟩ := (coneCausality_globallyHyperbolic_iff.1 hG).exists_enlargement
  obtain ⟨ρ, T, hρ, hprop, hT, h⟩ := (ClosedConeField.isHyperbolic_iff_exists_isSteep hn1 hn).1 hhyp
  have hsub := ClosedConeField.subset_hull Ω.carrier
  refine ⟨Ω, T, hΩ, fun x v hv ↦ h.incAt x v (hsub hv), fun k σ hσ ↦ isSmoothCauchyTime_of_isSteep hn1 hT (hρ.of_le hn1) hprop ?_⟩
  exact ⟨fun x v hv ↦ h.incAt x v (hsub (hσ hv)), fun x v hv ↦ h.abs_dAt_le x v (hsub (hσ hv))⟩

end Main

/-! ### Smooth Cauchy hypersurfaces -/

section Smooth

variable [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **Sbierski's Cauchy hypersurfaces** (1507.00601, Definition 2.12), for a continuous metric with `D` globally hyperbolic, in dimension at least 2:
a smooth embedded spacelike hypersurface met exactly once by every inextendible timelike curve. -/
theorem hasCauchyHypersurface_of_coneCausality (τ : TimeOrientation g) (hE : 2 ≤ finrank ℝ E) (hG : τ.coneCausality.GloballyHyperbolic) :
    τ.HasCauchyHypersurface := by
  obtain ⟨T, h⟩ := τ.exists_isSmoothCauchyTime_cone (n := ∞) (by exact_mod_cast le_top) le_rfl hG
  -- a model space in the universe of `E`: a hyperplane
  let b := finBasis ℝ E
  let i₀ : Fin (finrank ℝ E) := ⟨0, by omega⟩
  let l : E →ₗ[ℝ] ℝ := b.coord i₀
  have hl : LinearMap.range l = ⊤ := LinearMap.range_eq_top.2 fun r ↦ ⟨r • b i₀, by simp [l]⟩
  have hF : finrank ℝ (LinearMap.ker l) + 1 = finrank ℝ E := by
    have h1 := l.finrank_range_add_finrank_ker
    rw [hl, finrank_top, finrank_self] at h1
    omega
  obtain ⟨S, i₁, i₂, ι, -, h1, -, h3⟩ := h.level (K := LinearMap.ker l) hF 0
  exact ⟨LinearMap.ker l, inferInstance, inferInstance, S, i₁, i₂, ι, isCauchyHypersurface_of_isCauchySurface_cone hE h1 h3⟩

/-- **Smooth Cauchy time functions and smooth spacelike Cauchy hypersurfaces (Bernal and Sánchez), for a locally Lipschitz metric and the causality of
the package**: a globally hyperbolic Lorentzian manifold has a smooth Cauchy time function with past-directed timelike gradient; each of its levels is a
smooth embedded spacelike hypersurface, a Cauchy surface, and `M` is homeomorphic to its product with `ℝ`. Their smooth orthogonal product is not here. -/
theorem geroch_mr_smooth (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz) (hG : τ.causality.GloballyHyperbolic)
    (hK : finrank ℝ K + 1 = finrank ℝ E) :
    ∃ T : M → ℝ, τ.IsSmoothCauchyTime τ.causality ∞ T ∧ (∀ x, ∃ w, τ.IsFutureTimelike (x := x) (-w) ∧ g.HasGradient T x w) ∧
      ∀ s, (∃ (S : Type v) (_ : TopologicalSpace S) (_ : ChartedSpace K S) (ι : S → M), range ι = T ⁻¹' {s} ∧ IsEmbeddedHypersurface E K ι ∧
        g.IsSpacelikeHypersurface K ι ∧ τ.causality.IsCauchySurface (range ι)) ∧ Nonempty (M ≃ₜ (T ⁻¹' {s} : Set M) × ℝ) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨T, h⟩ := τ.exists_isSmoothCauchyTime (n := ∞) (by exact_mod_cast le_top) le_rfl hg hG
  refine ⟨T, h, h.exists_hasGradient, fun s ↦ ⟨h.level hK s, ?_⟩⟩
  obtain ⟨ψ, -⟩ := τ.exists_isCauchySplitting hG.1 (h.isCauchySurface s)
  exact ⟨ψ.symm⟩

end Smooth

end Lorentz.TimeOrientation
