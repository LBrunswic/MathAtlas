import Lorentz.OsgoodDuality.Main
import Lorentz.OsgoodWavesN.Local
import Lorentz.OsgoodWavesN.Equation

/-!
# In every dimension, if the metric satisfies Osgood's condition along one time-like direction, the closed light cones dominate the wave equation in `H¹`

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.** See `Lorentz.OsgoodWavesN` for the statements and the scope.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace OsgoodWavesN

universe u v

/-- **The estimate**, `OsgoodDuality.ae_eq_zero`. -/
theorem osgoodEstimate : OsgoodEstimate := fun _ hm hO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT hc hτ hJ hG hw hW hsol hlim ↦
  OsgoodDuality.ae_eq_zero hm hO hT hc hτ hJ hG hw hW hsol hlim

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-! ### On a vector space -/

/-- **Uniqueness across a space-like hypersurface, for the functions of `H¹`**, for a continuous metric with coefficients `G` near `p`, which along one time-like vector `T` has the modulus `C ω`, `∫₀ ds/ω = ∞`. `dφ_p = l` is positive on the
causal vectors on the side of a time-like vector `T₀`. If `u = 0` almost everywhere where `φ < φ(p)`, near `p`, then `u = 0` almost everywhere near `p`. -/
theorem WaveNear.eventually_eq_zero {G : E → E →L[ℝ] E →L[ℝ] ℝ} {O : Set E} {u : E → ℝ} {p : E} (hO : O ∈ 𝓝 p) (hG : ContinuousOn G O) (hL : ∀ x ∈ O, IsLorentzForm (G x))
    {T : E} (hT : G p T T < 0) {ω : ℝ → ℝ} (hω : IsModulus ω) (hOs : Osgood ω) {C : ℝ} (hGω : ∀ y ∈ O, ∀ r : ℝ, y + r • T ∈ O → ∀ v w : E, |G (y + r • T) v w - G y v w| ≤ C * ω |r| * ‖v‖ * ‖w‖)
    (hu : WaveNear G u p) {T₀ : E} (hT₀ : G p T₀ T₀ < 0) {l : E →L[ℝ] ℝ} (hl : ∀ z : E, z ≠ 0 → G p z z ≤ 0 → G p T₀ z < 0 → 0 < l z) {φ : E → ℝ} (hφ : HasFDerivAt φ l p)
    (h0 : ∀ᶠ x in 𝓝 p ⊓ ae (Measure.addHaar : Measure E), φ x < φ p → u x = 0) : ∀ᶠ x in 𝓝 p ⊓ ae (Measure.addHaar : Measure E), u x = 0 := by
  obtain ⟨W, D, hW, hpW, hw⟩ := hu
  have hpO : p ∈ O := mem_of_mem_nhds hO
  obtain ⟨N, hN, hNae⟩ := Causal.PdeNegative.eventually_nhds_inf_ae_iff.1 h0
  obtain ⟨K, t, ht, hK⟩ := (contDiffAt_fluxOp (hL p hpO)).exists_lipschitzOnWith
  have htp : G ⁻¹' t ∈ 𝓝 p := (hG.continuousAt hO) ht
  obtain ⟨S, hS, hSo, hpS⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (hW.mem_nhds hpW) hN) (inter_mem htp hO))
  have hSO : S ⊆ O := fun x hx ↦ (hS hx).2.2
  -- `l` is not zero on `T`
  have hT0 : T ≠ 0 := by rintro rfl; simp at hT
  have hlT : l T ≠ 0 := by
    rcases lt_trichotomy (G p T₀ T) 0 with h1 | h1 | h1
    · exact (hl T hT0 hT.le h1).ne'
    · exact absurd hT (not_lt.2 ((hL p hpO).pos_of_orthogonal hT₀ h1 hT0).le)
    · have h2 := hl (-T) (neg_ne_zero.2 hT0) (by simpa using hT.le) (by simpa using h1)
      rw [map_neg] at h2
      exact (neg_pos.1 h2).ne
  have hmod : ∀ y ∈ S, ∀ r : ℝ, y + r • T ∈ S → ‖fluxOp (G (y + r • T)) - fluxOp (G y)‖ ≤ K * |C| * ω |r| := fun y hy r hr ↦ by
    have h1 := hK.dist_le_mul _ (hS hr).2.1 _ (hS hy).2.1
    rw [dist_eq_norm, dist_eq_norm] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    have h3 : 0 ≤ |C| * ω |r| := mul_nonneg (abs_nonneg _) (hω.nonneg (abs_nonneg _))
    refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ h3 fun v ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_) K.2
    have h2 := hGω y (hSO hy) r (hSO hr) v w
    rw [Real.norm_eq_abs]
    refine h2.trans ?_
    have h4 : C * ω |r| ≤ |C| * ω |r| := mul_le_mul_of_nonneg_right (le_abs_self C) (hω.nonneg (abs_nonneg _))
    gcongr
  obtain ⟨N', hN', hae⟩ := exists_ae_eq_zero_of_isWeakOn osgoodEstimate hSo hpS (hw.mono fun x hx ↦ (hS hx).1.1) ((continuousOn_fluxOp hG hL).mono hSO) (fun x hx α β ↦ fluxOp_symm (hL x (hSO hx)) α β) hlT
    (fluxOp_neg (hL p hpO) hT₀ hl) (fun b hb hb0 ↦ fluxOp_pos (hL p hpO) hT hb hb0) hω hOs (C := K * |C|) hmod hφ (hNae.mono fun x hx hxS ↦ hx (hS hxS).1.2)
  exact Causal.PdeNegative.eventually_nhds_inf_ae_iff.2 ⟨N', hN', hae⟩

/-! ### On a manifold -/

section Manifold

variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [MeasurableSpace M] {μ : Measure M} {g : Metric E M} {u : M → ℝ}

open Causal (Equation UniqueAcross UniqueAcrossUp UniqueAcrossDown IncAt dAt zeroExt zeroExt_of_mem)

/-- **The local step**, for the two directions of time (`s = ±1`). -/
theorem wave_aeEqNear (τ : TimeOrientation g) (hμ : IsLebesgueClass (E := E) μ) (hu : (waveEquation g).IsSolution u) {V : Opens M} {v : V → ℝ} (hv : v ∈ (waveEquation g).Sol V) {p : M} (hp : p ∈ V)
    (hg : ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω p) {φ : M → ℝ} (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) φ V) (hinc : IncAt τ.conePair.causal φ p) {s : ℝ} (hs : |s| = 1)
    (hvu : ∀ᵐ z ∂μ, ∀ hz : z ∈ V, s * φ z < s * φ p → v ⟨z, hz⟩ = u z) : ∀ᶠ z in 𝓝 p ⊓ ae μ, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z := by
  obtain ⟨ω, hω, hOs, e, hem, hps, T, hT, C, N, hN, hC⟩ := hg
  have hpt : e p ∈ e.target := e.map_source hps
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have ht : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    have := e.continuousAt_symm hpt
    rwa [ContinuousAt, e.left_inv hps] at this
  obtain ⟨W, D, hW, hpW, h1⟩ := waveNear_of_maximalAtlas (hv p hp) hem hps
  obtain ⟨W', D', hW', hpW', h2⟩ := waveNear_of_maximalAtlas (waveEquation_isSolution_iff.1 hu p) hem hps
  have hG := g.continuousOn_coordIn hem
  have hL : ∀ y ∈ e.target, IsLorentzForm (g.coordIn e y) := fun y hy ↦ g.isLorentzForm_coordIn hem hy
  -- the difference
  have hd : WaveNear (g.coordIn e) (fun y ↦ (zeroExt V v ∘ e.symm) y - (u ∘ e.symm) y) (e p) := by
    have hsub : (W ∩ W') ∩ e.target ⊆ W := fun x hx ↦ hx.1.1
    have hsub' : (W ∩ W') ∩ e.target ⊆ W' := fun x hx ↦ hx.1.2
    exact ⟨_, _, (hW.inter hW').inter e.open_target, ⟨⟨hpW, hpW'⟩, hpt⟩, (h1.mono hsub).sub ((continuousOn_fluxOp hG hL).mono inter_subset_right) (h2.mono hsub')⟩
  -- the differential of `φ` in the chart
  have hφp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 φ p := (hφ.contMDiffAt (V.isOpen.mem_nhds hp)).of_le (by norm_cast)
  have hφe : DifferentiableAt ℝ (φ ∘ e.symm) (e p) := by
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 (φ ∘ e.symm) (e p) := ContMDiffAt.comp (e p) (by rwa [e.left_inv hps]) (contMDiffAt_symm_of_mem_maximalAtlas hem hpt)
    exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt one_ne_zero
  set l := fderiv ℝ (φ ∘ e.symm) (e p) with hldef
  have hlz : ∀ z : TangentSpace 𝓘(ℝ, E) p, l (Metric.dchart e p z) = dAt φ (⟨p, z⟩ : TangentBundle 𝓘(ℝ, E) M) := fun z ↦ by
    have h3 : φ =ᶠ[𝓝 p] (φ ∘ e.symm) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hps] with x hx
      simp only [Function.comp_apply, e.left_inv hx]
    have h4 := mfderiv_comp p (hφe.mdifferentiableAt) ((Metric.mdifferentiable_of_mem_maximalAtlas hem).mdifferentiableAt hps)
    rw [← h3.mfderiv_eq, mfderiv_eq_fderiv] at h4
    exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L z) h4).symm
  set T₀ := Metric.dchart e p (s • τ.field p) with hTdef
  have hval : ∀ z z' : TangentSpace 𝓘(ℝ, E) p, g.coordIn e (e p) (Metric.dchart e p z) (Metric.dchart e p z') = g.val p z z' := fun z z' ↦ (g.val_eq_coordIn hem hps z z').symm
  have hT₀ : g.coordIn e (e p) T₀ T₀ < 0 := by
    rw [hTdef, hval]
    simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, hss, one_mul]
    exact τ.timelike p
  have key := hd.eventually_eq_zero (inter_mem hN (e.open_target.mem_nhds hpt)) (hG.mono inter_subset_right) (fun y hy ↦ hL y hy.2) hT hω hOs (C := C) (fun y hy r hr ↦ hC y hy.1 r hr.1) hT₀
    (l := s • l) (φ := fun y ↦ s * (φ ∘ e.symm) y) (fun z hz0 hz1 hz2 ↦ ?_) (hφe.hasFDerivAt.const_mul s) ?_
  · rw [hμ.eventually_iff hem hps]
    filter_upwards [key] with y hy hyV
    have h3 : zeroExt V v (e.symm y) - u (e.symm y) = 0 := hy
    rw [zeroExt_of_mem hyV] at h3
    exact sub_eq_zero.1 h3
  · obtain ⟨z', rfl⟩ := (Metric.isInvertible_dchart hem hps).bijective.2 z
    have hz' : z' ≠ 0 := fun h ↦ hz0 (by rw [h, map_zero])
    have hz1 : g.form p z' z' ≤ 0 := (hval z' z').symm.trans_le hz1
    have hz2 : s * g.form p (τ.field p) z' < 0 := by
      have h5 : g.form p (s • τ.field p : E) z' < 0 := (hval _ z').symm.trans_lt hz2
      have h6 : ∀ X : E, g.form p (s • X) z' = s * g.form p X z' := fun X ↦ by rw [map_smul, smul_apply, smul_eq_mul]
      exact (h6 _).symm.trans_lt h5
    have h3 : τ.IsFutureCausal (x := p) (s • z' : E) := by
      refine ⟨⟨smul_ne_zero (fun h ↦ by simp [h] at hs) hz', ?_⟩, ?_⟩
      · change g.form p (s • z') (s • z') ≤ 0
        rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, hss, one_mul]
        exact hz1
      · change g.form p (τ.field p) (s • z') < 0
        exact (map_smul (g.form p (τ.field p)) s z').trans_lt hz2
    have h4 : 0 < l (Metric.dchart e p (s • z')) := (hinc _ h3).trans_eq (hlz _).symm
    rwa [map_smul, map_smul] at h4
  · have h4 := (hμ.eventually_iff hem hps (P := fun z ↦ ∀ hz : z ∈ V, s * φ z < s * φ p → v ⟨z, hz⟩ = u z)).1 (mem_inf_of_right hvu)
    filter_upwards [h4, mem_inf_of_left (ht.eventually (V.isOpen.mem_nhds hp))] with y hy hyV h3
    simp only [Function.comp_apply, e.left_inv hps] at h3 ⊢
    rw [zeroExt_of_mem hyV, hy hyV h3, sub_self]

/-- **The solutions in `H¹_loc` are unique across the space-like hypersurfaces, modulo null sets**, if near each point the metric has, along one time-like direction, a modulus of continuity which satisfies Osgood's condition. -/
theorem waveEquation_uniqueAcrossAE (τ : TimeOrientation g) (hμ : IsLebesgueClass (E := E) μ) (hg : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) (hu : (waveEquation g).IsSolution u) :
    UniqueAcrossAE τ.conePair.causal (waveEquation g) μ u :=
  ⟨fun _ p hp _ hv _ hφ hinc hvu ↦ wave_aeEqNear τ hμ hu hv hp (hg p) hφ hinc (s := 1) abs_one (hvu.mono fun z hz hzV h ↦ hz hzV (by simpa using h)),
    fun _ p hp _ hv _ hφ hinc hvu ↦ wave_aeEqNear τ hμ hu hv hp (hg p) hφ hinc (s := -1) (by simp) (hvu.mono fun z hz hzV h ↦ hz hzV (by simpa using h))⟩

variable [IsManifold 𝓘(ℝ, E) ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]

/-- **In every dimension, for a continuous metric which near each point has, along one time-like direction, a modulus of continuity `C ω` with `∫₀ ds/ω = ∞`, the closed light cones dominate `∂_i (√|g| g^{ij} ∂_j u) = 0` among the functions of
`H¹_loc`, modulo null sets**: by the past and by the future. The hypothesis is that of `coneCausality_pushUp_of_osgood`; `C`, `ω`, the direction and the chart may depend on the point. -/
theorem coneCausality_dominatesAE_of_osgood (τ : TimeOrientation g) (hμ : IsLebesgueClass (E := E) μ) (hg : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) :
    DominatesEquationAE τ.coneCausality (waveEquation g) μ := fun _ hu ↦ (waveEquation_uniqueAcrossAE τ hμ hg hu).dominatesAE τ.conePair_isRegularCone

end Manifold

end OsgoodWavesN

end Lorentz
