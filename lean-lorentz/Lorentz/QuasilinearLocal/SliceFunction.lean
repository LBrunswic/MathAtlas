import Lorentz.Hypersurface.Basic

/-!
# A local equation of a hypersurface of a vector space, with a given transverse direction

Programme target T-loc-quasilinear-local-development (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Used for « slice coordinates for `S` » in Eperon–Reall–Sbierski 1802.03020, proof of Prop 4.63
(`papers/ers-predictability/legacy/orig/ghd_02_19.tex:843`).

`exists_slice_function`: `S = ι(Sig) ⊆ V` the image of a C^m embedding, `dim S + 1 = dim V`, `n` a vector not tangent to `S` at `ι p`. Near
`ι p` there is a function `f` of class C^m whose zero set is `S`, with `df = 0` on the tangent space of `S` at `ι p` and `df(n) = 1`.

`Lorentz.Metric.IsSpacelikeHypersurface.exists_local_time` gives a C¹ function that vanishes on `S`; here `f` has the class of `S`, and it vanishes
on `S` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type*} [TopologicalSpace Sig] [ChartedSpace K Sig] {m : ℕ∞ω}

/-- **A local equation of an embedded hypersurface**, `n` a transverse vector. -/
theorem exists_slice_function [IsManifold 𝓘(ℝ, K) m Sig] {ι : Sig → V} (hι : IsEmbedding ι) (hm : m ≠ 0)
    (hs : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, V) m ι) (hd : finrank ℝ K + 1 = finrank ℝ V) (p : Sig)
    (hinj : Function.Injective (diffAt V K ι p)) {n : V} (hn : n ∉ LinearMap.range (diffAt V K ι p : K →ₗ[ℝ] V)) :
    ∃ (W : Opens V) (f : V → ℝ), ι p ∈ W ∧ ContDiffOn ℝ m f W ∧ (∀ x ∈ W, f x = 0 ↔ x ∈ range ι) ∧
      (∀ X, fderiv ℝ f (ι p) (diffAt V K ι p X) = 0) ∧ fderiv ℝ f (ι p) n = 1 := by
  haveI : FiniteDimensional ℝ K := .of_injective (diffAt V K ι p : K →ₗ[ℝ] V) hinj
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  set A := diffAt V K ι p with hA
  set φ := chartAt K p with hφ
  have hps : p ∈ φ.source := mem_chart_source K p
  have hAd : HasFDerivAt (ι ∘ φ.symm) A (φ p) := by
    have h1 := (hs.mdifferentiable hm p).hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps, hasFDerivWithinAt_univ] at h1
    exact h1
  -- the map `(t, k) ↦ ι(φ⁻¹ k) + t n`
  let H : ℝ × K → V := fun z ↦ ι (φ.symm z.2) + z.1 • n
  let T : ℝ × K →L[ℝ] V := A.comp (ContinuousLinearMap.snd ℝ ℝ K) + (ContinuousLinearMap.fst ℝ ℝ K).smulRight n
  have hT : ∀ z, T z = A z.2 + z.1 • n := fun z ↦ rfl
  have hTinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    rw [hT] at hz
    have h1 : z.1 = 0 := by
      by_contra h
      refine hn ⟨-(z.1⁻¹) • z.2, ?_⟩
      change A (-(z.1⁻¹) • z.2) = n
      rw [map_smul, eq_neg_of_add_eq_zero_left hz, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h, one_smul]
    rw [h1, zero_smul, add_zero] at hz
    exact Prod.ext h1 (hinj (hz.trans (map_zero A).symm))
  have hdim : finrank ℝ (ℝ × K) = finrank ℝ V := by rw [finrank_prod, finrank_self]; omega
  let L : (ℝ × K) ≃L[ℝ] V := (LinearEquiv.ofInjectiveOfFinrankEq (T : ℝ × K →ₗ[ℝ] V) hTinj hdim).toContinuousLinearEquiv
  have hL : ∀ z, L z = A z.2 + z.1 • n := fun z ↦ rfl
  set V₀ : Set (ℝ × K) := {z | z.2 ∈ φ.target} with hV₀
  have hV₀o : IsOpen V₀ := φ.open_target.preimage continuous_snd
  have hιφ : ContDiffOn ℝ m (ι ∘ φ.symm) φ.target := contMDiffOn_iff_contDiffOn.1
    (hs.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)))
  have hHV : ContDiffOn ℝ m H V₀ :=
    (hιφ.comp contDiff_snd.contDiffOn fun z hz ↦ hz).add (contDiff_fst.smul contDiff_const).contDiffOn
  have hHat : ∀ z ∈ V₀, ContDiffAt ℝ m H z := fun z hz ↦ hHV.contDiffAt (hV₀o.mem_nhds hz)
  set z₀ : ℝ × K := (0, φ p) with hz₀
  have hz₀V : z₀ ∈ V₀ := φ.map_source hps
  have hHz₀ : H z₀ = ι p := by
    change ι (φ.symm (φ p)) + (0 : ℝ) • n = ι p
    rw [φ.left_inv hps, zero_smul, add_zero]
  have hHD : HasFDerivAt H (L : ℝ × K →L[ℝ] V) z₀ :=
    (HasFDerivAt.comp z₀ (g := ι ∘ φ.symm) hAd hasFDerivAt_snd).add (hasFDerivAt_fst.smul_const n)
  -- the open set where the derivative is invertible
  set V₁ : Set (ℝ × K) := V₀ ∩ fderiv ℝ H ⁻¹' range ((↑) : ((ℝ × K) ≃L[ℝ] V) → ℝ × K →L[ℝ] V) with hV₁
  have hV₁o : IsOpen V₁ := (hHV.continuousOn_fderiv_of_isOpen hV₀o
    (ENat.one_le_iff_ne_zero_withTop.2 hm)).isOpen_inter_preimage hV₀o ContinuousLinearEquiv.isOpen
  let Ψ := (hHat _ hz₀V).toOpenPartialHomeomorph H hHD hm
  let Φ := Ψ.restrOpen V₁ hV₁o
  have hΦa : ∀ z, Φ z = H z := fun z ↦ rfl
  have hΦs : ∀ z, z ∈ Φ.source ↔ z ∈ Ψ.source ∧ z ∈ V₁ := fun z ↦ by simp [Φ]
  have hz₀Φ : z₀ ∈ Φ.source :=
    (hΦs _).2 ⟨(hHat _ hz₀V).mem_toOpenPartialHomeomorph_source hHD hm, hz₀V, L, hHD.fderiv.symm⟩
  have hιΦ : ι p ∈ Φ.target := by rw [← hHz₀, ← hΦa]; exact Φ.map_source hz₀Φ
  have hΦι : Φ.symm (ι p) = z₀ := by rw [← hHz₀, ← hΦa]; exact Φ.left_inv hz₀Φ
  have hsymm : ∀ x ∈ Φ.target, ContDiffAt ℝ m Φ.symm x := fun x hx ↦ by
    have h1 := ((hΦs _).1 (Φ.map_target hx)).2
    obtain ⟨L', hL'⟩ := h1.2
    refine Φ.contDiffAt_symm (f₀' := L') hx ?_ (hHat _ h1.1)
    rw [hL']
    exact ((hHat _ h1.1).differentiableAt hm).hasFDerivAt
  have hfd : fderiv ℝ (fun x ↦ (Φ.symm x).1) (ι p) = (ContinuousLinearMap.fst ℝ ℝ K).comp (L.symm : V →L[ℝ] ℝ × K) :=
    (hasFDerivAt_fst.comp (ι p) (Φ.hasFDerivAt_symm (f' := L) hιΦ (by rw [hΦι]; exact hHD))).fderiv
  -- near `ι p`, `S` is the image of `{t = 0}`
  have hnear : {q | q ∈ φ.source ∧ ((0 : ℝ), φ q) ∈ Φ.source} ∈ 𝓝 p := by
    have h1 : ContinuousAt (fun q ↦ ((0 : ℝ), φ q)) p := continuousAt_const.prodMk (φ.continuousAt hps)
    exact inter_mem (φ.open_source.mem_nhds hps) (h1.preimage_mem_nhds (Φ.open_source.mem_nhds hz₀Φ))
  rw [hι.isInducing.nhds_eq_comap] at hnear
  obtain ⟨N, hN, hNs⟩ := hnear
  obtain ⟨N', hN'N, hN'o, hpN'⟩ := mem_nhds_iff.1 hN
  refine ⟨⟨Φ.target ∩ N', Φ.open_target.inter hN'o⟩, fun x ↦ (Φ.symm x).1, ⟨hιΦ, hpN'⟩,
    fun x hx ↦ (contDiff_fst.contDiffAt.comp x (hsymm x hx.1)).contDiffWithinAt, fun x hx ↦ ⟨fun h0 ↦ ?_, ?_⟩, fun X ↦ ?_, ?_⟩
  · refine ⟨φ.symm (Φ.symm x).2, ?_⟩
    have h1 : H (Φ.symm x) = x := Φ.right_inv hx.1
    have h2 : H (Φ.symm x) = ι (φ.symm (Φ.symm x).2) + (Φ.symm x).1 • n := rfl
    have h0' : (Φ.symm x).1 = 0 := h0
    rw [h0', zero_smul, add_zero] at h2
    exact h2.symm.trans h1
  · rintro ⟨q, rfl⟩
    obtain ⟨h1, h2⟩ := hNs (hN'N hx.2 : q ∈ ι ⁻¹' N)
    have h3 : Φ ((0 : ℝ), φ q) = ι q := by
      change ι (φ.symm (φ q)) + (0 : ℝ) • n = ι q
      rw [φ.left_inv h1, zero_smul, add_zero]
    change (Φ.symm (ι q)).1 = 0
    rw [← h3, Φ.left_inv h2]
  · rw [hfd]
    have h1 : A X = L (0, X) := by rw [hL]; simp
    change (L.symm (A X)).1 = 0
    rw [h1, L.symm_apply_apply]
  · rw [hfd]
    have h1 : n = L (1, 0) := by rw [hL]; simp
    change (L.symm n).1 = 1
    rw [h1, L.symm_apply_apply]

end Lorentz
