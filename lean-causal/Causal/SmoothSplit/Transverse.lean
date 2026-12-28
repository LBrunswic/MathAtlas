import Causal.SmoothSplit.Level

/-!
# The flow of a smooth field and a transverse surface

Programme target T-loc-singular-cbg-smooth (no model, no causality). No label of ETT is certified.

* `contMDiffAt_of_implicit`: a continuous function `θ` with `G (y, θ y)` constant is smooth where `∂G/∂t ≠ 0`; the implicit function theorem of mathlib, on a manifold.
* **`exists_diffeomorph_of_transverse`**: `Σ` is a smooth level of a function on `N`, `N` is an open part of `M`, and a complete smooth flow of `M` is transverse to `Σ`. If `(x, t) ↦ Φ t x` is a homeomorphism `Σ × ℝ → M`, it is a diffeomorphism.
  `Causal.SmoothSplit.exists_diffeomorph` is the case of a function on all of `M` which grows at unit speed along the flow.

## SCOPE (disclosed)

* The homeomorphism is a hypothesis: transversality does not give it.
* `Causal.SmoothSplit.exists_diffeomorph` is not derived from this one: there the time function gives the homeomorphism too.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v w

namespace SmoothSplit

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {M : Type v} [TopologicalSpace M] [ChartedSpace (ℝ × F) M] [IsManifold 𝓘(ℝ, ℝ × F) ∞ M]
  {N : Type w} [TopologicalSpace N] [ChartedSpace (ℝ × F) N] [IsManifold 𝓘(ℝ, ℝ × F) ∞ N]
  {T : N → ℝ} {s : ℝ}

/-- **An implicit time is smooth**: a continuous `θ` with `G (y, θ y)` constant, `G` smooth near the graph with a non-zero derivative in the time. -/
theorem contMDiffAt_of_implicit {G : M × ℝ → ℝ} {θ : M → ℝ} {y₀ : M} {c : ℝ} (hθ : ContinuousAt θ y₀)
    (hG : ContMDiffAt (𝓘(ℝ, ℝ × F).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G (y₀, θ y₀)) (hc : ∀ᶠ y in 𝓝 y₀, G (y, θ y) = c)
    {d : ℝ} (hd : d ≠ 0) (hder : HasDerivAt (fun t ↦ G (y₀, t)) d (θ y₀)) : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ) ∞ θ y₀ := by
  set e := chartAt (ℝ × F) y₀ with he
  have hy₀ : y₀ ∈ e.source := mem_chart_source _ _
  have hz₀ : e y₀ ∈ e.target := e.map_source hy₀
  have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × F) ∞ M := IsManifold.chart_mem_maximalAtlas y₀
  let g : (ℝ × F) × ℝ → ℝ := fun q ↦ G (e.symm q.1, q.2)
  have hg : ContDiffAt ℝ ∞ g (e y₀, θ y₀) := by
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 : ContMDiffAt 𝓘(ℝ, (ℝ × F) × ℝ) (𝓘(ℝ, ℝ × F).prod 𝓘(ℝ, ℝ)) ∞ (fun q : (ℝ × F) × ℝ ↦ (e.symm q.1, q.2)) (e y₀, θ y₀) :=
      (ContMDiffAt.comp (g := e.symm) (e y₀, θ y₀) (contMDiffAt_symm_of_mem_maximalAtlas hem hz₀) contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt
    refine ContMDiffAt.comp (g := G) _ ?_ h1
    simpa [e.left_inv hy₀] using hG
  have hgder : fderiv ℝ g (e y₀, θ y₀) (0, 1) = d := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((e y₀, t) : (ℝ × F) × ℝ)) (0, 1) (θ y₀) := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := HasFDerivAt.comp_hasDerivAt (θ y₀) (hg.differentiableAt (by simp)).hasFDerivAt h1
    refine h2.unique (hder.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_))
    change G (e.symm (e y₀), t) = _
    rw [e.left_inv hy₀]
  have hinv : (fderiv ℝ g (e y₀, θ y₀) ∘L .inr ℝ (ℝ × F) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd), ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    simp [hgder]
  have hθe : Tendsto (fun z ↦ (z, θ (e.symm z))) (𝓝 (e y₀)) (𝓝 (e y₀, θ y₀)) := by
    refine tendsto_id.prodMk_nhds ?_
    have h1 : ContinuousAt (θ ∘ e.symm) (e y₀) := ContinuousAt.comp (by rwa [e.left_inv hy₀]) (e.continuousAt_symm hz₀)
    simpa [ContinuousAt, Function.comp_def, e.left_inv hy₀] using h1
  have hsymm : Tendsto e.symm (𝓝 (e y₀)) (𝓝 y₀) := by simpa [e.left_inv hy₀] using (e.continuousAt_symm hz₀).tendsto
  have hloc : ∀ᶠ z in 𝓝 (e y₀), hg.implicitFunction (by simp) hinv z = θ (e.symm z) := by
    filter_upwards [hθe.eventually (hg.eventually_apply_eq_iff_implicitFunction (by simp) hinv), hsymm.eventually hc] with z h1 h2
    refine h1.1 ?_
    have h3 : g (e y₀, θ y₀) = c := by
      change G (e.symm (e y₀), θ y₀) = c
      rw [e.left_inv hy₀]; exact hc.self_of_nhds
    exact h2.trans h3.symm
  have h1 : ContDiffAt ℝ ∞ (hg.implicitFunction (by simp) hinv) (e y₀) := hg.contDiffAt_implicitFunction (by simp) hinv
  refine (ContMDiffAt.comp (g := hg.implicitFunction (by simp) hinv) y₀ h1.contMDiffAt (contMDiffAt_of_mem_maximalAtlas hem hy₀)).congr_of_eventuallyEq ?_
  filter_upwards [(e.continuousAt hy₀).eventually hloc, e.open_source.mem_nhds hy₀] with y h2 h3
  change θ y = hg.implicitFunction _ hinv (e y)
  rw [h2, e.left_inv h3]

omit [IsManifold 𝓘(ℝ, ℝ × F) ∞ N] in
/-- **The splitting along a transverse surface**: `σ` identifies an open part of `M` with `N`, `Σ = T⁻¹(s)` is a smooth level in `N`, the flow `Φ` of `w` is transverse to its image and `(x, t) ↦ Φ t (σ⁻¹ x)` is a homeomorphism `Σ × ℝ → M`.
Then it is a diffeomorphism. -/
theorem exists_diffeomorph_of_transverse (hT : HasSlices F T s) (hTs : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ) ∞ T) {σ : OpenPartialHomeomorph M N} (hσt : σ.target = univ)
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) ∞ σ σ.source) (hσs : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) ∞ σ.symm)
    {w : (x : M) → TangentSpace 𝓘(ℝ, ℝ × F) x} {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ a b x, Φ (a + b) x = Φ a (Φ b x))
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) w) (hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × F)) 𝓘(ℝ, ℝ × F) ∞ (fun p : ℝ × M ↦ Φ p.1 p.2))
    (htr : ∀ x ∈ T ⁻¹' {s}, dAt (T ∘ σ) (⟨σ.symm x, w (σ.symm x)⟩ : TangentBundle 𝓘(ℝ, ℝ × F) M) ≠ 0)
    (ψ : (T ⁻¹' {s} : Set N) × ℝ ≃ₜ M) (hψ : ∀ (x : (T ⁻¹' {s} : Set N)) (t : ℝ), ψ (x, t) = Φ t (σ.symm x)) :
    letI := levelStructure hT
    ∃ ψ' : Diffeomorph (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × F) ((T ⁻¹' {s} : Set N) × ℝ) M ∞, ∀ q, ψ' q = ψ q := by
  letI := levelStructure hT
  let θ : M → ℝ := fun y ↦ (ψ.symm y).2
  let p : M → (T ⁻¹' {s} : Set N) := fun y ↦ (ψ.symm y).1
  have hθc : Continuous θ := continuous_snd.comp ψ.symm.continuous
  have hmem : ∀ x : N, σ.symm x ∈ σ.source := fun x ↦ σ.map_target (by rw [hσt]; trivial)
  have hback : ∀ y, Φ (-θ y) y = σ.symm (p y) := fun y ↦ by
    have h1 : Φ (θ y) (σ.symm (p y)) = y := by rw [← hψ]; exact ψ.apply_symm_apply y
    have h2 := hadd (-θ y) (θ y) (σ.symm (p y))
    rw [h1, neg_add_cancel, h0] at h2
    exact h2.symm
  have hσat : ∀ x : N, ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) ∞ σ (σ.symm x) := fun x ↦ (hσ _ (hmem x)).contMDiffAt (σ.open_source.mem_nhds (hmem x))
  have hθ : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ) ∞ θ := fun y₀ ↦ by
    have hx₀ := hback y₀
    refine contMDiffAt_of_implicit (G := fun q : M × ℝ ↦ (T ∘ σ) (Φ (-q.2) q.1)) (c := s) hθc.continuousAt ?_ (Eventually.of_forall fun y ↦ ?_)
      (neg_ne_zero.2 (htr (p y₀) (p y₀).2)) ?_
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ × F).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × F) ∞ (fun q : M × ℝ ↦ Φ (-q.2) q.1) (y₀, θ y₀) :=
        ContMDiffAt.comp (g := fun p : ℝ × M ↦ Φ p.1 p.2) (y₀, θ y₀) (hsm _) (contMDiff_snd.neg.prodMk contMDiff_fst).contMDiffAt
      refine ContMDiffAt.comp (g := T ∘ σ) _ ?_ h1
      change ContMDiffAt _ _ _ _ (Φ (-θ y₀) y₀)
      rw [hx₀]
      exact (hTs _).comp _ (hσat _)
    · change T (σ (Φ (-θ y) y)) = s
      rw [hback, σ.right_inv (by rw [hσt]; trivial)]
      exact (p y).2
    · -- the derivative in the time
      set x₀ := σ.symm (p y₀) with hx₀'
      have hTσ : MDifferentiableAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ) (T ∘ σ) (Φ 0 x₀) := by
        rw [h0]; exact ((hTs _).comp _ (hσat _)).mdifferentiableAt (by simp)
      have h2 : HasDerivAt (fun r ↦ (T ∘ σ) (Φ r x₀)) (dAt (T ∘ σ) (⟨x₀, w x₀⟩ : TangentBundle 𝓘(ℝ, ℝ × F) M)) 0 := by
        have h1 := hasDerivAt_of_comp_smulRight' (F := ℝ × F) (L := (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ) (T ∘ σ) (Φ 0 x₀) : ℝ × F →L[ℝ] ℝ)) (u := (w (Φ 0 x₀) : ℝ × F))
          (HasMFDerivAt.comp 0 hTσ.hasMFDerivAt (hΦ x₀ 0)).hasFDerivAt
        exact h1.congr_deriv (congrArg (fun y ↦ dAt (T ∘ σ) (⟨y, w y⟩ : TangentBundle 𝓘(ℝ, ℝ × F) M)) (h0 x₀))
      have h4 : HasDerivAt (fun t : ℝ ↦ θ y₀ - t) (-1) (θ y₀) := by simpa using (hasDerivAt_id (θ y₀)).const_sub (θ y₀)
      have h5 := HasDerivAt.comp (θ y₀) (h := fun t ↦ θ y₀ - t) (by simpa using h2) h4
      rw [mul_neg_one] at h5
      refine h5.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      change T (σ (Φ (-t) y₀)) = T (σ (Φ (θ y₀ - t) x₀))
      rw [← hx₀, ← hadd]; congr 3; ring
  have hp : ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ, F) ∞ p := fun y ↦ contMDiffAt_of_val hT (by
    have h1 : (fun z ↦ (p z : N)) = fun z ↦ σ (Φ (-θ z) z) := by
      funext z; rw [hback, σ.right_inv (by rw [hσt]; trivial)]
    rw [h1]
    refine ContMDiffAt.comp (g := σ) y ?_ (ContMDiffAt.comp (g := fun p : ℝ × M ↦ Φ p.1 p.2) y (hsm _) (hθ.neg.prodMk contMDiff_id).contMDiffAt)
    rw [hback]; exact hσat _)
  refine ⟨{ toEquiv := ψ.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := hp.prodMk hθ }, fun _ ↦ rfl⟩
  have h1 : (ψ : (T ⁻¹' {s} : Set N) × ℝ → M) = fun q ↦ Φ q.2 (σ.symm q.1) := funext fun q ↦ hψ q.1 q.2
  change ContMDiff _ _ _ (ψ : (T ⁻¹' {s} : Set N) × ℝ → M)
  rw [h1]
  exact hsm.comp (contMDiff_snd.prodMk (hσs.comp ((contMDiff_val hT).comp contMDiff_fst)))

end SmoothSplit

end Causal
