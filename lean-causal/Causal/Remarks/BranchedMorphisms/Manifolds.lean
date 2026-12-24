import Causal.Remarks.BranchedMorphisms.LocalForm
import Causal.Remarks.BranchedMorphisms.Statement

/-!
# `rem:hypotheses_proposition_prop_gx` holds for `E_{≥0}`-manifolds, branch points included

`rem:hypotheses_proposition_prop_gx` — `ETT.tex:635`, not marked: proved for the paper's models with
their usual causalities. For other causalities satisfying the hypotheses of the proposition it can fail
(`Causal.Remarks.BranchedMorphisms.Counterexample`). Checklist and SCOPE: `Causal.Remarks.BranchedMorphisms`.

> Under the hypotheses of Proposition \ref{prop:GX_sing_espace_temps_topo}, every branched
> $(G,X)$-morphism is a morphism of topological spacetimes.

* `axisApprox_affine` (Minkowski space and an affine plane), `axisApprox_massive` (`E_κ` and its line),
  `axisApprox_e0` (`E₀` and its axis): a causal relation between two points of the bad set is a limit of
  causal relations off it, in every small ball: translate the segment, resp. the line.
* `locMonoAt_of_mem_reg`: an a.e. `(G,X)`-morphism between `E_{≥0}`-manifolds is locally monotone at every
  regular point of its source, its image singular or not (`exists_affine_sing`).
* `locMonoAt`: and at every singular point of its source.
* **`weakMorphism_of_isAEMorphism`**: **every a.e. `(G,X)`-morphism between `E_{≥0}`-manifolds with their
  natural causalities is a weak morphism of topological spacetimes**; if it is open, a strong one
  (`strongMorphism_of_isAEMorphism_of_isOpenMap`); it always is (`Causal.Remarks.BranchedOpen`). No separation, countability or connectedness.
* **`remark_massA`**, **`remarkOpen_massA`**: the remark for the causalities of the paper.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

namespace BranchedMorphisms

universe u v

/-! ### Relations between two bad points are limits of relations off the bad set -/

/-- A causal vector in a convex open set of Minkowski space gives a causal relation of any open set
containing the segment. -/
theorem minkowski_le_of_segment {U : Opens (Minkowski 2)} {p q : Minkowski 2}
    (h : dist p.2 q.2 ≤ q.1 - p.1) (hU : ∀ s ∈ Icc (0 : ℝ) 1, p + s • (q - p) ∈ U) :
    (minkowski 2).le U p q := by
  have hp : p ∈ U := by simpa using hU 0 ⟨le_rfl, zero_le_one⟩
  rcases (dist_nonneg.trans h : 0 ≤ q.1 - p.1).eq_or_lt with h0 | h0
  · have h1 : p.1 = q.1 := by linarith
    have h2 : p.2 = q.2 := dist_le_zero.1 (h.trans h0.symm.le)
    have : p = q := Prod.ext h1 h2
    exact this ▸ (minkowski 2).le_refl hp
  have hT : q.1 - p.1 ≠ 0 := h0.ne'
  refine ⟨by linarith, fun τ => p.2 + ((τ - p.1) / (q.1 - p.1)) • (q.2 - p.2), by simp,
    by simp [div_self hT], fun τ _ τ' _ => ?_, fun τ hτ => ?_⟩
  · rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← sub_div, sub_sub_sub_cancel_right,
      Real.norm_eq_abs, abs_div, abs_of_pos h0, div_mul_eq_mul_div, one_mul, div_le_iff₀ h0]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rwa [← dist_eq_norm, dist_comm]
  · have := hU ((τ - p.1) / (q.1 - p.1)) ⟨div_nonneg (by linarith [hτ.1]) h0.le,
      (div_le_one h0).2 (by linarith [hτ.2])⟩
    have e : ((τ, p.2 + ((τ - p.1) / (q.1 - p.1)) • (q.2 - p.2)) : Minkowski 2) =
        p + ((τ - p.1) / (q.1 - p.1)) • (q - p) := by
      refine Prod.ext ?_ rfl
      show τ = p.1 + (τ - p.1) / (q.1 - p.1) * (q.1 - p.1)
      rw [div_mul_cancel₀ _ hT]; ring
    show ((τ, p.2 + ((τ - p.1) / (q.1 - p.1)) • (q.2 - p.2)) : Minkowski 2) ∈ U
    rw [e]; exact this

theorem isClosed_affine_zero (A : Minkowski 2 →ᵃ[ℝ] ℝ) : IsClosed {v | A v = 0} :=
  isClosed_eq A.continuous_of_finiteDimensional continuous_const

/-- **Minkowski space, the zero set of a non-constant affine function.** -/
theorem axisApprox_affine {A : Minkowski 2 →ᵃ[ℝ] ℝ} (hA : A.linear ≠ 0) (x : Minkowski 2) :
    AxisApprox (minkowski 2) (isClosed_affine_zero A) x := by
  intro O hxO
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 O.isOpen x hxO
  obtain ⟨u, hu⟩ : ∃ u, A.linear u ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (LinearMap.ext h)
  let V : Opens (Minkowski 2) := ⟨Metric.ball x ε, Metric.isOpen_ball⟩
  refine ⟨V, Metric.mem_ball_self hε, hb, fun z₁ h₁ z₂ h₂ hle => ?_⟩
  have hd : dist z₁.2 z₂.2 ≤ z₂.1 - z₁.1 :=
    staticCausality.le_top_iff.1 ((minkowski 2).le_mono le_top hle)
  have hc : ∀ z : Minkowski 2, Tendsto (fun s : ℝ => z + s • u) (𝓝[≠] 0) (𝓝 z) := fun z => by
    have : Continuous fun s : ℝ => z + s • u := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto (b := 𝓝[≠] (0 : ℝ)) (f := fun s : ℝ => (z₁ + s • u, z₂ + s • u))
    ((hc z₁).prodMk_nhds (hc z₂)) ?_
  filter_upwards [(hc z₁).eventually (V.isOpen.mem_nhds ((minkowski 2).le_mem_left hle)),
    (hc z₂).eventually (V.isOpen.mem_nhds ((minkowski 2).le_mem_right hle)), self_mem_nhdsWithin]
    with s hs₁ hs₂ hs
  refine minkowski_le_of_segment ?_ fun r hr => ⟨?_, fun h0 => ?_⟩
  · show dist (z₁.2 + s • u.2) (z₂.2 + s • u.2) ≤ (z₂.1 + s • u.1) - (z₁.1 + s • u.1)
    rw [dist_add_right]; linarith
  · exact (convex_ball x ε).add_smul_sub_mem hs₁ hs₂ hr
  · have h0' : A (z₁ + s • u + r • (z₂ + s • u - (z₁ + s • u))) = 0 := h0
    have e : z₁ + s • u + r • (z₂ + s • u - (z₁ + s • u)) = (s • u + r • (z₂ - z₁)) +ᵥ z₁ := by
      rw [vadd_eq_add, add_sub_add_right_eq_sub]; abel
    have e' : A.linear (z₂ - z₁) = 0 := by
      have := A.linearMap_vsub z₂ z₁
      rw [vsub_eq_sub, vsub_eq_sub, show A z₂ = 0 from h₂, show A z₁ = 0 from h₁, sub_zero] at this
      exact this
    rw [e, A.map_vadd, show A z₁ = 0 from h₁, map_add, map_smul, map_smul, e'] at h0'
    simp only [smul_eq_mul, mul_zero, add_zero, vadd_eq_add] at h0'
    exact (mul_ne_zero hs hu) h0'

section Massive

variable {κ : ℝ} [Fact (0 < κ)]

/-- **`E_κ` and its singular line**, `κ > 0`: translate the line radially. -/
theorem axisApprox_massive {x : Massive κ} (hx : x ∈ singLine κ) :
    AxisApprox (massive κ) (EAlphaGX.isClosed_singLine (α := κ)) x := by
  intro O hxO
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 O.isOpen x hxO
  refine ⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, Metric.mem_ball_self hε, hb,
    fun z₁ h₁ z₂ h₂ hle => ?_⟩
  have hd : dist z₁.2 z₂.2 ≤ z₂.1 - z₁.1 :=
    staticCausality.le_top_iff.1 ((massive κ).le_mono le_top hle)
  have ht : z₁.1 ≤ z₂.1 := by linarith [dist_nonneg (x := z₁.2) (y := z₂.2)]
  have hm₁ : z₁ ∈ Metric.ball x ε := (massive κ).le_mem_left hle
  have hm₂ : z₂ ∈ Metric.ball x ε := (massive κ).le_mem_right hle
  have hc : ∀ z ∈ singLine κ, Tendsto (fun r : ℝ => BPrimeEAlpha.pt κ (z.1, r, 0)) (𝓝[>] 0) (𝓝 z) := by
    intro z hz
    have h1 : Continuous fun r : ℝ => BPrimeEAlpha.pt κ (z.1, r, 0) :=
      BPrimeEAlpha.continuous_pt.comp (by fun_prop)
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [BPrimeEAlpha.pt_zero, show ((z.1, Cone.apex) : Massive κ) = z from Prod.ext rfl hz.symm] at h2
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (f := fun r : ℝ => (BPrimeEAlpha.pt κ (z₁.1, r, 0), BPrimeEAlpha.pt κ (z₂.1, r, 0)))
    ((hc z₁ h₁).prodMk_nhds (hc z₂ h₂)) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hr hrε
  have hr' : (0 : ℝ) < r := hr
  refine ⟨ht, fun _ => Cone.polar (r, ((0 : ℝ) : AddCircle κ)), rfl, rfl, fun _ _ _ _ => by simp,
    fun τ hτ => ⟨?_, fun h0 => ?_⟩⟩
  · refine BPrimeEAlpha.pt_mem_ball hx ?_ hr'.le hrε 0
    have b₁ : dist z₁.1 x.1 < ε :=
      (le_max_left (dist z₁.1 x.1) (dist z₁.2 x.2)).trans_lt hm₁
    have b₂ : dist z₂.1 x.1 < ε :=
      (le_max_left (dist z₂.1 x.1) (dist z₂.2 x.2)).trans_lt hm₂
    rw [Real.dist_eq, abs_lt] at b₁ b₂
    have t₁ : z₁.1 ≤ τ := hτ.1
    have t₂ : τ ≤ z₂.1 := hτ.2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · have h0' : Cone.polar (r, ((0 : ℝ) : AddCircle κ)) = Cone.apex := h0
    have := Cone.rad_eq_zero.2 h0'
    rw [show Cone.rad (Cone.polar (r, ((0 : ℝ) : AddCircle κ))) = r from
      (Cone.rad_mk _).trans (ConePoint.of_r hr'.le _)] at this
    exact hr'.ne' this

end Massive

/-- **`E₀` and its axis**: the lines `r = const` are null. -/
theorem axisApprox_e0 {x : E0} (hx : x ∈ E0.axis) : AxisApprox E0.causality E0.isClosed_axis x := by
  intro O hxO
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 O.isOpen x hxO
  refine ⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, Metric.mem_ball_self hε, hb,
    fun z₁ h₁ z₂ h₂ hle => ?_⟩
  have ht : z₁.1 ≤ z₂.1 := ((E0.le_axis_iff' h₂).1 (E0.le_of_le hle)).2
  have hm₁ : z₁ ∈ Metric.ball x ε := E0.causality.le_mem_left hle
  have hm₂ : z₂ ∈ Metric.ball x ε := E0.causality.le_mem_right hle
  have hc : ∀ z ∈ E0.axis, Tendsto (fun r : ℝ => ((z.1, (r : ℂ)) : E0)) (𝓝[>] 0) (𝓝 z) := by
    intro z hz
    have h1 : Continuous fun r : ℝ => ((z.1, (r : ℂ)) : E0) := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hz' : z.2 = 0 := hz
    rwa [show ((z.1, ((0 : ℝ) : ℂ)) : E0) = z from Prod.ext rfl (by rw [hz']; simp)] at h2
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (f := fun r : ℝ => (((z₁.1, (r : ℂ)) : E0), ((z₂.1, (r : ℂ)) : E0)))
    ((hc z₁ h₁).prodMk_nhds (hc z₂ h₂)) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hr hrε
  have hr' : (0 : ℝ) < r := hr
  have hrε' : r < ε := hrε
  have hrad : ∀ t : ℝ, E0.rad ((t, (r : ℂ)) : E0) = r := fun t => by
    show ‖(r : ℂ)‖ = r
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']
  have hpol : ∀ t : ℝ, E0.Polar ((t, (r : ℂ)) : E0) 0 := fun t => by
    show (r : ℂ) = (E0.rad ((t, (r : ℂ)) : E0) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)
    rw [hrad]; simp
  have hlift : ∀ t : ℝ, E0.lift ((t, (r : ℂ)) : E0) 0 = (2 * t - r, r, 0) := fun t => by
    show E0.btzPaperNull (t, E0.rad ((t, (r : ℂ)) : E0), 0) = _
    rw [hrad]
    simp [E0.btzPaperNull]
  refine E0.cle_of_seg (hpol _) (hpol _) ?_ fun s hs => ?_
  · rw [hlift, hlift]
    exact ⟨by simp; linarith, by simp, by simp⟩
  · have e : E0.seg (E0.lift ((z₁.1, (r : ℂ)) : E0) 0) (E0.lift ((z₂.1, (r : ℂ)) : E0) 0) s =
        E0.lift ((z₁.1 + s * (z₂.1 - z₁.1), (r : ℂ)) : E0) 0 := by
      rw [hlift, hlift, hlift]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [E0.seg]
      ring
    rw [e, E0.unlift_lift (hpol _)]
    refine ⟨?_, fun h0 => ?_⟩
    · have b₁ : dist z₁.1 x.1 < ε :=
      (le_max_left (dist z₁.1 x.1) (dist z₁.2 x.2)).trans_lt hm₁
      have b₂ : dist z₂.1 x.1 < ε :=
      (le_max_left (dist z₂.1 x.1) (dist z₂.2 x.2)).trans_lt hm₂
      rw [Real.dist_eq, abs_lt] at b₁ b₂
      show dist _ x < ε
      rw [E0.dist_axis hx, hrad]
      refine max_lt (abs_lt.2 ⟨?_, ?_⟩) hrε'
      · show -ε < z₁.1 + s * (z₂.1 - z₁.1) - x.1
        nlinarith [mul_nonneg hs.1 (sub_nonneg.2 ht)]
      · show z₁.1 + s * (z₂.1 - z₁.1) - x.1 < ε
        nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 ht)]
    · have : (r : ℂ) = 0 := h0
      exact hr'.ne' (by exact_mod_cast this)

/-! ### `E_{≥0}`-manifolds -/

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]
  {C : Causality M} {C' : Causality N} {f : M → N}

/-- At a singular point of `M`, relations between singular points are limits of relations of the
regular part. -/
theorem axisApprox_sing (hcov : SFALocal.MassACovered M)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) {x : M}
    (hx : x ∈ Sing (Flat.isom 2) (Minkowski 2) M) :
    AxisApprox C (isClosed_sing (Flat.isom 2) (Minkowski 2) M) x := by
  obtain ⟨o, e, he, hxe⟩ := hcov x hx
  have hs : ∀ p ∈ e.source, p ∈ Sing (Flat.isom 2) (Minkowski 2) M →
      e p ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o) := fun p hp hps h =>
    hps ((he.mem_reg_iff hp).2 h)
  have hiso := hC.2.1 o e he
  rcases o with _ | ⟨κ, hκ⟩
  · letI := E0GX.singularGX
    have hs' : ∀ p ∈ e.source, p ∈ Sing (Flat.isom 2) (Minkowski 2) M → e p ∈ E0.axis :=
      fun p hp hps => by rw [← E0GX.sing_eq]; exact hs p hp hps
    exact AxisApprox.of_chartIso (D := E0.causality) hiso _ E0.isClosed_axis hxe hs'
      (axisApprox_e0 (hs' x hxe hx))
  · haveI : Fact (0 < κ) := ⟨hκ⟩
    letI := EAlphaGX.singularGX κ
    have hs' : ∀ p ∈ e.source, p ∈ Sing (Flat.isom 2) (Minkowski 2) M → e p ∈ singLine κ := by
      intro p hp hps
      have h1 : e p ∈ Sing (Flat.isom 2) (Minkowski 2) (Massive κ) := hs p hp hps
      by_cases h2 : κ = 2 * Real.pi
      · subst h2
        rw [EAlphaGX.sing_eq_empty_two_pi] at h1
        exact absurd h1 (notMem_empty _)
      · rwa [EAlphaGX.sing_eq h2] at h1
    exact AxisApprox.of_chartIso (D := massive κ) hiso _ EAlphaGX.isClosed_singLine hxe hs'
      (axisApprox_massive (hs' x hxe hx))

/-- **Regular points of the source**, their image singular or not. -/
theorem locMonoAt_of_mem_reg (hcovM : SFALocal.MassACovered M) (hcovN : SFALocal.MassACovered N)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality)
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) {x : M}
    (hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M) : LocMonoAt C C' f x := by
  have hfc : Continuous f := IsAEMorphismOf.continuous hf
  -- off the preimage of the singular locus `f` is regular
  have hreg : ∀ p ∈ Reg (Flat.isom 2) (Minkowski 2) M, f p ∈ Reg (Flat.isom 2) (Minkowski 2) N →
      LocMonoAt C C' f p := by
    intro p hp hfp U hU
    have hpR : p ∈ regLocus (Flat.isom 2) (Minkowski 2) f := by rw [hf.regLocus_eq]; exact ⟨hp, hfp⟩
    obtain ⟨V, h1, h2, h3, -⟩ := weakMorphism_local_of_isRegularOn Flat.isom_strongMorphism hC.1 hC'.1
      (isRegularOn_regLocusOf _ _ f) hpR U hU
    exact ⟨V, h1, h2, h3⟩
  by_cases hfx : f x ∈ Reg (Flat.isom 2) (Minkowski 2) N
  · exact hreg x hx hfx
  obtain ⟨e, he, hxe⟩ := mem_support.1 hx
  obtain ⟨o, ψ, hψ, hfψ⟩ := hcovN (f x) hfx
  obtain ⟨W, hxW, hWe, A, hA, hZ⟩ := exists_affine_sing hf he hψ hxe hfψ
  have hcl : IsClosed (f ⁻¹' Sing (Flat.isom 2) (Minkowski 2) N) :=
    (isClosed_sing _ _ N).preimage hfc
  have hM := SFALocal.of_isAtlasCausalityDEC25 hcovM hC
  have hN := SFALocal.of_isAtlasCausalityDEC25 hcovN hC'
  refine locMonoAt_of_axisApprox hfc (SFALocal.causallyArcConnected hM.1 hM.2) hcl hxW
    (fun p hp hpZ => hreg p (mem_support.2 ⟨e, he, hWe hp⟩) (not_not.1 hpZ))
    (fun S hS => SingularLocallyClosed.exists_opens_le_of_mem_closure hN.2 (f x) hS) ?_
  -- the approximation, in the chart `e` restricted to `W`
  have hiso : ChartIso C (minkowski 2) (e.restrOpen W W.isOpen) := by
    refine hC.1 _ ((isMaximalAEAtlas_aeAtlas _ _ M).restrOpen_mem he W.isOpen)
  exact AxisApprox.of_chartIso hiso hcl (isClosed_affine_zero A) ⟨hxe, hxW⟩
    (fun p hp hpZ => hZ p hp.2 hpZ) (axisApprox_affine hA _)

/-- **Every point of the source.** -/
theorem locMonoAt (hcovM : SFALocal.MassACovered M) (hcovN : SFALocal.MassACovered N)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality)
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) (x : M) : LocMonoAt C C' f x := by
  by_cases hx : x ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · exact locMonoAt_of_mem_reg hcovM hcovN hC hC' hf hx
  have hM := SFALocal.of_isAtlasCausalityDEC25 hcovM hC
  have hN := SFALocal.of_isAtlasCausalityDEC25 hcovN hC'
  exact locMonoAt_of_axisApprox (IsAEMorphismOf.continuous hf)
    (SFALocal.causallyArcConnected hM.1 hM.2) (isClosed_sing (Flat.isom 2) (Minkowski 2) M)
    (W := ⊤) trivial (fun p _ hp => locMonoAt_of_mem_reg hcovM hcovN hC hC' hf (not_not.1 hp))
    (fun S hS => SingularLocallyClosed.exists_opens_le_of_mem_closure hN.2 (f x) hS)
    (axisApprox_sing hcovM hC hx)

/-- **Every a.e. `(G,X)`-morphism between `E_{≥0}`-manifolds, branch points included, is a weak morphism of
topological spacetimes** for their natural causalities. -/
theorem weakMorphism_of_isAEMorphism (hcovM : SFALocal.MassACovered M)
    (hcovN : SFALocal.MassACovered N)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality)
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) : WeakMorphism C C' f := by
  have hM := SFALocal.of_isAtlasCausalityDEC25 hcovM hC
  have hN := SFALocal.of_isAtlasCausalityDEC25 hcovN hC'
  exact weakMorphism_of_locMonoAt (IsAEMorphismOf.continuous hf)
    (SFALocal.causallyArcConnected hM.1 hM.2) (SFALocal.causallyPlain hN.1 hN.2)
    (SFALocal.pushUp hN.1 hN.2) (IsAEMorphismOf.isPortly_regLocusOf hf).dense
    (fun p hp => ((isRegularOn_regLocusOf _ _ f).isLocalHomeomorphOn.map_nhds_eq hp).ge)
    (locMonoAt hcovM hcovN hC hC' hf)

/-- **Every open a.e. `(G,X)`-morphism between `E_{≥0}`-manifolds, a branched covering for instance, is a
strong morphism.** -/
theorem strongMorphism_of_isAEMorphism_of_isOpenMap (hcovM : SFALocal.MassACovered M)
    (hcovN : SFALocal.MassACovered N)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hC' : IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) massAModelCausality)
    (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f) (ho : IsOpenMap f) : StrongMorphism C C' f :=
  (weakMorphism_of_isAEMorphism hcovM hcovN hC hC' hf).strongMorphism_of_isOpenMap ho

end Manifold

/-- **The remark holds for the causalities of the paper**, weak morphisms. -/
theorem remark_massA : RemarkFor.{u, v} massAModelCausality :=
  fun _ _ _ _ _ _ hM hN _ _ hC hC' _ hf => weakMorphism_of_isAEMorphism hM hN hC hC' hf

/-- **The remark holds for the causalities of the paper**, open maps and strong morphisms. -/
theorem remarkOpen_massA : RemarkOpenFor.{u, v} massAModelCausality :=
  fun _ _ _ _ _ _ hM hN _ _ hC hC' _ hf ho =>
    strongMorphism_of_isAEMorphism_of_isOpenMap hM hN hC hC' hf ho

end BranchedMorphisms

end Causal
