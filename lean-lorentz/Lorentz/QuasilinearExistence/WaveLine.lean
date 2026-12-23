import Lorentz.QuasilinearExistence.Theorems

/-!
# Local existence, proved: the wave equation in the plane

Programme target T-loc-quasilinear-existence (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**

For `-∂_t² u + ∂_x² u = 0` on `ℝ × ℝ`, `g(u, du) = m`, the hypothesis of the theorems of `Theorems` is proved, so nothing is left:

* `waveLine_hasLocalSolutions`: all smooth data on every spacelike embedded curve have a local solution near each point, `u = A(t + x) + B(t - x)`.
* `waveLine_localExistence`: `LocalExistence (waveG ℝ) 0`. So the named hypothesis is satisfiable, by an equation in the dimension `1 + 1`.
* `waveLine_exists_isGHD`: Theorem 4.75 with no hypothesis; `waveLine_ers_theorem_4_79`, `waveLine_ers_theorem_4_80`: Theorems 4.79, 4.80 with no hypothesis but the printed ones.

**The proof.** Along `S`, `γ(s)`, the two coordinates `y = t + x` and `z = t - x` have non-zero derivatives, `y' z' = t'² - x'² < 0`. So `s` is a smooth function of `y`, and of
`z`. Take `A'(y(s)) = α₀(1, 1)/2` and `B'(z(s)) = α₀(1, -1)/2`. Then `du = α₀` on `S`, and `u = f₀` by integration, `d f₀ = α₀` on `S`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the data: `WaveData (waveG ℝ) K Sig` | ✓ any; `S` need not be connected here |
| `F = 0` | the case treated |

## SCOPE (disclosed)

* A linear equation, one space dimension. For a nonlinear equation, or in higher dimension, `LocalExistence` is not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear

universe v w

/-! ### One variable -/

/-- A function smooth on a neighbourhood of `y₀` is, near `y₀`, the derivative of a function smooth on `ℝ`. -/
theorem exists_smooth_primitive {h : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) (hh : ContDiffOn ℝ ∞ h O) {y₀ : ℝ} (hy : y₀ ∈ O) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ∀ᶠ y in 𝓝 y₀, deriv A y = h y := by
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO y₀ hy
  let χ : ContDiffBump y₀ := ⟨R / 3, R / 2, by positivity, by linarith⟩
  have hsub : tsupport χ ⊆ O := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show R / 2 < R by linarith)).trans hRO
  have hk : ContDiff ℝ ∞ fun y ↦ χ y * h y := by
    refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hyO : y ∈ O
    · exact χ.contDiff.contDiffAt.mul (hh.contDiffAt (hO.mem_nhds hyO))
    · have : (fun y ↦ χ y * h y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h ↦ hyO (hsub h)] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hd : ∀ y, HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, χ t * h t) (χ y * h y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hk.continuous.intervalIntegrable _ _)
      (hk.continuous.stronglyMeasurableAtFilter _ _) hk.continuous.continuousAt
  have hd' : deriv (fun y ↦ ∫ t in (0 : ℝ)..y, χ t * h t) = fun y ↦ χ y * h y := funext fun y ↦ (hd y).deriv
  refine ⟨_, contDiff_infty_iff_deriv.2 ⟨fun y ↦ (hd y).differentiableAt, by rw [hd']; exact hk⟩, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  rw [hd']
  change χ y * h y = h y
  rw [hy]; simp

/-- `β` and `y` are smooth near `0`, `y'(0) ≠ 0`. There is `A`, smooth on `ℝ`, with `A'(y(s)) = β(s)` for `s` near `0`. -/
theorem exists_primitive_along {β y : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) (hβ : ContDiffOn ℝ ∞ β J) (hy : ContDiffOn ℝ ∞ y J)
    (hd : deriv y 0 ≠ 0) : ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ∀ᶠ s in 𝓝 0, deriv A (y s) = β s := by
  have hy' : ContDiffOn ℝ ∞ (deriv y) J := ((contDiffOn_infty_iff_deriv_of_isOpen hJ).1 hy).2
  -- `J'`, where `y' ≠ 0`
  have hJ' : IsOpen (J ∩ deriv y ⁻¹' {0}ᶜ) := hy'.continuousOn.isOpen_inter_preimage hJ isOpen_compl_singleton
  have hat : ∀ s ∈ J, ContDiffAt ℝ ∞ y s := fun s hs ↦ hy.contDiffAt (hJ.mem_nhds hs)
  have hds : ∀ s ∈ J, HasDerivAt y (deriv y s) s := fun s hs ↦ ((hat s hs).differentiableAt (by simp)).hasDerivAt
  have hst : HasStrictFDerivAt y ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd)) : ℝ →L[ℝ] ℝ) 0 := by
    refine ((hat 0 h0).hasStrictDerivAt' (hds 0 h0) (by simp)).hasStrictFDerivAt.congr_fderiv ?_
    ext; simp
  let e := hst.toOpenPartialHomeomorph y
  have he : ∀ s, e s = y s := fun s ↦ rfl
  have h0e : (0 : ℝ) ∈ e.source := hst.mem_toOpenPartialHomeomorph_source
  let O : Set ℝ := e.target ∩ e.symm ⁻¹' (J ∩ deriv y ⁻¹' {0}ᶜ)
  have hO : IsOpen O := e.isOpen_inter_preimage_symm hJ'
  have hsm : ContDiffOn ℝ ∞ e.symm O := fun Y hY ↦ by
    have hs := hY.2
    refine (e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hs.2)) hY.1 ?_ (hat _ hs.1)).contDiffWithinAt
    refine (hds _ hs.1).hasFDerivAt.congr_fderiv ?_
    ext; simp
  have hβe : ContDiffOn ℝ ∞ (fun Y ↦ β (e.symm Y)) O := hβ.comp hsm fun Y (hY : Y ∈ O) ↦ hY.2.1
  have h0O : y 0 ∈ O := ⟨e.map_source h0e, by
    change e.symm (e 0) ∈ J ∩ deriv y ⁻¹' {0}ᶜ
    rw [e.left_inv h0e]; exact ⟨h0, hd⟩⟩
  obtain ⟨A, hA, hA'⟩ := exists_smooth_primitive hO hβe h0O
  refine ⟨A, hA, ?_⟩
  have hA₂ : ∀ᶠ s in 𝓝 (0 : ℝ), deriv A (y s) = β (e.symm (y s)) := (hat 0 h0).continuousAt.eventually hA'
  filter_upwards [hA₂, e.open_source.mem_nhds h0e] with s hs hse
  rw [hs]
  exact congrArg β (e.left_inv hse)

/-! ### d'Alembert's solutions -/

/-- `u = A(t + x) + B(t - x)` solves the wave equation, and its differential. -/
theorem dalembert_isSolution {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (U : Opens (ℝ × ℝ)) :
    IsSolution (waveG ℝ) (fun _ _ ↦ 0) U (fun p ↦ A (p.1 + p.2) + B (p.1 - p.2)) ∧
      ∀ p v : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ ↦ A (p.1 + p.2) + B (p.1 - p.2)) p v =
        deriv A (p.1 + p.2) * (v.1 + v.2) + deriv B (p.1 - p.2) * (v.1 - v.2) := by
  have h1 := planeWave_isSolution ℝ (a := (1 : ℝ)) (by simp) hA U
  have h2 := planeWave_isSolution ℝ (a := (-1 : ℝ)) (by simp) hB U
  have e : (fun p : ℝ × ℝ ↦ A (p.1 + p.2) + B (p.1 - p.2)) = fun p ↦ A (phase ℝ 1 p) + B (phase ℝ (-1) p) := by
    ext p; simp [sub_eq_add_neg]
  have cA : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ A (phase ℝ 1 p) := hA.comp (phase ℝ 1).contDiff
  have cB : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ B (phase ℝ (-1) p) := hB.comp (phase ℝ (-1)).contDiff
  have dA : Differentiable ℝ fun p : ℝ × ℝ ↦ A (phase ℝ 1 p) := cA.differentiable (by simp)
  have dB : Differentiable ℝ fun p : ℝ × ℝ ↦ B (phase ℝ (-1) p) := cB.differentiable (by simp)
  have ef : fderiv ℝ (fun p : ℝ × ℝ ↦ A (phase ℝ 1 p) + B (phase ℝ (-1) p)) =
      fun p ↦ fderiv ℝ (fun p ↦ A (phase ℝ 1 p)) p + fderiv ℝ (fun p ↦ B (phase ℝ (-1) p)) p := funext fun p ↦ fderiv_fun_add (dA p) (dB p)
  have h2' : (2 : ℕ∞ω) ≤ ∞ := (show ∀ n : ℕ, (n : ℕ∞ω) ≤ ∞ from fun n ↦ by exact_mod_cast le_top) 2
  constructor
  · rw [e]
    refine ⟨(cA.add cB).contDiffOn, fun _ _ ↦ waveG_isLorentzForm ℝ _ _, fun p hp ↦ ?_⟩
    have d1 : DifferentiableAt ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ A (phase ℝ 1 p)) p := ((cA.of_le h2').fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
    have d2 : DifferentiableAt ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ B (phase ℝ (-1) p)) p := ((cB.of_le h2').fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
    rw [ef, fderiv_fun_add d1 d2, formTrace_add]
    have a1 : formTrace (minkowskiForm ℝ) (fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ A (phase ℝ 1 p)) p) = 0 := h1.equation p hp
    have a2 : formTrace (minkowskiForm ℝ) (fderiv ℝ (fderiv ℝ fun p : ℝ × ℝ ↦ B (phase ℝ (-1) p)) p) = 0 := h2.equation p hp
    change formTrace (minkowskiForm ℝ) _ + formTrace (minkowskiForm ℝ) _ = 0
    rw [a1, a2, add_zero]
  · intro p v
    have b1 : HasFDerivAt (fun p : ℝ × ℝ ↦ A (phase ℝ 1 p)) (deriv A (phase ℝ 1 p) • phase ℝ 1) p :=
      ((hA.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt p (phase ℝ 1).hasFDerivAt
    have b2 : HasFDerivAt (fun p : ℝ × ℝ ↦ B (phase ℝ (-1) p)) (deriv B (phase ℝ (-1) p) • phase ℝ (-1)) p :=
      ((hB.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt p (phase ℝ (-1)).hasFDerivAt
    rw [e, (b1.fun_add b2).fderiv]
    simp [sub_eq_add_neg]

/-! ### Local existence -/

variable {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig]
  [IsManifold 𝓘(ℝ, K) ∞ Sig]

/-- **All data of the wave equation in the plane, on any `S`, have local solutions.** -/
theorem waveLine_hasLocalSolutions (D : WaveData (waveG ℝ) K Sig) : D.HasLocalSolutions (fun _ _ ↦ 0) := by
  intro p
  have hfr : finrank ℝ K = 1 := by
    have := D.finrank_add_one
    rw [finrank_prod, finrank_self] at this; omega
  haveI : FiniteDimensional ℝ K := .of_finrank_eq_succ hfr
  let L : ℝ ≃L[ℝ] K := LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofFinrankEq ℝ K (by rw [finrank_self, hfr]))
  let c := chartAt K p
  -- the parameter `s ↦ q s` of `S` near `p`
  let q : ℝ → Sig := fun s ↦ c.symm (c p + L s)
  let J : Set ℝ := (fun s ↦ c p + L s) ⁻¹' c.target
  have hJ : IsOpen J := c.open_target.preimage (by fun_prop)
  have h0 : (0 : ℝ) ∈ J := by change c p + L 0 ∈ c.target; rw [map_zero, add_zero]; exact mem_chart_target K p
  have hq0 : q 0 = p := by simp only [q, map_zero, add_zero]; exact c.left_inv (mem_chart_source K p)
  have hqs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, K) ∞ q J :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, K)) (x := p)).comp (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn fun s hs ↦ hs
  have hqd : ∀ s ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, K) q s := fun s hs ↦ (hqs.contMDiffAt (hJ.mem_nhds hs)).mdifferentiableAt (by simp)
  have hγ : ContDiffOn ℝ ∞ (fun s ↦ D.emb (q s)) J := contMDiffOn_iff_contDiffOn.1 (D.contMDiff_emb.comp_contMDiffOn hqs)
  have hf : ContDiffOn ℝ ∞ (fun s ↦ D.val (q s)) J := contMDiffOn_iff_contDiffOn.1 (D.contMDiff_val.comp_contMDiffOn hqs)
  have hα : ContDiffOn ℝ ∞ (fun s ↦ D.form (q s)) J := contMDiffOn_iff_contDiffOn.1 (D.contMDiff_form.comp_contMDiffOn hqs)
  -- derivatives along the parameter
  let X : ∀ s, TangentSpace 𝓘(ℝ, K) (q s) := fun s ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, K) q s (1 : ℝ)
  have hγ' : ∀ s ∈ J, HasDerivAt (fun s ↦ D.emb (q s)) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ × ℝ) D.emb (q s) (X s) : ℝ × ℝ) s := fun s hs ↦ by
    let P : K →L[ℝ] ℝ × ℝ := mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ × ℝ) D.emb (q s)
    let Q : ℝ →L[ℝ] K := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, K) q s
    have h1 : HasFDerivAt (fun s ↦ D.emb (q s)) (P ∘L Q) s :=
      ((D.contMDiff_emb.mdifferentiable (by simp) (q s)).hasMFDerivAt.comp s (hqd s hs).hasMFDerivAt).hasFDerivAt
    exact h1.hasDerivAt
  have hf' : ∀ s ∈ J, HasDerivAt (fun s ↦ D.val (q s)) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ) D.val (q s) (X s) : ℝ) s := fun s hs ↦ by
    let P : K →L[ℝ] ℝ := mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ) D.val (q s)
    let Q : ℝ →L[ℝ] K := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, K) q s
    have h1 : HasFDerivAt (fun s ↦ D.val (q s)) (P ∘L Q) s :=
      ((D.contMDiff_val.mdifferentiable (by simp) (q s)).hasMFDerivAt.comp s (hqd s hs).hasMFDerivAt).hasFDerivAt
    exact h1.hasDerivAt
  -- `S` is spacelike at `p`
  have hX0 : X 0 ≠ 0 := by
    intro h
    have h1 : HasMFDerivAt 𝓘(ℝ, K) 𝓘(ℝ, K) c (q 0) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, K) c (q 0)) := by
      rw [hq0]
      exact (((contMDiffOn_chart (I := 𝓘(ℝ, K)) (n := ∞) (x := p)).contMDiffAt (chart_source_mem_nhds K p)).mdifferentiableAt (by simp)).hasMFDerivAt
    let P : K →L[ℝ] K := mfderiv 𝓘(ℝ, K) 𝓘(ℝ, K) c (q 0)
    let Q : ℝ →L[ℝ] K := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, K) q 0
    have h2' : HasFDerivAt (c ∘ q) (P ∘L Q) (0 : ℝ) := (h1.comp (0 : ℝ) (hqd 0 h0).hasMFDerivAt).hasFDerivAt
    have h2 : HasDerivAt (c ∘ q) (P (Q 1)) 0 := h2'.hasDerivAt
    have h3 : HasDerivAt (fun s : ℝ ↦ c p + L s) (L 1) 0 := (L.hasFDerivAt.hasDerivAt).const_add _
    have h4 : (c ∘ q) =ᶠ[𝓝 0] fun s : ℝ ↦ c p + L s := by
      filter_upwards [hJ.mem_nhds h0] with s hs using c.right_inv hs
    have h5 := (h3.congr_of_eventuallyEq h4).unique h2
    have h6 : P (Q 1) = 0 := by rw [show Q 1 = 0 from h]; exact map_zero _
    exact one_ne_zero (L.injective ((h5.trans h6).trans (map_zero L).symm))
  let γ' : ℝ → ℝ × ℝ := fun s ↦ mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ × ℝ) D.emb (q s) (X s)
  have hspace : 0 < minkowskiForm ℝ (γ' 0) (γ' 0) := D.spacelike (q 0) (X 0) hX0
  have hprod : ((γ' 0).1 + (γ' 0).2) * ((γ' 0).1 - (γ' 0).2) < 0 := by
    simp only [minkowskiForm_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at hspace
    nlinarith
  have hy' : HasDerivAt (fun s ↦ (D.emb (q s)).1 + (D.emb (q s)).2) ((γ' 0).1 + (γ' 0).2) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hγ' 0 h0) :)
  have hz' : HasDerivAt (fun s ↦ (D.emb (q s)).1 - (D.emb (q s)).2) ((γ' 0).1 - (γ' 0).2) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hγ' 0 h0) :)
  obtain ⟨A, hA, hA'⟩ := exists_primitive_along (β := fun s ↦ D.form (q s) (1, 1) / 2) hJ h0 ((hα.clm_apply contDiffOn_const).div_const 2)
    (hγ.fst.add hγ.snd) (by rw [hy'.deriv]; exact left_ne_zero_of_mul hprod.ne)
  obtain ⟨B, hB, hB'⟩ := exists_primitive_along (β := fun s ↦ D.form (q s) (1, -1) / 2) hJ h0 ((hα.clm_apply contDiffOn_const).div_const 2)
    (hγ.fst.sub hγ.snd) (by rw [hz'.deriv]; exact right_ne_zero_of_mul hprod.ne)
  let u₀ : ℝ × ℝ → ℝ := fun x ↦ A (x.1 + x.2) + B (x.1 - x.2)
  let C : ℝ := D.val p - u₀ (D.emb p)
  let B₁ : ℝ → ℝ := fun y ↦ B y + C
  have hB₁ : ContDiff ℝ ∞ B₁ := hB.add contDiff_const
  have hB₁' : deriv B₁ = deriv B := by ext y; exact deriv_add_const _
  have hdu := (dalembert_isSolution hA hB₁ ⊤).2
  let u : ℝ × ℝ → ℝ := fun x ↦ A (x.1 + x.2) + B₁ (x.1 - x.2)
  -- `du = α₀` on `S`, near `p`
  have hform : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ u (D.emb (q s)) = D.form (q s) := by
    filter_upwards [hA', hB'] with s h1 h2
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [hdu, hB₁', h1, h2]
    have hv : v = ((v.1 + v.2) / 2) • ((1, 1) : ℝ × ℝ) + ((v.1 - v.2) / 2) • ((1, -1) : ℝ × ℝ) := by
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    conv_rhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hform.and (hJ.mem_nhds h0))
  -- `u = f₀` on `S`, near `p`
  have hud : Differentiable ℝ u := ((hA.comp (contDiff_fst.add contDiff_snd)).add (hB₁.comp (contDiff_fst.sub contDiff_snd))).differentiable (by simp)
  have hval : ∀ s ∈ Metric.ball (0 : ℝ) δ, u (D.emb (q s)) = D.val (q s) := by
    have hder : ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun s ↦ u (D.emb (q s)) - D.val (q s)) 0 s := fun s hs ↦ by
      obtain ⟨h1, h2⟩ := hball s hs
      have h3 := ((hud (D.emb (q s))).hasFDerivAt.comp_hasDerivAt s (hγ' s h2)).sub (hf' s h2)
      refine h3.congr_deriv ?_
      rw [h1, D.compatible (q s) (X s), sub_self]
    intro s hs
    have h1 := (convex_ball (0 : ℝ) δ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun s ↦ u (D.emb (q s)) - D.val (q s))
      (fun t ht ↦ (hder t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball ht, (hder t ht).hasFDerivAt.fderiv]; ext; simp) hs (Metric.mem_ball_self hδ)
    have h2 : u (D.emb (q 0)) - D.val (q 0) = 0 := by rw [hq0]; simp only [u, B₁, C, u₀]; ring
    exact sub_eq_zero.1 (h1.trans h2)
  -- the neighbourhood of `p`
  have hN : {r : Sig | r ∈ c.source ∧ L.symm (c r - c p) ∈ Metric.ball (0 : ℝ) δ} ∈ 𝓝 p := by
    have h1 : ContinuousAt (fun r ↦ L.symm (c r - c p)) p := L.symm.continuous.continuousAt.comp ((c.continuousAt (mem_chart_source K p)).sub continuousAt_const)
    have h2 : L.symm (c p - c p) ∈ Metric.ball (0 : ℝ) δ := by simpa using hδ
    exact inter_mem (chart_source_mem_nhds K p) (h1.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h2))
  obtain ⟨W₀, hW₀, hW₀N⟩ := (D.isEmbedding.nhds_eq_comap p ▸ hN : _ ∈ comap D.emb (𝓝 (D.emb p)))
  obtain ⟨W, hWW₀, hW, hpW⟩ := mem_nhds_iff.1 hW₀
  refine ⟨⟨W, hW⟩, u, hpW, (dalembert_isSolution hA hB₁ _).1, fun r hr ↦ ?_⟩
  obtain ⟨hr1, hr2⟩ := hW₀N (show D.emb r ∈ W₀ from hWW₀ hr)
  have hqr : q (L.symm (c r - c p)) = r := by
    simp only [q, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    exact c.left_inv hr1
  have a1 := hval _ hr2
  have a2 := (hball _ hr2).1
  rw [hqr] at a1 a2
  exact ⟨a1, a2⟩

/-- **`LocalExistence` holds for the wave equation in the plane.** -/
theorem waveLine_localExistence : LocalExistence.{0, v, w} (waveG ℝ) (fun _ _ ↦ 0) :=
  fun _ _ _ _ _ _ _ _ D ↦ waveLine_hasLocalSolutions D

/-- **Theorem 4.75 with no hypothesis**, for the wave equation in the plane and data on any `S`. -/
theorem waveLine_exists_isGHD (D : WaveData (waveG ℝ) K Sig) : ∃ U u, D.IsGHD (fun _ _ ↦ 0) U u :=
  WaveData.exists_isGHD_of_isSubluminal (waveG_isSubluminal ℝ) (contDiff_waveG ℝ ∞) contDiff_const (waveLine_hasLocalSolutions D)

/-- **Theorem 4.79 with the printed hypotheses only**, for the wave equation in the plane. -/
theorem waveLine_ers_theorem_4_79 [ConnectedSpace Sig] (D : WaveData (waveG ℝ) K Sig) (hac : (minkowskiTime ℝ).causality.IsAcausal D.surface) :
    ∃ U u, D.IsMUGHD (fun _ _ ↦ 0) U u :=
  (WaveData.ers_theorem_4_79_of_localExistence (waveG_isSubluminal ℝ) (contDiff_waveG ℝ ∞) contDiff_const hac waveLine_localExistence).1

/-- **Theorem 4.80 with the printed hypotheses only**, for the wave equation in the plane. -/
theorem waveLine_ers_theorem_4_80 [ConnectedSpace Sig] (D : WaveData (waveG ℝ) K Sig) (hac : (minkowskiTime ℝ).causality.IsAcausal D.surface) :
    ∃ U u, D.IsMaximalMGHD (fun _ _ ↦ 0) U u :=
  (WaveData.ers_theorem_4_80_of_localExistence (waveG_isSubluminal ℝ) (contDiff_waveG ℝ ∞) contDiff_const hac waveLine_localExistence).1

end Lorentz.Quasilinear
