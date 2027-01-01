import Causal.Model.EulerVortex.Cones
import Causal.TransportContinuous
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# The closed cone fields which dominate the equation of Euler at a constant solution, in the plane

Target `T-loc-euler-vortex` (`programme/roadmap.toml`), the question « at every solution? »; layer 3: a model. **No label is marked**: there is no label. This
is not in the atlas: it says that the theorem of `Cones` is at some constant solutions only for a good reason.

* **`dominates_const_iff`**: for `n = 2`, a closed cone field with regular fibres dominates the equation of Euler at the constant solution `c` iff at each point
  its cone contains `(1, c)` or `-(1, c)`, a vector with `dt ≤ 0`, and a vector with `dt ≥ 0`. `mem_of_dominates_const`: « only if », for `n ≥ 2`, one point.
* `eventuallyEq_const_of_lt`: a solution which is `c` on one side of a hypersurface is `c` near `p`, if the flow of `c` crosses it and it is not
  tangent to `{t = const}` at `p`.
* `vorticity_transport`: `∂ₜω + f.∇ω = 0`. `vorticity_eventually_zero`. `eq_const_of_irrotational`: unique continuation where `div = 0` and `ω = 0`.

## The proof

Let `v` be `c` where `φ < φ(p)`, `l = dφ_p`. The vorticity of `v` is transported by `v`, a continuous velocity: the half-lines of `(1, v)` dominate this equation
(`dominatesEquation_halfLine_annihilated`), and `l(1, v(p)) = l(1, c) ≠ 0`. So `ω = 0` near `p`. Then `v₀ - i v₁` is holomorphic in `x₀ + i x₁` at each
time near `t(p)`, and it is constant near a point of this slice, as `l(0, ·) ≠ 0`. The bridge (`UniqueAcross.dominates`) gives the domination.

## Hypothesis checklist

No text. All the hypotheses are in the statements.

## SCOPE (disclosed)

* `n = 2` for the domination. For `n ≥ 3` the vorticity satisfies a linear system with a term of order `0`, and the unique continuation is that of the harmonic
  functions; not treated.
* The unknown is the velocity; the pair of the velocity and of the pressure is not treated here.
* Nothing at the solutions which are not constant.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.EulerVortex

open Set TopologicalSpace Topology Filter Causality PdeNegative
open scoped ContDiff Manifold

/-! ### The vorticity of a plane flow -/

section Vorticity

/-- The plane, with the time. -/
local notation "𝔼" => ℝ × (Fin 2 → ℝ)

/-- The direction `eⱼ` of space. -/
local notation "𝐞" j => ((0 : ℝ), (Pi.single j 1 : Fin 2 → ℝ))

variable {f : 𝔼 → Fin 2 → ℝ} {q : 𝔼 → ℝ} {z : 𝔼}

/-- The vorticity `∂₀f₁ - ∂₁f₀`. -/
noncomputable def vorticity (f : 𝔼 → Fin 2 → ℝ) (z : 𝔼) : ℝ :=
  fderiv ℝ (fun y => f y 1) z (𝐞 0) - fderiv ℝ (fun y => f y 0) z (𝐞 1)

theorem contDiffAt_vorticity (h : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (vorticity f) z := by
  have h1 : ∀ i, ContDiffAt ℝ ∞ (fun y => f y i) z := fun i => contDiffAt_pi.1 h i
  exact (((h1 1).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).sub
    (((h1 0).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

/-- A direction of space, in the basis. -/
theorem space_eq (w : Fin 2 → ℝ) : ((0 : ℝ), w) = w 0 • (𝐞 0) + w 1 • (𝐞 1) := by
  refine Prod.ext (by simp) (funext fun i => ?_)
  fin_cases i <;> simp

/-- The equations at `z`, with the derivatives in the sense of Fréchet. -/
theorem navierStokesAt_zero_fderiv (h : NavierStokesAt 0 f q z) :
    (∀ i, fderiv ℝ (fun y => f y i) z (1, f z) + fderiv ℝ q z (𝐞 i) = 0) ∧
      fderiv ℝ (fun y => f y 0) z (𝐞 0) + fderiv ℝ (fun y => f y 1) z (𝐞 1) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hd : ∀ i, DifferentiableAt ℝ (fun y => f y i) z := fun i => (contDiffAt_pi.1 h1 i).differentiableAt (by simp)
  refine ⟨fun i => ?_, ?_⟩
  · have h5 := h3 i
    rw [dt_eq_fderiv (hd i), ← fderiv_space (hd i), ← map_add, dx_eq_fderiv i (h2.differentiableAt (by simp)), zero_mul] at h5
    simpa using h5
  · rw [Fin.sum_univ_two, dx_eq_fderiv 0 (hd 0), dx_eq_fderiv 1 (hd 1)] at h4
    exact h4

/-- **The vorticity of a plane flow is transported**: `∂ₜω + f.∇ω = 0`. -/
theorem vorticity_transport (h : ∀ᶠ y in 𝓝 z, NavierStokesAt 0 f q y) : fderiv ℝ (vorticity f) z (1, f z) = 0 := by
  obtain ⟨hf, hq, -, -⟩ := h.self_of_nhds
  have hfi : ∀ i, ContDiffAt ℝ ∞ (fun y => f y i) z := fun i => contDiffAt_pi.1 hf i
  have hG : ∀ i, DifferentiableAt ℝ (fderiv ℝ fun y => f y i) z := fun i =>
    ((hfi i).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hQ : DifferentiableAt ℝ (fderiv ℝ q) z := (hq.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hm : HasFDerivAt (fun y => ((1 : ℝ), f y)) ((0 : 𝔼 →L[ℝ] ℝ).prod (fderiv ℝ f z)) z :=
    (hasFDerivAt_const (1 : ℝ) z).prodMk (hf.differentiableAt (by simp)).hasFDerivAt
  have hfk : ∀ k i, fderiv ℝ f z k i = fderiv ℝ (fun y => f y i) z k := fun k i => by
    rw [fderiv_apply (hf.differentiableAt (by simp))]; rfl
  -- the derivative of the momentum in the direction `k`
  have key : ∀ i k, fderiv ℝ (fderiv ℝ fun y => f y i) z k (1, f z) + fderiv ℝ (fun y => f y i) z (0, fderiv ℝ f z k) +
      fderiv ℝ (fderiv ℝ q) z k (𝐞 i) = 0 := fun i k => by
    have h1 := ((hG i).hasFDerivAt.clm_apply hm).add (hQ.hasFDerivAt.clm_apply (hasFDerivAt_const (𝐞 i) z))
    have h2 : (fun y => fderiv ℝ (fun y => f y i) y (1, f y)) + (fun y => fderiv ℝ q y (𝐞 i)) =ᶠ[𝓝 z] fun _ => 0 :=
      h.mono fun y hy => (navierStokesAt_zero_fderiv hy).1 i
    have h3 := h1.unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq h2)
    have h4 := congrArg (fun L : 𝔼 →L[ℝ] ℝ => L k) h3
    simp at h4
    linarith
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hs : ∀ i, IsSymmSndFDerivAt ℝ (fun y => f y i) z := fun i => (hfi i).isSymmSndFDerivAt hmin
  have hsq : IsSymmSndFDerivAt ℝ q z := hq.isSymmSndFDerivAt hmin
  have h1 := key 1 (𝐞 0)
  have h0 := key 0 (𝐞 1)
  have hdiv := (navierStokesAt_zero_fderiv h.self_of_nhds).2
  rw [space_eq (fderiv ℝ f z (𝐞 0)), map_add, map_smul, map_smul, hfk, hfk, (hs _).eq] at h1
  rw [space_eq (fderiv ℝ f z (𝐞 1)), map_add, map_smul, map_smul, hfk, hfk, (hs _).eq, hsq.eq] at h0
  simp only [smul_eq_mul] at h1 h0
  have h2 : HasFDerivAt (vorticity f) _ z := ((hG 1).hasFDerivAt.clm_apply (hasFDerivAt_const (𝐞 0) z)).sub
    ((hG 0).hasFDerivAt.clm_apply (hasFDerivAt_const (𝐞 1) z))
  rw [h2.fderiv]
  simp
  linear_combination h1 - h0 - (fderiv ℝ (fun y => f y 1) z (𝐞 0) - fderiv ℝ (fun y => f y 0) z (𝐞 1)) * hdiv

/-- **A function of the plane with `div = 0` and no vorticity, on a convex open set, which is `c` near a point, is `c`**: it is holomorphic. -/
theorem eq_const_of_irrotational {S : Set (Fin 2 → ℝ)} (hS : IsOpen S) (hc : Convex ℝ S) {g : (Fin 2 → ℝ) → Fin 2 → ℝ} {c : Fin 2 → ℝ}
    (hg : ∀ x ∈ S, DifferentiableAt ℝ g x) (hcurl : ∀ x ∈ S, fderiv ℝ g x (Pi.single 0 1) 1 = fderiv ℝ g x (Pi.single 1 1) 0)
    (hdiv : ∀ x ∈ S, fderiv ℝ g x (Pi.single 0 1) 0 + fderiv ℝ g x (Pi.single 1 1) 1 = 0) {y : Fin 2 → ℝ} (hy : y ∈ S)
    (hgy : g =ᶠ[𝓝 y] fun _ => c) : ∀ x ∈ S, g x = c := by
  -- the plane as `ℂ`
  set L : ℂ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM] with hL
  have hL0 : ∀ w, L w 0 = w.re := fun w => rfl
  have hL1 : ∀ w, L w 1 = w.im := fun w => rfl
  have hsurj : ∀ x : Fin 2 → ℝ, L ⟨x 0, x 1⟩ = x := fun x => by ext i; fin_cases i <;> rfl
  set T : (Fin 2 → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) -
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.proj 1) with hT
  have hTa : ∀ x, T x = (x 0 : ℂ) - Complex.I * (x 1 : ℂ) := fun x => by simp [hT]
  set h : ℂ → ℂ := fun w => T (g (L w)) with hh
  have hL1' : L 1 = Pi.single 0 1 := by ext i; fin_cases i <;> simp [hL]
  have hLI : L Complex.I = Pi.single 1 1 := by ext i; fin_cases i <;> simp [hL]
  have hU : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have hcon : Convex ℝ (L ⁻¹' S) := hc.linear_preimage L.toLinearMap
  have hd : DifferentiableOn ℂ h (L ⁻¹' S) := fun w hw => by
    have h1 : HasFDerivAt h (T.comp ((fderiv ℝ g (L w)).comp L)) w :=
      T.hasFDerivAt.comp w ((hg _ hw).hasFDerivAt.comp w L.hasFDerivAt)
    refine (differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩).differentiableWithinAt
    rw [h1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, hL1', hLI, hTa, smul_eq_mul]
    have e1 := hcurl _ hw
    have e2 := hdiv _ hw
    rw [show fderiv ℝ g (L w) (Pi.single 1 1) 1 = -fderiv ℝ g (L w) (Pi.single 0 1) 0 by linarith, e1]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  have ha := hd.analyticOnNhd hU
  have hy' : (⟨y 0, y 1⟩ : ℂ) ∈ L ⁻¹' S := by rw [mem_preimage, hsurj]; exact hy
  have he := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => T c) (fun _ _ => analyticAt_const) hcon.isPreconnected hy' (by
    have : Tendsto L (𝓝 (⟨y 0, y 1⟩ : ℂ)) (𝓝 y) := by
      have := L.continuous.tendsto (⟨y 0, y 1⟩ : ℂ)
      rwa [hsurj] at this
    filter_upwards [this.eventually hgy] with w hw
    rw [hh]; simp only; rw [hw])
  intro x hx
  have h1 : T (g x) = T c := by
    have := he (show (⟨x 0, x 1⟩ : ℂ) ∈ L ⁻¹' S by rw [mem_preimage, hsurj]; exact hx)
    simp only [hh, hsurj] at this
    exact this
  rw [hTa, hTa] at h1
  have h2 := congrArg Complex.re h1
  have h3 := congrArg Complex.im h1
  simp at h2 h3
  ext i; fin_cases i
  · exact h2
  · exact h3

end Vorticity

/-! ### Uniqueness across a hypersurface, at a constant solution -/

section Across

open scoped Manifold

variable {V : Opens (ℝ × (Fin 2 → ℝ))} {p : ℝ × (Fin 2 → ℝ)} {f : ℝ × (Fin 2 → ℝ) → Fin 2 → ℝ} {c : Fin 2 → ℝ}
  {φ : ℝ × (Fin 2 → ℝ) → ℝ} {l : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ}

/-- **The vorticity does not appear across a hypersurface which the flow crosses.** -/
theorem vorticity_eventually_zero (hp : p ∈ V) (hf : ∀ z ∈ V, VelocityAt 0 f z) (hφ : ContinuousOn φ V) (hφp : ContDiffAt ℝ 1 φ p)
    (hl : HasFDerivAt φ l p) (h1 : l (1, f p) ≠ 0) (h0 : ∀ z ∈ V, φ z < φ p → vorticity f z = 0) : ∀ᶠ z in 𝓝 p, vorticity f z = 0 := by
  have hsm : ∀ z ∈ V, ContDiffAt ℝ ∞ f z := fun z hz => by
    obtain ⟨q, hq⟩ := hf z hz
    exact hq.self_of_nhds.1
  have hfc : ContinuousOn f V := fun z hz => (hsm z hz).continuousAt.continuousWithinAt
  set P := halfLinePair V f hfc with hP
  have hsol : (fun x : (⊤ : Opens V) => vorticity f x.1.1) ∈ (P.annihilated ℝ).Sol ⊤ := mem_annihilated_halfLine_iff.2 fun z _ => by
    obtain ⟨q, hq⟩ := hf z.1 z.2
    exact ⟨(contDiffAt_vorticity (hsm _ z.2)).of_le (by simp), vorticity_transport hq⟩
  have hzero : (P.annihilated ℝ).IsSolution fun _ => 0 :=
    (mem_annihilated_halfLine_iff (hf := hfc) (U := ⊤) (u := fun _ => (0 : ℝ))).2 fun z _ => ⟨contDiffAt_const, by simp⟩
  have hdom := dominatesEquation_halfLine_annihilated (G := ℝ) hfc _ hzero
  have hval := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × (Fin 2 → ℝ))) (n := 1) (U := V)) ⟨p, hp⟩
  have hφV : ContinuousOn (fun z : V => φ z) (⊤ : Opens V) := (continuousOn_iff_continuous_restrict.1 hφ).continuousOn
  -- a function `ψ` with the derivative `m`, positive along the flow at `p`
  have hinc : ∀ {ψ : ℝ × (Fin 2 → ℝ) → ℝ} {m : ℝ × (Fin 2 → ℝ) →L[ℝ] ℝ}, HasFDerivAt ψ m p → 0 < m (1, f p) →
      IncAt P.causal (fun z : V => ψ z) ⟨p, hp⟩ := fun {ψ m} hψ hm v hv => by
    obtain ⟨k, hk, rfl⟩ := (mem_halfLineField_iff (hf := hfc)).1 hv
    have h5 := mfderiv_comp (⟨p, hp⟩ : V) (g := ψ) hψ.differentiableAt.mdifferentiableAt (hval.mdifferentiableAt one_ne_zero)
    rw [mfderiv_eq_fderiv, hψ.fderiv] at h5
    have h6 : dAt (fun z : V => ψ z) ⟨(⟨p, hp⟩ : V), k • ((1 : ℝ), f p)⟩ = m (k • ((1 : ℝ), f p)) := by
      refine (congrArg (fun L : (ℝ × (Fin 2 → ℝ)) →L[ℝ] ℝ => L (k • ((1 : ℝ), f p))) h5).trans ?_
      exact congrArg m (mfderiv_subtype_val_apply V ⟨p, hp⟩ (k • ((1 : ℝ), f p)))
    exact h6.symm ▸ (by rw [map_smul, smul_eq_mul]; exact mul_pos hk hm)
  have hφp' : ContMDiffAt 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) 𝓘(ℝ, ℝ) 1 (fun z : V => φ z) ⟨p, hp⟩ :=
    ContMDiffAt.comp (⟨p, hp⟩ : V) (g := φ) (contMDiffAt_iff_contDiffAt.2 hφp) hval
  have hend : (∀ᶠ z : V in 𝓝 ⟨p, hp⟩, ∀ _ : z ∈ (⊤ : Opens V), vorticity f z = 0) → ∀ᶠ z in 𝓝 p, vorticity f z = 0 := fun h => by
    have h2 : ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, vorticity f z = 0 := by
      rw [nhds_subtype_eq_comap, eventually_comap] at h
      exact h.mono fun z hz hzV => hz ⟨z, hzV⟩ rfl trivial
    filter_upwards [h2, V.isOpen.mem_nhds hp] with z hz hzV using hz hzV
  rcases lt_or_gt_of_ne h1 with hneg | hpos
  · refine hend (eventuallyEq_of_determinedByFuture (V := ⊤) (φ := fun z : V => -φ z) (p := ⟨p, hp⟩) hdom.2 trivial hsol hφV.neg hφp'.neg
      (hinc hl.neg (by simpa using hneg)) fun z hz => h0 z.1.1 z.1.2 (neg_lt_neg_iff.1 hz))
  · exact hend (eventuallyEq_of_determinedByPast (V := ⊤) (φ := fun z : V => φ z) (p := ⟨p, hp⟩) hdom.1 trivial hsol hφV hφp' (hinc hl hpos)
      fun z hz => h0 z.1.1 z.1.2 hz)

/-- **Uniqueness of the constant solution `c` across a hypersurface** which the flow of `c` crosses (`l(1, c) ≠ 0`), and which is not
`{t = const}` (`l(0, ·) ≠ 0`), in the plane. -/
theorem eventuallyEq_const_of_lt (hp : p ∈ V) (hf : ∀ z ∈ V, VelocityAt 0 f z) (hφ : ContinuousOn φ V) (hφp : ContDiffAt ℝ 1 φ p)
    (hl : HasFDerivAt φ l p) (h1 : l (1, c) ≠ 0) (h2 : ∃ w, l (0, w) ≠ 0) (h0 : ∀ z ∈ V, φ z < φ p → f z = c) : f =ᶠ[𝓝 p] fun _ => c := by
  have hsm : ∀ z ∈ V, ContDiffAt ℝ ∞ f z := fun z hz => by
    obtain ⟨q, hq⟩ := hf z hz
    exact hq.self_of_nhds.1
  have hφc : ∀ z ∈ V, ContinuousAt φ z := fun z hz => hφ.continuousAt (V.isOpen.mem_nhds hz)
  have hopen : ∀ z ∈ V, φ z < φ p → f =ᶠ[𝓝 z] fun _ => c := fun z hz hlt => by
    filter_upwards [V.isOpen.mem_nhds hz, (hφc z hz).eventually_lt continuousAt_const hlt] with y hy hy' using h0 y hy hy'
  -- a direction of space along which `φ` decreases
  obtain ⟨w, hw⟩ : ∃ w, l (0, w) < 0 := by
    obtain ⟨w, hw⟩ := h2
    rcases lt_or_gt_of_ne hw with h | h
    · exact ⟨w, h⟩
    · exact ⟨-w, by rw [show ((0 : ℝ), -w) = -(0, w) by simp, map_neg]; linarith⟩
  have hline : Continuous fun s : ℝ => p + s • ((0 : ℝ), w) := by fun_prop
  have hdec : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ (p + s • ((0 : ℝ), w)) < φ p := by
    have h3 : HasDerivAt (fun s : ℝ => φ (p + s • ((0 : ℝ), w))) (l (0, w)) 0 := by
      have h4 : HasDerivAt (fun s : ℝ => p + s • ((0 : ℝ), w)) ((0 : ℝ), w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), w)).const_add p
      refine HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => p + s • ((0 : ℝ), w)) (0 : ℝ) ?_ h4
      simpa using hl
    have h5 := (hasDerivAt_iff_tendsto_slope.1 h3).eventually (gt_mem_nhds hw)
    filter_upwards [nhdsWithin_mono _ (fun s (hs : 0 < s) => hs.ne') h5, self_mem_nhdsWithin] with s hs hs0
    have hs0 : 0 < s := hs0
    rw [slope_def_field, sub_zero, zero_smul, add_zero, div_lt_iff₀ hs0, zero_mul] at hs
    linarith
  have hlim : Tendsto (fun s : ℝ => p + s • ((0 : ℝ), w)) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hline.tendsto 0).mono_left nhdsWithin_le_nhds
  -- `f p = c`
  have hfp : f p = c := by
    refine tendsto_nhds_unique ((hsm p hp).continuousAt.tendsto.comp hlim) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hdec, hlim.eventually (V.isOpen.mem_nhds hp)] with s hs hsV
    exact (h0 _ hsV hs).symm
  have hω : ∀ᶠ z in 𝓝 p, vorticity f z = 0 := by
    refine vorticity_eventually_zero hp hf hφ hφp hl (by rwa [hfp]) fun z hz hlt => ?_
    have h3 : ∀ i, (fun y => f y i) =ᶠ[𝓝 z] fun _ => c i := fun i => (hopen z hz hlt).mono fun y hy => congrFun hy i
    rw [vorticity, (h3 0).fderiv_eq, (h3 1).fderiv_eq]; simp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hω.and (V.isOpen.mem_nhds hp))
  have hmem : ∀ t x, t ∈ Metric.ball p.1 r → x ∈ Metric.ball p.2 r → (t, x) ∈ Metric.ball p r := fun t x ht hx => by
    have : (t, x) ∈ Metric.ball p.1 r ×ˢ Metric.ball p.2 r := ⟨ht, hx⟩
    rwa [ball_prod_same] at this
  -- a point of the slice of `p` where `φ < φ p`
  obtain ⟨s, hs, hsb⟩ := (hdec.and (hlim.eventually (Metric.ball_mem_nhds p hr))).exists
  have hy : p.2 + s • w ∈ Metric.ball p.2 r := by
    have h3 : p + s • ((0 : ℝ), w) ∈ Metric.ball p.1 r ×ˢ Metric.ball p.2 r := by rw [ball_prod_same]; exact hsb
    simpa using h3.2
  have hpy : p + s • ((0 : ℝ), w) = (p.1, p.2 + s • w) := by ext <;> simp
  rw [hpy] at hs hsb
  have h3 : ∀ᶠ t in 𝓝 p.1, (fun x => f (t, x)) =ᶠ[𝓝 (p.2 + s • w)] fun _ => c := (hopen _ (hball _ hsb).2 hs).curry_nhds
  have h4 : ∀ᶠ t in 𝓝 p.1, ∀ x ∈ Metric.ball p.2 r, f (t, x) = c := by
    filter_upwards [h3, Metric.ball_mem_nhds p.1 hr] with t ht htr
    have hd : ∀ x ∈ Metric.ball p.2 r, HasFDerivAt (fun x => f (t, x)) ((fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ))) x :=
      fun x hx => ((hsm _ (hball _ (hmem t x htr hx)).2).differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    have hc : ∀ x ∈ Metric.ball p.2 r, ∀ k i, fderiv ℝ (fun x => f (t, x)) x k i = fderiv ℝ (fun y => f y i) (t, x) (0, k) := fun x hx k i => by
      rw [(hd x hx).fderiv, fderiv_apply ((hsm _ (hball _ (hmem t x htr hx)).2).differentiableAt (by simp))]; rfl
    refine eq_const_of_irrotational Metric.isOpen_ball (convex_ball _ _) (fun x hx => (hd x hx).differentiableAt) (fun x hx => ?_)
      (fun x hx => ?_) hy ht
    · rw [hc x hx, hc x hx]
      exact sub_eq_zero.1 (hball _ (hmem t x htr hx)).1
    · rw [hc x hx, hc x hx]
      obtain ⟨q, hq⟩ := hf _ (hball _ (hmem t x htr hx)).2
      exact (navierStokesAt_zero_fderiv hq.self_of_nhds).2
  filter_upwards [continuous_fst.continuousAt.eventually h4, continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds p.2 hr)] with z h5 h6
  exact h5 _ h6

end Across

/-! ### The cone fields which dominate at a constant solution -/

section Iff

variable {n : ℕ} {c : Fin n → ℝ} {p : ℝ × (Fin n → ℝ)}

/-- **What a cone field which dominates at the constant `c` must contain**, `n ≥ 2`, at each point with a regular fibre: `(1, c)` or `-(1, c)`, a
vector with `dt ≤ 0` and a vector with `dt ≥ 0`. -/
theorem mem_of_dominates_const (hn : 2 ≤ n) (P : ConePair (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)))
    (hreg : IsRegularCone (coneAt P.causal.carrier p)) (h : P.causality.Dominates (velocityEquation n 0) fun _ => c) :
    (((1, c) : ℝ × (Fin n → ℝ)) ∈ coneAt P.causal.carrier p ∨ (-(1, c) : ℝ × (Fin n → ℝ)) ∈ coneAt P.causal.carrier p) ∧
      (∃ w : ℝ × (Fin n → ℝ), w ∈ coneAt P.causal.carrier p ∧ w.1 ≤ 0) ∧
      ∃ w : ℝ × (Fin n → ℝ), w ∈ coneAt P.causal.carrier p ∧ 0 ≤ w.1 := by
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact ((not_determined_of_notMem hn P hreg hcon.1 hcon.2).1 _ EventuallyEq.rfl).1 h.1
  · by_contra hcon
    push Not at hcon
    exact (not_determined_velocity_of_cone P hcon (velocityEquation_const c)).1 h.1
  · by_contra hcon
    push Not at hcon
    obtain ⟨N, hpN, hN⟩ := exists_opens_lt P (p := p) (-ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)) fun v hv => by simpa using hcon v hv
    refine not_determined_velocity_aux (σ := -1) (by norm_num) N hpN (fun y hy hne => ?_) (velocityEquation_const c) h.1
    have := hN y p hy hne
    simp only [neg_apply, ContinuousLinearMap.coe_fst'] at this
    linarith

/-- **The closed cone fields which dominate the equation of Euler at the constant solution `c`, in the plane**: at each point the cone contains `(1, c)` or
`-(1, c)`, and neither `dt` nor `-dt` is positive on it. -/
theorem dominates_const_iff {c : Fin 2 → ℝ} (P : ConePair (ℝ × (Fin 2 → ℝ)) (ℝ × (Fin 2 → ℝ)))
    (hreg : ∀ p, IsRegularCone (coneAt P.causal.carrier p)) : P.causality.Dominates (velocityEquation 2 0) (fun _ => c) ↔
      ∀ p, (((1, c) : ℝ × (Fin 2 → ℝ)) ∈ coneAt P.causal.carrier p ∨ (-(1, c) : ℝ × (Fin 2 → ℝ)) ∈ coneAt P.causal.carrier p) ∧
        (∃ w : ℝ × (Fin 2 → ℝ), w ∈ coneAt P.causal.carrier p ∧ w.1 ≤ 0) ∧
        ∃ w : ℝ × (Fin 2 → ℝ), w ∈ coneAt P.causal.carrier p ∧ 0 ≤ w.1 := by
  refine ⟨fun h p => mem_of_dominates_const le_rfl P (hreg p) h, fun h => ?_⟩
  -- uniqueness across `{ψ = ψ(p)}`, for `ψ = φ` and `ψ = -φ`
  have key : ∀ (V : Opens (ℝ × (Fin 2 → ℝ))) (p : ℝ × (Fin 2 → ℝ)), p ∈ V → ∀ v ∈ (velocityEquation 2 0).Sol V, ∀ φ : ℝ × (Fin 2 → ℝ) → ℝ,
      ContDiffOn ℝ ∞ φ V → IncAt P.causal φ p → ∀ ε : ℝ, ε ≠ 0 → (∀ z : V, ε * φ z < ε * φ p → v z = c) →
      ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = c := by
    intro V p hp v hv φ hφ hinc ε hε hvu
    have hφp : ContDiffAt ℝ ∞ φ p := hφ.contDiffAt (V.isOpen.mem_nhds hp)
    have hinc' : ∀ w : ℝ × (Fin 2 → ℝ), w ∈ coneAt P.causal.carrier p → 0 < fderiv ℝ φ p w := fun w hw => by
      have h1 := hinc w hw
      unfold dAt at h1
      rw [mfderiv_eq_fderiv] at h1
      exact h1
    obtain ⟨h1, ⟨w₁, hw₁, hw₁'⟩, w₂, hw₂, hw₂'⟩ := h p
    have h3 : fderiv ℝ φ p (1, c) ≠ 0 := fun h0 => by
      rcases h1 with h1 | h1
      · exact (hinc' _ h1).ne' h0
      · have := hinc' _ h1
        rw [map_neg, h0, neg_zero] at this
        exact lt_irrefl _ this
    have h4 : ∃ w, fderiv ℝ φ p (0, w) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h5 : ∀ w : ℝ × (Fin 2 → ℝ), fderiv ℝ φ p w = w.1 * fderiv ℝ φ p (1, 0) := fun w => by
        conv_lhs => rw [show w = w.1 • ((1 : ℝ), (0 : Fin 2 → ℝ)) + (0, w.2) by ext <;> simp, map_add, map_smul, hcon, add_zero, smul_eq_mul]
      have h6 := hinc' _ hw₁
      have h7 := hinc' _ hw₂
      rw [h5] at h6 h7
      nlinarith [pos_of_mul_pos_right h7 hw₂', neg_of_mul_pos_right h6 hw₁']
    have h8 := eventuallyEq_const_of_lt (f := zeroExt V v) (c := c) (φ := fun z => ε * φ z) hp (fun z hz => hv z hz)
      (hφ.continuousOn.const_smul ε) ((contDiffAt_const.mul hφp).of_le (by simp))
      ((hφp.differentiableAt (by simp)).hasFDerivAt.const_mul ε) (by simpa using ⟨hε, h3⟩)
      (by obtain ⟨w, hw⟩ := h4; exact ⟨w, by simpa using ⟨hε, hw⟩⟩) fun z hz hlt => by rw [zeroExt_of_mem hz]; exact hvu ⟨z, hz⟩ hlt
    filter_upwards [h8] with z hz hzV
    rw [← hz, zeroExt_of_mem hzV]
  refine UniqueAcross.dominates hreg ⟨fun V p hp v hv φ hφ hinc hvu => ?_, fun V p hp v hv φ hφ hinc hvu => ?_⟩
  · exact key V p hp v hv φ (contMDiffOn_iff_contDiffOn.1 hφ) hinc 1 one_ne_zero fun z hz => hvu z (by linarith)
  · exact key V p hp v hv φ (contMDiffOn_iff_contDiffOn.1 hφ) hinc (-1) (by norm_num) fun z hz => hvu z (by linarith)

end Iff

end Causal.EulerVortex
