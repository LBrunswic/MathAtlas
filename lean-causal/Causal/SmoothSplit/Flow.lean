import Causal.OdeDependence.Flow
import Causal.Cone.Step.Slope
import Causal.Splitting

/-!
# A complete flow of a smooth field is smooth, and a complete field along which a function grows at unit speed

Target `T-loc-singular-smooth-splitting`. No label of ETT is certified. Manifolds without boundary, no causality.

* **`contMDiff_uncurry_of_isMIntegralCurve`**: `w` a field of class `C^∞` with global integral curves `t ↦ Φ t x` from every point: `(t, x) ↦ Φ t x` is `C^∞` on `ℝ × M`. No continuity in `x` is asked.
* `exists_isMIntegralCurve_reparam`: an integral curve of `f • X`, `f > 0`, defined for all times, along which `T` goes from `-∞` to `+∞`, is after a change of time an integral curve of `Y = X / dT(X)`, defined for all times.
* `contMDiff_dT`: `x ↦ dT(X x)` is `C^∞`.

## SCOPE (disclosed)

* Class `C^∞` only, and complete flows only. A maximal flow, smooth on its domain for a field without zeros, is in lean-lorentz (`Lorentz.PrecompactDiameter.Flow`), which depends on this package.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

namespace SmoothSplit

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The field read in a chart is `C^∞`. -/
theorem contDiffOn_chartField_infty {w : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, E) M))) (c : M) :
    ContDiffOn ℝ ∞ (ODEFlow.chartField w c) (extChartAt 𝓘(ℝ, E) c).target := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) c ⟨y, w y⟩).2) (chartAt E c).source := fun y hy ↦
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) c).contMDiffWithinAt_section _ (by simpa using hy)).1 (hw y).contMDiffWithinAt
  have h2 := h1.comp (contMDiffOn_extChartAt_symm (n := ∞) c) (fun z hz ↦ by simpa using (extChartAt 𝓘(ℝ, E) c).map_target hz)
  rw [contMDiffOn_iff_contDiffOn] at h2
  exact h2.congr fun z _ ↦ rfl

variable [CompleteSpace E] [T2Space M]

/-- **The flow is smooth for small times**: near each point, on a box `(-ε, ε) × U`. -/
theorem exists_contMDiffOn_of_isMIntegralCurve {w : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, E) M))) {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) w) (x₀ : M) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ Φ p.1 p.2) (Ioo (-ε) ε ×ˢ U) := by
  have hw1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, E) M)) := hw.of_le (by norm_cast)
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  have hopen : IsOpen φ.target := isOpen_extChartAt_target x₀
  obtain ⟨ε, hε, V, hVo, hxV, hVU, Ψ, h1, h2, h3, -⟩ := ContDiffOn.exists_localFlow (n := ⊤) (contDiffOn_chartField_infty hw x₀)
    (by simp) hopen (mem_extChartAt_target (I := 𝓘(ℝ, E)) x₀)
  refine ⟨ε, hε, φ.source ∩ φ ⁻¹' V, by
    rw [hφ, extChartAt_source]; exact isOpen_extChartAt_preimage x₀ hVo, ⟨mem_extChartAt_source x₀, hxV⟩, ?_⟩
  -- the flow is that of the chart
  have key : ∀ p ∈ Ioo (-ε) ε ×ˢ (φ.source ∩ φ ⁻¹' V), Φ p.1 p.2 = φ.symm (Ψ (p.1, φ p.2)) := by
    rintro ⟨t, x⟩ ⟨ht, hx, hxV'⟩
    have hc : IsMIntegralCurveOn (φ.symm ∘ fun s ↦ Ψ (s, φ x)) w (Ioo (-ε) ε) := fun s hs ↦
      (ODEFlow.hasMFDerivAt_symm_comp (h2 s hs _ hxV').2 (h2 s hs _ hxV').1).hasMFDerivWithinAt
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) (by constructor <;> linarith) hw1 ((hΦ x).isMIntegralCurveOn _) hc
      (by simp only [Function.comp_apply, h0, h1 _ hxV']; exact (φ.left_inv hx).symm) ht
  refine ContMDiffOn.congr ?_ key
  have k1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞ (fun p : ℝ × M ↦ (p.1, φ p.2)) (Ioo (-ε) ε ×ˢ (φ.source ∩ φ ⁻¹' V)) := by
    refine contMDiffOn_fst.prodMk_space ?_
    refine (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp contMDiffOn_snd fun p hp ↦ ?_
    have := hp.2.1
    rwa [hφ, extChartAt_source] at this
  have k2 : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ Ψ (Ioo (-ε) ε ×ˢ V) := contMDiffOn_iff_contDiffOn.2 h3
  exact (contMDiffOn_extChartAt_symm (n := ∞) x₀).comp (k2.comp k1 fun p hp ↦ ⟨hp.1, hp.2.2⟩) fun p hp ↦ (h2 _ hp.1 _ hp.2.2).1

/-- **A complete flow of a smooth field is smooth**, jointly in the time and the point. The integral curves are given one by one, no dependence on the point is asked. -/
theorem contMDiff_uncurry_of_isMIntegralCurve {w : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, E) M))) {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) w) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ Φ p.1 p.2) := by
  have hw1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, E) M)) := hw.of_le (by norm_cast)
  have hadd : ∀ a b x, Φ (a + b) x = Φ a (Φ b x) := fun a b x ↦
    congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hw1 (IsMIntegralCurve.comp_add (hΦ x) b) (hΦ (Φ b x))
      (by simp only [Function.comp_apply, zero_add, h0])) a
  rintro ⟨t, x⟩
  set G : Set ℝ := {s | ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ Φ p.1 p.2) (s, x)} with hG
  -- near `s₁`, one good time makes all of them good
  have key : ∀ s₁, ∃ N ∈ 𝓝 s₁, ∀ s ∈ N, s ∈ G → ∀ r ∈ N, r ∈ G := by
    intro s₁
    obtain ⟨ε, hε, U, hU, hxU, h1⟩ := exists_contMDiffOn_of_isMIntegralCurve hw h0 hΦ (Φ s₁ x)
    have hc : Continuous fun s ↦ Φ s x := continuous_iff_continuousAt.2 fun s ↦ (hΦ x s).1
    refine ⟨Ioo (s₁ - ε / 2) (s₁ + ε / 2) ∩ (fun s ↦ Φ s x) ⁻¹' U, inter_mem (Ioo_mem_nhds (by linarith) (by linarith))
      (hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)), fun s hs hsG r hr ↦ ?_⟩
    have k1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ Φ p.1 p.2) (r - s, Φ s x) :=
      h1.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨by linarith [hs.1.2, hr.1.1], by linarith [hs.1.1, hr.1.2]⟩, hs.2⟩)
    have k2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M ↦ Φ s p.2) (r, x) :=
      ContMDiffAt.comp (f := fun p : ℝ × M ↦ (s, p.2)) (g := fun p : ℝ × M ↦ Φ p.1 p.2) (r, x) hsG (contMDiffAt_const.prodMk contMDiffAt_snd)
    have k3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M ↦ p.1 - s) (r, x) := contMDiffAt_fst.sub contMDiffAt_const
    have k4 := ContMDiffAt.comp (f := fun p : ℝ × M ↦ (p.1 - s, Φ s p.2)) (g := fun p : ℝ × M ↦ Φ p.1 p.2) (r, x) k1 (k3.prodMk k2)
    refine k4.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
    change Φ p.1 p.2 = Φ (p.1 - s) (Φ s p.2)
    rw [← hadd, sub_add_cancel]
  have hop : IsOpen G := isOpen_iff_mem_nhds.2 fun s hs ↦ by
    obtain ⟨N, hN, h⟩ := key s
    exact mem_of_superset hN (h s (mem_of_mem_nhds hN) hs)
  have hcl : IsClosed G := isClosed_iff_nhds.2 fun s hs ↦ by
    obtain ⟨N, hN, h⟩ := key s
    obtain ⟨r, hr, hrG⟩ := hs N hN
    exact h r hr hrG s (mem_of_mem_nhds hN)
  have h00 : (0 : ℝ) ∈ G := by
    obtain ⟨ε, hε, U, hU, hxU, h1⟩ := exists_contMDiffOn_of_isMIntegralCurve hw h0 hΦ x
    exact h1.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨⟨by linarith, by linarith⟩, hxU⟩)
  exact (IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, h00⟩).ge (mem_univ t)

/-! ### Unit speed -/

omit [CompleteSpace E] [T2Space M] in
/-- The derivative of `T` along a smooth field is smooth. -/
theorem contMDiff_dT {T : M → ℝ} (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ T) {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun x ↦ dAt T (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M) := by
  have h1 : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ).tangent ∞ (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T) := ContMDiff.contMDiff_tangentMap hT (by simp)
  have h2 : ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞ (fun p : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦ p.2) := contMDiff_snd_tangentBundle_modelSpace _ _
  exact h2.comp (h1.comp hX)

/-- The derivative of a curve from its Fréchet derivative `L ∘ (r ↦ r • u)`. -/
theorem hasDerivAt_of_comp_smulRight' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → ℝ} {s : ℝ} {L : F →L[ℝ] ℝ} {u : F}
    (h : HasFDerivAt g (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight u)) s) : HasDerivAt g (L u) s := by
  simpa using h.hasDerivAt

omit [CompleteSpace E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The derivative of a function along an integral curve. -/
theorem hasDerivAt_comp_integralCurve {T : M → ℝ} {w : (x : M) → TangentSpace 𝓘(ℝ, E) x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ w)
    (hT : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x) (t : ℝ) :
    HasDerivAt (T ∘ γ) (dAt T (⟨γ t, w (γ t)⟩ : TangentBundle 𝓘(ℝ, E) M)) t := by
  exact hasDerivAt_of_comp_smulRight' (F := E) (L := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T (γ t) : E →L[ℝ] ℝ)) (u := (w (γ t) : E))
    (HasMFDerivAt.comp t (hT _).hasMFDerivAt (hγ t)).hasFDerivAt

omit [CompleteSpace E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem dAt_smul' (T : M → ℝ) (x : M) (c : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    dAt T (⟨x, c • v⟩ : TangentBundle 𝓘(ℝ, E) M) = c * dAt T (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) :=
  map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x : E →L[ℝ] ℝ) c v

omit [CompleteSpace E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **Unit speed.** `γ` is an integral curve of `f • X` for all times, `f > 0`, `dT(X) > 0`, and `T` goes from `-∞` to `+∞` along it. Then a change of time makes it an integral curve of
`X / dT(X)`, for all times, starting from the same point. -/
theorem exists_isMIntegralCurve_reparam {T : M → ℝ} (hT : ∀ x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x) {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hpos : ∀ x, 0 < dAt T (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) {f : M → ℝ} (hf : ∀ x, 0 < f x) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ fun x ↦ f x • X x) (hbot : Tendsto (T ∘ γ) atBot atBot) (htop : Tendsto (T ∘ γ) atTop atTop) :
    ∃ β : ℝ → M, β 0 = γ 0 ∧ IsMIntegralCurve β fun x ↦ (dAt T (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))⁻¹ • X x := by
  have hd : ∀ t, HasDerivAt (T ∘ γ) (f (γ t) * dAt T (⟨γ t, X (γ t)⟩ : TangentBundle 𝓘(ℝ, E) M)) t := fun t ↦
    (hasDerivAt_comp_integralCurve hγ hT t).congr_deriv (dAt_smul' T _ _ _)
  have hd0 : ∀ t, 0 < f (γ t) * dAt T (⟨γ t, X (γ t)⟩ : TangentBundle 𝓘(ℝ, E) M) := fun t ↦ mul_pos (hf _) (hpos _)
  have hcont : Continuous (T ∘ γ) := continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
  have hmono : StrictMono (T ∘ γ) := strictMono_of_deriv_pos fun t ↦ by rw [(hd t).deriv]; exact hd0 t
  -- the inverse of `T ∘ γ`
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective _ (hcont.surjective htop hbot)
  have he : ∀ r, (T ∘ γ) (e.symm r) = r := fun r ↦ e.apply_symm_apply r
  set θ : ℝ → ℝ := fun s ↦ e.symm (T (γ 0) + s) with hθ
  have hθd : ∀ s, HasDerivAt θ (f (γ (θ s)) * dAt T (⟨γ (θ s), X (γ (θ s))⟩ : TangentBundle 𝓘(ℝ, E) M))⁻¹ s := fun s ↦ by
    have h1 : HasDerivAt e.symm _ (T (γ 0) + s) := HasDerivAt.of_local_left_inverse (f := T ∘ γ) e.symm.continuous.continuousAt
      (hd _) (hd0 _).ne' (Eventually.of_forall he)
    exact h1.comp_const_add _ _
  refine ⟨γ ∘ θ, ?_, fun s ↦ ?_⟩
  · change γ (e.symm (T (γ 0) + 0)) = γ 0
    rw [add_zero, show T (γ 0) = e 0 from rfl, e.symm_apply_apply]
  · have h1 := HasMFDerivAt.comp s (hγ (θ s)) (hθd s).hasFDerivAt.hasMFDerivAt
    refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    set c := dAt T (⟨γ (θ s), X (γ (θ s))⟩ : TangentBundle 𝓘(ℝ, E) M)
    change ((1 : ℝ) * (f (γ (θ s)) * c)⁻¹) • (f (γ (θ s)) • (X (γ (θ s)) : E)) = (1 : ℝ) • (c⁻¹ • (X (γ (θ s)) : E))
    rw [one_mul, one_smul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ (hf _).ne', one_mul]

end SmoothSplit

end Causal
