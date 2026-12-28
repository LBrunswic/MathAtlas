import Lorentz.PrecompactDiameter
import Causal.Cone.Time.Theorem

/-!
# A vector field in an open cone field along which a time function grows at unit speed, and its complete flow

Programme target T-cone-smooth-splitting (`programme/roadmap.toml`; DEC-343), parts 1 and 2. **No label is marked**: the source is not ledgered. Source: P. Bernard, S. Suhr, *Lyapounov functions of closed cone
fields*, arXiv 1512.08410, proof of Corollary 1.8 (p. 8).

> We consider the vector field V(x) = ∇τ/|∇τ|², which has the property that dτ_x · V(x) = 1. Note that |dτ_x| ⩾ 1 hence |∇τ_x| ⩾ 1 hence |V(x)| ⩽ 1. As a consequence, the flow φ_t of V is complete.

* `exists_unit_field`: `Ω` an open cone field, nowhere empty, `dT > 0` on `Ω`: there is a `C^∞` vector field `V` in `Ω` with `dT(V) = 1`, glued by a partition of unity. The field of the source is a gradient, in general not causal.
* **`IsMaximalFlow.eq_univ_of_proper`**: the flow of a smooth field without zeros is complete, if `|dρ(V)| ≤ 1` for a proper `C¹` function `ρ`. This stands for « |V| ≤ 1 for a complete Riemannian metric ».

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-- `y ↦ dT(s y)` is smooth for a smooth function and a smooth vector field. -/
theorem contMDiffAt_dAt [IsManifold 𝓘(ℝ, E) ∞ M] {T : M → ℝ} (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ T) {s : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {x : M}
    (hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun y ↦ (⟨y, s y⟩ : TangentBundle 𝓘(ℝ, E) M)) x) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y ↦ Causal.dAt T ⟨y, s y⟩) x := by
  haveI : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  have h1 : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ).tangent ∞ (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T) := hT.contMDiff_tangentMap (by simp)
  have h2 := (h1 _).comp x hs
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).contMDiffAt.comp x h2

section Field

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **A smooth vector field in an open cone field with `dT(V) = 1`.** -/
theorem exists_unit_field {T : M → ℝ} (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ T) (Ω : Causal.OpenConeField E M) (hne : ∀ x, (Causal.coneAt Ω.carrier x).Nonempty)
    (hpos : ∀ p ∈ Ω.carrier, 0 < Causal.dAt T p) : ∃ V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧ ∀ x, (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω.carrier ∧ Causal.dAt T ⟨x, V x⟩ = 1 := by
  let t : ∀ x : M, Set (TangentSpace 𝓘(ℝ, E) x) := fun x ↦ {v | (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω.carrier ∧ Causal.dAt T ⟨x, v⟩ = 1}
  have hconv : ∀ x, Convex ℝ (t x) := fun x v hv w hw a b ha hb hab ↦ by
    refine ⟨(Ω.isCone x).convex hv.1 hw.1 ha hb hab, ?_⟩
    have h1 : Causal.dAt T ⟨x, a • v + b • w⟩ = a * Causal.dAt T ⟨x, v⟩ + b * Causal.dAt T ⟨x, w⟩ := by
      have key : ∀ (L : E →L[ℝ] ℝ) (v w : E), L (a • v + b • w) = a * L v + b * L w := fun L v w ↦ by simp
      exact key (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x) v w
    rw [h1, hv.2, hw.2, mul_one, mul_one, hab]
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : ∀ x : M, TangentSpace 𝓘(ℝ, E) x, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, s x⟩ : TangentBundle 𝓘(ℝ, E) M)) U ∧ ∀ y ∈ U, s y ∈ t y := fun x₀ ↦ by
    obtain ⟨v, hv⟩ := hne x₀
    let e : ∀ x : M, TangentSpace 𝓘(ℝ, E) x := FiberBundle.extend E (x := x₀) v
    obtain ⟨N, hN, he⟩ := FiberBundle.exists_contMDiffOn_extend 𝓘(ℝ, E) E (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (k := ∞) (x₀ := x₀) v
    have he : ∀ y ∈ interior N, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun y ↦ (⟨y, e y⟩ : TangentBundle 𝓘(ℝ, E) M)) y := fun y hy ↦ he.contMDiffAt (mem_interior_iff_mem_nhds.1 hy)
    have hx₀ := mem_interior_iff_mem_nhds.2 hN
    have he0 : e x₀ = v := FiberBundle.extend_apply_self E v
    have h1 : ∀ᶠ y in 𝓝 x₀, (⟨y, e y⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω.carrier :=
      (he x₀ hx₀).continuousAt.eventually (Ω.isOpen.mem_nhds (by beta_reduce; rw [he0]; exact hv))
    refine ⟨_, inter_mem h1 (isOpen_interior.mem_nhds hx₀), fun y ↦ (Causal.dAt T ⟨y, e y⟩)⁻¹ • e y, fun y hy ↦ ?_, fun y hy ↦ ⟨(Ω.isCone y).smul (inv_pos.2 (hpos _ hy.1)) hy.1, ?_⟩⟩
    · exact (((contMDiffAt_dAt hT (he y hy.2)).inv₀ (hpos _ hy.1).ne').smul_section (he y hy.2)).contMDiffWithinAt
    · have h2 : Causal.dAt T ⟨y, (Causal.dAt T ⟨y, e y⟩)⁻¹ • e y⟩ = (Causal.dAt T ⟨y, e y⟩)⁻¹ * Causal.dAt T ⟨y, e y⟩ :=
        (map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T y : E →L[ℝ] ℝ) _ _)
      rw [h2, inv_mul_cancel₀ (hpos _ hy.1).ne']
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, E) (F_fiber := E) (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) t hconv hloc
  exact ⟨s, s.contMDiff, hs⟩

end Field

section Complete

variable {V : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {I : M → Set ℝ} {Φ : ℝ → M → M}

/-- The derivative of a function along the flow. -/
theorem IsMaximalFlow.hasDerivAt (h : IsMaximalFlow V I Φ) {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f) {p : M} {t : ℝ} (ht : t ∈ I p) :
    HasDerivAt (fun s ↦ f (Φ s p)) (Causal.dAt f ⟨Φ t p, V (Φ t p)⟩) t := by
  have h1 := ((h.line p).integral t ht).hasMFDerivAt ((h.line p).isOpen.mem_nhds ht)
  let L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (Φ t p)
  have h2 : HasFDerivAt (fun s ↦ f (Φ s p)) (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t p) : E))) t := ((hf.mdifferentiable one_ne_zero (Φ t p)).hasMFDerivAt.comp t h1).hasFDerivAt
  refine h2.hasDerivAt.congr_deriv ?_
  have key : ∀ (L : E →L[ℝ] ℝ) (v : E), (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) 1 = L v := fun L v ↦ by simp
  exact key _ _

private theorem bound (h : IsMaximalFlow V I Φ) {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f) {c C : ℝ} (h1 : ∀ x, |Causal.dAt f ⟨x, V x⟩ - c| ≤ C) {p : M} {t : ℝ} (ht : t ∈ I p) :
    |f (Φ t p) - f p - c * t| ≤ C * |t| := by
  have h2 := (h.line p).ordConnected.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ f (Φ s p) - c * s) (C := C)
    (fun s hs ↦ ((h.hasDerivAt hf hs).sub ((hasDerivAt_id s).const_mul c)).hasDerivWithinAt) (fun s _ ↦ by simpa using h1 _) (h.zero_mem p) ht
  simp only [h.zero, mul_zero, sub_zero, Real.norm_eq_abs] at h2
  convert h2 using 2; ring

theorem IsMaximalFlow.time_eq (h : IsMaximalFlow V I Φ) {T : M → ℝ} (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T) (h1 : ∀ x, Causal.dAt T ⟨x, V x⟩ = 1) {p : M} {t : ℝ} (ht : t ∈ I p) :
    T (Φ t p) = T p + t := by
  have h2 := bound h hT (c := 1) (C := 0) (fun x ↦ by rw [h1, sub_self, abs_zero]) ht
  rw [zero_mul, one_mul] at h2
  linarith [abs_nonpos_iff.1 h2]

theorem IsMaximalFlow.abs_sub_le (h : IsMaximalFlow V I Φ) {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) (h1 : ∀ x, |Causal.dAt ρ ⟨x, V x⟩| ≤ 1) {p : M} {t : ℝ} (ht : t ∈ I p) :
    |ρ (Φ t p) - ρ p| ≤ |t| := by
  simpa using bound h hρ (c := 0) (C := 1) (fun x ↦ by rw [sub_zero]; exact h1 x) ht

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The flow is complete.** -/
theorem IsMaximalFlow.eq_univ_of_proper [T2Space M] (h : IsMaximalFlow V I Φ) (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M))) (h0 : ∀ x, V x ≠ 0)
    {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) (hprop : IsProperMap ρ) (h1 : ∀ x, |Causal.dAt ρ ⟨x, V x⟩| ≤ 1) (p : M) : I p = univ := by
  refine IsClopen.eq_univ ⟨isClosed_of_closure_subset fun t ht ↦ ?_, (h.line p).isOpen⟩ ⟨0, h.zero_mem p⟩
  haveI : (𝓝[I p] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ht
  -- near the time `t` the curve is in a compact set
  have hK : IsCompact (ρ ⁻¹' Icc (ρ p - (|t| + 1)) (ρ p + (|t| + 1))) := hprop.isCompact_preimage isCompact_Icc
  have h2 : ∀ᶠ s in 𝓝[I p] t, Φ s p ∈ ρ ⁻¹' Icc (ρ p - (|t| + 1)) (ρ p + (|t| + 1)) := by
    have h3 : ∀ᶠ s : ℝ in 𝓝 t, |s| < |t| + 1 := continuous_abs.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, h3.filter_mono nhdsWithin_le_nhds] with s hs hs'
    have h4 := abs_le.1 ((h.abs_sub_le hρ h1 hs).trans hs'.le)
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt (f := 𝓝[I p] t) (u := fun s ↦ Φ s p) (le_principal_iff.2 h2)
  -- the flow has a uniform duration near `y`
  obtain ⟨d, Δ, ε, φ, hφ⟩ := IsMaximalFlow.exists_flowChart hV h0 y
  have hΔ := hφ.pos_time
  have h5 : ∀ᶠ q in 𝓝 y, q ∈ φ.source ∧ |φ q 0| < Δ / 2 := by
    refine (show ∀ᶠ q in 𝓝 y, q ∈ φ.source from φ.open_source.mem_nhds hφ.mem_source).and ?_
    have h6 : ContinuousAt (fun q ↦ |φ q 0|) y := ((by fun_prop : Continuous fun z : CoordSpace d ↦ |z 0|).continuousAt).comp (φ.continuousAt hφ.mem_source)
    exact h6.eventually (gt_mem_nhds (by beta_reduce; rw [hφ.centred]; simpa using hΔ))
  have h7 : ∀ᶠ s in 𝓝[I p] t, |t - s| < Δ / 2 := by
    have h8 : ContinuousAt (fun s : ℝ ↦ |t - s|) t := by fun_prop
    exact (h8.eventually (gt_mem_nhds (by simpa using hΔ))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨h9, h10⟩, h11, h12⟩ := ((hy.frequently h5).and_eventually (h7.and self_mem_nhdsWithin)).exists
  have h13 := abs_lt.1 h10
  have h14 := abs_lt.1 h11
  have h15 := h.mem_of_mem h12 (h.flowChart hφ h9 (t := t - s) ⟨by linarith [h13.1, h14.1], by linarith [h13.2, h14.2]⟩).1
  rwa [add_sub_cancel] at h15

end Complete

end Lorentz
