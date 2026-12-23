import Lorentz.PrecompactDiameter.Flow

/-!
# The map `χ₂(s, y) = Φ_s(ψ(y))`

Programme target T-loc-c0-spacelike-diameter (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, Theorem 5.7, `:1241–1245`, and its proof, `:1249–1421`. Line numbers refer to this file.
**No label is marked.** Step 1, `:1260–1283`.

* `exists_local_inverse`: the inverse function theorem for a map `ℝ^{d+1} → M`. (`exists_chart_of_parametrisation` in `Lorentz/FlowChart/` is the form for a map given in a chart of `M`, with a box as image.)
* `flowParam`: `χ₂`. `IsMaximalFlow.mfderiv_flowParam_zero`: `dχ₂ = w₀ T + dψ(w')` at time `0`. **`IsMaximalFlow.injective_mfderiv_flowParam`**: `dχ₂` is injective where `T` is not tangent to `ψ`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `ψ` a smooth embedding | ⚠ weakened: smooth at the point, with an injective differential |
| `T` and `dψ(∂/∂x_i)` linearly independent (`:1283`) | ✓ as: `T` is not in the image of `dψ` |

## SCOPE (disclosed)

* No metric here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] {d : ℕ}
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The inverse function theorem for a map `ℝ^{d+1} → M`**: `F` smooth at `x` with an injective differential, `dim M = d + 1`, has a local inverse `s` at `F(x)`, smooth there. -/
theorem exists_local_inverse (hd : finrank ℝ E = d + 1) {F : CoordSpace d → M} {x : CoordSpace d} (hF : ContMDiffAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ F x)
    (hinj : Injective (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) F x)) : ∃ s : M → CoordSpace d, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ∞ s (F x) ∧ s (F x) = x ∧
      (∀ᶠ q in 𝓝 (F x), F (s q) = q) ∧ ∀ᶠ z in 𝓝 x, s (F z) = z := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  set e := chartAt E (F x) with he
  have hxe : F x ∈ e.source := mem_chart_source E (F x)
  have hem : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e (F x) := contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hxe
  have hK : ContDiffAt ℝ ∞ (e ∘ F) x := contMDiffAt_iff_contDiffAt.1 (hem.comp x hF)
  -- the differential
  let A : CoordSpace d →L[ℝ] E := mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) F x
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (F x)
  have hKd : HasFDerivAt (e ∘ F) (B ∘L A) x :=
    ((hem.mdifferentiableAt hn).hasMFDerivAt.comp x (hF.mdifferentiableAt hn).hasMFDerivAt).hasFDerivAt
  have hB : Injective B := (injective_iff_map_eq_zero B).2 fun v hv ↦ by
    have h1 := (Metric.mdifferentiable_of_mem_maximalAtlas (E := E) (IsManifold.chart_mem_maximalAtlas (F x))).symm_comp_deriv hxe
    have h2 := congrArg (fun L : E →L[ℝ] E ↦ L v) h1
    let C : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e (F x))
    have h3 : C (B v) = v := h2
    rw [hv, map_zero] at h3
    exact h3.symm
  let L : CoordSpace d ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (B ∘L A) (LinearMap.ker_eq_bot.2 (hB.comp hinj)) (LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ((B ∘L A : CoordSpace d →L[ℝ] E) : CoordSpace d →ₗ[ℝ] E)) (by simp [hd])).1 (hB.comp hinj)))
  have hL : HasFDerivAt (e ∘ F) (L : CoordSpace d →L[ℝ] E) x := hKd
  set Ψ := hK.toOpenPartialHomeomorph (e ∘ F) hL hn with hΨ
  have hxΨ : x ∈ Ψ.source := hK.mem_toOpenPartialHomeomorph_source hL hn
  have hΨa : ∀ z, Ψ z = e (F z) := fun _ ↦ rfl
  have hinv : ContDiffAt ℝ ∞ Ψ.symm (e (F x)) := hK.to_localInverse hL hn
  have hsym : Ψ.symm (e (F x)) = x := Ψ.left_inv hxΨ
  have hsc : ContinuousAt (fun q ↦ Ψ.symm (e q)) (F x) := hinv.continuousAt.comp (f := e) hem.continuousAt
  refine ⟨fun q ↦ Ψ.symm (e q), hinv.contMDiffAt.comp (F x) hem, hsym, ?_, ?_⟩
  · have h1 : ∀ᶠ q in 𝓝 (F x), e q ∈ Ψ.target := hem.continuousAt.eventually (Ψ.open_target.mem_nhds (Ψ.map_source hxΨ))
    have h2 : ∀ᶠ q in 𝓝 (F x), F (Ψ.symm (e q)) ∈ e.source := by
      have h3 : ContinuousAt F (Ψ.symm (e (F x))) := by rw [hsym]; exact hF.continuousAt
      refine (ContinuousAt.comp (g := F) (f := fun q ↦ Ψ.symm (e q)) h3 hsc).eventually (e.open_source.mem_nhds ?_)
      simp only [comp_apply]; rw [hsym]; exact hxe
    filter_upwards [h1, h2, e.open_source.mem_nhds hxe] with q hq1 hq2 hq3
    have h4 : e (F (Ψ.symm (e q))) = e q := Ψ.right_inv hq1
    exact e.injOn hq2 hq3 h4
  · filter_upwards [Ψ.open_source.mem_nhds hxΨ] with z hz using Ψ.left_inv hz

variable {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {I : M → Set ℝ} {Φ : ℝ → M → M} (h : IsMaximalFlow T I Φ)
  (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M))) (h0 : ∀ x, T x ≠ 0) {ψ : EuclideanSpace ℝ (Fin d) → M}

/-- **The map `χ₂`** (`:1262`), `(s, y) ↦ Φ_s(ψ(y))`. -/
def flowParam (Φ : ℝ → M → M) (ψ : EuclideanSpace ℝ (Fin d) → M) (x : CoordSpace d) : M := Φ (x 0) (ψ (spacePart d x))

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedAddCommGroup E] [ChartedSpace E M] [TopologicalSpace M] in
theorem flowParam_flowPoint (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : flowParam Φ ψ (flowPoint s y) = Φ s (ψ y) := by
  rw [flowParam, spacePart_flowPoint, flowPoint_zero]

namespace IsMaximalFlow

include h hT h0

/-- `χ₂` is defined and smooth near `(s, y)`, if `ψ` is smooth near `y` and `s` is a time of the flow line of `ψ(y)`. -/
theorem contMDiffAt_flowParam {x : CoordSpace d} (hψ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ ψ (spacePart d x)) (hx : x 0 ∈ I (ψ (spacePart d x))) :
    (∀ᶠ z in 𝓝 x, z 0 ∈ I (ψ (spacePart d z))) ∧ ContMDiffAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ (flowParam Φ ψ) x :=
  h.contMDiffAt hT h0 (q := fun z ↦ ψ (spacePart d z)) (t := fun z : CoordSpace d ↦ z 0)
    (hψ.comp x (spacePart d).contDiff.contMDiff.contMDiffAt) (by fun_prop : ContDiff ℝ ∞ fun z : CoordSpace d ↦ z 0).contMDiff.contMDiffAt hx

/-- **The differential of `χ₂` at `(0, y)`** (`:1277–1281`): `dχ₂(w) = w₀ T + dψ(w')`. -/
theorem mfderiv_flowParam_zero {y : EuclideanSpace ℝ (Fin d)} (hψ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ ψ y) (w : CoordSpace d) :
    (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) (flowPoint 0 y) w : E) = w 0 • (T (ψ y) : E) + mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y (spacePart d w) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have e0 : spacePart d (flowPoint 0 y) = y := spacePart_flowPoint 0 y
  have hF := (h.contMDiffAt_flowParam hT h0 (x := flowPoint 0 y) (by rwa [e0]) (by rw [e0]; exact h.zero_mem _)).2
  have hFd := (hF.mdifferentiableAt hn).hasMFDerivAt
  let A : CoordSpace d →L[ℝ] E := mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) (flowPoint 0 y)
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y
  -- along the flow
  have h1 : A (stdVec 0) = T (ψ y) := by
    have hl := h.line (ψ y)
    have b1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s ↦ Φ s (ψ y)) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (T (Φ 0 (ψ y)) : E)) :=
      (hl.integral 0 hl.zero_mem).hasMFDerivAt (hl.isOpen.mem_nhds hl.zero_mem)
    have b2 : HasDerivAt (fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) (stdVec 0) 0 := by
      have b3 : (fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) = fun s ↦ flowPoint 0 y + s • stdVec 0 := by
        ext1 s; rw [← flowPoint_add, zero_add]
      rw [b3]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (stdVec 0 : CoordSpace d)).const_add (flowPoint 0 y)
    have b4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s ↦ Φ s (ψ y)) 0 (A ∘L ContinuousLinearMap.toSpanSingleton ℝ (stdVec 0 : CoordSpace d)) := by
      have b5 := HasMFDerivAt.comp (0 : ℝ) hFd b2.hasFDerivAt.hasMFDerivAt
      have b6 : (flowParam Φ ψ ∘ fun s : ℝ ↦ (flowPoint s y : CoordSpace d)) = fun s ↦ Φ s (ψ y) := funext fun s ↦ flowParam_flowPoint s y
      rwa [b6] at b5
    have b7 := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) (hasMFDerivAt_unique b4 b1)
    have b8 : A (stdVec 0) = (T (Φ 0 (ψ y)) : E) := by
      have c1 : A ((1 : ℝ) • (stdVec 0 : CoordSpace d)) = (1 : ℝ) • (T (Φ 0 (ψ y)) : E) := b7
      rwa [one_smul, one_smul] at c1
    exact b8.trans (congrArg (fun q ↦ (T q : E)) (h.zero (ψ y)))
  -- along the slice
  have h2 : ∀ v : EuclideanSpace ℝ (Fin d), A (flowPoint 0 v) = B v := fun v ↦ by
    let i₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] CoordSpace d := (timeSpaceEquiv d : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] CoordSpace d) ∘L ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))
    have b1 : ∀ v, i₀ v = flowPoint 0 v := fun v ↦ rfl
    have b2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) (flowParam Φ ψ ∘ i₀) y (A ∘L i₀) := HasMFDerivAt.comp y hFd i₀.hasFDerivAt.hasMFDerivAt
    have b3 : flowParam Φ ψ ∘ i₀ = ψ := funext fun v ↦ by rw [comp_apply, b1, flowParam_flowPoint, h.zero]
    rw [b3] at b2
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] E ↦ L v) (hasMFDerivAt_unique b2 (hψ.mdifferentiableAt hn).hasMFDerivAt)
  have h3 : w = w 0 • (stdVec 0 : CoordSpace d) + flowPoint 0 (spacePart d w) := by
    rw [add_comm, ← flowPoint_add, zero_add, flowPoint_spacePart]
  let t : E := T (ψ y)
  change A w = w 0 • t + B (spacePart d w)
  conv_lhs => rw [h3]
  rw [map_add, map_smul, h2, show A (stdVec 0) = t from h1]

/-- **`χ₂` is a local diffeomorphism** (`:1275–1283`) at `(s, y)`, if `T` is not tangent to `ψ` at `y`. -/
theorem injective_mfderiv_flowParam {s : ℝ} {y : EuclideanSpace ℝ (Fin d)} (hψ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ ψ y) (hs : s ∈ I (ψ y))
    (hinj : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y))
    (htr : ∀ v : EuclideanSpace ℝ (Fin d), (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y v : E) ≠ T (ψ y)) :
    Injective (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) (flowPoint s y)) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have e0 : spacePart d (flowPoint 0 y) = y := spacePart_flowPoint 0 y
  obtain ⟨hF0, hF⟩ := h.contMDiffAt_flowParam hT h0 (x := flowPoint 0 y) (by rwa [e0]) (by rw [e0]; exact h.zero_mem _)
  have hFx : flowParam Φ ψ (flowPoint 0 y) = ψ y := by rw [flowParam_flowPoint, h.zero]
  -- at `s = 0`
  have h1 : Injective (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) (flowPoint 0 y)) := by
    refine (injective_iff_map_eq_zero _).2 fun (w : CoordSpace d) hw ↦ ?_
    have b1 := (h.mfderiv_flowParam_zero hT h0 hψ w).symm.trans hw
    let B : EuclideanSpace ℝ (Fin d) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ψ y
    let t : E := T (ψ y)
    have b1 : w 0 • t + B (spacePart d w) = 0 := b1
    have b2 : w 0 = 0 := by
      by_contra hne
      refine htr (-(w 0)⁻¹ • spacePart d w) ?_
      change B (-(w 0)⁻¹ • spacePart d w) = t
      rw [map_smul, eq_neg_of_add_eq_zero_right b1, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [b2, zero_smul, zero_add] at b1
    have b3 : spacePart d w = 0 := hinj (b1.trans (map_zero B).symm)
    have b4 := eq_smul_stdVec_of_spacePart_eq_zero b3
    rw [b4, b2, zero_smul]; rfl
  -- the flow `Φ_s` is a local diffeomorphism
  obtain ⟨hs1, hs2⟩ := h.contMDiffAt hT h0 (q := fun p : M ↦ p) (t := fun _ ↦ s) (x₀ := ψ y) contMDiffAt_id contMDiffAt_const hs
  obtain ⟨hs3, hs4⟩ := h.contMDiffAt hT h0 (q := fun p : M ↦ p) (t := fun _ ↦ -s) (x₀ := Φ s (ψ y)) contMDiffAt_id contMDiffAt_const (h.neg_apply hs).1
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ s) (ψ y)
  let D' : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ (-s)) (Φ s (ψ y))
  have hD : Injective D := by
    have b1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ (-s) ∘ Φ s) (ψ y) (D' ∘L D) :=
      HasMFDerivAt.comp (ψ y) (hs4.mdifferentiableAt hn).hasMFDerivAt (hs2.mdifferentiableAt hn).hasMFDerivAt
    have b2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ (-s) ∘ Φ s) (ψ y) (ContinuousLinearMap.id ℝ E) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, E)) (ψ y)).congr_of_eventuallyEq (hs1.mono fun p hp ↦ (h.neg_apply hp).2)
    have b3 := hasMFDerivAt_unique b1 b2
    exact LeftInverse.injective (g := D') fun v ↦ congrArg (fun L : E →L[ℝ] E ↦ L v) b3
  let A : CoordSpace d →L[ℝ] E := mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) (flowPoint 0 y)
  let r : CoordSpace d → CoordSpace d := fun z ↦ z - s • stdVec 0
  have hr : r (flowPoint s y) = flowPoint 0 y := by
    change flowPoint s y - s • stdVec 0 = _
    rw [sub_eq_iff_eq_add, ← flowPoint_add, zero_add]
  have hrd : HasMFDerivAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, CoordSpace d) r (flowPoint s y) (ContinuousLinearMap.id ℝ (CoordSpace d)) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (flowPoint s y : CoordSpace d)).sub_const _).hasMFDerivAt
  have hc1 : HasMFDerivAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ ∘ r) (flowPoint s y) (A ∘L ContinuousLinearMap.id ℝ (CoordSpace d)) := by
    refine HasMFDerivAt.comp (flowPoint s y) ?_ hrd
    rw [hr]; exact (hF.mdifferentiableAt hn).hasMFDerivAt
  have hc2 : HasMFDerivAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (Φ s ∘ (flowParam Φ ψ ∘ r)) (flowPoint s y) (D ∘L (A ∘L ContinuousLinearMap.id ℝ (CoordSpace d))) := by
    refine HasMFDerivAt.comp (flowPoint s y) ?_ hc1
    rw [comp_apply, hr, hFx]; exact (hs2.mdifferentiableAt hn).hasMFDerivAt
  have hsp : ∀ z : CoordSpace d, spacePart d (r z) = spacePart d z := fun z ↦ by
    change spacePart d (z - s • stdVec 0) = _
    rw [map_sub, map_smul, spacePart_stdVec_zero, smul_zero, sub_zero]
  have hr0 : ∀ z : CoordSpace d, r z 0 = z 0 - s := fun z ↦ by simp [r]
  obtain ⟨hG0, -⟩ := h.contMDiffAt_flowParam hT h0 (x := flowPoint s y) (by rwa [spacePart_flowPoint]) (by rw [spacePart_flowPoint]; exact hs)
  have hrc : Tendsto r (𝓝 (flowPoint s y)) (𝓝 (flowPoint 0 y)) := by
    have : ContinuousAt r (flowPoint s y) := by fun_prop
    rwa [ContinuousAt, hr] at this
  have hev : flowParam Φ ψ =ᶠ[𝓝 (flowPoint s y)] Φ s ∘ (flowParam Φ ψ ∘ r) := by
    filter_upwards [hG0, hrc.eventually hF0] with z hz1 hz2
    rw [hsp, hr0] at hz2
    change _ = Φ s (Φ (r z 0) (ψ (spacePart d (r z))))
    rw [hsp, hr0, (h.add hz2 (t := s) (by rwa [sub_add_cancel])).2, sub_add_cancel]
    rfl
  have hfin := (hc2.congr_of_eventuallyEq hev).mfderiv
  rw [hfin]
  exact hD.comp h1

end IsMaximalFlow

end Lorentz
