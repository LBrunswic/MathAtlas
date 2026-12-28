import Lorentz.SecondBianchi.Frame
import Lorentz.HyperbolicSystem.Maxwell
import Lorentz.OdeDependence.Names

/-!
# The frame parallel along `∂_t`

Target T-loc-vacuum-reduced-system (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

`Γ` is a Christoffel map on `ℝ × K`, `∂_t = (1, 0)`; `K` a normed space, of finite dimension where it is said.

* `eventually_eq_zero_of_transport`: a C¹ map with `|∂_t f| ≤ C |f|` near `(0, y₀)`, zero on the slice `t = 0`, is zero near `(0, y₀)`.
* `IsParallelFrame Γ m A y₀`: near `(0, y₀)`, `A` is C^m and `∂_t (A v) = -Γ(∂_t, A v)`; `A(0, y) = id` for `y` near `y₀`.
* **`exists_isParallelFrame`**: it exists and is C^m jointly in `(t, y)`, for `Γ` of class C^m near `(0, y₀)`, `m ≥ 1` finite or `∞`.
  `IsParallelFrame.isInvertible`: it is invertible near `(0, y₀)`.
* `fderiv_zero`, `frameConn_zero`, `frameCurvature_zero`: `DA`, `ω`, `𝓡` on the slice: `ω(u)v = Γ(u, v) - u_t Γ(∂_t, v)`, `𝓡 = R`.
* When `Γ(∂_t, ∂_t) = 0`: `apply_time`, `A ∂_t = ∂_t`; **`frameConn_time`, `ω(∂_t) = 0`**; and, for `Γ` symmetric, **`fderiv_time`, the transport equation
  `∂_t A u = -A ω(u)∂_t`.**

`ω` and `𝓡` are `frameConn`, `frameCurvature` of `SecondBianchi/Frame`.

## Hypothesis checklist

| the target | here |
|---|---|
| a metric `-dt² + h(t, y)` | ⚠ weakened: any `Γ`; `Γ(∂_t, ∂_t) = 0` and `Γ` symmetric where they are used |
| `K` of finite dimension | ⚠ weakened to complete for the existence and the invertibility, not used on the slice; carried for `eventually_eq_zero_of_transport` and from `apply_time` on |

## SCOPE (disclosed)

* The frame is given near one point of the slice, not on a prescribed neighbourhood. Its uniqueness is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

theorem hasDerivAt_line (t : ℝ) (y : K) : HasDerivAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : K)) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t y)

omit [NormedSpace ℝ K] in
/-- The points of the slice near `(0, y₀)`. -/
theorem eventually_slice {P : ℝ × K → Prop} {y₀ : K} (h : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), P p) : ∀ᶠ y in 𝓝 y₀, P (0, y) :=
  (by fun_prop : ContinuousAt (fun y : K ↦ ((0 : ℝ), y)) y₀).eventually h

omit [NormedSpace ℝ K] in
/-- The foot `(0, y)` of a point `(t, y)` near `(0, y₀)`. -/
theorem eventually_foot {P : K → Prop} {y₀ : K} (h : ∀ᶠ y in 𝓝 y₀, P y) : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), P p.2 :=
  (continuousAt_snd (p := ((0 : ℝ), y₀))).eventually h

/-- **Uniqueness for a transport equation along `∂_t`**: a C¹ map `f` with `|∂_t f| ≤ C |f|` near `(0, y₀)`, zero on the slice, is zero near `(0, y₀)`. -/
theorem eventually_eq_zero_of_transport [FiniteDimensional ℝ K] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f : ℝ × K → W} {y₀ : K} {C : ℝ} (hf : ContDiffAt ℝ 1 f (0, y₀)) (h : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ‖fderiv ℝ f p (1, 0)‖ ≤ C * ‖f p‖)
    (h0 : ∀ᶠ y in 𝓝 y₀, f (0, y) = 0) : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), f p = 0 := by
  have hd : fderiv ℝ (fun p : ℝ × K ↦ p.1) (0, y₀) = ContinuousLinearMap.fst ℝ ℝ K := hasFDerivAt_fst.fderiv
  have hz : ∀ p, C * (‖f p‖ + ‖fun _ : Fin 0 ↦ (0 : ℝ)‖ + ‖fun _ _ : Fin 0 ↦ (0 : ℝ)‖) = C * ‖f p‖ := fun p ↦ by
    have e1 : ‖fun _ : Fin 0 ↦ (0 : ℝ)‖ = 0 := norm_zero
    have e2 : ‖fun _ _ : Fin 0 ↦ (0 : ℝ)‖ = 0 := norm_zero
    rw [e1, e2, add_zero, add_zero]
  have key := SymmetricHyperbolic.eventuallyEq_zero_maxwell (ι := Fin 0) (Z := ℝ) (v := f) (F := fun _ _ ↦ 0) (G := fun _ _ _ ↦ 0) (C := C)
    (H := fun _ i _ ↦ i.elim0) (X := fun i _ ↦ i.elim0) (Y := fun _ ↦ ((1 : ℝ), (0 : K))) (φ := fun p ↦ p.1) (x₀ := ((0 : ℝ), y₀))
    contDiffAt_const (fun i ↦ i.elim0) (contDiffAt_pi.2 fun i ↦ i.elim0) (.of_forall fun _ i ↦ i.elim0)
    (fun ξ hξ ↦ absurd (Subsingleton.elim ξ 0) hξ) contDiffAt_fst rfl (by simp [hd]) (fun i ↦ i.elim0) hf contDiffAt_const contDiffAt_const
    (.of_forall fun _ i ↦ i.elim0) (h.mono fun p hp ↦ hp.trans_eq (hz p).symm) (.of_forall fun _ i ↦ i.elim0) (.of_forall fun _ i ↦ i.elim0) ?_
  · exact key.1
  · filter_upwards [eventually_foot h0] with p hp hp0
    have : p = (0, p.2) := Prod.ext hp0 rfl
    exact ⟨by rw [this, hp], rfl, rfl⟩

/-! ### The parallel frame -/

/-- **`A` is a frame parallel along `∂_t` near `(0, y₀)`** for the Christoffel map `Γ`, of class C^m, equal to the identity on the slice `t = 0`:
`∂_t (A v) + Γ(∂_t, A v) = 0`. -/
structure IsParallelFrame (Γ : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K) (m : ℕ∞ω) (A : ℝ × K → ℝ × K →L[ℝ] ℝ × K) (y₀ : K) : Prop where
  contDiffAt : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ContDiffAt ℝ m A p
  zero : ∀ᶠ y in 𝓝 y₀, A (0, y) = .id ℝ (ℝ × K)
  parallel : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ v, fderiv ℝ A p (1, 0) v = -Γ p (1, 0) (A p v)

/-- **The parallel frame exists**, near every point of the slice, and it is of the class of `Γ`, jointly in `(t, y)`. -/
theorem exists_isParallelFrame [CompleteSpace K] {Γ : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K} {y₀ : K} {m : ℕ∞} (hm : m ≠ 0)
    (hΓ : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ContDiffAt ℝ m Γ p) : ∃ A, IsParallelFrame Γ m A y₀ := by
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 hΓ
  let f : (ℝ × K) × (ℝ × K →L[ℝ] ℝ × K) → (ℝ × K) × (ℝ × K →L[ℝ] ℝ × K) := fun q ↦ ((1, 0), -((Γ q.1 (1, 0)) ∘L q.2))
  have hf : ContDiffOn ℝ m f (O ×ˢ univ) := fun q hq ↦ by
    have h1 : ContDiffAt ℝ m (fun q : (ℝ × K) × (ℝ × K →L[ℝ] ℝ × K) ↦ Γ q.1) q := (hO q.1 hq.1).comp q contDiffAt_fst
    exact (contDiffAt_const.prodMk ((h1.clm_apply contDiffAt_const).clm_comp contDiffAt_snd).neg).contDiffWithinAt
  obtain ⟨ε, hε, V, hV, hxV, -, Φ, hΦ0, hΦ, hΦs, -⟩ := hf.exists_localFlow hm (hOo.prod isOpen_univ)
    (x₀ := (((0 : ℝ), y₀), .id ℝ (ℝ × K))) ⟨hyO, mem_univ _⟩
  let j : K → (ℝ × K) × (ℝ × K →L[ℝ] ℝ × K) := fun y ↦ ((0, y), .id ℝ (ℝ × K))
  have hj : ContDiff ℝ m j := by fun_prop
  have hjV : ∀ᶠ y in 𝓝 y₀, j y ∈ V := hj.continuous.continuousAt.eventually (hV.mem_nhds hxV)
  have hbox : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), p.1 ∈ Ioo (-ε) ε ∧ j p.2 ∈ V :=
    ((continuousAt_fst (p := ((0 : ℝ), y₀))).eventually (isOpen_Ioo.mem_nhds (by simp [hε]))).and (eventually_foot hjV)
  -- the first component of the flow is the time line
  have h1 : ∀ y, j y ∈ V → ∀ t ∈ Ioo (-ε) ε, (Φ (t, j y)).1 = (t, y) := fun y hy t ht ↦ by
    have d1 : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun s ↦ (Φ (s, j y)).1) ((1 : ℝ), (0 : K)) s := fun s hs ↦
      (hΦ s hs _ hy).2.fst
    exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo (fun s hs ↦ (d1 s hs).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ (hasDerivAt_line s y).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (d1 s hs).deriv.trans (hasDerivAt_line s y).deriv.symm) (x := 0) (by simp [hε]) (by simp [hΦ0 _ hy, j]) ht
  have hA : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ContDiffAt ℝ m (fun p : ℝ × K ↦ (Φ (p.1, j p.2)).2) p := hbox.mono fun p hp ↦
    contDiffAt_snd.comp p (ContDiffAt.comp p (g := Φ) (f := fun p : ℝ × K ↦ (p.1, j p.2))
      (hΦs.contDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨hp.1, hp.2⟩)) (contDiffAt_fst.prodMk (hj.contDiffAt.comp p contDiffAt_snd)))
  refine ⟨fun p ↦ (Φ (p.1, j p.2)).2, hA, hjV.mono fun y hy ↦ ?_, ?_⟩
  · change (Φ (0, j y)).2 = _
    rw [hΦ0 _ hy]
  · filter_upwards [hA, hbox] with p hp hb v
    have d1 := (hp.differentiableAt (by exact_mod_cast hm)).hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_line p.1 p.2)
    have d2 := (hΦ p.1 hb.1 _ hb.2).2.snd
    have d3 := d1.unique d2
    rw [d3]
    change -(Γ (Φ (p.1, j p.2)).1 (1, 0) ((Φ (p.1, j p.2)).2 v)) = _
    rw [h1 p.2 hb.2 p.1 hb.1]

namespace IsParallelFrame

variable {Γ : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K} {m : ℕ∞ω} {A : ℝ × K → ℝ × K →L[ℝ] ℝ × K} {y₀ : K}

theorem of_le {n : ℕ∞ω} (h : IsParallelFrame Γ m A y₀) (hn : n ≤ m) : IsParallelFrame Γ n A y₀ :=
  ⟨h.contDiffAt.mono fun _ hp ↦ hp.of_le hn, h.zero, h.parallel⟩

/-- The frame is invertible near `(0, y₀)`. -/
theorem isInvertible [CompleteSpace K] (h : IsParallelFrame Γ m A y₀) : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), (A p).IsInvertible := by
  have h1 := h.contDiffAt.self_of_nhds.continuousAt
  have h2 : A (0, y₀) = ((ContinuousLinearEquiv.refl ℝ (ℝ × K) : (ℝ × K) ≃L[ℝ] (ℝ × K)) : ℝ × K →L[ℝ] ℝ × K) := h.zero.self_of_nhds
  rw [ContinuousAt, h2] at h1
  exact (h1.eventually (ContinuousLinearEquiv.nhds _)).mono fun p ⟨e, he⟩ ↦ ⟨e, he⟩

/-- Along the slice the derivative of the frame is that of a map constant on it: `DA(u) = -u_t Γ(∂_t, ·)`. -/
theorem fderiv_zero (h : IsParallelFrame Γ m A y₀) (hm : m ≠ 0) :
    ∀ᶠ y in 𝓝 y₀, ∀ u v, fderiv ℝ A (0, y) u v = -(u.1 • Γ (0, y) (1, 0) v) := by
  filter_upwards [eventually_slice h.contDiffAt, h.zero.eventually_nhds, eventually_slice h.parallel] with y h1 h2 h3 u v
  have h4 := ((h1.differentiableAt hm).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (0 : ℝ) y)).unique
    ((hasFDerivAt_const (ContinuousLinearMap.id ℝ (ℝ × K)) y).congr_of_eventuallyEq h2)
  have h5 : fderiv ℝ A (0, y) (0, u.2) = 0 := congrArg (fun L : K →L[ℝ] _ ↦ L u.2) h4
  have h6 : u = u.1 • ((1 : ℝ), (0 : K)) + (0, u.2) := by ext <;> simp
  conv_lhs => rw [h6, map_add, map_smul, h5, add_zero]
  rw [smul_apply, h3, h2.self_of_nhds, smul_neg]
  rfl

/-- **The connection on the slice**: `ω(u)v = Γ(u, v) - u_t Γ(∂_t, v)`, so `ω(u) = Γ(u, ·)` for `u` tangent to the slice. -/
theorem frameConn_zero (h : IsParallelFrame Γ m A y₀) (hm : m ≠ 0) :
    ∀ᶠ y in 𝓝 y₀, ∀ u v, frameConn Γ A (0, y) u v = Γ (0, y) u v - u.1 • Γ (0, y) (1, 0) v := by
  filter_upwards [h.fderiv_zero hm, h.zero] with y h1 h2 u v
  have h3 := h1 u v
  rw [frameConn_apply, h2, inverse_id]
  simp only [ContinuousLinearMap.id_apply]
  rw [h3]; abel

/-- **The curvature on the slice**: `𝓡 = R`. -/
theorem frameCurvature_zero (h : IsParallelFrame Γ m A y₀) : ∀ᶠ y in 𝓝 y₀, frameCurvature Γ A (0, y) = curvature Γ (0, y) := by
  filter_upwards [h.zero] with y h2
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ContinuousLinearMap.ext fun c ↦ ?_
  rw [frameCurvature_apply, h2, inverse_id]; rfl

section Geodesic

variable [FiniteDimensional ℝ K] (h : IsParallelFrame Γ m A y₀) (hm : 1 ≤ m) (hΓ : ContinuousAt Γ (0, y₀))
  (h0 : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), Γ p (1, 0) (1, 0) = 0)
include h hm hΓ h0

/-- **`A ∂_t = ∂_t`** when the lines `y = const` are geodesics, `Γ(∂_t, ∂_t) = 0`. -/
theorem apply_time : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), A p (1, 0) = (1, 0) := by
  have hb : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ‖Γ p (1, 0)‖ ≤ ‖Γ (0, y₀) (1, 0)‖ + 1 :=
    ((hΓ.clm_apply continuousAt_const).norm.eventually_lt_const (lt_add_one _)).mono fun _ h ↦ h.le
  have key := eventually_eq_zero_of_transport (f := fun p ↦ A p (1, 0) - (1, 0)) (y₀ := y₀) (C := ‖Γ (0, y₀) (1, 0)‖ + 1)
    (((h.contDiffAt.self_of_nhds.of_le hm).clm_apply contDiffAt_const).sub contDiffAt_const) ?_ (h.zero.mono fun y hy ↦ by simp [hy])
  · exact key.mono fun p hp ↦ sub_eq_zero.1 hp
  · filter_upwards [h.contDiffAt, h.parallel, h0, hb] with p h1 h2 h3 h4
    have d1 := (((h1.of_le hm).differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : K)) p)).sub_const
      ((1 : ℝ), (0 : K))
    have e : fderiv ℝ (fun p ↦ A p (1, 0) - (1, 0)) p (1, 0) = -Γ p (1, 0) (A p (1, 0) - (1, 0)) := by
      rw [d1.fderiv, map_sub, h3, sub_zero, ← h2]; simp
    rw [e, norm_neg]
    exact (le_opNorm _ _).trans (by gcongr)

/-- **`ω(∂_t) = 0`**: the frame is parallel along `∂_t`. -/
theorem frameConn_time : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), frameConn Γ A p (1, 0) = 0 := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  filter_upwards [h.apply_time hm hΓ h0, h.parallel, h.isInvertible] with p h1 h2 h3
  refine ContinuousLinearMap.ext fun v ↦ h3.injective ?_
  rw [frame_conn_spec h3, h1, h2]
  simp

/-- **The transport equation of the frame**: `∂_t A u = -A ω(u)∂_t`. No derivative on the right. -/
theorem fderiv_time (hs : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ v w, Γ p v w = Γ p w v) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ∀ u, fderiv ℝ A p (1, 0) u = -A p (frameConn Γ A p u (1, 0)) := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  filter_upwards [(h.apply_time hm hΓ h0).eventually_nhds, h.parallel, h.isInvertible, h.contDiffAt, hs] with p h1 h2 h3 h4 h5 u
  have d1 := ((h4.of_le hm).differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : K)) p)
  have d2 := d1.unique ((hasFDerivAt_const ((1 : ℝ), (0 : K)) p).congr_of_eventuallyEq h1)
  have d3 : fderiv ℝ A p (A p u) (1, 0) = 0 := by simpa using congrArg (fun L : ℝ × K →L[ℝ] ℝ × K ↦ L (A p u)) d2
  rw [frame_conn_spec h3, d3, h1.self_of_nhds, h2, h5, zero_add]

end Geodesic

end IsParallelFrame

end Lorentz
