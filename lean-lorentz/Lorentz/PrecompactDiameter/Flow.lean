import Lorentz.SpacelikeDiameter

/-!
# The maximal flow of a vector field without zeros on a manifold is smooth

Programme target T-loc-c0-spacelike-diameter (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, Theorem 5.7, `:1241–1245`, and its proof, `:1249–1421`. Line numbers refer to this file.
**No label is marked.**

* `IsMaximalFlow T I Φ`: `Φ_s(p)`, for `s` in the interval `I p`, is the maximal integral curve of `T` from `p` (`:1256–1258`). `exists_isMaximalFlow`: it exists for a smooth `T`.
* `IsMaximalFlow.add`, `mem_of_mem`: the group law, with the domains. `flowChart`: in a flow chart the flow is a translation.
* **`IsMaximalFlow.contMDiffAt`**: the domain is open and the flow is smooth, jointly in time and point, in the form `x ↦ Φ_{t(x)}(q(x))` with `t` and `q` smooth (« Clearly, `χ₂` is smooth », `:1264`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `M` smooth, Hausdorff, of finite dimension | ✓ carried |
| `T` smooth on `M` | ✓ carried |
| `T` timelike | ⚠ weakened: without zeros, for the smoothness |

## SCOPE (disclosed)

* The smoothness is by flow charts, so not at the zeros of a field.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {I : M → Set ℝ} {Φ : ℝ → M → M}

/-- **The maximal flow of the vector field `T`**: `s ↦ Φ s p`, over `I p`, is the maximal integral curve of `T` that starts at `p`. The domain of the flow is `{(s, p) | s ∈ I p}`. -/
structure IsMaximalFlow (T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (I : M → Set ℝ) (Φ : ℝ → M → M) : Prop where
  line : ∀ p, IsMaximalFlowLine T (I p) (fun s ↦ Φ s p)
  zero : ∀ p, Φ 0 p = p

/-- A smooth vector field on a Hausdorff manifold has a maximal flow. -/
theorem exists_isMaximalFlow [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M))) : ∃ (I : M → Set ℝ) (Φ : ℝ → M → M), IsMaximalFlow T I Φ := by
  choose I c h h0 using fun p ↦ exists_isMaximalFlowLine hT p
  exact ⟨I, fun s p ↦ c p s, h, h0⟩

namespace IsMaximalFlow

variable (h : IsMaximalFlow T I Φ)
include h

/-- The flow of `-T` is that of `T` run backwards. -/
theorem neg : IsMaximalFlow ((-1 : ℝ) • T) (fun p ↦ -I p) fun s p ↦ Φ (-s) p :=
  ⟨fun p ↦ (h.line p).neg, fun p ↦ by rw [neg_zero, h.zero]⟩

theorem zero_mem (p : M) : (0 : ℝ) ∈ I p := (h.line p).zero_mem

/-- **The group law** `Φ_t ∘ Φ_s = Φ_{s+t}`, where the right side is defined. -/
theorem add {p : M} {s t : ℝ} (hs : s ∈ I p) (ht : s + t ∈ I p) : t ∈ I (Φ s p) ∧ Φ t (Φ s p) = Φ (s + t) p := by
  have hl := h.line p
  have h1 := hl.integral.comp_add s
  have hJ : IsOpen {t | t + s ∈ I p} := hl.isOpen.preimage (by fun_prop : Continuous fun t : ℝ ↦ t + s)
  have hJo : {t | t + s ∈ I p}.OrdConnected := ⟨fun x hx y hy z hz ↦ hl.ordConnected.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  obtain ⟨h2, h3⟩ := (h.line (Φ s p)).maximal' hJ hJo (by simpa using hs) h1 (by simp [h.zero])
  have ht' : t ∈ {t | t + s ∈ I p} := by rwa [mem_setOf_eq, add_comm]
  refine ⟨h2 ht', ?_⟩
  have := h3 ht'
  simp only [comp_apply] at this
  rw [← this, add_comm]

theorem neg_apply {p : M} {s : ℝ} (hs : s ∈ I p) : -s ∈ I (Φ s p) ∧ Φ (-s) (Φ s p) = p := by
  obtain ⟨h1, h2⟩ := h.add hs (t := -s) (by rw [add_neg_cancel]; exact h.zero_mem p)
  exact ⟨h1, by rw [h2, add_neg_cancel, h.zero]⟩

/-- The left side of the group law is defined only where the right side is. -/
theorem mem_of_mem {p : M} {s t : ℝ} (hs : s ∈ I p) (ht : t ∈ I (Φ s p)) : s + t ∈ I p := by
  obtain ⟨h1, h2⟩ := h.neg_apply hs
  have h3 := (h.add h1 (t := s + t) (by rwa [neg_add_cancel_left])).1
  rwa [h2] at h3

/-- **In a flow chart the flow is a translation**, as long as the chart is not left. -/
theorem flowChart {d : ℕ} {Δ ε : ℝ} {p : M} {φ : OpenPartialHomeomorph M (CoordSpace d)} (hφ : IsFlowChart T ∞ Δ ε p φ) {q : M} (hq : q ∈ φ.source) {t : ℝ}
    (ht : φ q 0 + t ∈ Ioo (-Δ) Δ) : t ∈ I q ∧ Φ t q = φ.symm (φ q + t • stdVec 0) := by
  have hb := hφ.mem_target.1 (φ.map_source hq)
  have h1 := (hφ.isMIntegralCurveOn (by simp) (y := fun i ↦ φ q i.succ) hb.2).comp_add (φ q 0)
  have hJ : IsOpen {t | t + φ q 0 ∈ Ioo (-Δ) Δ} := isOpen_Ioo.preimage (by fun_prop : Continuous fun t : ℝ ↦ t + φ q 0)
  have hJo : {t | t + φ q 0 ∈ Ioo (-Δ) Δ}.OrdConnected := ⟨fun x hx y hy z hz ↦ ⟨by linarith [hz.1, hx.1], by linarith [hz.2, hy.2]⟩⟩
  obtain ⟨h2, h3⟩ := (h.line q).maximal' hJ hJo (by simpa using hb.1) h1 (by simp [h.zero, flowPoint_self, φ.left_inv hq])
  have ht' : t ∈ {t | t + φ q 0 ∈ Ioo (-Δ) Δ} := by rwa [mem_setOf_eq, add_comm t]
  refine ⟨h2 ht', ?_⟩
  have := h3 ht'
  simp only [comp_apply] at this
  rw [← this, add_comm t, flowPoint_add, flowPoint_self]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M))) (h0 : ∀ x, T x ≠ 0)
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type w'} [TopologicalSpace X] [ChartedSpace V X] {q : X → M} {t : X → ℝ} {x₀ : X}
include hT h0

omit h in
theorem exists_flowChart (p : M) : ∃ (d : ℕ) (Δ ε : ℝ) (φ : OpenPartialHomeomorph M (CoordSpace d)), IsFlowChart T ∞ Δ ε p φ := by
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := by
    haveI : Nontrivial E := ⟨⟨(T p : E), 0, h0 p⟩⟩
    exact ⟨finrank ℝ E - 1, by have := finrank_pos (R := ℝ) (M := E); omega⟩
  obtain ⟨Δ, ε, φ, h1, -⟩ := exists_isFlowChart_of_smooth hd hT h0 p univ_mem
  exact ⟨d, Δ, ε, φ, h1⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] hT h0 in
/-- Near a time where the map `x ↦ Φ_s(q(x))` is smooth, it is smooth jointly with a variable time. -/
private theorem step {s : ℝ} (hs : ∀ᶠ x in 𝓝 x₀, s ∈ I (q x)) (hsm : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun x ↦ Φ s (q x)) x₀)
    {d : ℕ} {Δ ε : ℝ} {p : M} {φ : OpenPartialHomeomorph M (CoordSpace d)} (hφ : IsFlowChart T ∞ Δ ε p φ) (hp : Φ s (q x₀) ∈ φ.source)
    (ht : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ t x₀) (hts : φ (Φ s (q x₀)) 0 + (t x₀ - s) ∈ Ioo (-Δ) Δ) :
    (∀ᶠ x in 𝓝 x₀, t x ∈ I (q x)) ∧ ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun x ↦ Φ (t x) (q x)) x₀ := by
  have a1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, CoordSpace d) ∞ (fun x ↦ φ (Φ s (q x))) x₀ :=
    (hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hp)).comp x₀ hsm
  have a2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, CoordSpace d) ∞ (fun x ↦ φ (Φ s (q x)) + (t x - s) • (stdVec 0 : CoordSpace d)) x₀ := by
    have b1 : ContDiff ℝ ∞ fun z : CoordSpace d × ℝ ↦ z.1 + (z.2 - s) • (stdVec 0 : CoordSpace d) := by fun_prop
    exact b1.contMDiff.contMDiffAt.comp x₀ (a1.prodMk_space ht)
  have e1 : ∀ᶠ x in 𝓝 x₀, Φ s (q x) ∈ φ.source := hsm.continuousAt.eventually (φ.open_source.mem_nhds hp)
  have e2 : ∀ᶠ x in 𝓝 x₀, φ (Φ s (q x)) 0 + (t x - s) ∈ Ioo (-Δ) Δ := by
    have b1 : ContinuousAt (fun x ↦ φ (Φ s (q x)) 0 + (t x - s)) x₀ :=
      ((by fun_prop : Continuous fun y : CoordSpace d ↦ y 0).continuousAt.comp a1.continuousAt).add (ht.continuousAt.sub continuousAt_const)
    exact b1.eventually (isOpen_Ioo.mem_nhds hts)
  have e3 : ∀ᶠ x in 𝓝 x₀, t x ∈ I (q x) ∧ Φ (t x) (q x) = φ.symm (φ (Φ s (q x)) + (t x - s) • stdVec 0) := by
    filter_upwards [hs, e1, e2] with x h1 h2 h3
    obtain ⟨h4, h5⟩ := h.flowChart hφ h2 h3
    have h6 := h.mem_of_mem h1 h4
    refine ⟨by simpa using h6, ?_⟩
    rw [← h5, (h.add h1 h6).2, add_sub_cancel]
  refine ⟨e3.mono fun x hx ↦ hx.1, ContMDiffAt.congr_of_eventuallyEq ?_ (e3.mono fun x hx ↦ hx.2)⟩
  have hmem : φ (Φ s (q x₀)) + (t x₀ - s) • stdVec 0 ∈ φ.target := by
    have hb := hφ.mem_target.1 (φ.map_source hp)
    have b1 : φ (Φ s (q x₀)) + (t x₀ - s) • stdVec 0 = flowPoint (φ (Φ s (q x₀)) 0 + (t x₀ - s)) (fun i ↦ φ (Φ s (q x₀)) i.succ) := by
      rw [flowPoint_add, flowPoint_self]
    rw [b1]
    exact hφ.mem_target.2 (flowPoint_mem hts hb.2)
  exact (hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hmem)).comp x₀ a2

/-- **The maximal flow of a smooth field without zeros is smooth, jointly in the time and the point, and its domain is open**: for `q : X → M` and `t : X → ℝ` smooth at `x₀` with
`t(x₀) ∈ I(q(x₀))`, near `x₀` the time `t(x)` is in `I(q(x))`, and `x ↦ Φ_{t(x)}(q(x))` is smooth at `x₀`. -/
theorem contMDiffAt (hq : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ q x₀) (ht : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ t x₀) (hx₀ : t x₀ ∈ I (q x₀)) :
    (∀ᶠ x in 𝓝 x₀, t x ∈ I (q x)) ∧ ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun x ↦ Φ (t x) (q x)) x₀ := by
  let P : ℝ → Prop := fun s ↦ (∀ᶠ x in 𝓝 x₀, s ∈ I (q x)) ∧ ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (fun x ↦ Φ s (q x)) x₀
  have hP0 : P 0 := ⟨.of_forall fun x ↦ h.zero_mem _, by simpa only [h.zero] using hq⟩
  -- the property is constant near every time
  have hloc : ∀ s₁ ∈ I (q x₀), ∃ η > 0, ∀ s ∈ I (q x₀), ∀ s' ∈ I (q x₀), |s - s₁| < η → |s' - s₁| < η → P s → P s' := fun s₁ hs₁ ↦ by
    obtain ⟨d, Δ, ε, φ, hφ⟩ := exists_flowChart hT h0 (Φ s₁ (q x₀))
    have hΔ := hφ.pos_time
    refine ⟨Δ / 2, by linarith, fun s hs s' hs' h1 h2 hPs ↦ ?_⟩
    rw [abs_lt] at h1 h2
    have h3 : φ (Φ s₁ (q x₀)) 0 + (s - s₁) ∈ Ioo (-Δ) Δ := by rw [hφ.centred]; simp only [PiLp.zero_apply]; constructor <;> linarith
    obtain ⟨-, h4⟩ := h.flowChart hφ hφ.mem_source h3
    rw [(h.add hs₁ (t := s - s₁) (by rwa [add_sub_cancel])).2, add_sub_cancel, hφ.centred, zero_add] at h4
    have h5 : (s - s₁) • (stdVec 0 : CoordSpace d) ∈ φ.target := by
      have b1 := hφ.mem_target.1 (φ.map_source hφ.mem_source)
      rw [hφ.centred] at b1
      have b2 : (s - s₁) • (stdVec 0 : CoordSpace d) = flowPoint (0 + (s - s₁)) (fun _ ↦ 0) := by rw [flowPoint_add, flowPoint_zero_zero, zero_add]
      rw [b2]
      exact hφ.mem_target.2 (flowPoint_mem ⟨by linarith, by linarith⟩ b1.2)
    refine h.step hPs.1 hPs.2 hφ (by rw [h4]; exact φ.map_target h5) contMDiffAt_const ?_
    rw [h4, φ.right_inv h5]
    have h6 : (stdVec 0 : CoordSpace d) 0 = 1 := by simp
    simp only [PiLp.smul_apply, smul_eq_mul, h6, mul_one]
    constructor <;> linarith
  have hall : ∀ s ∈ I (q x₀), P s := by
    have hc := (h.line (q x₀)).ordConnected.isPreconnected
    have key := hc.subset_of_closure_inter_subset (u := {s | s ∈ I (q x₀) ∧ P s}) ?_ ⟨0, h.zero_mem _, h.zero_mem _, hP0⟩ ?_
    · exact fun s hs ↦ (key hs).2
    · refine _root_.Metric.isOpen_iff.2 fun s hs ↦ ?_
      obtain ⟨η, hη, h1⟩ := hloc s hs.1
      obtain ⟨η', hη', h2⟩ := _root_.Metric.isOpen_iff.1 (h.line (q x₀)).isOpen s hs.1
      refine ⟨min η η', lt_min hη hη', fun s' hs' ↦ ?_⟩
      rw [_root_.Metric.mem_ball, Real.dist_eq, lt_min_iff] at hs'
      have h3 := h2 (show s' ∈ _root_.Metric.ball s η' from by rw [_root_.Metric.mem_ball, Real.dist_eq]; exact hs'.2)
      exact ⟨h3, h1 s hs.1 s' h3 (by simpa using hη) hs'.1 hs.2⟩
    · rintro s ⟨hs, hsI⟩
      obtain ⟨η, hη, h1⟩ := hloc s hsI
      obtain ⟨s', hs', h2⟩ := _root_.Metric.mem_closure_iff.1 hs η hη
      rw [dist_comm, Real.dist_eq] at h2
      exact ⟨hsI, h1 s' hs'.1 s hsI h2 (by simpa using hη) hs'.2⟩
  obtain ⟨h1, h2⟩ := hall _ hx₀
  obtain ⟨d, Δ, ε, φ, hφ⟩ := exists_flowChart hT h0 (Φ (t x₀) (q x₀))
  have hΔ := hφ.pos_time
  exact h.step h1 h2 hφ hφ.mem_source ht (by rw [hφ.centred]; simp only [PiLp.zero_apply]; constructor <;> linarith)

/-- For a fixed time the flow is defined near a point where it is defined, and is continuous there. -/
theorem continuousAt {s : ℝ} {p : M} (hs : s ∈ I p) : (∀ᶠ q in 𝓝 p, s ∈ I q) ∧ ContinuousAt (Φ s) p := by
  obtain ⟨h1, h2⟩ := h.contMDiffAt hT h0 (q := fun x : M ↦ x) (t := fun _ ↦ s) contMDiffAt_id contMDiffAt_const hs
  exact ⟨h1, h2.continuousAt⟩

end IsMaximalFlow

end Lorentz
