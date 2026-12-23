import Causal.Port.SFALocal

/-!
# Analytic coordinates on the models `E_κ`, `κ ≥ 0`

Programme target T-loc-singular-smooth-structure. **No label is marked.** The input of
`Causal.Remarks.SingularSmooth`: the coordinates `(t, r e^{2πiθ/κ})` of `E_κ` and `(τ, r e^{iθ})` of
`E₀` (`BTZ_1.tex:267–268`, `ETT.tex:1327–1333`), against the flat charts of the models.

## What is proved (no `sorry` in this file)

* `CompatAt a b x`: near `x` each of the coordinate maps `a`, `b` is an analytic function of the other;
  symmetric, transitive, local; charts so related at every common point have their transition in
  `contDiffGroupoid ω` (`symm_trans_mem_contDiffGroupoid`).
* `coneHomeo κ : C_κ ≃ₜ ℂ`, `(r, θ) ↦ r e^{2πiθ/κ}`, and `massiveCoord κ : E_κ ≃ₜ ℝ × ℂ`.
* `compatAt_chart_massiveCoord`, `compatAt_sectorChart`: the sector charts of `E_κ` and `E₀` against
  these coordinates. `compatAt_aeAtlas_massiveCoord`, `compatAt_aeAtlas_e0`: the same for every chart
  of the maximal a.e. atlas, at every point of its source, the line of `E_{2π}` included.

## SCOPE (disclosed)

* `E₀` is `Causal.E0 = ℝ × ℂ`, whose coordinates are the identity (DEC-150, DEC-151).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Complex
open scoped ContDiff

universe u

namespace SingularSmooth

/-! ### Coordinates which determine each other analytically -/

section Compat

variable {M N E F G : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Near `x`, each of the two coordinate maps `a`, `b` is a real-analytic function of the other. -/
def CompatAt (a : M → E) (b : M → F) (x : M) : Prop :=
  (∃ Φ : E → F, ContDiffAt ℝ ω Φ (a x) ∧ ∀ᶠ y in 𝓝 x, b y = Φ (a y)) ∧
    ∃ Ψ : F → E, ContDiffAt ℝ ω Ψ (b x) ∧ ∀ᶠ y in 𝓝 x, a y = Ψ (b y)

theorem CompatAt.symm {a : M → E} {b : M → F} {x : M} (h : CompatAt a b x) : CompatAt b a x :=
  ⟨h.2, h.1⟩

theorem CompatAt.trans {a : M → E} {b : M → F} {c : M → G} {x : M} (h : CompatAt a b x)
    (h' : CompatAt b c x) : CompatAt a c x := by
  obtain ⟨⟨Φ, hΦ, hΦe⟩, Ψ, hΨ, hΨe⟩ := h
  obtain ⟨⟨Φ', hΦ', hΦe'⟩, Ψ', hΨ', hΨe'⟩ := h'
  refine ⟨⟨Φ' ∘ Φ, ?_, ?_⟩, Ψ ∘ Ψ', ?_, ?_⟩
  · exact ContDiffAt.comp _ (by rw [← hΦe.self_of_nhds]; exact hΦ') hΦ
  · filter_upwards [hΦe, hΦe'] with y h1 h2
    rw [h2, h1]; rfl
  · exact ContDiffAt.comp _ (by rw [← hΨe'.self_of_nhds]; exact hΨ) hΨ'
  · filter_upwards [hΨe, hΨe'] with y h1 h2
    rw [h1, h2]; rfl

theorem CompatAt.comp {a : N → E} {b : N → F} {f : M → N} {x : M} (hf : ContinuousAt f x)
    (h : CompatAt a b (f x)) : CompatAt (a ∘ f) (b ∘ f) x := by
  obtain ⟨⟨Φ, hΦ, hΦe⟩, Ψ, hΨ, hΨe⟩ := h
  exact ⟨⟨Φ, hΦ, hf.eventually hΦe⟩, Ψ, hΨ, hf.eventually hΨe⟩

/-- A coordinate map and its image by a map which is analytic there with an analytic inverse. -/
theorem compatAt_of_leftInverse {a : M → E} {b : M → F} {x : M} {Φ : E → F} {Ψ : F → E}
    (hb : ∀ᶠ y in 𝓝 x, b y = Φ (a y)) (hΦ : ContDiffAt ℝ ω Φ (a x))
    (hΨ : ContDiffAt ℝ ω Ψ (Φ (a x))) (hinv : Function.LeftInverse Ψ Φ) : CompatAt a b x :=
  ⟨⟨Φ, hΦ, hb⟩, Ψ, by rwa [hb.self_of_nhds], hb.mono fun y hy => by rw [hy, hinv]⟩

theorem compatAt_congr {a : M → E} {b b' : M → F} {x : M} (h : CompatAt a b x)
    (hb : ∀ᶠ y in 𝓝 x, b' y = b y) : CompatAt a b' x := by
  obtain ⟨⟨Φ, hΦ, hΦe⟩, Ψ, hΨ, hΨe⟩ := h
  refine ⟨⟨Φ, hΦ, ?_⟩, Ψ, by rwa [hb.self_of_nhds], ?_⟩
  · filter_upwards [hΦe, hb] with y h1 h2
    rw [h2, h1]
  · filter_upwards [hΨe, hb] with y h1 h2
    rw [h2, h1]

/-- Charts compatible at every point of the overlap have their transition in the analytic
groupoid. -/
theorem symm_trans_mem_contDiffGroupoid {e e' : OpenPartialHomeomorph M E}
    (h : ∀ x ∈ e.source, x ∈ e'.source → CompatAt e e' x) :
    e.symm.trans e' ∈ contDiffGroupoid ω (modelWithCornersSelf ℝ E) := by
  have key : ∀ {e e' : OpenPartialHomeomorph M E},
      (∀ x : M, x ∈ e.source → x ∈ e'.source → CompatAt e e' x) →
      ContDiffOn ℝ ω (e.symm.trans e') (e.symm.trans e').source := by
    intro e e' h p hp
    rw [OpenPartialHomeomorph.trans_source] at hp
    have hpt : p ∈ e.target := hp.1
    obtain ⟨⟨Φ, hΦ, hΦe⟩, -⟩ := h (e.symm p) (e.map_target hpt) hp.2
    rw [e.right_inv hpt] at hΦ
    refine (hΦ.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hsrc : ∀ᶠ q in 𝓝 p, e' (e.symm q) = Φ (e (e.symm q)) :=
      (e.continuousAt_symm hpt).eventually hΦe
    filter_upwards [hsrc, e.open_target.mem_nhds hpt] with q h1 h2
    show e' (e.symm q) = Φ q
    rw [h1, e.right_inv h2]
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have h1 := key h
  have h2 := key (e := e') (e' := e) fun x hx hx' => (h x hx' hx).symm
  constructor
  · simpa [contDiffPregroupoid] using h1
  · have : (e.symm.trans e').symm = e'.symm.trans e := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    have h3 : (e.symm.trans e').target = (e'.symm.trans e).source := by
      rw [← this]; rfl
    rw [this, h3]
    simpa [contDiffPregroupoid] using h2

/-- Conversely, a transition in the `C^n` groupoid is `C^n` at every point of the overlap. -/
theorem contDiffAt_of_mem_contDiffGroupoid {n : ℕ∞ω} {e e' : OpenPartialHomeomorph M E}
    (h : e.symm.trans e' ∈ contDiffGroupoid n (modelWithCornersSelf ℝ E)) {x : M}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) : ContDiffAt ℝ n (e' ∘ e.symm) (e x) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℝ n (e.symm.trans e') (e.symm.trans e').source := by
    simpa [contDiffPregroupoid] using h.1
  refine (h1.contDiffAt ((e.symm.trans e').open_source.mem_nhds ?_))
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨e.map_source hx, by show e.symm (e x) ∈ e'.source; rwa [e.left_inv hx]⟩

end Compat

/-! ### The polar change of angle -/

/-- `u ↦ ‖u‖ e^{i(a + b arg(u/c))}`, analytic at `u = c ≠ 0`. -/
theorem contDiffAt_polar (a b : ℝ) {c : ℂ} (hc : c ≠ 0) :
    ContDiffAt ℝ ω (fun u : ℂ => (‖u‖ : ℂ) * cexp ((a + b * arg (u / c) : ℝ) * I)) c := by
  have h1 : ContDiffAt ℝ ω (fun u : ℂ => (‖u‖ : ℂ)) c :=
    ofRealCLM.contDiff.contDiffAt.comp c (contDiffAt_norm ℝ hc)
  have h2 : ContDiffAt ℝ ω (fun u : ℂ => arg (u / c)) c := by
    have h3 : ContDiffAt ℝ ω (fun u : ℂ => log (u / c)) c := by
      refine ContDiffAt.comp (g := log) c ?_ (contDiffAt_id.div_const c)
      exact (contDiffAt_log (by simp [hc])).restrict_scalars ℝ
    have h4 : (fun u : ℂ => arg (u / c)) = fun u => imCLM (log (u / c)) := by
      funext u; simp [log_im]
    rw [h4]
    exact imCLM.contDiff.contDiffAt.comp c h3
  refine h1.mul ?_
  have h5 : ContDiffAt ℝ ω (fun u : ℂ => ((a + b * arg (u / c) : ℝ) : ℂ) * I) c :=
    (ofRealCLM.contDiff.contDiffAt.comp c (contDiffAt_const.add (contDiffAt_const.mul h2))).mul
      contDiffAt_const
  exact (contDiff_exp (𝕜 := ℝ)).contDiffAt.comp c h5

/-! ### The models in `ℝ × ℂ` -/

section Cone

open EAlphaSector EAlphaContinuation

variable {α : ℝ} [hα : Fact (0 < α)]

/-- **The coordinate `r e^{2πiθ/κ}` of the cone `C_κ`.** -/
noncomputable def coneCoord : Cone α → ℂ :=
  SeparationQuotient.lift (fun p : ConePoint α => (p.r : ℂ) * (AddCircle.toCircle p.θ : ℂ))
    fun p q h => by
      have hd : dist p q = 0 := Metric.inseparable_iff.1 h
      have hr : p.r = q.r := by
        have := ConePoint.abs_r_sub_le_dist p q
        rw [hd] at this
        exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
      rcases p.r_nonneg.eq_or_lt with h0 | h0
      · simp only [← hr, ← h0, ofReal_zero, zero_mul]
      · have hm : Cone.polar (p.r, p.θ) = Cone.polar (p.r, q.θ) := by
          have h2 := Cone.polar_rad_θ q
          rw [← hr] at h2
          rw [Cone.polar_rad_θ, h2]
          exact Cone.mk_eq_mk_iff.2 hd
        simp only [← hr, polar_inj h0 hm]

omit hα in
theorem coneCoord_mk (p : ConePoint α) :
    coneCoord (Cone.mk p) = (p.r : ℂ) * (AddCircle.toCircle p.θ : ℂ) := rfl

omit hα in
theorem toCircle_coe (θ : ℝ) :
    ((AddCircle.toCircle (θ : AddCircle α) : Circle) : ℂ) = cexp ((2 * Real.pi / α * θ : ℝ) * I) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]

omit hα in
theorem coneCoord_polar {r : ℝ} (hr : 0 ≤ r) (θ : AddCircle α) :
    coneCoord (Cone.polar (r, θ)) = (r : ℂ) * (AddCircle.toCircle θ : ℂ) := by
  unfold Cone.polar
  rw [coneCoord_mk]
  simp only [ConePoint.of_r hr]
  rfl

omit hα in
theorem norm_coneCoord (y : Cone α) : ‖coneCoord y‖ = Cone.rad y := by
  obtain ⟨p, rfl⟩ := Cone.mk_surjective y
  rw [coneCoord_mk, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_nonneg p.r_nonneg, Cone.rad_mk]

omit hα in
theorem coneCoord_eq_zero {y : Cone α} : coneCoord y = 0 ↔ y = Cone.apex := by
  rw [← norm_eq_zero, norm_coneCoord, Cone.rad_eq_zero]

omit hα in
/-- The rotation of `C_κ` by `c` is the multiplication by `e^{2πic/κ}`. -/
theorem coneCoord_rot (c : AddCircle α) (y : Cone α) :
    coneCoord (BPrimeEAlpha.ConeRot.rot c y) = (AddCircle.toCircle c : ℂ) * coneCoord y := by
  obtain ⟨p, rfl⟩ := Cone.mk_surjective y
  rw [BPrimeEAlpha.ConeRot.rot_mk, coneCoord_mk, coneCoord_mk]
  simp only [BPrimeEAlpha.ConeRot.rotPt, AddCircle.toCircle_add, Circle.coe_mul]
  ring

omit hα in
theorem coneCoord_fromPlane (φ : ℝ) (u : ℂ) :
    coneCoord (fromPlane (φ : AddCircle α) u) =
      (‖u‖ : ℂ) * cexp ((2 * Real.pi / α * (φ + arg u) : ℝ) * I) := by
  unfold fromPlane
  rw [coneCoord_mk]
  simp only
  rw [← AddCircle.coe_add, toCircle_coe]

/-- On the source of a sector chart, `coneCoord` is a function of the plane coordinate `u`. -/
theorem coneCoord_eq_of_mem (k : Index α) {φ : ℝ} (hφ : (φ : AddCircle α) = k.1.θ) {y : Cone α}
    (hy : y ∈ coneDisc k.1) : coneCoord y = (‖(planeChart k).symm y‖ : ℂ) *
      cexp ((2 * Real.pi / α * (φ + arg ((planeChart k).symm y)) : ℝ) * I) := by
  have hy' : y ∈ (planeChart k).target := by rw [planeChart_target]; exact hy
  conv_lhs => rw [← (planeChart k).right_inv hy', planeChart_apply, ← hφ]
  exact coneCoord_fromPlane φ _

theorem planeCoord_mem (k : Index α) {y : Cone α} (hy : y ∈ coneDisc k.1) :
    (planeChart k).symm y ≠ 0 ∧ |arg ((planeChart k).symm y)| < halfAngle α := by
  have hy' : y ∈ (planeChart k).target := by rw [planeChart_target]; exact hy
  exact abs_arg_lt_of_mem_planeDisc k.2 hα.out ((planeChart k).map_target hy')

theorem planeCoord_mem_slitPlane (k : Index α) {y : Cone α} (hy : y ∈ coneDisc k.1) :
    (planeChart k).symm y ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := planeCoord_mem k hy
  rw [mem_slitPlane_iff_arg]
  refine ⟨fun h => ?_, h0⟩
  rw [h, abs_of_pos Real.pi_pos] at h1
  have := halfAngle_le_pi_div_two (α := α)
  linarith [Real.pi_pos]

theorem continuousAt_planeCoord (k : Index α) {y : Cone α} (hy : y ∈ coneDisc k.1) :
    ContinuousAt (planeChart k).symm y :=
  (planeChart k).continuousAt_symm (by rw [planeChart_target]; exact hy)

/-- **On a sector, the plane coordinate `u` and `r e^{2πiθ/κ}` determine each other analytically.** -/
theorem compatAt_planeCoord_coneCoord (k : Index α) {y : Cone α} (hy : y ∈ coneDisc k.1) :
    CompatAt (planeChart k).symm coneCoord y := by
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective k.1.θ
  have hα0 : 0 < α := hα.out
  set u₀ := (planeChart k).symm y with hu₀
  have hu0 : u₀ ≠ 0 := (planeCoord_mem k hy).1
  have hslit : u₀ ∈ slitPlane := planeCoord_mem_slitPlane k hy
  have hmem : ∀ᶠ y' in 𝓝 y, y' ∈ coneDisc k.1 := Metric.isOpen_ball.mem_nhds hy
  -- near `y` the angles stay close
  have hcarg : ContinuousAt (fun y' => arg ((planeChart k).symm y')) y :=
    ContinuousAt.comp (f := (planeChart k).symm) (g := arg) (continuousAt_arg hslit)
      (continuousAt_planeCoord k hy)
  have hclose : ∀ δ > 0, ∀ᶠ y' in 𝓝 y, |arg ((planeChart k).symm y') - arg u₀| < δ := fun δ hδ =>
    hcarg.eventually (Metric.ball_mem_nhds _ hδ)
  -- the quotient `z / z₀` of two polar forms
  have hquot : ∀ (z z₀ : ℂ) (s s₀ r r₀ : ℝ), 0 < r → 0 < r₀ → z = (r : ℂ) * cexp (s * I) →
      z₀ = (r₀ : ℂ) * cexp (s₀ * I) → |s - s₀| < Real.pi → arg (z / z₀) = s - s₀ := by
    intro z z₀ s s₀ r r₀ hr hr₀ hz hz₀ hs
    have h1 : z / z₀ = ((r / r₀ : ℝ) : ℂ) * cexp ((s - s₀ : ℝ) * I) := by
      rw [hz, hz₀, ofReal_sub, sub_mul, Complex.exp_sub, ofReal_div]
      ring
    rw [abs_lt] at hs
    rw [h1, exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I (div_pos hr hr₀) ⟨hs.1, hs.2.le⟩
  set L := 2 * Real.pi / α with hL
  have hL0 : 0 < L := by positivity
  have hw₀ := coneCoord_eq_of_mem k hφ hy
  rw [← hu₀] at hw₀
  have hw0 : coneCoord y ≠ 0 := by
    rw [hw₀]
    exact mul_ne_zero (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)) (Complex.exp_ne_zero _)
  constructor
  · refine ⟨_, contDiffAt_polar (L * (φ + arg u₀)) L hu0, ?_⟩
    filter_upwards [hmem, hclose Real.pi Real.pi_pos] with y' hy' hc
    rw [coneCoord_eq_of_mem k hφ hy', hquot _ u₀ _ _ _ _ (norm_pos_iff.2 (planeCoord_mem k hy').1)
      (norm_pos_iff.2 hu0) (norm_mul_exp_arg_mul_I _).symm (norm_mul_exp_arg_mul_I _).symm hc]
    congr 4
    ring
  · refine ⟨_, contDiffAt_polar (arg u₀) (1 / L) hw0, ?_⟩
    filter_upwards [hmem, hclose (Real.pi / L) (by positivity)] with y' hy' hc
    have hs : |L * (φ + arg ((planeChart k).symm y')) - L * (φ + arg u₀)| < Real.pi := by
      rw [show L * (φ + arg ((planeChart k).symm y')) - L * (φ + arg u₀) =
        L * (arg ((planeChart k).symm y') - arg u₀) by ring, abs_mul, abs_of_pos hL0]
      rw [lt_div_iff₀ hL0] at hc
      linarith
    have hn : ‖coneCoord y'‖ = ‖(planeChart k).symm y'‖ := by
      rw [coneCoord_eq_of_mem k hφ hy', norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        norm_norm]
    rw [hn, hquot _ _ _ _ _ _ (norm_pos_iff.2 (planeCoord_mem k hy').1) (norm_pos_iff.2 hu0)
      (coneCoord_eq_of_mem k hφ hy') hw₀ hs]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I ((planeChart k).symm y')]
    congr 4
    have h1 : 1 / L * L = 1 := one_div_mul_cancel hL0.ne'
    linear_combination (arg u₀ - arg ((planeChart k).symm y')) * h1

/-! #### `coneCoord` is a homeomorphism -/

theorem exists_mem_coneDisc {y : Cone α} (hy : y ≠ Cone.apex) : ∃ k : Index α, y ∈ coneDisc k.1 := by
  obtain ⟨k, hk⟩ := exists_mem_chart_source (x := ((0 : ℝ), y)) hy
  rw [chart_source] at hk
  exact ⟨k, hk.2⟩

theorem continuous_coneCoord : Continuous (coneCoord (α := α)) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y = Cone.apex
  · subst hy
    have h0 : coneCoord (Cone.apex : Cone α) = 0 := coneCoord_eq_zero.2 rfl
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_coneCoord]
    have : Tendsto (fun x : Cone α => dist (Cone.apex : Cone α) x) (𝓝 Cone.apex) (𝓝 0) := by
      have h := (continuous_const.dist continuous_id).tendsto (Cone.apex : Cone α)
        (f := fun x : Cone α => dist (Cone.apex : Cone α) x)
      simpa using h
    exact this
  · obtain ⟨k, hk⟩ := exists_mem_coneDisc hy
    obtain ⟨⟨Φ, hΦ, hΦe⟩, -⟩ := compatAt_planeCoord_coneCoord k hk
    exact ContinuousAt.congr (hΦ.continuousAt.comp (continuousAt_planeCoord k hk))
      (hΦe.mono fun _ h => h.symm)

theorem bijective_coneCoord : Function.Bijective (coneCoord (α := α)) := by
  have hα0 : 0 < α := hα.out
  constructor
  · intro y y' h
    obtain ⟨p, rfl⟩ := Cone.mk_surjective y
    obtain ⟨q, rfl⟩ := Cone.mk_surjective y'
    have hr : p.r = q.r := by
      have := congrArg norm h
      rwa [norm_coneCoord, norm_coneCoord, Cone.rad_mk, Cone.rad_mk] at this
    rcases p.r_nonneg.eq_or_lt with h0 | h0
    · rw [Cone.mk_eq_apex h0.symm, Cone.mk_eq_apex (hr ▸ h0.symm)]
    · rw [coneCoord_mk, coneCoord_mk, ← hr] at h
      have h2 := AddCircle.injective_toCircle hα0.ne'
        (Circle.ext (mul_left_cancel₀ (ofReal_ne_zero.2 h0.ne') h))
      rw [← Cone.polar_rad_θ p, ← Cone.polar_rad_θ q, hr, h2]
  · intro w
    refine ⟨Cone.polar (‖w‖, ((α / (2 * Real.pi) * arg w : ℝ) : AddCircle α)), ?_⟩
    rw [coneCoord_polar (norm_nonneg w), toCircle_coe]
    conv_rhs => rw [← norm_mul_exp_arg_mul_I w]
    congr 4
    field_simp

theorem isClosedMap_coneCoord : IsClosedMap (coneCoord (α := α)) := by
  refine (isProperMap_iff_isCompact_preimage.2 ⟨continuous_coneCoord, fun K hK => ?_⟩).isClosedMap
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine (isCompact_closedBall (Cone.apex : Cone α) R).of_isClosed_subset
    (hK.isClosed.preimage continuous_coneCoord) fun y hy => ?_
  have h := hR hy
  rw [mem_closedBall_zero_iff, norm_coneCoord] at h
  rwa [Metric.mem_closedBall, dist_comm]

/-- **`C_κ ≃ₜ ℂ`, `(r, θ) ↦ r e^{2πiθ/κ}`.** -/
noncomputable def coneHomeo (α : ℝ) [Fact (0 < α)] : Cone α ≃ₜ ℂ :=
  (Equiv.ofBijective coneCoord bijective_coneCoord).toHomeomorphOfContinuousClosed
    continuous_coneCoord isClosedMap_coneCoord

theorem coneHomeo_apply (y : Cone α) : coneHomeo α y = coneCoord y := rfl

end Cone

/-! ### The flat charts and the model coordinates -/

/-- `E^{1,2} ≃L ℝ × ℂ`: time, and the plane read in `ℂ`. -/
noncomputable def planeCoord : Minkowski 2 ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

theorem planeCoord_apply (v : Minkowski 2) :
    planeCoord v = (v.1, orthonormalBasisOneI.repr.symm v.2) := rfl

/-- An isometry of `E^{1,2}` is analytic. -/
theorem contDiff_isom_smul (g : Flat.isom 2) : ContDiff ℝ ω fun v : Minkowski 2 => g • v := by
  set f : Minkowski 2 →ᵃ[ℝ] Minkowski 2 := (g : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).toAffineMap
  have h : (fun v : Minkowski 2 => g • v) = fun v => LinearMap.toContinuousLinearMap f.linear v + f 0 :=
    funext fun v => congrFun f.decomp v
  rw [h]
  exact (ContinuousLinearMap.contDiff _).add contDiff_const

theorem compatAt_smul {M : Type*} [TopologicalSpace M] {a b : M → Minkowski 2} {x : M}
    {g : Flat.isom 2} (h : ∀ᶠ y in 𝓝 x, b y = g • a y) : CompatAt a b x :=
  compatAt_of_leftInverse (Φ := fun v => g • v) (Ψ := fun v => g⁻¹ • v) h
    (contDiff_isom_smul g).contDiffAt (contDiff_isom_smul g⁻¹).contDiffAt
    fun v => inv_smul_smul g v

theorem compatAt_planeCoord {M : Type*} [TopologicalSpace M] (a : M → Minkowski 2) (x : M) :
    CompatAt a (planeCoord ∘ a) x :=
  compatAt_of_leftInverse (Φ := planeCoord) (Ψ := planeCoord.symm) (Eventually.of_forall fun _ => rfl)
    planeCoord.contDiff.contDiffAt planeCoord.symm.contDiff.contDiffAt
    planeCoord.symm_apply_apply

section Massive

open EAlphaSector EAlphaGX

attribute [local instance] EAlphaGX.singularGX

/-- **The coordinates `(t, r e^{2πiθ/κ})` of `E_κ`**, a homeomorphism onto `ℝ × ℂ`. -/
noncomputable def massiveCoord (α : ℝ) [Fact (0 < α)] : Massive α ≃ₜ ℝ × ℂ :=
  (Homeomorph.refl ℝ).prodCongr (coneHomeo α)

variable {α : ℝ} [hα : Fact (0 < α)]

theorem massiveCoord_apply (x : Massive α) : massiveCoord α x = (x.1, coneCoord x.2) := rfl

theorem massiveCoord_snd_eq_zero {x : Massive α} : (massiveCoord α x).2 = 0 ↔ x ∈ singLine α :=
  coneCoord_eq_zero

theorem CompatAt.prodMap_id {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {a : X → E} {b : X → F}
    {x : ℝ × X} (h : CompatAt a b x.2) :
    CompatAt (fun z : ℝ × X => (z.1, a z.2)) (fun z => (z.1, b z.2)) x := by
  obtain ⟨⟨Φ, hΦ, hΦe⟩, Ψ, hΨ, hΨe⟩ := h
  refine ⟨⟨Prod.map id Φ, contDiffAt_id.prodMap' hΦ, ?_⟩, Prod.map id Ψ, contDiffAt_id.prodMap' hΨ, ?_⟩
  · filter_upwards [continuous_snd.continuousAt.eventually hΦe] with z hz
    exact Prod.ext rfl hz
  · filter_upwards [continuous_snd.continuousAt.eventually hΨe] with z hz
    exact Prod.ext rfl hz

/-- A sector chart of `E_κ` and `massiveCoord` determine each other
analytically. -/
theorem compatAt_chart_massiveCoord (k : Index α) {x : Massive α} (hx : x ∈ (chart k).source) :
    CompatAt (chart k) (massiveCoord α) x := by
  rw [chart_source] at hx
  have h := (compatAt_planeCoord_coneCoord k hx.2).prodMap_id (x := x)
  refine (compatAt_planeCoord (chart k) x).trans (compatAt_congr (b := massiveCoord α) ?_
    (Eventually.of_forall fun _ => rfl))
  refine (compatAt_congr h.symm ?_).symm
  refine Eventually.of_forall fun y => ?_
  show planeCoord (chart k y) = _
  rw [planeCoord_apply, chart_apply, coneChart_apply]
  simp

/-- `massiveCoord` at `κ = 2π` is `twoPiChart`, read in `ℝ × ℂ`. -/
theorem massiveCoord_two_pi (x : Massive (2 * Real.pi)) :
    massiveCoord (2 * Real.pi) x = planeCoord (twoPiChart x) := by
  rw [planeCoord_apply, twoPiChart_apply]
  refine Prod.ext rfl ?_
  show coneCoord x.2 = orthonormalBasisOneI.repr.symm
    (orthonormalBasisOneI.repr (Cone.planeMap x.2))
  rw [LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨p, hp⟩ := Cone.mk_surjective x.2
  rw [← hp]; rfl

/-- **At every regular point of `E_κ`**, every chart of the maximal a.e. atlas and `massiveCoord`
determine each other analytically; at `κ = 2π` the points of the line are regular. -/
theorem compatAt_aeAtlas_massiveCoord {c : OpenPartialHomeomorph (Massive α) (Minkowski 2)}
    (hc : c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (Massive α)) {x : Massive α}
    (hx : x ∈ c.source) : CompatAt c (massiveCoord α) x := by
  have hA := (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) (Massive α)).1.1
  by_cases hs : x ∈ regPart α
  · obtain ⟨k, hk⟩ := exists_mem_chart_source hs
    obtain ⟨g, hg⟩ := hA.eventually_smul_eq hc
      (sectorAtlas_subset_aeAtlas (chart_mem_sectorAtlas k)) hx hk
    exact (compatAt_smul hg).trans (compatAt_chart_massiveCoord k hk)
  · have hs' : x ∈ singLine α := not_not.1 hs
    have h2 := eq_two_pi_of_mem_aeAtlas hc hx hs'
    subst h2
    have hx2 : x ∈ twoPiChart.source := by rw [twoPiChart_source]; exact mem_univ x
    obtain ⟨g, hg⟩ := hA.eventually_smul_eq hc twoPiChart_mem_aeAtlas hx hx2
    exact (compatAt_smul hg).trans (compatAt_congr (compatAt_planeCoord _ x)
      (Eventually.of_forall massiveCoord_two_pi))

end Massive

section E0

open E0 E0GX

attribute [local instance] E0GX.singularGX

/-- A sector chart of `E₀` and the coordinates `(τ, r e^{iθ})` determine each other
analytically. -/
theorem compatAt_sectorChart {y : E0} (hy : y.2 ≠ 0) {x : E0} (hx : x ∈ sector y) :
    CompatAt (sectorChart y hy) (id : E0 → ℝ × ℂ) x := by
  have hx0 : x.2 ≠ 0 := ne_zero_of_mem_sector hx
  have hN : ContDiff ℝ ω (nullToMink : ℝ × ℝ × ℝ → Minkowski 2) :=
    nullToMink.toContinuousLinearEquiv.contDiff
  have hN' : ContDiff ℝ ω (nullToMink.symm : Minkowski 2 → ℝ × ℝ × ℝ) :=
    nullToMink.symm.toContinuousLinearEquiv.contDiff
  have hang : ContDiffAt ℝ ω (angle y) x := by
    have h1 : ContDiffAt ℝ ω (fun w : E0 => log (w.2 / y.2)) x := by
      refine ContDiffAt.comp (g := log) x ?_ (contDiffAt_snd.div_const y.2)
      exact (contDiffAt_log hx).restrict_scalars ℝ
    have h2 : angle y = fun w : E0 => arg y.2 + imCLM (log (w.2 / y.2)) := by
      funext w; simp [angle, log_im]
    rw [h2]
    exact contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp x h1)
  have hrad : ContDiffAt ℝ ω rad x := (contDiffAt_norm ℝ hx0).comp x contDiffAt_snd
  have hchart : ContDiffAt ℝ ω (chartMap y) x := by
    refine hN.contDiffAt.comp x ?_
    show ContDiffAt ℝ ω (fun w : E0 => (2 * w.1 + rad w * angle y w ^ 2 - rad w, rad w,
      -(rad w * angle y w))) x
    exact (((contDiffAt_const.mul contDiffAt_fst).add (hrad.mul (hang.pow 2))).sub hrad).prodMk
      (hrad.prodMk (hrad.mul hang).neg)
  have hsrc : ∀ᶠ w in 𝓝 x, unlift (nullToMink.symm (chartMap y w)) = w :=
    Eventually.of_forall fun w => unlift_symm_chartMap hy w
  refine ⟨⟨unlift ∘ nullToMink.symm, ?_, hsrc.mono fun w hw => hw.symm⟩, chartMap y, hchart,
    Eventually.of_forall fun _ => rfl⟩
  have hR : (nullToMink.symm (chartMap y x)).2.1 = rad x := by
    rw [chartMap, LinearEquiv.symm_apply_apply]; rfl
  have hR0 : (nullToMink.symm (chartMap y x)).2.1 ≠ 0 := by
    rw [hR]; exact norm_ne_zero_iff.2 hx0
  refine ContDiffAt.comp (g := unlift) _ ?_ hN'.contDiffAt
  have hb : ContDiffAt ℝ ω (fun R : ℝ × ℝ × ℝ => R.2.1) (nullToMink.symm (chartMap y x)) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hc : ContDiffAt ℝ ω (fun R : ℝ × ℝ × ℝ => R.2.2) (nullToMink.symm (chartMap y x)) :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  unfold unlift
  refine ContDiffAt.prodMk ?_ ?_
  · exact ((contDiffAt_fst.sub ((hc.pow 2).div hb hR0)).add hb).div_const 2
  · refine (ofRealCLM.contDiff.contDiffAt.comp _ hb).mul ?_
    exact (contDiff_exp (𝕜 := ℝ)).contDiffAt.comp _
      ((ofRealCLM.contDiff.contDiffAt.comp _ (hc.div hb hR0).neg).mul contDiffAt_const)

/-- The same for every chart of the maximal a.e. atlas of `E₀`. -/
theorem compatAt_aeAtlas_e0 {c : OpenPartialHomeomorph E0 (Minkowski 2)}
    (hc : c ∈ aeAtlas (Flat.isom 2) (Minkowski 2) E0) {x : E0} (hx : x ∈ c.source) :
    CompatAt c (id : E0 → ℝ × ℂ) x := by
  have hA := (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) E0).1.1
  have hxr : x ∈ Reg (Flat.isom 2) (Minkowski 2) E0 := mem_support.2 ⟨c, hc, hx⟩
  have hx0 : x.2 ≠ 0 := by rw [reg_eq] at hxr; exact hxr
  obtain ⟨g, hg⟩ := hA.eventually_smul_eq hc
    (sectorAtlas_subset_aeAtlas (sectorChart_mem_sectorAtlas hx0)) hx (mem_sector_self hx0)
  exact (compatAt_smul hg).trans (compatAt_sectorChart hx0 (mem_sector_self hx0))

end E0

end SingularSmooth

end Causal
