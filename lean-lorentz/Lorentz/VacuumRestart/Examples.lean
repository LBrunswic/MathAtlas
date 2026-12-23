import Lorentz.VacuumRestart.Flat
import Lorentz.SmoothCausal.Examples
import Lorentz.GaussLemma.Examples
import Lorentz.Hypersurface.Examples

/-!
# The restart for flat metrics; local uniqueness fails for all smooth metrics

Target T-loc-vacuum-restart (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `sbierski_theorem_3_6_flat`: **Theorem 3.6 for flat metrics**, with no hypothesis on local uniqueness.
* `boost_halfSpace_theorem_3_6`, `boost_halfSpace_restart`: **every hypothesis holds** for `U = {t < a}` in the Minkowski
  plane, `ψ` a boost, `S = {t = 0}`: for Theorem 3.6 and for the restart with ETT's Cauchy surfaces.
* `not_localUniqueness_all`: **`LocalUniqueness` is false for the class of all smooth metrics.** The metric
  `e^{2 t²} (-dt² + dx²)` has the first jet of Minkowski's along `t = 0`. An isometry `f` with the first jet of the identity
  there commutes with the reflections `x ↦ 2 c - x`, by rigidity, so it keeps `x`; then the conformal factor is `1`, which is
  false for `t ≠ 0`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `LocalUniqueness` | proved, for the flat metrics |
| all the others | ✓ as in `VacuumRestart/Restart` |

## SCOPE (disclosed)

* `not_localUniqueness_all` refutes the hypothesis, not the restart, for all smooth metrics. That the restart fails too for
  metrics without an equation is argued by hand in `programme/roadmap.toml` (T-abs-cbg-restart-field).
* It is stated in dimension two, for spaces in `Type`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

/-! ### Flat metrics: no hypothesis left -/

section Flat

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type v} [TopologicalSpace M] [ChartedSpace (ℝ × F) M] [IsManifold 𝓘(ℝ, ℝ × F) 1 M]
  [IsManifold 𝓘(ℝ, ℝ × F) ∞ M] [T2Space M] [ConnectedSpace M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace (ℝ × F) N] [IsManifold 𝓘(ℝ, ℝ × F) 1 N]
  [IsManifold 𝓘(ℝ, ℝ × F) ∞ N] [T2Space N] [ConnectedSpace N]
  {gM : Metric (ℝ × F) M} {gN : Metric (ℝ × F) N} {τM : TimeOrientation gM} {τN : TimeOrientation gN}
  {U : Opens M} {ψ : M → N} {S : Set M}

/-- **Theorem 3.6 for flat metrics**, without hypothesis on local uniqueness (`localUniqueness_flat`). -/
theorem sbierski_theorem_3_6_flat (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞) (hM : IsFlatMetric F M gM)
    (hN : IsFlatMetric F N gN) (h : τM.IsCommonDevelopment τN ∞ ∞ U ψ S)
    (hc : ∃ p ∈ frontier (U : Set M), ∃ q ∈ frontier (ψ '' U), Causal.CBG.Corresponds (U : Set M) ψ p q) :
    ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ EqOn ψ' ψ U ∧ τM.causality.GloballyHyperbolicOn U' ∧
      τM.IsCommonDevelopment τN ∞ ∞ U' ψ' S :=
  (h.sbierski_theorem_3_6 (localUniqueness_flat (K := F)) (by simp [finrank_prod, add_comm]) hgM hgN hM hN hc).1

omit [FiniteDimensional ℝ F] in
/-- Minkowski space is flat. -/
theorem minkowski_isFlatMetric : IsFlatMetric F (ℝ × F) (minkowski F) := fun _ ↦
  ⟨⊤, id, trivial, (TimeOrientation.IsMorOn.id (minkowskiTime F) ∞ ⊤).toIsIsometricOn⟩

/-- **The hypotheses hold, for Theorem 3.6**: `U = {t < a}` in the Minkowski plane, with a boost, is a common development of
two copies of the plane with corresponding boundary points, and there is a larger one. -/
theorem boost_halfSpace_theorem_3_6 {b s : ℝ} (h : b ^ 2 - s ^ 2 = 1) (hb : 0 < b) {a : ℝ} (ha : 0 < a) :
    (minkowskiTime ℝ).IsCommonDevelopment (minkowskiTime ℝ) ∞ ∞ (halfSpace ℝ a) (boost b s) {z | z.1 = 0} ∧
      (∃ p ∈ frontier (halfSpace ℝ a : Set (ℝ × ℝ)), ∃ q ∈ frontier (boost b s '' halfSpace ℝ a),
        Causal.CBG.Corresponds (halfSpace ℝ a : Set (ℝ × ℝ)) (boost b s) p q) ∧
      ∃ (U' : Opens (ℝ × ℝ)) (ψ' : ℝ × ℝ → ℝ × ℝ), halfSpace ℝ a < U' ∧ EqOn ψ' (boost b s) (halfSpace ℝ a) ∧
        (minkowskiTime ℝ).causality.GloballyHyperbolicOn U' ∧
        (minkowskiTime ℝ).IsCommonDevelopment (minkowskiTime ℝ) ∞ ∞ U' ψ' {z | z.1 = 0} := by
  have h1 := boost_halfSpace_isCommonDevelopment h hb ha
  have h2 : ((a, 0) : ℝ × ℝ) ∈ Causal.CBG.correspondingSet (halfSpace ℝ a : Set (ℝ × ℝ)) (boost b s) := by
    rw [boost_halfSpace_correspondingSet]; rfl
  rw [h1.correspondingSet_eq rfl (minkowski_isCkMetric ℝ ∞) (minkowski_isCkMetric ℝ ∞)] at h2
  exact ⟨h1, ⟨_, h2⟩, sbierski_theorem_3_6_flat (minkowski_isCkMetric ℝ ∞) (minkowski_isCkMetric ℝ ∞)
    minkowski_isFlatMetric minkowski_isFlatMetric h1 ⟨_, h2⟩⟩

/-- **The hypotheses hold, for the restart with ETT's Cauchy surfaces**: `U = {t < a}` in the Minkowski plane, `ψ` a boost,
`S = {t = 0}`, any `p` with `t(p) = a`. Every hypothesis of `restart_future` is proved here, and so is its conclusion. -/
theorem boost_halfSpace_restart {b s : ℝ} (h : b ^ 2 - s ^ 2 = 1) (hb : 0 < b) {a : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp : p.1 = a) :
    p ∈ frontier (halfSpace ℝ a : Set (ℝ × ℝ)) ∧
      (minkowskiTime ℝ).causality.Jminus ⊤ {p} ∩ frontier (halfSpace ℝ a : Set (ℝ × ℝ)) ∩
        (minkowskiTime ℝ).causality.Jplus ⊤ {z | z.1 = 0} = {p} ∧
      MapClusterPt (boost b s p) (𝓝[(halfSpace ℝ a : Set (ℝ × ℝ))] p) (boost b s) ∧
      (minkowskiTime ℝ).causality.IsCauchySurface {z | z.1 = 0} ∧
      (minkowskiTime ℝ).causality.IsCauchySurfaceOn (halfSpace ℝ a) {z | z.1 = 0} ∧
      (minkowskiTime ℝ).causality.IsCauchySurface (boost b s '' {z | z.1 = 0}) ∧
      ∃ (U' : Opens (ℝ × ℝ)) (ψ' : ℝ × ℝ → ℝ × ℝ), halfSpace ℝ a < U' ∧
        (minkowskiTime ℝ).IsMorOn (minkowskiTime ℝ) ∞ U' ψ' ∧ EqOn ψ' (boost b s) (halfSpace ℝ a) ∧
        (minkowskiTime ℝ).causality.GloballyHyperbolicOn U' ∧
        (minkowskiTime ℝ).causality.IsCauchySurfaceOn U' {z | z.1 = 0} := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7, h8⟩ := minkowski_halfSpace_hypotheses ha hp
  have h310 := h8.antisymm (show {p} ⊆ _ by
    rintro _ rfl
    exact ⟨⟨Causal.Precausality.mem_Jminus_singleton.2 ((minkowskiTime ℝ).causality.le_refl trivial), h6⟩, h7⟩)
  have hcl : MapClusterPt (boost b s p) (𝓝[(halfSpace ℝ a : Set (ℝ × ℝ))] p) (boost b s) := by
    haveI := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure h6)
    exact (((boost b s).continuous.tendsto p).mono_left nhdsWithin_le_nhds).mapClusterPt
  have hS := minkowskiTime_isCauchySurface (F := ℝ)
  have hSU : (minkowskiTime ℝ).causality.IsCauchySurfaceOn (halfSpace ℝ a) {z | z.1 = 0} :=
    hS.of_causallyConvexIn (h3.causallyConvexIn (m := ⊤) (by simp) (n := ∞) (k := ∞) (by simp) (by simp)
      (minkowski_isCkMetric ℝ ∞) h4 h1.1) h2
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := boost b s
      invFun := boost b (-s)
      left_inv := fun v ↦ by
        simp only [boost_apply]
        refine Prod.ext ?_ ?_
        · linear_combination v.1 * h
        · linear_combination v.2 * h
      right_inv := fun v ↦ by
        simp only [boost_apply]
        refine Prod.ext ?_ ?_
        · linear_combination v.1 * h
        · linear_combination v.2 * h
      continuous_toFun := (boost b s).continuous
      continuous_invFun := (boost b (-s)).continuous }
  have hm := boost_isMorOn h hb ∞ ⊤
  have hS' : (minkowskiTime ℝ).causality.IsCauchySurface (boost b s '' {z | z.1 = 0}) := by
    have h5 : (minkowski ℝ).IsIsometricMap (minkowski ℝ) e :=
      ⟨(contMDiffOn_univ.1 hm.contMDiffOn).of_le (by simp), fun x ↦ hm.val_mfderiv x trivial⟩
    exact ((h5.isCausalIso rfl (τN := minkowskiTime ℝ) (τM := minkowskiTime ℝ) fun x ↦
      hm.val_field_neg x trivial).isCauchySurface_image_iff).1 hS
  exact ⟨h6, h310, hcl, hS, hSU, hS', TimeOrientation.IsCommonDevelopment.restart_future (localUniqueness_flat (K := ℝ))
    (by simp) (minkowski_isCkMetric ℝ ∞) (minkowski_isCkMetric ℝ ∞) minkowski_isFlatMetric minkowski_isFlatMetric
    (hm.mono le_top) (boost_injective h).injOn h1 h1 h2 hS hSU hS' h6 h310 hcl⟩

end Flat

/-! ### The class of all smooth metrics -/

section AllMetrics

/-- `e^{2 t²} (-dt² + dx²)`: to first order Minkowski's metric along `t = 0`, and curved. -/
abbrev bumpMetric : Metric (ℝ × ℝ) (ℝ × ℝ) := conformalMinkowski ℝ (fun p ↦ p.1 ^ 2) (by fun_prop)

/-- The time orientation of `bumpMetric` by `∂_t`. -/
abbrev bumpTime : TimeOrientation bumpMetric := conformalTime ℝ (fun p ↦ p.1 ^ 2) (by fun_prop)

/-- `bumpMetric` and Minkowski's metric have the same first jet along `t = 0`. -/
theorem bump_firstJetAgree : FirstJetAgree (minkowskiTime ℝ) bumpTime (id : ℝ × ℝ → ℝ × ℝ) {z | z.1 = 0} := by
  have hpull : ∀ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (y : ℝ × ℝ), bumpMetric.pullCoordIn id e y =
      Real.exp (2 * (e.symm y).1 ^ 2) • (minkowski ℝ).coordIn e y := fun e y ↦ by
    unfold Metric.pullCoordIn
    rw [mfderiv_id]; rfl
  have hd : ∀ x : ℝ × ℝ, x.1 = 0 → ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ), x ∈ e.source →
      HasFDerivAt (fun y ↦ Real.exp (2 * (e.symm y).1 ^ 2)) (0 : ℝ × ℝ →L[ℝ] ℝ) (e x) := fun x hx e he hxe ↦ by
    have h1 : DifferentiableAt ℝ e.symm (e x) := (contMDiffAt_iff_contDiffAt.1
      (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hxe))).differentiableAt (by simp)
    have h2 := ((h1.hasFDerivAt.fst.pow 2).const_mul 2).exp
    refine h2.congr_fderiv ?_
    rw [e.left_inv hxe, hx]; simp
  refine ⟨fun x hx e he hxe ↦ ?_, fun x hx e he hxe ↦ ?_, fun x _ ↦ ?_⟩
  · have hx : x.1 = 0 := hx
    rw [hpull, e.left_inv hxe, hx]; simp
  · have h1 : DifferentiableAt ℝ ((minkowski ℝ).coordIn e) (e x) :=
      ((minkowski_isCkMetric ℝ ∞).contDiffAt_coordIn (k := ∞) (by simp) he (e.map_source hxe)).differentiableAt (by simp)
    have h2 := (hd x hx e he hxe).smul h1.hasFDerivAt
    rw [funext (hpull e)]
    refine h2.fderiv.trans ?_
    have hx : x.1 = 0 := hx
    rw [e.left_inv hxe, hx]; simp
  · rw [mfderiv_id]; exact bumpTime.isFutureTimelike_field x

/-- **Local uniqueness is false for the class of all smooth metrics**, in dimension two. -/
theorem not_localUniqueness_all : ¬ LocalUniqueness.{0, 0, 0} (ℝ × ℝ) ℝ (fun _ _ _ _ _ ↦ True) := by
  intro hP
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have hbC : bumpMetric.IsCkMetric ∞ := conformalMinkowski_isCkMetric _ (by fun_prop)
  have hgrad : ∀ x ∈ (⊤ : Opens (ℝ × ℝ)), x.1 = 0 → ∃ v, (minkowskiTime ℝ).IsFutureTimelike (x := x) (-v) ∧
      (minkowski ℝ).HasGradient (fun z : ℝ × ℝ ↦ z.1) x v := fun x _ _ ↦ by
    refine ⟨((-1, 0) : ℝ × ℝ), ?_, fun v ↦ ?_⟩
    · have h1 : (-((-1, 0) : ℝ × ℝ)) = (1, 0) := by ext <;> simp
      exact (iff_of_eq (congrArg (fun a : ℝ × ℝ ↦ (minkowskiTime ℝ).IsFutureTimelike (x := x) a) h1)).2
        ((minkowskiTime ℝ).isFutureTimelike_field x)
    · rw [mfderiv_eq_fderiv, (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv]
      change minkowskiForm ℝ (-1, 0) v = (v : ℝ × ℝ).1
      simp
  obtain ⟨O, f, h0O, -, hf, hfφ⟩ := hP.exists_isMorOn (τM := minkowskiTime ℝ) (τN := bumpTime)
    (minkowski_isCkMetric ℝ ∞) hbC trivial trivial (by simp) (U := ⊤) (F := fun z : ℝ × ℝ ↦ z.1) (c := 0)
    (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) hgrad (φ := OpenPartialHomeomorph.refl (ℝ × ℝ)) contMDiffOn_id
    contMDiffOn_id (bump_firstJetAgree.mono fun x hx ↦ hx.2) (r := (0, 0)) trivial rfl (mem_univ _)
  obtain ⟨ε, hε, hεO⟩ := _root_.Metric.isOpen_iff.1 O.isOpen _ h0O
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hfd : ∀ z ∈ O, DifferentiableAt ℝ f z := fun z hz ↦
    (contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt hz)).differentiableAt hi
  have hf0 : ∀ c : ℝ, ((0 : ℝ), c) ∈ O → f (0, c) = (0, c) ∧ HasFDerivAt f (.id ℝ (ℝ × ℝ)) (0, c) := fun c hc ↦ by
    obtain ⟨h1, h2⟩ := firstOrderEqAt_iff.1 (hfφ _ hc trivial rfl)
    refine ⟨h1, (hfd _ hc).hasFDerivAt.congr_fderiv ?_⟩
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h3 := h2 v
    rw [mfderiv_eq_fderiv] at h3
    refine h3.trans ?_
    change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : ℝ × ℝ → ℝ × ℝ) (0, c) v : ℝ × ℝ) = v
    rw [mfderiv_id]; rfl
  -- the reflection `x ↦ 2 c - x`
  let J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hJ : ∀ v : ℝ × ℝ, J v = (v.1, -v.2) := fun v ↦ rfl
  let R : ℝ → ℝ × ℝ → ℝ × ℝ := fun c z ↦ J z + (0, 2 * c)
  have hR : ∀ c z, R c z = (z.1, 2 * c - z.2) := fun c z ↦ by
    simp only [R, hJ]; ext <;> simp; ring
  have hRd : ∀ c z, HasFDerivAt (R c) J z := fun c z ↦ J.hasFDerivAt.add_const _
  have hRd' : ∀ (c : ℝ) (z v : ℝ × ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (R c) z v : ℝ × ℝ) = J v := fun c z v ↦ by
    rw [mfderiv_eq_fderiv, (hRd c z).fderiv]; rfl
  have hJf : ∀ v w, minkowskiForm ℝ (J v) (J w) = minkowskiForm ℝ v w := fun v w ↦ by simp [hJ]
  have hRc : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (R c) := fun c ↦
    (J.contDiff.add contDiff_const).contMDiff
  have hRM : ∀ (c : ℝ) (W : Opens (ℝ × ℝ)), (minkowskiTime ℝ).IsMorOn (minkowskiTime ℝ) ∞ W (R c) := fun c W ↦
    minkowski_isMorOn J _ hJf (by simp [hJ]) ∞ W
  have hRN : ∀ (c : ℝ) (W : Opens (ℝ × ℝ)), bumpTime.IsMorOn bumpTime ∞ W (R c) := fun c W ↦ by
    refine ⟨⟨(hRc c).contMDiffOn, fun z _ v w ↦ ?_⟩, fun z _ ↦ ?_⟩
    · change Real.exp (2 * (R c z).1 ^ 2) * minkowskiForm ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (R c) z v : ℝ × ℝ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (R c) z w : ℝ × ℝ) = Real.exp (2 * z.1 ^ 2) * minkowskiForm ℝ v w
      rw [hRd', hRd', hJf, hR]
    · change Real.exp (2 * (R c z).1 ^ 2) * minkowskiForm ℝ (1, 0)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (R c) z ((1, 0) : ℝ × ℝ) : ℝ × ℝ) < 0
      rw [hRd']
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by simp [hJ])
  -- `f` keeps the second coordinate
  have hsnd : ∀ z ∈ _root_.Metric.ball ((0 : ℝ), (0 : ℝ)) δ, (f z).2 = z.2 := by
    rintro ⟨t, c⟩ hz
    rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff] at hz
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs] at hz
    let V : Opens (ℝ × ℝ) := ⟨_root_.Metric.ball ((0 : ℝ), c) δ, _root_.Metric.isOpen_ball⟩
    have hV : ∀ z : ℝ × ℝ, z ∈ V ↔ |z.1| < δ ∧ |z.2 - c| < δ := fun z ↦ by
      change z ∈ _root_.Metric.ball _ _ ↔ _
      rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff]; simp
    have hVO : V ≤ O := fun z hz' ↦ hεO (by
      obtain ⟨h1, h2⟩ := (hV z).1 hz'
      rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff]
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs]
      refine ⟨by linarith, ?_⟩
      have := abs_add_le (z.2 - c) c
      rw [sub_add_cancel] at this
      linarith)
    have hRV : MapsTo (R c) V V := fun z hz' ↦ by
      obtain ⟨h1, h2⟩ := (hV z).1 hz'
      refine (hV _).2 ?_
      rw [hR]
      refine ⟨h1, ?_⟩
      change |2 * c - z.2 - c| < δ
      rwa [show 2 * c - z.2 - c = -(z.2 - c) by ring, abs_neg]
    have h0V : ((0 : ℝ), c) ∈ V := (hV _).2 (by simpa using hδ0)
    have hfV := hf.mono hVO
    have hg : (minkowskiTime ℝ).IsMorOn bumpTime ∞ V (R c ∘ (f ∘ R c)) :=
      (hRN c ⊤).comp hi (hfV.comp hi (hRM c V) hRV) fun _ _ ↦ trivial
    obtain ⟨h1, h2⟩ := hf0 c (hVO h0V)
    have hR0 : R c (0, c) = (0, c) := by rw [hR]; ext <;> simp; ring
    have h3 : HasFDerivAt (R c ∘ (f ∘ R c)) (.id ℝ (ℝ × ℝ)) (0, c) := by
      have h4 : HasFDerivAt f (.id ℝ (ℝ × ℝ)) (R c (0, c)) := by rw [hR0]; exact h2
      refine ((hRd c _).comp _ (h4.comp _ (hRd c _))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [hJ]
    have h4 : FirstOrderEqAt (ℝ × ℝ) (ℝ × ℝ) (R c ∘ (f ∘ R c)) f (0, c) := by
      refine firstOrderEqAt_iff.2 ⟨by simp only [Function.comp_apply]; rw [hR0, h1, hR0], fun v ↦ ?_⟩
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, h3.fderiv, h2.fderiv]; rfl
    haveI : IsManifold 𝓘(ℝ, ℝ × ℝ) 3 (ℝ × ℝ) := inferInstance
    have h5 := Metric.IsIsometricOn.eqOn_of_firstOrderEqAt rfl (minkowski_isCkMetric ℝ 2) (hbC.of_le h2i) h2i
      (convex_ball ((0 : ℝ), c) δ).isPreconnected hg.1 hfV.1 h0V h4
    have h6 : (t, c) ∈ V := (hV _).2 ⟨hz.1, by simpa using hδ0⟩
    have h7 := congrArg Prod.snd (h5 h6)
    have hRt : R c (t, c) = (t, c) := by rw [hR]; ext <;> simp; ring
    simp only [Function.comp_apply] at h7
    rw [hRt, hR] at h7
    change 2 * c - (f (t, c)).2 = (f (t, c)).2 at h7
    change (f (t, c)).2 = c
    linarith
  -- the conformal factor is `1`
  have hBO : ∀ z ∈ _root_.Metric.ball ((0 : ℝ), (0 : ℝ)) δ, z ∈ O := fun z hz ↦
    hεO (_root_.Metric.ball_subset_ball (by linarith) hz)
  have hD : ∀ z ∈ _root_.Metric.ball ((0 : ℝ), (0 : ℝ)) δ, ∀ v : ℝ × ℝ, (fderiv ℝ f z v).2 = v.2 := fun z hz v ↦ by
    have h1 := (hfd z (hBO z hz)).hasFDerivAt.snd
    have h2 : (fun z ↦ (f z).2) =ᶠ[𝓝 z] Prod.snd :=
      eventually_of_mem (_root_.Metric.isOpen_ball.mem_nhds hz) hsnd
    have h3 := h1.unique ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).congr_of_eventuallyEq h2)
    exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ ↦ T v) h3
  have hiso : ∀ z ∈ _root_.Metric.ball ((0 : ℝ), (0 : ℝ)) δ, ∀ v w : ℝ × ℝ,
      Real.exp (2 * (f z).1 ^ 2) * (-((fderiv ℝ f z v).1 * (fderiv ℝ f z w).1) + v.2 * w.2) =
        -(v.1 * w.1) + v.2 * w.2 := fun z hz v w ↦ by
    have h1 : Real.exp (2 * (f z).1 ^ 2) * minkowskiForm ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f z v : ℝ × ℝ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f z w : ℝ × ℝ) = minkowskiForm ℝ v w := hf.val_mfderiv z (hBO z hz) v w
    rw [mfderiv_eq_fderiv, minkowskiForm_apply, minkowskiForm_apply] at h1
    have h2 : Real.exp (2 * (f z).1 ^ 2) * (-((fderiv ℝ f z v).1 * (fderiv ℝ f z w).1) +
        inner ℝ (fderiv ℝ f z v).2 (fderiv ℝ f z w).2) = -(v.1 * w.1) + inner ℝ v.2 w.2 := h1
    rw [hD z hz, hD z hz] at h2
    simpa [mul_comm] using h2
  have hσ : ∀ z ∈ _root_.Metric.ball ((0 : ℝ), (0 : ℝ)) δ, (f z).1 = 0 ∧ (fderiv ℝ f z (1, 0)).1 ≠ 0 := by
    intro z hz
    have h1 := hiso z hz (1, 0) (1, 0)
    have h2 := hiso z hz (1, 0) (0, 1)
    have h3 := hiso z hz (0, 1) (0, 1)
    set b := (fderiv ℝ f z (1, 0)).1
    set a := (fderiv ℝ f z (0, 1)).1
    have hE := Real.exp_pos (2 * (f z).1 ^ 2)
    simp only [mul_zero, mul_one, add_zero, neg_zero, zero_add] at h1 h2 h3
    have hb : b ≠ 0 := by rintro hb; rw [hb] at h1; simp at h1
    have ha : a = 0 := by
      have := (mul_eq_zero.1 h2).resolve_left hE.ne'
      exact (mul_eq_zero.1 (neg_eq_zero.1 this)).resolve_left hb
    rw [ha] at h3
    simp only [mul_zero, neg_zero, zero_add, mul_one] at h3
    have h4 := (Real.exp_eq_one_iff _).1 h3
    exact ⟨by nlinarith [sq_nonneg (f z).1, pow_eq_zero_iff (two_ne_zero) |>.1 (show (f z).1 ^ 2 = 0 by linarith)], hb⟩
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ _root_.Metric.ball ((0 : ℝ), (0 : ℝ)) δ := _root_.Metric.mem_ball_self hδ0
  refine (hσ _ h0).2 ?_
  have h1 := (hfd _ (hBO _ h0)).hasFDerivAt.fst
  have h2 : (fun z ↦ (f z).1) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] fun _ ↦ 0 :=
    eventually_of_mem (_root_.Metric.isOpen_ball.mem_nhds h0) fun z hz ↦ (hσ z hz).1
  have h3 := h1.unique ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq h2)
  exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ ↦ T (1, 0)) h3

end AllMetrics

end Lorentz
