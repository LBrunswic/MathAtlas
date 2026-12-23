import Lorentz.TimelikeLines.Instance
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Lorentz.AmbientReading.Ers

/-!
# The ambient reading: two instances

Programme target T-loc-quasilinear-reading. **No label is marked.**

1. **The Schwarzschild half-plane `r > 2m`** (`schw_ambient_facts`): `Lorentz.schwMetric`, smooth, given on a proper
   open subset of the plane `(t, r)`. Every property that needs no Cauchy surface; and the ladder forms of tarentin and
   chronal neighbours on the whole plane are false.
2. **A metric that depends on `u`**: `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, `u = t`, that is
   `-dt² + (2 + t²) |dx|²`, on the band `{a < t < b}` of `ℝ × F` (`Lorentz.TimelikeLines.Instance`). Its causal relation
   is explicit (`bandTime_le_iff`), so it is globally hyperbolic (`bandTime_globallyHyperbolic`); `{t = 0}` is a Cauchy
   surface (`bandTime_isCauchySurfaceOn`).
   `band_isCauchyLocalDevelopment`: all the hypotheses of the ERS theorems on one development;
   `instance_ers_theorem_4_64`: Theorem 4.64 applied to `u₁ = t` on the band and `u₂` the clamp of `t` to `[-1, 1]`, on
   the whole space, its three edge hypotheses proved;
   `instance_ers_theorem_4_79_4_80`: Theorems 4.79, 4.80 applied, every hypothesis proved.

## SCOPE (disclosed)

* The global hyperbolicity of the Schwarzschild half-plane is not proved here.
* In the instance of 4.64 `u₂` is not a development: the clamp is not C¹ at `t = ±1`. The theorem asks nothing of `u₂`
  but the edge hypotheses. The overlap is the domain of `u₁`, so the restart is the band itself.
* In the instance of 4.79, 4.80 the « solutions » are the functions equal to `t` on the band, with the band as domain,
  not all the solutions of the equation; `cau` is constant, so `CausalityFollows` says nothing.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

/-! ## 1. The Schwarzschild half-plane -/

/-- **The Schwarzschild exterior `r > 2m`, read in the plane `(t, r)`.** -/
theorem schw_ambient_facts (m : ℝ) :
    (schwTime m).ambientCausality.CausallyArcConnected ∧
    (∀ O : Opens (ℝ × ℝ), (schwTime m).ambientCausality.AbsolutelyMinimalOn O) ∧
    (schwTime m).ambientCausality.TarentinOn (schwExterior m) ∧
    (schwTime m).ambientCausality.ChronalNeighboursOn (schwExterior m) ∧
    (schwTime m).ambientCausality.PushUp ∧
    (schwTime m).ambientCausality.CausallyOpen ∧
    ((schwTime m).ambientCausality.GloballyHyperbolicOn (schwExterior m) ↔
      (schwTime m).causality.GloballyHyperbolic) ∧
    (∀ S : Set (ℝ × ℝ), (schwTime m).ambientCausality.IsCauchyLocalDevelopment (schwExterior m) S ↔
      (schwTime m).causality.GloballyHyperbolic ∧
        (schwTime m).causality.IsCauchySurface (Subtype.val ⁻¹' S)) ∧
    ¬ (schwTime m).ambientCausality.Tarentin ∧ ¬ (schwTime m).ambientCausality.ChronalNeighbours := by
  have h0 : ((0, 0) : ℝ × ℝ) ∉ schwExterior m := fun h ↦ lt_irrefl _ h.1
  have hk := schwMetric_isLocallyLipschitz m
  exact ⟨(schwTime m).ambientCausality_causallyArcConnected, (schwTime m).ambientCausality_absolutelyMinimalOn,
    (schwTime m).ambientCausality_tarentinOn, (schwTime m).ambientCausality_chronalNeighboursOn,
    (schwTime m).ambientCausality_pushUp hk, (schwTime m).ambientCausality_causallyOpen hk,
    (schwTime m).ambientCausality_globallyHyperbolicOn_iff,
    fun _ ↦ (schwTime m).ambientCausality_isCauchyLocalDevelopment_iff hk,
    (schwTime m).not_tarentin_of_notMem h0, (schwTime m).not_chronalNeighbours_of_notMem h0⟩

/-! ## 2. `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, `u = t` -/

namespace Quasilinear

/-- The time in which the light cones of `-dt² + (2 + t²) |dx|²` have slope 1: a primitive of `1/√(2 + t²)`. -/
def bandClock (t : ℝ) : ℝ := Real.arsinh (t / √2)

theorem bandClock_strictMono : StrictMono bandClock := fun _ _ h ↦
  Real.arsinh_lt_arsinh.2 (div_lt_div_of_pos_right h (by positivity))

theorem continuous_bandClock : Continuous bandClock := by
  unfold bandClock; exact Real.continuous_arsinh.comp (by fun_prop)

theorem hasDerivAt_bandClock (t : ℝ) :
    ∃ κ : ℝ, HasDerivAt bandClock κ t ∧ 0 < κ ∧ κ ^ 2 * (2 + t ^ 2) = 1 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2' : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : 0 < 1 + (t / √2) ^ 2 := by positivity
  refine ⟨_, (Real.hasDerivAt_arsinh (t / √2)).comp t ((hasDerivAt_id t).div_const _), by positivity, ?_⟩
  rw [mul_pow, inv_pow, Real.sq_sqrt h3.le, div_pow, div_pow, h2']
  field_simp

/-- The inverse of the clock. -/
theorem hasDerivAt_sinh_clock (s : ℝ) : HasDerivAt (fun s ↦ √2 * Real.sinh s) (√2 * Real.cosh s) s :=
  (Real.hasDerivAt_sinh s).const_mul _

theorem sinh_bandClock (t : ℝ) : √2 * Real.sinh (bandClock t) = t := by
  rw [bandClock, Real.sinh_arsinh]; field_simp

theorem bandClock_sinh (s : ℝ) : bandClock (√2 * Real.sinh s) = s := by
  rw [bandClock, mul_div_cancel_left₀ _ (by positivity), Real.arsinh_sinh]

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem bandTime_isFutureCausal_iff {a b : ℝ} (x : band F a b) (v : ℝ × F) :
    (bandTime F a b).IsFutureCausal (x := x) v ↔ 0 < v.1 ∧ (2 + x.1.1 ^ 2) * ‖v.2‖ ^ 2 ≤ v.1 ^ 2 := by
  have e1 : ∀ w : ℝ × F, (metric (exU_isHyperbolicOn F (band F a b))).form x w v =
      -(w.1 * v.1) + (2 + x.1.1 ^ 2) * inner ℝ w.2 v.2 := fun w ↦ by
    change field (exG F) (exU F) x w v = _
    rw [field_exU, stretchForm_apply]; ring
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    change (metric (exU_isHyperbolicOn F (band F a b))).form x v v ≤ 0 at h1
    change (metric (exU_isHyperbolicOn F (band F a b))).form x ((1, 0) : ℝ × F) v < 0 at h2
    rw [e1] at h1 h2
    rw [real_inner_self_eq_norm_sq] at h1
    simp only [one_mul, inner_zero_left, mul_zero, add_zero, neg_lt_zero] at h2
    exact ⟨h2, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
    · have h : v = 0 := h
      rw [h] at h1; exact lt_irrefl _ h1
    · change (metric (exU_isHyperbolicOn F (band F a b))).form x v v ≤ 0
      rw [e1, real_inner_self_eq_norm_sq]; nlinarith
    · change (metric (exU_isHyperbolicOn F (band F a b))).form x ((1, 0) : ℝ × F) v < 0
      rw [e1]; simpa using h1

/-- A causal arc is in the cone of the clock: the mean value inequality. -/
theorem bandTime_causalStep_norm_le {a b : ℝ} {O : Opens (band F a b)} {x y : band F a b}
    (h : (bandTime F a b).CausalStep O x y) :
    ‖y.1.2 - x.1.2‖ ≤ bandClock y.1.1 - bandClock x.1.1 := by
  obtain ⟨γ, h⟩ := h
  have hc : ContDiffOn ℝ 1 (fun t ↦ (γ t).1) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_opens_iff.1 h.contMDiffOn)
  have hex : ∀ t : ℝ, ∃ w : ℝ × F, ∃ κ : ℝ, t ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun t ↦ (γ t).1) w (Icc 0 1) t ∧ HasDerivAt bandClock κ (γ t).1.1 ∧ ‖w.2‖ ≤ κ * w.1 :=
    fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨κ, hκ, hκ0, hκ1⟩ := hasDerivAt_bandClock (γ t).1.1
      refine ⟨_, κ, fun _ ↦ ⟨(hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt, hκ, ?_⟩⟩
      have hv := h.velocity t ht
      have e : (velocity (E := ℝ × F) γ t : ℝ × F) = derivWithin (fun t ↦ (γ t).1) (Icc 0 1) t := by
        rw [← velocity_opens h.contMDiffOn ht]
        unfold velocity
        rw [mfderivWithin_eq_fderivWithin]
        rfl
      obtain ⟨h1, h2⟩ := (bandTime_isFutureCausal_iff F (γ t) _).1 hv
      rw [e] at h1 h2
      refine abs_le_of_sq_le_sq' ?_ (mul_pos hκ0 h1).le |>.2
      calc ‖(derivWithin (fun t ↦ (γ t).1) (Icc 0 1) t).2‖ ^ 2
          = κ ^ 2 * ((2 + (γ t).1.1 ^ 2) * ‖(derivWithin (fun t ↦ (γ t).1) (Icc 0 1) t).2‖ ^ 2) := by
            rw [← mul_assoc, hκ1, one_mul]
        _ ≤ κ ^ 2 * (derivWithin (fun t ↦ (γ t).1) (Icc 0 1) t).1 ^ 2 := by gcongr
        _ = _ := by ring
    · exact ⟨0, 0, fun h ↦ absurd h ht⟩
  choose w κ hw using hex
  have hder : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (γ t).1) (w t) (Ici t) t := fun t ht ↦
    (hw t (Ico_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
    (f := fun t ↦ (γ t).1.2 - (γ 0).1.2) (f' := fun t ↦ (w t).2)
    (B := fun t ↦ bandClock (γ t).1.1 - bandClock (γ 0).1.1) (B' := fun t ↦ κ t * (w t).1)
    ((continuous_snd.comp_continuousOn hc.continuousOn).sub continuousOn_const)
    (fun t ht ↦ ((hasFDerivAt_snd (𝕜 := ℝ) (p := (γ t).1)).comp_hasDerivWithinAt t
      (hder t ht)).sub_const _)
    (by simp) (((continuous_bandClock.comp continuous_fst).comp_continuousOn hc.continuousOn).sub
      continuousOn_const)
    (fun t ht ↦ ((hw t (Ico_subset_Icc_self ht)).2.1.comp_hasDerivWithinAt t
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (γ t).1)).comp_hasDerivWithinAt t (hder t ht))).sub_const _)
    (fun t ht ↦ (hw t (Ico_subset_Icc_self ht)).2.2) (right_mem_Icc.2 zero_le_one)
  simpa only [h.source, h.target] using key

/-- **The causal relation of `-dt² + (2 + t²) |dx|²` on the band.** -/
theorem bandTime_le_iff {a b : ℝ} (x y : band F a b) : (bandTime F a b).causality.le ⊤ x y ↔
    ‖y.1.2 - x.1.2‖ ≤ bandClock y.1.1 - bandClock x.1.1 := by
  constructor
  · rintro (⟨rfl, -⟩ | h)
    · simp
    · induction h with
      | single h => exact bandTime_causalStep_norm_le F h
      | @tail p q _ h ih =>
        have h1 := bandTime_causalStep_norm_le F h
        have h2 := norm_sub_le_norm_sub_add_norm_sub q.1.2 p.1.2 x.1.2
        linarith
  · intro h
    rcases ((norm_nonneg _).trans h).eq_or_lt with h0 | h0
    · refine Or.inl ⟨Subtype.ext (Prod.ext ?_ ?_), trivial⟩
      · exact bandClock_strictMono.injective (by linarith)
      · rw [← h0, norm_le_zero_iff, sub_eq_zero] at h; exact h.symm
    set α := bandClock x.1.1 with hα
    set δ := bandClock y.1.1 - bandClock x.1.1 with hδ
    let c : ℝ → ℝ × F := fun s ↦ (√2 * Real.sinh (α + s * δ), x.1.2 + s • (y.1.2 - x.1.2))
    have hmono : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ band F a b := fun s hs ↦ by
      have h1 : x.1.1 ≤ (c s).1 := by
        rw [← bandClock_strictMono.le_iff_le, bandClock_sinh]; nlinarith [hs.1]
      have h2 : (c s).1 ≤ y.1.1 := by
        rw [← bandClock_strictMono.le_iff_le, bandClock_sinh]; nlinarith [hs.2]
      exact ⟨x.2.1.trans_le h1, h2.trans_lt y.2.2⟩
    classical
    let γ : ℝ → band F a b := fun s ↦ if hs : c s ∈ band F a b then ⟨c s, hs⟩ else x
    have hγ : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).1 = c s := fun s hs ↦ by simp only [γ, dif_pos (hmono s hs)]
    have hd : ∀ s, HasDerivAt c (√2 * Real.cosh (α + s * δ) * δ, y.1.2 - x.1.2) s := fun s ↦ by
      refine HasDerivAt.prodMk ((hasDerivAt_sinh_clock _).comp s ?_) ?_
      · simpa using ((hasDerivAt_id s).mul_const δ).const_add α
      · simpa using ((hasDerivAt_id s).smul_const (y.1.2 - x.1.2)).const_add x.1.2
    have hcd : ContDiff ℝ 1 c := by
      refine ContDiff.prodMk ?_ ?_
      · exact contDiff_const.mul (Real.contDiff_sinh.comp (by fun_prop))
      · fun_prop
    have hcM : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × F) 1 γ (Icc 0 1) :=
      contMDiffOn_opens_iff.2 ((contMDiffOn_iff_contDiffOn.2 hcd.contDiffOn).congr hγ)
    refine Or.inr (TransGen.single ⟨γ, hcM, fun _ _ ↦ trivial, fun s hs ↦ ?_, Subtype.ext ?_, Subtype.ext ?_⟩)
    · have e : (velocity (E := ℝ × F) γ s : ℝ × F) = (√2 * Real.cosh (α + s * δ) * δ, y.1.2 - x.1.2) := by
        rw [← velocity_opens hcM hs]
        unfold velocity
        rw [mfderivWithin_eq_fderivWithin]
        exact ((hd s).hasDerivWithinAt.congr hγ (hγ s hs)).derivWithin (uniqueDiffOn_Icc_zero_one s hs)
      refine (bandTime_isFutureCausal_iff F (γ s) _).2 ?_
      rw [e, hγ s hs]
      have h2' : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      refine ⟨mul_pos (mul_pos (by positivity) (Real.cosh_pos _)) h0, ?_⟩
      change (2 + (√2 * Real.sinh (α + s * δ)) ^ 2) * ‖y.1.2 - x.1.2‖ ^ 2 ≤ (√2 * Real.cosh (α + s * δ) * δ) ^ 2
      rw [mul_pow, mul_pow, mul_pow, h2', Real.cosh_sq]
      have h3 : ‖y.1.2 - x.1.2‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 + 2 * Real.sinh (α + s * δ) ^ 2)]
    · rw [hγ 0 ⟨le_rfl, zero_le_one⟩]
      refine Prod.ext ?_ ?_
      · change √2 * Real.sinh (α + 0 * δ) = x.1.1
        rw [zero_mul, add_zero, sinh_bandClock]
      · change x.1.2 + (0 : ℝ) • (y.1.2 - x.1.2) = x.1.2
        rw [zero_smul, add_zero]
    · rw [hγ 1 ⟨zero_le_one, le_rfl⟩]
      refine Prod.ext ?_ ?_
      · change √2 * Real.sinh (α + 1 * δ) = y.1.1
        rw [one_mul, hδ, hα, add_sub_cancel, sinh_bandClock]
      · change x.1.2 + (1 : ℝ) • (y.1.2 - x.1.2) = y.1.2
        rw [one_smul, add_sub_cancel]

/-- **The band is globally hyperbolic for `g(u, du)`, `u = t`.** -/
theorem bandTime_globallyHyperbolic [FiniteDimensional ℝ F] (a b : ℝ) :
    (bandTime F a b).causality.GloballyHyperbolic := by
  haveI := FiniteDimensional.proper ℝ F
  have hs := (exG_isSubluminal F).isSubluminalOn (exU_isHyperbolicOn F (band F a b))
  refine ⟨TimeOrientation.causality_isCausal_of_ambient
    (ambientCausality_isCausal hs (σ := bandTime F a b) fun _ ↦ one_pos), fun p q ↦ ?_⟩
  set K : Set (ℝ × F) := (Icc p.1.1 q.1.1 ×ˢ univ) ∩ {z | ‖z.2 - p.1.2‖ ≤ bandClock z.1 - bandClock p.1.1 ∧
    ‖q.1.2 - z.2‖ ≤ bandClock q.1.1 - bandClock z.1} with hK
  have hc := continuous_bandClock
  have hKc : IsCompact K := by
    have hcl : IsClosed K := (isClosed_Icc.prod isClosed_univ).inter (IsClosed.and
      (isClosed_le (f := fun z : ℝ × F ↦ ‖z.2 - p.1.2‖) (g := fun z ↦ bandClock z.1 - bandClock p.1.1)
        (by fun_prop) (by fun_prop))
      (isClosed_le (f := fun z : ℝ × F ↦ ‖q.1.2 - z.2‖) (g := fun z ↦ bandClock q.1.1 - bandClock z.1)
        (by fun_prop) (by fun_prop)))
    refine ((isCompact_Icc (a := p.1.1) (b := q.1.1)).prod
      (isCompact_closedBall p.1.2 (bandClock q.1.1 - bandClock p.1.1))).of_isClosed_subset hcl ?_
    rintro z ⟨⟨h1, -⟩, h2, -⟩
    refine ⟨h1, ?_⟩
    rw [mem_closedBall_iff_norm]
    exact h2.trans (sub_le_sub_right (bandClock_strictMono.monotone h1.2) _)
  have hKW : K ⊆ range (Subtype.val : band F a b → ℝ × F) := by
    rintro z ⟨⟨h1, -⟩, -⟩
    exact ⟨⟨z, p.2.1.trans_le h1.1, h1.2.trans_lt q.2.2⟩, rfl⟩
  have e : (bandTime F a b).causality.diamond ⊤ p q = Subtype.val ⁻¹' K := by
    ext z
    rw [Causal.Causality.mem_diamond, bandTime_le_iff, bandTime_le_iff]
    refine ⟨fun h ↦ ⟨⟨⟨?_, ?_⟩, trivial⟩, h⟩, fun h ↦ h.2⟩
    · exact bandClock_strictMono.le_iff_le.1 (sub_nonneg.1 ((norm_nonneg _).trans h.1))
    · exact bandClock_strictMono.le_iff_le.1 (sub_nonneg.1 ((norm_nonneg _).trans h.2))
  rw [e]
  exact (IsInducing.subtypeVal.isCompact_preimage_iff hKW).2 hKc

theorem bandTime_isCauchySurface [FiniteDimensional ℝ F] {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (bandTime F a b).causality.IsCauchySurface (Subtype.val ⁻¹' {z : ℝ × F | z.1 = 0}) :=
  (bandTime F a b).ambientCausality_isCauchySurfaceOn_iff.1 (bandTime_isCauchySurfaceOn F ha hb)

/-- **The hypotheses of the ERS theorems on one development hold for `g(u, du)`, `u = t`, on the band**: globally
hyperbolic, tarentin, compact slabs, `{t = 0}` a Cauchy surface, read in `ℝ × F`. -/
theorem band_isCauchyLocalDevelopment [FiniteDimensional ℝ F] {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (bandTime F a b).ambientCausality.IsCauchyLocalDevelopment (band F a b) {z : ℝ × F | z.1 = 0} :=
  ((ambient_facts_of_contDiffOn (bandTime F a b) (contDiff_exG F 1) contDiff_fst.contDiffOn).2.2 _).2
    ⟨bandTime_globallyHyperbolic F a b, bandTime_isCauchySurface F ha hb⟩

/-! ### Theorem 4.64 -/

/-- When `W` itself is a common development of `W` and `U₂`, the three edge hypotheses of Theorem 4.64 hold: the
restart is `W`. -/
theorem _root_.Causal.Causality.IsCommonDevelopment.edge {M : Type u} [TopologicalSpace M] {C : Causal.Causality M}
    {S : Set M} {W U₂ : Opens M} {agree : Opens M → Prop} (h : C.IsCommonDevelopment S W U₂ agree W) :
    (∃ O, C.IsCommonDevelopment S W U₂ agree O) ∧
    (∀ O, C.IsCommonDevelopment S W U₂ agree O → C.FrontierStaysIn W S O ((W ⊓ U₂ : Opens M) : Set M)) ∧
    ∀ O, C.IsCommonDevelopment S W U₂ agree O → C.SliceRestart W S O ((W ⊓ U₂ : Opens M) : Set M)
      fun _ ↦ ∃ O', C.IsCommonDevelopment S W U₂ agree O' ∧ O < O' := by
  refine ⟨⟨W, h⟩, fun O _ q _ ↦ ⟨fun _ x hx ↦ h.le ?_, fun _ x hx ↦ h.le ?_⟩, fun O hO p hp _ ↦
    ⟨W, h, lt_of_le_of_ne (hO.le.trans inf_le_left) ?_⟩⟩
  · obtain ⟨⟨⟨_, _, hx⟩, _⟩, _⟩ := hx; exact C.le_mem_left hx
  · obtain ⟨⟨⟨_, _, hx⟩, _⟩, _⟩ := hx; exact C.le_mem_right hx
  · rintro rfl
    exact (O.isOpen.frontier_eq ▸ hp.1).2 hp.2.1

/-- `t` clamped to `[-1, 1]`: equal to `u = t` on the band `{-1 < t < 1}`, not on the space. -/
def clampU (x : ℝ × F) : ℝ := max (-1) (min x.1 1)

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem clampU_eqOn : EqOn (fun x : ℝ × F ↦ x.1) (clampU F) {x | -1 < x.1 ∧ x.1 < 1} := fun x hx ↦ by
  rw [clampU, min_eq_left hx.2.le, max_eq_right hx.1.le]

theorem band_isCommonDevelopment [FiniteDimensional ℝ F] {u₂ : ℝ × F → ℝ} {U₂ : Opens (ℝ × F)}
    (hU₂ : band F (-1) 1 ≤ U₂) (hu : EqOn (exU F) u₂ (band F (-1) 1)) :
    (bandTime F (-1) 1).ambientCausality.IsCommonDevelopment {z : ℝ × F | z.1 = 0} (band F (-1) 1) U₂
      (fun O : Opens (ℝ × F) ↦ EqOn (exU F) u₂ O) (band F (-1) 1) :=
  ⟨le_inf le_rfl hU₂, zero_subset_band F (by norm_num) one_pos, hu,
    bandTime_isCauchySurfaceOn F (by norm_num) one_pos⟩

omit [InnerProductSpace ℝ F] in
theorem isPreconnected_band [NormedSpace ℝ F] (a b : ℝ) : IsPreconnected (band F a b : Set (ℝ × F)) :=
  ((convex_Ioo a b).is_linear_preimage (f := Prod.fst) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩).isPreconnected

/-- **Theorem 4.64 applied**: `u₁ = t` on the band `{-1 < t < 1}`, `u₂` the clamp of `t` on the whole space, which
differs from `t` somewhere. Every hypothesis is proved. -/
theorem instance_ers_theorem_4_64 [FiniteDimensional ℝ F] :
    (∃ x, exU F x ≠ clampU F x) ∧
    EqOn (exU F) (clampU F) (band F (-1) 1 ⊓ ⊤ : Opens (ℝ × F)) ∧
    (bandTime F (-1) 1).ambientCausality.GloballyHyperbolicOn (band F (-1) 1 ⊓ ⊤) := by
  obtain ⟨h1, h2, h3⟩ := (band_isCommonDevelopment F (U₂ := ⊤) le_top (clampU_eqOn F)).edge
  have e : (band F (-1) 1 ⊓ ⊤ : Opens (ℝ × F)) = band F (-1) 1 := inf_top_eq _
  have key := ers_theorem_4_64 (U₂ := ⊤) (S := {z : ℝ × F | z.1 = 0}) (bandTime F (-1) 1) (contDiff_exG F 1)
    contDiff_fst.contDiffOn (bandTime_globallyHyperbolic F (-1) 1)
    (bandTime_isCauchySurface F (by norm_num) one_pos) (by rw [e]; exact isPreconnected_band F _ _) h1 h2 h3
  refine ⟨⟨(2, 0), ?_⟩, key.1, key.2.2.1⟩
  norm_num [exU, clampU]

/-! ### Theorems 4.79 and 4.80 -/

/-- `{t = 0}` is a Cauchy surface of the band for Minkowski's causality. -/
theorem minkowskiTime_isCauchySurfaceOn_band [FiniteDimensional ℝ F] {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (minkowskiTime F).causality.IsCauchySurfaceOn (band F a b) {z : ℝ × F | z.1 = 0} := by
  set σ := (minkowskiTime F).restrict (band F a b) with hσ
  have e : (σ.ambientCausality.restrict (band F a b)).toSubtype =
      ((minkowskiTime F).causality.restrict (band F a b)).toSubtype := by
    apply Causal.causality_eq_of_toPrecausality
    ext O x y
    · exact ((minkowskiTime F).restrict_ambientCausality_iff (Causal.imageOpens_le O) x y).1
    · exact ((minkowskiTime F).restrict_ambientCausality_iff (Causal.imageOpens_le O) x y).2
  rw [Causal.Causality.isCauchySurfaceOn_iff_toSubtype, ← e, ← Causal.Causality.isCauchySurfaceOn_iff_toSubtype]
  have hk : ((minkowski F).restrict (band F a b)).IsCkMetric 2 := (minkowski_isCkMetric F 2).restrict _
  have hle : ∀ x y : ℝ × F, σ.ambientCausality.le (band F a b) x y → ‖y.2 - x.2‖ ≤ y.1 - x.1 := fun x y h ↦
    minkowskiTime_norm_le_of_le (((minkowskiTime F).restrict_ambientCausality_iff le_rfl
      ⟨x, σ.ambientCausality.le_mem_left h⟩ ⟨y, σ.ambientCausality.le_mem_right h⟩).1.1 h)
  have hcaus : ∀ ⦃x y : ℝ × F⦄, σ.ambientCausality.le (band F a b) x y →
      σ.ambientCausality.le (band F a b) y x → x = y := fun x y h h' ↦ by
    have h1 := hle x y h
    have h2 := hle y x h'
    have h3 := norm_nonneg (y.2 - x.2)
    have h4 := norm_nonneg (x.2 - y.2)
    have h5 : ‖y.2 - x.2‖ ≤ 0 := by linarith
    exact Prod.ext (by linarith) (sub_eq_zero.1 (norm_le_zero_iff.1 h5)).symm
  have hF : ∀ x : band F a b, σ.IsFutureCausal (x := x) (exT F x : ℝ × F) := fun x ↦ by
    have hp : 0 < 1 + x.1.1 ^ 2 := by positivity
    refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
    · have h : (exT F x.1).1 = 0 := congrArg Prod.fst (h : (exT F x.1 : ℝ × F) = 0)
      exact hp.ne' h
    · change minkowskiForm F (exT F x.1) (exT F x.1) ≤ 0
      simp only [exT, minkowskiForm_apply, inner_zero_left, add_zero]; nlinarith
    · change minkowskiForm F (1, 0) (exT F x.1) < 0
      simp only [exT, minkowskiForm_apply, inner_zero_left, add_zero, one_mul]; linarith
  intro I c hc
  exact existsUnique_mem_of_no_end F ha hb hc.1.nonempty hc.1.ordConnected hc.1.continuousOn
    (fun t ht ↦ hc.1.mem ht) (fun s hs t ht h ↦ hle _ _ (hc.1.le_of_le hs ht h))
    (fun y hy ↦ TimeOrientation.not_isFutureEnd_of_inextensible hk (contDiff_exT F).contDiffOn hF hcaus hc hy)
    fun y hy ↦ TimeOrientation.not_isPastEnd_of_inextensible hk (contDiff_exT F).contDiffOn hF hcaus hc hy

/-- The « solutions » of the instance: the functions equal to `t` on the band, solving there. -/
def bandSol (U : Opens (ℝ × F)) (u : ℝ × F → ℝ) : Prop := U = band F (-1) 1 ∧ EqOn (exU F) u U

/-- **Theorems 4.79 and 4.80 applied**, every hypothesis proved: the equation `g^{μν}(u, du) ∂_μ ∂_ν u = 0` with
`g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, the solution `u = t` on the band, `S = {t = 0}`. -/
theorem instance_ers_theorem_4_79_4_80 [FiniteDimensional ℝ F] :
    (∃ U u, Causal.IsMaximalUniqueDevelopment (bandSol F) (fun _ ↦ (bandTime F (-1) 1).ambientCausality)
      {z : ℝ × F | z.1 = 0} U u) ∧
    ∃ U u, Causal.IsMaximalMDevelopment (bandSol F) (fun _ ↦ (bandTime F (-1) 1).ambientCausality)
      (minkowskiTime F).causality {z : ℝ × F | z.1 = 0} U u := by
  set σ := bandTime F (-1) 1 with hσ
  have hs := (exG_isSubluminal F).isSubluminalOn (exU_isHyperbolicOn F (band F (-1) 1))
  have hpos : ∀ x : band F (-1) 1, 0 < (σ.field x : ℝ × F).1 := fun _ ↦ one_pos
  have hcau : ∀ U u, bandSol F U u → ContDiffOn ℝ 2 u U ∧ IsForwardCausalityOf (exG F) σ.ambientCausality u U := by
    rintro U u ⟨rfl, hu⟩
    exact ⟨contDiff_fst.contDiffOn.congr hu.symm, IsForwardCausalityOf.congr
      ⟨exU_isHyperbolicOn F _, σ, hpos, σ.ambientCausality_restrict_toSubtype⟩ hu⟩
  have hloc : Causal.SolutionLocal (bandSol F) := fun U u v huv h ↦ ⟨h.1, h.2.trans huv⟩
  have hglue : Causal.SolutionsGlue (bandSol F) := by
    rintro 𝒰 v ⟨U₀, hU₀⟩ h
    have e : sSup 𝒰 = band F (-1) 1 := le_antisymm (sSup_le fun U hU ↦ (h U hU).1.le)
      ((h U₀ hU₀).1 ▸ le_sSup hU₀)
    exact ⟨e, by rw [e, ← (h U₀ hU₀).1]; exact (h U₀ hU₀).2⟩
  have hfollow : Causal.CausalityFollows fun _ : ℝ × F → ℝ ↦ σ.ambientCausality :=
    fun _ _ _ _ _ _ _ _ ↦ Iff.rfl
  have hk : (metric (exU_isHyperbolicOn F (band F (-1) 1))).IsCkMetric 2 :=
    metric_isCkMetric _ (contDiff_exG F 2) contDiff_fst.contDiffOn
  have hcaus := ambientCausality_isCausal hs hpos
  have hinext : ∀ U u, bandSol F U u →
      Causal.Causality.InextensibleNestedOn σ.ambientCausality (minkowskiTime F).causality U := by
    rintro U u ⟨rfl, -⟩
    exact TimeOrientation.inextensibleNestedOn_of_curveNestedOn hk (contDiff_exT F).contDiffOn
      (exT_isFutureCausal F (-1) 1)
      (fun x y h h' ↦ hcaus (σ.ambientCausality.le_mono le_top h) (σ.ambientCausality.le_mono le_top h'))
      (curveNestedOn_minkowski hs hpos)
  have hac : (minkowskiTime F).causality.IsAcausal {z : ℝ × F | z.1 = 0} := fun x hx y hy h ↦ by
    have h1 := minkowskiTime_norm_le_of_le h
    rw [show x.1 = 0 from hx, show y.1 = 0 from hy, sub_zero, norm_le_zero_iff, sub_eq_zero] at h1
    exact Prod.ext ((show x.1 = 0 from hx).trans (show y.1 = 0 from hy).symm) h1.symm
  have hm := minkowskiTime_isCauchySurfaceOn_band F (a := -1) (b := 1) (by norm_num) one_pos
  have hex : ∃ U u, Causal.IsDevelopment (bandSol F) (fun _ ↦ σ.ambientCausality) {z : ℝ × F | z.1 = 0} U u :=
    ⟨_, exU F, ⟨rfl, fun _ _ ↦ rfl⟩, zero_subset_band F (by norm_num) one_pos,
      bandTime_isCauchySurfaceOn F (by norm_num) one_pos⟩
  have hDm : ∀ U u, Causal.IsDevelopment (bandSol F) (fun _ ↦ σ.ambientCausality) {z : ℝ × F | z.1 = 0} U u →
      ∃ W : Opens (ℝ × F), W ≤ U ∧ {z : ℝ × F | z.1 = 0} ⊆ W ∧
        (minkowskiTime F).causality.IsCauchySurfaceOn W {z : ℝ × F | z.1 = 0} ∧ bandSol F W u := fun U u h ↦
    ⟨U, le_rfl, h.subset, by rw [h.solves.1]; exact hm, h.solves⟩
  have hG : ∀ U u, Causal.IsMDevelopment (bandSol F) (fun _ ↦ σ.ambientCausality) (minkowskiTime F).causality
      {z : ℝ × F | z.1 = 0} U u → σ.ambientCausality.GloballyHyperbolicOn U := fun U u h ↦ by
    rw [h.1.solves.1]
    exact σ.ambientCausality_globallyHyperbolicOn_iff.2 (bandTime_globallyHyperbolic F (-1) 1)
  have hedge : ∀ U₁ u₁ U₂ u₂, Causal.IsMDevelopment (bandSol F) (fun _ ↦ σ.ambientCausality)
      (minkowskiTime F).causality {z : ℝ × F | z.1 = 0} U₁ u₁ →
      Causal.IsDevelopment (bandSol F) (fun _ ↦ σ.ambientCausality) {z : ℝ × F | z.1 = 0} U₂ u₂ →
      σ.ambientCausality.IsCommonDevelopment {z : ℝ × F | z.1 = 0} U₁ U₂
        (fun O : Opens (ℝ × F) ↦ EqOn u₁ u₂ O) U₁ := by
    rintro U₁ u₁ U₂ u₂ ⟨⟨⟨rfl, h1⟩, hS, hC⟩, -⟩ ⟨⟨rfl, h2⟩, -, -⟩
    exact ⟨le_inf le_rfl le_rfl, hS, h1.symm.trans h2, hC⟩
  exact ⟨ers_theorem_4_79 (contDiff_exG F 1) (exG_isSubluminal F) hcau hloc hglue hfollow hinext hac
      (isConnected_zero F).isPreconnected hex hDm hG (fun _ _ _ _ h h' ↦ (hedge _ _ _ _ h h').edge.1)
      (fun _ _ _ _ h h' ↦ (hedge _ _ _ _ h h').edge.2.1) fun _ _ _ _ h h' ↦ (hedge _ _ _ _ h h').edge.2.2,
    ers_theorem_4_80 (contDiff_exG F 1) (exG_isSubluminal F) hcau hloc hglue hfollow hinext hac
      (isConnected_zero F).isPreconnected hex hDm hG (fun _ _ _ _ h h' ↦ (hedge _ _ _ _ h h').edge.1)
      (fun _ _ _ _ h h' ↦ (hedge _ _ _ _ h h').edge.2.1) fun _ _ _ _ h h' ↦ (hedge _ _ _ _ h h').edge.2.2⟩

end Quasilinear

end Lorentz
