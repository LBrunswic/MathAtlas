import Lorentz.ConeSplitting.Theorem
import Causal.Model.ConeFieldTime

/-!
# Instances, and a cone field with no splitting along causal lines

Programme target T-cone-smooth-splitting (`programme/roadmap.toml`; DEC-343), part 5. **No label is marked**: the source is not ledgered.

* `slope_splitting`: Minkowski's cones `‖w‖ ≤ dt` on `ℝ × F`, `F` of finite dimension: the splitting exists, with timelike lines.
* `forkField`: on the plane, the rays `ℝ_{>0} (1, 1)` for `x > 0`, `ℝ_{>0} (1, -1)` for `x < 0`, and the cone `|w| ≤ dt` for `x = 0`: a closed cone field, nowhere empty, hyperbolic.
* **`fork_splitting`**: so it splits smoothly, with lines in the cones `|w| < 2 dt`. **`fork_no_causal_splitting`**: no diffeomorphism of the plane onto a product `ℝ × N` has all its lines causal for this field. So in Corollary 1.8 of
  Bernard–Suhr the lines cannot be asked to be causal: they are for the enlargements of the field only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe w

/-- **Minkowski's cones** on `ℝ × F`: a splitting with timelike lines. `T` is not `t`: it is the function of the general theorem. -/
theorem slope_splitting (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ (R : RegularLevel (ℝ × F) (ℝ × F) F ∞) (ψ : (ℝ × F) ≃ₘ^∞⟮𝓘(ℝ, ℝ × F), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)⟯ (ℝ × R.Carrier)),
      IsConeSplitting (Causal.slopePair F 1 1 one_pos le_rfl) (Causal.slopePair F 1 1 one_pos le_rfl).timelike R ψ :=
  (Causal.slopePair F 1 1 one_pos le_rfl).exists_smooth_splitting_timelike (fun _ ↦ ⟨((1 : ℝ), (0 : F)), show ‖(0 : F)‖ < 1 * 1 by simp⟩) (Causal.slopePair_isHyperbolic one_pos)
    (by rw [finrank_prod, finrank_self, add_comm])

/-- **The forked field.** -/
def forkField : Causal.ClosedConeField (ℝ × ℝ) (ℝ × ℝ) where
  carrier := {p | 0 < (p.2 : ℝ × ℝ).1 ∧ |(p.2 : ℝ × ℝ).2| ≤ (p.2 : ℝ × ℝ).1 ∧ (0 < p.1.2 → (p.2 : ℝ × ℝ).2 = (p.2 : ℝ × ℝ).1) ∧ (p.1.2 < 0 → (p.2 : ℝ × ℝ).2 = -(p.2 : ℝ × ℝ).1)}
  isCone z := by
    refine ⟨fun k v hk hv ↦ ?_, fun v w hv hw ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hv
      refine ⟨mul_pos hk h1, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · change |k * (v : ℝ × ℝ).2| ≤ k * (v : ℝ × ℝ).1
        rw [abs_mul, abs_of_pos hk]; exact mul_le_mul_of_nonneg_left h2 hk.le
      · exact congrArg (k * ·) (h3 h)
      · exact (congrArg (k * ·) (h4 h)).trans (mul_neg _ _)
    · obtain ⟨h1, h2, h3, h4⟩ := hv
      obtain ⟨k1, k2, k3, k4⟩ := hw
      refine ⟨add_pos h1 k1, (abs_add_le _ _).trans (add_le_add h2 k2), fun h ↦ congrArg₂ (· + ·) (h3 h) (k3 h), fun h ↦ ?_⟩
      exact (congrArg₂ (· + ·) (h4 h) (k4 h)).trans (neg_add _ _).symm
  full_or_regular z := .inr ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fun v hv ↦ hv.1⟩
  isClosed := by
    have h1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ) := Causal.continuous_snd_tangent
    have h2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.1 : ℝ × ℝ) := FiberBundle.continuous_proj (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type)
    have e : ({p | 0 < (p.2 : ℝ × ℝ).1 ∧ |(p.2 : ℝ × ℝ).2| ≤ (p.2 : ℝ × ℝ).1 ∧ (0 < p.1.2 → (p.2 : ℝ × ℝ).2 = (p.2 : ℝ × ℝ).1) ∧ (p.1.2 < 0 → (p.2 : ℝ × ℝ).2 = -(p.2 : ℝ × ℝ).1)} ∪ Causal.zeroVec (ℝ × ℝ) (ℝ × ℝ) :
        Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) = {p | |(p.2 : ℝ × ℝ).2| ≤ (p.2 : ℝ × ℝ).1} ∩ ({p | p.1.2 ≤ 0} ∪ {p | (p.2 : ℝ × ℝ).2 = (p.2 : ℝ × ℝ).1}) ∩ ({p | 0 ≤ p.1.2} ∪ {p | (p.2 : ℝ × ℝ).2 = -(p.2 : ℝ × ℝ).1}) := by
      ext p
      constructor
      · rintro (⟨h3, h4, h5, h6⟩ | h3)
        · exact ⟨⟨h4, (le_or_gt p.1.2 0).imp id h5⟩, (le_or_gt 0 p.1.2).imp id h6⟩
        · have h3 : (p.2 : ℝ × ℝ) = 0 := h3
          refine ⟨⟨?_, .inr ?_⟩, .inr ?_⟩ <;> rw [mem_setOf_eq, h3]
          · exact abs_zero.le
          · rfl
          · exact neg_zero.symm
      · rintro ⟨⟨h3, h4⟩, h5⟩
        have h3 : |(p.2 : ℝ × ℝ).2| ≤ (p.2 : ℝ × ℝ).1 := h3
        rcases ((abs_nonneg _).trans h3).eq_or_lt with h6 | h6
        · right
          rw [← h6] at h3
          exact Prod.ext h6.symm (abs_nonpos_iff.1 h3)
        · exact .inl ⟨h6, h3, fun h7 ↦ h4.resolve_left (not_le.2 h7), fun h7 ↦ h5.resolve_left (not_le.2 h7)⟩
    rw [e]
    have c1 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ).1 := continuous_fst.comp h1
    have c2 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.2 : ℝ × ℝ).2 := continuous_snd.comp h1
    have c3 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ (p.1 : ℝ × ℝ).2 := continuous_snd.comp h2
    exact ((isClosed_le c2.abs c1).inter ((isClosed_le c3 continuous_const).union (isClosed_eq c2 c1))).inter ((isClosed_le continuous_const c3).union (isClosed_eq c2 c1.neg))

theorem forkField_nonempty (z : ℝ × ℝ) : (Causal.coneAt forkField.carrier z).Nonempty := by
  rcases lt_trichotomy z.2 0 with h | h | h
  · exact ⟨((1, -1) : ℝ × ℝ), one_pos, by simp, fun h' ↦ absurd h' h.not_gt, fun _ ↦ rfl⟩
  · exact ⟨((1, 0) : ℝ × ℝ), one_pos, by simp, fun h' ↦ absurd h' h.not_gt, fun h' ↦ absurd h' h.not_lt⟩
  · exact ⟨((1, 1) : ℝ × ℝ), one_pos, by simp, fun _ ↦ rfl, fun h' ↦ absurd h' h.not_gt⟩

theorem forkField_subset : forkField.carrier ⊆ (Causal.slopePair ℝ 2 2 two_pos le_rfl).timelike.carrier := fun p hp ↦ by
  change |(p.2 : ℝ × ℝ).2| < 2 * (p.2 : ℝ × ℝ).1
  linarith [hp.1, hp.2.1]

theorem forkField_isHyperbolic : forkField.IsHyperbolic := by
  refine Causal.ClosedConeField.IsHyperbolic.of_enlargement forkField_subset ?_
  have h1 := congrArg Causal.ConePair.causal (Causal.slopePair_self_eq_ofOpen (F := ℝ) two_pos)
  exact (show (Causal.slopePair ℝ 2 2 two_pos le_rfl).causal = Causal.ClosedConeField.hull _ from h1) ▸ Causal.slopePair_isHyperbolic two_pos

/-- **The forked field splits**, with lines in the cones `|w| < 2 dt`. -/
theorem fork_splitting : ∃ (R : RegularLevel (ℝ × ℝ) (ℝ × ℝ) ℝ ∞) (ψ : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ (ℝ × R.Carrier)),
    IsConeSplitting (.ofClosed forkField) (Causal.slopePair ℝ 2 2 two_pos le_rfl).timelike R ψ :=
  (Causal.ConePair.ofClosed forkField).exists_smooth_splitting forkField_nonempty forkField_isHyperbolic _ forkField_subset (by rw [finrank_prod, finrank_self])

/-- **No continuous vector field has its values in the forked field.** -/
theorem fork_no_field {V : ℝ × ℝ → ℝ × ℝ} (hV : Continuous V) : ¬ ∀ z, (⟨z, V z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ forkField.carrier := fun h ↦ by
  have hc : Continuous fun x : ℝ ↦ V (0, x) := hV.comp (by fun_prop)
  have h1 : (V (0, 0)).2 = (V (0, 0)).1 := by
    have h2 : Tendsto (fun x : ℝ ↦ (V (0, x)).2 - (V (0, x)).1) (𝓝[>] 0) (𝓝 ((V (0, 0)).2 - (V (0, 0)).1)) := ((hc.snd.sub hc.fst).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun x : ℝ ↦ (V (0, x)).2 - (V (0, x)).1) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (sub_eq_zero.2 ((h (0, x)).2.2.1 hx)).symm)
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 h3)
  have h2 : (V (0, 0)).2 = -(V (0, 0)).1 := by
    have h2 : Tendsto (fun x : ℝ ↦ (V (0, x)).2 + (V (0, x)).1) (𝓝[<] 0) (𝓝 ((V (0, 0)).2 + (V (0, 0)).1)) := ((hc.snd.add hc.fst).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun x : ℝ ↦ (V (0, x)).2 + (V (0, x)).1) (𝓝[<] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; rw [show (V (0, x)).2 = -(V (0, x)).1 from (h (0, x)).2.2.2 hx, neg_add_cancel])
    exact eq_neg_of_add_eq_zero_left (tendsto_nhds_unique h2 h3)
  have h3 : 0 < (V (0, 0)).1 := (h (0, 0)).1
  linarith

/-- **The forked field has no splitting along causal lines**: for every smooth manifold `N` and every diffeomorphism `ψ` of the plane onto `ℝ × N`, some line `t ↦ ψ⁻¹(t, n)` has at some time a velocity that is not in the field. -/
theorem fork_no_causal_splitting {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    (ψ : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, K)⟯ (ℝ × N)) : ∃ n t, Causal.vel (ℝ × ℝ) (fun s ↦ ψ.symm (s, n)) t ∉ forkField.carrier := by
  by_contra hcon
  have hcon : ∀ n t, Causal.vel (ℝ × ℝ) (fun s ↦ ψ.symm (s, n)) t ∈ forkField.carrier := fun n t ↦ by_contra fun h ↦ hcon ⟨n, t, h⟩
  -- the field of the velocities of the lines is continuous
  let F : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun z ↦ ψ.symm ((ψ z.1).1 + z.2, (ψ z.1).2)
  have hF : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.1 (by
    have e1 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : (ℝ × ℝ) × ℝ ↦ z.1 := contDiff_fst.contMDiff
    have e2 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ) ∞ fun z : (ℝ × ℝ) × ℝ ↦ z.2 := contDiff_snd.contMDiff
    have e3 := ψ.contMDiff.comp e1
    exact ψ.symm.contMDiff.comp (((_root_.contMDiff_fst.comp e3).add e2).prodMk (_root_.contMDiff_snd.comp e3)))
  refine fork_no_field (V := fun z ↦ fderiv ℝ F (z, 0) (0, 1)) ?_ fun z ↦ ?_
  · exact ((hF.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun z : ℝ × ℝ ↦ (z, (0 : ℝ)))).clm_apply continuous_const
  · have h1 := hcon (ψ z).2 (ψ z).1
    have h2 : HasDerivAt (fun s ↦ ψ.symm (s, (ψ z).2)) (fderiv ℝ F (z, 0) (0, 1)) (ψ z).1 := by
      have k1 : HasDerivAt (fun s : ℝ ↦ ((z, s - (ψ z).1) : (ℝ × ℝ) × ℝ)) (0, 1) (ψ z).1 := (hasDerivAt_const _ z).prodMk ((hasDerivAt_id _).sub_const _)
      have k2 : HasFDerivAt F (fderiv ℝ F (z, 0)) (z, (ψ z).1 - (ψ z).1) := by rw [sub_self]; exact (hF.differentiable (by simp) _).hasFDerivAt
      refine (k2.comp_hasDerivAt (ψ z).1 k1).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      change _ = ψ.symm ((ψ z).1 + (s - (ψ z).1), (ψ z).2)
      rw [add_sub_cancel]
    rw [Causal.vel_eq_of_hasDerivAt h2] at h1
    have h3 : ψ.symm ((ψ z).1, (ψ z).2) = z := ψ.symm_apply_apply z
    rw [h3] at h1
    exact h1

end Lorentz
