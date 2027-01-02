import GX.BBS.InteractionMaximalInstance
import GX.BBS.ConeSlice
import GX.BBS.BigBangFuture

/-!
# A time function near a collision, for every surface of directions

Research target `T-gx-surgery-any-collision` (`roadmap/roadmap.toml`), first file of four, for `thm:surgery` and `thm:freedom` of `lectures/particles/13-anti-de-sitter.tex`. No ledger label is claimed. 0 `sorry`.

`Σ` is a surface of directions, `e(Σ)` its suspension at `κ = −1`, `o` the vertex, `𝒫_θ` the model of a particle of angle `θ` with its static time `t` and the distance `σ` to its line.

## Main declarations (namespace `GX.SurgeryAnyCollision`)

* `IsModel B ω β J V`, **the time function**: `V : e(Σ) → ℝ^{1,2}` is continuous and homogeneous, of square the square `Q` of the developed value; `J` reads `e(Σ)`, less a part of the open cones, in `𝒫_θ`, where the static time and the distance are `tm V` and
  `rd V`; and **`tm V` increases along every causal curve of `e(Σ)`**, through the vertex, the singular lines and the parts which are not read (`strict`). `β` says in which cones, future or past, something is not read.
* `exists_model`: there is one for every compact `Σ` with time-like singular points, as soon as `e(Σ)` has a reading off a part of the two cones (`IsReading`).
* `exists_height`, `IsHeight`: the height of `V` on `Σ`.
* `locStep_coneTime`: the proper time from the vertex increases along the causal curves in the future cone, and decreases in the past cone, singular lines included. `locStep_of_line`: a function which increases off the lines increases across them.
* At the vertex: `IsModel.isCompact_tube`, the closed tubes are compact; `IsModel.fut_stay`, the closed future cone is not left; `IsModel.past_stay`, the closed past cone is not entered; `IsModel.kle_of_vertex`, the clause of record at the vertex holds for every causal curve.

## The proof

In the future cone the proper time `s` from `o` is a function of the developed vector, for every `Σ`; near the light cone the static time `t` of `𝒫_θ` is defined, and `tan t = tan s · cosh r`, `r` the distance to the axis in the future disc. Let `K` be a compact part of this disc, outside
which `Σ` is read in the sphere of directions of `𝒫_θ`. For a constant `λ > cosh r` on the boundary of a neighbourhood `P` of `K`, the function with `tan = λ tan s` over `P` and the maximum of the two outside is continuous, and it increases, since both increase. Near the light cone it is `t`.
In the past cone it is a minimum. The double of a triangle has a fold, which gives such a function at once (`GX.CollisionGlue.IsFoldModel`); this one needs no fold.

*The proper time increases.* Two time-like vectors `v ≤ w`: turn `w` on the axis; there the static time is the proper time, and it is at least the proper time elsewhere (`minkQ_lt_of_kle`).

## Hypothesis checklist

| the target | here |
|---|---|
| « any scattering `Σ` » | ✓ compact, singular points time-like (`singPiece`), any number of them, any angles; here `Σ` is not asked to be a sphere |
| the static time near the light cone | `IsReading`: proved for the scatterings in `SurgeryAnyReading.lean` |

## SCOPE (disclosed)

* **(a)** `tm V` is continuous, not smooth, and it is a tool: no level of it is used as a surface.
* **(b)** Everything is for `|t| < π/2`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. `locStep_of_line`, `isCompact_tube`, `exists_tube_subset`, `fut_stay`, `past_stay` and `kle_of_vertex` follow the proofs of `GX.CollisionGlue` and `GX.CollisionCauchy`, where `Σ` is the double of a triangle.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice GX.SliceFlat
open GX.SingularChartStructure GX.CylindricalRetract GX.CauchySmoothing GX.CollisionGlue GX.CollisionCauchy GX.ConeValue GX.InextensibleCurves
open GX.AnnulusNormalForm (leafSign leafSign_sq)

namespace GX.SurgeryAnyCollision

universe u v

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A function which increases off the lines increases across them -/

section Lines

variable {X : Type*} [TopologicalSpace X] {A : SingularKStructure (-1) X} {f g : X → ℝ} {γ : ℝ → X}

omit [TopologicalSpace X] in
theorem locStep_congr {O : Set X} {s ε : ℝ} (hε : 0 < ε) (hO : ∀ u ∈ parWin s ε, γ u ∈ O) (h : ∀ x ∈ O, f x = g x) (hg : LocStep g γ s) : LocStep f γ s := by
  obtain ⟨ε', hε', h1⟩ := hg
  refine ⟨min ε ε', lt_min hε hε', fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  have k : ∀ u ∈ parWin s (min ε ε'), u ∈ parWin s ε ∧ u ∈ parWin s ε' := fun u hu => by
    have a1 := min_le_left ε ε'
    have a2 := min_le_right ε ε'
    exact ⟨⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩, ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩⟩
  rcases h1 s₁ (k _ h₁).2 s₂ (k _ h₂).2 h12 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (by rw [h _ (hO _ (k _ h₁).1), h _ (hO _ (k _ h₂).1)]; exact h2)

omit [TopologicalSpace X] in
/-- The maximum of two functions which increase, increases. -/
theorem locStep_max {s : ℝ} (hf : LocStep f γ s) (hg : LocStep g γ s) : LocStep (fun x => max (f x) (g x)) γ s := by
  obtain ⟨ε, hε, h1⟩ := hf
  obtain ⟨ε', hε', h2⟩ := hg
  refine ⟨min ε ε', lt_min hε hε', fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  have k : ∀ u ∈ parWin s (min ε ε'), u ∈ parWin s ε ∧ u ∈ parWin s ε' := fun u hu => by
    have a1 := min_le_left ε ε'
    have a2 := min_le_right ε ε'
    exact ⟨⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩, ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩⟩
  rcases h1 s₁ (k _ h₁).1 s₂ (k _ h₂).1 h12 with h3 | h3
  · exact Or.inl h3
  rcases h2 s₁ (k _ h₁).2 s₂ (k _ h₂).2 h12 with h4 | h4
  · exact Or.inl h4
  · exact Or.inr (max_lt_max h3 h4)

omit [TopologicalSpace X] in
theorem locStep_min {s : ℝ} (hf : LocStep f γ s) (hg : LocStep g γ s) : LocStep (fun x => min (f x) (g x)) γ s := by
  obtain ⟨ε, hε, h1⟩ := hf
  obtain ⟨ε', hε', h2⟩ := hg
  refine ⟨min ε ε', lt_min hε hε', fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  have k : ∀ u ∈ parWin s (min ε ε'), u ∈ parWin s ε ∧ u ∈ parWin s ε' := fun u hu => by
    have a1 := min_le_left ε ε'
    have a2 := min_le_right ε ε'
    exact ⟨⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩, ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩⟩
  rcases h1 s₁ (k _ h₁).1 s₂ (k _ h₂).1 h12 with h3 | h3
  · exact Or.inl h3
  rcases h2 s₁ (k _ h₁).2 s₂ (k _ h₂).2 h12 with h4 | h4
  · exact Or.inl h4
  · exact Or.inr (min_lt_min h3 h4)

/-- **Across a line.** `f` is continuous on an open set `O`, it increases along the causal curves at their regular points in `O`, and it separates the points of the line in `O`: then it
increases at a point of a time-like line. In a chart into the model of a particle, the vertical curves beside the line give the order on the line. -/
theorem locStep_of_line [T2Space X] {O : Set X} (hOo : IsOpen O) (hf : ContinuousOn f O) (hγ : A.IsCurve (KLe (-1)) γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsO : γ s ∈ O)
    {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData} (hv : A.IsSingLinePointVia (γ s) Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0)
    (hreg : ∀ γ' : ℝ → X, A.IsCurve (KLe (-1)) γ' → ∀ s' ∈ Icc (0 : ℝ) 1, γ' s' ∈ O → γ' s' ∉ A.sing → LocStep f γ' s')
    (hinj : ∀ x ∈ O, x ∈ A.sing → ∀ y ∈ O, y ∈ A.sing → f x = f y → x = y) : LocStep f γ s := by
  haveI : Fact (0 < Γ.coneAngle) := ⟨GammaLinkCircle.coneAngle_pos_of_timelike hQ⟩
  obtain ⟨χ, c1, c2, c3, c4⟩ := ParticleChart.exists_isIso_particle hv hQ rfl (hOo.mem_nhds hsO) 0
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 (χ.open_target.mem_nhds (c3 ▸ χ.map_source c1))
  have hbox : ∀ (t : ℝ) (y : SphHemiCone Γ.coneAngle), |t| < d → rad y < d → (t, y) ∈ χ.target := fun t y h1 h2 => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_apex]; exact max_lt h1 h2)
  have hWo : IsOpen (χ.source ∩ χ ⁻¹' {w | |w.1| < d ∧ rad w.2 < d}) := χ.isOpen_inter_preimage
    ((isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const))
  obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ.1 hs (hWo.mem_nhds ⟨c1, by
    rw [mem_preimage, c3]; exact ⟨by rw [abs_zero]; exact hd, by rw [rad_eq_zero.2 rfl]; exact hd⟩⟩)
  refine ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  have hsub : Icc s₁ s₂ ⊆ parWin s ε := parWin_ordConnected h₁ h₂
  have hu01 : ∀ u ∈ Icc s₁ s₂, u ∈ Icc (0 : ℝ) 1 := fun u hu => (hsub hu).2
  have hcs : ContinuousOn γ (Icc s₁ s₂) := hγ.1.mono (Icc_subset_Icc h₁.2.1 h₂.2.2)
  refine step_of_exception A.isClosed_sing hcs (hf.comp hcs fun u hu => c2 (hw u (hsub hu)).1) h12 (fun u hu v hv huv hav => ?_) fun u hu v hv huv hZu hZv => ?_
  · refine step_of_loc (hu01 u hu).1 huv (hu01 v hv).2 fun w hw' => ?_
    have hwI : w ∈ Icc s₁ s₂ := ⟨hu.1.trans hw'.1, hw'.2.trans hv.2⟩
    exact hreg γ hγ w (hu01 w hwI) (c2 (hw w (hsub hwI)).1) (hav w hw')
  · rcases huv.eq_or_lt with e | huv'
    · rw [e]; exact Or.inl rfl
    have hχ : ∀ w ∈ Icc u v, γ w ∈ χ.source := fun w hw' => (hw w (hsub ⟨hu.1.trans hw'.1, hw'.2.trans hv.2⟩)).1
    have k1 := dist_le_of_isCurve_sub c4 hγ (hu01 u hu).1 huv' (hu01 v hv).2 hχ
    obtain ⟨m1, m2, -⟩ := hw u (hsub hu)
    obtain ⟨m3, m4, -⟩ := hw v (hsub hv)
    have a1 : (χ (γ u)).2 = apex := ((c4.1 _ m1).2 hZu).2
    have a2 : (χ (γ v)).2 = apex := ((c4.1 _ m3).2 hZv).2
    set t₁ := (χ (γ u)).1 with ht₁
    set t₂ := (χ (γ v)).1 with ht₂
    have e1 : χ (γ u) = (t₁, apex) := Prod.ext rfl a1
    have e2 : χ (γ v) = (t₂, apex) := Prod.ext rfl a2
    have hle : t₁ ≤ t₂ := by linarith [dist_nonneg.trans k1]
    by_cases hne : γ u = γ v
    · exact Or.inl hne
    right
    have hlt : t₁ < t₂ := lt_of_le_of_ne hle fun h1 => hne (χ.injOn m1 m3 (by rw [e1, e2, h1]))
    have hmono : f (γ u) ≤ f (γ v) := by
      have hF : ∀ t, |t| < d → Tendsto (fun y : SphHemiCone Γ.coneAngle => f (χ.symm (t, y))) (𝓝[≠] apex) (𝓝 (f (χ.symm (t, apex)))) := fun t ht => by
        have hm := hbox t apex ht (by rw [rad_eq_zero.2 rfl]; exact hd)
        have h1 : ContinuousAt (fun y : SphHemiCone Γ.coneAngle => χ.symm (t, y)) apex :=
          (χ.continuousAt_symm hm).comp (f := fun y : SphHemiCone Γ.coneAngle => (t, y)) (Continuous.prodMk_right t).continuousAt
        have h2 : ContinuousAt f (χ.symm (t, apex)) := hf.continuousAt (hOo.mem_nhds (c2 (χ.map_target hm)))
        exact (ContinuousAt.comp (f := fun y : SphHemiCone Γ.coneAngle => χ.symm (t, y)) h2 h1).tendsto.mono_left nhdsWithin_le_nhds
      haveI := neBot_nhdsNE_apex (θ := Γ.coneAngle)
      have h3 : χ.symm (t₁, apex) = γ u := by rw [← e1, χ.left_inv m1]
      have h4 : χ.symm (t₂, apex) = γ v := by rw [← e2, χ.left_inv m3]
      rw [← h3, ← h4]
      refine le_of_tendsto_of_tendsto (hF t₁ m2) (hF t₂ m4) ?_
      have hrad : ∀ᶠ y : SphHemiCone Γ.coneAngle in 𝓝[≠] apex, rad y < d :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_rad continuous_const).mem_nhds (by show rad apex < d; rw [rad_eq_zero.2 rfl]; exact hd))
      filter_upwards [hrad, self_mem_nhdsWithin] with y hy hya
      have hseg : ∀ x ∈ Icc (0 : ℝ) 1, (t₁ + (t₂ - t₁) * x, y) ∈ χ.target := fun x hx => by
        refine hbox _ _ ?_ hy
        have l1 := abs_lt.1 m2
        have l2 := abs_lt.1 m4
        have l3 := mul_nonneg (sub_nonneg.2 hle) hx.1
        have l4 := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hle)
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      have hc := (ParticleChart.isCurve_particleGraph (θ := Γ.coneAngle) (c := 0) (g := fun _ => y) zero_le_one hlt fun τ _ τ' _ => by simp).1
      have hc' := c4.symm.isCurve (isKInvariant_kle _) hc hseg
      have hstep := step_of_loc (f := f) (a := 0) (b := 1) le_rfl zero_le_one le_rfl fun x hx =>
        hreg _ hc' x hx (c2 (χ.map_target (hseg x hx))) fun h1 => hya ?_
      · have := hstep.le
        simpa only [Function.comp_apply, mul_zero, add_zero, mul_one, add_sub_cancel] using this
      · have h2 := (c4.1 _ (χ.map_target (hseg x hx))).2 h1
        rw [χ.right_inv (hseg x hx)] at h2
        exact h2.2
    exact lt_of_le_of_ne hmono fun heq => hne (hinj _ (c2 m1) hZu _ (c2 m3) hZv heq)

end Lines

/-! ## 2. Vectors: the static time, and the proper time from the vertex -/

section Vectors

theorem adsRad_cos_tm (v : 𝕄) : adsRad (adsConeLift 1 v).space * Real.cos (tm v) = kStrX (-1 * Causal.Flat.minkQ v) := by
  have hcov := adsCoverMap_adsConeLift (η := 1) (Or.inl rfl) v
  rw [one_smul] at hcov
  exact congrArg (fun q : KAmb 2 => q.1) hcov

theorem adsRad_sin_tm (v : 𝕄) : adsRad (adsConeLift 1 v).space * Real.sin (tm v) = kStrM (-1 * Causal.Flat.minkQ v) * v.1 := by
  have hcov := adsCoverMap_adsConeLift (η := 1) (Or.inl rfl) v
  rw [one_smul] at hcov
  exact congrArg (fun q : KAmb 2 => q.2.1) hcov

theorem abs_tm_lt_pi (v : 𝕄) : |tm v| < Real.pi := by
  have := (adsConeLift_mem (η := 1) (Or.inl rfl) v).1
  rwa [Real.arccos_one, sub_zero] at this

/-- The vectors of static time less than `π/2`. -/
theorem abs_tm_lt_iff (v : 𝕄) : |tm v| < Real.pi / 2 ↔ 0 < kStrX (-1 * Causal.Flat.minkQ v) := by
  have hr := adsRad_pos (adsConeLift 1 v).space
  rw [← adsRad_cos_tm, mul_pos_iff_of_pos_left hr]
  constructor
  · intro h; exact Real.cos_pos_of_mem_Ioo (abs_lt.1 h)
  · intro h
    by_contra hn
    rw [← Real.cos_abs] at h
    exact absurd h (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hn) (by linarith [abs_tm_lt_pi v, Real.pi_pos])))

theorem tm_pos_iff (v : 𝕄) : 0 < tm v ↔ 0 < v.1 := (AnnulusCollar.angle_sign v).1

theorem tm_neg_iff (v : 𝕄) : tm v < 0 ↔ v.1 < 0 := (AnnulusCollar.angle_sign v).2

/-- Time-like is « nearer to the axis than the light cone ». -/
theorem rd_lt_abs_tm_iff (v : 𝕄) : rd v < |tm v| ↔ Causal.Flat.minkQ v < 0 := by
  rw [← not_le, ← not_le, not_iff_not]; exact abs_angle_le_iff v

/-- For the same square, the static time is an increasing function of the time coordinate. -/
theorem tm_le_of_fst_le {v w : 𝕄} (hQ : Causal.Flat.minkQ v = Causal.Flat.minkQ w) (hv : |tm v| < Real.pi / 2) (h : v.1 ≤ w.1) : tm v ≤ tm w := by
  have hw : |tm w| < Real.pi / 2 := by rw [abs_tm_lt_iff] at hv ⊢; rwa [← hQ]
  have ht : ∀ u : 𝕄, |tm u| < Real.pi / 2 → Real.tan (tm u) = kStrM (-1 * Causal.Flat.minkQ u) * u.1 / kStrX (-1 * Causal.Flat.minkQ u) := fun u _ => by
    have hr := adsRad_pos (adsConeLift 1 u).space
    rw [← adsRad_cos_tm, ← adsRad_sin_tm, mul_div_mul_left _ _ hr.ne', Real.tan_eq_sin_div_cos]
  by_contra hn
  have h1 := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (abs_lt.1 hw).1 (abs_lt.1 hv).2 (not_le.1 hn)
  rw [ht v hv, ht w hw, hQ] at h1
  exact absurd h1 (not_lt.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (kStrM_pos _).le) ((abs_tm_lt_iff w).1 hw).le))

/-- On the ray over a future time-like vector the static time increases with the radius. -/
theorem tm_ray_future {u : 𝕄} (hu : Causal.Flat.IsFutureTimelike u) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h1 : |tm (a • u)| < Real.pi / 2) (h2 : |tm (b • u)| < Real.pi / 2) : tm (a • u) < tm (b • u) := by
  have hb : 0 < b := ha.trans_lt hab
  have hc : HypCone true u := hu
  have h3 := GammaLinkCircle.DevData.klt_radial hc hb (s₁ := a / b) (s₂ := 1) ⟨div_nonneg ha hb.le, (div_le_one hb).2 hab.le⟩ ⟨zero_le_one, le_rfl⟩ ((div_lt_one hb).2 hab)
  have e1 : GammaLinkCircle.DevData.radPar true b (a / b) = a := by simp only [GammaLinkCircle.DevData.radPar, if_true]; field_simp
  have e2 : GammaLinkCircle.DevData.radPar true b 1 = b := by simp [GammaLinkCircle.DevData.radPar]
  rw [e1, e2] at h3
  refine (tm_lt_of_kle h3.kle h1 h2).resolve_left fun h => ?_
  have h4 : u ≠ 0 := fun h5 => by have := hu.1; rw [h5] at this; simp at this
  exact hab.ne (smul_left_injective ℝ h4 h)

/-- A future time-like vector is, up to `SO₀(1,2)`, on the axis. -/
theorem exists_lorentz_axis {v : 𝕄} (hv : Causal.Flat.IsFutureTimelike v) : ∃ g : Causal.Flat.lorentz 2, ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v).2 = 0 ∧ 0 < ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v).1 := by
  have h0 : v ≠ 0 := fun h => by have := hv.1; rw [h] at this; simp at this
  have hp : rayNormalize (HS.pole 2) v ∈ HS.piece 2 .hypPlus := (GX.rayNormalize_mem_hypPiece_iff (HS.pole 2) h0 true).2 hv
  obtain ⟨⟨A, κ, hκ, hp'⟩⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece (b := true) hp)
  rw [coe_rayNormalize _ h0] at hp'
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
  have e : v = (‖v‖ * κ) • ((A : 𝕄 ≃ₗ[ℝ] 𝕄) (Causal.Flat.timeUnit 2)) := by
    rw [mul_smul, ← hp', smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have e2 : ((A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v = (‖v‖ * κ) • (Causal.Flat.timeUnit 2) := by
    conv_lhs => rw [e]
    rw [map_smul]; congr 1
    exact LinearEquiv.symm_apply_apply (A : 𝕄 ≃ₗ[ℝ] 𝕄) _
  refine ⟨A⁻¹, ?_, ?_⟩
  · rw [e2]; simp [Causal.Flat.timeUnit]
  · exact (Causal.Flat.lorentz.isFutureTimelike_apply (A⁻¹ : Causal.Flat.lorentz 2).2 hv).1

/-- **The square increases in absolute value** along the causal relation, in the future cone of `p₀`. -/
theorem minkQ_lt_of_kle {v w : 𝕄} (hv : Causal.Flat.IsFutureTimelike v) (hw : Causal.Flat.IsFutureTimelike w) (h : KLe (-1) (kStraight (-1) v) (kStraight (-1) w))
    (hv' : |tm v| < Real.pi / 2) (hw' : |tm w| < Real.pi / 2) : v = w ∨ Causal.Flat.minkQ w < Causal.Flat.minkQ v := by
  obtain ⟨g, hg, hg1⟩ := exists_lorentz_axis hw
  set v' := (g : 𝕄 ≃ₗ[ℝ] 𝕄) v with hv1
  set w' := (g : 𝕄 ≃ₗ[ℝ] 𝕄) w with hw1
  have qv : Causal.Flat.minkQ v' = Causal.Flat.minkQ v := g.2.1 _
  have qw : Causal.Flat.minkQ w' = Causal.Flat.minkQ w := g.2.1 _
  have h1 : KLe (-1) (kStraight (-1) v') (kStraight (-1) w') := by
    rw [hv1, hw1, kStraight_lorentz (-1) g.2, kStraight_lorentz (-1) g.2]
    exact (isKInvariant_kle (-1) (kLinGroup (-1) 2 g) _ _ (kE_subset _ (kStraight_mem_kE _ _))).2 h
  have kv : |tm v'| < Real.pi / 2 := by rw [abs_tm_lt_iff] at hv' ⊢; rwa [qv]
  have kw : |tm w'| < Real.pi / 2 := by rw [abs_tm_lt_iff] at hw' ⊢; rwa [qw]
  rcases tm_lt_of_kle h1 kv kw with h2 | h2
  · exact Or.inl ((g : 𝕄 ≃ₗ[ℝ] 𝕄).injective h2)
  right
  have pv : 0 < tm v' := (tm_pos_iff _).2 (Causal.Flat.lorentz.isFutureTimelike_apply g.2 hv).1
  have h3 : Real.cos (tm w') < Real.cos (tm v') := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two pv.le (abs_lt.1 kw).2.le h2
  have h4 := adsRad_cos_tm v'
  have h5 := adsRad_cos_tm w'
  have hsp : (adsConeLift 1 w').space = 0 := by rw [adsConeLift_space, hg, smul_zero]
  have hr0 : adsRad (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by simp [adsRad]
  have hrv : 1 ≤ adsRad (adsConeLift 1 v').space := by
    rw [adsRad, Real.one_le_sqrt]; linarith [sq_nonneg ‖(adsConeLift 1 v').space‖]
  rw [hsp, hr0, one_mul] at h5
  have hc : 0 < Real.cos (tm v') := Real.cos_pos_of_mem_Ioo (abs_lt.1 kv)
  have h6 : kStrX (-1 * Causal.Flat.minkQ w') < kStrX (-1 * Causal.Flat.minkQ v') := by
    rw [← h4, ← h5]; nlinarith
  have h7 := kStrX_strictAnti.lt_iff_gt.1 h6
  rw [qv, qw] at h7; linarith

theorem hypCone_lt_of_kle {b : Bool} {v w : 𝕄} (hv : HypCone b v) (hw : HypCone b w) (h : KLe (-1) (kStraight (-1) v) (kStraight (-1) w))
    (hv' : |tm v| < Real.pi / 2) (hw' : |tm w| < Real.pi / 2) :
    v = w ∨ (if b then Causal.Flat.minkQ w < Causal.Flat.minkQ v else Causal.Flat.minkQ v < Causal.Flat.minkQ w) := by
  cases b
  · have hv0 : Causal.Flat.IsFutureTimelike (-v) := hv
    have hw0 : Causal.Flat.IsFutureTimelike (-w) := hw
    obtain ⟨g, hg, hg1⟩ := exists_lorentz_axis hv0
    rw [map_neg] at hg hg1
    set v' := (g : 𝕄 ≃ₗ[ℝ] 𝕄) v with hv1
    set w' := (g : 𝕄 ≃ₗ[ℝ] 𝕄) w with hw1
    have hg : v'.2 = 0 := neg_eq_zero.1 hg
    have qv : Causal.Flat.minkQ v' = Causal.Flat.minkQ v := g.2.1 _
    have qw : Causal.Flat.minkQ w' = Causal.Flat.minkQ w := g.2.1 _
    have h1 : KLe (-1) (kStraight (-1) v') (kStraight (-1) w') := by
      rw [hv1, hw1, kStraight_lorentz (-1) g.2, kStraight_lorentz (-1) g.2]
      exact (isKInvariant_kle (-1) (kLinGroup (-1) 2 g) _ _ (kE_subset _ (kStraight_mem_kE _ _))).2 h
    have kv : |tm v'| < Real.pi / 2 := by rw [abs_tm_lt_iff] at hv' ⊢; rwa [qv]
    have kw : |tm w'| < Real.pi / 2 := by rw [abs_tm_lt_iff] at hw' ⊢; rwa [qw]
    rcases tm_lt_of_kle h1 kv kw with h2 | h2
    · exact Or.inl ((g : 𝕄 ≃ₗ[ℝ] 𝕄).injective h2)
    right
    have pw : tm w' < 0 := (tm_neg_iff _).2 (by
      have := (Causal.Flat.lorentz.isFutureTimelike_apply g.2 hw0).1
      rw [map_neg] at this
      have : 0 < -(w'.1) := this
      linarith)
    have h3 : Real.cos (tm v') < Real.cos (tm w') := by
      rw [← Real.cos_neg, ← Real.cos_neg (tm w')]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by linarith) (by linarith [(abs_lt.1 kv).1]) (by linarith)
    have h4 := adsRad_cos_tm w'
    have h5 := adsRad_cos_tm v'
    have hsp : (adsConeLift 1 v').space = 0 := by rw [adsConeLift_space, hg, smul_zero]
    have hr0 : adsRad (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by simp [adsRad]
    have hrv : 1 ≤ adsRad (adsConeLift 1 w').space := by
      rw [adsRad, Real.one_le_sqrt]; linarith [sq_nonneg ‖(adsConeLift 1 w').space‖]
    rw [hsp, hr0, one_mul] at h5
    have hc : 0 < Real.cos (tm w') := Real.cos_pos_of_mem_Ioo (abs_lt.1 kw)
    have h6 : kStrX (-1 * Causal.Flat.minkQ v') < kStrX (-1 * Causal.Flat.minkQ w') := by
      rw [← h4, ← h5]; nlinarith
    have h7 := kStrX_strictAnti.lt_iff_gt.1 h6
    rw [qv, qw] at h7
    show Causal.Flat.minkQ v < Causal.Flat.minkQ w
    linarith
  · exact minkQ_lt_of_kle hv hw h hv' hw'

end Vectors

/-! ## 3. The proper time from the vertex, in the two open cones -/

section Cone

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {b : Bool} {lam : ℝ}

/-- A time-like vector of square `-1`, of time coordinate `± lam`. -/
def coneVec (b : Bool) (lam : ℝ) : 𝕄 := (leafSign b * lam, EuclideanSpace.single 0 (√(lam ^ 2 - 1)))

theorem minkQ_coneVec (b : Bool) (hl : 1 ≤ lam) : Causal.Flat.minkQ (coneVec b lam) = -1 := by
  have h1 : 0 ≤ lam ^ 2 - 1 := by nlinarith
  have h2 : ‖(coneVec b lam).2‖ = √(lam ^ 2 - 1) := by
    show ‖EuclideanSpace.single _ _‖ = _
    rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  show -(leafSign b * lam) ^ 2 + ‖(coneVec b lam).2‖ ^ 2 = -1
  rw [h2, Real.sq_sqrt h1, mul_pow, leafSign_sq]; ring

theorem hypCone_coneVec (b : Bool) (hl : 1 ≤ lam) : HypCone b (coneVec b lam) := by
  have h := minkQ_coneVec b hl
  cases b
  · refine ⟨?_, by rw [Causal.Flat.minkQ_neg, h]; norm_num⟩
    show 0 < -((-1 : ℝ) * lam); linarith
  · refine ⟨?_, by rw [h]; norm_num⟩
    show 0 < (1 : ℝ) * lam; linarith

/-- The static time of the point at proper time `√(-Q)`, in the direction of `coneVec`. -/
def coneTime (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (b : Bool) (lam : ℝ) (z : Susp S) : ℝ := tm (√(-B.valQ ω z) • coneVec b lam)

theorem minkQ_smul_coneVec (b : Bool) (hl : 1 ≤ lam) {q : ℝ} (hq : q ≤ 0) : Causal.Flat.minkQ (√(-q) • coneVec b lam) = q := by
  rw [Causal.Flat.minkQ_smul, minkQ_coneVec b hl, Real.sq_sqrt (by linarith)]; ring

/-- It is an increasing function of the proper time in the future, a decreasing one in the past. -/
theorem coneTime_lt (hl : 1 ≤ lam) {q q' : ℝ} (hq : q ≤ 0) (hq' : q' ≤ 0) (h1 : 0 < kStrX (-1 * q)) (h2 : 0 < kStrX (-1 * q')) (h : if b then q' < q else q < q') :
    tm (√(-q) • coneVec b lam) < tm (√(-q') • coneVec b lam) := by
  have k1 : |tm (√(-q) • coneVec b lam)| < Real.pi / 2 := by rw [abs_tm_lt_iff, minkQ_smul_coneVec b hl hq]; exact h1
  have k2 : |tm (√(-q') • coneVec b lam)| < Real.pi / 2 := by rw [abs_tm_lt_iff, minkQ_smul_coneVec b hl hq']; exact h2
  cases b
  · simp only [Bool.false_eq_true, if_false] at h
    exact tm_ray (hypCone_coneVec false hl) (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt (by linarith) (by linarith)) k2 k1
  · simp only [if_true] at h
    exact tm_ray_future (hypCone_coneVec true hl) (Real.sqrt_nonneg _) (Real.sqrt_lt_sqrt (by linarith) (by linarith)) k1 k2

/-- The open part of the cone where the proper time is less than `π/2`. -/
def conePart (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (b : Bool) : Set (Susp S) := {z | z ∈ suspCone (B.toSingular.hypPart b) ∧ 0 < kStrX (-1 * B.valQ ω z)}

theorem isOpen_conePart (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) (b : Bool) : IsOpen (conePart B ω b) := by
  have ho := SurgeryKey.isOpen_suspCone (B.toSingular.isOpen_hypPart b)
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have hr : 0 < z.r := (LiftedSingularHSStructure.mem_suspCone_iff.1 hz.1).1
  have h1 : ContinuousAt (fun z => kStrX (-1 * B.valQ ω z)) z := continuous_kStrX.continuousAt.comp (continuousAt_const.mul (LiftedSingularHSStructure.continuousAt_valQ hB hω hr))
  filter_upwards [ho.mem_nhds hz.1, h1.eventually (lt_mem_nhds hz.2)] with y h2 h3 using ⟨h2, h3⟩

theorem continuousOn_coneTime (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) : ContinuousOn (coneTime B ω b lam) (conePart B ω b) := fun z hz => by
  have hr : 0 < z.r := (LiftedSingularHSStructure.mem_suspCone_iff.1 hz.1).1
  have h1 := LiftedSingularHSStructure.continuousAt_valQ hB hω hr
  exact (continuous_tm.continuousAt.comp ((Real.continuous_sqrt.continuousAt.comp h1.neg).smul continuousAt_const)).continuousWithinAt

theorem locStep_coneTime_reg (hω : B.IsRayDir ω) (hB : IsLiftedSingularHSSurface S B) (hl : 1 ≤ lam) {γ : ℝ → Susp S} (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : γ s ∈ conePart B ω b) (hr : γ s ∉ (B.kSuspStructure (-1)).sing) : LocStep (coneTime B ω b lam) γ s := by
  obtain ⟨e, he, ε, hε, hw⟩ := hγ.2.1 s hs hr
  obtain ⟨a, ha, rfl⟩ := he
  obtain ⟨ε', hε', hw'⟩ := exists_parWin_mapsTo hγ.1 hs ((isOpen_conePart hB hω b).mem_nhds hz)
  have k : ∀ u ∈ parWin s (min ε ε'), u ∈ parWin s ε ∧ u ∈ parWin s ε' := fun u hu => by
    have a1 := min_le_left ε ε'
    have a2 := min_le_right ε ε'
    exact ⟨⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩, ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩, hu.2⟩⟩
  refine ⟨min ε ε', lt_min hε hε', fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  rcases h12.eq_or_lt with h | h12
  · exact Or.inl (by rw [h])
  have hval : ∀ u ∈ parWin s (min ε ε'), HypCone b (a.radial (γ u)) ∧ B.valQ ω (γ u) = Causal.Flat.minkQ (a.radial (γ u)) ∧ B.valQ ω (γ u) < 0 ∧ |tm (a.radial (γ u))| < Real.pi / 2 := fun u hu => by
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_kConeChart_source_iff.1 ((hw u (k u hu).1).1)
    obtain ⟨h3, h4⟩ := hw' u (k u hu).2
    have h5 := LiftedSingularHSStructure.isRad_radial (ω := ω) ha h1 h2
    have h6 := LiftedSingularHSStructure.valQ_eq h5
    refine ⟨?_, h6, valQ_neg hω h3, by rw [abs_tm_lt_iff, ← h6]; exact h4⟩
    rw [LiftedSingularHSStructure.radial_eq, hypCone_smul (NNReal.coe_pos.2 h1)]
    exact (LiftedSingularHSStructure.IsDir.hypCone_iff hω (Or.inr ⟨a, ha, h2, rfl⟩) b).2 (LiftedSingularHSStructure.mem_suspCone_iff.1 h3).2
  obtain ⟨i1, i2, i3, i4⟩ := hval s₁ h₁
  obtain ⟨j1, j2, j3, j4⟩ := hval s₂ h₂
  have hk := (hw s₁ (k s₁ h₁).1).2 s₂ (k s₂ h₂).1 h12
  rw [LiftedChart.coe_kConeChart, LiftedChart.coe_kConeChart] at hk
  rcases hypCone_lt_of_kle i1 j1 hk i4 j4 with h | h
  · refine Or.inl ((a.kConeChart (-1)).injOn (hw s₁ (k s₁ h₁).1).1 (hw s₂ (k s₂ h₂).1).1 (Subtype.ext ?_))
    rw [LiftedChart.coe_kConeChart, LiftedChart.coe_kConeChart, h]
  · refine Or.inr (coneTime_lt hl i3.le j3.le (hw' s₁ (k s₁ h₁).2).2 (hw' s₂ (k s₂ h₂).2).2 ?_)
    rw [i2, j2]; exact h

/-- **The proper time from the vertex increases along the causal curves**, in the future cone, through the singular lines too; in the past cone it decreases. -/
theorem locStep_coneTime [T2Space S] (hω : B.IsRayDir ω) (hB : IsLiftedSingularHSSurface S B) (ht : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.singPiece (hypPiece b)) (hl : 1 ≤ lam)
    {γ : ℝ → Susp S} (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : γ s ∈ conePart B ω b) : LocStep (coneTime B ω b lam) γ s := by
  by_cases hsing : γ s ∈ (B.kSuspStructure (-1)).sing
  swap
  · exact locStep_coneTime_reg hω hB hl hγ hs hz hsing
  haveI := hB.2.1
  have hr : 0 < (γ s).r := (LiftedSingularHSStructure.mem_suspCone_iff.1 hz.1).1
  have hσ : (γ s).dir ∈ B.sing := (LiftedSingularHSStructure.mem_kSuspSing_iff_dir hr).1 hsing
  obtain ⟨L, tL, C, Δ, h1, h2⟩ := BigBangFuture.exists_ray_link hB (-1) hσ
  obtain ⟨b', hb'⟩ := ht _ hσ
  have hQ := minkQ_lt_zero_of_mem_hypPiece ((SingularHSStructure.mem_singPiece_hypPiece_iff.1 hb').2 L tL C h1)
  have hv := h2 (γ s) (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, rfl⟩)
  -- the other rays are left out
  obtain ⟨U, hU, hUo, hσU⟩ := eventually_nhds_iff.1 (LiftedSingularHSStructure.eventually_sing_eq hσ)
  have hO : IsOpen (conePart B ω b ∩ suspCone U) := (isOpen_conePart hB hω b).inter (SurgeryKey.isOpen_suspCone hUo)
  refine locStep_of_line hO ((continuousOn_coneTime hB hω).mono inter_subset_left) hγ hs ⟨hz, LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, hσU⟩⟩ hv hQ
    (fun γ' hγ' s' hs' h1 h2 => locStep_coneTime_reg hω hB hl hγ' hs' h1.1 h2) fun x hx hxs y hy hys hxy => ?_
  have hray : ∀ x ∈ conePart B ω b ∩ suspCone U, x ∈ (B.kSuspStructure (-1)).sing → x = Susp.mk ((γ s).dir, x.r) := fun x hx hxs => by
    obtain ⟨k1, k2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hx.2
    rw [← hU _ k2 ((LiftedSingularHSStructure.mem_kSuspSing_iff_dir k1).1 hxs), Susp.mk_dir_r]
  have ex := hray x hx hxs
  have ey := hray y hy hys
  have hQx := valQ_neg hω hx.1.1
  have hQy := valQ_neg hω hy.1.1
  have hh := (LiftedSingularHSStructure.mem_suspCone_iff.1 hz.1).2
  have hdist := strictMono_coneDist_ray hω hh
  have hxy' : B.valQ ω x = B.valQ ω y := by
    rcases lt_trichotomy (B.valQ ω x) (B.valQ ω y) with h | h | h
    · refine absurd hxy ?_
      cases b
      · exact (coneTime_lt hl hQx.le hQy.le hx.1.2 hy.1.2 (by simpa using h)).ne
      · exact (coneTime_lt hl hQy.le hQx.le hy.1.2 hx.1.2 (by simpa using h)).ne'
    · exact h
    · refine absurd hxy ?_
      cases b
      · exact (coneTime_lt hl hQy.le hQx.le hy.1.2 hx.1.2 (by simpa using h)).ne'
      · exact (coneTime_lt hl hQx.le hQy.le hx.1.2 hy.1.2 (by simpa using h)).ne
  rw [ex, ey] at hxy'
  rw [ex, ey, hdist.injective (congrArg coneDist hxy')]

end Cone

/-! ## 4. The height of the time function, on the surface of directions -/

section Height

variable {S : Type*} [TopologicalSpace S] {U : Bool → Set S} {N m₀ a : S → ℝ} {D : Set S} {lam : Bool → ℝ}

/-- **The height `a`**: near every point it is the height `m₀` of the model, or `± lam √(-N)`, or the greater of the two. -/
structure IsHeight (U : Bool → Set S) (N m₀ : S → ℝ) (D : Set S) (lam : Bool → ℝ) (a : S → ℝ) : Prop where
  one_le : ∀ b, 1 ≤ lam b
  cases : ∀ y, (y ∈ D ∧ ∀ᶠ y' in 𝓝 y, a y' = m₀ y') ∨ (∃ b, y ∈ U b ∧ ∀ᶠ y' in 𝓝 y, a y' = leafSign b * (lam b * √(-N y'))) ∨
    ∃ b, y ∈ U b ∧ y ∈ D ∧ ∀ᶠ y' in 𝓝 y, a y' = leafSign b * max (leafSign b * m₀ y') (lam b * √(-N y'))
  outside : ∀ y, (∀ b, y ∉ U b) → a y = m₀ y
  full : ∀ b, U b ⊆ D → ∀ y ∈ U b, a y = m₀ y

open Classical in
theorem exists_height [CompactSpace S] [T2Space S] (hU : ∀ b, IsOpen (U b)) (hd : Disjoint (U true) (U false)) (hN : Continuous N) (hNU : ∀ y, N y < 0 ↔ ∃ b, y ∈ U b)
    (hD : IsOpen D) (hm : ContinuousOn m₀ D) (hDU : ∀ y, y ∉ D → ∃ b, y ∈ U b) (hm0 : ∀ y ∈ D, N y = 0 → m₀ y ≠ 0)
    (hsq : ∀ y ∈ D, -N y ≤ m₀ y ^ 2) (hsg : ∀ b, ∀ y ∈ U b, y ∈ D → 0 < leafSign b * m₀ y) :
    ∃ (lam : Bool → ℝ) (a : S → ℝ), IsHeight U N m₀ D lam a := by
  have hdb : ∀ b b' y, y ∈ U b → y ∈ U b' → b = b' := fun b b' y h h' => by
    cases b <;> cases b'
    · rfl
    · exact absurd h (Set.disjoint_left.1 hd h')
    · exact absurd h' (Set.disjoint_left.1 hd h)
    · rfl
  have hroot : ∀ b, ∀ y ∈ U b, y ∈ D → √(-N y) ≤ leafSign b * m₀ y := fun b y hy hyD => by
    refine Real.sqrt_le_iff.2 ⟨(hsg b y hy hyD).le, ?_⟩
    rw [mul_pow, leafSign_sq, one_mul]; exact hsq y hyD
  have key : ∀ b, ∃ (P : Set S) (l : ℝ), IsOpen P ∧ Dᶜ ∩ U b ⊆ P ∧ closure P ⊆ U b ∧ 1 ≤ l ∧ (∀ y ∈ frontier P, leafSign b * m₀ y < l * √(-N y)) ∧ (U b ⊆ D → P = ∅ ∧ l = 1) := fun b => by
    by_cases h : U b ⊆ D
    · exact ⟨∅, 1, isOpen_empty, fun y hy => absurd (h hy.2) hy.1, by simp, le_rfl, by simp, fun _ => ⟨rfl, rfl⟩⟩
    have hK : IsClosed (Dᶜ ∩ U b) := by
      have : Dᶜ ∩ U b = Dᶜ ∩ (U !b)ᶜ := by
        ext y
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => by have := hdb _ _ y h2 h3; simp at this⟩
        · rintro ⟨h1, h2⟩
          obtain ⟨b', hb'⟩ := hDU y h1
          refine ⟨h1, ?_⟩
          rcases Bool.eq_or_eq_not b' b with e | e
          · rwa [← e]
          · exact absurd (e ▸ hb') h2
      rw [this]; exact hD.isClosed_compl.inter (hU _).isClosed_compl
    obtain ⟨P, hP, hKP, hPU⟩ := normal_exists_closure_subset hK (hU b) inter_subset_right
    have hfr : frontier P ⊆ D ∩ U b := fun y hy => by
      have h1 : y ∈ U b := hPU (frontier_subset_closure hy)
      refine ⟨?_, h1⟩
      by_contra h2
      rw [hP.frontier_eq] at hy
      exact hy.2 (hKP ⟨h2, h1⟩)
    have hpos : ∀ y ∈ frontier P, 0 < √(-N y) := fun y hy => Real.sqrt_pos.2 (by linarith [(hNU y).2 ⟨b, (hfr hy).2⟩])
    have hc : ContinuousOn (fun y => leafSign b * m₀ y / √(-N y)) (frontier P) :=
      (continuousOn_const.mul (hm.mono fun y hy => (hfr hy).1)).div (Real.continuous_sqrt.comp hN.neg).continuousOn fun y hy => (hpos y hy).ne'
    obtain ⟨M, hM⟩ := (isClosed_frontier.isCompact.image_of_continuousOn hc).bddAbove
    refine ⟨P, max 1 (M + 1), hP, hKP, hPU, le_max_left _ _, fun y hy => ?_, fun h' => absurd h' h⟩
    have h1 : leafSign b * m₀ y / √(-N y) ≤ M := hM (mem_image_of_mem _ hy)
    rw [div_le_iff₀ (hpos y hy)] at h1
    refine h1.trans_lt (mul_lt_mul_of_pos_right ((lt_add_one M).trans_le (le_max_right _ _)) (hpos y hy))
  choose P lam h1 h2 h3 h4 h5 h6 using key
  let g : Bool → S → ℝ := fun b y => leafSign b * (if y ∈ P b then lam b * √(-N y) else max (leafSign b * m₀ y) (lam b * √(-N y)))
  let a : S → ℝ := fun y => if y ∈ U true then g true y else if y ∈ U false then g false y else m₀ y
  have ha : ∀ b, ∀ y ∈ U b, a y = g b y := fun b y hy => by
    cases b
    · have h : y ∉ U true := fun h => Set.disjoint_left.1 hd h hy
      simp only [a, if_neg h, if_pos hy]
    · simp only [a, if_pos hy]
  have hout : ∀ y, (∀ b, y ∉ U b) → a y = m₀ y := fun y hy => by simp only [a, if_neg (hy true), if_neg (hy false)]
  have hsc : Continuous fun y => √(-N y) := Real.continuous_sqrt.comp hN.neg
  refine ⟨lam, a, h4, fun y => ?_, hout, fun b hb y hy => ?_⟩
  · by_cases hy : ∃ b, y ∈ U b
    · obtain ⟨b, hb⟩ := hy
      have hev : ∀ᶠ y' in 𝓝 y, a y' = g b y' := by filter_upwards [(hU b).mem_nhds hb] with y' h using ha b y' h
      by_cases hyP : y ∈ P b
      · refine Or.inr (Or.inl ⟨b, hb, ?_⟩)
        filter_upwards [hev, (h1 b).mem_nhds hyP] with y' k1 k2
        rw [k1]; simp only [g, if_pos k2]
      have hyD : y ∈ D := by by_contra h; exact hyP (h2 b ⟨h, hb⟩)
      by_cases hyc : y ∈ closure (P b)
      · have hfr : y ∈ frontier (P b) := by rw [(h1 b).frontier_eq]; exact ⟨hyc, hyP⟩
        refine Or.inr (Or.inl ⟨b, hb, ?_⟩)
        have k : ∀ᶠ y' in 𝓝 y, leafSign b * m₀ y' < lam b * √(-N y') :=
          (continuousAt_const.mul (hm.continuousAt (hD.mem_nhds hyD))).eventually_lt (continuousAt_const.mul hsc.continuousAt) (h5 b y hfr)
        filter_upwards [hev, k] with y' k1 k2
        rw [k1]; simp only [g]
        split_ifs
        · rfl
        · rw [max_eq_right k2.le]
      · refine Or.inr (Or.inr ⟨b, hb, hyD, ?_⟩)
        filter_upwards [hev, isClosed_closure.isOpen_compl.mem_nhds hyc] with y' k1 k2
        rw [k1]; simp only [g, if_neg fun h => k2 (subset_closure h)]
    · push Not at hy
      have hyD : y ∈ D := by by_contra h; obtain ⟨b, hb⟩ := hDU y h; exact hy b hb
      refine Or.inl ⟨hyD, ?_⟩
      have hN0 : 0 ≤ N y := by by_contra h; obtain ⟨b, hb⟩ := (hNU y).1 (not_le.1 h); exact hy b hb
      have hmc := hm.continuousAt (hD.mem_nhds hyD)
      have hside : ∀ b, 0 < leafSign b * m₀ y → ∀ᶠ y' in 𝓝 y, a y' = m₀ y' := fun b hb => by
        have hcl : y ∉ closure (P b) := fun h => hy b (h3 b h)
        have hz : lam b * √(-N y) < leafSign b * m₀ y := by rw [Real.sqrt_eq_zero'.2 (by linarith), mul_zero]; exact hb
        filter_upwards [(continuousAt_const.mul hsc.continuousAt).eventually_lt (continuousAt_const.mul hmc) hz, isClosed_closure.isOpen_compl.mem_nhds hcl,
          (continuousAt_const.mul hmc).eventually (lt_mem_nhds hb), hD.mem_nhds hyD] with y' k1 k2 k3 k4
        by_cases hy' : ∃ b', y' ∈ U b'
        · obtain ⟨b', hb'⟩ := hy'
          obtain rfl : b' = b := by
            rcases Bool.eq_or_eq_not b' b with e | e
            · exact e
            · have := hsg b' y' hb' k4
              rw [e] at this
              exfalso
              cases b <;> simp [leafSign] at this k3 <;> linarith
          rw [ha _ _ hb']
          simp only [g, if_neg fun h => k2 (subset_closure h)]
          have k1' : lam b' * √(-N y') ≤ leafSign b' * m₀ y' := k1.le
          rw [max_eq_left k1', ← mul_assoc, ← sq, leafSign_sq, one_mul]
        · push Not at hy'; exact hout y' hy'
      rcases lt_trichotomy (m₀ y) 0 with h | h | h
      · exact hside false (by simp [leafSign, h])
      · have hNp : 0 < N y := lt_of_le_of_ne hN0 fun e => hm0 y hyD e.symm h
        filter_upwards [hN.continuousAt.eventually (lt_mem_nhds hNp)] with y' k1
        exact hout y' fun b hb => absurd ((hNU y').2 ⟨b, hb⟩) (not_lt.2 k1.le)
      · exact hside true (by simpa [leafSign] using h)
  · rw [ha b y hy]
    simp only [g, (h6 b hb).1, (h6 b hb).2, mem_empty_iff_false, if_false, one_mul]
    rw [max_eq_left (hroot b y hy (hb hy)), ← mul_assoc, ← sq, leafSign_sq, one_mul]

namespace IsHeight

variable (h : IsHeight U N m₀ D lam a)
include h

theorem continuous (hN : Continuous N) (hD : IsOpen D) (hm : ContinuousOn m₀ D) : Continuous a := by
  have hsc : Continuous fun y => √(-N y) := Real.continuous_sqrt.comp hN.neg
  refine continuous_iff_continuousAt.2 fun y => ?_
  rcases h.cases y with ⟨h1, h2⟩ | ⟨b, h1, h2⟩ | ⟨b, h1, h2, h3⟩
  · exact (hm.continuousAt (hD.mem_nhds h1)).congr (h2.mono fun _ e => e.symm)
  · exact (continuousAt_const.mul (continuousAt_const.mul hsc.continuousAt)).congr (h2.mono fun _ e => e.symm)
  · exact (continuousAt_const.mul ((continuousAt_const.mul (hm.continuousAt (hD.mem_nhds h2))).max (continuousAt_const.mul hsc.continuousAt))).congr (h3.mono fun _ e => e.symm)

/-- In the cones the height has the sign of the cone, and it is at least `√(-N)`. -/
theorem root_le {b : Bool} {y : S} (hy : y ∈ U b) (hd : Disjoint (U true) (U false)) (hsq : ∀ y ∈ D, -N y ≤ m₀ y ^ 2)
    (hsg : ∀ b, ∀ y ∈ U b, y ∈ D → 0 < leafSign b * m₀ y) : √(-N y) ≤ leafSign b * a y := by
  have hdb : ∀ b', y ∈ U b' → b' = b := fun b' h' => by
    cases b <;> cases b'
    · rfl
    · exact absurd hy (Set.disjoint_left.1 hd h')
    · exact absurd h' (Set.disjoint_left.1 hd hy)
    · rfl
  have hs := Real.sqrt_nonneg (-N y)
  rcases h.cases y with ⟨h1, h2⟩ | ⟨b', h1, h2⟩ | ⟨b', h1, h2, h3⟩
  · rw [h2.self_of_nhds]
    refine Real.sqrt_le_iff.2 ⟨(hsg b y hy h1).le, ?_⟩
    rw [mul_pow, leafSign_sq, one_mul]; exact hsq y h1
  · obtain rfl := hdb b' h1
    rw [h2.self_of_nhds, ← mul_assoc, ← sq, leafSign_sq, one_mul]; nlinarith [h.one_le b']
  · obtain rfl := hdb b' h1
    rw [h3.self_of_nhds, ← mul_assoc, ← sq, leafSign_sq, one_mul]
    exact le_max_of_le_right (by nlinarith [h.one_le b'])

theorem sq_ge (hd : Disjoint (U true) (U false)) (hNU : ∀ y, N y < 0 ↔ ∃ b, y ∈ U b) (hsq : ∀ y ∈ D, -N y ≤ m₀ y ^ 2)
    (hsg : ∀ b, ∀ y ∈ U b, y ∈ D → 0 < leafSign b * m₀ y) (y : S) : 0 ≤ a y ^ 2 + N y := by
  by_cases hy : ∃ b, y ∈ U b
  · obtain ⟨b, hb⟩ := hy
    have h1 := h.root_le hb hd hsq hsg
    have h2 := Real.sqrt_nonneg (-N y)
    have h3 := Real.sq_sqrt (show 0 ≤ -N y by linarith [(hNU y).2 ⟨b, hb⟩])
    have h4 : (leafSign b * a y) ^ 2 = a y ^ 2 := by rw [mul_pow, leafSign_sq, one_mul]
    nlinarith
  · have : 0 ≤ N y := by by_contra h'; exact hy ((hNU y).1 (not_le.1 h'))
    positivity

end IsHeight

end Height

/-! ## 5. The time function of `e(Σ)` -/

section Model

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} [hθ0 : Fact (0 < θ)]

/-- The vector of time coordinate `c` and of square `q`. -/
def upVec (q c : ℝ) : 𝕄 := (c, EuclideanSpace.single 0 (√(c ^ 2 + q)))

theorem minkQ_upVec {q c : ℝ} (h : 0 ≤ c ^ 2 + q) : Causal.Flat.minkQ (upVec q c) = q := by
  have h2 : ‖(upVec q c).2‖ = √(c ^ 2 + q) := by
    show ‖EuclideanSpace.single _ _‖ = _
    rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  show -c ^ 2 + ‖(upVec q c).2‖ ^ 2 = q
  rw [h2, Real.sq_sqrt h]; ring

theorem upVec_ne_zero {q c : ℝ} (h : c = 0 → q ≠ 0) (h' : 0 ≤ c ^ 2 + q) : upVec q c ≠ 0 := fun e => by
  have h1 : c = 0 := congrArg Prod.fst e
  have h2 := minkQ_upVec h'
  rw [e] at h2
  exact h h1 (by rw [← h2]; simp [Causal.Flat.minkQ])

theorem continuous_upVec {X : Type*} [TopologicalSpace X] {q c : X → ℝ} (hq : Continuous q) (hc : Continuous c) : Continuous fun x => upVec (q x) (c x) := by
  unfold upVec
  refine hc.prodMk ?_
  have : Continuous fun t : ℝ => (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 2)) := by
    have e : (fun t : ℝ => (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 2))) = fun t => t • EuclideanSpace.single 0 1 := by
      funext t; ext i; simp
    rw [e]; fun_prop
  exact this.comp (Real.continuous_sqrt.comp ((hc.pow 2).add hq))

/-- `Q` on the surface of directions. -/
def quad (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (y : S) : ℝ := B.valQ ω (Susp.mk (y, 1))

theorem valQ_mk (y : S) (r : ℝ≥0) : B.valQ ω (Susp.mk (y, r)) = (r : ℝ) ^ 2 * quad B ω y := by rw [quad, ← valQ_mk_mul, mul_one]

theorem valQ_dir (z : Susp S) : B.valQ ω z = (z.r : ℝ) ^ 2 * quad B ω z.dir := by rw [← valQ_mk, Susp.mk_dir_r]

theorem continuous_quad (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) : Continuous (quad B ω) := continuous_iff_continuousAt.2 fun _ =>
  ContinuousAt.comp (f := fun y : S => Susp.mk (y, (1 : ℝ≥0))) (LiftedSingularHSStructure.continuousAt_valQ hB hω (show 0 < (1 : ℝ≥0) from one_pos))
    (Susp.continuous_mk.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem quad_neg_iff (hω : B.IsRayDir ω) (y : S) : quad B ω y < 0 ↔ ∃ b, y ∈ B.toSingular.hypPart b := by
  constructor
  · intro h
    have h1 : (0 : ℝ≥0) < (Susp.mk (y, 1) : Susp S).r := one_pos
    obtain ⟨v, hv⟩ := LiftedSingularHSStructure.exists_isRad (B := B) (ω := ω) h1
    rw [quad, B.valQ_eq hv] at h
    have hd : (Susp.mk (y, 1) : Susp S).dir = y := Susp.dir_mk_of_pos one_pos
    have h2 : ∃ b, CausCone b v := by
      rcases minkQ_pos_or_isFutureCausal_or_neg v with h3 | h3 | h3
      · exact absurd h h3.asymm
      · exact ⟨true, h3⟩
      · exact ⟨false, h3⟩
    obtain ⟨b, hb⟩ := h2
    exact ⟨b, hd ▸ (hv.hypCone_iff hω b).1 ⟨hb, h⟩⟩
  · rintro ⟨b, hb⟩
    exact valQ_neg hω ⟨(y, 1), ⟨hb, mem_Ioi.2 one_pos⟩, rfl⟩

/-- **A reading of `e(Σ)` in `𝒫_θ`, off a part of the two hyperbolic regions**: `J` is an isomorphism of record from `e(D)`; the static time and the distance to the line of `J [y, r]` are those of `r` times the
vector of square `Q(y)` and of time coordinate `m₀ y`. The set `β` says on which sides something is left out. -/
structure IsReading (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (β : Set Bool) (D : Set S) (m₀ : S → ℝ) (J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)) : Prop where
  isOpen : IsOpen D
  iso : (B.kSuspStructure (-1)).IsIso (particleStructure θ) J
  source : J.source = suspCone D
  cont : ContinuousOn m₀ D
  off : ∀ y, y ∉ D → ∃ b ∈ β, y ∈ B.toSingular.hypPart b
  zero : ∀ y ∈ D, quad B ω y = 0 → m₀ y ≠ 0
  sq : ∀ y ∈ D, -quad B ω y ≤ m₀ y ^ 2
  sign : ∀ b, ∀ y ∈ B.causPart b, y ∈ D → 0 < leafSign b * m₀ y
  coord : ∀ z ∈ J.source, (J z).1 = tm ((z.r : ℝ) • upVec (quad B ω z.dir) (m₀ z.dir)) ∧ rad (J z).2 = rd ((z.r : ℝ) • upVec (quad B ω z.dir) (m₀ z.dir))
  target : ∀ w : ParticleSpace θ, |w.1| < Real.pi / 2 → w ∉ J.target → w = (0, apex) ∨ ∃ b ∈ β, rad w.2 < leafSign b * w.1

/-- **The model**: `V : e(Σ) → ℝ^{1,2}` is continuous, homogeneous, of square `Q`; its static time `tm V` is the one of `𝒫_θ` where `J` reads, and it increases along all the causal curves of `e(Σ)`. -/
structure IsModel (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (β : Set Bool) (J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)) (V : Susp S → 𝕄) : Prop where
  rays : B.IsRayDir ω
  iso : (B.kSuspStructure (-1)).IsIso (particleStructure θ) J
  hom : ∃ W : S → 𝕄, Continuous W ∧ (∀ y, W y ≠ 0) ∧ ∀ z, V z = (z.r : ℝ) • W z.dir
  quad : ∀ z, Causal.Flat.minkQ (V z) = B.valQ ω z
  sign : ∀ b, ∀ z ∈ suspCone (B.causPart b), 0 < leafSign b * (V z).1
  coord : ∀ z ∈ J.source, (J z).1 = tm (V z) ∧ rad (J z).2 = rd (V z)
  off : ∀ z, z ∉ J.source → z ∈ (Susp.O : Set (Susp S)) ∨ ∃ b ∈ β, z ∈ suspCone (B.toSingular.hypPart b)
  notMem : ∀ z ∈ (Susp.O : Set (Susp S)), z ∉ J.source
  target : ∀ w : ParticleSpace θ, |w.1| < Real.pi / 2 → w ∉ J.target → w = (0, apex) ∨ ∃ b ∈ β, rad w.2 < leafSign b * w.1
  strict : ∀ γ : ℝ → Susp S, (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ s ∈ Icc a b, |tm (V (γ s))| < Real.pi / 2) →
    Step (fun z => tm (V z)) γ a b

theorem locStep_time {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} (hJ : (B.kSuspStructure (-1)).IsIso (particleStructure θ) J) {γ : ℝ → Susp S} (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsJ : γ s ∈ J.source) : LocStep (fun z => (J z).1) γ s := by
  obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ.1 hs (J.open_source.mem_nhds hsJ)
  refine ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  rcases h12.eq_or_lt with e | h12
  · exact Or.inl (by rw [e])
  have hin : ∀ u ∈ Icc s₁ s₂, γ u ∈ J.source := fun u hu => hw u (parWin_ordConnected h₁ h₂ hu)
  have h1 := dist_le_of_isCurve_sub hJ hγ h₁.2.1 h12 h₂.2.2 hin
  rcases (dist_nonneg.trans h1).eq_or_lt with e | e
  · exact Or.inl (J.injOn (hw s₁ h₁) (hw s₂ h₂) (Prod.ext (by linarith) (dist_le_zero.1 (h1.trans e.symm.le))))
  · exact Or.inr (sub_pos.1 e)

theorem upVec_smul_root {b : Bool} {l q r : ℝ} (hq : q ≤ 0) (hr : 0 ≤ r) : r • upVec q (leafSign b * (l * √(-q))) = √(-(r ^ 2 * q)) • coneVec b l := by
  have e1 : √(-(r ^ 2 * q)) = r * √(-q) := by
    rw [show -(r ^ 2 * q) = r ^ 2 * (-q) by ring, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  have e2 : √((leafSign b * (l * √(-q))) ^ 2 + q) = √(-q) * √(l ^ 2 - 1) := by
    rw [← Real.sqrt_mul (by linarith), mul_pow, leafSign_sq, mul_pow, Real.sq_sqrt (by linarith)]; congr 1; ring
  rw [e1, upVec, coneVec, e2]
  refine Prod.ext ?_ ?_
  · show r * (leafSign b * (l * √(-q))) = r * √(-q) * (leafSign b * l); ring
  · ext i
    simp only [Prod.smul_snd, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs <;> ring

end Model

/-! ## 6. From a reading to the model -/

section Build

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} [hθ0 : Fact (0 < θ)] {β : Set Bool} {D : Set S} {m₀ : S → ℝ}
  {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)}

theorem tm_smul_upVec_le {r q c c' : ℝ} (hr : 0 ≤ r) (h : 0 ≤ c ^ 2 + q) (h' : 0 ≤ c' ^ 2 + q) (hX : 0 < kStrX (-1 * (r ^ 2 * q))) (hcc : c ≤ c') : tm (r • upVec q c) ≤ tm (r • upVec q c') := by
  have e : ∀ c : ℝ, 0 ≤ c ^ 2 + q → Causal.Flat.minkQ (r • upVec q c) = r ^ 2 * q := fun c h => by rw [Causal.Flat.minkQ_smul, minkQ_upVec h]
  refine tm_le_of_fst_le ((e c h).trans (e c' h').symm) (by rw [abs_tm_lt_iff, e c h]; exact hX) ?_
  exact mul_le_mul_of_nonneg_left hcc hr

theorem exists_model [CompactSpace S] [T2Space S] (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) (ht : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.singPiece (hypPiece b))
    (h : IsReading B ω β D m₀ J) : ∃ (V : Susp S → 𝕄) (D' : Set S) (hD' : IsOpen (suspCone D')), D' ⊆ D ∧ (∀ b, b ∉ β → B.toSingular.hypPart b ⊆ D') ∧
      IsModel B ω β (J.restrOpen (suspCone D') hD') V := by
  have hN := continuous_quad hB hω
  have hd := B.toSingular.disjoint_hypPart
  have hNU := quad_neg_iff hω (B := B)
  obtain ⟨lam, a, H⟩ := exists_height (U := B.toSingular.hypPart) B.toSingular.isOpen_hypPart hd hN hNU h.isOpen h.cont
    (fun y hy => let ⟨b, _, hb⟩ := h.off y hy; ⟨b, hb⟩) h.zero h.sq fun b y hy => h.sign b y (Or.inl hy)
  have hsg : ∀ b, ∀ y ∈ B.toSingular.hypPart b, y ∈ D → 0 < leafSign b * m₀ y := fun b y hy => h.sign b y (Or.inl hy)
  have hdb : ∀ b b' y, y ∈ B.toSingular.hypPart b → y ∈ B.toSingular.hypPart b' → b = b' := fun b b' y h h' => by
    cases b <;> cases b'
    · rfl
    · exact absurd h (Set.disjoint_left.1 hd h')
    · exact absurd h' (Set.disjoint_left.1 hd h)
    · rfl
  have hac := H.continuous hN h.isOpen h.cont
  have hsq := H.sq_ge hd hNU h.sq hsg
  let W : S → 𝕄 := fun y => upVec (quad B ω y) (a y)
  have hW : Continuous W := continuous_upVec hN hac
  have hW0 : ∀ y, W y ≠ 0 := fun y => upVec_ne_zero (fun h0 hq => by
    have hyn : ∀ b, y ∉ B.toSingular.hypPart b := fun b hb => by have := (hNU y).2 ⟨b, hb⟩; linarith
    have hyD : y ∈ D := by by_contra hn; obtain ⟨b, -, hb⟩ := h.off y hn; exact hyn b hb
    exact h.zero y hyD hq ((H.outside y hyn).symm.trans h0)) (hsq y)
  let V : Susp S → 𝕄 := fun z => (z.r : ℝ) • W z.dir
  have hQV : ∀ z, Causal.Flat.minkQ (V z) = B.valQ ω z := fun z => by
    show Causal.Flat.minkQ ((z.r : ℝ) • upVec _ _) = _
    rw [Causal.Flat.minkQ_smul, minkQ_upVec (hsq z.dir), valQ_dir]
  have hVc : Continuous V := continuous_radialField hW
  let D' : Set S := interior {y | y ∈ D ∧ a y = m₀ y}
  have hD'D : D' ⊆ D := fun y hy => (interior_subset hy).1
  have hD'o : IsOpen D' := isOpen_interior
  have hDD' : ∀ y ∈ D, y ∉ D' → ∃ b ∈ β, y ∈ B.toSingular.hypPart b := fun y hy hy' => by
    by_contra hn
    push Not at hn
    refine hy' (mem_interior_iff_mem_nhds.2 ?_)
    rcases H.cases y with ⟨h1, h2⟩ | ⟨b, h1, -⟩ | ⟨b, h1, -⟩
    · filter_upwards [h2, h.isOpen.mem_nhds h1] with y' k1 k2 using ⟨k2, k1⟩
    all_goals
      have hb : b ∉ β := fun hb => hn b hb h1
      have hUD : B.toSingular.hypPart b ⊆ D := fun y' hy' => by
        by_contra h3
        obtain ⟨b', hb', h4⟩ := h.off y' h3
        exact hb (hdb _ _ _ h4 hy' ▸ hb')
      filter_upwards [(B.toSingular.isOpen_hypPart b).mem_nhds h1] with y' k1 using ⟨hUD k1, H.full b hUD y' k1⟩
  have hout : ∀ y, y ∉ D' → ∃ b ∈ β, y ∈ B.toSingular.hypPart b := fun y hy => by
    by_cases hyD : y ∈ D
    · exact hDD' y hyD hy
    · exact h.off y hyD
  have hsign : ∀ b, ∀ z ∈ suspCone (B.causPart b), 0 < leafSign b * (V z).1 := fun b z hz => by
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    have h5 : leafSign b * (V z).1 = (z.r : ℝ) * (leafSign b * a z.dir) := by
      show leafSign b * ((z.r : ℝ) * a z.dir) = _; ring
    rw [h5]
    refine mul_pos (NNReal.coe_pos.2 h1) ?_
    by_cases h6 : ∃ b', z.dir ∈ B.toSingular.hypPart b'
    · obtain ⟨b', h6⟩ := h6
      obtain rfl : b' = b := by
        rcases Bool.eq_or_eq_not b' b with e | e
        · exact e
        · exfalso
          obtain ⟨w, hw⟩ := LiftedSingularHSStructure.exists_isDir (B := B) (ω := ω) z.dir
          have k1 := (hw.causCone_iff hω b).2 h2
          have k2 := (hw.hypCone_iff hω b').2 h6
          subst e
          cases b
          · have k1 : Causal.Flat.IsFutureCausal (-w) := k1
            have k2 : Causal.Flat.IsFutureTimelike w := k2
            have := k1.1; have := k2.1
            simp only [Prod.fst_neg] at *; linarith
          · have k1 : Causal.Flat.IsFutureCausal w := k1
            have k2 : Causal.Flat.IsFutureTimelike (-w) := k2
            have := k1.1; have := k2.1
            simp only [Prod.fst_neg] at *; linarith
      exact (Real.sqrt_pos.2 (by linarith [(hNU z.dir).2 ⟨b', h6⟩])).trans_le (H.root_le h6 hd h.sq hsg)
    · push Not at h6
      rw [H.outside _ h6]
      refine h.sign b _ h2 ?_
      by_contra hn
      obtain ⟨b', -, hb'⟩ := h.off _ hn
      exact h6 b' hb'
  have hJV : ∀ z ∈ suspCone D', (J z).1 = tm (V z) ∧ rad (J z).2 = rd (V z) := fun z hz => by
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    have h3 := h.coord z (by rw [h.source]; exact LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨h1, hD'D h2⟩)
    have h4 : a z.dir = m₀ z.dir := (interior_subset h2).2
    show _ = tm ((z.r : ℝ) • upVec _ (a z.dir)) ∧ _ = rd ((z.r : ℝ) • upVec _ (a z.dir))
    rw [h4]; exact h3
  have hco : IsOpen (suspCone D') := SurgeryKey.isOpen_suspCone hD'o
  have hsrc : (J.restrOpen (suspCone D') hco).source = suspCone D' := by
    rw [OpenPartialHomeomorph.restrOpen_source, h.source]
    exact inter_eq_right.2 fun z hz => by
      rw [LiftedSingularHSStructure.mem_suspCone_iff] at hz ⊢; exact ⟨hz.1, hD'D hz.2⟩
  refine ⟨V, D', hco, hD'D, fun b hb y hy => ?_, hω, SurgeryExample.isIso_restrOpen h.iso ⟨_, hco⟩, ⟨W, hW, hW0, fun _ => rfl⟩, hQV, hsign, fun z hz => hJV z (hsrc ▸ hz), fun z hz => ?_, fun z hz hz' => ?_, fun w hw hwt => ?_, ?_⟩
  · by_contra hn
    obtain ⟨b', hb', h1⟩ := hout y hn
    exact hb (hdb _ _ _ h1 hy ▸ hb')
  · rw [hsrc] at hz
    by_cases hO : z ∈ (Susp.O : Set (Susp S))
    · exact Or.inl hO
    have hr := Susp.notMem_O_iff.1 hO
    obtain ⟨b, hb, h1⟩ := hout z.dir fun h1 => hz (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, h1⟩)
    exact Or.inr ⟨b, hb, LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, h1⟩⟩
  · rw [hsrc] at hz'
    exact (LiftedSingularHSStructure.mem_suspCone_iff.1 hz').1.ne' hz
  · by_cases hwJ : w ∈ J.target
    · right
      have h1 := J.map_target hwJ
      have h2 := J.right_inv hwJ
      obtain ⟨h3, h4⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 (h.source ▸ h1)
      have h5 : (J.symm w).dir ∉ D' := fun h5 => hwt (by
        have : J.symm w ∈ (J.restrOpen (suspCone D') hco).source := by
          rw [hsrc]; exact LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨h3, h5⟩
        have h6 := (J.restrOpen (suspCone D') hco).map_source this
        have h7 : (J.restrOpen (suspCone D') hco) (J.symm w) = w := h2
        rwa [h7] at h6)
      obtain ⟨b, hb, h6⟩ := hDD' _ h4 h5
      refine ⟨b, hb, ?_⟩
      have h7 := h.coord _ h1
      rw [h2] at h7
      set v := ((J.symm w).r : ℝ) • upVec (quad B ω (J.symm w).dir) (m₀ (J.symm w).dir) with hv
      have h8 : Causal.Flat.minkQ v < 0 := by
        rw [hv, Causal.Flat.minkQ_smul, minkQ_upVec (by linarith [h.sq _ h4])]
        exact mul_neg_of_pos_of_neg (pow_pos (NNReal.coe_pos.2 h3) 2) ((hNU _).2 ⟨b, h6⟩)
      have h9 : 0 < leafSign b * v.1 := by
        have e : leafSign b * v.1 = ((J.symm w).r : ℝ) * (leafSign b * m₀ (J.symm w).dir) := by
          show leafSign b * (((J.symm w).r : ℝ) * m₀ (J.symm w).dir) = _; ring
        rw [e]; exact mul_pos (NNReal.coe_pos.2 h3) (hsg b _ h6 h4)
      have h10 := (rd_lt_abs_tm_iff v).2 h8
      rw [h7.1, h7.2]
      cases b
      · have h11 : tm v < 0 := (tm_neg_iff v).2 (by simp [leafSign] at h9; exact h9)
        rw [abs_of_neg h11] at h10; simpa [leafSign] using h10
      · have h11 : 0 < tm v := (tm_pos_iff v).2 (by simpa [leafSign] using h9)
        rw [abs_of_pos h11] at h10; simpa [leafSign] using h10
    · exact h.target w hw hwJ
  · intro γ hγ u v hu huv hv hC
    refine step_of_exception (Z := (Susp.O : Set (Susp S))) (isClosed_singleton.preimage Susp.continuous_r) (hγ.1.mono (Icc_subset_Icc hu hv))
      ((continuous_tm.comp hVc).comp_continuousOn (hγ.1.mono (Icc_subset_Icc hu hv))) huv (fun u' hu' v' hv' huv' hav => ?_) fun u' _ v' _ _ h1 h2 => Or.inl (Susp.eq_of_mem_O h1 h2)
    refine step_of_loc (hu.trans hu'.1) huv' (hv'.2.trans hv) fun w hw => ?_
    have hwab : w ∈ Icc u v := ⟨hu'.1.trans hw.1, hw.2.trans hv'.2⟩
    have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨hu.trans hwab.1, hwab.2.trans hv⟩
    have hr : 0 < (γ w).r := Susp.notMem_O_iff.1 (hav w hw)
    have hX : 0 < kStrX (-1 * B.valQ ω (γ w)) := by rw [← hQV, ← abs_tm_lt_iff]; exact hC w hwab
    -- the time is given by a formula in a neighbourhood
    have glue : ∀ (f : Susp S → ℝ) (O : Set (Susp S)), IsOpen O → γ w ∈ O → (∀ z ∈ O, tm (V z) = f z) → LocStep f γ w → LocStep (fun z => tm (V z)) γ w := fun f O hO hwO he hf => by
      obtain ⟨ε, hε, h1⟩ := exists_parWin_mapsTo hγ.1 hw01 (hO.mem_nhds hwO)
      exact locStep_congr hε h1 he hf
    have hJs : ∀ z, z ∈ J.source ↔ 0 < z.r ∧ z.dir ∈ D := fun z => by rw [h.source, LiftedSingularHSStructure.mem_suspCone_iff]
    have hcone : ∀ b, ∀ z ∈ suspCone (B.toSingular.hypPart b), ((z.r : ℝ) • upVec (quad B ω z.dir) (leafSign b * (lam b * √(-quad B ω z.dir)))) = √(-B.valQ ω z) • coneVec b (lam b) := fun b z hz => by
      obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
      rw [upVec_smul_root ((hNU _).2 ⟨b, h2⟩).le z.r.coe_nonneg, valQ_dir]
    rcases H.cases (γ w).dir with ⟨h1, h2⟩ | ⟨b, h1, h2⟩ | ⟨b, h1, h2, h3⟩
    · have hyD' : (γ w).dir ∈ D' := mem_interior_iff_mem_nhds.2 (by filter_upwards [h2, h.isOpen.mem_nhds h1] with y' k1 k2 using ⟨k2, k1⟩)
      refine glue (fun z => (J z).1) (suspCone D') hco (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, hyD'⟩) (fun z hz => (hJV z hz).1.symm) (locStep_time h.iso hγ hw01 ((hJs _).2 ⟨hr, h1⟩))
    · obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 h2
      have hyO' : γ w ∈ conePart B ω b := ⟨LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, h1⟩, hX⟩
      refine glue (coneTime B ω b (lam b)) (conePart B ω b ∩ suspCone O) ((isOpen_conePart hB hω b).inter (SurgeryKey.isOpen_suspCone hOo))
        ⟨hyO', LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, hyO⟩⟩ (fun z hz => ?_) (locStep_coneTime hω hB ht (H.one_le b) hγ hw01 hyO')
      show tm ((z.r : ℝ) • upVec _ (a z.dir)) = tm _
      rw [hO _ (LiftedSingularHSStructure.mem_suspCone_iff.1 hz.2).2, hcone b z hz.1.1]
    · obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 h3
      have hyO' : γ w ∈ conePart B ω b := ⟨LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, h1⟩, hX⟩
      have s1 := locStep_time h.iso hγ hw01 ((hJs _).2 ⟨hr, h2⟩)
      have s2 := locStep_coneTime hω hB ht (H.one_le b) hγ hw01 hyO'
      have hOO : IsOpen (conePart B ω b ∩ suspCone (O ∩ D)) := (isOpen_conePart hB hω b).inter (SurgeryKey.isOpen_suspCone (hOo.inter h.isOpen))
      have hmem : γ w ∈ conePart B ω b ∩ suspCone (O ∩ D) := ⟨hyO', LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, hyO, h2⟩⟩
      have hval : ∀ z ∈ conePart B ω b ∩ suspCone (O ∩ D), 0 ≤ m₀ z.dir ^ 2 + quad B ω z.dir ∧ 0 ≤ (leafSign b * (lam b * √(-quad B ω z.dir))) ^ 2 + quad B ω z.dir ∧
          0 < kStrX (-1 * ((z.r : ℝ) ^ 2 * quad B ω z.dir)) ∧ a z.dir = leafSign b * max (leafSign b * m₀ z.dir) (lam b * √(-quad B ω z.dir)) ∧ (J z).1 = tm ((z.r : ℝ) • upVec (quad B ω z.dir) (m₀ z.dir)) := fun z hz => by
        obtain ⟨k1, k2, k3⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz.2
        have k4 : quad B ω z.dir < 0 := (hNU _).2 ⟨b, (LiftedSingularHSStructure.mem_suspCone_iff.1 hz.1.1).2⟩
        refine ⟨by linarith [h.sq _ k3], ?_, by rw [← valQ_dir]; exact hz.1.2, hO _ k2, (h.coord z ((hJs z).2 ⟨k1, k3⟩)).1⟩
        rw [mul_pow, leafSign_sq, mul_pow, Real.sq_sqrt (by linarith)]
        have h6 : 0 ≤ (lam b ^ 2 - 1) * -quad B ω z.dir := mul_nonneg (by nlinarith [H.one_le b]) (by linarith)
        linarith
      cases b
      · refine glue (fun z => min (J z).1 (coneTime B ω false (lam false) z)) _ hOO hmem (fun z hz => ?_) (locStep_min s1 s2)
        obtain ⟨v1, v2, v3, v4, v5⟩ := hval z hz
        have e : a z.dir = min (m₀ z.dir) (leafSign false * (lam false * √(-quad B ω z.dir))) := by
          rw [v4]; simp only [leafSign, cond_false, neg_one_mul]
          rcases le_total (-m₀ z.dir) (lam false * √(-quad B ω z.dir)) with h5 | h5
          · rw [max_eq_right h5, min_eq_right (by linarith)]
          · rw [max_eq_left h5, min_eq_left (by linarith), neg_neg]
        show tm ((z.r : ℝ) • upVec _ (a z.dir)) = min (J z).1 (tm _)
        rw [v5, ← hcone false z hz.1.1, e]
        rcases le_total (m₀ z.dir) (leafSign false * (lam false * √(-quad B ω z.dir))) with h5 | h5
        · rw [min_eq_left h5, min_eq_left (tm_smul_upVec_le z.r.coe_nonneg v1 v2 v3 h5)]
        · rw [min_eq_right h5, min_eq_right (tm_smul_upVec_le z.r.coe_nonneg v2 v1 v3 h5)]
      · refine glue (fun z => max (J z).1 (coneTime B ω true (lam true) z)) _ hOO hmem (fun z hz => ?_) (locStep_max s1 s2)
        obtain ⟨v1, v2, v3, v4, v5⟩ := hval z hz
        have e : a z.dir = max (m₀ z.dir) (leafSign true * (lam true * √(-quad B ω z.dir))) := by
          rw [v4]; simp only [leafSign, cond_true, one_mul]
        show tm ((z.r : ℝ) • upVec _ (a z.dir)) = max (J z).1 (tm _)
        rw [v5, ← hcone true z hz.1.1, e]
        rcases le_total (m₀ z.dir) (leafSign true * (lam true * √(-quad B ω z.dir))) with h5 | h5
        · rw [max_eq_right h5, max_eq_right (tm_smul_upVec_le z.r.coe_nonneg v1 v2 v3 h5)]
        · rw [max_eq_left h5, max_eq_left (tm_smul_upVec_le z.r.coe_nonneg v2 v1 v3 h5)]

end Build

/-! ## 7. The causal curves of `e(Σ)` near the vertex -/

section Vertex

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} [hθ0 : Fact (0 < θ)] {β : Set Bool}
  {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {γ : ℝ → Susp S}

namespace IsModel

variable (h : IsModel B ω β J V)
include h

theorem continuous [CompactSpace S] : Continuous V := by
  obtain ⟨W, h1, -, h3⟩ := h.hom
  rw [show V = fun z => (z.r : ℝ) • W z.dir from funext h3]
  exact continuous_radialField h1

theorem vertex {z : Susp S} (hz : z ∈ (Susp.O : Set (Susp S))) : V z = 0 := by
  obtain ⟨W, -, -, h3⟩ := h.hom
  rw [h3, show z.r = 0 from hz, NNReal.coe_zero, zero_smul]

theorem mem_O_iff {z : Susp S} : z ∈ (Susp.O : Set (Susp S)) ↔ V z = 0 := by
  refine ⟨h.vertex, fun h0 => ?_⟩
  obtain ⟨W, -, h2, h3⟩ := h.hom
  by_contra hO
  rw [h3] at h0
  exact smul_ne_zero (NNReal.coe_pos.2 (Susp.notMem_O_iff.1 hO)).ne' (h2 _) h0

/-- The vertex is the only point at `t = 0`, `σ = 0`. -/
theorem mem_O_of_tm_rd {z : Susp S} (h1 : tm (V z) = 0) (h2 : rd (V z) = 0) : z ∈ (Susp.O : Set (Susp S)) := h.mem_O_iff.2 (eq_zero_of_tm_rd h1 h2)

/-- **The closed tubes of `e(Σ)` are compact.** -/
theorem isCompact_tube [CompactSpace S] {δ r : ℝ} (hδ : δ < Real.pi / 2) (hr : r < Real.pi / 2) : IsCompact {z | |tm (V z)| ≤ δ ∧ rd (V z) ≤ r} := by
  rcases isEmpty_or_nonempty S with hS | hS
  · haveI : IsEmpty (Susp S) := ⟨fun z => by obtain ⟨⟨y, -⟩, -⟩ := Susp.mk_surjective z; exact hS.false y⟩
    exact (Set.toFinite _).isCompact
  obtain ⟨M, hM⟩ := (isCompact_tm_rd hδ hr).isBounded.exists_norm_le
  obtain ⟨W, h1, h2, h3⟩ := h.hom
  have hc : Continuous fun y => ‖W y‖ := h1.norm
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have hpos : ∀ y, 0 < ‖W y‖ := fun y => norm_pos_iff.2 (h2 y)
  have hK : IsCompact ((Susp.mk : S × ℝ≥0 → Susp S) '' (univ ×ˢ Icc 0 (Real.toNNReal (M / ‖W y₀‖)))) :=
    (isCompact_univ.prod isCompact_Icc).image Susp.continuous_mk
  refine hK.of_isClosed_subset ((isClosed_le (continuous_tm.comp h.continuous).abs continuous_const).inter (isClosed_le (continuous_rd.comp h.continuous) continuous_const)) fun z hz => ?_
  refine ⟨(z.dir, z.r), ⟨mem_univ _, zero_le, ?_⟩, Susp.mk_dir_r z⟩
  have h4 := hM _ hz
  rw [h3, norm_smul, Real.norm_of_nonneg z.r.coe_nonneg] at h4
  have h5 : ‖W y₀‖ ≤ ‖W z.dir‖ := hy₀ (mem_univ _)
  exact NNReal.le_toNNReal_of_coe_le ((le_div_iff₀ (hpos y₀)).2 ((mul_le_mul_of_nonneg_left h5 z.r.coe_nonneg).trans h4))

/-- **The small tubes are a basis at the vertex.** -/
theorem exists_tube_subset [CompactSpace S] {N : Set (Susp S)} (hN : IsOpen N) {x₀ : Susp S} (hx₀ : x₀ ∈ (Susp.O : Set (Susp S)))
    (hxN : x₀ ∈ N) : ∃ ε > 0, ∀ z, |tm (V z)| ≤ ε → rd (V z) ≤ ε → z ∈ N := by
  have hπ := Real.pi_gt_three
  have hK := (h.isCompact_tube (δ := 1) (r := 1) (by linarith) (by linarith)).diff hN
  rcases ({z | |tm (V z)| ≤ 1 ∧ rd (V z) ≤ 1} \ N).eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun z h1 h2 => by
      by_contra hz
      exact notMem_empty z (h0 ▸ (⟨⟨h1, h2⟩, hz⟩ : z ∈ {z | |tm (V z)| ≤ 1 ∧ rd (V z) ≤ 1} \ N))⟩
  have hc : Continuous fun z => max |tm (V z)| (rd (V z)) := (continuous_tm.comp h.continuous).abs.max (continuous_rd.comp h.continuous)
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn h0 hc.continuousOn
  have hpos : 0 < max |tm (V z₀)| (rd (V z₀)) := by
    by_contra hn
    have h1 : max |tm (V z₀)| (rd (V z₀)) ≤ 0 := not_lt.1 hn
    have h2 : tm (V z₀) = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans h1)
    have h3 : rd (V z₀) = 0 := le_antisymm ((le_max_right _ _).trans h1) (rd_nonneg _)
    exact hz₀.2 (Susp.eq_of_mem_O (h.mem_O_of_tm_rd h2 h3) hx₀ ▸ hxN)
  refine ⟨min 1 (max |tm (V z₀)| (rd (V z₀)) / 2), lt_min one_pos (by linarith), fun z h1 h2 => ?_⟩
  by_contra hz
  have h3 : max |tm (V z₀)| (rd (V z₀)) ≤ max |tm (V z)| (rd (V z)) := hmin (⟨⟨h1.trans (min_le_left _ _), h2.trans (min_le_left _ _)⟩, hz⟩ : z ∈ {z | |tm (V z)| ≤ 1 ∧ rd (V z) ≤ 1} \ N)
  have h4 : max |tm (V z)| (rd (V z)) ≤ max |tm (V z₀)| (rd (V z₀)) / 2 := max_le (h1.trans (min_le_right _ _)) (h2.trans (min_le_right _ _))
  linarith

theorem continuousOn_time [CompactSpace S] (hγ : ContinuousOn γ (Icc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {f : 𝕄 → ℝ} (hf : Continuous f) : ContinuousOn (fun s => f (V (γ s))) (Icc a b) :=
  (hf.comp h.continuous).comp_continuousOn (hγ.mono (Icc_subset_Icc ha hb))

/-- A point which is not in the domain of `J`, off the vertex, is in one of the open cones. -/
theorem rd_lt_of_off {z : Susp S} (hz : z ∉ J.source) : z ∈ (Susp.O : Set (Susp S)) ∨ ∃ b ∈ β, rd (V z) < leafSign b * tm (V z) := by
  rcases h.off z hz with h1 | ⟨b, hb, h1⟩
  · exact Or.inl h1
  refine Or.inr ⟨b, hb, ?_⟩
  have h2 : Causal.Flat.minkQ (V z) < 0 := by rw [h.quad]; exact valQ_neg h.rays h1
  have h3 := (rd_lt_abs_tm_iff _).2 h2
  have h4 := h.sign b z (by obtain ⟨k1, k2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 h1; exact LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨k1, Or.inl k2⟩)
  cases b
  · have h5 : tm (V z) < 0 := (tm_neg_iff _).2 (by simpa [leafSign] using h4)
    rw [abs_of_neg h5] at h3; simpa [leafSign] using h3
  · have h5 : 0 < tm (V z) := (tm_pos_iff _).2 (by simpa [leafSign] using h4)
    rw [abs_of_pos h5] at h3; simpa [leafSign] using h3

/-- **The closed future cone of the vertex is not left.** -/
theorem fut_stay [CompactSpace S] (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hC : ∀ s ∈ Icc a b, |tm (V (γ s))| < Real.pi / 2)
    (h0 : rd (V (γ a)) ≤ tm (V (γ a))) : rd (V (γ b)) ≤ tm (V (γ b)) := by
  have hf : ContinuousOn (fun s => rd (V (γ s)) - tm (V (γ s))) (Icc a b) := h.continuousOn_time hγ.1 ha hb (continuous_rd.sub continuous_tm)
  have hK : IsCompact (Icc a b ∩ (fun s => rd (V (γ s)) - tm (V (γ s))) ⁻¹' Iic 0) := isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨z, ⟨hz, hzZ⟩, hmax⟩ := hK.exists_isGreatest ⟨a, left_mem_Icc.2 hab, by show _ ≤ (0 : ℝ); linarith⟩
  have hzZ : rd (V (γ z)) - tm (V (γ z)) ≤ 0 := hzZ
  rcases hz.2.eq_or_lt with e | hzb
  · rw [← e]; linarith
  have hoff : ∀ u ∈ Ioc z b, tm (V (γ u)) < rd (V (γ u)) := fun u hu => by
    by_contra hh
    exact absurd (hmax ⟨⟨hz.1.trans hu.1.le, hu.2⟩, by show _ ≤ (0 : ℝ); linarith⟩) (not_le.2 hu.1)
  have hJ : ∀ u ∈ Ioc z b, γ u ∈ J.source := fun u hu => by
    have h1 := hoff u hu
    have h2 : tm (V (γ z)) ≤ tm (V (γ u)) := (h.strict γ hγ z u (ha.trans hz.1) hu.1.le (hu.2.trans hb) fun s hs => hC s ⟨hz.1.trans hs.1, hs.2.trans hu.2⟩).le
    have h3 := rd_nonneg (V (γ z))
    by_contra hn
    rcases h.rd_lt_of_off hn with h4 | ⟨c, -, h4⟩
    · rw [h.vertex h4, tm_zero, rd_zero] at h1; exact lt_irrefl _ h1
    · cases c
      · simp only [leafSign, cond_false] at h4; linarith [rd_nonneg (V (γ u))]
      · simp only [leafSign, cond_true] at h4; linarith
  have hge : ∀ u ∈ Ioc z b, rd (V (γ b)) - tm (V (γ b)) ≤ rd (V (γ u)) - tm (V (γ u)) := fun u hu => by
    rcases hu.2.eq_or_lt with e | e
    · rw [e]
    have hs : ∀ s ∈ Icc u b, γ s ∈ J.source := fun s hs => hJ s ⟨hu.1.trans_le hs.1, hs.2⟩
    have k := dist_le_of_isCurve_sub h.iso hγ ((ha.trans hz.1).trans hu.1.le) e hb hs
    have k' := rad_le_add_dist (J (γ u)).2 (J (γ b)).2
    obtain ⟨e1, e2⟩ := h.coord _ (hs u (left_mem_Icc.2 hu.2))
    obtain ⟨e3, e4⟩ := h.coord _ (hs b (right_mem_Icc.2 hu.2))
    rw [e1, e3] at k; rw [e2, e4] at k'; linarith
  have hle : 𝓝[>] z ≤ 𝓝[Icc a b] z := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [Ioc_mem_nhdsGT hzb] with u hu using ⟨hz.1.trans hu.1.le, hu.2⟩
  haveI : (𝓝[>] z).NeBot := inferInstance
  have h3 := ge_of_tendsto ((hf z hz).mono_left hle) (by filter_upwards [Ioc_mem_nhdsGT hzb] with u hu using hge u hu)
  have h3 : rd (V (γ b)) - tm (V (γ b)) ≤ rd (V (γ z)) - tm (V (γ z)) := h3
  linarith

/-- **The closed past cone of the vertex is not entered.** -/
theorem past_stay [CompactSpace S] (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hC : ∀ s ∈ Icc a b, |tm (V (γ s))| < Real.pi / 2)
    (h0 : rd (V (γ b)) ≤ -tm (V (γ b))) : rd (V (γ a)) ≤ -tm (V (γ a)) := by
  have hf : ContinuousOn (fun s => rd (V (γ s)) + tm (V (γ s))) (Icc a b) := h.continuousOn_time hγ.1 ha hb (continuous_rd.add continuous_tm)
  have hK : IsCompact (Icc a b ∩ (fun s => rd (V (γ s)) + tm (V (γ s))) ⁻¹' Iic 0) := isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨z, ⟨hz, hzZ⟩, hmin⟩ := hK.exists_isLeast ⟨b, right_mem_Icc.2 hab, by show _ ≤ (0 : ℝ); linarith⟩
  have hzZ : rd (V (γ z)) + tm (V (γ z)) ≤ 0 := hzZ
  rcases hz.1.eq_or_lt with e | hza
  · rw [e]; linarith
  have hoff : ∀ u ∈ Ico a z, -tm (V (γ u)) < rd (V (γ u)) := fun u hu => by
    by_contra hh
    exact absurd (hmin ⟨⟨hu.1, hu.2.le.trans hz.2⟩, by show _ ≤ (0 : ℝ); linarith⟩) (not_le.2 hu.2)
  have hJ : ∀ u ∈ Ico a z, γ u ∈ J.source := fun u hu => by
    have h1 := hoff u hu
    have h2 : tm (V (γ u)) ≤ tm (V (γ z)) := (h.strict γ hγ u z (ha.trans hu.1) hu.2.le (hz.2.trans hb) fun s hs => hC s ⟨hu.1.trans hs.1, hs.2.trans hz.2⟩).le
    have h3 := rd_nonneg (V (γ z))
    by_contra hn
    rcases h.rd_lt_of_off hn with h4 | ⟨c, -, h4⟩
    · rw [h.vertex h4, tm_zero, rd_zero] at h1; simp at h1
    · cases c
      · simp only [leafSign, cond_false] at h4; linarith
      · simp only [leafSign, cond_true] at h4; linarith [rd_nonneg (V (γ u))]
  have hge : ∀ u ∈ Ico a z, rd (V (γ a)) + tm (V (γ a)) ≤ rd (V (γ u)) + tm (V (γ u)) := fun u hu => by
    rcases hu.1.eq_or_lt with e | e
    · rw [e]
    have hs : ∀ s ∈ Icc a u, γ s ∈ J.source := fun s hs => hJ s ⟨hs.1, hs.2.trans_lt hu.2⟩
    have k := dist_le_of_isCurve_sub h.iso hγ ha e ((hu.2.le.trans hz.2).trans hb) hs
    have k' := rad_le_add_dist (J (γ u)).2 (J (γ a)).2
    rw [dist_comm] at k'
    obtain ⟨e1, e2⟩ := h.coord _ (hs a (left_mem_Icc.2 hu.1))
    obtain ⟨e3, e4⟩ := h.coord _ (hs u (right_mem_Icc.2 hu.1))
    rw [e1, e3] at k; rw [e2, e4] at k'; linarith
  have hle : 𝓝[<] z ≤ 𝓝[Icc a b] z := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [Ico_mem_nhdsLT hza] with u hu using ⟨hu.1, hu.2.le.trans hz.2⟩
  haveI : (𝓝[<] z).NeBot := inferInstance
  have h3 := ge_of_tendsto ((hf z hz).mono_left hle) (by filter_upwards [Ico_mem_nhdsLT hza] with u hu using hge u hu)
  have h3 : rd (V (γ a)) + tm (V (γ a)) ≤ rd (V (γ z)) + tm (V (γ z)) := h3
  linarith

/-- A developed value of a point of the closed future (past) cone is the straight image of a future (past) causal vector. -/
theorem exists_vector {z : Susp S} {q : KAmb 2} (hq : B.IsVDevVal (-1) z q) (b : Bool) (hV : CausCone b (V z)) : ∃ w : 𝕄, CausCone b w ∧ q = kStraight (-1) w := by
  rcases hq with ⟨hn, a, ha, hz, rfl⟩ | ⟨-, rfl⟩
  swap
  · refine ⟨0, ?_, (kStraight_zero _).symm⟩
    have h00 : Causal.Flat.IsFutureCausal (0 : 𝕄) := ⟨le_rfl, by simp [Causal.Flat.minkQ]⟩
    cases b
    · show Causal.Flat.IsFutureCausal (-(0 : 𝕄)); rw [neg_zero]; exact h00
    · exact h00
  obtain ⟨k1, k2⟩ := LiftedSingularHSStructure.mem_kConeChart_source_iff.1 hz
  have hv := LiftedSingularHSStructure.isRad_radial (ω := ω) ha k1 k2
  refine ⟨a.radial z, ?_, a.coe_kConeChart _ z⟩
  have hQ : Causal.Flat.minkQ (a.radial z) ≤ 0 := by
    rw [← B.valQ_eq hv, ← h.quad]
    cases b
    · have := hV.2; rwa [Causal.Flat.minkQ_neg] at this
    · exact hV.2
  have h2 : ∃ b', CausCone b' (a.radial z) := by
    rcases minkQ_pos_or_isFutureCausal_or_neg (a.radial z) with h3 | h3 | h3
    · exact absurd hQ (not_le.2 h3)
    · exact ⟨true, h3⟩
    · exact ⟨false, h3⟩
  obtain ⟨b', hb'⟩ := h2
  have h3 := h.sign b' z (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨k1, (hv.causCone_iff h.rays b').1 hb'⟩)
  cases b <;> cases b'
  · exact hb'
  · have h4 : 0 ≤ -(V z).1 := hV.1
    simp only [leafSign, cond_true] at h3; linarith
  · have h4 : 0 ≤ (V z).1 := hV.1
    simp only [leafSign, cond_false] at h3; linarith
  · exact hb'

/-- **The clause at the vertex holds for every causal curve of `e(Σ)`**, `|t| < π/2`. -/
theorem kle_of_vertex [CompactSpace S] (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hC : ∀ s ∈ Icc a b, |tm (V (γ s))| < Real.pi / 2)
    (h0 : γ a ∈ (Susp.O : Set (Susp S)) ∨ γ b ∈ (Susp.O : Set (Susp S))) {q₁ q₂ : KAmb 2} (hq₁ : B.IsVDevVal (-1) (γ a) q₁)
    (hq₂ : B.IsVDevVal (-1) (γ b) q₂) : KLe (-1) q₁ q₂ := by
  have hOq : ∀ {z q}, z ∈ (Susp.O : Set (Susp S)) → B.IsVDevVal (-1) z q → q = kBase 2 := fun hz hq => by
    rcases hq with ⟨hn, -⟩ | ⟨-, e⟩
    · exact absurd (Or.inl hz) hn
    · exact e
  have e0 : ∀ w : 𝕄, kBase 2 = kStraight (-1) ((0 : ℝ) • w) := fun w => by rw [zero_smul, kStraight_zero]
  rcases h0 with h0 | h0
  · rw [hOq h0 hq₁]
    have h1 := h.fut_stay hγ ha hab.le hb hC (by rw [h.vertex h0, tm_zero, rd_zero])
    obtain ⟨w, hw, rfl⟩ := h.exists_vector hq₂ true (isFutureCausal_of_rd_le h1 (abs_lt.1 (hC b (right_mem_Icc.2 hab.le))).2)
    have := kle_kStraight_smul (show Causal.Flat.IsFutureCausal w from hw) (t₁ := 0) (t₂ := 1) one_pos (by norm_num)
    rwa [← e0, one_smul] at this
  · rw [hOq h0 hq₂]
    have h1 := h.past_stay hγ ha hab.le hb hC (by rw [h.vertex h0, tm_zero, rd_zero, neg_zero])
    obtain ⟨w, hw, rfl⟩ := h.exists_vector hq₁ false (isFutureCausal_neg_of_rd_le h1 (abs_lt.1 (hC a (left_mem_Icc.2 hab.le))).1)
    have := kle_kStraight_smul (show Causal.Flat.IsFutureCausal (-w) from hw) (t₁ := -1) (t₂ := 0) (by norm_num) (by norm_num)
    rwa [← e0, smul_neg, neg_smul, one_smul, neg_neg] at this

end IsModel

end Vertex

end GX.SurgeryAnyCollision
