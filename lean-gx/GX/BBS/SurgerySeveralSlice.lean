import GX.BBS.SurgeryAnyReading
import GX.BBS.SurgeryAnyAttach
import GX.BBS.ConeSliceSmooth
import GX.BBS.SurgerySlab
import GX.Lorentz.SmoothSlices

/-!
# A surface just before a point of a particle, and the slice of a collision under its vertex

Research target `T-gx-surgery-several-particles` (`roadmap/roadmap.toml`), first file of four, for `thm:surgery` and `thm:freedom` of `lectures/particles/13-anti-de-sitter.tex`. No ledger label is claimed. 0 `sorry`.

> For the surface, let `S₋` be the lower one of the two surfaces […] moved a little to the future. We replace its disc in `I⁻(p)` by a space-like disc of `I⁻(o)` with the same boundary. (proof of `thm:freedom`)

This file makes the two surfaces, one in the spacetime `M` of a particle and one in the cone `e(Σ)` of a collision, and the gluing of a tube of `e(Σ)`.

## Main declarations (namespace `GX.SurgerySeveral`)

* `exists_surfaces_before`, `IsSurfaceBefore`, **the surface `Z` just before `p`**. `M` is globally hyperbolic without collision, `p` a point of a particle. In one tube of `p` (`IsDoubleTube`: the future and the past of `p` are its two closed cones), there is for every small `d` a smooth Cauchy surface of `M`, equal to `{t = -d}` in the tube, without a point after `p`, and
  what is after it and before `p` is in the tube. `IsDoubleTube.exists_near`: its disc in the past of `p` is as near to `p` as one wants.
* `exists_slices`, `IsSlice`, **the slice under the vertex**. For every causally regular sphere `Σ` of elliptic angle `θ` there is a model of `e(Σ)` outside both cones (`GX.SurgeryAnyCollision.IsModel` with both signs), and for every small `d` a smooth space-like surface `E ∖ F`, equal to `{t = -d}` outside both cones: `E` is what is not before it and `F`
  what is after it, a causal curve crosses it in one direction only, also through the vertex, and what is not before it in the closed past cone is a compact part of the tube.
* `exists_reading_of_frame`: the conical collar of the key lemma (`GX.AnnulusCollar`, `GX.ConeSlice.IsFrame`) is a reading of `e(Σ)` outside both open cones, so that `GX.SurgeryAnyCollision.exists_model` gives a time function near the whole cone.
* `locCross_slice`; `CrossStep`, `LocCross`, `cross_of_loc`: to cross in one direction only, near a parameter and then on an interval.
* `exists_glued`, `IsGlued`: a tube of `e(Σ)` glued to a spacetime along any open part of the tube. `offCones`, `exists_place_off`: `M` less both closed cones of `p`, and the place of `e(Σ)` in it.

## The proof

*The slice.* The library has it (`GX.ConeSlice.slice`, smooth in `GX.ConeSliceSmooth`): a graph `t = -F(σ)` in the collar, and the points at a fixed distance of the vertex in the past cone. In the collar `t + F(σ)` increases along the causal curves, since `|F'| < 1`; in the past cone the distance to the vertex decreases (`GX.SurgeryAnyCollision.locStep_coneTime`,
also along the lines). Near the vertex everything is after the slice.
*The surface before `p`.* `GX.SmoothSlices.exists_smooth_flat_cylinders_of_isTopCauchySurfaceFor`, from a Cauchy surface through `p`. A causal curve which comes to `p` is in its past cone, or it was before the floor of the tube (`past_dichotomy`), and the floor is before the surface.

## Hypothesis checklist

| the target | here |
|---|---|
| « the spacetime of a particle » | ✓ `IsParticleStructure`, a Cauchy surface of record, any angles; ⚠ Hausdorff and second countable (DEC-338 (a)) |
| « any scattering of total angle `Θ` » | ✓ `Σ` a causally regular sphere whose circles of light have an elliptic holonomy of angle `θ` (or a central one) |
| « smooth » | ✓ `C^∞` off the lines |

## SCOPE (disclosed)

* **(a)** `Z` is not any given Cauchy surface before `p`, but one near `p` and flat there. For a given surface far in the past, the past cone of `p` between the surface and `p` need not be a cone of the model.
* **(b)** `IsSlice` does not say that the part of the slice in the past cone is a disc; `GX.ConeSlice.IsConeSlice` says it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. `exists_past_tube` follows `GX.SurgeryAnyCollision.exists_cone_tube`, `exists_glued` and `exists_place_off` follow `exists_attached` and `exists_place` there, `cross_of_loc` follows `GX.CollisionGlue.step_of_loc`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice GX.SliceFlat
open GX.SingularChartStructure GX.CylindricalRetract GX.CauchySmoothing GX.CollisionGlue GX.CollisionCauchy GX.ConeValue GX.InextensibleCurves
open GX.ConeSlice GX.ConeSliceSmooth GX.AnnulusCollar GX.SmoothGraph GX.RadialGraph GX.SurgeryAnyCollision
open GX.AnnulusNormalForm (leafSign leafSign_sq)

namespace GX.SurgerySeveral

universe u v

local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A collar of the key lemma is a reading of `e(Σ)` outside both cones -/

section Collar

open GX.AnnulusIso (IsRegularSphere)

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} [hθ0 : Fact (0 < θ)] {N K : Set S}
  {P : S × ℝ≥0 → ParticleSpace θ} {T : ℝ} {Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)}

theorem leafSign_true : leafSign true = 1 := rfl
theorem leafSign_false : leafSign false = -1 := rfl

omit hθ0 in
/-- A point of a ray is the point over its vector. -/
theorem coords_of_ray {a b : ℝ} {φ : AddCircle θ} {r : ℝ≥0} {w : ParticleSpace θ} (h : IsRayPt 0 a b φ r w) (hw : |w.1| < Real.pi) {v : 𝕄} (h1 : v.1 = a) (h2 : ‖v.2‖ = b) :
    w.1 = tm ((r : ℝ) • v) ∧ rad w.2 = rd ((r : ℝ) • v) := by
  obtain ⟨k1, k2, k3⟩ := adsConeLift_ray r v
  obtain ⟨h3, h4, h5, -⟩ := h
  rw [h1, h2] at k1 k2 k3
  have hπ := Real.pi_pos
  have e : rad w.2 = rd ((r : ℝ) • v) := by
    have t1 : Real.tan (rad w.2) = Real.tan (rd ((r : ℝ) • v)) := h5.trans k3.symm
    have i1 := Real.arctan_tan (x := rad w.2) (by linarith [rad_nonneg w.2]) (rad_lt w.2)
    have i2 := Real.arctan_tan (x := rd ((r : ℝ) • v)) (by linarith [rd_nonneg ((r : ℝ) • v)]) (Real.arctan_lt_pi_div_two _)
    rw [← i1, ← i2, t1]
  refine ⟨?_, e⟩
  have c1 : Real.cos w.1 = Real.cos (tm ((r : ℝ) • v)) := by
    rw [sub_zero, e] at h3; exact h3.trans k1.symm
  have c2 : Real.sin w.1 = Real.sin (tm ((r : ℝ) • v)) := by
    rw [sub_zero, e] at h4; exact h4.trans k2.symm
  have t1 := abs_lt.1 hw
  have t2 := abs_lt.1 (abs_tm_lt_pi ((r : ℝ) • v))
  have h6 := Real.Angle.cos_sin_inj c1 c2
  have h7 := congrArg Real.Angle.toReal h6
  rwa [Real.Angle.toReal_coe_eq_self_iff.2 ⟨t1.1, t1.2.le⟩, Real.Angle.toReal_coe_eq_self_iff.2 ⟨t2.1, t2.2.le⟩] at h7

/-- **A collar of the key lemma is a reading of `e(Σ)` outside both open cones.** -/
theorem exists_reading_of_frame (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hω : B.IsRayDir ω) (hf : IsFrame B 0 ω N K P T) (e1 : Θ.source = suspCone N)
    (e2 : ∀ q ∈ N, ∀ r, 0 < r → Θ (Susp.mk (q, r)) = P (q, r)) (e3 : (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ) : ∃ a : S → ℝ, IsReading B ω univ N a Θ := by
  classical
  have hr : ∀ q : S, ∃ (a b : ℝ) (φ : AddCircle θ), q ∈ N → 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ ∀ r : ℝ≥0, IsRayPt 0 a b φ r (P (q, r)) := fun q => by
    by_cases hq : q ∈ N
    · obtain ⟨a, b, φ, h⟩ := hf.ray q hq; exact ⟨a, b, φ, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hq⟩
  choose a b φ hab using hr
  have hst : ∀ q ∈ N, ∀ r, |(P (q, r)).1| < Real.pi := fun q hq r => by simpa using hf.strip q hq r
  have hquad : ∀ q ∈ N, quad B ω q = b q ^ 2 - a q ^ 2 := fun q hq => by
    have h1 := ((hab q hq).2.2 1).1
    have h2 := hf.value q hq 1
    have h3 : 0 < Real.cos (rad (P (q, 1)).2) := cos_rad_pos _
    rw [h1, mul_div_cancel_left₀ _ h3.ne'] at h2
    have h4 := kStrX_strictAnti.injective h2
    rw [quad]
    simp only [NNReal.coe_one, one_pow, mul_one] at h4
    linarith
  have hsin : ∀ q ∈ N, Real.sin (P (q, 1)).1 = Real.cos (rad (P (q, 1)).2) * kStrM (-quad B ω q) * a q := fun q hq => by
    have h1 := ((hab q hq).2.2 1).2.1
    rw [hquad q hq]
    simp only [NNReal.coe_one, one_pow, mul_one, sub_zero] at h1
    rw [h1, neg_sub, mul_assoc]
  have hPc : ContinuousOn (fun q => P (q, 1)) N := hf.cont.comp (Continuous.prodMk_left 1).continuousOn fun q hq => ⟨hq, trivial⟩
  have hac : ContinuousOn a N := by
    have h1 : ContinuousOn (fun q => Real.sin (P (q, 1)).1 / (Real.cos (rad (P (q, 1)).2) * kStrM (-quad B ω q))) N := by
      refine (Real.continuous_sin.comp_continuousOn (continuous_fst.comp_continuousOn hPc)).div
        ((Real.continuous_cos.comp_continuousOn (continuous_rad.comp_continuousOn (continuous_snd.comp_continuousOn hPc))).mul ((continuous_kStrM.comp (continuous_quad hB hω).neg).continuousOn)) fun q _ => ?_
      exact (mul_pos (cos_rad_pos _) (kStrM_pos _)).ne'
    refine h1.congr fun q hq => ?_
    show a q = _ / _
    rw [hsin q hq, mul_div_cancel_left₀]
    exact (mul_pos (cos_rad_pos _) (kStrM_pos _)).ne'
  have ha0 : ∀ q ∈ N, quad B ω q = 0 → a q ≠ 0 := fun q hq h0 ha => by
    have h1 := hquad q hq
    rw [h0, ha] at h1
    have h2 : b q = 0 := by nlinarith
    exact (hab q hq).2.1.elim (fun h => h ha) fun h => h h2
  have hsg : ∀ c, ∀ q ∈ B.toSingular.hypPart c, q ∈ N → 0 < leafSign c * a q := fun c q hqc hq => by
    have h1 := (hf.side q hq 1 one_pos c).2 hqc
    rw [sub_zero] at h1
    have h2 : 0 < leafSign c * (P (q, 1)).1 := (rad_nonneg _).trans_lt h1
    have h3 := abs_lt.1 (hst q hq 1)
    have h4 : 0 < leafSign c * Real.sin (P (q, 1)).1 := by
      cases c
      · rw [leafSign_false] at h2 ⊢
        simp only [neg_mul, one_mul, neg_pos] at h2 ⊢
        exact Real.sin_neg_of_neg_of_neg_pi_lt h2 h3.1
      · rw [leafSign_true, one_mul] at h2 ⊢
        exact Real.sin_pos_of_pos_of_lt_pi h2 h3.2
    rw [hsin q hq, mul_left_comm] at h4
    exact (mul_pos_iff_of_pos_left (mul_pos (cos_rad_pos _) (kStrM_pos _))).1 h4
  refine ⟨a, hf.isOpen, e3, e1, hac, fun q hq => ?_, ha0, fun q hq => ?_, fun c q hqc hq => ?_, fun z hz => ?_, fun w hw hwt => ?_⟩
  · obtain ⟨c, hc⟩ := hf.cover q fun h => hq (hf.subset h)
    exact ⟨c, trivial, hc⟩
  · rw [hquad q hq]; nlinarith [sq_nonneg (b q)]
  · by_cases hq0 : quad B ω q < 0
    · exact hsg c q (mem_hypPart_of_causPart hω hqc hq0) hq
    rw [GX.SurgerySlab.causPart_eq_closure hA] at hqc
    have hle : 0 ≤ leafSign c * a q := by
      have h1 : ContinuousAt (fun q => leafSign c * a q) q := continuousAt_const.mul (hac.continuousAt (hf.isOpen.mem_nhds hq))
      by_contra hn
      obtain ⟨q', ⟨h2, h3⟩, h4⟩ := mem_closure_iff_nhds.1 hqc _ (inter_mem (h1 (Iio_mem_nhds (not_le.1 hn))) (hf.isOpen.mem_nhds hq))
      exact absurd (hsg c q' h4 h3) (not_lt.2 (le_of_lt h2))
    have hq1 : quad B ω q = 0 := by
      refine le_antisymm ?_ (not_lt.1 hq0)
      refine closure_minimal (s := B.toSingular.hypPart c) (t := {y | quad B ω y ≤ 0}) (fun y hy => ((quad_neg_iff hω y).2 ⟨c, hy⟩).le) (isClosed_le (continuous_quad hB hω) continuous_const) hqc
    refine lt_of_le_of_ne hle (Ne.symm (mul_ne_zero ?_ (ha0 q hq hq1)))
    cases c <;> simp [leafSign]
  · obtain ⟨⟨q, r⟩, rfl⟩ := Susp.mk_surjective z
    rw [e1] at hz
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    have hr0 : 0 < r := h1
    rw [Susp.dir_mk_of_pos hr0] at h2 ⊢
    rw [e2 q h2 r hr0]
    show _ = tm ((r : ℝ) • _) ∧ _ = rd ((r : ℝ) • _)
    refine coords_of_ray ((hab q h2).2.2 r) (hst q h2 r) rfl ?_
    show ‖EuclideanSpace.single 0 (√(a q ^ 2 + quad B ω q))‖ = _
    rw [PiLp.norm_single, Real.norm_of_nonneg (Real.sqrt_nonneg _), hquad q h2, add_sub_cancel, Real.sqrt_sq (hab q h2).1]
  · by_cases h1 : T * Real.sin |w.1| < Real.sin (rad w.2)
    · obtain ⟨q, hq, r, hr0, h2⟩ := hf.reach w (by rw [sub_zero]; exact hw.le) (by rwa [sub_zero])
      refine absurd ?_ hwt
      rw [← h2, ← e2 q hq r hr0]
      refine Θ.map_source ?_
      rw [e1]; exact (LiftedSingularHSStructure.mem_suspCone_iff).2 ⟨hr0, by rwa [Susp.dir_mk_of_pos hr0]⟩
    push Not at h1
    rcases eq_or_ne w.1 0 with h0 | h0
    · left
      rw [h0, abs_zero, Real.sin_zero, mul_zero] at h1
      have h2 : rad w.2 = 0 := by
        by_contra hn
        have h3 : 0 < rad w.2 := lt_of_le_of_ne (rad_nonneg _) (Ne.symm hn)
        exact absurd (Real.sin_pos_of_pos_of_lt_pi h3 (by linarith [rad_lt w.2, Real.pi_pos])) (not_lt.2 h1)
      exact Prod.ext h0 (rad_eq_zero.1 h2)
    · right
      have h3 : 0 < |w.1| := abs_pos.2 h0
      have h4 : 0 < Real.sin |w.1| := Real.sin_pos_of_pos_of_lt_pi h3 (by linarith [Real.pi_pos])
      have h5 : Real.sin (rad w.2) < Real.sin |w.1| := h1.trans_lt (by nlinarith [hf.T_lt])
      have h6 : rad w.2 < |w.1| := (Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [rad_nonneg w.2, Real.pi_pos], (rad_lt w.2).le⟩ ⟨by linarith, hw.le⟩).1 h5
      rcases lt_or_gt_of_ne h0 with h7 | h7
      · exact ⟨false, trivial, by rw [abs_of_neg h7] at h6; simpa [leafSign] using h6⟩
      · exact ⟨true, trivial, by rw [abs_of_pos h7] at h6; simpa [leafSign] using h6⟩

end Collar

/-! ## 2. Crossing a surface in one direction only -/

section Cross

variable {X : Type*} {E F : Set X} {γ : ℝ → X}

/-- Between `s₁` and `s₂` the point does not move, or it is in `F` at `s₂` if it is in `E` at `s₁`: for `E` what is not before a surface and `F` what is after it. -/
def CrossStep (E F : Set X) (γ : ℝ → X) (s₁ s₂ : ℝ) : Prop := γ s₁ = γ s₂ ∨ (γ s₁ ∈ E → γ s₂ ∈ F)

theorem CrossStep.trans (hFE : F ⊆ E) {a b c : ℝ} (h1 : CrossStep E F γ a b) (h2 : CrossStep E F γ b c) : CrossStep E F γ a c := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr fun h => h2 (h1 ▸ h)
  · exact Or.inr fun h => h2 ▸ h1 h
  · exact Or.inr fun h => h2 (hFE (h1 h))

/-- The same near a parameter. -/
def LocCross (E F : Set X) (γ : ℝ → X) (s : ℝ) : Prop := ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ ≤ s₂ → CrossStep E F γ s₁ s₂

theorem cross_of_loc (hFE : F ⊆ E) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (h : ∀ s ∈ Icc a b, LocCross E F γ s) : CrossStep E F γ a b := by
  choose! ε hε hw using h
  obtain ⟨t, h0, hm, ⟨m, hm1⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab (c := fun i : Icc a b => Subtype.val ⁻¹' Ioo (i - ε i) (i + ε i : ℝ))
    (fun i => isOpen_Ioo.preimage continuous_subtype_val) (fun z _ => mem_iUnion.2 ⟨z, by constructor <;> linarith [hε z z.2]⟩)
  have key : ∀ n, CrossStep E F γ (t 0) (t n) := fun n => by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      obtain ⟨i, hi⟩ := hc n
      have hle := hm (Nat.le_succ n)
      have hu : ∀ z : Icc a b, (z : ℝ) ∈ Icc (0 : ℝ) 1 := fun z => ⟨ha.trans z.2.1, z.2.2.trans hb⟩
      exact ih.trans hFE (hw i i.2 _ ⟨hi (left_mem_Icc.2 hle), hu _⟩ _ ⟨hi (right_mem_Icc.2 hle), hu _⟩ hle)
  have := key m
  rwa [h0, hm1 m le_rfl] at this

/-- Where a function steps, and decides of both sets, the surface is crossed in one direction only. -/
theorem LocCross.of_locStep {f : X → ℝ} {k s : ℝ} {O : Set X} (h : LocStep f γ s) (hO : ∃ ε > 0, ∀ u ∈ parWin s ε, γ u ∈ O) (hE : ∀ x ∈ O, x ∈ E → k ≤ f x) (hF : ∀ x ∈ O, k < f x → x ∈ F) : LocCross E F γ s := by
  obtain ⟨ε, hε, h1⟩ := h
  obtain ⟨ε', hε', h2⟩ := hO
  have hm : ∀ u ∈ parWin s (min ε ε'), u ∈ parWin s ε ∧ u ∈ parWin s ε' := fun u hu =>
    ⟨⟨⟨by linarith [hu.1.1, min_le_left ε ε'], by linarith [hu.1.2, min_le_left ε ε']⟩, hu.2⟩, ⟨⟨by linarith [hu.1.1, min_le_right ε ε'], by linarith [hu.1.2, min_le_right ε ε']⟩, hu.2⟩⟩
  refine ⟨min ε ε', lt_min hε hε', fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  rcases h1 s₁ (hm s₁ h₁).1 s₂ (hm s₂ h₂).1 h12 with h3 | h3
  · exact Or.inl h3
  · exact Or.inr fun h4 => hF _ (h2 s₂ (hm s₂ h₂).2) ((hE _ (h2 s₁ (hm s₁ h₁).2) h4).trans_lt h3)

variable [TopologicalSpace X]

theorem LocCross.of_mem {s : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hs : s ∈ Icc (0 : ℝ) 1) (hF : IsOpen F) (h : γ s ∈ F) : LocCross E F γ s := by
  obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ hs (hF.mem_nhds h)
  exact ⟨ε, hε, fun _ _ s₂ h₂ _ => Or.inr fun _ => hw s₂ h₂⟩

theorem LocCross.of_notMem {s : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hs : s ∈ Icc (0 : ℝ) 1) (hE : IsClosed E) (h : γ s ∉ E) : LocCross E F γ s := by
  obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ hs (hE.isOpen_compl.mem_nhds h)
  exact ⟨ε, hε, fun s₁ h₁ _ _ _ => Or.inr fun h3 => absurd h3 (hw s₁ h₁)⟩

end Cross

/-! ## 3. The lower slice of `e(Σ)` is crossed in one direction only -/

section Sides

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} {N K : Set S}
  {P : S × ℝ≥0 → ParticleSpace θ} {T c δ σ₁ σ₂ R : ℝ} {F : ℝ → ℝ} {q : S} {r : ℝ≥0} {l : ℝ → ℝ → Prop} {Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)}

/-- **What is not before the lower slice of `e(Σ)`**, for `l` the relation `≤`, and what is after it, for `<`. -/
def since (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (N K : Set S) (P : S × ℝ≥0 → ParticleSpace θ) (c : ℝ) (F : ℝ → ℝ) (l : ℝ → ℝ → Prop) : Set (Susp S) :=
  {z | ∃ q r, z = Susp.mk (q, r) ∧ ((q ∈ N ∧ l (-(P (q, r)).1) (F (rad (P (q, r)).2))) ∨ (q ∉ K ∧ (q ∈ B.toSingular.hypPart true ∨ l (dst B ω (Susp.mk (q, r))) c)))}

variable (hf : IsFrame B 0 ω N K P T) (hω : B.IsRayDir ω) (hc : IsCut T c δ σ₁ σ₂ R F)
include hf hω hc

theorem since_compat (hl : l = (· < ·) ∨ l = (· ≤ ·)) (hq : q ∈ N) (hqK : q ∉ K) (r : ℝ≥0) :
    l (-(P (q, r)).1) (F (rad (P (q, r)).2)) ↔ q ∈ B.toSingular.hypPart true ∨ l (dst B ω (Susp.mk (q, r))) c := by
  obtain ⟨b, hb⟩ := hf.cover q hqK
  obtain ⟨h1, h2, -⟩ := hf.compare hω hc hq hqK r
  have h3 := (hf.abs_eq hq hb r).1
  rw [sub_zero] at h1 h2 h3
  cases b
  · have hnt : q ∉ B.toSingular.hypPart true := fun h => by have := hypPart_unique h hb; simp at this
    rw [leafSign_false, neg_mul, one_mul] at h3
    rw [h3] at h1 h2
    rcases hl with rfl | rfl
    · simp only [hnt, false_or]; exact h1
    · simp only [hnt, false_or, le_iff_lt_or_eq, h1, h2]
  · rw [leafSign_true, one_mul] at h3
    have h4 : 0 ≤ (P (q, r)).1 := h3 ▸ abs_nonneg _
    have h5 := hc.F_pos (rad_nonneg (P (q, r)).2)
    refine ⟨fun _ => Or.inl hb, fun _ => ?_⟩
    rcases hl with rfl | rfl
    · show _ < _; linarith
    · show _ ≤ _; linarith

omit hω in
theorem since_zero (hl : l = (· < ·) ∨ l = (· ≤ ·)) : (∀ q ∈ N, l (-(P (q, 0)).1) (F (rad (P (q, 0)).2))) ∧ l (dst B ω (Susp.mk (q, 0))) c := by
  have h1 := hc.c_pos
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [hf.zero q hq, rad_eq_zero.2 rfl, hc.F_zero]
    rcases hl with rfl | rfl
    · simpa using h1
    · simpa using h1.le
  · rw [dst_zero]
    rcases hl with rfl | rfl
    · exact h1
    · exact h1.le

theorem mem_since_of_mem (hl : l = (· < ·) ∨ l = (· ≤ ·)) (hq : q ∈ N) : Susp.mk (q, r) ∈ since B ω N K P c F l ↔ l (-(P (q, r)).1) (F (rad (P (q, r)).2)) := by
  constructor
  · rintro ⟨q', r', h, h'⟩
    rcases eq_zero_or_pos r with rfl | hr
    · exact (since_zero (q := q) hf hc hl).1 q hq
    obtain ⟨rfl, rfl⟩ := mk_injective_dir hr h
    rcases h' with h' | ⟨h1, h2⟩
    · exact h'.2
    · exact (since_compat hf hω hc hl hq h1 _).2 h2
  · intro h
    exact ⟨q, r, rfl, Or.inl ⟨hq, h⟩⟩

theorem mem_since_of_notMem (hl : l = (· < ·) ∨ l = (· ≤ ·)) (hq : q ∉ K) :
    Susp.mk (q, r) ∈ since B ω N K P c F l ↔ q ∈ B.toSingular.hypPart true ∨ l (dst B ω (Susp.mk (q, r))) c := by
  constructor
  · rintro ⟨q', r', h, h'⟩
    rcases eq_zero_or_pos r with rfl | hr
    · exact Or.inr (since_zero (q := q) hf hc hl).2
    obtain ⟨rfl, rfl⟩ := mk_injective_dir hr h
    rcases h' with h' | ⟨h1, h2⟩
    · exact (since_compat hf hω hc hl h'.1 hq _).1 h'.2
    · exact h2
  · intro h
    exact ⟨q, r, rfl, Or.inr ⟨hq, h⟩⟩

theorem isOpen_after [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) : IsOpen (since B ω N K P c F (· < ·)) := by
  rw [← (Susp.isQuotientMap_mk_of_compactSpace (S := S)).isOpen_preimage]
  have hFc := hc.profile.contDiff.continuous
  have e : (Susp.mk ⁻¹' since B ω N K P c F (· < ·)) = ((N ×ˢ univ) ∩ P ⁻¹' {w | -w.1 < F (rad w.2)}) ∪ (Kᶜ ×ˢ univ ∩ ((B.toSingular.hypPart true ×ˢ univ) ∪ {p | dst B ω (Susp.mk p) < c})) := by
    ext ⟨q, r⟩
    simp only [mem_compl_iff, mem_preimage, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true, mem_setOf_eq]
    constructor
    · intro h
      rcases N_or hf q with hq | hq
      · exact Or.inl ⟨hq, (mem_since_of_mem hf hω hc (Or.inl rfl) hq).1 h⟩
      · exact Or.inr ⟨hq, (mem_since_of_notMem hf hω hc (Or.inl rfl) hq).1 h⟩
    · rintro (⟨hq, h⟩ | ⟨hq, h⟩)
      · exact (mem_since_of_mem hf hω hc (Or.inl rfl) hq).2 h
      · exact (mem_since_of_notMem hf hω hc (Or.inl rfl) hq).2 h
  rw [e]
  exact (hf.cont.isOpen_inter_preimage (hf.isOpen.prod isOpen_univ) (isOpen_lt (by fun_prop) (hFc.comp (continuous_rad.comp continuous_snd)))).union
    ((hf.isClosed.isOpen_compl.prod isOpen_univ).inter (((B.toSingular.isOpen_hypPart _).prod isOpen_univ).union (isOpen_lt (continuous_dst hB hω) continuous_const)))

theorem isClosed_since [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) : IsClosed (since B ω N K P c F (· ≤ ·)) := by
  rw [← (Susp.isQuotientMap_mk_of_compactSpace (S := S)).isClosed_preimage, ← isOpen_compl_iff]
  have hFc := hc.profile.contDiff.continuous
  have e : (Susp.mk ⁻¹' since B ω N K P c F (· ≤ ·))ᶜ = ((N ×ˢ univ) ∩ P ⁻¹' {w | F (rad w.2) < -w.1}) ∪ (Kᶜ ×ˢ univ ∩ ((B.toSingular.hypPart false ×ˢ univ) ∩ {p | c < dst B ω (Susp.mk p)})) := by
    ext ⟨q, r⟩
    simp only [mem_compl_iff, mem_preimage, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true, mem_setOf_eq]
    constructor
    · intro h
      rcases N_or hf q with hq | hq
      · exact Or.inl ⟨hq, not_le.1 fun h' => h ((mem_since_of_mem hf hω hc (Or.inr rfl) hq).2 h')⟩
      · rw [mem_since_of_notMem hf hω hc (Or.inr rfl) hq, not_or, not_le] at h
        obtain ⟨b, hb⟩ := hf.cover q hq
        cases b
        · exact Or.inr ⟨hq, hb, h.2⟩
        · exact absurd hb h.1
    · rintro (⟨hq, h⟩ | ⟨hq, h1, h2⟩) h'
      · exact not_le.2 h ((mem_since_of_mem hf hω hc (Or.inr rfl) hq).1 h')
      · rcases (mem_since_of_notMem hf hω hc (Or.inr rfl) hq).1 h' with h | h
        · have := hypPart_unique h h1; simp at this
        · exact not_le.2 h2 h
  rw [e]
  exact (hf.cont.isOpen_inter_preimage (hf.isOpen.prod isOpen_univ) (isOpen_lt (hFc.comp (continuous_rad.comp continuous_snd)) (by fun_prop))).union
    ((hf.isClosed.isOpen_compl.prod isOpen_univ).inter (((B.toSingular.isOpen_hypPart _).prod isOpen_univ).inter (isOpen_lt continuous_const (continuous_dst hB hω))))

omit hf hω hc in
theorem after_subset_since : since B ω N K P c F (· < ·) ⊆ since B ω N K P c F (· ≤ ·) := by
  rintro _ ⟨q, r, rfl, h | h⟩
  · exact ⟨q, r, rfl, Or.inl ⟨h.1, le_of_lt h.2⟩⟩
  · exact ⟨q, r, rfl, Or.inr ⟨h.1, h.2.imp id le_of_lt⟩⟩

/-- The slice is what is neither before nor after it. -/
theorem mem_slice_iff {z : Susp S} : z ∈ slice B 0 ω N K P c F false ↔ z ∈ since B ω N K P c F (· ≤ ·) ∧ z ∉ since B ω N K P c F (· < ·) := by
  obtain ⟨⟨q, r⟩, rfl⟩ := Susp.mk_surjective z
  rcases N_or hf q with hq | hq
  · rw [mem_slice_of_mem hf hω hc hq, mem_since_of_mem hf hω hc (Or.inr rfl) hq, mem_since_of_mem hf hω hc (Or.inl rfl) hq, leafSign_false, sub_zero, neg_mul, one_mul]
    exact ⟨fun h => ⟨h.le, h.not_lt⟩, fun h => le_antisymm h.1 (not_lt.1 h.2)⟩
  · rw [mem_slice_of_notMem hf hω hc hq, mem_since_of_notMem hf hω hc (Or.inr rfl) hq, mem_since_of_notMem hf hω hc (Or.inl rfl) hq]
    obtain ⟨b, hb⟩ := hf.cover q hq
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inr h2.le, ?_⟩
      rintro (h | h)
      · have := hypPart_unique h h1; simp at this
      · exact h2.not_lt h
    · rintro ⟨h1, h2⟩
      rw [not_or] at h2
      have h3 : b = false := by cases b; exacts [rfl, absurd hb h2.1]
      exact ⟨h3 ▸ hb, le_antisymm (h1.resolve_left h2.1) (not_lt.1 h2.2)⟩

omit hf hω hc in
theorem profile_strict (hF : ContDiff ℝ 1 F) (h : ∀ σ, |deriv F σ| < 1) {a b : ℝ} (hab : a ≠ b) : |F a - F b| < |a - b| := by
  wlog hlt : a < b generalizing a b with H
  · rw [abs_sub_comm (F a), abs_sub_comm a]; exact H hab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  obtain ⟨x, -, hx⟩ := exists_deriv_eq_slope F hlt hF.continuous.continuousOn (hF.differentiable one_ne_zero).differentiableOn
  have h1 := h x
  rw [hx, abs_div, div_lt_one (abs_pos.2 (by linarith))] at h1
  rwa [abs_sub_comm (F a), abs_sub_comm a]

/-- **The lower slice of `e(Σ)` is crossed in one direction only** by the causal curves, at the vertex too. -/
theorem locCross_slice [Fact (0 < θ)] [CompactSpace S] [T2Space S] (hB : IsLiftedSingularHSSurface S B) (ht : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.singPiece (hypPiece b)) (e1 : Θ.source = suspCone N)
    (e2 : ∀ q ∈ N, ∀ r, 0 < r → Θ (Susp.mk (q, r)) = P (q, r)) (e3 : (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ) {γ : ℝ → Susp S} (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : LocCross (since B ω N K P c F (· ≤ ·)) (since B ω N K P c F (· < ·)) γ s := by
  by_cases h1 : γ s ∈ since B ω N K P c F (· < ·)
  · exact LocCross.of_mem hγ.1 hs (isOpen_after hf hω hc hB) h1
  by_cases h2 : γ s ∈ since B ω N K P c F (· ≤ ·)
  swap
  · exact LocCross.of_notMem hγ.1 hs (isClosed_since hf hω hc hB) h2
  obtain ⟨q, r, hqr, hr, h3⟩ := (mem_slice_iff hf hω hc).2 ⟨h2, h1⟩
  have hmem : ∀ {H : Set S} {q : S} {r : ℝ≥0}, 0 < r → (Susp.mk (q, r) ∈ suspCone H ↔ q ∈ H) := fun hr => mem_suspCone_mk hr
  by_cases hq : q ∈ N
  · have hsN : γ s ∈ Θ.source := by rw [e1, hqr]; exact (hmem hr).2 hq
    have hst : LocStep (fun z => (Θ z).1 + F (rad (Θ z).2)) γ s := by
      obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ.1 hs (Θ.open_source.mem_nhds hsN)
      refine ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
      rcases h12.eq_or_lt with e | h12
      · exact Or.inl (by rw [e])
      have hin : ∀ u ∈ Icc s₁ s₂, γ u ∈ Θ.source := fun u hu => hw u (parWin_ordConnected h₁ h₂ hu)
      have k1 := dist_le_of_isCurve_sub e3 hγ h₁.2.1 h12 h₂.2.2 hin
      have k2 : |rad (Θ (γ s₁)).2 - rad (Θ (γ s₂)).2| ≤ dist (Θ (γ s₁)).2 (Θ (γ s₂)).2 := by
        rw [abs_le]
        have := rad_le_add_dist (Θ (γ s₁)).2 (Θ (γ s₂)).2
        have := rad_le_add_dist (Θ (γ s₂)).2 (Θ (γ s₁)).2
        rw [dist_comm] at this
        constructor <;> linarith
      rcases (dist_nonneg.trans k1).eq_or_lt with e | e
      · exact Or.inl (Θ.injOn (hw s₁ h₁) (hw s₂ h₂) (Prod.ext (by linarith) (dist_le_zero.1 (k1.trans e.symm.le))))
      · refine Or.inr ?_
        show (Θ (γ s₁)).1 + F _ < (Θ (γ s₂)).1 + F _
        by_cases hrr : rad (Θ (γ s₁)).2 = rad (Θ (γ s₂)).2
        · rw [hrr]; linarith
        · have k3 := profile_strict hc.profile.contDiff hc.profile.abs_deriv_lt hrr
          have := le_abs_self (F (rad (Θ (γ s₁)).2) - F (rad (Θ (γ s₂)).2))
          linarith
    have hP : ∀ x ∈ suspCone N, ∃ q r, x = Susp.mk (q, r) ∧ q ∈ N ∧ Θ x = P (q, r) := by
      rintro _ ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩
      exact ⟨q, r, rfl, hq, e2 q hq r hr⟩
    refine LocCross.of_locStep (O := suspCone N) (k := 0) hst (exists_parWin_mapsTo hγ.1 hs ((SurgeryKey.isOpen_suspCone hf.isOpen).mem_nhds (by rwa [← e1]))) (fun x hx hxE => ?_) fun x hx hxF => ?_
    · obtain ⟨q, r, rfl, hq, e⟩ := hP x hx
      have := (mem_since_of_mem hf hω hc (Or.inr rfl) hq).1 hxE
      rw [e]; linarith
    · obtain ⟨q, r, rfl, hq, e⟩ := hP x hx
      refine (mem_since_of_mem hf hω hc (Or.inl rfl) hq).2 ?_
      rw [e] at hxF; linarith
  · obtain ⟨hqK, hqf, hd⟩ := h3.resolve_left fun h => hq h.1
    have hcR : c < Real.pi / 2 := by linarith [hc.c_lt, hc.lt_R, hc.R_lt]
    have hX : ∀ z ∈ suspCone (B.toSingular.hypPart false), dst B ω z ≤ c → 0 < kStrX (-1 * B.valQ ω z) := fun z hz h => by
      have h5 := cos_coneDist (valQ_neg hω hz).le
      rw [neg_one_mul, ← h5]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [coneDist_nonneg (B.valQ ω z), Real.pi_pos], lt_of_le_of_lt h hcR⟩
    have hzc : γ s ∈ conePart B ω false := by
      have h4 : γ s ∈ suspCone (B.toSingular.hypPart false) := by rw [hqr]; exact (hmem hr).2 hqf
      exact ⟨h4, hX _ h4 (by rw [hqr]; exact hd.le)⟩
    have hst := locStep_coneTime (lam := 1) hω hB ht le_rfl hγ hs hzc
    have hO : IsOpen (conePart B ω false ∩ suspCone Kᶜ) := (isOpen_conePart hB hω false).inter (SurgeryKey.isOpen_suspCone hf.isClosed.isOpen_compl)
    have hdir : ∀ x ∈ conePart B ω false ∩ suspCone Kᶜ, ∀ {l : ℝ → ℝ → Prop}, (l = (· < ·) ∨ l = (· ≤ ·)) → (x ∈ since B ω N K P c F l ↔ l (dst B ω x) c) := by
      rintro _ ⟨hx, ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩⟩ l hl
      rw [mem_since_of_notMem hf hω hc hl hq]
      have h5 := (hmem hr).1 hx.1
      exact ⟨fun h => h.resolve_left fun h6 => by have := hypPart_unique h6 h5; simp at this, Or.inr⟩
    -- the time of the cone and the distance decide of each other
    have hcmp : ∀ x ∈ conePart B ω false, ∀ y ∈ conePart B ω false, coneTime B ω false 1 x < coneTime B ω false 1 y → dst B ω y < dst B ω x := fun x hx y hy h => by
      have qx := valQ_neg hω hx.1
      have qy := valQ_neg hω hy.1
      refine coneDist_lt_coneDist qx ?_
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with e | e
      · simp only [coneTime, e] at h; exact lt_irrefl _ h
      · exact absurd h (not_lt.2 (coneTime_lt (b := false) le_rfl qy.le qx.le hy.2 hx.2 (by simpa using e)).le)
    obtain ⟨ε, hε, k1⟩ := hst
    obtain ⟨ε', hε', k2⟩ := exists_parWin_mapsTo hγ.1 hs (hO.mem_nhds ⟨hzc, by rw [hqr]; exact (hmem hr).2 hqK⟩)
    have hm : ∀ u ∈ parWin s (min ε ε'), u ∈ parWin s ε ∧ u ∈ parWin s ε' := fun u hu =>
      ⟨⟨⟨by linarith [hu.1.1, min_le_left ε ε'], by linarith [hu.1.2, min_le_left ε ε']⟩, hu.2⟩, ⟨⟨by linarith [hu.1.1, min_le_right ε ε'], by linarith [hu.1.2, min_le_right ε ε']⟩, hu.2⟩⟩
    refine ⟨min ε ε', lt_min hε hε', fun s₁ h₁ s₂ h₂ h12 => ?_⟩
    have x1 := k2 s₁ (hm s₁ h₁).2
    have x2 := k2 s₂ (hm s₂ h₂).2
    rcases k1 s₁ (hm s₁ h₁).1 s₂ (hm s₂ h₂).1 h12 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr fun h4 => (hdir _ x2 (Or.inl rfl)).2 ((hcmp _ x1.1 _ x2.1 h3).trans_le ((hdir _ x1 (Or.inr rfl)).1 h4))

end Sides

/-! ## 4. A Cauchy surface just before `p`, flat near the past cone of `p` -/

section Before

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M} {ρ : ℝ}

/-- **What is before `p` is in its past cone, or before the floor of the cylinder.** -/
theorem past_dichotomy [T2Space M] (hC : C.toPrecausality = A.precausality) (hψ : A.IsIso (particleStructure θ) ψ) (hp : p ∈ ψ.source) (h0 : ψ p = (0, apex)) (hρ : 0 < ρ) (hρπ : ρ < Real.pi / 2)
    (hρt : {w : ParticleSpace θ | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ} ⊆ ψ.target) {x : M} (hxp : C.le ⊤ x p) :
    (x ∈ ψ.source ∧ |(ψ x).1| < ρ ∧ rad (ψ x).2 ≤ -(ψ x).1) ∨ ∃ w : ParticleSpace θ, w.1 = -ρ ∧ rad w.2 ≤ ρ ∧ C.le ⊤ x (ψ.symm w) := by
  obtain ⟨γ, hγ, -, g0, g1⟩ := (GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle (-1)) (isLocTrans_kle_of_nonpos (by norm_num))).1 ((le_iff_of_toPrecausality hC _ _ _).1 hxp)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrad0 : rad (apex : SphHemiCone θ) = 0 := rad_eq_zero.2 rfl
  -- as long as the curve is in the chart it is in the cone
  have hcone : ∀ s ∈ Icc (0 : ℝ) 1, (∀ u ∈ Icc s 1, γ u ∈ ψ.source) → rad (ψ (γ s)).2 ≤ -(ψ (γ s)).1 := fun s hs hin => by
    rcases hs.2.eq_or_lt with e | e
    · rw [e, g1, h0, hrad0, neg_zero]
    · have k1 := dist_le_of_isCurve_sub hψ hγ hs.1 e le_rfl hin
      have k2 := rad_le_add_dist (ψ (γ 1)).2 (ψ (γ s)).2
      rw [g1, h0, hrad0, dist_comm] at k2
      rw [g1, h0] at k1
      have k1 : dist (ψ (γ s)).2 (apex : SphHemiCone θ) ≤ 0 - (ψ (γ s)).1 := k1
      have k2 : rad (ψ (γ s)).2 ≤ 0 + dist (ψ (γ s)).2 (apex : SphHemiCone θ) := k2
      linarith
  set O : Set M := ψ.source ∩ ψ ⁻¹' {w | |w.1| < ρ ∧ rad w.2 < ρ} with hO
  have hOo : IsOpen O := ψ.isOpen_inter_preimage ((isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const))
  have hE : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Oᶜ) := isCompact_Icc.of_isClosed_subset (hγ.1.preimage_isClosed_of_isClosed isClosed_Icc hOo.isClosed_compl) inter_subset_left
  by_cases hemp : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ O
  · have h1 := hcone 0 i0 fun u hu => (hemp u hu).1
    have h2 := hemp 0 i0
    rw [g0] at h1 h2
    exact Or.inl ⟨h2.1, h2.2.1, h1⟩
  right
  push Not at hemp
  obtain ⟨s₀, hs₀, hs₀O⟩ := hemp
  obtain ⟨σ, ⟨hσ, hσO⟩, hmax⟩ := hE.exists_isGreatest ⟨s₀, hs₀, hs₀O⟩
  have hpO : γ 1 ∈ O := by rw [g1]; exact ⟨hp, by rw [mem_preimage, h0]; exact ⟨by rw [abs_zero]; exact hρ, by rw [hrad0]; exact hρ⟩⟩
  have hσ1 : σ < 1 := lt_of_le_of_ne hσ.2 fun e => hσO (e ▸ hpO)
  have hin : ∀ u ∈ Ioc σ 1, γ u ∈ O := fun u hu => by
    by_contra hn
    exact absurd (hmax ⟨⟨hσ.1.trans hu.1.le, hu.2⟩, hn⟩) (not_le.2 hu.1)
  have hF : IsClosed (ψ.symm '' {w : ParticleSpace θ | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ}) := ((InteractionMaximalInstance.isCompact_box hρπ).image_of_continuousOn (ψ.continuousOn_symm.mono hρt)).isClosed
  have hσF : γ σ ∈ ψ.symm '' {w : ParticleSpace θ | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ} := by
    have hle : 𝓝[>] σ ≤ 𝓝[Icc (0 : ℝ) 1] σ := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
      filter_upwards [Ioc_mem_nhdsGT hσ1] with u hu using ⟨hσ.1.trans hu.1.le, hu.2⟩
    haveI : (𝓝[>] σ).NeBot := inferInstance
    refine hF.mem_of_tendsto ((hγ.1 σ hσ).mono_left hle) ?_
    filter_upwards [Ioc_mem_nhdsGT hσ1] with u hu
    obtain ⟨k1, k2, k3⟩ := hin u hu
    exact ⟨ψ (γ u), ⟨le_of_lt k2, le_of_lt k3⟩, ψ.left_inv k1⟩
  obtain ⟨w, hw, hwσ⟩ := hσF
  have hσs : γ σ ∈ ψ.source := by rw [← hwσ]; exact ψ.map_target (hρt hw)
  have hψσ : ψ (γ σ) = w := by rw [← hwσ, ψ.right_inv (hρt hw)]
  have h3 := hcone σ hσ fun u hu => by
    rcases hu.1.eq_or_lt with e | e
    · rw [← e]; exact hσs
    · exact (hin u ⟨e, hu.2⟩).1
  rw [hψσ] at h3
  refine ⟨w, ?_, hw.2, ?_⟩
  · refine le_antisymm ?_ (neg_le_of_abs_le hw.1)
    by_contra hn
    push Not at hn
    have h5 : |w.1| < ρ := by rw [abs_of_nonpos (by linarith [rad_nonneg w.2])]; linarith
    exact hσO ⟨hσs, by rw [mem_preimage, hψσ]; exact ⟨h5, by linarith⟩⟩
  · rw [hwσ, ← g0]; exact le_of_curve hC hγ le_rfl hσ.1 hσ.2

/-- **In a small tube the past of `p` is its closed cone.** -/
theorem exists_past_tube [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hG : A.IsGloballyHyperbolicFor C) (hψ : A.IsIso (particleStructure θ) ψ) (hp : p ∈ ψ.source) (h0 : ψ p = (0, apex)) :
    ∃ r₀ > 0, ∀ x ∈ ψ.source, |(ψ x).1| ≤ r₀ → rad (ψ x).2 ≤ r₀ → (C.le ⊤ x p ↔ rad (ψ x).2 ≤ -(ψ x).1) := by
  obtain ⟨τ, t1, t2, -, -, -, -, t7⟩ := GX.SmoothTimeFunction.bbsprop_ghtime hA hG
  have hC : C.toPrecausality = A.precausality := (t7 0).1.1
  have hτc : Continuous τ := t1.1.continuous
  have hpt : ((0 : ℝ), (apex : SphHemiCone θ)) ∈ ψ.target := h0 ▸ ψ.map_source hp
  obtain ⟨ρ, hρ, hρπ, hρt⟩ := exists_cyl (ψ.open_target.mem_nhds hpt)
  have hrad0 : rad (apex : SphHemiCone θ) = 0 := rad_eq_zero.2 rfl
  -- the floor
  set Λ : Set (ParticleSpace θ) := {w | w.1 = -ρ ∧ rad w.2 ≤ ρ} with hΛ
  have hΛs : Λ ⊆ {w | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ} := fun w hw => ⟨by rw [hw.1, abs_neg, abs_of_pos hρ], hw.2⟩
  have hΛc : IsCompact Λ := (InteractionMaximalInstance.isCompact_box hρπ).of_isClosed_subset ((isClosed_eq continuous_fst continuous_const).inter (isClosed_le (continuous_rad.comp continuous_snd) continuous_const)) hΛs
  have hΛτ : ∀ w ∈ Λ, τ (ψ.symm w) < τ p := fun w hw => by
    refine t2 _ _ (le_of_cone hC hψ hp h0 hρt hw.1.ge (by rw [hw.1, neg_neg]; exact hw.2)).1 fun e => ?_
    have h1 := ψ.right_inv (hρt (hΛs hw))
    rw [e, h0] at h1
    have h2 : w.1 = 0 := (congrArg Prod.fst h1).symm
    rw [hw.1] at h2; linarith
  obtain ⟨m, hm, hmΛ⟩ : ∃ m, m < τ p ∧ ∀ w ∈ Λ, τ (ψ.symm w) ≤ m := by
    have hcont : ContinuousOn (fun w => τ (ψ.symm w)) Λ := hτc.comp_continuousOn (ψ.continuousOn_symm.mono (hΛs.trans hρt))
    have hne : Λ.Nonempty := ⟨(-ρ, apex), rfl, by show rad apex ≤ ρ; rw [hrad0]; exact hρ.le⟩
    obtain ⟨w₀, hw₀, hmax⟩ := hΛc.exists_isMaxOn hne hcont
    exact ⟨_, hΛτ w₀ hw₀, fun w hw => hmax hw⟩
  obtain ⟨r₁, hr₁, -, h1⟩ := exists_cyl (O := ψ.symm ⁻¹' {x | m < τ x}) ((ψ.continuousAt_symm hpt).preimage_mem_nhds ((isOpen_lt continuous_const hτc).mem_nhds (by
    rw [← h0, ψ.left_inv hp]; exact hm)))
  refine ⟨min ρ r₁, lt_min hρ hr₁, fun x hx hx1 hx2 => ⟨fun hpx => ?_, fun hcone => ?_⟩⟩
  swap
  · have := (le_of_cone hC hψ hp h0 hρt (w := ψ x) (neg_le_of_abs_le (hx1.trans (min_le_left _ _))) hcone).1
    rwa [ψ.left_inv hx] at this
  have hτx : m < τ x := by
    have := h1 (show ψ x ∈ _ from ⟨hx1.trans (min_le_right _ _), hx2.trans (min_le_right _ _)⟩)
    rw [mem_preimage, ψ.left_inv hx] at this; exact this
  rcases past_dichotomy hC hψ hp h0 hρ hρπ hρt hpx with h | ⟨w, h2, h3, h4⟩
  · exact h.2.2
  · exfalso
    have h5 := hmΛ w ⟨h2, h3⟩
    have h6 : τ x ≤ τ (ψ.symm w) := by
      by_cases e : x = ψ.symm w
      · rw [← e]
      · exact (t2 _ _ h4 e).le
    linarith

/-- **A tube of `p` in which both its future and its past are its closed cones.** -/
structure IsDoubleTube (A : SingularKStructure (-1) M) (C : Causal.Causality M) (ψ : OpenPartialHomeomorph M (ParticleSpace θ)) (p : M) (r₀ : ℝ) : Prop extends IsConeTube A C ψ p r₀ where
  past : ∀ x ∈ ψ.source, |(ψ x).1| ≤ r₀ → rad (ψ x).2 ≤ r₀ → (C.le ⊤ x p ↔ rad (ψ x).2 ≤ -(ψ x).1)

/-- **A Cauchy surface just before `p`**: smooth, flat in the tube, `{t = -d}`, no point of it after `p`; and what is after it and before `p` is in the tube. -/
structure IsSurfaceBefore (A : SingularKStructure (-1) M) (C : Causal.Causality M) (ψ : OpenPartialHomeomorph M (ParticleSpace θ)) (p : M) (r₀ d : ℝ) (Z : Set M) : Prop where
  cauchy : IsSmoothCauchySurfaceFor A C Z
  pos : 0 < d ∧ d < r₀
  flat : ∀ w : ParticleSpace θ, |w.1| ≤ r₀ → rad w.2 ≤ r₀ → (ψ.symm w ∈ Z ↔ w.1 = -d)
  before : ∀ z ∈ Z, ¬ C.le ⊤ p z
  cone : ∀ z ∈ Z, ∀ x, C.le ⊤ z x → C.le ⊤ x p → x ∈ ψ.source ∧ |(ψ x).1| < r₀ ∧ rad (ψ x).2 ≤ -(ψ x).1

theorem IsDoubleTube.mono {r₀ r₁ : ℝ} (h : IsDoubleTube A C ψ p r₀) (h0 : 0 < r₁) (h1 : r₁ ≤ r₀) : IsDoubleTube A C ψ p r₁ :=
  ⟨⟨h.iso, h.mem, h.zero, ⟨h0, h1.trans_lt h.small.2⟩, fun _ hw => h.target ⟨hw.1.trans h1, hw.2.trans h1⟩, fun x hx h2 h3 => h.cone x hx (h2.trans h1) (h3.trans h1)⟩,
    fun x hx h2 h3 => h.past x hx (h2.trans h1) (h3.trans h1)⟩

/-- The disc of such a surface in the past of `p` is near `p`, when `d` is small. -/
theorem IsDoubleTube.exists_near {r₀ : ℝ} (hT : IsDoubleTube A C ψ p r₀) {O : Set M} (hO : O ∈ 𝓝 p) : ∃ d₁ > 0, ∀ d ≤ d₁, ∀ Z, IsSurfaceBefore A C ψ p r₀ d Z → ∀ z ∈ Z, C.le ⊤ z p → z ∈ O := by
  have hpt : ((0 : ℝ), (apex : SphHemiCone θ)) ∈ ψ.target := hT.zero ▸ ψ.map_source hT.mem
  obtain ⟨ρ, hρ, -, h1⟩ := exists_cyl (O := ψ.symm ⁻¹' O) ((ψ.continuousAt_symm hpt).preimage_mem_nhds (by rw [← hT.zero, ψ.left_inv hT.mem]; exact hO))
  refine ⟨ρ, hρ, fun d hd Z hb z hz hzp => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hb.cone z hz z (C.le_refl trivial) hzp
  have k4 : (ψ z).1 = -d := (hb.flat (ψ z) k2.le (by linarith [neg_le_abs (ψ z).1])).1 (by rw [ψ.left_inv k1]; exact hz)
  have k5 : ψ z ∈ ψ.symm ⁻¹' O := h1 ⟨by rw [k4, abs_neg, abs_of_pos hb.pos.1]; exact hd, by rw [k4] at k3; linarith⟩
  rw [mem_preimage, ψ.left_inv k1] at k5; exact k5

/-- **Cauchy surfaces as near to `p` as one wants, flat in one tube.** -/
theorem exists_surfaces_before [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hG : A.IsGloballyHyperbolicFor C) {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0) (hθ : Γ.coneAngle = θ) :
    ∃ (ψ : OpenPartialHomeomorph M (ParticleSpace θ)) (r₀ : ℝ), IsDoubleTube A C ψ p r₀ ∧ ∃ r₁ > 0, ∀ d, 0 < d → d < r₁ → ∃ Z, IsSurfaceBefore A C ψ p r₀ d Z := by
  obtain ⟨ψ, hp, -, h0, hψ⟩ := ParticleChart.exists_isIso_particle hv hQ hθ univ_mem 0
  obtain ⟨r₀, a1, a2, a3, a4⟩ := exists_cone_tube hA hG hψ hp h0
  obtain ⟨r₀', b1, b2⟩ := exists_past_tube hA hG hψ hp h0
  obtain ⟨τ, t1, t2, -, -, -, -, t7⟩ := GX.SmoothTimeFunction.bbsprop_ghtime hA hG
  have hcaus : C.IsCausal := fun x y h1 h2 => by
    by_contra hn
    exact absurd (t2 x y h1 hn) (not_lt.2 (t2 y x h2 (Ne.symm hn)).le)
  have hC : C.toPrecausality = A.precausality := (t7 0).1.1
  obtain ⟨H, ρ, r₁, -, c2, -, -, c5, c6, c7, c8⟩ := GX.SmoothSlices.exists_smooth_flat_cylinders_of_isTopCauchySurfaceFor (S₀ := τ ⁻¹' {τ p}) (O := univ) (N := univ) hA (isTopCauchySurfaceFor_of_record (t7 (τ p)).1) hψ ⟨Homeomorph.refl _⟩ rfl hp h0
    isOpen_univ (subset_univ _) univ_mem
  have hρ : 0 < ρ := c5.1
  set R := min (min r₀ r₀') (ρ / 2) with hR
  have hR1 : R ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hR2 : R ≤ r₀' := (min_le_left _ _).trans (min_le_right _ _)
  have hR3 : R ≤ ρ / 2 := min_le_right _ _
  have hR0 : 0 < R := lt_min (lt_min a1 b1) (by linarith)
  have hT : IsDoubleTube A C ψ p R := ⟨⟨hψ, hp, h0, ⟨hR0, hR1.trans_lt a2⟩, fun w hw => a3 ⟨hw.1.trans hR1, hw.2.trans hR1⟩, fun x hx h2 h3 => a4 x hx (h2.trans hR1) (h3.trans hR1)⟩,
    fun x hx h2 h3 => b2 x hx (h2.trans hR2) (h3.trans hR2)⟩
  refine ⟨ψ, R, hT, min r₁ R, lt_min c6 hR0, fun d hd hdr => ?_⟩
  have hd1 : d < r₁ := hdr.trans_le (min_le_left _ _)
  have hdR : d < R := hdr.trans_le (min_le_right _ _)
  obtain ⟨-, Sm, Sp, d1, -, d3, d4⟩ := c8 d r₁ hd hd1 le_rfl
  have hflat : ∀ w : ParticleSpace θ, |w.1| ≤ R → rad w.2 ≤ R → (ψ.symm w ∈ Sm ↔ w.1 = -d) := fun w h1 h2 => by
    have h3 : w ∈ Metric.ball (ψ p) ρ := by
      rw [h0, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_apex]
      exact max_lt (by linarith) (by linarith)
    rw [d4.slices.graph_past w h3, zero_sub]
  have hac : C.IsAcausal Sm := d1.1.2.2.2.1
  refine ⟨Sm, d1, ⟨hd, hdR⟩, hflat, fun z hz hpz => ?_, fun z hz x hzx hxp => ?_⟩
  · obtain ⟨q, hq, hqp⟩ := (d3.mid_subset c2).1
    have h1 := C.le_of_lt hqp
    have h2 := hac q hq z hz (C.le_trans h1 hpz)
    subst h2
    have h3 := hcaus h1 hpz
    have h4 := (hflat (0, apex) (by rw [abs_zero]; exact hR0.le) (by rw [show rad ((0 : ℝ), (apex : SphHemiCone θ)).2 = 0 from rad_eq_zero.2 rfl]; exact hR0.le)).1 (by rw [← h0, ψ.left_inv hp, ← h3]; exact hq)
    have h4 : (0 : ℝ) = -d := h4
    linarith
  · rcases past_dichotomy hC hψ hp h0 hR0 hT.small.2 hT.target hxp with h | ⟨w, h2, h3, h4⟩
    · exact h
    exfalso
    obtain ⟨t, y⟩ := w
    change t = -R at h2
    subst h2
    change rad y ≤ R at h3
    have hv := GX.CylindricalCaps.lt_vertical ((ParticleChart.isStaticChart_of_isIso hψ).iso C hC) y (t₀ := -R) (t₁ := -d) (by linarith) fun τ hτ => hT.target ⟨abs_le.2 ⟨hτ.1, by linarith [hτ.2]⟩, h3⟩
    have h5 := C.le_of_lt hv
    have h6 : ψ.symm (-d, y) ∈ Sm := (hflat (-d, y) (by rw [abs_neg, abs_of_pos hd]; exact hdR.le) h3).2 rfl
    have h7 := hac z hz _ h6 (C.le_trans hzx (C.le_trans h4 h5))
    have h8 := hcaus h5 (h7 ▸ C.le_trans hzx h4)
    have h9 := (hflat (-R, y) (by rw [abs_neg, abs_of_pos hR0]) h3).1 (h8 ▸ h6)
    have h9 : -R = -d := h9
    linarith

end Before

/-! ## 5. Gluing a tube of `e(Σ)` along any open part of it -/

section Glue

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} [hθ0 : Fact (0 < θ)] {β : Set Bool}
  {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {δ r : ℝ} {N : Type u} [TopologicalSpace N] {A : SingularKStructure (-1) N} {Φ : OpenPartialHomeomorph (Susp S) N}

/-- **The tube of `e(Σ)` is glued to `N` along the source of `Φ`**, in `X`. -/
structure IsGlued {X : Type*} [TopologicalSpace X] (A : SingularKStructure (-1) N) (B : LiftedSingularHSStructure S) (V : Susp S → 𝕄) (δ r : ℝ) (Φ : OpenPartialHomeomorph (Susp S) N)
    (Ax : SingularKStructure (-1) X) (i : N → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X) : Prop where
  spacetime : IsSingularAdSSpacetime X Ax
  countable : SecondCountableTopology X
  emb : A.IsIsometricEmbedding Ax i
  iso : (B.kSuspStructure (-1)).IsIso Ax K
  source : K.source = tube V δ r
  cover : ∀ x, x ∈ range i ∨ x ∈ K.target
  glue : ∀ z ∈ Φ.source, K z = i (Φ z)
  mem_iff : ∀ z ∈ K.source, K z ∈ range i ↔ z ∈ Φ.source
  vertex : ∀ z ∈ (Susp.O : Set (Susp S)), K z = p₀
  interaction : Ax.IsInteraction p₀

theorem mem_tube_vertex (h : IsModel B ω β J V) (hpos : 0 < δ ∧ δ ≤ r ∧ r < Real.pi / 2) {z : Susp S} (hz : z ∈ (Susp.O : Set (Susp S))) : z ∈ tube V δ r :=
  ⟨by rw [h.vertex hz, tm_zero, abs_zero]; exact hpos.1, by rw [h.vertex hz, rd_zero]; exact hpos.1.trans_le hpos.2.1⟩

/-- **The gluing exists**, as soon as the closed smaller tubes give closed sets of `N`: this is what makes it Hausdorff. -/
theorem exists_glued [T2Space N] [SecondCountableTopology N] [Nonempty S] (hN : IsSingularAdSSpacetime N A) (hB : IsLiftedSingularHSSurface S B) (hS : Nonempty (S ≃ₜ Sph2)) (h : IsModel B ω β J V)
    (hI : ∀ x ∈ (Susp.O : Set (Susp S)), (B.kSuspStructure (-1)).IsInteraction x) (hpos : 0 < δ ∧ δ ≤ r ∧ r < Real.pi / 2) (hΦ : (B.kSuspStructure (-1)).IsIso A Φ) (hsub : Φ.source ⊆ tube V δ r)
    (hcl : ∀ δ' < δ, ∀ r' < r, IsClosed (Φ '' {z | z ∈ Φ.source ∧ |tm (V z)| ≤ δ' ∧ rd (V z) ≤ r'})) (hne : Φ.source.Nonempty) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (Ax : SingularKStructure (-1) X) (i : N → X) (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X), IsGlued A B V δ r Φ Ax i K p₀ := by
  haveI : CompactSpace S := hS.some.symm.compactSpace
  have hE := LiftedSingularHSStructure.isSingularKSpacetime (-1) hB hS.some
  haveI : T2Space (Susp S) := hE.1.t2Space
  let C₀ : Opens (Susp S) := ⟨tube V δ r, isOpen_tube h⟩
  let W : Opens (Susp S) := ⟨Φ.source, Φ.open_source⟩
  have hWC : W ≤ C₀ := fun z hz => hsub hz
  obtain ⟨o⟩ : Nonempty (Susp.O : Set (Susp S)) := ⟨⟨Susp.mk (Classical.arbitrary S, 0), rfl⟩⟩
  have hOC : ∀ x ∈ (Susp.O : Set (Susp S)), x ∈ C₀ := fun x hx => mem_tube_vertex h hpos hx
  haveI : Nonempty C₀ := ⟨⟨_, hOC _ o.2⟩⟩
  haveI : Nonempty W := by obtain ⟨z, hz⟩ := hne; exact ⟨⟨z, hz⟩⟩
  have h₁ : ((B.kSuspStructure (-1)).restrictOpens W).IsIsoEmbedding A fun y : W => Φ y := by
    have k1 := isIsoEmbedding_restrict hΦ (W := W) (V := ⊤) subset_rfl fun _ _ => trivial
    exact k1.comp (A.isIsoEmbedding_restrictOpens_val ⊤ (h := ⟨⟨Φ (Classical.arbitrary W), trivial⟩⟩))
  have h₂ := (B.kSuspStructure (-1)).isIsoEmbedding_opensIncl hWC
  set j₁ : W → N := fun z => Φ z with hj₁
  have i₁ := h₁.isOpenEmbedding.injective
  have i₂ := h₂.isOpenEmbedding.injective
  have hc1 := continuous_tm.comp (h.continuous.comp (continuous_subtype_val (p := (· ∈ C₀))))
  have hc2 := continuous_rd.comp (h.continuous.comp (continuous_subtype_val (p := (· ∈ C₀))))
  -- Hausdorff
  have hT : T2Space (Causal.Gluing j₁ (opensIncl hWC)) := by
    refine (Causal.Gluing.t2Space_iff h₁.isOpenEmbedding h₂.isOpenEmbedding).2 ⟨inferInstance, inferInstance, ?_⟩
    rw [← closure_subset_iff_isClosed]
    rintro ⟨a, b⟩ hab
    obtain ⟨hb1, hb2⟩ : |tm (V b)| < δ ∧ rd (V b) < r := b.2
    obtain ⟨δ', hδ1, hδ2⟩ := exists_between hb1
    obtain ⟨r', hr1, hr2⟩ := exists_between hb2
    have hNo : IsOpen {q : N × C₀ | |tm (V q.2)| < δ' ∧ rd (V q.2) < r'} :=
      (isOpen_lt (hc1.comp continuous_snd).abs continuous_const).inter (isOpen_lt (hc2.comp continuous_snd) continuous_const)
    have ha : a ∈ Φ '' {z | z ∈ Φ.source ∧ |tm (V z)| ≤ δ' ∧ rd (V z) ≤ r'} := by
      have k1 := hNo.inter_closure ⟨show ((a, b) : N × C₀) ∈ _ from ⟨hδ1, hr1⟩, hab⟩
      have k2 : ({q : N × C₀ | |tm (V q.2)| < δ' ∧ rd (V q.2) < r'} ∩ Causal.Gluing.graph j₁ (opensIncl hWC)) ⊆ (fun q : N × C₀ => q.1) ⁻¹' (Φ '' {z | z ∈ Φ.source ∧ |tm (V z)| ≤ δ' ∧ rd (V z) ≤ r'}) := by
        rintro _ ⟨⟨k3, k4⟩, w, rfl⟩
        exact ⟨w, ⟨w.2, le_of_lt k3, le_of_lt k4⟩, rfl⟩
      exact closure_minimal k2 ((hcl δ' hδ2 r' hr2).preimage continuous_fst) k1
    obtain ⟨z, ⟨hz, -, -⟩, hza⟩ := ha
    let w₀ : W := ⟨z, hz⟩
    have hw₀ : j₁ w₀ = a := hza
    have hwb : opensIncl hWC w₀ = b := by
      by_contra hne
      obtain ⟨O₁, O₂, hO₁, hO₂, k1, k2, hd⟩ := t2_separation hne
      have k3 : j₁ '' (opensIncl hWC ⁻¹' O₁) ∈ 𝓝 a := by
        rw [← hw₀]
        exact (h₁.isOpenEmbedding.isOpenMap _ (hO₁.preimage h₂.isOpenEmbedding.continuous)).mem_nhds ⟨w₀, k1, rfl⟩
      obtain ⟨_, ⟨⟨w₁, k4, k5⟩, k6⟩, w₂, rfl⟩ := mem_closure_iff_nhds.1 hab _ (prod_mem_nhds k3 (hO₂.mem_nhds k2))
      obtain rfl := i₁ k5
      exact disjoint_left.1 hd k4 k6
    exact ⟨w₀, Prod.ext hw₀ hwb⟩
  haveI : Nonempty N := ⟨j₁ (Classical.arbitrary W)⟩
  set Ax := GX.SingularChartStructure.glue h₁ h₂ with hAx
  have hI₂ : ((B.kSuspStructure (-1)).restrictOpens C₀).IsIso Ax _ := SingularChartStructure.isIso_glue_ι₂ h₁ h₂
  obtain ⟨K, K1, K2, K3, K4⟩ := exists_reading (N := C₀) inferInstance (isIsoEmbedding_glue_ι₂ h₁ h₂)
  refine ⟨_, inferInstance, Ax, Causal.Gluing.ι₁ j₁ (opensIncl hWC), K, K o, ?_, ?_, isIsoEmbedding_glue_ι₁ h₁ h₂, K4, K1, fun x => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · exact isSingularKSpacetime_glue h₁ h₂ hT hN (hE.restrictOpens C₀)
  · haveI : SecondCountableTopology (Susp S) := (suspHomeoR3 hS.some).secondCountableTopology
    have e₁ := (isIsoEmbedding_glue_ι₁ h₁ h₂).isOpenEmbedding
    have e₂ := (isIsoEmbedding_glue_ι₂ h₁ h₂).isOpenEmbedding
    let U : Bool → Set (Causal.Gluing j₁ (opensIncl hWC)) := fun b => if b then range (Causal.Gluing.ι₁ j₁ (opensIncl hWC)) else range (Causal.Gluing.ι₂ j₁ (opensIncl hWC))
    haveI : ∀ b, SecondCountableTopology (U b) := fun b => by
      cases b
      · exact e₂.isEmbedding.toHomeomorph.symm.secondCountableTopology
      · exact e₁.isEmbedding.toHomeomorph.symm.secondCountableTopology
    refine secondCountableTopology_of_countable_cover (U := U) (fun b => ?_) (eq_univ_of_forall fun x => mem_iUnion.2 ?_)
    · cases b
      exacts [e₂.isOpen_range, e₁.isOpen_range]
    · rcases Causal.Gluing.exists_ι x with ⟨u, rfl⟩ | ⟨c, rfl⟩
      exacts [⟨true, mem_range_self u⟩, ⟨false, mem_range_self c⟩]
  · rcases Causal.Gluing.exists_ι x with ⟨u, rfl⟩ | ⟨c, rfl⟩
    exacts [Or.inl (mem_range_self u), Or.inr (K2 ▸ mem_range_self c)]
  · have e : K z = _ := K3 ⟨z, hWC hz⟩
    rw [e]; exact (Causal.Gluing.ι₁_j₁ (j₁ := j₁) (j₂ := opensIncl hWC) ⟨z, hz⟩).symm
  · have hz' : z ∈ C₀ := by rw [K1] at hz; exact hz
    have e : K z = _ := K3 ⟨z, hz'⟩
    rw [e]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨w, -, k2⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 hu
      have k3 : (w : Susp S) = z := congrArg Subtype.val k2
      rw [← k3]; exact w.2
    · intro hzW
      exact ⟨Φ z, Causal.Gluing.ι₁_j₁ (j₁ := j₁) (j₂ := opensIncl hWC) ⟨z, hzW⟩⟩
  · rw [Susp.eq_of_mem_O hz o.2]
  · refine isInteraction_of_isIso K4 (by rw [K1]; exact hOC _ o.2) (hI _ o.2)

end Glue

/-! ## 6. `M` less both cones of `p`, and the place of `e(Σ)` in it -/

section Off

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M}
  {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {β : Set Bool} {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {r₀ δ r : ℝ}

/-- **`M ∖ (J⁺(p) ∪ J⁻(p))`**, open since `M` is globally hyperbolic. -/
def offCones [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) {Z : Set M} (hZ : A.IsCauchySurfaceFor C Z) (p : M) : Opens M :=
  ⟨{x | C.le ⊤ p x}ᶜ ∩ {x | C.le ⊤ x p}ᶜ, by
    have h1 := GX.CauchyReach.isClosed_Jplus_Jminus (hA.localInputs hZ.1) ⟨hZ.2.2.2.2.1, hZ.2.2.2.2.2⟩ p
    have h2 : {x | C.le ⊤ p x} = C.Jplus ⊤ {p} := by
      ext x; exact ⟨fun h2 => ⟨p, rfl, h2⟩, fun ⟨q, hq, h2⟩ => by rw [mem_singleton_iff.1 hq] at h2; exact h2⟩
    have h3 : {x | C.le ⊤ x p} = C.Jminus ⊤ {p} := by
      ext x; exact ⟨fun h2 => ⟨p, rfl, h2⟩, fun ⟨q, hq, h2⟩ => by rw [mem_singleton_iff.1 hq] at h2; exact h2⟩
    rw [h2, h3]; exact h1.1.isOpen_compl.inter h1.2.isOpen_compl⟩

theorem mem_offCones [T2Space M] [SecondCountableTopology M] {hA : A.IsParticleStructure} {Z : Set M} {hZ : A.IsCauchySurfaceFor C Z} {x : M} : x ∈ offCones hA hZ p ↔ ¬ C.le ⊤ p x ∧ ¬ C.le ⊤ x p := Iff.rfl

theorem IsDoubleTube.mem_off_iff [T2Space M] [SecondCountableTopology M] {hA : A.IsParticleStructure} {Z : Set M} {hZ : A.IsCauchySurfaceFor C Z} (hT : IsDoubleTube A C ψ p r₀) {x : M}
    (hx : x ∈ ψ.source) (h1 : |(ψ x).1| ≤ r₀) (h2 : rad (ψ x).2 ≤ r₀) : x ∈ offCones hA hZ p ↔ |(ψ x).1| < rad (ψ x).2 := by
  rw [mem_offCones, hT.cone x hx h1 h2, hT.past x hx h1 h2, not_le, not_le, abs_lt]
  exact ⟨fun h => ⟨by linarith [h.2], h.1⟩, fun h => ⟨h.2, by linarith [h.1]⟩⟩

theorem le_abs_of_leafSign (b : Bool) (t : ℝ) : leafSign b * t ≤ |t| := by
  cases b
  · rw [leafSign_false, neg_one_mul]; exact neg_le_abs t
  · rw [leafSign_true, one_mul]; exact le_abs_self t

/-- **The place of `e(Σ)` in `M` less both cones.** -/
theorem exists_place_off [T2Space M] [SecondCountableTopology M] [CompactSpace S] {hA : A.IsParticleStructure} {Z : Set M} {hZ : A.IsCauchySurfaceFor C Z} (hT : IsDoubleTube A C ψ p r₀)
    (h : IsModel B ω β J V) (hr : r ≤ r₀) (hδr : δ ≤ r) (hN : Nonempty (offCones hA hZ p)) :
    ∃ Φ : OpenPartialHomeomorph (Susp S) (offCones hA hZ p), (B.kSuspStructure (-1)).IsIso (A.restrictOpens (offCones hA hZ p)) Φ ∧ Φ.source = {z | z ∈ tube V δ r ∧ |tm (V z)| < rd (V z)} ∧
      (∀ δ' < δ, ∀ r' < r, IsClosed (Φ '' {z | z ∈ Φ.source ∧ |tm (V z)| ≤ δ' ∧ rd (V z) ≤ r'})) ∧ (∀ z ∈ Φ.source, z ∈ J.source ∧ ((Φ z : offCones hA hZ p) : M) = ψ.symm (J z)) ∧
      ∀ x : offCones hA hZ p, (x : M) ∈ ψ.source → |(ψ x).1| < δ → rad (ψ x).2 < r → ∃ z ∈ Φ.source, Φ z = x := by
  set N₀ := offCones hA hZ p with hN₀
  let W : Opens (Susp S) := ⟨{z | z ∈ tube V δ r ∧ |tm (V z)| < rd (V z)}, (isOpen_tube h).inter (isOpen_lt (continuous_tm.comp h.continuous).abs (continuous_rd.comp h.continuous))⟩
  have hWJ : ∀ z ∈ W, z ∈ J.source := fun z hz => by
    by_contra hn
    have h1 : |tm (V z)| < rd (V z) := hz.2
    rcases h.rd_lt_of_off hn with h2 | ⟨b, hb, h2⟩
    · rw [h.vertex h2, tm_zero, rd_zero, abs_zero] at h1; exact lt_irrefl _ h1
    · linarith [le_abs_of_leafSign b (tm (V z))]
  have hJt : ∀ z ∈ W, J z ∈ ψ.target ∧ |(J z).1| ≤ r₀ ∧ rad (J z).2 ≤ r₀ := fun z hz => by
    obtain ⟨k1, k2⟩ := h.coord z (hWJ z hz)
    obtain ⟨⟨k3, k4⟩, -⟩ := hz
    have k5 : |(J z).1| ≤ r₀ := by rw [k1]; linarith
    have k6 : rad (J z).2 ≤ r₀ := by rw [k2]; linarith
    exact ⟨hT.target ⟨k5, k6⟩, k5, k6⟩
  have hnot : ∀ z ∈ W, ψ.symm (J z) ∈ N₀ := fun z hz => by
    obtain ⟨k1, k2, k3⟩ := hJt z hz
    obtain ⟨k4, k5⟩ := h.coord z (hWJ z hz)
    rw [hT.mem_off_iff (ψ.map_target k1) (by rw [ψ.right_inv k1]; exact k2) (by rw [ψ.right_inv k1]; exact k3), ψ.right_inv k1, k4, k5]
    exact hz.2
  let F := (J.trans ψ.symm).trans (N₀.openPartialHomeomorphSubtypeCoe hN).symm
  have hsub : ∀ x ∈ N₀, (((N₀.openPartialHomeomorphSubtypeCoe hN).symm x : N₀) : M) = x := fun x hx =>
    (N₀.openPartialHomeomorphSubtypeCoe hN).right_inv (by rw [Opens.openPartialHomeomorphSubtypeCoe_target]; exact hx)
  have hFs : ∀ z ∈ W, z ∈ F.source := fun z hz => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨⟨hWJ z hz, (hJt z hz).1⟩, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]; exact hnot z hz
  have hFi : (B.kSuspStructure (-1)).IsIso (A.restrictOpens N₀) F := (h.iso.trans hT.iso.symm).trans (A.isIso_restrictOpens_incl N₀ hN).symm
  have hsrc : (F.restrOpen W W.isOpen).source = W := by
    rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_eq_right.2 fun z hz => hFs z hz
  have hval : ∀ z ∈ W, ((F z : N₀) : M) = ψ.symm (J z) := fun z hz => hsub _ (hnot z hz)
  -- a point of the tube which is in neither cone is reached
  have hreach : ∀ x : N₀, (x : M) ∈ ψ.source → |(ψ x).1| < δ → rad (ψ x).2 < r → ∃ z ∈ W, F z = x ∧ tm (V z) = (ψ x).1 ∧ rd (V z) = rad (ψ x).2 := fun x hx h1 h2 => by
    have h3 : |(ψ x).1| < rad (ψ x).2 := (hT.mem_off_iff hx (by linarith) (by linarith)).1 x.2
    have h4 : ψ x ∈ J.target := by
      by_contra hn
      rcases h.target (ψ x) (by linarith [hT.small.2]) hn with h5 | ⟨b, hb, h5⟩
      · rw [h5, show rad (apex : SphHemiCone θ) = 0 from rad_eq_zero.2 rfl, abs_zero] at h3; exact lt_irrefl _ h3
      · linarith [le_abs_of_leafSign b (ψ x).1]
    obtain ⟨k1, k2⟩ := h.coord _ (J.map_target h4)
    rw [J.right_inv h4] at k1 k2
    have h5 : J.symm (ψ x) ∈ W := ⟨⟨by rw [← k1]; exact h1, by rw [← k2]; exact h2⟩, by rw [← k1, ← k2]; exact h3⟩
    exact ⟨_, h5, Subtype.ext (by rw [hval _ h5, J.right_inv h4, ψ.left_inv hx]), k1.symm, k2.symm⟩
  refine ⟨F.restrOpen W W.isOpen, isIso_restrOpen hFi W, hsrc, fun δ' hδ' r' hr' => ?_, fun z hz => ?_, fun x h1 h2 h3 => ?_⟩
  · have hK : IsClosed (ψ.symm '' {w : ParticleSpace θ | |w.1| ≤ δ' ∧ rad w.2 ≤ r'}) :=
      ((InteractionMaximalInstance.isCompact_box (by linarith [hT.small.2])).image_of_continuousOn (ψ.continuousOn_symm.mono fun w hw => hT.target ⟨hw.1.trans (by linarith), hw.2.trans (by linarith)⟩)).isClosed
    convert hK.preimage (continuous_subtype_val (p := (· ∈ N₀))) using 1
    ext x
    constructor
    · rintro ⟨z, ⟨hz, k1, k2⟩, rfl⟩
      rw [hsrc] at hz
      obtain ⟨k3, k4⟩ := h.coord z (hWJ z hz)
      exact ⟨J z, ⟨by rw [k3]; exact k1, by rw [k4]; exact k2⟩, (hval z hz).symm⟩
    · rintro ⟨w, ⟨k1, k2⟩, k3⟩
      have hwt : w ∈ ψ.target := hT.target ⟨k1.trans (by linarith), k2.trans (by linarith)⟩
      have e : ψ x = w := by rw [← k3, ψ.right_inv hwt]
      obtain ⟨z, hz, h1, h2, h3⟩ := hreach x (k3 ▸ ψ.map_target hwt) (by rw [e]; linarith) (by rw [e]; linarith)
      exact ⟨z, ⟨by rw [hsrc]; exact hz, by rw [h2, e]; exact k1, by rw [h3, e]; exact k2⟩, h1⟩
  · rw [hsrc] at hz; exact ⟨hWJ z hz, hval z hz⟩
  · obtain ⟨z, hz, k1, -⟩ := hreach x h1 h2 h3
    exact ⟨z, by rw [hsrc]; exact hz, k1⟩

end Off

/-! ## 7. The slice of `e(Σ)`, as it is used -/

section Slice

open GX.AnnulusIso (IsRegularSphere)
open GX.EndsProjective (HasHolonomy)

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {θ : ℝ} {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {r₀ d : ℝ} {E F : Set (Susp S)}

/-- **A surface `E ∖ F` of `e(Σ)` under the vertex**: `E` is what is not before it and `F` what is after it. It is smooth and space-like, crossed in one direction only by the causal curves, it is `{t = -d}` off both cones, the closed future cone is after it,
and what is not before it in the closed past cone is a compact part of the tube. -/
structure IsSlice (B : LiftedSingularHSStructure S) (J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)) (V : Susp S → 𝕄) (r₀ d : ℝ) (E F : Set (Susp S)) : Prop where
  isOpen : IsOpen F
  isClosed : IsClosed E
  subset : F ⊆ E
  cross : ∀ γ, (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ → CrossStep E F γ 0 1
  read : ∀ z ∈ J.source, |tm (V z)| < rd (V z) → (z ∈ E ↔ -d ≤ tm (V z)) ∧ (z ∈ F ↔ -d < tm (V z))
  future : ∀ z, rd (V z) ≤ tm (V z) → z ∈ F
  compact : IsCompact {z | z ∈ E ∧ rd (V z) ≤ -tm (V z)}
  small : ∀ z ∈ E, rd (V z) ≤ -tm (V z) → z ∈ tube V r₀ r₀
  smooth : ∀ z ∈ E \ F, SmoothClausesAt (B.kSuspStructure (-1)) (E \ F) z

theorem smoothClausesAt_of_surface {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {X : Set M} (h : IsSmoothSpacelikeSurface A X) {z : M} (hz : z ∈ X) : SmoothClausesAt A X z :=
  ⟨GX.SlicePushOffSeq.clausesAt_of_isSpacelikeSurface (isSmoothSpacelikeSurface_iff.1 h).1 hz, fun _ => ⟨univ, isOpen_univ, trivial, _, (isSmoothSpacelikeSurface_iff.1 h).2, inter_subset_left, inter_subset_left⟩⟩

variable [hθ0 : Fact (0 < θ)]

/-- **Every causally regular sphere of elliptic angle `θ` has a model outside both cones, with slices `E ∖ F` as near to the vertex as one wants.** -/
theorem exists_slices (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) {T' Hm Hp Cm Cp : Set S} (hP : Thierry.RegularPicture B.toSingular T' Hm Hp Cm Cp) {f : GTilde} (hf : HasHolonomy B.toSingular Cp f)
    (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) :
    ∃ (ω : S → 𝕄) (J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)) (V : Susp S → 𝕄), IsModel B ω univ J V ∧
      ∀ r₀, 0 < r₀ → r₀ < Real.pi / 2 → ∃ d₀ > 0, ∀ d, 0 < d → d < d₀ → ∃ E F, IsSlice B J V r₀ d E F := by
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  haveI : T2Space S := hB.1.t2Space
  have Hr := (hA.annulus hP).1
  haveI : Nonempty S := by obtain ⟨p, -, -⟩ := Hr.region; exact ⟨p⟩
  obtain ⟨ω, hω⟩ := LiftedSingularHSStructure.exists_isRayDir hB
  obtain ⟨-, h0θ, h2⟩ := surgery_key_collar_value hA hP hf he hθ
  set x : Susp S := Susp.mk (Classical.arbitrary S, 0) with hxdef
  have hx : x ∈ (Susp.O : Set (Susp S)) := rfl
  obtain ⟨⟨N, Ψ, hN, hcol, hm, -⟩, -⟩ := h2 B rfl hB x hx 0
  have hne : N.Nonempty := by obtain ⟨p, hp, h3⟩ := Hr.region; exact ⟨p, hN (subset_closure (h3 ▸ mem_connectedComponentIn hp))⟩
  obtain ⟨K, T, hfr⟩ := exists_frame hB hx hne hcol hm hω
  obtain ⟨Θ, e1, -, -, -, e5, e3, -⟩ := hcol.exists_isIso hx hne
  set P : S × ℝ≥0 → ParticleSpace θ := fun p => col Ψ (Susp.mk p) with hPdef
  have e2 : ∀ q ∈ N, ∀ r : ℝ≥0, 0 < r → Θ (Susp.mk (q, r)) = P (q, r) := fun q hq r hr => by
    have h1 : Susp.mk (q, r) ∈ suspCone N := ⟨(q, r), ⟨hq, hr⟩, rfl⟩
    show _ = col Ψ (Susp.mk (q, r))
    rw [col_eq (Or.inr h1)]
    exact e5 ⟨_, Or.inr h1⟩ fun h2 => notMem_suspCone_of_mem_O hx N (h2 ▸ h1)
  obtain ⟨a, hR⟩ := exists_reading_of_frame hB hA hω hfr e1 e2 e3
  obtain ⟨V, D', hD', hDN, -, h⟩ := exists_model hB hω hA.timelike hR
  refine ⟨ω, Θ.restrOpen (suspCone D') hD', V, h, fun r₀ hr₀ hr₀π => ?_⟩
  set J := Θ.restrOpen (suspCone D') hD' with hJ
  have hpos : 0 < r₀ ∧ r₀ ≤ r₀ ∧ r₀ < Real.pi / 2 := ⟨hr₀, le_rfl, hr₀π⟩
  -- the chart `J` and the collar
  have hJP : ∀ q ∈ D', ∀ r : ℝ≥0, 0 < r → (P (q, r)).1 = tm (V (Susp.mk (q, r))) ∧ rad (P (q, r)).2 = rd (V (Susp.mk (q, r))) := fun q hq r hr => by
    have h1 : Susp.mk (q, r) ∈ J.source := by
      rw [hJ, OpenPartialHomeomorph.restrOpen_source, e1]
      exact ⟨(mem_suspCone_mk hr).2 (hDN hq), (mem_suspCone_mk hr).2 hq⟩
    have h2 := h.coord _ h1
    rwa [show J (Susp.mk (q, r)) = P (q, r) from e2 q (hDN hq) r hr] at h2
  have hJs : ∀ q, ∀ r : ℝ≥0, 0 < r → q ∉ D' → ∃ b, q ∈ B.toSingular.hypPart b := fun q r hr hq => by
    have h1 : Susp.mk (q, r) ∉ J.source := fun h1 => by
      rw [hJ, OpenPartialHomeomorph.restrOpen_source] at h1
      exact hq ((mem_suspCone_mk hr).1 h1.2)
    rcases h.off _ h1 with h2 | ⟨b, -, h2⟩
    · exact absurd (show r = 0 from h2) hr.ne'
    · exact ⟨b, (mem_suspCone_mk hr).1 h2⟩
  have hsg : ∀ b q, ∀ r : ℝ≥0, 0 < r → q ∈ B.toSingular.hypPart b → 0 < leafSign b * (V (Susp.mk (q, r))).1 := fun b q r hr hq => h.sign b _ ((mem_suspCone_mk hr).2 (Or.inl hq))
  obtain ⟨c₀, hc₀, r₁, hr₁, hco⟩ := exists_core_subset hB hx hω hfr (O := tube V r₀ r₀) ((isOpen_tube h).mem_nhds (mem_tube_vertex h hpos hx))
  set R := min r₁ 1 with hRdef
  have hRπ : R < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  refine ⟨R, lt_min hr₁ one_pos, fun d hd hdR => ?_⟩
  obtain ⟨c, σ₁, σ₂, F, hcc, hF, hc⟩ := exists_isCut_smooth hfr.T_lt hd hdR hRπ hc₀
  have hcore := hco hc hcc (min_le_left _ _)
  have hlt : ((· < ·) : ℝ → ℝ → Prop) = (· < ·) ∨ ((· < ·) : ℝ → ℝ → Prop) = (· ≤ ·) := Or.inl rfl
  have hle : ((· ≤ ·) : ℝ → ℝ → Prop) = (· < ·) ∨ ((· ≤ ·) : ℝ → ℝ → Prop) = (· ≤ ·) := Or.inr rfl
  have hzero : ∀ q, Susp.mk (q, 0) ∈ since B ω N K P c F (· < ·) := fun q => by
    obtain ⟨k1, k2⟩ := since_zero (q := q) hfr hc hlt
    rcases N_or hfr q with hq | hq
    · exact (mem_since_of_mem hfr hω hc hlt hq).2 (k1 q hq)
    · exact (mem_since_of_notMem hfr hω hc hlt hq).2 (Or.inr k2)
  have hEcore : ∀ z ∈ since B ω N K P c F (· ≤ ·), rd (V z) ≤ -tm (V z) → z ∈ core B 0 ω N K P c R F (· ≤ ·) := by
    rintro z hzE hzc
    obtain ⟨⟨q, r⟩, rfl⟩ := Susp.mk_surjective z
    rcases eq_zero_or_pos r with rfl | hr
    · obtain ⟨k1, k2⟩ := core_zero (q := q) hfr hc hle
      rcases N_or hfr q with hq | hq
      · exact (mem_core_of_mem hfr hω hc hle hq).2 (k1 q hq)
      · exact (mem_core_of_notMem hfr hω hc hle hq).2 k2
    have htm : tm (V (Susp.mk (q, r))) ≤ 0 := by linarith [rd_nonneg (V (Susp.mk (q, r)))]
    have hnt : q ∉ B.toSingular.hypPart true := fun h1 => by
      have h2 := hsg true q r hr h1
      rw [leafSign_true, one_mul] at h2
      exact absurd ((tm_pos_iff _).2 h2) (not_lt.2 htm)
    have hkey : ∀ hq : q ∈ N, rad (P (q, r)).2 ≤ |(P (q, r)).1| ∧ |(P (q, r)).1| = -(P (q, r)).1 := fun hq => by
      by_cases hqD : q ∈ D'
      · obtain ⟨k1, k2⟩ := hJP q hqD r hr
        rw [k1, k2, abs_of_nonpos htm]; exact ⟨hzc, rfl⟩
      · obtain ⟨b, hb⟩ := hJs q r hr hqD
        cases b
        · obtain ⟨k1, k2, -⟩ := hfr.abs_eq hq hb r
          rw [sub_zero] at k1 k2
          rw [leafSign_false, neg_one_mul] at k1
          exact ⟨k2, k1⟩
        · exact absurd hb hnt
    rcases N_or hfr q with hq | hq
    · obtain ⟨k1, k2⟩ := hkey hq
      have k3 := (mem_since_of_mem hfr hω hc hle hq).1 hzE
      refine (mem_core_of_mem hfr hω hc hle hq).2 ⟨?_, ?_⟩
      · show |(P (q, r)).1 - 0| ≤ _
        rw [sub_zero, k2]; exact k3
      · show rad _ ≤ R
        have k4 := hc.profile.le_const _ (rad_nonneg (P (q, r)).2)
        have k3 : -(P (q, r)).1 ≤ F (rad (P (q, r)).2) := k3
        linarith
    · refine (mem_core_of_notMem hfr hω hc hle hq).2 ?_
      exact ((mem_since_of_notMem hfr hω hc hle hq).1 hzE).resolve_left hnt
  have hsl : since B ω N K P c F (· ≤ ·) \ since B ω N K P c F (· < ·) = slice B 0 ω N K P c F false := by
    ext z; exact (mem_slice_iff hfr hω hc).symm
  have hsm := (isSmoothConeSlice_of_cut hB hA hP hx hne hcol hω hfr hc hF).smooth_past
  refine ⟨since B ω N K P c F (· ≤ ·), since B ω N K P c F (· < ·), isOpen_after hfr hω hc hB, isClosed_since hfr hω hc hB, after_subset_since, fun γ hγ => ?_, fun z hz hoff => ?_, fun z hz => ?_, ?_, fun z hz hzc => hcore (hEcore z hz hzc), fun z hz => ?_⟩
  · exact cross_of_loc after_subset_since le_rfl zero_le_one le_rfl fun s hs => locCross_slice hfr hω hc hB hA.timelike e1 e2 e3 hγ hs
  · obtain ⟨⟨q, r⟩, rfl⟩ := Susp.mk_surjective z
    have hr : 0 < r := by
      by_contra hn
      exact h.notMem (Susp.mk (q, r)) (show r = 0 from le_antisymm (not_lt.1 hn) zero_le) hz
    have hqD : q ∈ D' := by
      rw [hJ, OpenPartialHomeomorph.restrOpen_source] at hz
      exact (mem_suspCone_mk hr).1 hz.2
    obtain ⟨k1, k2⟩ := hJP q hqD r hr
    rw [mem_since_of_mem hfr hω hc hle (hDN hqD), mem_since_of_mem hfr hω hc hlt (hDN hqD), k1, k2]
    have h3 := abs_lt.1 hoff
    by_cases hrd : d ≤ rd (V (Susp.mk (q, r)))
    · rw [hc.profile.eq_const _ (hc.lt₂.le.trans hrd)]
      exact ⟨neg_le, neg_lt⟩
    · push Not at hrd
      have h4 := hc.profile.lt _ hrd
      exact ⟨iff_of_true (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩
  · obtain ⟨⟨q, r⟩, rfl⟩ := Susp.mk_surjective z
    rcases eq_zero_or_pos r with rfl | hr
    · exact hzero q
    have htm : 0 ≤ tm (V (Susp.mk (q, r))) := (rd_nonneg _).trans hz
    by_cases hqD : q ∈ D'
    · obtain ⟨k1, k2⟩ := hJP q hqD r hr
      refine (mem_since_of_mem hfr hω hc hlt (hDN hqD)).2 ?_
      have := hc.F_pos (rad_nonneg (P (q, r)).2)
      show -(P (q, r)).1 < _
      linarith
    obtain ⟨b, hb⟩ := hJs q r hr hqD
    cases b
    · have h2 := hsg false q r hr hb
      rw [leafSign_false, neg_one_mul, neg_pos] at h2
      exact absurd ((tm_neg_iff _).2 h2) (not_lt.2 htm)
    rcases N_or hfr q with hq | hq
    · refine (mem_since_of_mem hfr hω hc hlt hq).2 ?_
      have k1 := (hfr.abs_eq hq hb r).1
      rw [sub_zero, leafSign_true, one_mul] at k1
      have := hc.F_pos (rad_nonneg (P (q, r)).2)
      have := abs_nonneg (P (q, r)).1
      show -(P (q, r)).1 < _
      linarith
    · exact (mem_since_of_notMem hfr hω hc hlt hq).2 (Or.inl hb)
  · refine (h.isCompact_tube (δ := r₀) (r := r₀) hr₀π hr₀π).of_isClosed_subset ((isClosed_since hfr hω hc hB).inter (isClosed_le (continuous_rd.comp h.continuous) (continuous_tm.comp h.continuous).neg)) fun z hz => ?_
    have h3 := hcore (hEcore z hz.1 hz.2)
    exact ⟨h3.1.le, h3.2.le⟩
  · rw [hsl] at hz ⊢
    exact smoothClausesAt_of_surface hsm hz

end Slice

end GX.SurgerySeveral
