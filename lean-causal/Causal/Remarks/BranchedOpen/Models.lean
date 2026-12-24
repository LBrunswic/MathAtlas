import Causal.Remarks.BranchedMorphisms
import Causal.Remarks.SingularSmooth.Coordinates

/-!
# Model facts for the openness of a.e. `(G,X)`-morphisms

No ETT label is certified here. Steps of the target `T-loc-branched-open`.

* `exists_timeCoord`: each model `E_κ`, `κ ≥ 0`, is homeomorphic to `ℝ × ℂ` by coordinates whose first component
  separates causally related points, and separates the singular points; same for `E^{1,2}`
  (`exists_timeCoord_minkowski`).
* `massive_line_comparable`, `e0_axis_comparable`: near a singular point the singular points are pairwise
  related in every small open set: chronologically in `E_κ`, `κ > 0`, causally in `E₀`.
* `e0Gauge₂`: the gauge `(r, r² − 2τr)` of `E₀`: `r` and the Lorentz norm of the development, for
  `BranchedMorphisms.Gauge.local_form_on`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace

namespace BranchedOpen

open BranchedMorphisms

/-! ### Time coordinates -/

/-- `Φ` is a homeomorphism onto `ℝ × ℂ` whose first component separates causally related points; and no point is
in its own chronological future. -/
def TimeCoord {Y : Type*} [TopologicalSpace Y] (D : Causality Y) (Φ : Y ≃ₜ ℝ × ℂ) : Prop :=
  (∀ a b, D.le ⊤ a b → (Φ a).1 = (Φ b).1 → a = b) ∧ ∀ a, ¬ D.lt ⊤ a a

theorem timeCoord_static {X : Type*} [MetricSpace X] [GeodesicSpace X] {Φ : ℝ × X ≃ₜ ℝ × ℂ}
    (h : ∀ a, (Φ a).1 = a.1) : TimeCoord (staticCausality X) Φ := by
  refine ⟨fun a b hab e => ?_, fun a ha => ?_⟩
  · rw [h, h] at e
    exact staticLe.eq_of_fst_eq hab e
  · have := staticCausality.lt_top_iff.1 ha
    simp at this

theorem exists_timeCoord_minkowski : ∃ Φ : Minkowski 2 ≃ₜ ℝ × ℂ, TimeCoord (minkowski 2) Φ :=
  ⟨SingularSmooth.planeCoord.toHomeomorph, timeCoord_static fun _ => rfl⟩

open MassAModelsInstance in
/-- **The models `E_κ`, `κ ≥ 0`.** -/
theorem exists_timeCoord (o : Option {κ : ℝ // 0 < κ}) : ∃ Φ : MassAModel o ≃ₜ ℝ × ℂ,
    TimeCoord (massAModelCausality o) Φ ∧
      ∀ a ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o),
        ∀ b ∈ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o), (Φ a).1 = (Φ b).1 → a = b := by
  rcases o with _ | ⟨κ, hκ⟩
  · letI := E0GX.singularGX
    refine ⟨Homeomorph.refl E0, ⟨fun a b hab e => ?_, fun a ha => ?_⟩, fun a ha b hb e => ?_⟩
    · have h1 := (E0.le_of_le hab).dist_le
      have e' : a.1 = b.1 := e
      rw [e', sub_self, mul_zero] at h1
      exact dist_le_zero.1 h1
    · exact (E0.lt_of_lt ha).ne rfl
    · have ha' : a ∈ E0.axis := by rw [← E0GX.sing_eq]; exact ha
      have hb' : b ∈ E0.axis := by rw [← E0GX.sing_eq]; exact hb
      exact E0.axis_eq_of_fst_eq ha' hb' e
  · haveI : Fact (0 < κ) := ⟨hκ⟩
    letI := EAlphaGX.singularGX κ
    refine ⟨SingularSmooth.massiveCoord κ, timeCoord_static (X := Cone κ) fun _ => rfl,
      fun a ha b hb e => ?_⟩
    have ha' := (SFALocal.massive_mem_sing (κ := κ) ha).2
    have hb' := (SFALocal.massive_mem_sing (κ := κ) hb).2
    exact Prod.ext e (ha'.trans hb'.symm)

/-! ### The singular points near a singular point are related -/

/-- On the line of `E_κ`, `κ > 0`. -/
theorem massive_line_comparable {κ : ℝ} [Fact (0 < κ)] {y : Massive κ} (hy : y ∈ singLine κ)
    {V : Opens (Massive κ)} (hV : y ∈ V) : ∃ O ∈ 𝓝 y, ∀ a ∈ O, a ∈ singLine κ → ∀ b ∈ O, b ∈ singLine κ →
      a ≠ b → (massive κ).lt V a b ∨ (massive κ).lt V b a := by
  obtain ⟨t, c⟩ := y
  obtain rfl : c = Cone.apex := hy
  obtain ⟨ε, hε, -, h⟩ := singLine_locallyChronal hV
  refine ⟨{p | p.1 ∈ Ioo (t - ε) (t + ε)}, (isOpen_Ioo.preimage continuous_fst).mem_nhds
    ⟨by simpa using hε, by simpa using hε⟩, ?_⟩
  rintro ⟨s, c⟩ ha (rfl : c = Cone.apex) ⟨s', c'⟩ hb (rfl : c' = Cone.apex) hne
  have ha' := Ioo_subset_Icc_self ha
  have hb' := Ioo_subset_Icc_self hb
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · exact Or.inl (h s ha' s' hb' h1)
  · exact absurd (by rw [h1]) hne
  · exact Or.inr (h s' hb' s ha' h1)

/-- On the axis of `E₀`. -/
theorem e0_axis_comparable {y : E0} (hy : y ∈ E0.axis) {V : Opens E0} (hV : y ∈ V) :
    ∃ O ∈ 𝓝 y, ∀ a ∈ O, a ∈ E0.axis → ∀ b ∈ O, b ∈ E0.axis →
      E0.causality.le V a b ∨ E0.causality.le V b a := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 V.isOpen y hV
  have key : ∀ a ∈ Metric.ball y ε, a ∈ E0.axis → ∀ b ∈ Metric.ball y ε, b ∈ E0.axis → a.1 ≤ b.1 →
      E0.causality.le V a b := by
    intro a ha hax b hb' hbx hab
    have hc := E0.axis_causalCurveOn (0 : E0) V (a := a.1) (b := b.1) (fun s hs => hb ?_)
    · have h1 := hc.le_of_le le_rfl hab le_rfl
      have e : ∀ c ∈ E0.axis, E0.axisLine (0 : E0) c.1 = c := fun c hc =>
        E0.axis_eq_of_fst_eq (E0.axisLine_mem _ _) hc (zero_add _)
      rwa [e a hax, e b hbx] at h1
    · have b₁ : dist a.1 y.1 < ε := (le_max_left (dist a.1 y.1) (dist a.2 y.2)).trans_lt ha
      have b₂ : dist b.1 y.1 < ε := (le_max_left (dist b.1 y.1) (dist b.2 y.2)).trans_lt hb'
      rw [Real.dist_eq, abs_lt] at b₁ b₂
      show dist _ y < ε
      rw [E0.dist_axis hy, E0.rad_eq_zero.2 (E0.axisLine_mem _ _)]
      refine max_lt (abs_lt.2 ⟨?_, ?_⟩) hε
      · show -ε < 0 + s - y.1
        linarith [hs.1]
      · show 0 + s - y.1 < ε
        linarith [hs.2]
  refine ⟨_, Metric.ball_mem_nhds y hε, fun a ha hax b hb' hbx => ?_⟩
  rcases le_total a.1 b.1 with h | h
  · exact Or.inl (key a ha hax b hb' hbx h)
  · exact Or.inr (key b hb' hbx a ha hax h)

/-! ### A second invariant of `E₀` -/

section E0Gauge

attribute [local instance] E0GX.singularGX

open BPrimeE0 in
theorem nullQ_angleShift (s : ℝ) (z : ℝ × ℝ × ℝ) : nullQ (E0GX.angleShift s z) = nullQ z := by
  rw [E0GX.angleShift_apply]
  simp only [nullQ]
  ring

/-- **The gauge `(r, r² − 2τr)` of `E₀`**: the second null coordinate and the Lorentz norm of the
development. -/
noncomputable def e0Gauge₂ : Gauge (Flat.isom 2) (Minkowski 2) E0 (ℝ × ℝ) where
  ρ y := (E0.rad y, E0.rad y ^ 2 - 2 * y.1 * E0.rad y)
  F v := ((E0.nullToMink.symm v).2.1, BPrimeE0.nullQ (E0.nullToMink.symm v))
  T := E0GX.sectorAtlas
  continuous_ρ := by
    have := E0.continuous_rad
    fun_prop
  continuous_F := by
    have h : Continuous E0.nullToMink.symm :=
      E0.nullToMink.symm.toLinearMap.continuous_of_finiteDimensional
    unfold BPrimeE0.nullQ
    fun_prop
  subset_aeAtlas := E0GX.sectorAtlas_subset_aeAtlas
  cover := e0Gauge.cover
  read := by
    rintro _ ⟨c, hc, rfl⟩ y -
    show _ = ((E0.nullToMink.symm (E0.nullToMink (E0.locLift c y))).2.1,
      BPrimeE0.nullQ (E0.nullToMink.symm (E0.nullToMink (E0.locLift c y))))
    rw [LinearEquiv.symm_apply_apply]
    exact Prod.ext rfl (BPrimeE0.nullQ_lift y _).symm
  trans := by
    rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ y h₁ h₂
    obtain ⟨k, hk⟩ := E0GX.sectorChart_eventually_eq_zpow_smul hc₂ hc₁ h₂ h₁
    refine ⟨_, hk, fun v => ?_⟩
    obtain ⟨z, rfl⟩ := E0.nullToMink.surjective v
    rw [← E0GX.hol_two_pi_mul_int, E0GX.hol_smul_nullToMink, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, nullQ_angleShift]
    rfl

end E0Gauge

end BranchedOpen

end Causal
