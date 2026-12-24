import Causal.Remarks.SingularCone.Time
import Causal.Remarks.SingularLocallyClosed
import Causal.Remarks.BranchedMorphisms.Counterexample
import Causal.SingularClosure.Chronology

/-!
# The `E_{≥0}`-manifolds have the closure criterion along their singular locus

Target `T-abs-singular-causal-criterion`, the models (layer 3). No label of ETT is certified; cited: `defi:causal_Ealpha`, `defi:causal_E0` — `ETT.tex:1336–1347`,
`prop:GX_sing_espace_temps_topo`, `rem:hypotheses_proposition_prop_gx` — `ETT.tex:635`.

* `massive_le_away`: on `E_κ`, `κ > 0`, two chronally related points off the line are causally related off the line. If the way through the line is short enough, turn around the line close to it: the time to spare
  pays for the turn. If not, a geodesic of the cone between the two points does not pass through the apex.
* `avoidsChronally_model`: so for every model; on `E₀` because nothing off the BTZ line is before it.
* **`isRegularLimit_sing`**, **`isClosureAlong_sing`**: on an `E_{≥0}`-manifold every relation, on every open set, is a limit of relations between regular points through regular points; and the closure
  criterion holds along the singular locus. No causality, Hausdorff or countability condition.
* `le_iff_of_isClosureAlong_sing`, `eq_of_isClosureAlong_sing`: so a causality with the `≤` of the regular part, and the criterion, has the `≤` of ETT; and it is the causality of ETT if it is causally
  arc-connected, has push-up and chronal futures at every point.
* **`not_isClosureAlong_offSing`**: the causality of the curves that avoid the singular locus (`BranchedMorphisms.offSing`, the counterexample to the general remark) fails the criterion as soon as there is a singular
  point.
* `le_map_sing`: a continuous map into an `E_{≥0}`-manifold which respects `≤` near each point off a closed set `Z` respects it, if the relations of the source are limits of relations off `Z`.
  `le_map_of_reg`: they are if the source is an `E_{≥0}`-manifold and `Z` its singular locus.

## SCOPE (disclosed)

* « Chronal futures at every point » holds on an `E_{≥0}`-manifold towards the future only: a BTZ point has `I⁻ = ∅`. Push-up holds in both directions, BTZ points included. So `eq_of_isClosureAlong_sing` does not apply to
  the time reversal of a manifold with a BTZ point; `eq_of_isClosureAlong_sing_of_lt`, which compares `≪` off the singular locus too, uses no futures.
* The criterion and « tarentin » do not characterise the `E_{≥0}`-manifolds: both pass to the time reversal, and that of `E₀` is not one (by hand).
* That an `E_{≥0}`-manifold's a.e. morphisms are morphisms is proved without the criterion (`Causal.Remarks.BranchedOpen`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace Complex
open scoped ComplexConjugate

noncomputable section

namespace Causal

universe u v

namespace SingularClosure

open SingularSmooth SingularCone MassAModelsInstance Causality

/-! ### `E_κ`: turning around the line -/

/-- The singular line in `(t, z)`. -/
def zAxis : Set V := {x | x.2 = 0}

theorem isClosed_zAxis : IsClosed zAxis := isClosed_eq continuous_snd continuous_const

/-- A segment off the line, with its velocity in the cones, is causal off the line. -/
theorem le_away_of_segment {κ : {κ : ℝ // 0 < κ}} {x y : V} (h0 : ∀ s ∈ Icc (0 : ℝ) 1, (x + s • (y - x)).2 ≠ 0)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (y - x) ∈ modelCone (some κ) (x + s • (y - x)).2 ∪ {0}) :
    (modelCausality (some κ)).le (away isClosed_zAxis ⊤) x y := by
  refine modelField_le_iff.1 ⟨fun s ↦ x + s • (y - x), 0, 1, ?_, by simp, by simp⟩
  refine IsTimeArc.isLipCurve ⟨zero_lt_one, fun s hs ↦ ⟨trivial, h0 s hs⟩, fun _ _ ↦ contMDiffAt_iff_contDiffAt.2 (by fun_prop), fun s hs ↦ ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) s := by
    simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
  rw [vel_eq_of_hasDerivAt h1]
  exact h s hs

/-- Two points of the plane off `0` are joined by two segments off `0`. -/
theorem exists_detour {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) : ∃ m : ℂ, (∀ s ∈ Icc (0 : ℝ) 1, p + s • (m - p) ≠ 0) ∧ ∀ s ∈ Icc (0 : ℝ) 1, m + s • (q - m) ≠ 0 := by
  set w := q / p with hw
  have hw0 : w ≠ 0 := div_ne_zero hq hp
  have hqw : q = p * w := (mul_div_cancel₀ q hp).symm
  have key : ∃ c : ℂ, (∀ s ∈ Icc (0 : ℝ) 1, (1 : ℂ) + s • (c - 1) ≠ 0) ∧ ∀ s ∈ Icc (0 : ℝ) 1, c + s • (w - c) ≠ 0 := by
    rcases le_or_gt 0 w.im with h | h
    · refine ⟨I, fun s _ h1 ↦ ?_, fun s hs h1 ↦ ?_⟩
      · have e1 := congrArg re h1
        have e2 := congrArg im h1
        simp at e1 e2
        rw [e2] at e1; simp at e1
      · have e1 := congrArg re h1
        have e2 := congrArg im h1
        simp at e1 e2
        have h3 : s = 1 := by nlinarith [hs.1, hs.2, mul_nonneg hs.1 h]
        subst h3
        exact hw0 (Complex.ext (by simpa using e1) (by simp; linarith))
    · refine ⟨-I, fun s _ h1 ↦ ?_, fun s hs h1 ↦ ?_⟩
      · have e1 := congrArg re h1
        have e2 := congrArg im h1
        simp at e1 e2
        rw [e2] at e1; simp at e1
      · have e2 := congrArg im h1
        simp at e2
        rcases hs.1.eq_or_lt with h3 | h3
        · rw [← h3] at e2; simp at e2
        · nlinarith [hs.2, mul_neg_of_pos_of_neg h3 h]
  obtain ⟨c, h1, h2⟩ := key
  refine ⟨p * c, fun s hs h ↦ h1 s hs ?_, fun s hs h ↦ h2 s hs ?_⟩
  · refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
    rw [← h]; simp only [real_smul]; ring
  · refine (mul_eq_zero.1 (?_ : p * _ = 0)).resolve_left hp
    rw [← h, hqw]; simp only [real_smul]; ring

/-- A slow segment off the line is causal off the line. -/
theorem le_away_slow {κ : {κ : ℝ // 0 < κ}} {t t' : ℝ} {z w : ℂ} (h0 : ∀ s ∈ Icc (0 : ℝ) 1, z + s • (w - z) ≠ 0)
    (h : ‖w - z‖ ≤ innerSlope κ * (t' - t)) : (modelCausality (some κ)).le (away isClosed_zAxis ⊤) ((t, z) : V) (t', w) := by
  refine le_away_of_segment h0 fun s _ ↦ ?_
  by_cases hv : ((t', w) : V) - (t, z) = 0
  · exact Or.inr hv
  · exact Or.inl (mem_modelCone_of_inner hv h _)

/-- A radial segment off the line is causal off the line. -/
theorem le_away_radial {κ : {κ : ℝ // 0 < κ}} (t : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {z : ℂ} (hz : z ≠ 0) :
    (modelCausality (some κ)).le (away isClosed_zAxis ⊤) ((t, a • z) : V) (t + |b - a| * ‖z‖, b • z) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [sub_self, abs_zero, zero_mul, add_zero]
    exact (modelCausality (some κ)).le_refl ⟨trivial, smul_ne_zero ha.ne' hz⟩
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have e : ((t + |b - a| * ‖z‖, b • z) : V) - (t, a • z) = (|b - a| * ‖z‖, (b - a) • z) :=
    Prod.ext (add_sub_cancel_left _ _) (sub_smul b a z).symm
  have hz' : ∀ r : ℝ, (((t, a • z) : V) + r • ((|b - a| * ‖z‖, (b - a) • z) : V)).2 = (a + r * (b - a)) • z := by
    intro r
    change a • z + r • ((b - a) • z) = _
    rw [smul_smul, add_smul]
  refine le_away_of_segment (fun r hr ↦ ?_) fun r hr ↦ Or.inl ?_
  · rw [e, hz']
    have h1 : 0 < a + r * (b - a) := by
      rcases hr.1.eq_or_lt with h2 | h2
      · rw [← h2]; linarith
      · nlinarith [mul_pos h2 hb, mul_nonneg (sub_nonneg.2 hr.2) ha.le]
    exact smul_ne_zero h1.ne' hz
  · rw [e, hz']
    have h1 : (a + r * (b - a)) • z = ((a + r * (b - a)) / (b - a)) • ((|b - a| * ‖z‖, (b - a) • z) : V).2 := by
      change _ = _ • ((b - a) • z)
      rw [smul_smul, div_mul_cancel₀ _ hba]
    rw [h1]
    refine radial_mem_massive (fun h2 ↦ ?_) ?_ _
    · exact smul_ne_zero hba hz (congrArg Prod.snd h2)
    · change ‖(b - a) • z‖ ≤ |b - a| * ‖z‖
      rw [norm_smul, Real.norm_eq_abs]

/-- **The turn**: off the line, from `(t, z)` to `(t', z')` when the time allows to go close to the line and come back. -/
theorem le_away_of_turn {κ : {κ : ℝ // 0 < κ}} {x y : V} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) (h : ‖x.2‖ + ‖y.2‖ < y.1 - x.1) :
    (modelCausality (some κ)).le (away isClosed_zAxis ⊤) x y := by
  obtain ⟨m, hm1, hm2⟩ := exists_detour hx hy
  have hμ := innerSlope_pos (κ := κ)
  obtain ⟨tx, z⟩ := x
  obtain ⟨ty, z'⟩ := y
  change z ≠ 0 at hx
  change z' ≠ 0 at hy
  change ∀ s ∈ Icc (0 : ℝ) 1, z + s • (m - z) ≠ 0 at hm1
  change ∀ s ∈ Icc (0 : ℝ) 1, m + s • (z' - m) ≠ 0 at hm2
  change ‖z‖ + ‖z'‖ < ty - tx at h
  set d := ty - tx - (‖z‖ + ‖z'‖) with hd
  have hd0 : 0 < d := sub_pos.2 h
  set l := ‖m - z‖ + ‖z' - m‖ with hl
  have hl0 : 0 ≤ l := by positivity
  -- the scale of the turn
  obtain ⟨η, hη0, hη1, hηl⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η * l ≤ innerSlope κ * d := by
    refine ⟨min (1 / 2) (innerSlope κ * d / (l + 1)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    have h1 : min (1 / 2) (innerSlope κ * d / (l + 1)) ≤ innerSlope κ * d / (l + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ min (1 / 2) (innerSlope κ * d / (l + 1)) := le_min (by norm_num) (by positivity)
    nlinarith
  have hnz : ∀ {p q : ℂ}, (∀ s ∈ Icc (0 : ℝ) 1, p + s • (q - p) ≠ 0) → ∀ s ∈ Icc (0 : ℝ) 1, η • p + s • (η • q - η • p) ≠ 0 := by
    intro p q hpq s hs
    rw [← smul_sub, smul_comm s η, ← smul_add]
    exact smul_ne_zero hη0.ne' (hpq s hs)
  have hns : ∀ p q : ℂ, ‖η • q - η • p‖ = η * ‖q - p‖ := fun p q ↦ by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hη0.le]
  -- in, turn, turn, out
  have s1 := le_away_radial (κ := κ) tx one_pos hη0 hx
  have s4 := le_away_radial (κ := κ) (ty - |1 - η| * ‖z'‖) hη0 one_pos hy
  rw [one_smul, abs_of_nonpos (by linarith : η - 1 ≤ 0)] at s1
  rw [one_smul, sub_add_cancel, abs_of_nonneg (by linarith : 0 ≤ 1 - η)] at s4
  set t₁ := tx + -(η - 1) * ‖z‖ with ht₁
  have s2 : (modelCausality (some κ)).le (away isClosed_zAxis ⊤) ((t₁, η • z) : V) (t₁ + η * ‖m - z‖ / innerSlope κ, η • m) := by
    refine le_away_slow (hnz hm1) ?_
    rw [hns, add_sub_cancel_left, mul_div_cancel₀ _ hμ.ne']
  have s3 : (modelCausality (some κ)).le (away isClosed_zAxis ⊤) ((t₁ + η * ‖m - z‖ / innerSlope κ, η • m) : V) (ty - (1 - η) * ‖z'‖, η • z') := by
    refine le_away_slow (hnz hm2) ?_
    rw [hns]
    have h1 : innerSlope κ * (η * ‖m - z‖ / innerSlope κ) = η * ‖m - z‖ := mul_div_cancel₀ _ hμ.ne'
    have h2 : innerSlope κ * (ty - (1 - η) * ‖z'‖ - (t₁ + η * ‖m - z‖ / innerSlope κ)) =
        innerSlope κ * (d + η * (‖z‖ + ‖z'‖)) - η * ‖m - z‖ := by
      calc _ = innerSlope κ * (ty - (1 - η) * ‖z'‖ - t₁) - innerSlope κ * (η * ‖m - z‖ / innerSlope κ) := by ring
        _ = _ := by rw [h1, ht₁, hd]; ring
    rw [h2]
    have h3 : 0 ≤ innerSlope κ * (η * (‖z‖ + ‖z'‖)) := by positivity
    have h4 : η * l = η * ‖m - z‖ + η * ‖z' - m‖ := by rw [hl]; ring
    linarith [mul_add (innerSlope κ) d (η * (‖z‖ + ‖z'‖))]
  exact (modelCausality (some κ)).le_trans s1 ((modelCausality (some κ)).le_trans s2 ((modelCausality (some κ)).le_trans s3 s4))

/-- **On `E_κ` two chronally related points off the line are causally related off the line.** -/
theorem massive_le_away {κ : {κ : ℝ // 0 < κ}} {x y : V} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) (h : (modelCausality (some κ)).lt ⊤ x y) :
    (modelCausality (some κ)).le (away isClosed_zAxis ⊤) x y := by
  rcases lt_or_ge (‖x.2‖ + ‖y.2‖) (y.1 - x.1) with h1 | h1
  · exact le_away_of_turn hx hy h1
  haveI : Fact (0 < κ.1) := ⟨κ.2⟩
  rw [modelCausality_lt_top] at h
  set a : Massive κ.1 := (massiveCoord κ.1).symm x with ha
  set b : Massive κ.1 := (massiveCoord κ.1).symm y with hb
  have hd : dist a.2 b.2 < b.1 - a.1 := massive_lt_top_iff.1 h
  have hr : ∀ q : V, dist ((massiveCoord κ.1).symm q).2 Cone.apex = ‖q.2‖ := fun q ↦ by
    rw [dist_comm]
    change Cone.rad ((coneHomeo κ.1).symm q.2) = _
    rw [← norm_coneCoord, ← coneHomeo_apply, Homeomorph.apply_symm_apply]
  have hab : a.1 < b.1 := by linarith [dist_nonneg (x := a.2) (y := b.2)]
  obtain ⟨γ, h2, h3, h4⟩ := exists_lipOn_segment (p := a) (q := b) hab
  have hL : dist a.2 b.2 / (b.1 - a.1) * (b.1 - a.1) = dist a.2 b.2 := div_mul_cancel₀ _ (sub_pos.2 hab).ne'
  -- the geodesic does not pass through the apex
  have hne : ∀ τ ∈ Icc a.1 b.1, γ τ ≠ Cone.apex := by
    intro τ hτ h5
    have e1 := h4 a.1 ⟨le_rfl, hab.le⟩ τ hτ
    have e2 := h4 τ hτ b.1 ⟨hab.le, le_rfl⟩
    rw [h2, h5, hr, abs_of_nonpos (by linarith [hτ.1])] at e1
    rw [h3, h5, dist_comm, hr, abs_of_nonpos (by linarith [hτ.2])] at e2
    have e3 : ‖x.2‖ + ‖y.2‖ ≤ dist a.2 b.2 := by rw [← hL]; linarith
    have e4 : b.1 - a.1 = y.1 - x.1 := rfl
    linarith
  change staticLe _ a b
  refine ⟨hab.le, γ, h2, h3, h4.mono ((div_le_one (sub_pos.2 hab)).2 hd.le), fun τ hτ ↦ ?_⟩
  have h6 : massiveCoord κ.1 (τ, γ τ) ∈ away isClosed_zAxis ⊤ := ⟨trivial, fun h7 ↦ hne τ hτ (massiveCoord_snd_eq_zero.1 h7)⟩
  have h7 := (mem_opensCongr (massiveCoord κ.1).symm).2 h6
  rwa [Homeomorph.symm_apply_apply] at h7

/-! ### The models -/

/-- The points `z = 0` of a model. -/
def modelLine (o : Option {κ : ℝ // 0 < κ}) : Set (MassAModel o) := {y | (modelCoord o y).2 = 0}

theorem isClosed_modelLine (o : Option {κ : ℝ // 0 < κ}) : IsClosed (modelLine o) :=
  isClosed_eq (continuous_snd.comp (modelCoord o).continuous) continuous_const

/-- **Chronal avoidance of the line in each model.** -/
theorem avoidsChronally_model : ∀ o, (massAModelCausality o).AvoidsChronally (isClosed_modelLine o)
  | none => avoidsChronally_of_past (S := modelLine none) (hS := isClosed_modelLine none) E0.causallyArcConnected fun x y h hy ↦
      ((E0.le_axis_iff' (p := y) hy).1 (E0.le_top_iff.1 h)).1
  | some κ => by
    haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    have hV : (modelCausality (some κ)).AvoidsChronally isClosed_zAxis :=
      avoidsChronally_of_top (modelCausality_causallyArcConnected _)
        ((isCausalIso_modelCausality (some κ)).leTopIso.stronglyCausalOpen (staticCausality.stronglyCausalOpen (X := Cone κ.1)))
        fun a b ha hb hab ↦ massive_le_away ha hb hab
    exact avoidsChronally_of_chartIso fun x _ ↦ ⟨(modelCoord (some κ)).toOpenPartialHomeomorph, mem_univ _,
      isCausalIso_iff_chartIso.1 (isCausalIso_modelCausality (some κ)), fun _ _ ↦ Iff.rfl, hV⟩

/-! ### `E_{≥0}`-manifolds -/

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}

/-- The singular locus is closed. -/
theorem isClosed_sing' : IsClosed (Sing (Flat.isom 2) (Minkowski 2) M) := isClosed_sing _ _ _

theorem dense_reg : Dense (Sing (Flat.isom 2) (Minkowski 2) M)ᶜ := by
  rw [Sing, compl_compl]; exact (isPortly_reg (Flat.isom 2) (Minkowski 2) M).dense

theorem avoidsChronally_sing (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    C.AvoidsChronally (isClosed_sing' (M := M)) := by
  refine avoidsChronally_of_chartIso' fun x hx ↦ ?_
  rcases hC x with ⟨e, he, hxe, -⟩ | ⟨o, f, hf, hxf, hiso⟩
  · exact absurd (mem_support.2 ⟨e, he, hxe⟩) hx
  · have ho : o ≠ some twoPi := ((mem_sing_model_iff o (f x)).1 fun h ↦ hx ((hf.mem_reg_iff hxf).2 h)).1
    exact ⟨MassAModel o, inferInstance, massAModelCausality o, modelLine o, isClosed_modelLine o, f, hxf, hiso,
      fun y hy ↦ mem_sing_iff_modelChart AxisChange.refl ho hf hy, avoidsChronally_model o⟩

/-- **On an `E_{≥0}`-manifold every relation is a limit of relations of the regular part**, on every open set. -/
theorem isRegularLimit_sing (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) {U : Opens M} {a b : M}
    (hab : C.le U a b) : C.IsRegularLimit (isClosed_sing' (M := M)) U a b :=
  (avoidsChronally_sing hC).isRegularLimit_of_le dense_reg (SFALocal.pushUp C.absolutelyMinimal hC) (SFALocal.locZplus hC) hab

/-- **The `E_{≥0}`-manifolds have the closure criterion along their singular locus.** -/
theorem isClosureAlong_sing (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    C.IsClosureAlong (isClosed_sing' (M := M)) :=
  isClosureAlong_of (fun _ _ _ ↦ isRegularLimit_sing hC) fun x _ _ hN ↦ SingularLocallyClosed.exists_opens_closure_le hC x hN

/-- **The `≤` of ETT is the only one** with the relations of the regular part and the closure criterion along the singular locus. -/
theorem le_iff_of_isClosureAlong_sing (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) {C' : Causality M}
    (h : ∀ U ≤ away (isClosed_sing' (M := M)) ⊤, ∀ x y, C'.le U x y ↔ C.le U x y) (h' : C'.IsClosureAlong (isClosed_sing' (M := M)))
    {U : Opens M} {a b : M} : C'.le U a b ↔ C.le U a b := le_iff_of_isClosureAlong h h' (isClosureAlong_sing hC)

/-- **The causality of ETT is the only one** with, moreover, causal arc-connectedness, push-up and chronal futures at every point. -/
theorem eq_of_isClosureAlong_sing (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) {C' : Causality M}
    (h : ∀ U ≤ away (isClosed_sing' (M := M)) ⊤, ∀ x y, C'.le U x y ↔ C.le U x y) (h' : C'.IsClosureAlong (isClosed_sing' (M := M)))
    (hac : C'.CausallyArcConnected) (hP : C'.PushUp) (hZ : E0LM.LocZplus C') : C' = C :=
  eq_of_isClosureAlong h h' (isClosureAlong_sing hC) hac (SFALocal.causallyArcConnected C.absolutelyMinimal hC) hP
    (SFALocal.pushUp C.absolutelyMinimal hC) hZ (SFALocal.locZplus hC)

/-- **The causality of ETT is the only one** with the `≤` and the `≪` of the regular part, the criterion, causal arc-connectedness and push-up. No chronal futures are asked. -/
theorem eq_of_isClosureAlong_sing_of_lt (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) {C' : Causality M}
    (h : ∀ U ≤ away (isClosed_sing' (M := M)) ⊤, ∀ x y, (C'.le U x y ↔ C.le U x y) ∧ (C'.lt U x y ↔ C.lt U x y))
    (h' : C'.IsClosureAlong (isClosed_sing' (M := M))) (hac : C'.CausallyArcConnected) (hP : C'.PushUp) : C' = C :=
  eq_of_isClosureAlong_of_lt h h' (isClosureAlong_sing hC) hac (SFALocal.causallyArcConnected C.absolutelyMinimal hC) hP
    (SFALocal.pushUp C.absolutelyMinimal hC)

/-- **The causality of the curves that avoid the singular locus fails the criterion**, as soon as there is a singular point. It has the relations of ETT on the regular part. -/
theorem not_isClosureAlong_offSing (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hne : (Sing (Flat.isom 2) (Minkowski 2) M).Nonempty) :
    ¬ (BranchedMorphisms.offSing (Flat.isom 2) (Minkowski 2) C).IsClosureAlong (isClosed_sing' (M := M)) := by
  obtain ⟨x, hx⟩ := hne
  -- a regular point after `x`
  obtain ⟨z, -, hxz⟩ := SFALocal.locZplus hC ⊤ x trivial univ univ_mem
  obtain ⟨y, hy, hyS⟩ := dense_reg.inter_open_nonempty _ (C.isOpen_lt_right ⊤ x) ⟨z, hxz⟩
  have h1 := not_isClosureAlong_relativeTo (isClosureAlong_sing hC) hx (C.le_of_lt hy) fun h ↦ hyS (h ▸ hx)
  have h2 : away (isClosed_sing' (M := M)) ⊤ = BranchedMorphisms.regO (Flat.isom 2) (Minkowski 2) M := by
    ext y
    change y ∈ (⊤ : Opens M) ∧ y ∉ Sing (Flat.isom 2) (Minkowski 2) M ↔ y ∈ Reg (Flat.isom 2) (Minkowski 2) M
    exact ⟨fun h ↦ not_not.1 h.2, fun h ↦ ⟨trivial, not_not.2 h⟩⟩
  rw [h2] at h1
  exact h1

/-- **Morphisms into an `E_{≥0}`-manifold**: a continuous map which respects `≤` near each point off a closed set `Z` respects `≤` on every open set, when the relations of the source are limits of relations off
`Z`. The source is any space with a causality. -/
theorem le_map_sing {N : Type v} [TopologicalSpace N] {D : Causality N} (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    {f : N → M} (hf : Continuous f) {Z : Set N} {hZ : IsClosed Z}
    (hoff : ∀ x ∉ Z, ∀ U : Opens M, f x ∈ U → ∃ W : Opens N, x ∈ W ∧ ∀ a b, D.le W a b → C.le U (f a) (f b))
    (hlim : ∀ x ∈ Z, ∀ O ∈ 𝓝 x, ∃ W : Opens N, x ∈ W ∧ (W : Set N) ⊆ O ∧ ∀ a b, D.le W a b → D.IsRegularLimit hZ W a b)
    {U : Opens M} {a b : N} (hab : D.le ⟨f ⁻¹' U, U.isOpen.preimage hf⟩ a b) : C.le U (f a) (f b) :=
  le_map_of_limit hf hoff hlim (fun x _ _ hO ↦ SingularLocallyClosed.exists_opens_closure_le hC (f x) hO) hab

/-- **Morphisms of `E_{≥0}`-manifolds**: a continuous map which respects `≤` near each regular point of its source respects `≤` on every open set. For such a source the hypothesis of `le_map_sing` on limits
holds, with `Z` the singular locus; for the other bad points of a branched morphism it stays a hypothesis. -/
theorem le_map_of_reg {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N}
    (hD : IsoChartsCoverDEC25 (Flat.isom 2) D (minkowski 2) massAModelCausality)
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) {f : N → M} (hf : Continuous f)
    (hoff : ∀ x ∉ Sing (Flat.isom 2) (Minkowski 2) N, ∀ U : Opens M, f x ∈ U → ∃ W : Opens N, x ∈ W ∧ ∀ a b, D.le W a b → C.le U (f a) (f b))
    {U : Opens M} {a b : N} (hab : D.le ⟨f ⁻¹' U, U.isOpen.preimage hf⟩ a b) : C.le U (f a) (f b) :=
  le_map_sing (hZ := isClosed_sing' (M := N)) hC hf hoff (fun _ _ O hO ↦ ⟨⟨interior O, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hO, interior_subset,
    fun _ _ ↦ isRegularLimit_sing hD⟩) hab

/-- **The `E_{≥0}`-manifolds have the criterion and are tarentin.** -/
theorem isClosureAlong_and_tarentin (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    C.IsClosureAlong (isClosed_sing' (M := M)) ∧ C.Tarentin := ⟨isClosureAlong_sing hC, SFALocal.tarentin hC⟩

end Manifold

end SingularClosure

end Causal
