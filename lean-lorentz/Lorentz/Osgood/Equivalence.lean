import Lorentz.C0ConeSandwich.Examples
import Lorentz.Osgood.PushUp
import Lorentz.Osgood.Bubble

/-!
# No causal bubble if and only if Osgood

Programme target `T-lor-osgood-bubble`, step 4 (`programme/pde/atlas.toml`, result R5). No label is marked.

* **`osgood_tfae`**: for a concave modulus `ω`, Osgood's condition `∫₀ ds/ω = ∞` is equivalent to each of: every continuous metric with a time orientation, on a C¹
  manifold of finite dimension, which has near each point the modulus `C ω` along one timelike direction, is causally plain (has push-up); the same for the metrics
  of local modulus `C ω` in all directions; the same for the metrics on `ℝ²` of modulus `C ω` on the whole plane; no metric on `ℝ²` of modulus `C ω` has a
  causal bubble. The causal curves are the locally Lipschitz ones, and in one clause the piecewise C¹ ones.
* Instances. `rpowTime_causallyPlain_iff`: `ω(s) = s^a`, `0 < a ≤ 1`: plain iff `a = 1`. `logTime`: a log-Lipschitz metric which is not
  locally Lipschitz, with push-up and causally plain. `rootTime_causallyPlain`: the metric `-(1 + √|x|) dt² + dx²` does not depend on `t` and is not locally Lipschitz; it
  has push-up and is causally plain, although the modulus `√s` across `∂_t` does not satisfy Osgood's condition.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter
open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {ω : ℝ → ℝ}

/-- The metric on `ℝ²` is of modulus `C ω` on the whole plane, for the norm `max (|u|, |x|)`. -/
def Metric.HasGlobalModulus (g : Metric (ℝ × ℝ) (ℝ × ℝ)) (ω : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ p q : ℝ × ℝ, ‖g.form p - g.form q‖ ≤ C * ω ‖p - q‖

theorem Metric.HasGlobalModulus.hasLocalModulus {g : Metric (ℝ × ℝ) (ℝ × ℝ)} (h : g.HasGlobalModulus ω) : g.HasLocalModulus ω := by
  obtain ⟨C, hC⟩ := h
  refine fun x₀ ↦ ⟨C, univ, univ_mem, fun y _ z _ ↦ ?_⟩
  rw [g.coord_model, g.coord_model]
  exact hC y z

/-- **No causal bubble iff Osgood.** For a concave modulus `ω` the following are equivalent. -/
theorem osgood_tfae (h : IsConcaveModulus ω) : List.TFAE [
    -- 1. Osgood's condition
    Osgood ω,
    -- 2, 3. on every manifold, a modulus `C ω` along one timelike direction near each point
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) (τ : TimeOrientation g), (∀ x, g.HasTimeModulusAt ω x) → τ.coneCausality.CausallyPlain,
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) (τ : TimeOrientation g), (∀ x, g.HasTimeModulusAt ω x) → τ.coneCausality.PushUp,
    -- 4. on every manifold, a local modulus `C ω`
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) (τ : TimeOrientation g), g.HasLocalModulus ω → τ.coneCausality.CausallyPlain,
    -- 5, 6, 7. on `ℝ²`, a global modulus `C ω`
    ∀ (g : Metric (ℝ × ℝ) (ℝ × ℝ)) (τ : TimeOrientation g), g.HasGlobalModulus ω → τ.coneCausality.CausallyPlain,
    ∀ (g : Metric (ℝ × ℝ) (ℝ × ℝ)) (τ : TimeOrientation g), g.HasGlobalModulus ω → τ.coneCausality.PushUp,
    ∀ (g : Metric (ℝ × ℝ) (ℝ × ℝ)) (τ : TimeOrientation g), g.HasGlobalModulus ω → τ.causality.CausallyPlain,
    -- 8. no causal bubble on `ℝ²`
    ∀ (g : Metric (ℝ × ℝ) (ℝ × ℝ)) (τ : TimeOrientation g), g.HasGlobalModulus ω →
      ¬ ∃ (U : Opens (ℝ × ℝ)) (A B : Set (ℝ × ℝ)), τ.coneCausality.IsCausalBubble U A B] := by
  have hω := h.isModulus
  have hglob : (OsgoodBubble.modulusMetric hω).HasGlobalModulus ω := OsgoodBubble.modulusMetric_form_sub_le h
  tfae_have 1 → 3 := fun hO E _ _ _ M _ _ _ g τ hg ↦ τ.coneCausality_pushUp_of_osgood fun x ↦ ⟨ω, hω, hO, hg x⟩
  tfae_have 3 → 2 := fun H E _ _ _ M _ _ _ g τ hg ↦
    (H E M g τ hg).causallyPlain_of_chronalNeighbours (TimeOrientation.coneCausality_chronalNeighbours τ)
  tfae_have 2 → 4 := fun H E _ _ _ M _ _ _ g τ hg ↦ H E M g τ hg.hasTimeModulusAt
  tfae_have 4 → 5 := fun H g τ hg ↦ H (ℝ × ℝ) (ℝ × ℝ) g τ hg.hasLocalModulus
  tfae_have 3 → 6 := fun H g τ hg ↦ H (ℝ × ℝ) (ℝ × ℝ) g τ hg.hasLocalModulus.hasTimeModulusAt
  tfae_have 1 → 7 := fun hO g τ hg ↦ τ.causality_causallyPlain_of_osgood fun x ↦ ⟨ω, hω, hO, hg.hasLocalModulus.hasTimeModulusAt x⟩
  tfae_have 5 → 8 := fun H g τ hg ⟨U, A, B, hB⟩ ↦ hB.not_causallyPlain (H g τ hg)
  tfae_have 6 → 1 := fun H ↦ by
    by_contra hO
    exact (OsgoodBubble.not_pushUp hω hO).2 (H _ (OsgoodBubble.modulusTime hω) hglob)
  tfae_have 7 → 1 := fun H ↦ by
    by_contra hO
    exact (OsgoodBubble.not_causallyPlain hω hO).1 (H _ (OsgoodBubble.modulusTime hω) hglob)
  tfae_have 8 → 1 := fun H ↦ by
    by_contra hO
    exact H _ (OsgoodBubble.modulusTime hω) hglob ⟨⊤, {0}, _, OsgoodBubble.isCausalBubble_cone hω hO⟩
  tfae_finish

/-- **No bubble iff Osgood, in one line**: every continuous metric of local modulus `C ω` is causally plain iff `∫₀ ds/ω = ∞`. -/
theorem forall_causallyPlain_iff_osgood (h : IsConcaveModulus ω) :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold 𝓘(ℝ, E) 1 M] (g : Metric E M) (τ : TimeOrientation g), g.HasLocalModulus ω → τ.coneCausality.CausallyPlain) ↔
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (ω s)⁻¹ = ⊤ :=
  ((osgood_tfae h).out 3 0).trans h.isModulus.osgood_iff_lintegral

/-! ### Instances -/

/-- **One metric for each concave modulus**: it is causally plain iff `ω` satisfies Osgood's condition. The same holds for push-up. -/
theorem modulusTime_iff_osgood (h : IsConcaveModulus ω) :
    ((OsgoodBubble.modulusTime h.isModulus).coneCausality.CausallyPlain ↔ Osgood ω) ∧
      ((OsgoodBubble.modulusTime h.isModulus).coneCausality.PushUp ↔ Osgood ω) := by
  have hglob : (OsgoodBubble.modulusMetric h.isModulus).HasGlobalModulus ω := OsgoodBubble.modulusMetric_form_sub_le h
  have key := fun hO : Osgood ω ↦ (OsgoodBubble.modulusTime h.isModulus).coneCausality_of_hasLocalModulus h.isModulus hO hglob.hasLocalModulus
  exact ⟨⟨fun hP ↦ by_contra fun hO ↦ (OsgoodBubble.not_causallyPlain h.isModulus hO).2 hP, fun hO ↦ (key hO).2⟩,
    ⟨fun hP ↦ by_contra fun hO ↦ (OsgoodBubble.not_pushUp h.isModulus hO).2 hP, fun hO ↦ (key hO).1⟩⟩

/-- **`ω(s) = s^a`, `0 < a ≤ 1`**: causally plain iff `a = 1`. For `a < 1` there is the bubble of Chruściel and Grant. -/
theorem rpowTime_causallyPlain_iff {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (OsgoodBubble.modulusTime (isConcaveModulus_rpow ha ha1).isModulus).coneCausality.CausallyPlain ↔ a = 1 := by
  rw [(modulusTime_iff_osgood (isConcaveModulus_rpow ha ha1)).1, osgood_rpow_iff]
  exact ⟨fun h ↦ le_antisymm ha1 h, fun h ↦ h.ge⟩

/-- **A log-Lipschitz metric which is not locally Lipschitz**, `φ(u) = |u| log (1/|u|)` near `u = 0`: it has push-up and is causally plain. -/
theorem logTime : ¬ (OsgoodBubble.modulusMetric isConcaveModulus_logModulus.isModulus).IsLocallyLipschitz ∧
    (OsgoodBubble.modulusTime isConcaveModulus_logModulus.isModulus).coneCausality.PushUp ∧
    (OsgoodBubble.modulusTime isConcaveModulus_logModulus.isModulus).coneCausality.CausallyPlain :=
  ⟨OsgoodBubble.modulusMetric_not_isLocallyLipschitz _ tendsto_logModulus_div,
    (modulusTime_iff_osgood isConcaveModulus_logModulus).2.2 osgood_logModulus,
    (modulusTime_iff_osgood isConcaveModulus_logModulus).1.2 osgood_logModulus⟩

/-- `-(1 + √|x|) dt² + dx²` does not depend on `t`: along `∂_t` it has any modulus, with `C = 0`. -/
theorem rootMetric_hasTimeModulusAt (ω : ℝ → ℝ) (p : ℝ × ℝ) : rootMetric.HasTimeModulusAt ω p := by
  have hco : ∀ y : ℝ × ℝ, rootMetric.coordIn (chartAt (ℝ × ℝ) p) y = rootField y := fun y ↦ by
    rw [rootMetric.coordIn_chartAt p (by simp), rootMetric.coord_model]; rfl
  refine ⟨chartAt (ℝ × ℝ) p, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, (1, 0), ?_, 0, univ, univ_mem, fun y _ r _ v w ↦ ?_⟩
  · rw [hco]
    have : 0 ≤ √|(chartAt (ℝ × ℝ) p p).2| := Real.sqrt_nonneg _
    simp only [rootField, diagForm_apply]
    linarith
  · rw [hco, hco]
    simp [rootField]

/-- **No regularity is asked across the timelike direction**: this metric is not locally Lipschitz, and it has push-up and is causally plain. -/
theorem rootTime_causallyPlain : ¬ rootMetric.IsLocallyLipschitz ∧ rootTime.coneCausality.PushUp ∧ rootTime.coneCausality.CausallyPlain :=
  have h : ∀ x, ∃ ω, IsModulus ω ∧ Osgood ω ∧ rootMetric.HasTimeModulusAt ω x := fun x ↦
    ⟨_, isConcaveModulus_id.isModulus, osgood_id, rootMetric_hasTimeModulusAt _ x⟩
  ⟨rootMetric_not_isLocallyLipschitz.1, rootTime.coneCausality_pushUp_of_osgood h, rootTime.coneCausality_causallyPlain_of_osgood h⟩

end Lorentz
