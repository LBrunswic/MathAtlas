import Lorentz.FlrwCausal.Curves
import Causal.PastInextensibleMeetsCauchy

/-!
# The slices `{t₀} × F` of `-dt² + a(t)² h` are Cauchy surfaces; the past without particle horizons

Programme target T-loc-flrw-causal (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, Proposition 3.6, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`.

`F` is embedded in a Euclidean space by a closed C¹ map `j` with `|dj(b)| ≤ K |b|_h` (`IsBoundedEmbedding`).

* **`flrwTime_globallyHyperbolic`**, **`flrwTime_isCauchySurface`**: for every positive scale factor of class C², `J × F` is globally hyperbolic and every slice is a Cauchy surface for the continuous causal
  curves. `flrwTime_isCauchyHypersurface`, `flrwTime_hasCauchyHypersurface`: in the sense of Sbierski 1507.00601, Definition 2.12.
* `flrwTime_exists_mem_slice`: a past-inextensible causal curve meets every slice that is before one of its points.
* `HasNoHorizon J a`: `∫_t^s dt'/a` is not bounded as `t` decreases in `J`. Under it, and with `JoinedWithSpeed h L`: **`exists_slice_subset_past`**, a slice in the past of every point;
  **`flrwTime_iUnion_future`**, the futures of the points of a past-inextensible causal curve cover `J × F`.

## Hypothesis checklist

| paper | here |
|---|---|
| `M = ]0, ∞[ × S^d` (`:113–117`) | ⚠ weakened: `J × F`, `J` an interval, with `IsBoundedEmbedding` and, for the last two statements, `JoinedWithSpeed` |
| `a` of class C², `a → 0` for `t → 0` (`:115–116`) | ✓ C²; the limit is not used |
| no particle horizons | ✓ `HasNoHorizon`, for the last two statements only |

## SCOPE (disclosed)

* The two hypotheses on `F`, `IsBoundedEmbedding` and `JoinedWithSpeed`, are proved for the round spheres in `FlrwCausal.Sphere`. That every compact connected Riemannian `F` has them (`:742–743`) is not proved.
* C² serves for the closedness of `≤` in small open sets only. The bound, the relations `≪` and `exists_slice_subset_past` ask `a` continuous.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter MeasureTheory Relation
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u' v' w

namespace WarpedProduct

variable {J : Opens ℝ} {a : ℝ → ℝ} {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v'} [TopologicalSpace F] [ChartedSpace E' F]
  [IsManifold 𝓘(ℝ, E') 1 F] {n : ℕ∞ω} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)} {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t}
  {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {j : F → W} {K : ℝ}

variable (h j K) in
/-- `j : F → W` is a closed C¹ embedding in a Euclidean space, with `|dj(b)| ≤ K |b|_h`. -/
structure IsBoundedEmbedding : Prop where
  isClosedEmbedding : IsClosedEmbedding j
  contMDiff : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, W) 1 j
  pos : 0 < K
  bound : ∀ (q : F) (b : E'), ‖diffAt W E' j q b‖ ^ 2 ≤ K ^ 2 * formAt h.inner q b b

section Hyperbolic

variable (hj : IsBoundedEmbedding h j K) (hJ : (J : Set ℝ).OrdConnected)
include hj hJ

/-- **`J × F` has bounded fibres over the line of `t`.** -/
theorem hasBoundedFibres_flrw : HasBoundedFibres (flrwTime J h ha ha0).causality (lineTime.restrict J).causality (⟨Prod.fst, continuous_fst⟩ : C(J × F, J)) fun x ↦ j x.2 where
  isClosedEmbedding := (IsClosedEmbedding.id (X := J)).prodMap hj.isClosedEmbedding
  map_le U x y hxy := (warpedTime_isWarpedProductWith (lineTime.restrict J)).le_fst (fun _ hx ↦ hx) hxy
  bound s := by
    refine ⟨⊤, trivial, fun t ↦ K * flrwConformalTime a s t, ?_, fun x y hxy ↦ ?_⟩
    · exact (((hasDerivAt_flrwConformalTime hJ ha ha0 s.2 s.2).continuousAt.comp (f := fun t : J ↦ t.1) continuous_subtype_val.continuousAt)).const_mul K
    · rw [← mul_sub, ContinuousMap.coe_mk, flrwConformalTime_sub hJ ha ha0 s.2 x.1.2 y.1.2]
      exact flrwTime_norm_sub_le hJ hj.contMDiff hj.pos hj.bound hxy

variable [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ F] [FiniteDimensional ℝ W] (haC : ContDiffOn ℝ 2 a J) (hh : IsCkForm h.inner 2)
include haC hh

/-- **`(J × F, -dt² + a(t)² h)` is globally hyperbolic** in ETT's sense, which is O'Neill's. -/
theorem flrwTime_globallyHyperbolic : (flrwTime J h ha ha0).causality.GloballyHyperbolic := by
  haveI : T2Space F := .of_injective_continuous hj.isClosedEmbedding.injective hj.isClosedEmbedding.continuous
  haveI : ProperSpace W := FiniteDimensional.proper ℝ W
  haveI : IsManifold 𝓘(ℝ, E') 3 F := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  exact (hasBoundedFibres_flrw hj hJ).globallyHyperbolic (flrwTime J h ha ha0).causality_causallyArcConnected (lineTime.restrict J).causality_tarentin
    (lineTime_restrict_globallyHyperbolic hJ) (isLocallyClosedLE_causality (flrwMetric_isCkMetric ha ha0 hh haC) _)

/-- **Every slice `{t₀} × F` is a Cauchy surface**, for the continuous causal curves (ETT's notion). -/
theorem flrwTime_isCauchySurface (t₀ : J) : (flrwTime J h ha ha0).causality.IsCauchySurface {x | x.1 = t₀} := by
  haveI : T2Space F := .of_injective_continuous hj.isClosedEmbedding.injective hj.isClosedEmbedding.continuous
  haveI : ProperSpace W := FiniteDimensional.proper ℝ W
  haveI : IsManifold 𝓘(ℝ, E') 3 F := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  haveI : IsManifold 𝓘(ℝ, E') 2 F := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hc := (flrwTime_globallyHyperbolic (ha := ha) (ha0 := ha0) hj hJ haC hh).1
  exact (hasBoundedFibres_flrw hj hJ).isCauchySurface (flrwTime J h ha ha0).causality_causallyArcConnected (lineTime.restrict J).causality_tarentin
    (lineTime_restrict_globallyHyperbolic hJ) (isLocallyClosedLE_causality (flrwMetric_isCkMetric ha ha0 hh haC) _) (lineTime.restrict J).causality_causallyArcConnected
    (fun x ↦ (Jplus_Jminus_ne_singleton hc x).1) (fun x ↦ (Jplus_Jminus_ne_singleton hc x).2) (flrwTime J h ha ha0).causality_tarentin (lineTime_restrict_isCauchySurface hJ t₀)

/-- **A past-inextensible causal curve meets every slice that is before one of its points**, so `t` tends to `inf J` along it (`:1061`). -/
theorem flrwTime_exists_mem_slice {I : Set ℝ} {c : ℝ → J × F} (hc : (flrwTime J h ha ha0).causality.PastInextensible ⊤ I c) {u : ℝ} (hu : u ∈ I) {t₀ : J} (ht₀ : t₀ < (c u).1) :
    ∃ v ∈ I, (c v).1 = t₀ := by
  haveI : T2Space F := .of_injective_continuous hj.isClosedEmbedding.injective hj.isClosedEmbedding.continuous
  haveI : ProperSpace W := FiniteDimensional.proper ℝ W
  haveI : SecondCountableTopology F := hj.isClosedEmbedding.isEmbedding.secondCountableTopology
  exact hc.exists_mem_of_mem_Iplus (flrwTime_isCauchySurface hj hJ haC hh t₀) (flrwTime J h ha ha0).causality_causallyArcConnected
    (flrwTime_globallyHyperbolic (ha := ha) (ha0 := ha0) hj hJ haC hh).1
    ⟨u, hu, Causal.Precausality.mem_Iplus.2 ⟨(t₀, (c u).2), rfl, flrwTime_lt_slice (c u).2 ht₀ (hJ.out t₀.2 (c u).1.2)⟩⟩

end Hyperbolic

/-! ### The slices as hypersurfaces -/

section Hypersurface

/-- The slice `{t₀} × F`, `q ↦ (t₀, q)`. -/
def timeSlice (t₀ : J) (q : F) : J × F := (t₀, q)

omit [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F] in
theorem range_timeSlice (t₀ : J) : range (timeSlice (F := F) t₀) = {x | x.1 = t₀} := by
  ext x
  exact ⟨by rintro ⟨q, rfl⟩; rfl, fun hx ↦ ⟨x.2, Prod.ext (Eq.symm hx) rfl⟩⟩

/-- **The slices are spacelike**: the induced metric is `a(t₀)² h`. -/
theorem isSpacelikeHypersurface_timeSlice [FiniteDimensional ℝ E'] (t₀ : J) : (flrwMetric J h ha ha0).IsSpacelikeHypersurface E' (timeSlice (F := F) t₀) where
  contMDiff := contMDiff_prodMk contMDiff_const contMDiff_id
  injective _ _ hq := congrArg Prod.snd hq
  finrank_add_one := by rw [finrank_prod, finrank_self, add_comm]
  val_pos q v hv := by
    have e : (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, ℝ × E') (timeSlice (F := F) t₀) q v : ℝ × E') = (0, v) :=
      congrArg (fun L : E' →L[ℝ] (ℝ × E') ↦ L v) (hasMFDerivAt_prodMk (hasMFDerivAt_const t₀ q) (hasMFDerivAt_id q)).mfderiv
    have key : ∀ w : ℝ × E', w = (0, v) → 0 < (flrwMetric J h ha ha0).form (timeSlice t₀ q) w w := by
      rintro _ rfl
      change 0 < sumForm ((lineMetric.restrict J).form t₀) (a t₀ ^ 2 • formAt h.inner q) (0, v) (0, v)
      rw [sumForm_apply, map_zero, zero_add]
      exact mul_pos (pow_pos (ha0 _ t₀.2) 2) (h.pos q v hv)
    exact key _ e

variable (hj : IsBoundedEmbedding h j K) (hJ : (J : Set ℝ).OrdConnected) [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ F] [FiniteDimensional ℝ W]
  (haC : ContDiffOn ℝ 2 a J) (hh : IsCkForm h.inner 2) (hE' : 1 ≤ finrank ℝ E')
include hj hJ haC hh hE'

/-- **Every slice is a Cauchy hypersurface in Sbierski's sense** (1507.00601, Definition 2.12): a smooth embedded hypersurface met exactly once by every inextendible timelike curve. -/
theorem flrwTime_isCauchyHypersurface (t₀ : J) : (flrwTime J h ha ha0).IsCauchyHypersurface E' (timeSlice (F := F) t₀) := by
  refine TimeOrientation.isCauchyHypersurface_of_isCauchySurface (by rw [finrank_prod, finrank_self]; omega) ?_
    (by rw [range_timeSlice]; exact flrwTime_isCauchySurface hj hJ haC hh t₀)
  exact (isSpacelikeHypersurface_timeSlice (h := h) (ha := ha) (ha0 := ha0) t₀).isEmbeddedHypersurface (contMDiff_prodMk contMDiff_const contMDiff_id)
    (.of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd (by unfold timeSlice; fun_prop))

/-- **`(J × F, -dt² + a² h)` is globally hyperbolic in Sbierski's sense**: it has a Cauchy hypersurface. -/
theorem flrwTime_hasCauchyHypersurface [Nonempty J] : (flrwTime J h ha ha0).HasCauchyHypersurface :=
  ⟨E', inferInstance, inferInstance, F, inferInstance, inferInstance, timeSlice (Classical.arbitrary J), flrwTime_isCauchyHypersurface hj hJ haC hh hE' _⟩

end Hypersurface

/-! ### Without particle horizons -/

section Horizon

variable (J a) in
/-- **No particle horizons, for the interval `J`**: `∫_t^s dt'/a` is not bounded for `t < s` in `J`; it increases as `t` decreases, so it tends to `∞`. For `J = ]0, ∞[` it is `∫_0^1 dt/a = ∞` (`hasNoHorizon_iff`). -/
def HasNoHorizon : Prop := ∀ s ∈ J, ∀ L : ℝ, ∃ t ∈ J, t < s ∧ L < flrwConformalTime a t s

variable (hJ : (J : Set ℝ).OrdConnected) {L : ℝ} (hL : 0 ≤ L) (hF : JoinedWithSpeed h L) (hH : HasNoHorizon J a)
include hJ hL hF hH

/-- **A whole slice, as early as one wants, is in the past of a point** (`:736–741`). -/
theorem exists_slice_subset_past (x : J × F) (s : J) : ∃ t₀ : J, t₀ < s ∧ {y : J × F | y.1 = t₀} ⊆ (flrwTime J h ha ha0).causality.Iminus ⊤ {x} := by
  -- `L + |∫_s^{t(x)}|` before `s ⊓ t(x)`
  obtain ⟨t, ht, h1, h2⟩ := hH (min s.1 x.1.1) (by rcases min_choice s.1 x.1.1 with e | e <;> rw [e]; exacts [s.2, x.1.2]) L
  refine ⟨⟨t, ht⟩, h1.trans_le (min_le_left _ _), ?_⟩
  rintro ⟨t', q⟩ rfl
  have hm : min s.1 x.1.1 ∈ J := by rcases min_choice s.1 x.1.1 with e | e <;> rw [e]; exacts [s.2, x.1.2]
  have h3 : flrwConformalTime a t (min s.1 x.1.1) ≤ flrwConformalTime a t x.1 := by
    have h4 := flrwConformalTime_sub hJ ha ha0 ht hm x.1.2
    rcases (min_le_right s.1 x.1.1).eq_or_lt with e | e
    · rw [e]
    · linarith [flrwConformalTime_pos hJ ha ha0 hm x.1.2 e]
  exact Causal.Precausality.mem_Iminus_singleton.2 (flrwTime_lt_of_flrwConformalTime hJ hL hF (s := ⟨t, ht⟩) (t := x.1) (h1.trans_le (min_le_right _ _)) (h2.trans_le h3) q x.2)

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {j : F → W} {K : ℝ} (hj : IsBoundedEmbedding h j K)
  [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ F] [FiniteDimensional ℝ W] (haC : ContDiffOn ℝ 2 a J) (hh : IsCkForm h.inner 2)
include hj haC hh

/-- **(B)**: the chronological past of every point contains a Cauchy surface. -/
theorem flrwTime_exists_isCauchySurface_subset_past (x : J × F) :
    ∃ S, (flrwTime J h ha ha0).causality.IsCauchySurface S ∧ S ⊆ (flrwTime J h ha ha0).causality.Iminus ⊤ {x} := by
  obtain ⟨t₀, -, h1⟩ := exists_slice_subset_past (ha := ha) (ha0 := ha0) hJ hL hF hH x x.1
  exact ⟨_, flrwTime_isCauchySurface hj hJ haC hh t₀, h1⟩

/-- **(A)**: the chronological futures of the points of a past-inextensible causal curve cover the spacetime. -/
theorem flrwTime_iUnion_future {I : Set ℝ} {c : ℝ → J × F} (hc : (flrwTime J h ha ha0).causality.PastInextensible ⊤ I c) :
    ⋃ u ∈ I, (flrwTime J h ha ha0).causality.Iplus ⊤ {c u} = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨u, hu⟩ := hc.1.1
  obtain ⟨t₀, h1, h2⟩ := exists_slice_subset_past (ha := ha) (ha0 := ha0) hJ hL hF hH x (c u).1
  obtain ⟨v, hv, h3⟩ := flrwTime_exists_mem_slice hj hJ haC hh hc hu h1
  exact mem_iUnion₂.2 ⟨v, hv, Causal.Precausality.mem_Iplus_singleton.2 (Causal.Precausality.mem_Iminus_singleton.1 (h2 h3))⟩

end Horizon

end WarpedProduct
end Lorentz
