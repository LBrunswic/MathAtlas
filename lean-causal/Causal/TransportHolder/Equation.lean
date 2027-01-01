import Causal.TransportHolder.Commutator
import Causal.Dominating
import Causal.TransportContinuous
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The equation `∂ₜu + div(f u) + c u = 0` in the weak sense, for solutions which are Hölder in `x`

Programme target `T-loc-transport-holder` (`programme/roadmap.toml`), result R15 of `programme/pde/atlas.toml`: the definition of the equation. **No label is marked**: there is no paper
and no ledger.

`E` is a normed space of finite dimension, with a Haar measure as its volume (a Euclidean space, for instance), `z = (t, x) ∈ ℝ × E`, `f : ℝ × E → E`. `dψ` is the derivative, so
`∂ₜψ + f · ∇ψ = dψ(1, f)` and `f · ∇ψ = dψ(0, f)`: there is no metric.

* `LocHolder a F W`: near each point of `W`, `‖F(t, x) - F(t, x')‖ ≤ A ‖x - x'‖^a`. `LocBdd g W`: `g` is measurable, and bounded near each point of `W`.
* `HasWeakDiv f g W`: **`div f = g` on `W`, in `x`, in the weak sense**: `∫ dψ(0, f) = -∫ ψ g` for each test function `ψ` (`C^∞`, with compact support in `W`).
* **`IsWeakTransport f c a u W`**: `u` is continuous on `W`, `LocHolder a u W`, and `∫ u dψ(1, f) = ∫ c u ψ` for each test function.
* **`weakTransport Ω f c a : Causal.Equation Ω ℝ`**: the maps which satisfy this near each point of the open set `Ω`. It is a `Causal.localEquation`, so it is a sheaf.
  **`mem_weakTransport_iff`**: on an open set `U` its solutions are the `u` with `IsWeakTransport f c a u U`: the test functions are those of `U`, by a partition of unity.

With `c = 0` this is `∂ₜu + div(f u) = 0` (`weakTransport_zero_isSolution_iff`); if `div f = g`, `c = -g` is `∂ₜu + f · ∇u = 0`.

## SCOPE (disclosed)

* The solutions are maps which are continuous in `(t, x)`, not classes of maps.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory Measure TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Causal.HolderTransport

/-! ### Test functions -/

section Test

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ψ : V → ℝ} {W W' : Set V}

theorem IsTest.mono (h : IsTest ψ W') (hW : W' ⊆ W) : IsTest ψ W := ⟨h.1, h.2, h.3.trans hW⟩

theorem IsTest.eq_zero (h : IsTest ψ W) {x : V} (hx : x ∉ W) : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hc ↦ hx (h.subset hc)

theorem fderiv_eq_zero_of_notMem {x : V} (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x = 0 := by
  by_contra hc
  exact hx (support_fderiv_subset ℝ hc)

theorem IsTest.fderiv_eq_zero (h : IsTest ψ W) {x : V} (hx : x ∉ W) : fderiv ℝ ψ x = 0 := fderiv_eq_zero_of_notMem fun hc ↦ hx (h.subset hc)

variable [FiniteDimensional ℝ V]

/-- **A partition of unity**: a test function on `W` is a finite sum of test functions, each with support in one of the given neighbourhoods. -/
theorem IsTest.exists_sum (h : IsTest ψ W) {N : V → Set V} (hN : ∀ z ∈ W, N z ∈ 𝓝 z) :
    ∃ (T : Finset (tsupport ψ)) (χ : tsupport ψ → V → ℝ), (∀ i, IsTest (χ i) (N i ∩ W)) ∧ ψ = fun z ↦ ∑ i ∈ T, χ i z := by
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V) (isClosed_tsupport ψ) (fun z : tsupport ψ ↦ interior (N z)) (fun _ ↦ isOpen_interior)
    fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.2 (hN z (h.subset hz))⟩
  have hfin := ρ.locallyFinite.finite_nonempty_inter_compact h.compact
  refine ⟨hfin.toFinset, fun i z ↦ ρ i z * ψ z, fun i ↦ ⟨(ρ i).contMDiff.contDiff.mul h.contDiff, h.compact.mul_left,
    subset_inter ((tsupport_mul_subset_left.trans (hρ i)).trans interior_subset) (tsupport_mul_subset_right.trans h.subset)⟩, ?_⟩
  funext z
  by_cases hz : z ∈ tsupport ψ
  · rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset, ρ.sum_eq_one hz, one_mul]
    intro i hi
    exact hfin.mem_toFinset.2 ⟨z, hi, hz⟩
  · have : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [this]

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsFiniteMeasureOnCompacts μ] {X : V → V} {h : V → ℝ}

omit [FiniteDimensional ℝ V] in
theorem integrable_fderiv_apply (hX : ContinuousOn X W) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ W) : Integrable (fun z ↦ fderiv ℝ ψ z (X z)) μ := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) fun z hz ↦ ?_).1
    (((hψ.continuous_fderiv one_ne_zero).continuousOn.clm_apply (hX.mono hs)).integrableOn_compact hc)
  by_contra h0; exact hz (by simp [fderiv_eq_zero_of_notMem h0])

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [IsFiniteMeasureOnCompacts μ] in
theorem integrable_mul_test (hh : ∀ K ⊆ W, IsCompact K → IntegrableOn h K μ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ W) :
    Integrable (fun z ↦ ψ z * h z) μ := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) fun z hz ↦ ?_).1 ((hh _ hs hc).continuousOn_mul hψ.continuousOn hc)
  by_contra h0; exact hz (by simp [image_eq_zero_of_notMem_tsupport h0])

/-- **The equation `-div X = h` in the weak sense is local.** -/
theorem integral_eq_of_local (hX : ContinuousOn X W) (hh : ∀ K ⊆ W, IsCompact K → IntegrableOn h K μ)
    (hloc : ∀ p ∈ W, ∃ N ∈ 𝓝 p, ∀ ψ, IsTest ψ N → ∫ z, fderiv ℝ ψ z (X z) ∂μ = ∫ z, ψ z * h z ∂μ) (hψ : IsTest ψ W) :
    ∫ z, fderiv ℝ ψ z (X z) ∂μ = ∫ z, ψ z * h z ∂μ := by
  choose! N hN hE using hloc
  obtain ⟨T, χ, hχ, e⟩ := hψ.exists_sum hN
  have i1 : ∀ i ∈ T, Integrable (fun z ↦ fderiv ℝ (χ i) z (X z)) μ := fun i _ ↦
    integrable_fderiv_apply hX ((hχ i).contDiff.of_le (by simp)) (hχ i).compact ((hχ i).subset.trans inter_subset_right)
  have i2 : ∀ i ∈ T, Integrable (fun z ↦ χ i z * h z) μ := fun i _ ↦
    integrable_mul_test hh (hχ i).contDiff.continuous (hχ i).compact ((hχ i).subset.trans inter_subset_right)
  have hd : ∀ z, fderiv ℝ ψ z (X z) = ∑ i ∈ T, fderiv ℝ (χ i) z (X z) := fun z ↦ by
    rw [show fderiv ℝ ψ z = fderiv ℝ (fun z ↦ ∑ i ∈ T, χ i z) z from congrArg (fderiv ℝ · z) e,
      fderiv_fun_sum fun i _ ↦ (hχ i).contDiff.differentiable (by simp) z, _root_.sum_apply]
  have hd' : ∀ z, ψ z * h z = ∑ i ∈ T, χ i z * h z := fun z ↦ by rw [← Finset.sum_mul, congrFun e z]
  simp only [hd, hd']
  rw [integral_finsetSum T i1, integral_finsetSum T i2]
  exact Finset.sum_congr rfl fun i _ ↦ hE i (hψ.subset i.2) _ ((hχ i).mono inter_subset_left)

end Test

/-! ### The equation on an open set -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [NormedAddCommGroup X] {a : ℝ} {W W' : Set (ℝ × E)}

/-- **Locally uniformly Hölder in `x`**, of exponent `a`: near each point of `W`, `‖F(t, x) - F(t, x')‖ ≤ A ‖x - x'‖^a`. -/
def LocHolder (a : ℝ) (F : ℝ × E → X) (W : Set (ℝ × E)) : Prop :=
  ∀ p ∈ W, ∃ N ∈ 𝓝 p, ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ N, ∀ z' ∈ N, z.1 = z'.1 → ‖F z - F z'‖ ≤ A * ‖z.2 - z'.2‖ ^ a

omit [NormedSpace ℝ E] in
theorem LocHolder.mono {F : ℝ × E → X} (h : LocHolder a F W) (hW : W' ⊆ W) : LocHolder a F W' := fun p hp ↦ h p (hW hp)

omit [NormedSpace ℝ E] in
theorem LocHolder.congr {F G : ℝ × E → X} (h : LocHolder a F W) (hW : IsOpen W) (hFG : EqOn F G W) : LocHolder a G W := fun p hp ↦ by
  obtain ⟨N, hN, A, hA, h1⟩ := h p hp
  refine ⟨N ∩ W, inter_mem hN (hW.mem_nhds hp), A, hA, fun z hz z' hz' e ↦ ?_⟩
  rw [← hFG hz.2, ← hFG hz'.2]
  exact h1 z hz.1 z' hz'.1 e

omit [NormedSpace ℝ E] in
theorem LocHolder.sub {F G : ℝ × E → X} (h : LocHolder a F W) (h' : LocHolder a G W) : LocHolder a (fun z ↦ F z - G z) W := fun p hp ↦ by
  obtain ⟨N, hN, A, hA, h1⟩ := h p hp
  obtain ⟨N', hN', A', hA', h2⟩ := h' p hp
  refine ⟨N ∩ N', inter_mem hN hN', A + A', add_nonneg hA hA', fun z hz z' hz' e ↦ ?_⟩
  have e1 : F z - G z - (F z' - G z') = (F z - F z') - (G z - G z') := by abel
  rw [e1, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h1 z hz.1 z' hz'.1 e) (h2 z hz.2 z' hz'.2 e))

omit [NormedSpace ℝ E] in
/-- A smaller exponent is allowed. -/
theorem LocHolder.of_le {F : ℝ × E → X} (h : LocHolder a F W) {b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : LocHolder b F W := fun p hp ↦ by
  obtain ⟨N, hN, A, hA, h1⟩ := h p hp
  refine ⟨N ∩ Metric.ball p (1 / 2), inter_mem hN (Metric.ball_mem_nhds p (by norm_num)), A, hA, fun z hz z' hz' e ↦ (h1 z hz.1 z' hz'.1 e).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hA
  have h2 : ‖z.2 - z'.2‖ ≤ 1 := by
    have h3 := dist_triangle_right z z' p
    have h4 := Metric.mem_ball.1 hz.2
    have h5 := Metric.mem_ball.1 hz'.2
    have h6 : dist z.2 z'.2 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [← dist_eq_norm]; linarith
  rcases (norm_nonneg (z.2 - z'.2)).eq_or_lt with h0 | h0
  · rw [← h0]
    rcases hb.eq_or_lt with rfl | hb0
    · rw [Real.rpow_zero]; exact Real.zero_rpow_le_one _
    · rw [Real.zero_rpow hb0.ne', Real.zero_rpow (hb0.trans_le hba).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge h0 h2 hba

/-- **The cut-off**: near a point of `W`, a continuous function which is Hölder in `x` is equal, on a ball, to a continuous function with compact support. -/
theorem LocHolder.exists_cutoff [FiniteDimensional ℝ E] [NormedSpace ℝ X] {F : ℝ × E → X} (h : LocHolder a F W) (hW : IsOpen W) (hF : ContinuousOn F W) {p : ℝ × E} (hp : p ∈ W) :
    ∃ R > 0, ∀ r, 0 < r → r ≤ R → Metric.closedBall p (3 * r) ⊆ W ∧ ∃ (F' : ℝ × E → X) (A : ℝ), Continuous F' ∧ HasCompactSupport F' ∧ (∀ z ∈ Metric.ball p (3 * r), F' z = F z) ∧
      0 ≤ A ∧ ∀ z ∈ Metric.ball p (3 * r), ∀ z' ∈ Metric.ball p (3 * r), z.1 = z'.1 → ‖F' z - F' z'‖ ≤ A * ‖z.2 - z'.2‖ ^ a := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨N, hN, A, hA, hH⟩ := h p hp
  obtain ⟨R, hR, hRb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (hW.mem_nhds hp) hN)
  refine ⟨R / 4, by positivity, fun r hr hrR ↦ ?_⟩
  have h3W : Metric.closedBall p (3 * r) ⊆ W ∩ N := (Metric.closedBall_subset_closedBall (by linarith)).trans hRb
  have hb3 : Metric.ball p (3 * r) ⊆ Metric.closedBall p (3 * r) := Metric.ball_subset_closedBall
  let κ : ContDiffBump p := ⟨3 * r, 4 * r, by positivity, by linarith⟩
  have hκs : tsupport κ ⊆ W := by
    rw [κ.tsupport_eq]
    exact fun z hz ↦ (hRb (Metric.closedBall_subset_closedBall (show 4 * r ≤ R by linarith) hz)).1
  have e : ∀ z ∈ Metric.ball p (3 * r), κ z • F z = F z := fun z hz ↦ by rw [κ.one_of_mem_closedBall (hb3 hz), one_smul]
  refine ⟨fun z hz ↦ (h3W hz).1, fun z ↦ κ z • F z, A, (κ.continuous.continuousOn.smul hF).continuous_of_tsupport_subset hW ((tsupport_smul_subset_left _ _).trans hκs),
    κ.hasCompactSupport.smul_right, e, hA, fun z hz z' hz' e' ↦ ?_⟩
  dsimp only
  rw [e z hz, e z' hz']
  exact hH z (h3W (hb3 hz)).2 z' (h3W (hb3 hz')).2 e'

variable [MeasureSpace E]

/-- **Locally bounded and measurable** on `W`. -/
structure LocBdd (g : ℝ × E → ℝ) (W : Set (ℝ × E)) : Prop where
  measurable : AEStronglyMeasurable g (volume.restrict W)
  bounded : ∀ p ∈ W, ∃ N ∈ 𝓝 p, ∃ K : ℝ, ∀ z ∈ N, |g z| ≤ K

omit [NormedSpace ℝ E] in
theorem LocBdd.mono {g : ℝ × E → ℝ} (h : LocBdd g W) (hW : W' ⊆ W) : LocBdd g W' := ⟨h.1.mono_set hW, fun p hp ↦ h.2 p (hW hp)⟩

omit [NormedSpace ℝ E] in
theorem LocBdd.zero : LocBdd (0 : ℝ × E → ℝ) W := ⟨aestronglyMeasurable_const, fun _ _ ↦ ⟨univ, univ_mem, 0, by simp⟩⟩

/-- **`div f = g` on `W`, in the variable `x`, in the weak sense.** -/
def HasWeakDiv (f : ℝ × E → E) (g : ℝ × E → ℝ) (W : Set (ℝ × E)) : Prop := ∀ ψ, IsTest ψ W → ∫ z, fderiv ℝ ψ z (0, f z) = -∫ z, g z * ψ z

theorem HasWeakDiv.mono {f : ℝ × E → E} {g : ℝ × E → ℝ} (h : HasWeakDiv f g W) (hW : W' ⊆ W) : HasWeakDiv f g W' := fun ψ hψ ↦ h ψ (hψ.mono hW)

/-- **A weak solution of `∂ₜu + div(f u) + c u = 0` on `W`, of class `C^{0,a}` in `x`.** -/
structure IsWeakTransport (f : ℝ × E → E) (c : ℝ × E → ℝ) (a : ℝ) (u : ℝ × E → ℝ) (W : Set (ℝ × E)) : Prop where
  continuousOn : ContinuousOn u W
  holder : LocHolder a u W
  integral_eq : ∀ ψ, IsTest ψ W → ∫ z, u z * fderiv ℝ ψ z (1, f z) = ∫ z, c z * u z * ψ z

variable {f : ℝ × E → E} {c g : ℝ × E → ℝ} {u v : ℝ × E → ℝ}

theorem IsWeakTransport.mono (h : IsWeakTransport f c a u W) (hW : W' ⊆ W) : IsWeakTransport f c a u W' :=
  ⟨h.1.mono hW, h.2.mono hW, fun ψ hψ ↦ h.3 ψ (hψ.mono hW)⟩

theorem IsWeakTransport.congr (h : IsWeakTransport f c a u W) (hW : IsOpen W) (huv : EqOn u v W) : IsWeakTransport f c a v W := by
  refine ⟨h.1.congr huv.symm, h.2.congr hW huv, fun ψ hψ ↦ ?_⟩
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)) ((h.3 ψ hψ).trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
  · by_cases hx : x ∈ W
    · simp only [huv hx]
    · simp only [hψ.fderiv_eq_zero hx, zero_apply, mul_zero]
  · by_cases hx : x ∈ W
    · simp only [huv hx]
    · simp only [hψ.eq_zero hx, mul_zero]

/-- The equation, with the vector field `u (1, f)`. -/
theorem IsWeakTransport.integral_eq' (h : IsWeakTransport f c a u W) {ψ : ℝ × E → ℝ} (hψ : IsTest ψ W) :
    ∫ z, fderiv ℝ ψ z (u z • ((1 : ℝ), f z)) = ∫ z, ψ z * (c z * u z) := by
  simp only [map_smul, smul_eq_mul, mul_comm (ψ _)]
  exact h.3 ψ hψ

variable [BorelSpace E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

omit [BorelSpace E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
variable (E) in
theorem borelSpace_prod [BorelSpace E] [FiniteDimensional ℝ E] : BorelSpace (ℝ × E) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  infer_instance

variable (E) in
theorem isAddHaarMeasure_prod : (volume : Measure (ℝ × E)).IsAddHaarMeasure := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  rw [Measure.volume_eq_prod]; infer_instance

attribute [local instance] borelSpace_prod isAddHaarMeasure_prod

theorem LocBdd.integrableOn (h : LocBdd g W) {K : Set (ℝ × E)} (hK : K ⊆ W) (hKc : IsCompact K) : IntegrableOn g K := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ K ∩ K, |g z| ≤ M := by
    refine hKc.induction_on (p := fun s ↦ ∃ M : ℝ, ∀ z ∈ s ∩ K, |g z| ≤ M) ⟨0, by simp⟩ (fun s t hst ⟨M, h⟩ ↦ ⟨M, fun z hz ↦ h z ⟨hst hz.1, hz.2⟩⟩)
      (fun s t ⟨M, h⟩ ⟨M', h'⟩ ↦ ⟨max M M', fun z hz ↦ hz.1.elim (fun h1 ↦ (h z ⟨h1, hz.2⟩).trans (le_max_left _ _)) fun h1 ↦
        (h' z ⟨h1, hz.2⟩).trans (le_max_right _ _)⟩) fun p hp ↦ ?_
    obtain ⟨N, hN, M, hM⟩ := h.2 p (hK hp)
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, M, fun z hz ↦ hM z hz.1⟩
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  exact Integrable.of_bound (h.1.mono_set hK) M ((ae_restrict_iff' hKc.measurableSet).2 (Eventually.of_forall fun z hz ↦ hM z ⟨hz, hz⟩))

/-- The product with a continuous function. -/
theorem LocBdd.integrableOn_mul (h : LocBdd g W) (hu : ContinuousOn u W) {K : Set (ℝ × E)} (hK : K ⊆ W) (hKc : IsCompact K) : IntegrableOn (fun z ↦ g z * u z) K :=
  (h.integrableOn hK hKc).mul_continuousOn (hu.mono hK) hKc

/-- **The weak equation is local**: it is enough to have it near each point. -/
theorem IsWeakTransport.of_local (hf : ContinuousOn f W) (hc : LocBdd c W) (h : ∀ p ∈ W, ∃ N ∈ 𝓝 p, IsWeakTransport f c a u N) : IsWeakTransport f c a u W := by
  have hu : ContinuousOn u W := fun p hp ↦ by
    obtain ⟨N, hN, h1⟩ := h p hp
    exact (h1.1.continuousAt hN).continuousWithinAt
  refine ⟨hu, fun p hp ↦ ?_, fun ψ hψ ↦ ?_⟩
  · obtain ⟨N, hN, h1⟩ := h p hp
    exact h1.2 p (mem_of_mem_nhds hN)
  · have h1 := integral_eq_of_local (μ := volume) (X := fun z ↦ u z • ((1 : ℝ), f z)) (h := fun z ↦ c z * u z) (hu.smul (continuousOn_const.prodMk hf))
      (fun K hK hKc ↦ hc.integrableOn_mul hu hK hKc) (fun p hp ↦ by
        obtain ⟨N, hN, h2⟩ := h p hp
        exact ⟨N, hN, fun ψ hψ ↦ h2.integral_eq' hψ⟩) hψ
    simpa only [map_smul, smul_eq_mul, mul_comm (ψ _)] using h1

/-- **The difference of two weak solutions is a weak solution.** -/
theorem IsWeakTransport.sub (hf : ContinuousOn f W) (hc : LocBdd c W) (h : IsWeakTransport f c a u W) (h' : IsWeakTransport f c a v W) :
    IsWeakTransport f c a (fun z ↦ u z - v z) W := by
  refine ⟨h.1.sub h'.1, h.2.sub h'.2, fun ψ hψ ↦ ?_⟩
  have hX : ∀ {u : ℝ × E → ℝ}, ContinuousOn u W → Integrable fun z ↦ u z * fderiv ℝ ψ z (1, f z) := fun hu ↦ by
    have := integrable_fderiv_apply (μ := volume) (X := fun z ↦ _) (hu.smul (continuousOn_const (c := (1 : ℝ)) |>.prodMk hf)) (hψ.contDiff.of_le (by simp)) hψ.compact hψ.subset
    simpa only [map_smul, smul_eq_mul] using this
  have hY : ∀ {u : ℝ × E → ℝ}, ContinuousOn u W → Integrable fun z ↦ c z * u z * ψ z := fun hu ↦ by
    have := integrable_mul_test (μ := volume) (fun K hK hKc ↦ hc.integrableOn_mul hu hK hKc) hψ.contDiff.continuous hψ.compact hψ.subset
    simpa only [mul_comm (ψ _)] using this
  simp only [mul_sub, sub_mul]
  rw [integral_sub (hX h.1) (hX h'.1), integral_sub (hY h.1) (hY h'.1), h.3 ψ hψ, h'.3 ψ hψ]

/-! ### The equation on `Ω` -/

/-- **The equation `∂ₜu + div(f u) + c u = 0` on the open set `Ω` of `ℝ × E`, in the weak sense, for the `u` which are continuous, and locally uniformly Hölder in `x`, of exponent `a`.**
A map on an open set of `Ω` is a solution if it satisfies the weak equation near each point; see `mem_weakTransport_iff`. -/
def weakTransport (Ω : Opens (ℝ × E)) (f : ℝ × E → E) (c : ℝ × E → ℝ) (a : ℝ) : Equation Ω ℝ :=
  localEquation (fun u p ↦ ∃ W : Set (ℝ × E), IsOpen W ∧ (p : ℝ × E) ∈ W ∧ W ⊆ Ω ∧ IsWeakTransport f c a (zeroExt Ω u) W) <| by
    rintro u v p huv ⟨W, hWo, hpW, hWΩ, h⟩
    obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 huv
    have hO' : IsOpen (Subtype.val '' O) := Ω.isOpen.isOpenMap_subtype_val O hOo
    refine ⟨W ∩ Subtype.val '' O, hWo.inter hO', ⟨hpW, p, hpO, rfl⟩, inter_subset_left.trans hWΩ, (h.mono inter_subset_left).congr (hWo.inter hO') ?_⟩
    rintro _ ⟨-, z, hz, rfl⟩
    rw [zeroExt_of_mem z.2, zeroExt_of_mem z.2]
    exact hO hz

variable {Ω : Opens (ℝ × E)}

/-- **The solutions of `weakTransport Ω f c a` on an open set `U`**: the maps which are continuous and locally Hölder in `x` on `U`, and satisfy the weak equation with the test functions
of `U`. -/
theorem mem_weakTransport_iff (hf : ContinuousOn f Ω) (hc : LocBdd c Ω) {U : Opens Ω} {u : ℝ × E → ℝ} :
    (fun x : U ↦ u x.1.1) ∈ (weakTransport Ω f c a).Sol U ↔ IsWeakTransport f c a u (Subtype.val '' (U : Set Ω)) := by
  have hU : IsOpen (Subtype.val '' (U : Set Ω)) := Ω.isOpen.isOpenMap_subtype_val _ U.isOpen
  have hUΩ : Subtype.val '' (U : Set Ω) ⊆ Ω := by rintro _ ⟨z, -, rfl⟩; exact z.2
  refine (mem_localEquation_iff (f := fun p : Ω ↦ u p)).trans ?_
  have e : ∀ {W : Set (ℝ × E)}, W ⊆ Ω → EqOn (zeroExt Ω fun p : Ω ↦ u p) u W := fun hW z hz ↦ zeroExt_of_mem (hW hz)
  constructor
  · intro h
    refine .of_local (hf.mono hUΩ) (hc.mono hUΩ) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨W, hWo, hpW, hWΩ, h1⟩ := h p hp
    exact ⟨W, hWo.mem_nhds hpW, h1.congr hWo (e hWΩ)⟩
  · intro h p hp
    exact ⟨_, hU, ⟨p, hp, rfl⟩, hUΩ, h.congr hU (e hUΩ).symm⟩

/-- A solution on `U` is the restriction of a function which satisfies the weak equation. -/
theorem isWeakTransport_zeroExt (hf : ContinuousOn f Ω) (hc : LocBdd c Ω) {U : Opens Ω} {v : U → ℝ} (hv : v ∈ (weakTransport Ω f c a).Sol U) :
    IsWeakTransport f c a (zeroExt Ω (zeroExt U v)) (Subtype.val '' (U : Set Ω)) := by
  refine (mem_weakTransport_iff hf hc).1 ?_
  convert hv using 1
  funext x
  rw [zeroExt_of_mem x.1.2, zeroExt_of_mem x.2]

/-- **The solutions on the whole `Ω`.** -/
theorem weakTransport_isSolution_iff (hf : ContinuousOn f Ω) (hc : LocBdd c Ω) {u : ℝ × E → ℝ} :
    (weakTransport Ω f c a).IsSolution (fun p : Ω ↦ u p) ↔ IsWeakTransport f c a u Ω := by
  have h := mem_weakTransport_iff (a := a) hf hc (U := ⊤) (u := u)
  have e : Subtype.val '' ((⊤ : Opens Ω) : Set Ω) = Ω := by simp
  rw [e] at h
  exact h

/-- **The equation of the target**, `∂ₜu + div(f u) = 0`: `u` is continuous, locally uniformly Hölder in `x`, and `∫ u (∂ₜψ + f · ∇ψ) = 0` for each test function `ψ`. -/
theorem weakTransport_zero_isSolution_iff (hf : ContinuousOn f Ω) {u : ℝ × E → ℝ} : (weakTransport Ω f 0 a).IsSolution (fun p : Ω ↦ u p) ↔
    ContinuousOn u Ω ∧ LocHolder a u Ω ∧ ∀ ψ : ℝ × E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω → ∫ z, u z * fderiv ℝ ψ z (1, f z) = 0 := by
  rw [weakTransport_isSolution_iff hf .zero]
  constructor
  · intro h
    exact ⟨h.1, h.2, fun ψ h1 h2 h3 ↦ (h.3 ψ ⟨h1, h2, h3⟩).trans (by simp)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun ψ hψ ↦ (h3 ψ hψ.1 hψ.2 hψ.3).trans (by simp)⟩

end Causal.HolderTransport
