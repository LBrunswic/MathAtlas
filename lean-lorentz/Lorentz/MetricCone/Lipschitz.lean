import Lorentz.MetricCone.Pair
import Lorentz.ConvexCausality.GloballyHyperbolic
import Lorentz.NoUGHDFlat.Bounded

/-!
# Locally Lipschitz metrics: what separates the two `≤`

Programme target `T-cone-metric-instance` (DEC-343); it bears on OQ-180, which is not ruled. No label. `g` is a time-oriented Lorentzian
metric, `C = τ.causality` (piecewise C¹ curves) and `D = τ.coneCausality` (locally Lipschitz curves). Their `≪` is the same.

For `g` locally Lipschitz on a C² manifold of finite dimension:

* `coneCausality_pushUp`, `coneCausality_causallyPlain`: `D` has push-up and is causally plain.
* `mem_closure_lt_of_coneCausality_le`: `x ≤_U y` in `D` implies that `(x, y)` is in the closure of `≪_U`. So the two `≤_U` have the same closure.
* **`causality_eq_coneCausality_iff`: `C = D` if and only if the `≤` of `C` is locally closed**, on arbitrarily small open sets.

`causality_eq_coneCausality`: for a C² metric (on a Hausdorff C³ manifold) **`C = D`**, on every open set.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Bundle Relation MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- **`≤` is locally closed on arbitrarily small open sets.** `Lorentz.IsLocallyClosedLE` asks one open set about each point, and it
may be large. -/
def IsLocallyClosedLEBasis {N : Type*} [TopologicalSpace N] (C : Causal.Causality N) : Prop :=
  ∀ x : N, ∀ W ∈ 𝓝 x, ∃ V : Opens N, x ∈ V ∧ (V : Set N) ⊆ W ∧
    ∀ a ∈ V, ∀ b ∈ V, (a, b) ∈ closure {p : N × N | C.le V p.1 p.2} → C.le V a b

theorem IsLocallyClosedLEBasis.isLocallyClosedLE {N : Type*} [TopologicalSpace N] {C : Causal.Causality N}
    (h : IsLocallyClosedLEBasis C) : IsLocallyClosedLE C := fun x ↦ by
  obtain ⟨V, h1, -, h2⟩ := h x univ univ_mem
  exact ⟨V, h1, h2⟩

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g}

/-- **For every continuous metric the `≤` of locally Lipschitz curves is locally closed.** -/
theorem coneCausality_isLocallyClosedLEBasis [FiniteDimensional ℝ E] (τ : TimeOrientation g) : IsLocallyClosedLEBasis τ.coneCausality :=
  fun x _ hN ↦ τ.coneCausality_exists_closed x hN

theorem coneCausality_isLocallyClosedLE [FiniteDimensional ℝ E] (τ : TimeOrientation g) : IsLocallyClosedLE τ.coneCausality :=
  τ.coneCausality_isLocallyClosedLEBasis.isLocallyClosedLE

/-! ### Push-up -/

/-- **A locally Lipschitz causal curve is a causal path of the Lipschitz model.** -/
theorem IsLipschitzModel.le_model_cone {n : ℕ} {e : OpenPartialHomeomorph M E} {A : E ≃L[ℝ] Causal.Minkowski n}
    {L : Causal.LipschitzMetric n} {U V : Opens M} {x y : M} (h : τ.IsLipschitzModel e A L U) (hV : V ≤ U)
    (hxy : τ.coneCausality.le V x y) : L.causality.le (h.image hV) (A (e x)) (A (e y)) := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hxy
  have hsrc : ∀ t ∈ Icc a b, γ t ∈ e.source := fun t ht ↦ h.subset _ (hV (hγ.mem t ht))
  have hf : ∀ z ∈ e.source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Causal.Minkowski n) 1 (fun z ↦ A (e z)) z := fun z hz ↦
    (contMDiffAt_iff_contDiffAt.2 A.contDiff.contDiffAt).comp z (contMDiffAt_of_mem_maximalAtlas h.mem_maximalAtlas hz)
  -- a global Lipschitz constant over the compact interval
  have hloc : LocallyLipschitzOn (Icc a b) fun t ↦ A (e (γ t)) := fun t ht ↦ (hγ.lip t ht).comp_vec (hf _ (hsrc t ht))
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨h.mem_image hV (hγ.mem a ⟨le_rfl, hγ.le⟩), .single ⟨fun t ↦ A (e (γ (projIcc a b hγ.le t))), a, b,
    ⟨hγ.le, ⟨K * (1 * 1), ?_⟩, fun t ht ↦ ?_, ?_⟩, by simp, by simp⟩⟩
  · rw [← lipschitzOnWith_univ]
    exact hK.comp (((LipschitzWith.subtype_val _).comp (LipschitzWith.projIcc hγ.le)).lipschitzOnWith (s := univ))
      fun t _ ↦ (projIcc a b hγ.le t).2
  · exact h.mem_image hV (hγ.mem _ (projIcc a b hγ.le t).2)
  · filter_upwards [hγ.vel_mem] with t ht hts
    obtain ⟨h1, h2⟩ := ht hts
    have hts' := Ioo_subset_Icc_self hts
    have h3 := ((contMDiffAt_of_mem_maximalAtlas h.mem_maximalAtlas (hsrc t hts')).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp t
      h1.hasMFDerivAt
    obtain ⟨D₁, hD₁⟩ : ∃ D : E →L[ℝ] E, D = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) := ⟨_, rfl⟩
    obtain ⟨D₂, hD₂⟩ : ∃ D : ℝ →L[ℝ] E, D = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t := ⟨_, rfl⟩
    have h3' : HasFDerivAt (fun t ↦ e (γ t)) (D₁.comp D₂) t := by
      rw [hD₁, hD₂]; exact hasMFDerivAt_iff_hasFDerivAt.1 h3
    have h4 : HasDerivAt (fun t ↦ e (γ t)) (D₁ (D₂ 1)) t := h3'.hasDerivAt
    rw [hD₁, hD₂] at h4
    have h5 : HasDerivAt (fun t ↦ A (e (γ t))) (chartD A e (γ t) (Causal.vel E γ t).2) t :=
      (A : E →L[ℝ] Causal.Minkowski n).hasFDerivAt.comp_hasDerivAt t h4
    refine ⟨_, h5.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Icc_mem_nhds hts.1 hts.2] with s hs
      rw [projIcc_of_mem _ hs]
    · rw [projIcc_of_mem _ hts']
      rcases h2 with h2 | h2
      · exact ((h.causal _ (hV (hγ.mem t hts')) _).1 h2).2
      · have key : ∀ w : E, w = 0 → L.FC (A (e (γ t))) (chartD A e (γ t) w) := by
          rintro _ rfl
          rw [map_zero]
          simp [Causal.LipschitzMetric.FC, Causal.Lorentz.FC]
        exact key _ h2

theorem IsLipschitzModel.cone_pushUpOn [CompleteSpace E] {n : ℕ} {e : OpenPartialHomeomorph M E} {A : E ≃L[ℝ] Causal.Minkowski n}
    {L : Causal.LipschitzMetric n} {U : Opens M} (h : τ.IsLipschitzModel e A L U) : τ.coneCausality.PushUpOn U :=
  (Causal.Causality.pushUpOn_top.2 (Causal.LipschitzMetric.pushUp (L := L))).of_map (f := fun x ↦ A (e x))
    fun _ hV ↦ ⟨h.image hV, le_top, fun _ _ ↦ h.le_model_cone hV,
      fun _ _ hxy ↦ (h.lt_model_iff hV (τ.coneCausality.lt_mem_left hxy) (τ.coneCausality.lt_mem_right hxy)).1
        (coneCausality_lt_iff.1 hxy),
      fun _ _ hx hy hxy ↦ coneCausality_lt_iff.2 ((h.lt_model_iff hV hx hy).2 hxy)⟩

section Lipschitz

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M]

/-- **Push-up for the locally Lipschitz curves**, for a locally Lipschitz metric. -/
theorem coneCausality_pushUp (hg : g.IsLocallyLipschitz) (τ : TimeOrientation g) : τ.coneCausality.PushUp :=
  τ.conePair.causality_causallyArcConnected.pushUp_of_locallyPushUp fun x ↦ by
    obtain ⟨n, e, A, L, U, hx, h⟩ := τ.exists_isLipschitzModel hg x
    exact ⟨U, hx, h.cone_pushUpOn⟩

omit [IsManifold 𝓘(ℝ, E) 2 M] in
theorem coneCausality_chronalNeighbours (τ : TimeOrientation g) : τ.coneCausality.ChronalNeighbours :=
  ⟨fun V v hv ↦ (τ.causality_chronalNeighbours.1 V v hv).imp fun _ h ↦ ⟨h.1, coneCausality_lt_iff.2 h.2⟩,
    fun V v hv ↦ (τ.causality_chronalNeighbours.2 V v hv).imp fun _ h ↦ ⟨h.1, coneCausality_lt_iff.2 h.2⟩⟩

/-- **Causal plainness for the locally Lipschitz curves.** -/
theorem coneCausality_causallyPlain (hg : g.IsLocallyLipschitz) (τ : TimeOrientation g) : τ.coneCausality.CausallyPlain :=
  (coneCausality_pushUp hg τ).causallyPlain_of_chronalNeighbours (coneCausality_chronalNeighbours τ)

/-- **`K^± = I^±` for the locally Lipschitz curves** (`cor:K_lorentzien` of ETT, with its hypotheses discharged). -/
theorem coneCausality_K_eq_I [T1Space M] (hg : g.IsLocallyLipschitz) (τ : TimeOrientation g) (p : M) :
    τ.coneCausality.Kplus ⊤ {p} = τ.coneCausality.Iplus ⊤ {p} ∧ τ.coneCausality.Kminus ⊤ {p} = τ.coneCausality.Iminus ⊤ {p} := by
  haveI : FirstCountableTopology M := ⟨fun x ↦ by
    rw [← (chartAt E x).symm_map_nhds_eq (mem_chart_source E x)]; infer_instance⟩
  have h := (coneCausality_chronalNeighbours τ).nonemptyChronalCones
  exact Causal.Causality.K_lorentzien τ.coneCausality.absolutelyMinimal (coneCausality_causallyPlain hg τ) (fun q ↦ ⟨(h q).1, (h q).2⟩) p

/-- **`≤_U` of the locally Lipschitz curves is in the closure of `≪_U`.** The first point does not move. -/
theorem mem_closure_Iplus_of_coneCausality_le (hg : g.IsLocallyLipschitz) {U : Opens M} {x y : M} (h : τ.coneCausality.le U x y) :
    y ∈ closure (τ.causality.Iplus U {x}) := by
  refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
  obtain ⟨O, hON, hO, hyO⟩ := mem_nhds_iff.1 hN
  obtain ⟨z, hz, hyz⟩ := τ.causality_chronalFutureNeighbours (U ⊓ ⟨O, hO⟩) y ⟨τ.coneCausality.le_mem_right h, hyO⟩
  have h1 : τ.coneCausality.lt U y z := coneCausality_lt_iff.2 (τ.causality.lt_mono inf_le_left hyz)
  refine ⟨z, hON hz.2, ?_⟩
  simpa using coneCausality_lt_iff.1 (((Causal.Causality.pushUp_iff.1 (coneCausality_pushUp hg τ)) U).2 h h1)

theorem mem_closure_lt_of_coneCausality_le (hg : g.IsLocallyLipschitz) {U : Opens M} {x y : M} (h : τ.coneCausality.le U x y) :
    (x, y) ∈ closure {p : M × M | τ.causality.lt U p.1 p.2} := by
  have h1 : ContinuousWithinAt (fun z : M ↦ (x, z)) (τ.causality.Iplus U {x}) y := by fun_prop
  exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; simpa using hz) (h1.mem_closure_image (mem_closure_Iplus_of_coneCausality_le hg h))

/-- **For a locally Lipschitz metric the two causalities are equal if and only if the `≤` of piecewise C¹ curves is locally closed**, on
arbitrarily small open sets. -/
theorem causality_eq_coneCausality_iff (hg : g.IsLocallyLipschitz) :
    τ.causality = τ.coneCausality ↔ IsLocallyClosedLEBasis τ.causality := by
  refine ⟨fun h ↦ h ▸ τ.coneCausality_isLocallyClosedLEBasis, fun H ↦ causality_eq_of_basis fun x N hN ↦ ?_⟩
  obtain ⟨V, h1, h2, h3⟩ := H x N hN
  refine ⟨V, h1, h2, fun a b hab ↦ h3 a (τ.coneCausality.le_mem_left hab) b (τ.coneCausality.le_mem_right hab) ?_⟩
  exact closure_mono (fun _ h ↦ τ.causality.le_of_lt h) (mem_closure_lt_of_coneCausality_le hg hab)

/-- Where `J⁺_U(x)` of the piecewise C¹ curves is closed in `U`, it is `J⁺_U(x)` of the locally Lipschitz ones. -/
theorem Jplus_eq_of_isClosed (hg : g.IsLocallyLipschitz) {U : Opens M} {x : M}
    (h : closure (τ.causality.Jplus U {x}) ∩ U ⊆ τ.causality.Jplus U {x}) :
    τ.coneCausality.Jplus U {x} = τ.causality.Jplus U {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
  · have hy : τ.coneCausality.le U x y := by simpa using hy
    exact h ⟨closure_mono Causal.Causality.Iplus_subset_Jplus (mem_closure_Iplus_of_coneCausality_le hg hy),
      τ.coneCausality.le_mem_right hy⟩
  · have hy : τ.causality.le U x y := by simpa using hy
    simpa using le_coneCausality hy

end Lipschitz

/-! ### C² metrics -/

/-- **For a C² metric the piecewise C¹ curves and the locally Lipschitz ones have the same causality**, on every open set. -/
theorem causality_eq_coneCausality [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] (hg : g.IsCkMetric 2)
    (τ : TimeOrientation g) : τ.causality = τ.coneCausality := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  refine (causality_eq_coneCausality_iff ((hg.of_le (by norm_num)).isLocallyLipschitz)).2 fun x N hN ↦ ?_
  obtain ⟨V, hx, -, hVN, -, ⟨w, hw⟩, -⟩ := Metric.exists_isConvexNormal_globallyHyperbolic (m := 1) one_ne_zero (n := 2) (k := 3)
    (by norm_num) (by norm_num) hg τ x hN
  exact ⟨V, hx, subset_closure.trans hVN, fun a ha b hb hab ↦ hw.le_of_mem_closure (by norm_num) hg ha hb hab⟩

end TimeOrientation

end Lorentz
