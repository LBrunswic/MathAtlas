import Lorentz.MinkowskiInextendible
/-! Checks for T-loc-minkowski-c0-inextendible: the printed statement unfolded, the shape Theorem 4.10 needs, and the axioms. -/
open Set Topology TopologicalSpace Filter Lorentz
open scoped Manifold ContDiff ENNReal

/-- Theorem 3.1 unfolded, with `M̃` in another universe and no `TimeOrientation` of `M̃` in the context. -/
example {d : ℕ} {E' : Type 1} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type 2} [TopologicalSpace M] [ChartedSpace E' M]
    [IsManifold 𝓘(ℝ, E') 1 M] (gM : Lorentz.Metric E' M) (ι : ℝ × EuclideanSpace ℝ (Fin d) → M) :
    ¬ (minkowskiTime (EuclideanSpace ℝ (Fin d))).IsCkExtension gM 0 ι := minkowski_not_isCkExtension

/-- The definition is not empty: the slab `0 < t < 1` of Minkowski space is C⁰-extendible, so `IsCkInextendible` can fail. -/
example : ¬ ((minkowskiTime (EuclideanSpace ℝ (Fin 1))).restrict (minkowskiSlab _)).IsCkInextendible 0 :=
  haveI : Nonempty (Fin 1) := ⟨0⟩
  fun h ↦ h (minkowskiSlab_isCkExtendible _ 0)

/-- The shape of Theorem 4.10 (`:785–788`): `v` is the function `v*`; `h412` and `h414` are Propositions 4.12 and 4.14; `hv` says that `v*` increases to the
future. The curve is not asked to be future-directed. -/
example {E N E' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
    {gN : Lorentz.Metric E N} {gM : Lorentz.Metric E' M} {τ : TimeOrientation gN} (v : N → ℝ)
    (hv : ∀ c : ℝ → N, τ.IsPastDirectedCurve ∞ (Ico (-1) 0) c → AntitoneOn (v ∘ c) (Ico (-1) 0))
    (h412 : τ.IsFutureOneConnected ∞)
    (h414 : ∀ c : ℝ → N, τ.IsFutureDirectedCurve ∞ (Ico (-1) 0) c → Tendsto (v ∘ c) (𝓝[<] 0) atTop → ∀ r ∈ Ico (-1 : ℝ) 0,
      Tendsto (fun s ↦ τ.lorentzDist ∞ (c r) (c s)) (𝓝[<] 0) (𝓝 ⊤)) :
    ¬ ∃ (ι : N → M) (γ : ℝ → N), τ.IsCkExtension gM 0 ι ∧ gN.IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ ∧ Tendsto (v ∘ γ) (𝓝[<] 0) atTop ∧
      ∃ γ' : ℝ → M, gM.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) := by
  rintro ⟨ι, γ, hι, hγ, hlim, hext⟩
  rcases TimeOrientation.isFutureDirectedCurve_or_isPastDirectedCurve τ (by simp) hγ with h | h
  · exact hι.not_extends_of_tendsto_lorentzDist h412 h (h414 γ h hlim) hext
  · obtain ⟨s, h1, h2⟩ := ((hlim.eventually (eventually_gt_atTop (v (γ (-1))))).and
      (Ico_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num))).exists
    exact absurd h1 (not_lt.2 (hv γ h (by simp) h2 h2.1))

#print axioms Metric.isPiecewiseTimelikeCurve_iff_oneSided
#print axioms Metric.IsPiecewiseTimelikeCurve.mono
#print axioms Metric.IsPiecewiseTimelikeCurve.congr
#print axioms Metric.IsPiecewiseTimelikeCurve.comp_affine
#print axioms Metric.IsIsometricMap.contMDiffAt_invFun
#print axioms Metric.IsIsometricMap.exists_lift
#print axioms futureInextendible_of_leaving
#print axioms TimeOrientation.IsCkExtension.exists_leaving_lift
#print axioms mem_closedConeDiamond_of_curve
#print axioms timelikeHomotopy_mapsTo_chart
#print axioms exists_lorentzDist_le_of_extends
#print axioms not_extends_of_forall_exists_lt_lorentzDist
#print axioms not_extends_of_tendsto_lorentzDist
#print axioms TimeOrientation.IsCkExtension.not_extends_of_tendsto_lorentzDist
#print axioms isCkInextendible_zero_of_tendsto_lorentzDist
#print axioms minkowski_isCkInextendible_zero
#print axioms minkowski_isCkInextendible
#print axioms minkowski_not_isCkExtension
#print axioms sbierski_theorem_3_1
#print axioms TimeOrientation.IsCkExtension.comp_isometry
#print axioms coordMinkowski_apply_stdVec
#print axioms coordMinkowskiTime_field
#print axioms sbierski_theorem_3_1_coord
#print axioms funnelPast_isFutureOneConnected
#print axioms funnelPast_counterexample
#print axioms funnelPast_lorentzDist_le
#check @sbierski_theorem_3_1
#check @sbierski_theorem_3_1_coord
