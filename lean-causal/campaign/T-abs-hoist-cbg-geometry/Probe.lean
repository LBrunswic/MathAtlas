import Causal.Flat.CBG
import Causal.CBG.ETTSubExtension
import Causal.Port.E0SingularFlat
import Causal.DensSeparates

/-! T-abs-hoist-cbg-geometry: the new `Causal.CBG.Geometry` is inhabited, the eight A2 properties hold
at `E₀` with a non-empty singular set, and which of them the others imply. Not part of any library:
`taskset -c 0-11 lake env lean campaign/T-abs-hoist-cbg-geometry/Probe.lean`. -/

open Causal Causal.CBG Causal.Causality Causal.DensWitness Set

/-- `Geometry` is inhabited, in every dimension. -/
noncomputable example (d : ℕ) : Geometry.{0} := flatGeometry d

/-- And `cbg` runs on it, on a concrete spacetime. -/
noncomputable example (d : ℕ) := flat_cbg_minkowski (d := d)

/-- The eight A2 facts of one spacetime, the singular set `S`. -/
structure Eight {M : Type*} [TopologicalSpace M] (C : Causality M) (S : Set M) : Prop where
  gh : C.GloballyHyperbolic
  cac : C.CausallyArcConnected
  tar : C.Tarentin
  pu : C.PushUp
  zp : C.StronglyTarentinFuture
  zm : C.StronglyTarentinPastOff S
  im : C.ChronalPastEmptyOn S
  km : C.KPastOn S
  kd : C.KPastDenseOn S

/-- **Non-vacuous instance**: `E₀` with its BTZ line, `S ≠ ∅`. -/
theorem e0_eight : Eight E0.causality (E0.singE0 0) ∧ (E0.singE0 0).Nonempty :=
  have h := E0.singularFlatAxioms
  ⟨{ gh := E0.globallyHyperbolic, cac := h.causallyArcConnected, tar := h.tarentin, pu := h.pushUp
     zp := h.mem_Zplus, zm := fun p hp => (h.mem_Zminus_iff p).2 hp, im := h.Iminus_eq_empty
     km := fun p hp => Kminus_eq_Jminus_diff E0.globallyHyperbolic.1 (h.singularPastAt p hp)
     kd := fun _ _ x hpx => (h.K_densite_sing x).2 (Precausality.mem_Jminus_singleton.2 hpx) },
    E0.singE0_zero_nonempty⟩

/-- `tarentin` is implied by the others. -/
example {M : Type*} [TopologicalSpace M] [FirstCountableTopology M] {C : Causality M} {S : Set M}
    (zp : C.StronglyTarentinFuture) (zm : C.StronglyTarentinPastOff S) (kd : C.KPastDenseOn S) :
    C.Tarentin := tarentin_of_KPastDenseOn zp zm kd

/-- `kPastDense` is implied by the others. -/
example {M : Type*} [TopologicalSpace M] [FirstCountableTopology M] {C : Causality M} {S : Set M}
    (gh : C.GloballyHyperbolic) (cac : C.CausallyArcConnected) (tar : C.Tarentin) (pu : C.PushUp)
    (zm : C.StronglyTarentinPastOff S) (im : C.ChronalPastEmptyOn S) (km : C.KPastOn S) :
    C.KPastDenseOn S := KPastDenseOn.of_tarentin tar gh.1 pu cac zm im km

/-- `stronglyTarentinPast` is not implied: `E₀` with `S = ∅`. -/
theorem zm_not_implied : E0.causality.GloballyHyperbolic ∧ E0.causality.CausallyArcConnected ∧
    E0.causality.Tarentin ∧ E0.causality.PushUp ∧ E0.causality.StronglyTarentinFuture ∧
    E0.causality.ChronalPastEmptyOn ∅ ∧ E0.causality.KPastOn ∅ ∧ E0.causality.KPastDenseOn ∅ ∧
    ¬ E0.causality.StronglyTarentinPastOff ∅ := by
  obtain ⟨h, p, hp⟩ := e0_eight
  refine ⟨h.gh, h.cac, h.tar, h.pu, h.zp, fun _ h => h.elim, fun _ h => h.elim,
    fun _ h => h.elim, fun hz => ?_⟩
  exact (E0.singularFlatAxioms.mem_Zminus_iff p).1 (hz p (notMem_empty p)) hp

/-- `stronglyTarentinFuture` is not implied: the time reversal of `E₀`, `S = ∅`. -/
theorem zp_not_implied : E0.causality.dual.GloballyHyperbolic ∧
    E0.causality.dual.CausallyArcConnected ∧
    E0.causality.dual.Tarentin ∧ E0.causality.dual.PushUp ∧
    E0.causality.dual.StronglyTarentinPastOff ∅ ∧
    E0.causality.dual.ChronalPastEmptyOn ∅ ∧ E0.causality.dual.KPastOn ∅ ∧
    E0.causality.dual.KPastDenseOn ∅ ∧ ¬ E0.causality.dual.StronglyTarentinFuture := by
  obtain ⟨h, p, hp⟩ := e0_eight
  refine ⟨dual_globallyHyperbolic.2 h.gh, dual_causallyArcConnectedOn.2 h.cac,
    dual_tarentin.2 h.tar, dual_pushUp.2 h.pu, fun p _ => h.zp p, fun _ h => h.elim,
    fun _ h => h.elim, fun _ h => h.elim, fun hz => ?_⟩
  exact (E0.singularFlatAxioms.mem_Zminus_iff p).1 (hz p) hp

/-- `chronalPastEmpty` is not implied: the timelike line, `S = {0}`. -/
theorem im_not_implied : timelikeLine.GloballyHyperbolic ∧ timelikeLine.CausallyArcConnected ∧
    timelikeLine.Tarentin ∧ timelikeLine.PushUp ∧ timelikeLine.StronglyTarentinFuture ∧
    timelikeLine.StronglyTarentinPastOff {0} ∧ timelikeLine.KPastOn {0} ∧
    timelikeLine.KPastDenseOn {0} ∧ ¬ timelikeLine.ChronalPastEmptyOn {0} := by
  have hI := timelikeLine_Iminus_singleton
  have hK : ∀ x : ℝ, timelikeLine.Kminus ⊤ {x} = Iio x := fun x => by
    rw [timelikeLine_pushUp.Kminus_eq_Iminus (timelikeLine_mem_Zminus x), hI]
  refine ⟨timelikeLine_globallyHyperbolic, timelikeLine_causallyArcConnected,
    timelikeLine_tarentin, timelikeLine_pushUp, timelikeLine_mem_Zplus,
    fun p _ => timelikeLine_mem_Zminus p, fun p _ => ?_, fun p _ x hpx => ?_, fun h => ?_⟩
  · rw [hK]; ext y; simp [lt_iff_le_and_ne]
  · rw [hK, closure_Iio]; simpa using hpx
  · have := h 0 rfl
    rw [hI] at this
    exact (this ▸ (show (-1 : ℝ) ∈ Iio (0 : ℝ) by norm_num) : (-1 : ℝ) ∈ (∅ : Set ℝ))

/-- `causallyArcConnected` is not implied: `densCausality`, `S = ∅`. -/
theorem cac_not_implied : densCausality.GloballyHyperbolic ∧ densCausality.Tarentin ∧
    densCausality.PushUp ∧ densCausality.StronglyTarentinFuture ∧
    densCausality.StronglyTarentinPastOff ∅ ∧ densCausality.ChronalPastEmptyOn ∅ ∧
    densCausality.KPastOn ∅ ∧ densCausality.KPastDenseOn ∅ ∧
    ¬ densCausality.CausallyArcConnected := by
  obtain ⟨hT, hC⟩ : densCausality.Tarentin ∧ ¬ densCausality.CausallyArcConnected := by
    exact ⟨densCausality_separates.2.1, by have := densCausality_separates; simp_all⟩
  refine ⟨densCausality_globallyHyperbolic, hT, densCausality_pushUp, fun p U hU => ?_,
    fun p _ U hU => ?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, hC⟩
  · obtain ⟨q, hq, hqU⟩ := timelikeLine_mem_Zplus p U hU
    exact ⟨q, by simpa using densCausality_lt_of_timelike (U := ⊤) (by simpa using hq), hqU⟩
  · obtain ⟨q, hq, hqU⟩ := timelikeLine_mem_Zminus p U hU
    exact ⟨q, by simpa using densCausality_lt_of_timelike (U := ⊤) (by simpa using hq), hqU⟩

#print axioms flatGeometry
#print axioms flat_cbg_minkowski
#print axioms e0_eight
#print axioms zm_not_implied
#print axioms zp_not_implied
#print axioms im_not_implied
#print axioms cac_not_implied
#print axioms cbg
#print axioms exists_common_extension
#print axioms maxDev_isUniversal
#print axioms KPastDenseOn.of_tarentin
#print axioms tarentin_of_KPastDenseOn
#print axioms Geometry.exists_isCauchySurface_of_modelMeasures
