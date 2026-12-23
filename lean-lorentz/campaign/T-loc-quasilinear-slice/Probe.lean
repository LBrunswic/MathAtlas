import Lorentz.QuasilinearSlice
/-! Axioms of every declaration of the module. Run with `lake env lean`. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut all : NameSet := {}
  let mut n := 0
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if (`Lorentz.QuasilinearSlice).isPrefixOf m then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do all := all.insert a
  logInfo m!"{n} constants, axioms: {all.toList}"
open Lorentz Quasilinear
#print axioms Causal.Causality.exists_regionOn
#print axioms exists_larger
#print axioms sliceRestart_isDevelopmentIn
#print axioms sliceRestart_isCommonDevelopment
#print axioms IsCausalityOf.sliceRestart
#print axioms ers_theorem_4_64_of_uniqueNear
#print axioms ers_theorem_4_64_timelike_of_uniqueNear
#print axioms ers_theorem_4_64_component_of_uniqueNear
#print axioms ers_remark_4_67_of_uniqueNear
#print axioms ers_corollary_4_68_of_uniqueNear
#print axioms ers_corollary_4_69_of_uniqueNear
#print axioms ers_corollary_4_71_of_uniqueNear
#print axioms ers_corollary_4_73_of_uniqueNear
#print axioms ers_theorem_4_75_eqOn_of_uniqueNear
#print axioms WaveData.isGHD_iff_ambient
#print axioms WaveData.IsGHD.sliceRestart
#print axioms WaveData.ers_theorem_4_64_printed
#print axioms WaveData.ers_theorem_4_64_component_printed
#print axioms WaveData.ers_remark_4_67_printed
#print axioms WaveData.ers_corollary_4_68_printed
#print axioms WaveData.ers_corollary_4_69_printed
#print axioms WaveData.ers_corollary_4_71_printed
#print axioms WaveData.ers_corollary_4_73_printed
#print axioms WaveData.ers_theorem_4_79_printed_of_uniqueNear
#print axioms WaveData.ers_theorem_4_80_printed_of_uniqueNear
#print axioms WaveData.ers_theorem_4_82_of_uniqueNear
#print axioms uniqueNear_waveG_real
#print axioms wave_eq_of_eqOn_band
#print axioms wave_restart_band
#print axioms wave_restart_coneTwo
#print axioms wave_real_eq_of_eqOn_band
#check @WaveData.ers_theorem_4_64_printed
#check @WaveData.IsGHD.sliceRestart
#check @sliceRestart_isDevelopmentIn
/-- The restart is the field `step` of `RestartsIn`. -/
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ} {u₁ u₂ : V → ℝ} {U₁ L : TopologicalSpace.Opens V}
    {S : Set V} {h₁ : IsHyperbolicOn g u₁ U₁} (hU : UniqueNear g F)
    (hg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hs₁ : IsSolution g F U₁ u₁) (hs₂ : IsSolution g F L u₂) (σ₁ : TimeOrientation (metric h₁))
    (hG₁ : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hLU : L ≤ U₁) :
    type_of% (@Causal.Causality.RestartsIn.step V _ σ₁.ambientCausality U₁ L S
      (fun O : TopologicalSpace.Opens V ↦ Set.EqOn u₁ u₂ O)) := fun _ _ hO ↦
  sliceRestart_isDevelopmentIn hU hg hs₁ hs₂ σ₁ hG₁ hS₁ hLU hO
