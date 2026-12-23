import Lorentz.QuasilinearLocal
/-! Axioms of every declaration of the module. Run with `lake env lean`. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut all : NameSet := {}
  let mut n := 0
  for i in [0:env.header.moduleNames.size] do
    if (`Lorentz.QuasilinearLocal).isPrefixOf env.header.moduleNames[i]! then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do all := all.insert a
  logInfo m!"{n} constants, axioms: {all.toList}"
open Lorentz Quasilinear
#print axioms exists_slice_function
#print axioms WaveData.exists_localDevelopment
#print axioms WaveData.localUniqueness
#print axioms WaveData.isCommonDevelopment_localDevelopmentUnion
#print axioms WaveData.ers_prop_4_63_of_isTimelikeCauchyOn_one
#print axioms WaveData.ers_prop_4_63_of_uniqueNear
#print axioms WaveData.ers_prop_4_63_printed
#print axioms WaveData.ers_prop_4_63_exists_common
#print axioms WaveData.eqOn_of_solves
#print axioms WaveData.exists_localDevelopment_forall
#print axioms WaveData.ers_theorem_4_64_component_smooth
#print axioms WaveData.ers_theorem_4_75_eqOn_of_data
#print axioms WaveData.ers_theorem_4_79_smooth
#print axioms WaveData.ers_theorem_4_80_smooth
#print axioms exData_common
#print axioms exData_eqOn_of_solves
#print axioms exData_localUniqueness_cone
#check @WaveData.ers_prop_4_63_printed
/-- `localUniqueness` is the field `localUniq` of `RestartsIn`. -/
example {V K Sig : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold (modelWithCornersSelf ℝ K) (⊤ : ℕ∞) Sig] (D : WaveData g K Sig)
    {u₁ u₂ : V → ℝ} {U₁ L : TopologicalSpace.Opens V} (hU : UniqueNear g F)
    (hg : ContDiff ℝ 2 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
    (hs₁ : IsSolution g F U₁ u₁) (hLU : L ≤ U₁) (hd₁ : D.HasData L u₁) (hs₂ : D.Solves F L u₂) :
    type_of% (@Causal.Causality.RestartsIn.localUniq V _ σ₁.ambientCausality U₁ L D.surface
      (fun O : TopologicalSpace.Opens V ↦ Set.EqOn u₁ u₂ O)) := fun _ ↦
  D.localUniqueness hU hg σ₁ hs₁ hLU hd₁ hs₂
