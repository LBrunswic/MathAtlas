import CausalScaffold.SubExtension
import Causal.CExtConnexeCauchy.Basic

/-!
T-abs-curves-extend-item-one: the scaffold declaration that `Causal/CurvesExtend.lean`'s SCOPE
names, its module and axioms (its proof is the scaffold's tagged `sorry`), and the strict
second countable form of the same declaration (`Causal.CExtConnexeCauchy.Basic`), read for the
report. Run with `cd lean-causal && taskset -c 0-11 lake env lean
campaign/T-abs-curves-extend-item-one/ScaffoldName.lean`.
-/

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [`Causal.IsCauchyEmbedding.exists_mem_image_inf,
            `Causal.IsCauchyEmbedding.exists_mem_image_inf_of_secondCountable] do
    match env.getModuleIdxFor? n with
    | some i => IO.println s!"{n} : {env.header.moduleNames[i.toNat]!}"
    | none => IO.println s!"{n} : NOT FOUND"

#check @Causal.IsCauchyEmbedding.exists_mem_image_inf
#print axioms Causal.IsCauchyEmbedding.exists_mem_image_inf
#check @Causal.IsCauchyEmbedding.exists_mem_image_inf_of_secondCountable
#print axioms Causal.IsCauchyEmbedding.exists_mem_image_inf_of_secondCountable
