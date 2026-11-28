import CausalScaffold.SubExtension

/-!
Probe for T-abs-lineref-docstrings-rest, item (1): the declaration that `Causal/CurvesExtend.lean`
now cites in place of `SubExtension.lean:338` exists, in `CausalScaffold.SubExtension`, and its
proof is the scaffold's `sorry` (the `SORRY(lem:C_ext_connexe)` whose item (1) the sentence names).
Run before the edits only (the scaffold module is not edited, and its `.olean` is not rebuilt by
`lake build Causal`): `cd lean-causal && taskset -c 0-11 lake env lean
campaign/T-abs-lineref-docstrings-rest/ScaffoldName.lean`.
-/

open Lean Meta

#eval show CoreM Unit from do
  let env ← getEnv
  let n := `Causal.IsCauchyEmbedding.exists_mem_image_inf
  match env.getModuleIdxFor? n with
  | some i => IO.println s!"{n} : {env.header.moduleNames[i.toNat]!}"
  | none => IO.println s!"{n} : NOT FOUND"

#print axioms Causal.IsCauchyEmbedding.exists_mem_image_inf
