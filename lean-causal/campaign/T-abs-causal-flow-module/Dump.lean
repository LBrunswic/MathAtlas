import Causal
open Lean
run_cmd do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if m.getRoot != `Causal || n.isInternalDetail then continue
    let k := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
    out := out.push s!"{n}\t{k}\t{ci.type.hash}\t{ci.levelParams}\t{m}"
  IO.FS.writeFile ((← IO.getEnv "DUMP_OUT").getD "/tmp/cfm/x") ("\n".intercalate (out.qsort (· < ·)).toList ++ "\n")
