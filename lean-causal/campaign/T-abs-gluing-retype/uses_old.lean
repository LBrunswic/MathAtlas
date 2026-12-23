import Causal
/-! Lists every declaration of the library whose type (T) or value (V) mentions, directly, one of
the nine old objects or `Causality.ofRelation`. -/
open Lean Elab Command
def olds : NameSet := NameSet.ofList [`Causal.gateLine, `Causal.jumpLine, `Causal.globalLine,
  `Causal.pointedLine, `Causal.pointedLineMR, `Causal.transparentLine, `Causal.orderLine,
  `Causal.timelikeLineTop, `Causal.deuxPushup, `Causal.Causality.ofRelation]
run_cmd do
  let env ← getEnv
  let mut out : Array String := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Causal).isPrefixOf m do continue
    for c in d.constants do
      let f (e : Expr) := (e.getUsedConstants.filter olds.contains).toList
      let ht := f c.type
      let hv := ((c.value? (allowOpaque := true)).map f).getD []
      if ht.isEmpty && hv.isEmpty then continue
      out := out.push s!"{m} | {c.name} | T:{ht} V:{hv}"
  IO.FS.writeFile "campaign/T-abs-gluing-retype/uses_old.txt" ("\n".intercalate out.toList)
