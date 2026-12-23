import Causal
/-! Second level: the declarations which mention no old object directly but use, in type or value, a
declaration which does (`uses_old.txt`). -/
open Lean Elab Command
def olds : NameSet := NameSet.ofList [`Causal.gateLine, `Causal.jumpLine, `Causal.globalLine,
  `Causal.pointedLine, `Causal.pointedLineMR, `Causal.transparentLine, `Causal.orderLine,
  `Causal.timelikeLineTop, `Causal.deuxPushup, `Causal.Causality.ofRelation]
run_cmd do
  let env ← getEnv
  let mut lvl : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Causal).isPrefixOf m do continue
    for c in d.constants do
      let u := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      if u.any olds.contains then lvl := lvl.insert c.name
  let mut out : Array String := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Causal).isPrefixOf m do continue
    for c in d.constants do
      if lvl.contains c.name || olds.contains c.name then continue
      let u := c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let h := u.filter lvl.contains
      if h.isEmpty then continue
      out := out.push s!"{m} | {c.name} | {h.toList}"
  IO.FS.writeFile "campaign/T-abs-gluing-retype/uses_old2.txt" ("\n".intercalate out.toList)
