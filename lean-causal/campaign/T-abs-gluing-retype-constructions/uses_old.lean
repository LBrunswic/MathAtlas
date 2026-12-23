import Causal
/-! Lists every constant of the library outside `Causal.NoGluing` whose type (T) or value (V)
mentions, directly, one of the old objects of T-abs-gluing-retype-constructions (`uses_old.txt`), and
the second level: the constants which mention none but use one which does (`uses_old2.txt`). -/
open Lean Elab Command
def olds : NameSet := NameSet.ofList [`Causal.Causality.topEnlarge, `Causal.SFATransfer.topTotal,
  `Causal.arcCausality, `Causal.galileoOn, `Causal.galileo, `Causal.puncturedPlane]
def used (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
run_cmd do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut lvl : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Causal).isPrefixOf m do continue
    for c in d.constants do
      let f (e : Expr) := (e.getUsedConstants.filter olds.contains).toList
      let ht := f c.type
      let hv := ((c.value? (allowOpaque := true)).map f).getD []
      if ht.isEmpty && hv.isEmpty then continue
      lvl := lvl.insert c.name
      out := out.push s!"{m} | {c.name} | T:{ht} V:{hv}"
  IO.FS.writeFile "campaign/T-abs-gluing-retype-constructions/uses_old.txt" ("\n".intercalate out.toList)
  let mut out2 : Array String := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Causal).isPrefixOf m do continue
    for c in d.constants do
      if lvl.contains c.name || olds.contains c.name then continue
      let h := (used c).filter lvl.contains
      if h.isEmpty then continue
      out2 := out2.push s!"{m} | {c.name} | {h.toList}"
  IO.FS.writeFile "campaign/T-abs-gluing-retype-constructions/uses_old2.txt" ("\n".intercalate out2.toList)
