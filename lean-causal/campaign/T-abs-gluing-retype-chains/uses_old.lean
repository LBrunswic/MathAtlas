import Causal
/-! Lists every declaration of the library which mentions one of the eight old objects of
T-abs-gluing-retype-chains: directly in its type (T) or its value (V) (level 1, `uses_old.txt`), or
through a declaration of level 1 (level 2 and beyond, `uses_old2.txt`, with the level). Run from
`lean-causal/` with `lake env lean campaign/T-abs-gluing-retype-chains/uses_old.lean`. -/
open Lean Elab Command
def olds : NameSet := NameSet.ofList [`Causal.linearCausality, `Causal.totalLine, `Causal.bowtie,
  `Causal.fan, `Causal.doubledLine, `Causal.LineDevelopment.allRelated,
  `Causal.sourceLine, `Causal.radialLine]
run_cmd do
  let env ← getEnv
  for o in olds.toList do unless env.contains o do throwError "{o} not found"
  let mut out : Array String := #[]
  let mut cur : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Causal).isPrefixOf m do continue
    for c in d.constants do
      let f (e : Expr) := (e.getUsedConstants.filter olds.contains).toList
      let ht := f c.type
      let hv := ((c.value? (allowOpaque := true)).map f).getD []
      if ht.isEmpty && hv.isEmpty then continue
      cur := cur.insert c.name
      out := out.push s!"{m} | {c.name} | {if c matches .thmInfo _ then "thm" else "def"} | T:{ht} V:{hv}"
  IO.FS.writeFile "campaign/T-abs-gluing-retype-chains/uses_old.txt" ("\n".intercalate out.toList)
  let mut seen := cur ++ olds
  let mut out2 : Array String := #[]
  for lvl in [2, 3, 4, 5, 6, 7, 8] do
    let mut nxt : NameSet := {}
    for m in env.header.moduleNames, d in env.header.moduleData do
      unless (`Causal).isPrefixOf m do continue
      for c in d.constants do
        if seen.contains c.name then continue
        let ht := (c.type.getUsedConstants.filter cur.contains).toList
        let hv := (((c.value? (allowOpaque := true)).map (·.getUsedConstants.filter cur.contains)).getD #[]).toList
        if ht.isEmpty && hv.isEmpty then continue
        nxt := nxt.insert c.name
        out2 := out2.push s!"L{lvl} {m} | {c.name} | T:{ht} V:{hv}"
    seen := seen ++ nxt
    cur := nxt
  IO.FS.writeFile "campaign/T-abs-gluing-retype-chains/uses_old2.txt" ("\n".intercalate out2.toList)
