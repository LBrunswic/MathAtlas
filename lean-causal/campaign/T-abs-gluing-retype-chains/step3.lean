import Causal
import CausalScaffold.NoGluing.AgreementChains
/-! What step 3 needs to know of T-abs-gluing-retype-chains. Writes `step3.txt`:
KEEP, the library declarations the new modules use whose only users in `Causal.*` are deleted
(rows of the table); SURVIVOR, the declarations that are not rows and use one. -/
open Lean Elab Command
def olds : NameSet := NameSet.ofList [`Causal.linearCausality, `Causal.totalLine, `Causal.bowtie,
  `Causal.fan, `Causal.doubledLine, `Causal.LineDevelopment.allRelated, `Causal.sourceLine,
  `Causal.radialLine, `Causal.Causality.IsCausalChainMap]
def uses (env : Environment) (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
    match c with
    | .inductInfo i => i.ctors.toArray.flatMap fun k => ((env.find? k).map (·.type.getUsedConstants)).getD #[]
    | _ => #[]
run_cmd do
  let env ← getEnv
  let kept := NameSet.ofList [`Causal.Causality.CausalCurveIn.isCausalChain_range]
  let mut rows : NameSet := olds
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Causal).isPrefixOf m do continue
    for c in d.constants do
      if !kept.contains c.name && (uses env c).any olds.contains then rows := rows.insert c.name
  let mut newUses : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`CausalScaffold.NoGluing).isPrefixOf m && m != `CausalScaffold.NoGluing.AgreementChains then
      for c in d.constants do for x in uses env c do newUses := newUses.insert x
  let mut survUsers : NameSet := {}
  let mut out : Array String := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Causal).isPrefixOf m do continue
    for c in d.constants do
      if rows.contains c.name then continue
      let u := uses env c
      for x in u do
        if x != c.name && !x.isPrefixOf c.name then survUsers := survUsers.insert x
      let r := (u.filter rows.contains).toList.eraseDups
      unless r.isEmpty do out := out.push s!"SURVIVOR {m} | {c.name} | {r}"
  for x in rows.toList do if newUses.contains x then out := out.push s!"NEW USES A ROW {x}"
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Causal).isPrefixOf m do continue
    for c in d.constants do
      if newUses.contains c.name && !rows.contains c.name && !survUsers.contains c.name && !c.name.isInternalDetail then
        out := out.push s!"KEEP {m} | {c.name}"
  IO.FS.writeFile "campaign/T-abs-gluing-retype-chains/step3.txt" ("\n".intercalate out.toList)
