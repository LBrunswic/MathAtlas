import Causal
import CausalScaffold.NoGluing.AgreementChains
/-! The checks of T-abs-gluing-retype-chains (adapted from T-abs-gluing-retype's). Run from
`lean-causal/` with `lake env lean campaign/T-abs-gluing-retype-chains/check.lean`; it writes
`check.txt`. (1) every declaration which mentions an old object has a restated one, whose type implies
the old type by `Iff.rfl` bridges alone (defeq), or is listed. (2) no new declaration reaches an old
object. (3) axioms. An inductive type counts as using what its constructors use. -/
open Lean Elab Command Meta
def olds : NameSet := NameSet.ofList [`Causal.linearCausality, `Causal.totalLine, `Causal.bowtie,
  `Causal.fan, `Causal.doubledLine, `Causal.LineDevelopment.allRelated, `Causal.sourceLine,
  `Causal.radialLine, `Causal.Causality.IsCausalChainMap]
/-- The other objects that do not glue, and the constructor: none may be reached either. -/
def others : NameSet := NameSet.ofList [`Causal.gateLine, `Causal.jumpLine, `Causal.globalLine,
  `Causal.pointedLine, `Causal.pointedLineMR, `Causal.transparentLine, `Causal.orderLine,
  `Causal.timelikeLineTop, `Causal.deuxPushup, `Causal.Causality.ofRelation,
  `Causal.Causality.IsTimeFunctionOrder, `Causal.puncturedPlane, `Causal.galileoOn, `Causal.galileo,
  `Causal.Causality.topEnlarge, `Causal.SFATransfer.topTotal, `Causal.arcCausality,
  `Causal.DensWitness.densCausality,
  `Causal.DensWitness.bigCausality, `Causal.DensWitness.wideCausality,
  `Causal.DensWitness.far2Causality]
def uses (env : Environment) (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
    match c with
    | .inductInfo i => i.ctors.toArray.flatMap fun k => ((env.find? k).map (·.type.getUsedConstants)).getD #[]
    | _ => #[]
def isNew (m : Name) : Bool := (`CausalScaffold.NoGluing).isPrefixOf m &&
  m != `CausalScaffold.NoGluing.AgreementChains && m != `CausalScaffold.NoGluing.Agreement
def insertNG : Name → Name
  | n => (`Causal.NoGluing) ++ n.replacePrefix `Causal Name.anonymous
run_cmd liftTermElabM do
  let env ← getEnv
  let mut out : Array String := #[]
  for o in olds.toList ++ others.toList do
    unless env.contains o do out := out.push s!"NOT A NAME {o}"
  let mut news : Array Name := #[]
  let mut oldDecls : Array (Name × Name) := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    for c in d.constants do
      if isNew m then news := news.push c.name
      else if (`Causal).isPrefixOf m && !c.name.isInternalDetail then
        let u := uses env c
        if (u.any olds.contains || olds.contains c.name) && !c.name.isInternal then oldDecls := oldDecls.push (m, c.name)
  -- (1)
  for (m, n) in oldDecls do
    let n' := insertNG n
    let n'' := n.replacePrefix `Causal.Causality `Causal.Precausality
    let some new := (if n'' == n then [n'] else [n', n'']).find? env.contains | out := out.push s!"MISSING {m} | {n}"; continue
    let o ← getConstInfo n; let c ← getConstInfo new
    let mut ok := false
    if o.levelParams.length == c.levelParams.length then
      let ls := o.levelParams.map mkLevelParam
      let t := o.type; let t' := c.type.instantiateLevelParams c.levelParams ls
      ok ← try withTransparency .all (withOptions (fun o => o.set `maxHeartbeats 40000) (isDefEq t t')) catch _ => pure false
    out := out.push s!"{if ok then "defeq  " else "DIFFERS"} {n} -> {new}"
  -- names of `NoGluing` whose stripped form is a declaration that mentions no old object
  let old : NameSet := oldDecls.foldl (fun s x => s.insert x.2) {}
  for n in news do
    if (`Causal.NoGluing).isPrefixOf n && !n.isInternalDetail then
      let n' := n.replacePrefix `Causal.NoGluing `Causal
      if env.contains n' then
        if !old.contains n' && !olds.contains n' then out := out.push s!"COLLIDES {n'}"
      else out := out.push s!"NEW {n}"
  -- (2)
  let mut seen : NameSet := {}
  let mut stack := news
  let mut bad : Array String := #[]
  while !stack.isEmpty do
    let n := stack.back!; stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    for x in uses env c do
      if olds.contains x || others.contains x then bad := bad.push s!"{n} uses {x}"
      if (`Causal).isPrefixOf x && !seen.contains x then stack := stack.push x
  out := out.push s!"(2) {news.size} new constants, {seen.size} library constants reached, uses of old objects: {bad.toList}"
  -- (3)
  let mut ax : NameSet := {}
  for n in news do
    for a in (← collectAxioms n) do ax := ax.insert a
  out := out.push s!"(3) axioms: {ax.toList}"
  IO.FS.writeFile "campaign/T-abs-gluing-retype-chains/check.txt" ("\n".intercalate out.toList)
