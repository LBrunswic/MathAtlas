import Causal
import CausalScaffold.NoGluing.AgreementDens
import Causal.GluedPgcd
import Causal.LongRayPgcd
import Causal.PuncturedChronology
/-! The checks of T-abs-gluing-retype-dens. Run from `lean-causal/` with
`lake env lean campaign/T-abs-gluing-retype-dens/check.lean`; it writes `check.txt`.
(1) every declaration which mentions an old object, directly or through others, has a restated one,
whose type is the old type by `Iff.rfl` bridges alone (defeq), or is listed. (2) no new declaration
reaches an old object. (3) axioms. (4) which declarations of `Causal.DensWitness` that name no old
object have users that survive. (5) imports. -/
open Lean Elab Command Meta
def olds : NameSet := NameSet.ofList [`Causal.DensWitness.densCausality,
  `Causal.DensWitness.bigCausality, `Causal.DensWitness.wideCausality,
  `Causal.DensWitness.far2Causality]
def isNew (m : Name) : Bool := (`Causal.NoGluing.Dens).toString.isPrefixOf m.toString ||
  [`Causal.GluedArcs, `Causal.GluedPgcd, `Causal.LongRayPgcd,
    `Causal.PuncturedChronology].contains m
def insertNG (n : Name) : Name := (`Causal.NoGluing) ++ n.replacePrefix `Causal Name.anonymous
def used (c : ConstantInfo) : Array Name := c.type.getUsedConstants ++
  ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut news : Array Name := #[]
  let mut tainted : NameSet := olds.insert `Causal.CauchyPgcdAbstract
  let mut oldDecls : Array (Name × Name) := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isNew m then for c in d.constants do news := news.push c.name
  for _ in [0:8] do
    for m in env.header.moduleNames, d in env.header.moduleData do
      if (`Causal).isPrefixOf m then
        for c in d.constants do
          if !tainted.contains c.name && (used c).any tainted.contains then
            tainted := tainted.insert c.name
            if !c.name.isInternalDetail then oldDecls := oldDecls.push (m, c.name)
  -- (1)
  for (m, n) in oldDecls do
    let new := insertNG n
    if !env.contains new then out := out.push s!"MISSING {m} | {n}"; continue
    let o ← getConstInfo n; let c ← getConstInfo new
    let mut ok := false
    if o.levelParams.length == c.levelParams.length then
      let t' := c.type.instantiateLevelParams c.levelParams (o.levelParams.map mkLevelParam)
      ok ← tryCatchRuntimeEx (withCurrHeartbeats (withTheReader Core.Context
        (fun c => { c with maxHeartbeats := 40000000 }) (withTransparency .all (isDefEq o.type t'))))
        fun _ => pure false
    out := out.push s!"{if ok then "defeq  " else "DIFFERS"} {n} -> {new}"
  for n in news do
    if (`Causal.NoGluing).isPrefixOf n && !n.isInternalDetail then
      let n' := n.replacePrefix `Causal.NoGluing `Causal
      if env.contains n' then
        if !tainted.contains n' then out := out.push s!"COLLIDES {n'}"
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
    for x in used c do
      if olds.contains x then bad := bad.push s!"{n} uses {x}"
      if (`Causal).isPrefixOf x && !seen.contains x then stack := stack.push x
  out := out.push s!"(2) {news.size} new constants, {seen.size} library constants reached, uses of old objects: {bad.toList}"
  -- (3)
  let mut ax : NameSet := {}
  for n in news do for a in (← collectAxioms n) do ax := ax.insert a
  out := out.push s!"(3) axioms: {ax.toList}"
  -- (4)
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`Causal).isPrefixOf m || isNew m then for c in d.constants do
      if tainted.contains c.name || (`Causal.DensWitness).isPrefixOf c.name then continue
      let u := (used c).filter fun x => (`Causal.DensWitness).isPrefixOf x && !tainted.contains x
      if !u.isEmpty then out := out.push s!"(4) {m} | {c.name} uses {u.toList}"
  -- (5)
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isNew m then out := out.push s!"(5) {m} imports {d.imports.map (·.module)}"
  IO.FS.writeFile "campaign/T-abs-gluing-retype-dens/check.txt" ("\n".intercalate out.toList)
