import Causal
import CausalScaffold.NoGluing.AgreementConstructions
/-! The checks of T-abs-gluing-retype-constructions; it writes `check.txt`. Run from `lean-causal/`
with `lake env lean campaign/T-abs-gluing-retype-constructions/check.lean` once the modules are built.
(1) every declaration which mentions an old object (closed under the definitions whose value is one:
none but `galileo`) has a restated one, whose type implies the old type by `Iff.rfl` bridges alone
(`defeq`), or is listed. (2) no new declaration reaches an old object, every constant walked transitively,
private ones and Mathlib's included.
(3) axioms. (4) helpers of the library, used by the new modules, whose only users in the library are
deleted. (5) the library modules a layer-1 module must not import. -/
open Lean Elab Command Meta
def olds : NameSet := NameSet.ofList [`Causal.Causality.topEnlarge, `Causal.SFATransfer.topTotal,
  `Causal.arcCausality, `Causal.galileoOn, `Causal.galileo, `Causal.puncturedPlane]
/-- the objects of the other parts, which no new constant may reach either -/
def othersOld : NameSet := NameSet.ofList [`Causal.gateLine, `Causal.jumpLine, `Causal.globalLine,
  `Causal.pointedLine, `Causal.pointedLineMR, `Causal.transparentLine, `Causal.orderLine,
  `Causal.timelikeLineTop, `Causal.deuxPushup, `Causal.Causality.ofRelation, `Causal.linearCausality,
  `Causal.totalLine, `Causal.bowtie, `Causal.fan, `Causal.doubledLine,
  `Causal.LineDevelopment.allRelated, `Causal.sourceLine, `Causal.radialLine,
  `Causal.DensWitness.densCausality, `Causal.DensWitness.bigCausality,
  `Causal.DensWitness.wideCausality, `Causal.DensWitness.far2Causality]
def mods : List Name := [`TopEnlarge, `TopEnlargeE0, `TopEnlargeMassADEC25, `Arcs, `Galileo,
  `GalileoCurveForm, `PuncturedPlane].map (`CausalScaffold.NoGluing ++ ·)
def special : NameMap (List Name) := (((({} : NameMap (List Name)).insert
  `Causal.arcCausality [`Causal.NoGluing.arcPrecausality, `Causal.NoGluing.arcCausality]).insert
  `Causal.GluingModels.arcCausality_jumpArc_not_minimal
    [`Causal.NoGluing.GluingModels.arcPrecausality_jumpArc_not_minimal]).insert
  `Causal.arcStep.le [`Causal.NoGluing.arcStep.le]).insert
  `Causal.GX_maximal_not_unique [`Causal.NoGluing.GX_maximal_not_unique, `Causal.NoGluing.GX_maximal_twoLines]
def used (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
def cands (n : Name) : List Name := (special.find? n).getD <|
  let s := n.toString
  let ng := (`Causal.NoGluing) ++ n.replacePrefix `Causal Name.anonymous
  if s.startsWith "Causal.arcCausality_" then
    [(`Causal.NoGluing) ++ (s.replace "Causal.arcCausality_" "arcPrecausality_").toName, ng]
  else [ng, n.replacePrefix `Causal.Causality `Causal.Precausality]
run_cmd liftTermElabM do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut news : Array Name := #[]
  let mut oldDecls : Array (Name × Name) := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    for c in d.constants do
      if mods.contains m then news := news.push c.name
      else if (`Causal).isPrefixOf m && !c.name.isInternalDetail then
        if (used c).any olds.contains then oldDecls := oldDecls.push (m, c.name)
  oldDecls := oldDecls.push (`Causal.Remarks.MassADEC25, `Causal.twoLines_dec25_not_unique)
  let mut covered : NameSet := {}
  -- (1)
  for (m, n) in oldDecls do
    let found := (cands n).filter fun x => env.contains x && x != n
    if found.isEmpty then out := out.push s!"MISSING {m} | {n}"; continue
    let mut tags : List String := []
    for new in found do
      covered := covered.insert new
      let o ← getConstInfo n; let c ← getConstInfo new
      let mut ok := false
      if o.levelParams.length == c.levelParams.length then
        let ls := o.levelParams.map mkLevelParam
        let t' := c.type.instantiateLevelParams c.levelParams ls
        ok ← try withTransparency .all (withOptions (fun o => o.set `maxHeartbeats 40000)
          (isDefEq o.type t')) catch _ => pure false
      tags := tags ++ [s!"{if ok then "defeq" else "DIFFERS"} {new}"]
    out := out.push s!"{n} -> {"; ".intercalate tags} | {m}"
  for n in news do
    if (`Causal).isPrefixOf n && !n.isInternalDetail && !covered.contains n then
      let str := n.replacePrefix `Causal.NoGluing `Causal
      let col := (`Causal.NoGluing).isPrefixOf n && env.contains str && !olds.contains str
      out := out.push s!"NEW {n}{if col then " COLLIDES" else ""}"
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
      if olds.contains x || othersOld.contains x then bad := bad.push s!"{n} uses {x}"
      if !seen.contains x then stack := stack.push x
  out := out.push s!"(2) {news.size} new constants, {seen.size} constants reached, uses of old objects: {bad.toList}"
  -- (3)
  let mut ax : NameSet := {}
  for n in news do
    for a in (← collectAxioms n) do ax := ax.insert a
  out := out.push s!"(3) axioms: {ax.toList}"
  -- (4) library constants used directly by the new modules whose library users are all deleted
  let newSet : NameSet := news.foldl (·.insert ·) {}
  let del : NameSet := oldDecls.foldl (fun s x => s.insert x.2) olds
  let mut direct : NameSet := {}
  for n in news do
    if let some c := env.find? n then
      for x in used c do
        if (`Causal).isPrefixOf x && !newSet.contains x && !x.isInternalDetail then direct := direct.insert x
  let mut kept : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`CausalScaffold).isPrefixOf m || !(`Causal).isPrefixOf m then continue
    for c in d.constants do
      if del.contains c.name || c.name.isInternalDetail && del.contains c.name.getPrefix then continue
      for x in used c do kept := kept.insert x
  out := out.push s!"(4) keep: {(direct.toList.filter fun x => !kept.contains x)}"
  -- (5)
  let mut reach : NameSet := {}
  for m in mods do
    if m == `Causal.NoGluing.TopEnlargeE0 || m == `Causal.NoGluing.TopEnlargeMassADEC25 then continue
    let mut st := [m]
    let mut sn : NameSet := {}
    while !st.isEmpty do
      let x := st.head!; st := st.tail!
      if sn.contains x then continue
      sn := sn.insert x
      if let some i := env.getModuleIdx? x then
        for im in env.header.moduleData[i.toNat]!.imports do
          if (`Causal).isPrefixOf im.module || (`CausalScaffold).isPrefixOf im.module then st := im.module :: st
    for x in sn do reach := reach.insert x
  let forb := reach.toList.filter fun x => [`Causal.Port, `Causal.Flat, `Causal.Model].any (·.isPrefixOf x)
    || x ∈ [`Causal.Minkowski, `Causal.Static, `Causal.SingularFlat]
  out := out.push s!"(5) model modules imported: {forb}"
  IO.FS.writeFile "campaign/T-abs-gluing-retype-constructions/check.txt" ("\n".intercalate out.toList)
