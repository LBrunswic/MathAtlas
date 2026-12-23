import Causal
/-! Lists every declaration of the library whose type (T) or value (V) mentions, directly, one of the
four Dens causalities or `CauchyPgcdAbstract` (level 1), or a declaration which does (level 2, and
so on up to the closure). Run from `lean-causal/`; writes `uses_old.txt`. -/
open Lean Elab Command
def olds : NameSet := NameSet.ofList [`Causal.DensWitness.densCausality,
  `Causal.DensWitness.bigCausality, `Causal.DensWitness.wideCausality,
  `Causal.DensWitness.far2Causality, `Causal.CauchyPgcdAbstract]
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := olds
  let mut out : Array String := #[]
  for lvl in [1, 2, 3, 4, 5, 6] do
    let mut new : NameSet := {}
    for m in env.header.moduleNames, d in env.header.moduleData do
      unless (`Causal).isPrefixOf m do continue
      for c in d.constants do
        if seen.contains c.name then continue
        let f (e : Expr) := (e.getUsedConstants.filter seen.contains).toList
        let ht := f c.type
        let hv := ((c.value? (allowOpaque := true)).map f).getD []
        if ht.isEmpty && hv.isEmpty then continue
        new := new.insert c.name
        out := out.push s!"{lvl} | {m} | {c.name} | T:{ht} V:{hv}"
    if new.isEmpty then break
    seen := new.foldl (fun s n => s.insert n) seen
  IO.FS.writeFile "campaign/T-abs-gluing-retype-dens/uses_old.txt" ("\n".intercalate out.toList)
