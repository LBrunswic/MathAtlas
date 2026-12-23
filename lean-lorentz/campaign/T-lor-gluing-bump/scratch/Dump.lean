import Lorentz
import LorentzScaffold
open Lean Meta

/-! Dump of the environment of `Lorentz.*` and `LorentzScaffold.*`, after the script of
T-abs-gluing-field. `DUMP_OUT` is the output. Two columns are added to its eleven: the constants of
`Causal.*` in the type, and whether the type binds a variable that is a causality. -/

partial def telescope (e : Expr) (acc : Array String := #[]) : Array String :=
  match e with
  | .forallE n _ b bi =>
    let tag := match bi with
      | .default => "()" | .implicit => "{}" | .strictImplicit => "⦃⦄" | .instImplicit => "[]"
    telescope b (acc.push s!"{n.eraseMacroScopes}{tag}")
  | .mdata _ b => telescope b acc
  | _ => acc

/-- Some `∀`, `∃` or `fun` of the expression ranges over causalities, or families of them. -/
partial def endsInCausality : Expr → Bool
  | .forallE _ _ b _ => endsInCausality b
  | .mdata _ b => endsInCausality b
  | e => e.getAppFn.constName? == some `Causal.Causality || e.getAppFn.constName? == some `Causal.GluedCausality
def bindsCausality (e : Expr) : Bool :=
  (e.find? fun | .forallE _ t _ _ => endsInCausality t | .lam _ t _ _ => endsInCausality t | _ => false).isSome

#eval show CoreM Unit from do
  let env ← getEnv
  let some path ← IO.getEnv "DUMP_OUT" | throwError "DUMP_OUT"
  let h ← IO.FS.Handle.mk path IO.FS.Mode.write
  let mut n := 0
  for (name, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`Lorentz).isPrefixOf modName || (`LorentzScaffold).isPrefixOf modName do continue
    let kind := match ci with
      | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm"
      | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
      | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
    let red := match getReducibilityStatusCore env name with
      | .reducible => "reducible" | .semireducible => "semi" | .irreducible => "irred"
      | _ => "other"
    let vhash := match ci with
      | .defnInfo d => toString d.value.hash
      | .thmInfo d => toString d.value.hash
      | .opaqueInfo d => toString d.value.hash
      | _ => "-"
    let tel := String.intercalate "," (telescope ci.type).toList
    let prot := if isProtected env name then "prot" else "-"
    let nc := if isNoncomputable env name then "nc" else "-"
    let used := ci.type.getUsedConstants.filter fun c =>
      match env.getModuleIdxFor? c with
      | some i => (`Causal).isPrefixOf env.header.moduleNames[i.toNat]!
      | none => false
    let used := String.intercalate "," (used.map toString).toList
    h.putStrLn s!"{name}\t{modName}\t{kind}\t{ci.levelParams}\t{ci.type.hash}\t{tel}\t{vhash}\t{red}\t{prot}\t{nc}\t{name.isInternal}\t{used}\t{bindsCausality ci.type}"
    n := n + 1
  IO.println s!"dumped {n} constants to {path}"
