import Causal.ErsWitnesses

/-! T-abs-ers-4-64-local-uniqueness-witness: the constants of `Causal.ErsWitnesses` (scratch,
imported by nothing). One line per constant: name, kind, universe levels, type hash, value hash,
binder telescope (macro scopes erased), pretty-printed type. Output path: `$DUMP_OUT`. -/

open Lean Meta

partial def telescope (e : Expr) (acc : Array String := #[]) : Array String :=
  match e with
  | .forallE n _ b bi =>
    let tag := match bi with
      | .default => "()" | .implicit => "{}" | .strictImplicit => "⦃⦄" | .instImplicit => "[]"
    telescope b (acc.push s!"{n.eraseMacroScopes}{tag}")
  | .mdata _ b => telescope b acc
  | _ => acc

#eval show MetaM Unit from do
  let env ← getEnv
  let path := (← IO.getEnv "DUMP_OUT").getD "/tmp/erswitnesses_dump.txt"
  let mut lines : Array String := #[]
  for idx in [0:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    unless modName == `Causal.ErsWitnesses do continue
    for n in env.header.moduleData[idx]!.constNames do
      let some ci := env.find? n | continue
      let kind := match ci with
        | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm"
        | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      let vh := match ci.value? (allowOpaque := true) with
        | some v => toString v.hash
        | none => "-"
      let ty ← ppExpr ci.type
      let tel := String.intercalate "," (telescope ci.type).toList
      lines := lines.push
        s!"{n}\t{kind}\t{ci.levelParams}\t{ci.type.hash}\t{vh}\t{tel}\t{(toString ty).replace "\n" " "}"
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile path (String.intercalate "\n" sorted.toList ++ "\n")
  IO.println s!"dumped {sorted.size} constants of Causal.ErsWitnesses to {path}"
