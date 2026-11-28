import Causal.Ladder.Basic
import Causal.Ladder.Rules
import Causal.Ladder.Test
import Causal.Ladder.Dual
import Causal.Ladder.DualTest
import Causal.Ladder.DualExamples

/-! T-tac-dual-emitter-examples: the constants of the `Causal.Ladder.*` modules before the docstring change
(scratch, imported by nothing). One line per constant: name, module, kind, type hash, binders. -/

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
  let path := (← IO.getEnv "DUMP_OUT").getD "/tmp/ladder_dump.txt"
  let mut lines : Array String := #[]
  for idx in [0:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    unless (`Causal.Ladder).isPrefixOf modName do continue
    for n in env.header.moduleData[idx]!.constNames do
      let some ci := env.find? n | continue
      let kind := match ci with
        | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm"
        | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
        | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
      let ty ← ppExpr ci.type
      let tel := String.intercalate "," (telescope ci.type).toList
      lines := lines.push s!"{n}\t{modName}\t{kind}\t{ci.levelParams}\t{ci.type.hash}\t{tel}\t{(toString ty).replace "\n" " "}"
  let sorted := lines.qsort (· < ·)
  IO.FS.writeFile path (String.intercalate "\n" sorted.toList ++ "\n")
  IO.println s!"dumped {sorted.size} constants of Causal.Ladder.* to {path}"
