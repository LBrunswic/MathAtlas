import Lorentz
open Lean
/-- The three modules moved from `Lorentz.OdeDependence` to `Causal.OdeDependence`; there the names have the prefix `Causal`. -/
def moved (m : Name) : Bool := [`Nemytskii, `Volterra, `Flow].any fun s => m == `Lorentz.OdeDependence ++ s || m == `Causal.OdeDependence ++ s
run_cmd do
  let env ← getEnv
  let modOf := fun (n : Name) => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  -- the names without the prefix `Causal`, for the moved declarations only
  let norm := fun (n : Name) => match modOf n with
    | some m => if moved m && (`Causal).isPrefixOf n then n.replacePrefix `Causal .anonymous else n
    | none => n
  let normE := fun (e : Expr) => e.replace fun
    | .const n us => if norm n == n then none else some (.const (norm n) us)
    | _ => none
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some m := modOf n | continue
    unless m.getRoot == `Lorentz || moved m do continue
    if n.isInternalDetail then continue
    let (k, v) := match ci with
      | .thmInfo _ => ("theorem", 0) | .defnInfo d => ("def", (normE d.value).hash) | .inductInfo _ => ("inductive", 0)
      | .ctorInfo _ => ("ctor", 0) | .recInfo _ => ("rec", 0) | .axiomInfo _ => ("axiom", 0) | .opaqueInfo _ => ("opaque", 0) | .quotInfo _ => ("quot", 0)
    let m' := if moved m then `OdeDependence ++ m.componentsRev.head! else m
    out := out.push s!"{norm n}\t{k}\t{(normE ci.type).hash}\t{v}\t{ci.levelParams}\t{m'}"
  IO.FS.writeFile ((← IO.getEnv "DUMP_OUT").getD "/tmp/odm.txt") ("\n".intercalate (out.qsort (· < ·)).toList ++ "\n")
