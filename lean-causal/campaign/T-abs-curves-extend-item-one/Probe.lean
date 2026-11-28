import Causal.CurvesExtend
import Causal.IsolatedLineConjoined

/-!
Probe for T-abs-curves-extend-item-one. Run, before and after the docstring edits, with
`cd lean-causal && DUMP_OUT=<file> DOC_OUT=<file> taskset -c 0-11 lake env lean
campaign/T-abs-curves-extend-item-one/Probe.lean`; compare the two `DUMP_OUT` files with `cmp`.
It is T-abs-lineref-docstrings-rest's probe (`campaign/T-abs-lineref-docstrings-rest/Probe.lean`,
kb/0063) over the two modules this target edits.

1. **The constant dump** (kb/0063): every constant of every `Causal.*` module in the import
   closure of the two edited modules, with its module, kind, universe parameters, type hash,
   binder telescope (macro scopes erased), value hash, reducibility, protection, noncomputability
   and internality, sorted by name. A docstring-only edit leaves it byte-identical.
2. **The docstring dump** (`DOC_OUT`): the hash of each declaration docstring of the two
   modules, and of each module docstring. It is expected to differ exactly where the edits are.
3. **The names cited** by the edited prose and by the target's reading: each exists, in the
   module cited, and its statement is printed. The scaffold's
   `Causal.IsCauchyEmbedding.exists_mem_image_inf` is checked by `ScaffoldName.lean` beside this
   file, so that this probe imports no scaffold module.
-/

open Lean Meta

/-- The binder telescope of a type: names with macro scopes erased, binder infos. -/
partial def telescope (e : Expr) (acc : Array String := #[]) : Array String :=
  match e with
  | .forallE n _ b bi =>
    let tag := match bi with
      | .default => "()" | .implicit => "{}" | .strictImplicit => "⦃⦄" | .instImplicit => "[]"
    telescope b (acc.push s!"{n.eraseMacroScopes}{tag}")
  | .mdata _ b => telescope b acc
  | _ => acc

/-- The two modules edited by the target. -/
def editedModules : List Name :=
  [`Causal.CurvesExtend, `Causal.IsolatedLineConjoined]

-- 1. the constant dump; 2. the docstring dump
#eval show CoreM Unit from do
  let env ← getEnv
  let out := (← IO.getEnv "DUMP_OUT").getD "/tmp/T-abs-curves-extend-item-one/dump.txt"
  let docOut := (← IO.getEnv "DOC_OUT").getD "/tmp/T-abs-curves-extend-item-one/docs.txt"
  let mut rows : Array String := #[]
  let mut docs : Array String := #[]
  let mut nEdited := 0
  for (name, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`Causal).isPrefixOf modName do continue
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
    rows := rows.push
      s!"{name}\t{modName}\t{kind}\t{ci.levelParams}\t{ci.type.hash}\t{tel}\t{vhash}\t{red}\t{prot}\t{nc}\t{name.isInternal}"
    if editedModules.contains modName then
      nEdited := nEdited + 1
      if let some d ← findDocString? env name then
        docs := docs.push s!"{name}\t{modName}\t{hash d}"
  for m in editedModules do
    let mds := getModuleDoc? env m |>.getD #[]
    let mut i := 0
    for md in mds do
      docs := docs.push s!"<module doc {i}>\t{m}\t{hash md.doc}"
      i := i + 1
  let sortedRows := rows.qsort (· < ·)
  let sortedDocs := docs.qsort (· < ·)
  IO.FS.writeFile out (String.intercalate "\n" sortedRows.toList ++ "\n")
  IO.FS.writeFile docOut (String.intercalate "\n" sortedDocs.toList ++ "\n")
  IO.println s!"dumped {rows.size} constants of Causal.* modules ({nEdited} in the two edited) to {out}"
  IO.println s!"dumped {docs.size} docstring hashes to {docOut}"

-- 3. the names cited by the edited prose and the target's reading, with their modules
#eval show CoreM Unit from do
  let env ← getEnv
  let cited : List (Name × Name) :=
    [(`Causal.Causality.exists_inextensible_of_t1_secondCountable,
       `Causal.CurvesExtendSecondCountable),
     (`Causal.Causality.curvesExtendOn_of_t1_secondCountable, `Causal.CurvesExtendSecondCountable),
     (`Causal.Causality.exists_inextensible_of_timeFunction, `Causal.CurvesExtend),
     (`Causal.Causality.CausalCurveIn, `Causal.Inextensible),
     (`Causal.Causality.Inextensible, `Causal.Inextensible),
     (`Causal.Causality.CurvesExtendOn, `Causal.CBG.CausalConvex),
     (`Causal.notchedCausality_separates_hasChronalNeighbour, `Causal.ChronalNeighbourConjoined),
     (`Causal.notchedCausality_dual_separates_hasChronalNeighbour,
       `Causal.ChronalNeighbourConjoined),
     (`Causal.isolatedLine_separates, `Causal.IsolatedLineConjoined)]
  for (n, m) in cited do
    match env.getModuleIdxFor? n with
    | some i =>
      let m' := env.header.moduleNames[i.toNat]!
      IO.println s!"{n} : {m'} {if m' == m then "(as expected)" else s!"(expected {m}: MISMATCH)"}"
    | none => IO.println s!"{n} : NOT FOUND"

-- the statement read against the scaffold's item (1)
#check @Causal.Causality.exists_inextensible_of_t1_secondCountable
#print axioms Causal.Causality.exists_inextensible_of_t1_secondCountable
#print Causal.Causality.CausalCurveIn
#print Causal.Causality.Inextensible
