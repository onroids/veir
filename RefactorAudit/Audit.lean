import RefactorAudit.Examples
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let roots := env.constants.toList.filterMap fun (name, _) => do
    let idx ← env.getModuleIdxFor? name
    if [ `RefactorAudit.Reimport, `RefactorAudit.RoundTrip, `RefactorAudit.Examples ].contains env.header.moduleNames[idx.toNat]!
      then some name else none
  unless !roots.isEmpty do throwError "Audit found no owned declarations"
  let mut todo := roots.toArray
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then
        for dep in info.getUsedConstantsAsSet do
          if !seen.contains dep then todo := todo.push dep
  let forbidden := seen.toList.filter fun name =>
    let s := name.toString
    s.contains "sorryAx" || s.contains "rootedIso?" ||
      s.contains "parseAndLower_printLLVM_round_trip"
  let mut axioms : NameSet := {}
  for name in roots do
    for ax in ← collectAxioms name do axioms := axioms.insert ax
  let nonstandard := axioms.toList.filter fun name =>
    name != `propext && name != `Classical.choice && name != `Quot.sound
  let mut modules : Array String := #[]
  for name in seen.toList do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.header.moduleNames[idx.toNat]!.toString
      if !modules.contains moduleName then modules := modules.push moduleName
  logInfo (Json.compress <| Json.mkObj [
    ("owned_declarations", toJson roots.length),
    ("transitive_declarations", toJson seen.toList.length),
    ("axioms", toJson (axioms.toList.map Name.toString |>.mergeSort)),
    ("imports", toJson (env.allImportedModuleNames.toList.map Name.toString)),
    ("used_modules", toJson (modules.toList.mergeSort)),
    ("forbidden", toJson (forbidden.map Name.toString)),
    ("nonstandard_axioms", toJson (nonstandard.map Name.toString)),
    ("scope", toJson "External composition proof; migration iff deliberately remains outside production.")])
  unless forbidden.isEmpty && nonstandard.isEmpty do
    throwError "Graph round trip uses a forbidden correctness admission"
  logInfo "GRAPH_ROUND_TRIP_DEPENDENCY_OK"
