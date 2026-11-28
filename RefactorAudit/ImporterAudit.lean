import RefactorAudit.Importer
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let imports := env.allImportedModuleNames.toList.map Name.toString
  let forbiddenImports := imports.filter fun s =>
    s.startsWith "Veir.Parser.Lowering" ||
    ["Veir.Parser.LLVMLowering", "Veir.Parser.LLVMParser", "Veir.Parser.FunctionBody",
     "Veir.Parser.DecidableInBounds"].contains s ||
    ["RefactorAudit.Bridge.", "RefactorAudit.Representation.", "RefactorAudit.Equivalence.", "RefactorAudit.ExpansionEquivalence.",
     "RefactorAudit.DomainFacts", "RefactorAudit.Reimport", "RefactorAudit.RoundTrip"].any (fun stem => s.startsWith stem)
  let roots := env.constants.toList.filterMap fun (name, _) => do
    let idx ← env.getModuleIdxFor? name
    if env.header.moduleNames[idx.toNat]! == `RefactorAudit.Importer then some name else none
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
    s.startsWith "Veir.LLVMLowering." || s.startsWith "Veir.LLVMParser." ||
    s.contains "sorryAx" || s.contains "rootedIso?" ||
    s.contains "parseAndLower_printLLVM_round_trip"
  let mut axioms : NameSet := {}
  for name in roots do
    for ax in ← collectAxioms name do axioms := axioms.insert ax
  let nonstandard := axioms.toList.filter fun name =>
    name != `propext && name != `Classical.choice && name != `Quot.sound
  unless forbiddenImports.isEmpty && forbidden.isEmpty && nonstandard.isEmpty do
    throwError "Importer correctness retains a legacy or admitted dependency"
  logInfo (Json.compress <| Json.mkObj [
    ("owned_declarations", toJson roots.length),
    ("transitive_declarations", toJson seen.toList.length),
    ("imports", toJson imports),
    ("axioms", toJson (axioms.toList.map Name.toString |>.mergeSort)),
    ("forbidden_imports", toJson forbiddenImports),
    ("forbidden", toJson (forbidden.map Name.toString)),
    ("nonstandard_axioms", toJson (nonstandard.map Name.toString))])
  logInfo "INDEPENDENT_IMPORTER_DEPENDENCY_OK"
