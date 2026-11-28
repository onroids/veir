import RefactorAudit.NormalizedPhi.Examples
import Lean

/-! Audit all source proofs and examples, independently of graph or expansion proofs. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let imports := env.allImportedModuleNames.toList.map Name.toString
  let badImports := imports.filter fun name =>
    name.startsWith "Veir.Parser.Lowering" || name == "Veir.Parser.LLVMLowering" ||
    name == "Veir.Parser.LLVMParser" || name == "Veir.Parser.FunctionBody" ||
    (name.startsWith "Experiment." && !name.startsWith "Experiment.LLVM.Source.") ||
    name == "SkeletonSchema" || name == "RefactorAudit.DomainFacts" || name == "CanonicalBoundary" ||
    name.startsWith "RefactorAudit.Bridge." || name.startsWith "RefactorAudit.Representation." || name.startsWith "RefactorAudit.Equivalence." ||
    name.startsWith "RefactorAudit.ExpansionEquivalence."
  let roots := env.constants.toList.filterMap fun (name, _) => do
    let idx ← env.getModuleIdxFor? name
    let moduleName := env.header.moduleNames[idx.toNat]!.toString
    if moduleName.startsWith "RefactorAudit.NormalizedPhi." then some name else none
  unless !roots.isEmpty do throwError "Audit found no owned declarations"
  let closure (starts : List Name) : NameSet := Id.run do
    let mut todo := starts.toArray
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      if !seen.contains name then
        seen := seen.insert name
        if let some info := env.find? name then
          for dep in info.getUsedConstantsAsSet do
            if !seen.contains dep then todo := todo.push dep
    return seen
  let seen := closure roots
  let main := closure [`Veir.LLVMSource.NormalizedPhi.functionDomain_transport,
    `Veir.LLVMSource.NormalizedPhi.moduleDomain_transport,
    `Veir.LLVMSource.NormalizedPhi.resolveFunction_normalized,
    `Veir.LLVMSource.NormalizedPhi.resolveModule_normalized,
    `Veir.LLVMSource.NormalizedPhi.resolvedModule_domain]
  let forbidden := seen.toList.filter fun name =>
    let s := name.toString
    s.contains "sorryAx" || s.contains "rootedIso?" || s.contains "parseAndLower_printLLVM_round_trip" ||
    s.contains "ValidResolvedModule" ||
    ["Veir.LLVMLowering.", "Veir.SkeletonPrototype.", "Veir.LLVMFrontend."].any (fun stem => s.startsWith stem)
  let mut axioms : NameSet := {}
  for name in roots do
    for ax in ← collectAxioms name do axioms := axioms.insert ax
  let nonstandard := axioms.toList.filter fun name =>
    name != `propext && name != `Classical.choice && name != `Quot.sound
  let mut ranges : Array Json := #[]
  for name in seen.toList.mergeSort Name.lt do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.header.moduleNames[idx.toNat]!.toString
      if moduleName.startsWith "Veir." || moduleName.startsWith "Experiment." || moduleName.startsWith "RefactorAudit.NormalizedPhi." then
        if let some range ← findDeclarationRanges? name then
          ranges := ranges.push (Json.mkObj [("name", toJson name.toString), ("module", toJson moduleName),
            ("used_by_main", toJson (main.contains name)), ("start", toJson range.range.pos.line), ("end", toJson range.range.endPos.line)])
  logInfo (Json.compress <| Json.mkObj [
    ("root_count", toJson roots.length), ("transitive_declaration_count", toJson seen.toList.length),
    ("main_transitive_declaration_count", toJson main.toList.length), ("imports", toJson imports), ("ranges", toJson ranges),
    ("axioms", toJson (axioms.toList.map Name.toString |>.mergeSort)),
    ("forbidden_imports", toJson badImports), ("forbidden_declarations", toJson (forbidden.map Name.toString)),
    ("nonstandard_axioms", toJson (nonstandard.map Name.toString))])
  unless badImports.isEmpty && forbidden.isEmpty && nonstandard.isEmpty do
    throwError "Normalized-phi source proofs have a forbidden dependency or admission"
  logInfo "NORMALIZED_PHI_DOMAIN_DEPENDENCY_OK"
