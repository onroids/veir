import Lean

open Lean Elab Command in
/-- Audit retained-module origins and reject circular comparison to the actual checkers. -/
def checkSharedValidationAudit (oldSide : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let imports := env.allImportedModuleNames.toList.map Name.toString
  if (!oldSide && imports.contains "Audit.OldSide.OldLinks") ||
      (oldSide && imports.contains "Audit.SharedValidation.NewLinks") then
    throwError "Wrong-version link entered the audit"
  let roots := env.constants.toList.filterMap fun (name, _) => do
    let idx ← env.getModuleIdxFor? name
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if (mod.startsWith "Audit.SharedValidation." || mod == "Audit.OldSide.OldLinks") then some name else none
  let closure (rs : List Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut todo := rs.toArray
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
  let checkerNames := ["checkPhi", "addPredecessor", "collectBlockPredecessors", "checkBlocks",
    "checkPhis", "predecessors", "checkCFG", "checkReferences", "checkPhiTypes",
    "checkConditionTypes", "checkFunction", "checkModule"]
  let frozen := checkerNames.map fun n => ("Veir.SharedValidationAudit.Frozen." ++ n).toName
  let circular := (closure frozen).toList.filter fun n =>
    checkerNames.any fun suffix => n.toString == "Veir.LLVMFrontend." ++ suffix ||
      n.toString == "Veir.LLVMSource." ++ suffix
  let mut axioms : NameSet := {}
  for name in roots do
    for ax in ← collectAxioms name do axioms := axioms.insert ax
  let unexpected := axioms.toList.filter fun n =>
    n != `propext && n != `Classical.choice && n != `Quot.sound
  let forbidden := seen.toList.filter fun n => n == `sorryAx ||
    n.toString.contains "rootedIso?" || n.toString.startsWith "Veir.LLVMLowering." ||
    n.toString.endsWith "parseAndLower_printLLVM_round_trip"
  unless circular.isEmpty && unexpected.isEmpty && forbidden.isEmpty do
    throwError "Audit dependency failure: {circular}, {unexpected}, {forbidden}"
  for name in frozen do
    unless env.contains name do throwError "Missing extracted root: {name}"
  logInfo (Json.compress <| Json.mkObj [
    ("old_side", toJson oldSide), ("audit_declarations", toJson roots.length),
    ("transitive_declarations", toJson seen.toList.length),
    ("axioms", toJson (axioms.toList.map Name.toString |>.mergeSort)),
    ("circular_checker_dependencies", toJson (circular.map Name.toString)),
    ("forbidden_declarations", toJson (forbidden.map Name.toString)),
    ("project_imports", toJson (imports.filter fun n => n.startsWith "Audit." || n.startsWith "Veir."))])
