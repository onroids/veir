import Lean

open Lean Elab Command in
/-- Check every declaration originating in the retained audit modules, including
extracts declared in production namespaces and compiler-generated helpers. -/
def Audit.checkAxioms (oldSide : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let imports := env.allImportedModuleNames.toList.map Name.toString
  if !oldSide && imports.any (·.startsWith "Audit.OldSide.") then
    throwError "An old-version link entered the new-version audit"
  if oldSide && imports.contains "Audit.CanonicalOrder.NewLinks" then
    throwError "A new-version link entered the old-version audit"
  let roots := env.constants.toList.filterMap fun (name, _) => do
    let idx ← env.getModuleIdxFor? name
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if mod.startsWith "Audit.CanonicalOrder." || mod == "Audit.OldSide.OldLinks" then
      some name else none
  let mut axioms : NameSet := {}
  let mut seen : NameSet := {}
  let mut todo := roots.toArray
  for name in roots do
    for ax in ← collectAxioms name do axioms := axioms.insert ax
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then
        for dep in info.getUsedConstantsAsSet do
          if !seen.contains dep then todo := todo.push dep
  let unexpected := axioms.toList.filter fun name =>
    name != `propext && name != `Classical.choice && name != `Quot.sound
  let forbidden := seen.toList.filter fun name =>
    name == `sorryAx || name.toString.contains "rootedIso?" ||
      name.toString.startsWith "Veir.LLVMLowering." ||
      name.toString.endsWith "parseAndLower_printLLVM_round_trip"
  unless unexpected.isEmpty && forbidden.isEmpty do
    throwError "Audit dependency failure: {unexpected}, {forbidden}"
  logInfo (Json.compress <| Json.mkObj [
    ("old_side", toJson oldSide), ("audit_declarations", toJson roots.length),
    ("transitive_declarations", toJson seen.toList.length),
    ("axioms", toJson (axioms.toList.map Name.toString |>.mergeSort)),
    ("forbidden_declarations", toJson (forbidden.map Name.toString)),
    ("project_imports", toJson (imports.filter fun n => n.startsWith "Audit." || n.startsWith "Veir."))])
