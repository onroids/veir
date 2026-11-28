import Lean

open Lean Elab Command in
/-- Check every declaration in the two audit namespaces, including executable
extracts and helpers, rather than only the headline theorem statements. -/
def Audit.checkAxioms (oldSide : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let imports := env.allImportedModuleNames.toList.map Name.toString
  unless oldSide do
    if imports.any (·.startsWith "Audit.OldSide.") then
      throwError "An old-version identity check entered the new-version audit"
  let roots := env.constants.toList.filterMap fun (name, _) =>
    if ["Veir.CanonicalMigration.", "Veir.CanonicalSource."].any
        (fun stem => name.toString.startsWith stem) then some name else none
  let mut axioms : NameSet := {}
  for name in roots do
    for ax in ← collectAxioms name do axioms := axioms.insert ax
  let unexpected := axioms.toList.filter fun name =>
    name != `propext && name != `Classical.choice && name != `Quot.sound
  unless unexpected.isEmpty do
    throwError "Nonstandard audit axioms: {unexpected}"
  logInfo (Json.compress <| Json.mkObj [
    ("old_side", toJson oldSide), ("audit_declarations", toJson roots.length),
    ("axioms", toJson (axioms.toList.map Name.toString |>.mergeSort)),
    ("imports", toJson imports)])
