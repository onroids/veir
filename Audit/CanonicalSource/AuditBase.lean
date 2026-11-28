import Lean

open Lean Elab Command in
def auditCanonicalSource (coreOnly : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let imports := env.allImportedModuleNames.toList.map Name.toString
  let badImports := imports.filter fun name =>
    name.startsWith "Veir.Parser.Lowering" || name == "Veir.Parser.LLVMLowering" ||
    ["Veir.Parser.LLVM.Readback", "Veir.Parser.LLVM.Equivalence", "Veir.Parser.LLVM.Source.NormalizedPhi",
      "Veir.Parser.LLVM.Lowering", "Veir.Parser.LLVM.Importer", "Veir.Parser.LLVM.RoundTrip",
      "Veir.IR.Skeleton.Builder", "Veir.IR.Skeleton.Build"].any (fun stem => name.startsWith stem)
  let roots := env.constants.toList.filterMap fun (name, _) =>
    if name.toString.startsWith "Veir.CanonicalSource." then some name else none
  let mut seen : NameSet := {}
  let mut todo := roots.toArray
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
    s == "sorryAx" || s.contains "rootedIso?" || s.contains "parseAndLower_printLLVM_round_trip" ||
      s.startsWith "Veir.LLVMLowering." || s.contains "ValidResolvedModule" ||
      (coreOnly && s == "Veir.NameResolutionSketch.ResolvedValue.normalize")
  let mut axioms : NameSet := {}
  for name in roots do
    for ax in ← collectAxioms name do axioms := axioms.insert ax
  let nonstandard := axioms.toList.filter fun name =>
    name != `propext && name != `Classical.choice && name != `Quot.sound
  let mut ranges : Array Json := #[]
  for name in seen.toList.mergeSort Name.lt do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.header.moduleNames[idx.toNat]!.toString
      if moduleName.startsWith "Veir." || name.toString.startsWith "Veir.CanonicalSource." then
        if let some r ← findDeclarationRanges? name then
          ranges := ranges.push (Json.mkObj [("name", toJson name.toString), ("module", toJson moduleName),
            ("start", toJson r.range.pos.line), ("end", toJson r.range.endPos.line)])
  logInfo (Json.compress <| Json.mkObj [("core_only", toJson coreOnly), ("roots", toJson (roots.map Name.toString)),
    ("transitive_declarations", toJson seen.toList.length), ("imports", toJson imports), ("ranges", toJson ranges),
    ("axioms", toJson (axioms.toList.map Name.toString |>.mergeSort)),
    ("forbidden_imports", toJson badImports), ("forbidden_declarations", toJson (forbidden.map Name.toString)),
    ("nonstandard_axioms", toJson (nonstandard.map Name.toString))])
  unless badImports.isEmpty && forbidden.isEmpty && nonstandard.isEmpty do
    throwError "Canonical source dependency/axiom audit failed"
