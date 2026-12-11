import Lean

open Lean

def reportProofCoverage : Lean.Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let some model := env.getModuleIdx? `WiredRootAssembly <|>
      env.getModuleIdx? `ProductionWirelessRoot <|> env.getModuleIdx? `VifObservers
    | throwError "Missing parser model"
  let mut statements : NameMap Name := {}
  let mut pending := #[]
  for moduleData in env.header.moduleData[model.toNat + 1:] do
    for decl in moduleData.constants do
      if !decl.isTheorem || decl.name.getRoot == `m_bus_parser || decl.name.getRoot == `m_bus_application_layer then continue
      if ← Lean.Elab.Command.liftCoreM (isAutoDeclOrPrivate_Internal decl.name) then continue
      if ← Lean.Elab.Command.liftCoreM (Meta.isEqnThm decl.name) then continue
      for refName in decl.type.getUsedConstants do
        statements := statements.insert refName decl.name
      pending := pending.push decl.name
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let symbol := pending.back!
    pending := pending.pop
    if seen.contains symbol then continue
    seen := seen.insert symbol
    let some idx := env.getModuleIdxFor? symbol | continue
    if idx.toNat < model.toNat then continue
    let some decl := env.find? symbol | continue
    if idx == model && decl.isDefinition then
      if let some doc ← findDocString? env symbol then
        if let some source := (doc.splitOn "\n").find? (·.startsWith "Source: ") then
          let statement := (statements.find? symbol).map toString |>.getD ""
          IO.println s!"{source}\t{symbol}\t{statement}"
    for dep in decl.getUsedConstantsAsSet do
      pending := pending.push dep
