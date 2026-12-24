import Lean

/-! Fails unless every declaration of a library (default `Geomnum`) depends only on
Lean's three standard axioms. Catches `sorry` (`sorryAx`) and project axioms in
the compiled library.

Run after `lake build`: `lake env lean --run scripts/CheckAxioms.lean [Library]` -/

open Lean

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def main (args : List String) : IO UInt32 := do
  let lib := (args.head?.getD "Geomnum").toName
  initSearchPath (← findSysroot)
  -- with extensions loaded, `collectAxioms` reads the lists stored in Mathlib's oleans
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := lib }] {} (loadExts := true)
  let mut checked := 0
  let mut bad : Array String := #[]
  for (name, _) in env.constants.map₁.toList do
    -- compiler stages such as `_cstage2` reference opaque specialisation constants
    if name.isInternal then continue
    let some idx := env.getModuleIdxFor? name | continue
    unless lib.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    checked := checked + 1
    let (axioms, _) ← (collectAxioms name : CoreM _).toIO
      { fileName := "CheckAxioms", fileMap := default } { env }
    for ax in axioms do
      unless standardAxioms.contains ax do
        bad := bad.push s!"{name} depends on {ax}"
  bad.forM IO.println
  IO.println s!"{checked} declarations checked, {bad.size} findings"
  return if bad.isEmpty && checked > 0 then 0 else 1
