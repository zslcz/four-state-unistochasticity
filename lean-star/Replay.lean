import Lean
import Lean.Replay

/-!
Read the proof modules as data. Only the external dependencies are imported.
Lean's replay procedure adds the safe, non-partial declarations to that
environment via the kernel. No pre-existing copy of any target is allowed.
-/
open Lean

private def isLocalModule (n : Name) : Bool :=
  (`Star4).isPrefixOf n || n == `Audit

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo := #[`Audit]
  let mut done : NameSet := {}
  let mut deps : Array Import := #[]
  let mut decls : HashMap Name ConstantInfo := {}
  let mut omitted : Nat := 0
  let mut modCount : Nat := 0
  while !todo.isEmpty do
    let name := todo[todo.size - 1]!
    todo := todo.pop
    if done.contains name then continue
    done := done.insert name
    let (data, _) ← readModuleData (← findOLean name)
    modCount := modCount + 1
    for dep in data.imports do
      if isLocalModule dep.module then
        todo := todo.push dep.module
      else if !deps.any (fun a => a.module == dep.module) then
        deps := deps.push dep
    for ci in data.constants do
      -- Compiler-generated unsafe specializations cannot be used by the proofs.
      if ci.isUnsafe || ci.isPartial then
        omitted := omitted + 1
        continue
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"Unproved safe declaration: {ci.name}")
      if decls.contains ci.name then
        throw (IO.userError s!"Duplicate declaration: {ci.name}")
      decls := decls.insert ci.name ci
  IO.println s!"Local modules: {modCount}. Safe non-partial declarations: {decls.size}."
  IO.println s!"Omitted unsafe/partial declarations: {omitted}. Local safe axioms: 0."
  let base ← importModules deps {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if isLocalModule name then
      throw (IO.userError s!"Project module already imported: {name}")
  let targets := #[`four_by_four_star, `star_matrix_four, `Star4.feasible_star]
  if base.header.trustLevel != 0 then throw (IO.userError "Expected trust level zero")
  for (n, _) in decls.toList do
    if base.contains n then throw (IO.userError s!"Already present in base: {n}")
  IO.println s!"External imports only. Kernel trust level: {base.header.trustLevel}."
  let checked ← base.replay decls
  for (n, _) in decls.toList do
    unless checked.contains n do throw (IO.userError s!"Replay missed: {n}")
  for n in targets do
    unless (checked.find? n).any (fun ci => match ci with | .thmInfo _ => true | _ => false) do
      throw (IO.userError s!"Missing theorem after replay: {n}")
    IO.println s!"Replayed theorem: {n}"
