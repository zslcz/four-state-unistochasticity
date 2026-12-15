import Audit
/-! Breadth-first search through local constants in the types and values of the
matrix theorem and its dependencies. This is a navigation aid, not a kernel check.
The inclusion projection is a separate corollary of the ordering theorem. -/
open Lean
run_cmd do
  let env ← getEnv
  let mut nodes := #[`star_matrix_four]
  let mut seen : NameSet := {}
  let mut i : Nat := 0
  let mut routes : HashMap Name String := {}
  routes := routes.insert `star_matrix_four "star_matrix_four"
  while i < nodes.size do
    let n := nodes[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "unknown {n}"
    let mut cs := ci.type.getUsedConstants
    if let some val := ci.value? then cs := cs ++ val.getUsedConstants
    for c in cs do
      if routes.contains c then continue
      let some idx := env.getModuleIdxFor? c | continue
      let m := env.header.moduleNames.get! idx
      if !((`Star4).isPrefixOf m || m == `Audit) then continue
      routes := routes.insert c (routes.findD n "?" ++ " -> " ++ c.toString)
      nodes := nodes.push c
  logInfo m!"project declarations reached: {routes.size}"
  for n in #[`Star4.gap_contact, `Star4.realization,`Star4.Witness.boundary,
      `Star4.Witness.inclusion,`Star4.Sym.separation, `Star4.Sym.orient, `Star4.Sym.limit_block,`Star4.Sym.secant,
      `Star4.Sym.Model.weak_coordinates,`Star4.terminal,`Star4.radial_identity,
      `Star4.Oriented.impossible,`Star4.Sym.from_order] do
    logInfo m!"{routes.findD n (s!"not reached as a named declaration: {n}")}"
