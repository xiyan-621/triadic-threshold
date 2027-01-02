import Lean

/-!
Read project module data without adding it to the starting environment.
Load only the external imports, then check the project's declarations using
Lean 4.19's kernel replay facility. Run `lake env lean --run Replay.lean`.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending : Array Name := #[`Triadic]
  let mut seen : NameSet := {}
  let mut deps : Array Import := #[]
  let mut mods : Array (Name × ModuleData) := #[]
  let mut count := 0
  let mut skipped := 0
  while !pending.isEmpty do
    let m := pending.back!
    pending := pending.pop
    if seen.contains m then continue
    seen := seen.insert m
    if !(`Triadic).isPrefixOf m then
      deps := deps.push {module := m}
      continue
    let (md, _) ← readModuleData (← findOLean m)
    mods := mods.push (m, md)
    for im in md.imports do
      pending := pending.push im.module
  let base ← importModules deps {} (trustLevel := 0)
  if base.contains `Triadic.book_threshold then
    throw <| IO.userError "The starting environment already contains the proof"
  let mut checked := base
  let n := mods.size
  let mut done : NameSet := {}
  while !mods.isEmpty do
    let mut rest := #[]
    for (m, md) in mods do
      if md.imports.any (fun i => (`Triadic).isPrefixOf i.module && !done.contains i.module) then
        rest := rest.push (m, md)
        continue
      let mut data : Std.HashMap Name ConstantInfo := {}
      for ci in md.constants do
        if ci.isUnsafe || ci.isPartial then
          if ci.isTheorem then
            throw <| IO.userError s!"A theorem was skipped: {ci.name}"
          if args.contains "list-skipped" then
            IO.println s!"Skipped {ci.name}"
          skipped := skipped+1
          continue
        if let .axiomInfo _ := ci then
          throw <| IO.userError s!"Unexpected new axiom {ci.name} in {m}"
        data := data.insert ci.name ci
      -- Start a fresh elaborator namespace each time. Private auxiliary names
      -- from different modules can have the same user-facing suffix.
      let result ← Environment.replay data checked
      checked := Environment.ofKernelEnv result.toKernelEnv
      for (name, _) in data.toList do
        unless (checked.toKernelEnv.find? name).isSome do
          throw <| IO.userError s!"Missing declaration after replay: {name}"
      count := count + data.size
      done := done.insert m
    if rest.size == mods.size then
      throw <| IO.userError "Unresolved imports"
    mods := rest
  IO.println s!"Replayed {count} declarations from {n} local modules ({skipped} unsafe/partial skipped)"
  for target in [`Triadic.sharp_threshold, `Triadic.book_threshold, `Triadic.book_quantile,
      `Triadic.critical_order, `Triadic.r4_exact, `Triadic.two_bounds,
      `Triadic.sparse_or_complete, `Triadic.log_affinity_bound, `Triadic.Birth.linear_excess,
      `Triadic.book_location, `Triadic.book_window_rates, `Triadic.finite_recurrence, `Triadic.escape_count,
      `Triadic.r4_deciles, `Triadic.r4_second_order, `Triadic.r4_window, `Triadic.r4_decile_window,
      `Triadic.r4_shift_limit, `Triadic.r4_above_window, `Triadic.r4_below_window, `Triadic.r4_at_critical,
      `Triadic.Normal.cdf_neg, `Triadic.Normal.cdf_top,
      `Triadic.Normal.level, `Triadic.Normal.quantile_bounds,
      `Triadic.Normal.Barrier.pay_step, `Triadic.Normal.Barrier.guard_fair,
      `Triadic.Fine.Cut.clean_residual, `Triadic.Fine.Cut.critical_expansion,
      `Triadic.Fine.heat_contradiction, `Triadic.Fine.profile,
      `Triadic.Fine.inv_profile, `Triadic.Fine.precise_sigma,
      `Triadic.r4_position_limit, `Triadic.r4_median_position,
      `Triadic.r4_width_limit, `Triadic.decileConstant_pos,
      `Triadic.decileConstant_eq, `Triadic.decileConstant_bounds,
      `Triadic.r4_decile_limit, `Triadic.r4_decile_exact,
      `Triadic.r4_certified_width, `Triadic.r4_gaussian_window,
      `Triadic.r4_fixed_profile, `Triadic.r4_corrected_centre,
    `Triadic.r4_uniform_profile, `Triadic.r4_uniform_position, `Triadic.r4_uniform_width] do
    unless (checked.toKernelEnv.find? target).isSome do
      throw <| IO.userError s!"Missing result after replay: {target}"
  IO.println "Kernel replay passed."
