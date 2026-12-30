import Triadic

/-!
Check the exported results and fail on any axiom outside the standard three.
Run with `lake env lean Audit.lean`.
-/

open Lean Elab Command

#check Triadic.book_threshold
#check Triadic.book_quantile
#check Triadic.two_critical
#check Triadic.two_bounds
#check Triadic.critical_order
#check Triadic.book_location
#check Triadic.book_window_rates
#check Triadic.r4_deciles

#print axioms Triadic.sharp_threshold
#print axioms Triadic.book_threshold
#print axioms Triadic.book_quantile
#print axioms Triadic.r4_median
#print axioms Triadic.r4_exact
#print axioms Triadic.two_bounds
#print axioms Triadic.critical_order
#print axioms Triadic.book_two_fifths
#print axioms Triadic.book_location
#print axioms Triadic.book_window_rates

run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let targets := #[``Triadic.sharp_threshold, ``Triadic.Sharp.unique, ``Triadic.Sharp.below,
    ``Triadic.Sharp.above, ``Triadic.Profile.strict_optimal, ``Triadic.Profile.optimal,
    ``Triadic.Palette.F_sum, ``Triadic.full_threshold, ``Triadic.pure_threshold,
    ``Triadic.book_threshold, ``Triadic.book_quantile, ``Triadic.two_critical, ``Triadic.two_bounds,
    ``Triadic.r4_exact, ``Triadic.full_strict, ``Triadic.critical_order,
    ``Triadic.book_two_fifths, ``Triadic.book_probability_eq, ``Triadic.stages_eq,
    ``Triadic.completes_at, ``Triadic.book_quantile_solution, ``Triadic.probability_strict,
    ``Triadic.continuous_probability, ``Triadic.r4_median,
    ``Triadic.sparse_or_complete, ``Triadic.gap_tail, ``Triadic.adaptive_affinity,
    ``Triadic.log_affinity_bound, ``Triadic.window_lower, ``Triadic.critical_window,
    ``Triadic.book_window, ``Triadic.Birth.linear_excess, ``Triadic.quantitative_subcritical,
    ``Triadic.budget_crossing, ``Triadic.BookBudget.family, ``Triadic.RootData.fail_bound,
    ``Triadic.quantitative_supercritical, ``Triadic.location_rates, ``Triadic.book_location,
    ``Triadic.window_rates, ``Triadic.book_window_rates, ``Triadic.fills_top, ``Triadic.terminal_probability,
    ``Triadic.finite_recurrence, ``Triadic.escape_count, ``Triadic.r4_deciles]
  for name in targets do
    unless (← getEnv).contains name do
      throwError "Missing theorem {name}"
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unauthorized axiom {ax}"
  logInfo m!"Axiom audit passed for {targets.size} declarations."
