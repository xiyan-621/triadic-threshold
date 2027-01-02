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
#check Triadic.r4_window
#check Triadic.r4_second_order
#check Triadic.r4_decile_window
#check Triadic.Fine.correction_bounds
#check Triadic.r4_shift_limit
#check Triadic.r4_at_critical
#check Triadic.r4_position_limit
#check Triadic.r4_median_position
#check Triadic.r4_width_limit
#check Triadic.decileConstant_pos
#check Triadic.decileConstant_eq
#check Triadic.decileConstant_bounds
#check Triadic.r4_decile_limit
#check Triadic.r4_decile_exact
#check Triadic.r4_certified_width
#check Triadic.r4_gaussian_window
#check Triadic.r4_fixed_profile
#check Triadic.r4_corrected_centre
#check Triadic.r4_uniform_profile
#check Triadic.r4_uniform_position
#check Triadic.r4_uniform_width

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
#print axioms Triadic.r4_window
#print axioms Triadic.r4_second_order
#print axioms Triadic.r4_at_critical
#print axioms Triadic.r4_decile_limit
#print axioms Triadic.r4_decile_exact
#print axioms Triadic.r4_certified_width
#print axioms Triadic.r4_gaussian_window
#print axioms Triadic.r4_fixed_profile
#print axioms Triadic.r4_corrected_centre
#print axioms Triadic.r4_uniform_profile
#print axioms Triadic.r4_uniform_position
#print axioms Triadic.r4_uniform_width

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
    ``Triadic.finite_recurrence, ``Triadic.escape_count, ``Triadic.r4_deciles,
    ``Triadic.Fine.expansion_proved, ``Triadic.Fine.correction_exact, ``Triadic.Fine.correction_bounds,
    ``Triadic.r4_window, ``Triadic.r4_second_order, ``Triadic.r4_decile_window,
    ``Triadic.r4_position_bound, ``Triadic.r4_shift_limit, ``Triadic.r4_above_window,
    ``Triadic.r4_below_window, ``Triadic.r4_offset_zero, ``Triadic.r4_offset_one,
    ``Triadic.r4_at_critical,
    ``Triadic.Normal.cdf_neg, ``Triadic.Normal.cdf_top,
    ``Triadic.Normal.level, ``Triadic.Normal.quantile_bounds,
    ``Triadic.Normal.Barrier.pay_step, ``Triadic.Normal.Barrier.guard_fair,
    ``Triadic.Fine.Cut.clean_residual, ``Triadic.Fine.Cut.critical_expansion,
    ``Triadic.Fine.heat_contradiction, ``Triadic.Fine.profile,
    ``Triadic.Fine.inv_profile, ``Triadic.Fine.precise_sigma,
    ``Triadic.r4_position_limit, ``Triadic.r4_median_position,
    ``Triadic.r4_width_limit, ``Triadic.decileConstant_pos,
    ``Triadic.decileConstant_eq, ``Triadic.decileConstant_bounds,
    ``Triadic.r4_decile_limit, ``Triadic.r4_decile_exact,
    ``Triadic.r4_certified_width, ``Triadic.r4_gaussian_window,
    ``Triadic.r4_fixed_profile, ``Triadic.r4_corrected_centre,
    ``Triadic.r4_uniform_profile, ``Triadic.r4_uniform_position, ``Triadic.r4_uniform_width]
  for name in targets do
    unless (← getEnv).contains name do
      throwError "Missing theorem {name}"
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} uses unauthorized axiom {ax}"
  logInfo m!"Axiom audit passed for {targets.size} declarations."
