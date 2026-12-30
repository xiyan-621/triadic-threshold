# Lean proof guide

Import `Triadic` from [the root module](../Triadic.lean). All names below use the `Triadic` namespace. The [audit](../Audit.lean) prints the leading statements, including their quantifiers.

## Paper I

| Question | Entry points |
| --- | --- |
| Which trials exist? | [Geometry](Geometry.lean), [Models](Models.lean), [Bernoulli](Bernoulli.lean), [Hubs](Hubs.lean) |
| Why do the round and closure laws agree? | [stages_eq and book_probability_eq](Rounds.lean), [completes_at](Stopping.lean) |
| Why is the scalar maximum unique? | [Profile](Profile.lean), [Constants](Constants.lean) |
| What is the threshold? | [sharp_threshold and Sharp.unique](Threshold.lean), [book_threshold](Rounds.lean) |
| What about quantiles? | [book_quantile_solution and r4_median](Median.lean), [book_quantile and critical_order](Comparison.lean) |
| What is the exact constant for four vertices per book? | [two_critical and two_bounds](Models.lean), [r4_exact](Constants.lean) |

## Paper II

| Step | Entry points |
| --- | --- |
| Sparse or complete | [Failures](Failures.lean), [Cut](Cut.lean), [Gap](Gap.lean), [GapLimit](GapLimit.lean) |
| Lower bound on the width | [Adaptive](Adaptive.lean), [Information](Information.lean), [Window](Window.lean) |
| Lower bound on the location | [Frame](Frame.lean), [LinearExcess](LinearExcess.lean), [LowerRate](LowerRate.lean) |
| Upper bound on the location | [Mass](Mass.lean), [Crossing](Crossing.lean), [BudgetFamily](BudgetFamily.lean), [RootSquare](RootSquare.lean), [UpperRate](UpperRate.lean) |
| Main bounds and numerical coefficient | [book_location and book_window_rates](Rates.lean), [r4_deciles](Deciles.lean) |
| Exact finite recursion | [terminal_probability and finite_recurrence](Recurrence.lean), [escape_count](EscapeCount.lean) |

The finite product law is evaluated by explicit sums. Run the [verification commands](../README.md#reproduce-the-results) at the repository root.
