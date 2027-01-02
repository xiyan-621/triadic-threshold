import Triadic.Deciles
import Triadic.WidthCertificate
import Triadic.UniformInverse
import Triadic.EscapeCount

/-!
# Sharp thresholds and finite-size bounds for independent book closure

* `Triadic.book_threshold` gives the two limits on actual books.
* `Triadic.completes_at` gives a deterministic bound on the number of rounds.
* `Triadic.book_quantile_solution` proves the quantile is a unique probability.
* `Triadic.book_quantile` gives the limit of every scaled quantile.
* `Triadic.sharp_threshold` covers general finite lists of multiplicities.
* `Triadic.critical_order` compares the two page conventions and the candidate.
* `Triadic.two_critical` and `Triadic.two_bounds` identify the r = 4 constant.
* `Triadic.sparse_or_complete` gives the terminal graph dichotomy.
* `Triadic.log_affinity_bound` compares two adaptive query laws.
* `Triadic.book_location` gives one-sided rates for quantile locations.
* `Triadic.book_window_rates` gives two-sided bounds on quantile widths.
* `Triadic.r4_window` gives the sharp order for every fixed quantile interval at r = 4.
* `Triadic.r4_second_order` identifies the common displacement of all such quantiles.
* `Triadic.r4_shift_limit` gives the shift using the total vertex count.
* `Triadic.r4_gaussian_window` identifies the profile at finite window coordinates.
* `Triadic.r4_fixed_profile` and `Triadic.r4_corrected_centre` give the explicit limits.
* `Triadic.r4_uniform_profile` controls the approximation for all probabilities at once.
* `Triadic.r4_uniform_position` and `Triadic.r4_uniform_width` allow levels in compact interior intervals.
* `Triadic.r4_position_limit` and `Triadic.r4_width_limit` identify all interior quantiles and widths.
* `Triadic.r4_decile_exact` gives the exact 10% to 90% limit by a unique Gaussian integral.
* `Triadic.r4_certified_width` includes a rational enclosure of the same constant.
* `Triadic.r4_at_critical` gives the propagation limit at the leading threshold.
* `Triadic.r4_deciles` gives an explicit coefficient for the 10% to 90% interval.
* `Triadic.finite_recurrence` and `Triadic.escape_count` give exact finite-size probabilities.
-/
