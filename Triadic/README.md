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

## Paper III

For two universal vertices, [ExactWindow](ExactWindow.lean) proves the two-sided window bounds and the second-order quantile expansion. The parameters $u,v$ are fixed inside $(0,1)$. The constants in the bounds may depend on these quantiles. All results refer to complete propagation.

| Result | Lean declaration |
| --- | --- |
| Closed form and strict rational bounds for $\mu$ | [Fine.correction_exact and Fine.correction_bounds](ShiftValue.lean) |
| Position in terms of $N=n-2$ | [r4_second_order](ExactWindow.lean) |
| Position using $n$ and limit of $n(C/\sqrt n-p_n(u))$ | [r4_position_bound](CentredScale.lean), [r4_shift_limit](WindowTails.lean) |
| Matching width exponents and the decile bound | [r4_window and r4_decile_window](ExactWindow.lean) |
| Moving parameters outside the window | [r4_above_window and r4_below_window](WindowTails.lean) |
| Limits at $C/\sqrt n-a/n$ for $a\ne\mu$, including $a=0$ | [r4_offset_one, r4_offset_zero and r4_at_critical](CriticalPoint.lean) |

### How to read the proof

1. **Probability space.** [Hubs](Hubs.lean) encodes the actual hub subsets by bijections. [Rounds](Rounds.lean) identifies the product laws and defines the probability on ordinary vertices. [Comparison](Comparison.lean) defines the quantile by an infimum. [Median](Median.lean) proves that it solves the probability equation. In [ExactWindow](ExactWindow.lean), [Fine.rate_eq](ExactWindow.lean) identifies the internal rate at $m$ with the actual book quantile at $n=m+3$. Thus $t^4=m+1=N$.
2. **Reduction.** [Scenarios](Scenarios.lean) selects a sequence of sizes from a hypothetical unbounded error. [Boundary](Boundary.lean) locates a critical step. [Drift](Drift.lean) proves that two trajectory estimates rule out this sequence. [WindowCriterion](WindowCriterion.lean) then combines the common shift with the lower bound of Paper II.
3. **A controlled history.** [History](History.lean) keeps observations at different rounds. [Incidence](Incidence.lean), [SignedTest](SignedTest.lean) and [SupportProbe](SupportProbe.lean) control signed and absolute products. [TestPrice](TestPrice.lean) bounds the initial test cost. [TestPath](TestPath.lean) chooses a trajectory.
4. **Uniform estimates.** [Orders](Orders.lean) distinguishes estimates with a subpower loss from those with a fixed constant. Its unit of degree is $N^{1/8}$. [WideEstimate](WideEstimate.lean) terminates the large-pattern induction. [CountTransfer](CountTransfer.lean) and [FirstCounts](FirstCounts.lean) control smaller patterns. [EveryStep](EveryStep.lean) verifies the regularity conditions through all eligible rounds.
5. **Old pages.** [Cancel](Cancel.lean), [OldCorrection](OldCorrection.lean), [HighCounts](HighCounts.lean) and [Borderline](Borderline.lean) isolate repeated vertices that contribute at order $t^{-2}$. [VariableDamping](VariableDamping.lean) and [WedgeCoefficient](WedgeCoefficient.lean) treat different observation times on the two edges of a path.
6. **Coefficients.** [TriangleMean](TriangleMean.lean), [TwoPageMean](TwoPageMean.lean), [LoopCoefficient](LoopCoefficient.lean) and [CycleProduct](CycleProduct.lean) evaluate the surviving correlations. [ProbeExpansion](ProbeExpansion.lean), [ReplyExpansion](ReplyExpansion.lean) and [Occupation](Occupation.lean) distinguish available from already occupied spines.
7. **Removing the hypothesis.** [ResponseConstant](ResponseConstant.lean) proves the two drift estimates with fixed constants. [UniformDrift](UniformDrift.lean) makes them uniform over all eligible rounds. Its theorem `Fine.expansion_proved` discharges the premise of both conditional results in [WindowCriterion](WindowCriterion.lean). [ShiftValue](ShiftValue.lean) evaluates the coefficient. The final statements in [ExactWindow](ExactWindow.lean) require only inequalities on the quantiles.

## Paper IV

For $n$ total vertices, `windowPosition n p` is the coordinate $n^{5/4}(p-C/\sqrt n+\mu/n)$. The exact finite probability uses `bookProbability (Fin (n-2)) 2 p`. To inspect the final width statement directly, start with [WidthCertificate](WidthCertificate.lean). The integral there determines the standard normal quantile uniquely.

| Step | Main declarations or modules |
| --- | --- |
| New error scale in the counting argument | [WideLaw](WideLaw.lean), [WideCollisions](WideCollisions.lean), [HighCounts](HighCounts.lean), [Precision](Precision.lean) |
| Separate the martingale sum and localize the deciding round | [`clean_residual`](ResponseConstant.lean), [`clock_precision` and `critical_expansion`](CriticalClock.lean) |
| Define the Gaussian integral and choose a test | [GaussianLaw](GaussianLaw.lean), [HeatPrice](HeatPrice.lean), [HeatBarrier](HeatBarrier.lean) |
| Prove the conditional one-question inequality | [QuadraticTaylor](QuadraticTaylor.lean), [HeatUniform](HeatUniform.lean), [HeatStep](HeatStep.lean), [StoppedHeat](StoppedHeat.lean), [HeatQuestion](HeatQuestion.lean) |
| Add the test to the selected history | [HeatRider](HeatRider.lean), [HeatScenarios](HeatScenarios.lean), [HeatObserved](HeatObserved.lean), [HeatContradiction](HeatContradiction.lean) |
| Profile in ordinary-vertex coordinates and inversion | [`Fine.profile` and `Fine.inv_profile`](GaussianProfile.lean) |
| First three terms of each quantile and the width limit | [`r4_position_limit` and `r4_width_limit`](GaussianQuantile.lean) |
| Moving trial rates and the corrected centre | [`r4_gaussian_window` and `r4_corrected_centre`](WidthConstant.lean) |
| Uniform approximation and varying levels | [`r4_uniform_profile`](UniformProfile.lean), [`r4_uniform_position` and `r4_uniform_width`](UniformInverse.lean) |
| Rational bounds, including the inverse Gaussian integral | [GaussianEnclosure](GaussianEnclosure.lean), [DecileNormal](DecileNormal.lean), [ScaleBounds](ScaleBounds.lean) |
| Exact 10% to 90% width and strict enclosure | [`r4_decile_exact` and `r4_certified_width`](WidthCertificate.lean) |

The [audit](../Audit.lean) traverses the axiom dependencies of the named results. The [replay](../Replay.lean) checks the local declarations again over the imported dependencies. The mathematical proofs do not read the simulation archive.
