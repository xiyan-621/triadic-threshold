import Triadic.GaussianEnclosure
import Mathlib.Data.Real.Pi.Bounds

/-! # A rational certificate for the upper standard normal decile -/
noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace Triadic
namespace Normal

theorem normalizer_bounds :
    2.506628274631000502414 < √(2*π) ∧ √(2*π) < 2.506628274631000502419 := by
  rw [lt_sqrt (by norm_num),sqrt_lt (by positivity) (by norm_num)]
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

set_option maxHeartbeats 1600000 in
theorem lower_integral :
    primitive 21 1.28155156554460046696 < (2:ℝ)/5 * 2.506628274631000502414 := by
  norm_num [primitive,coeff]

set_option maxHeartbeats 1600000 in
theorem upper_integral :
    (2:ℝ)/5 * 2.506628274631000502419 < primitive 20 1.28155156554460046697 := by
  norm_num [primitive,coeff]

theorem quantile_bounds :
    1.28155156554460046696 < quantile (9/10) ∧ quantile (9/10) < 1.28155156554460046697 := by
  rw [← cdf_strict.lt_iff_lt,← cdf_strict.lt_iff_lt (a := quantile (9/10)),
    level (by norm_num : (0:ℝ)<9/10) (by norm_num)]
  have hp : 0 < √(2*π) := by positivity
  unfold cdf
  constructor
  · have h := integral_bounds 21 1.28155156554460046696 (by norm_num)
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ hp]
    rw [show (-1:ℝ)^21 = -1 by norm_num] at h
    linarith only [h,lower_integral,normalizer_bounds.1]
  have h := integral_bounds 20 1.28155156554460046697 (by norm_num)
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ hp]
  rw [show (-1:ℝ)^20 = 1 by norm_num] at h
  linarith only [h,upper_integral,normalizer_bounds.2]

end Normal
end Triadic
