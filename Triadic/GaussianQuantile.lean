import Triadic.GaussianProfile
import Triadic.CentredScale

/-! # Transferring the quantile limit from N ordinary vertices to n total vertices -/
noncomputable section
open Real Filter Topology
namespace Triadic
open Fine

variable {u v : ℝ}

namespace Fine

def scaleGap (m : ℕ) := unit m * (√((m+3:ℕ):ℝ) - unit m^2)

theorem gap_vanishes : Tendsto scaleGap atTop (𝓝 0) := by
  refine squeeze_zero (fun m => mul_nonneg (unit_pos m).le (root_difference m).1)
    (g := fun m => 2/unit m) (fun m => ?_) (unit_grows.const_div_atTop 2)
  have ht := unit_pos m
  have he : (√((m+3:ℕ):ℝ) + unit m^2) * (√((m+3:ℕ):ℝ) - unit m^2) = 2 := by
    rw [← sq_sub_sq,sq_sqrt (by positivity),← pow_mul,← unit_four];push_cast;ring
  rw [le_div_iff₀ ht,scaleGap,mul_right_comm,← sq,← he]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sqrt_nonneg _)) (root_difference m).1

theorem ratio_limit :
    Tendsto (fun m => √(√((m+3:ℕ):ℝ)) / unit m) atTop (𝓝 1) := by
  have h := ((gap_vanishes.div_atTop ((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp
    unit_grows)).const_add 1).sqrt
  rw [add_zero,sqrt_one] at h
  apply h.congr'
  filter_upwards with m
  have ht := unit_pos m
  change √(1 + scaleGap m / (unit m)^3) = _
  have he : 1 + scaleGap m / (unit m)^3 = √((m+3:ℕ):ℝ) / (unit m)^2 := by
    rw [scaleGap]
    field_simp
    ring
  rw [he,sqrt_div (sqrt_nonneg _),sqrt_sq ht.le]

theorem early_rate_vanishes (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun m => unit m * rate u m) atTop (𝓝 0) := by
  have h := ((unit_grows.const_div_atTop two.critical).sub
    (((tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp unit_grows).const_div_atTop
      correction)).add ((inv_profile hu hu').div_atTop
        ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp unit_grows))
  rw [sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards with m
  have ht := unit_pos m
  dsimp only [Function.comp_def,error,centre]
  field_simp
  ring

theorem position_eq (m : ℕ) (u : ℝ) : windowPosition (m+3) (bookQuantile 2 u (m+3)) =
    (√(√((m+3:ℕ):ℝ)) / unit m) * (error correction u m + 2*(unit m*rate u m)
      - two.critical*scaleGap m) := by
  have ht := unit_pos m
  have hn : ((m+3:ℕ):ℝ) = unit m^4+2 := by rw [← unit_four];push_cast;ring
  rw [windowPosition,rate_eq,error,centre,scaleGap,hn]
  field_simp
  ring

end Fine

/-- The first two terms are common. On the next scale the quantile itself
has a limit given by a standard Gaussian inverse. -/
theorem r4_position_limit (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => windowPosition n (bookQuantile 2 u n)) atTop
      (𝓝 (sigma * Normal.quantile u)) := by
  have hl := ratio_limit.mul (((inv_profile hu hu').add
    ((early_rate_vanishes hu hu').const_mul 2)).sub (gap_vanishes.const_mul two.critical))
  simp only [mul_zero,add_zero,sub_zero,one_mul] at hl
  apply (tendsto_add_atTop_iff_nat 3).mp
  exact hl.congr' (Eventually.of_forall fun m => (position_eq m u).symm)

/-- Every fixed interior interval has a limiting scaled width. -/
theorem r4_width_limit (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    Tendsto (fun n : ℕ => (n:ℝ)*√(√n)*(bookQuantile 2 v n - bookQuantile 2 u n))
      atTop (𝓝 (sigma * (Normal.quantile v - Normal.quantile u))) := by
  rw [mul_sub]
  apply ((r4_position_limit (hu.trans huv) hv).sub (r4_position_limit hu (huv.trans hv))).congr'
  filter_upwards with n
  unfold windowPosition
  ring

end Triadic
