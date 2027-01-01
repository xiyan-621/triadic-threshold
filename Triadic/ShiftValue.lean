import Triadic.UniformDrift

/-! # Closed form and a rational enclosure of the shift -/
noncomputable section
open Real
namespace Triadic.Fine

theorem correction_root : correction = 77/64 - 177/128 * two.root^2 := by
  have h := two.root_eq
  rw [two_balance] at h
  have he : 5*two.root^2*(1+two.root^2)*two.F two.root -
      two.root^2*(bookMoment two.root-two.F two.root)/2 =
      (77/64-177/128*two.root^2)*(two.F two.root)^3 := by
    rw [two_F,bookMoment]
    linear_combination
      (77/64 + 415/128*two.root^2 + 271/64*two.root^4 + 449/128*two.root^6 +
        289/256*two.root^8 + 59/512*two.root^10)*h
  have hf := two.F_pos two.root_pos.le
  rw [correction,div_eq_iff hf.ne',responseConstant,Profile.critical]
  field_simp
  linear_combination (16384 * two.F two.root) * he

theorem correction_exact : correction = (272 - 59*√10)/128 := by
  have hh : (2:ℝ) ≤ √10 := by rw [le_sqrt (by norm_num) (by norm_num)];norm_num
  rw [correction_root,two_root,sq_sqrt (by linarith)]
  ring

theorem correction_bounds :
    667387641016/1000000000000 < correction ∧ correction < 667387641017/1000000000000 := by
  have hi : √10 < 31622776601684/10000000000000 := by
    rw [sqrt_lt (by norm_num) (by norm_num)];norm_num
  have lo : 31622776601683/10000000000000 < √10 := by
    rw [lt_sqrt (by norm_num)];norm_num
  rw [correction_exact]
  constructor <;> linarith only [hi,lo]

end Triadic.Fine
