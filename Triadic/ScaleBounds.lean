import Triadic.WidthConstant

/-! # Enclosing the scale using only rational arithmetic and two square roots -/
noncomputable section
open Real
namespace Triadic.Fine

theorem precise_xi :
    0.62243544783599295797128 < two.root ∧ two.root < 0.62243544783599295797129 := by
  rw [two_root]
  have h : 0 ≤ (√10-2)/3 := by
    have : (2:ℝ) ≤ √10 := by rw [le_sqrt (by norm_num) (by norm_num)];norm_num
    linarith
  rw [lt_sqrt (by norm_num),sqrt_lt h (by norm_num)]
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0:ℝ)<3),lt_sub_iff_add_lt,lt_sqrt (by norm_num)];norm_num
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<3),sub_lt_iff_lt_add,sqrt_lt (by norm_num)
    (by norm_num)];norm_num

theorem precise_F :
    1.8499011822970574808883 < two.F two.root ∧ two.F two.root < 1.8499011822970574808885 := by
  rw [two_F]
  have h := two.root_pos
  obtain ⟨lo,hi⟩ := precise_xi
  constructor
  · linarith only [pow_le_pow_left₀ (by norm_num) lo.le 2,pow_le_pow_left₀ (by norm_num) lo.le 4]
  linarith only [pow_le_pow_left₀ h.le hi.le 2,pow_le_pow_left₀ h.le hi.le 4]

theorem precise_root :
    1.11573782568844815334130 < √(2*two.root) ∧ √(2*two.root) < 1.11573782568844815334133 := by
  have h := two.root_pos
  rw [lt_sqrt (by norm_num),sqrt_lt (by positivity) (by norm_num)]
  constructor <;> linarith only [precise_xi.1,precise_xi.2]

theorem precise_sigma :
    0.6031337437727431879533 < sigma ∧ sigma < 0.6031337437727431879535 := by
  have hf := two.F_pos two.root_pos.le
  rw [sigma_eq,lt_div_iff₀ hf,div_lt_iff₀ hf]
  constructor <;> linarith only [precise_root.1,precise_root.2,precise_F.1,precise_F.2]

end Triadic.Fine
