import Triadic.Tower

/-! # The double root and a quantitative barrier -/
noncomputable section
open Finset Real Filter Topology
namespace Triadic.Fine

theorem xi_bounds : 62/100 < two.root ∧ two.root < 63/100 := by
  have h₁ := two.root_eq
  constructor
  · by_contra! h
    have he : two.balance two.root ≤ two.balance (62/100) := by
      rcases h.eq_or_lt with a|a
      · exact (congrArg _ a).le
      exact (two.balance_strict two.root_pos.le a).le
    rw [h₁,two_balance] at he
    norm_num at he
  by_contra! h
  have he : two.balance (63/100) ≤ two.balance two.root := by
    rcases h.eq_or_lt with a|a
    · exact (congrArg _ a).le
    exact (two.balance_strict (by norm_num) a).le
  rw [h₁,two_balance] at he
  norm_num at he

theorem at_xi : two.critical * two.F two.root = two.root :=
  div_mul_cancel₀ _ (two.F_pos two.root_pos.le).ne'

theorem tangent : two.critical * (4*two.root + 2*two.root^3) = 1 := by
  have he := two.root_eq
  rw [two_balance] at he
  rw [Profile.critical,div_mul_eq_mul_div,div_eq_iff (two.F_pos two.root_pos.le).ne',
    two_F]
  linarith only [he]

theorem tangent_factor (x : ℝ) :
    two.critical * two.F x - x =
      two.critical * (x-two.root)^2 * (2+(x^2+2*two.root*x+3*two.root^2)/2) := by
  have h := at_xi
  rw [two_F] at h ⊢
  linarith only [h, congrArg (fun z => z*(x-two.root)) tangent]

theorem saddle_lower {x : ℝ} (hx : 0 ≤ x) :
    (x-two.root)^2 ≤ 2*(two.critical*two.F x-x) := by
  rw [tangent_factor]
  have hh := two.root_pos
  have h' : 1 ≤ 2*two.critical*(2+(x^2+2*two.root*x+3*two.root^2)/2) := by
    have hc := two.critical_pos
    linarith only [two_bounds.1, show 0 ≤ two.critical*(x^2+2*two.root*x+3*two.root^2) by
      positivity]
  linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (x-two.root))]

theorem rising_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ two.root) :
    (x-two.root)^2 ≤ 2*(two.root-two.critical*two.F x) := by
  have hr := two.root_pos
  have h₀ : (x-two.root)^2 ≤ two.root^2-x^2 := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]
  have h₁ := pow_le_pow_left₀ hx hu 4
  have h₂ : 0 ≤ two.root^2-x^2 := sub_nonneg.mpr (pow_le_pow_left₀ hx hu 2)
  have he := at_xi
  rw [two_F] at he ⊢
  linarith only [he,h₀,h₂,mul_le_mul_of_nonneg_right two_bounds.1.le h₂,
    mul_le_mul_of_nonneg_left h₁ two.critical_pos.le]

theorem one_le_F (x : ℝ) : 1 ≤ two.F x := by
  rw [two_F]
  linarith only [sq_nonneg x,show 0 ≤ x^4 by positivity]

theorem saddle_near {x y R t : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hx : 0 ≤ x)
    (he : |y-two.critical*two.F x| ≤ R/t^2)
    (h : y = x ∨ x ≤ two.root ∧ two.root ≤ y) :
    |x-two.root| ≤ √(2*R)/t := by
  rw [le_div_iff₀ ht,← sq_le_sq₀ (by positivity) (by positivity),
    sq_sqrt (by positivity),mul_pow,sq_abs,← le_div_iff₀ (by positivity)]
  rcases h with rfl|⟨hx',hy⟩
  · linarith only [saddle_lower hx,(abs_le.mp he).1,
      show (2:ℝ)*R/t^2 = 2*(R/t^2) by ring]
  linarith only [rising_lower hx hx',hy,(abs_le.mp he).2,
    show (2:ℝ)*R/t^2 = 2*(R/t^2) by ring]

end Triadic.Fine
