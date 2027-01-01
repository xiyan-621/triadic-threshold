import Triadic.Rates

noncomputable section
open Real Filter Topology
namespace Triadic

theorem decile_affinity : affinity (1/10) (9/10) = 3/5 := by
  rw [affinity,show (1:ℝ)-1/10 = 9/10 by norm_num,show (1:ℝ)-9/10 = 1/10 by norm_num,
    mul_comm (√(9/10)),← sqrt_mul (by norm_num : (0:ℝ) ≤ 1/10),
    show (1:ℝ)/10*(9/10) = (3/10:ℝ)^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 3/10)]
  norm_num

/-- A numerical lower coefficient for the 10–90% width, with no effective n₀ asserted. -/
theorem r4_deciles :
    ∀ᶠ n : ℕ in atTop, (1:ℝ)/10000 <
      (n:ℝ)*√(√n)*(bookQuantile 2 (9/10) n-bookQuantile 2 (1/10) n) := by
  let A := full 2 (by decide)
  have hc : (1:ℝ)/3 < A.profile.critical := by
    change _ < two.critical
    linarith only [two_bounds.1]
  have h : GapConstants A (1/50) 2500 20000 8000001 := by
    have hk : A.k = 2 := rfl
    constructor <;> norm_num [hk,Nat.factorial]
  simp only [bookQuantile,book_probability_eq _ (by decide : 1 ≤ 2)]
  apply window_lower (A := A) (by decide : 2 ≤ 2) h (by linarith)
    (by norm_num : (0:ℝ) < 1/10) (by norm_num : (1:ℝ)/10 < 9/10)
    (by norm_num : (9:ℝ)/10 < 1)
  rw [decile_affinity]
  have hh : (1:ℝ)/9 < A.profile.critical^2 := by nlinarith
  have hl := log_le_sub_one_of_pos (show (0:ℝ) < 3/5 by norm_num)
  linarith only [hh,mul_le_mul_of_nonneg_left hl (sq_nonneg A.profile.critical)]

end Triadic
