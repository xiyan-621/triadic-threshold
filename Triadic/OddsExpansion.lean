import Triadic.CountTransfer

/-! # Uniform quadratic expansion of the odds -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine

def quadratic (m : ℝ) := m*(m+1)/2
def cubic (m : ℝ) := m*(m+1)*(m+2)/6

theorem failure_lower {p : ℝ} (hp' : p < 1) (n : ℕ) :
    1 - n*p ≤ (1-p)^n := by
  simpa only [mul_neg,← sub_eq_add_neg] using
    one_add_mul_le_pow (show -2 ≤ -p by linarith) n

theorem odds_upper {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) {n : ℕ} (hn : (n:ℝ)*p ≤ 1/2) :
    odds p n ≤ 2*(n:ℝ)*p := by
  have h := failure_lower hp' n
  have h₁ : 1/2 ≤ (1-p)^n := by linarith
  rw [odds,sub_le_iff_le_add,inv_le_iff_one_le_mul₀ (by linarith : 0 < (1-p)^n)]
  linarith only [h,mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ (n:ℝ)*p by positivity)]

theorem reciprocal_series {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (n : ℕ) :
    |1 - (1-p)^n * (1+n*p+quadratic n*p^2)| ≤ cubic n * p^3 := by
  induction n with
  | zero => simp [quadratic,cubic]
  | succ n ih =>
    have he : 1-(1-p)^(n+1) * (1+((n+1:ℕ):ℝ)*p+quadratic (n+1:ℕ)*p^2) =
        (1-(1-p)^n * (1+(n:ℝ)*p+quadratic n*p^2)) +
          (1-p)^n * (quadratic (n+1:ℕ)*p^3) := by
      unfold quadratic
      push_cast
      ring
    have h₁ := pow_le_one₀ (sub_pos.mpr hp').le (sub_le_self _ hp) (n := n)
    have h₂ : 0 ≤ quadratic (n+1:ℕ)*p^3 := by unfold quadratic;positivity
    have h₃ : 0 ≤ (1-p)^n * (quadratic (n+1:ℕ)*p^3) :=
      mul_nonneg (pow_nonneg (sub_pos.mpr hp').le _) h₂
    rw [he]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ih
      ((abs_of_nonneg h₃).le.trans (mul_le_of_le_one_left h₂ h₁))) ?_)
    unfold quadratic cubic
    exact le_of_eq (by push_cast;ring)

theorem odds_expansion {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) {n : ℕ} (hn : (n:ℝ)*p ≤ 1/2) :
    |odds p n - n*p - quadratic n*p^2| ≤ 2*cubic n*p^3 := by
  have h : 1/2 ≤ (1-p)^n := by linarith only [failure_lower hp' n,hn]
  have h₀ : 0 < (1-p)^n := by linarith
  have he : (1-p)^n * (odds p n - n*p - quadratic n*p^2) =
      1-(1-p)^n * (1+(n:ℝ)*p+quadratic n*p^2) := by
    rw [odds,mul_sub,mul_sub,mul_sub,mul_inv_cancel₀ h₀.ne']
    ring
  have hh := reciprocal_series hp hp' n
  rw [← he,abs_mul,abs_of_pos h₀] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right h
    (abs_nonneg (odds p n - n*p - quadratic n*p^2))]

end Triadic.Fine
