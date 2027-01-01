import Triadic.ExactWindow

/-! # The common shift using the total number of vertices -/
noncomputable section
open Real Filter Topology
namespace Triadic
open Fine
variable {u : ℝ}

/-- Signed position in the sharp window, increasing in the rate. -/
def windowPosition (n : ℕ) (p : ℝ) :=
  √(√(n:ℝ)) * ((n:ℝ)*p - two.critical*√(n:ℝ) + correction)

namespace Fine

theorem root_difference (m : ℕ) : 0 ≤ √((m+3:ℕ):ℝ) - unit m^2 ∧
    unit m * (√((m+3:ℕ):ℝ) - unit m^2) ≤ 2 := by
  have hp := sub_nonneg.mpr (unit_total m).1
  refine ⟨hp,?_⟩
  have he : unit m ≤ √((m+3:ℕ):ℝ) + unit m^2 := by
    nlinarith [unit_one m,sqrt_nonneg ((m+3:ℕ):ℝ)]
  have ha : (√((m+3:ℕ):ℝ) + unit m^2)*(√((m+3:ℕ):ℝ) - unit m^2) = 2 := by
    rw [← sq_sub_sq,sq_sqrt (by positivity),← pow_mul,← unit_four];push_cast;ring
  exact (mul_le_mul_of_nonneg_right he hp).trans ha.le

theorem at_total_size (m : ℕ) {p J : ℝ} (hp : 0 ≤ p)
    (hu : √((m+3:ℕ):ℝ) * p ≤ two.critical + 1)
    (h : |p - centre correction (unit m)| ≤ J / unit m^5) :
    |windowPosition (m+3) p| ≤ 2*(J+4*two.critical+2) := by
  have ht := unit_pos m
  have hc := two.critical_pos
  have h₀ : unit m * p ≤ two.critical + 1 :=
    (mul_le_mul_of_nonneg_right (le_trans (le_self_pow₀ (unit_one m) (by decide : 2 ≠ 0))
      (unit_total m).1) hp).trans hu
  have he : |unit m * (unit m^4 * p - two.critical*unit m^2 + correction)| ≤ J := by
    rw [le_div_iff₀ (by positivity),← abs_of_pos (pow_pos ht 5),← abs_mul] at h
    convert h using 2
    rw [centre];field_simp;ring
  have h₁ := mul_le_mul_of_nonneg_right (root_difference m).2 hc.le
  have h₂ := mul_nonneg (mul_nonneg ht.le (root_difference m).1) hc.le
  have hx : |unit m * (((m+3:ℕ):ℝ)*p - two.critical*√((m+3:ℕ):ℝ) + correction)| ≤
      J+4*two.critical+2 := by
    have hn : ((m+3:ℕ):ℝ) = unit m^4+2 := by rw [← unit_four];push_cast;ring
    rw [abs_le] at he ⊢
    rw [hn] at h₁ h₂ ⊢
    constructor <;> linarith only [he.1,he.2,h₀,h₁,h₂,hc,mul_nonneg ht.le hp]
  have hs : √(√((m+3:ℕ):ℝ)) ≤ 2*unit m := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by linarith only [(unit_total m).2,sq_nonneg (unit m)]⟩
  rw [windowPosition,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  rw [abs_mul,abs_of_pos ht] at hx
  exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left hx (by norm_num))

end Fine

theorem r4_position_bound (hu : 0 < u) (hu' : u < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      |windowPosition n (bookQuantile 2 u n)| ≤ B := by
  obtain ⟨J,hJ,h⟩ := common_shift expansion_proved hu hu'
  have hc := two.critical_pos
  refine ⟨2*(J+4*two.critical+2),by positivity,?_⟩
  obtain ⟨m₀,hm⟩ := eventually_atTop.mp h
  have hl : Tendsto (fun n : ℕ => √n * bookQuantile 2 u n) atTop (𝓝 two.critical) :=
    book_quantile (by decide) hu hu'
  filter_upwards [eventually_ge_atTop (m₀+4),
    hl.eventually (gt_mem_nhds (lt_add_one two.critical))] with n hn h'
  have hp := (book_quantile_solution (by decide : 1 ≤ 2)
    (by omega : 2+2 ≤ n) ⟨hu.le,hu'.le⟩).1.1
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  apply at_total_size m hp h'.le
  rw [rate_eq]
  exact hm m (by omega)

end Triadic
