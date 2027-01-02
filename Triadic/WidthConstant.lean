import Triadic.GaussianQuantile
import Triadic.CriticalPoint

/-! # Exact limiting width of the independent two-page book window -/
noncomputable section
open Real Filter Topology
namespace Triadic
open Fine

/-- The limiting width between the 0.1 and 0.9 quantiles in units n^(-5/4). -/
def decileConstant : ℝ := 2 * sigma * Normal.quantile (9/10)

theorem decileConstant_eq :
    decileConstant = 2 * √(2*two.root) / two.F two.root * Normal.quantile (9/10) := by
  rw [decileConstant,sigma_eq,mul_div_assoc]

theorem decileConstant_pos : 0 < decileConstant := by
  have hz : 0 < Normal.quantile (9/10) := by
    rw [← Normal.cdf_strict.lt_iff_lt,Normal.level (by norm_num : (0:ℝ) < 9/10)
      (by norm_num),Normal.cdf_zero]
    norm_num
  have := sigma_pos
  unfold decileConstant;positivity

theorem r4_decile_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*√(√n) * (bookQuantile 2 (9/10) n - bookQuantile 2 (1/10) n))
      atTop (𝓝 decileConstant) := by
  have hh := r4_width_limit (by norm_num : (0:ℝ) < 1/10)
    (by norm_num : (1:ℝ)/10 < 9/10) (by norm_num)
  have h := Normal.quantile_neg (by norm_num : (0:ℝ)<9/10) (by norm_num)
  norm_num only [show (1:ℝ)-9/10 = 1/10 by norm_num] at h
  convert hh using 2
  rw [decileConstant,h];ring

theorem r4_median_position :
    Tendsto (fun n => windowPosition n (bookQuantile 2 (1/2) n)) atTop (𝓝 0) := by
  have h := r4_position_limit (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have he : Normal.quantile (1/2) = 0 := by
    apply Normal.cdf_strict.injective
    rw [Normal.level (by norm_num : (0:ℝ)<1/2) (by norm_num),Normal.cdf_zero]
  rwa [he,mul_zero] at h

/-- The profile holds also for moving parameters. Convergence of the
window coordinate itself guarantees that p lies in [0,1] eventually. -/
theorem r4_gaussian_window {p : ℕ → ℝ} {y : ℝ}
    (h : Tendsto (fun n => windowPosition n (p n)) atTop (𝓝 y)) :
    Tendsto (fun n => bookProbability (Fin (n-2)) 2 (p n)) atTop
      (𝓝 (Normal.cdf (y/sigma))) := by
  have bracket (u v : ℝ) (hu : 0 < u) (hu' : u < Normal.cdf (y/sigma))
      (hv : Normal.cdf (y/sigma) < v) (hv' : v < 1) :
      ∀ᶠ n in atTop, u ≤ bookProbability (Fin (n-2)) 2 (p n) ∧
        bookProbability (Fin (n-2)) 2 (p n) ≤ v := by
    have hu₁ := hu'.trans (Normal.cdf_lt _)
    have hv₀ := (Normal.cdf_pos _).trans hv
    have h₁ : sigma * Normal.quantile u < y := by
      rw [mul_comm,← lt_div_iff₀ sigma_pos,← Normal.cdf_strict.lt_iff_lt,Normal.level hu hu₁]
      exact hu'
    have h₂ : y < sigma * Normal.quantile v := by
      rw [mul_comm,← div_lt_iff₀ sigma_pos,← Normal.cdf_strict.lt_iff_lt,Normal.level hv₀ hv']
      exact hv
    filter_upwards [Tendsto.eventually_lt (r4_position_limit hu hu₁) h h₁,
      Tendsto.eventually_lt h (r4_position_limit hv₀ hv') h₂,
      eventually_ge_atTop 4] with n h₃ h₄ hn
    have hl := (windowPosition_strict (by omega : 0 < n)).lt_iff_lt.mp h₃
    have hr := (windowPosition_strict (by omega : 0 < n)).lt_iff_lt.mp h₄
    obtain ⟨hl',hl'',_⟩ := book_quantile_solution (by decide : 1 ≤ 2) hn ⟨hu.le,hu₁.le⟩
    obtain ⟨hr',hr'',_⟩ := book_quantile_solution (by decide : 1 ≤ 2) hn ⟨hv₀.le,hv'.le⟩
    rw [← hl'',← hr'']
    simp only [book_probability_eq _ (by decide : 1 ≤ 2)]
    exact ⟨probability_mono _ _ hl'.1 hl.le (hr.le.trans hr'.2),
      probability_mono _ _ (hl'.1.trans hl.le) hr.le hr'.2⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨u,hu,hu'⟩ := exists_between (max_lt (Normal.cdf_pos _) ha)
    obtain ⟨v,hv,hv'⟩ := exists_between (Normal.cdf_lt (y/sigma))
    exact (bracket u v (max_lt_iff.mp hu).1 hu' hv hv').mono
      fun _ hi => (max_lt_iff.mp hu).2.trans_le hi.1
  intro b hb
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min (Normal.cdf_lt _) hb)
  obtain ⟨u,hu,hu'⟩ := exists_between (Normal.cdf_pos (y/sigma))
  exact (bracket u v hu hu' hv (lt_min_iff.mp hv').1).mono
    fun _ hi => hi.2.trans_lt (lt_min_iff.mp hv').2

/-- The probability in a fixed window, written using the total number of vertices. -/
theorem r4_fixed_profile (y : ℝ) :
    Tendsto (fun n : ℕ => bookProbability (Fin (n-2)) 2
      (two.critical / √n - ((272-59*√10)/128) / n + y / ((n:ℝ)*√(√n))))
      atTop (𝓝 (Normal.cdf (y/sigma))) := by
  rw [← correction_exact]
  apply r4_gaussian_window
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  have h₀ := offset_position correction hn
  rw [sub_self,mul_zero,windowPosition,r4Offset] at h₀
  rw [windowPosition,mul_add (n:ℝ),show (n:ℝ)*(y/(n*√(√n))) = y/√(√n) by field_simp;ring]
  have hi : 0 < √(√(n:ℝ)) := by positivity
  linear_combination -h₀ - (mul_div_cancel₀ y hi.ne')

/-- Propagation at the corrected center has limiting probability one half. -/
theorem r4_corrected_centre :
    Tendsto (fun n : ℕ => bookProbability (Fin (n-2)) 2
      (two.critical / √n - ((272-59*√10)/128) / n)) atTop (𝓝 (1/2:ℝ)) := by
  simpa only [zero_div,add_zero,Normal.cdf_zero] using r4_fixed_profile 0

end Triadic
