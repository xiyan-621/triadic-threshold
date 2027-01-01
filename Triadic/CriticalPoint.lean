import Triadic.WindowTails

/-! # The probability at the first-order threshold and on the 1/n scale -/
noncomputable section
open Real Filter Topology
namespace Triadic
open Fine
variable {a : ℝ}

def r4Offset (a : ℝ) (n : ℕ) := two.critical / √n - a / n

theorem offset_position (a : ℝ) {n : ℕ} (hn : 0 < n) :
    windowPosition n (r4Offset a n) = √(√(n:ℝ)) * (correction-a) := by
  have hs : 0 < √(n:ℝ) := by positivity
  have he : (n:ℝ)*(two.critical/√n) = two.critical*√n := by
    rw [← mul_div_assoc,div_eq_iff hs.ne',mul_assoc,← sq,sq_sqrt (by positivity),mul_comm]
  rw [windowPosition,r4Offset,mul_sub,he,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  ring

theorem offset_valid (a : ℝ) : ∀ᶠ n in atTop, r4Offset a n ∈ Set.Icc (0:ℝ) 1 := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ))
  have ha : Tendsto (r4Offset a) atTop (𝓝 0) := by
    simpa only [sub_zero] using
      ((sqrt_to_top.comp ht).const_div_atTop two.critical).sub (ht.const_div_atTop a)
  filter_upwards [ha.eventually (gt_mem_nhds (zero_lt_one' ℝ)),
    eventually_small a two.critical_pos,eventually_gt_atTop 0] with n hn h h'
  refine ⟨sub_nonneg.mpr ?_,hn.le⟩
  have hp : 0 < √(n:ℝ) := by positivity
  rw [div_le_div_iff₀ (by positivity) hp]
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp h) hp.le
  rwa [mul_assoc,← sq,sq_sqrt (by positivity)] at he

theorem r4_offset_one (ha : a < (272-59*√10)/128) :
    Tendsto (fun n => bookProbability (Fin (n-2)) 2 (r4Offset a n)) atTop (𝓝 1) := by
  rw [← correction_exact] at ha
  apply r4_above_window ((offset_valid a).mono fun _ hi => hi.2)
  have ht := sqrt_to_top.comp (sqrt_to_top.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact (ht.atTop_mul_const (sub_pos.mpr ha)).congr'
    ((eventually_gt_atTop 0).mono fun _ hi => (offset_position a hi).symm)

theorem r4_offset_zero (ha : (272-59*√10)/128 < a) :
    Tendsto (fun n => bookProbability (Fin (n-2)) 2 (r4Offset a n)) atTop (𝓝 0) := by
  rw [← correction_exact] at ha
  apply r4_below_window ((offset_valid a).mono fun _ hi => hi.1)
  have ht := sqrt_to_top.comp (sqrt_to_top.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact (ht.atTop_mul_const_of_neg (sub_neg.mpr ha)).congr'
    ((eventually_gt_atTop 0).mono fun _ hi => (offset_position a hi).symm)

/-- The leading critical rate lies above the actual window. -/
theorem r4_at_critical : Tendsto (bookChance 2 two.critical) atTop (𝓝 1) := by
  have h : 0 < (272-59*√10)/128 := by
    rw [← correction_exact];linarith only [correction_bounds.1]
  simpa only [bookChance,r4Offset,zero_div,sub_zero] using r4_offset_one h

end Triadic
