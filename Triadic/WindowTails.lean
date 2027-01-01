import Triadic.CentredScale

/-! # Moving parameters outside the sharp window -/
noncomputable section
open Real Filter Topology
namespace Triadic
open Fine
variable {u : ℝ} {p : ℕ → ℝ}

theorem r4_shift_limit (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n : ℕ => (n:ℝ)*(two.critical / √n - bookQuantile 2 u n)) atTop
      (𝓝 ((272-59*√10)/128)) := by
  obtain ⟨B,_,h⟩ := r4_position_bound hu hu'
  rw [← correction_exact]
  have ht := sqrt_to_top.comp (sqrt_to_top.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze' (ht.const_div_atTop B)
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h,eventually_gt_atTop 0] with n hn h₀
  have hs : 0 < √(n:ℝ) := by positivity
  have he : (n:ℝ)*(two.critical/√n) = two.critical*√n := by
    rw [← mul_div_assoc,div_eq_iff hs.ne',mul_assoc,← sq,sq_sqrt (by positivity),mul_comm]
  change dist _ _ ≤ B / √(√(n:ℝ))
  rw [Real.dist_eq,mul_sub,he,le_div_iff₀ (by positivity),mul_comm,←
    abs_of_pos (show 0 < √(√(n:ℝ)) by positivity),← abs_mul]
  rw [windowPosition] at hn
  rw [← abs_neg]
  convert hn using 2
  ring

theorem windowPosition_strict {n : ℕ} (hn : 0 < n) : StrictMono (windowPosition n) := by
  intro a b hab
  unfold windowPosition
  gcongr

theorem r4_above_window (hp : ∀ᶠ n in atTop, p n ≤ 1)
    (ht : Tendsto (fun n => windowPosition n (p n)) atTop atTop) :
    Tendsto (fun n => bookProbability (Fin (n-2)) 2 (p n)) atTop (𝓝 1) := by
  have hu (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
      ∀ᶠ n in atTop, u ≤ bookProbability (Fin (n-2)) 2 (p n) ∧
        bookProbability (Fin (n-2)) 2 (p n) ≤ 1 := by
    obtain ⟨B,_,h⟩ := r4_position_bound hu hu'
    filter_upwards [h,ht.eventually (eventually_gt_atTop B),hp,eventually_ge_atTop 4]
      with n hn h' hp' hn'
    have he := (windowPosition_strict (by omega : 0 < n)).lt_iff_lt.mp
      (lt_of_le_of_lt (abs_le.mp hn).2 h')
    obtain ⟨hq,hq',_⟩ := book_quantile_solution (by decide : 1 ≤ 2) hn' ⟨hu.le,hu'.le⟩
    rw [← hq',book_probability_eq _ (by decide : 1 ≤ 2),book_probability_eq _ (by decide : 1 ≤ 2)]
    exact ⟨probability_mono _ _ hq.1 he.le hp',(probability_bounds _ _ (hq.1.trans he.le) hp').2⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨u,hu₁,hu₂⟩ := exists_between (max_lt zero_lt_one ha)
    exact (hu u (max_lt_iff.mp hu₁).1 hu₂).mono fun _ hi =>
      (max_lt_iff.mp hu₁).2.trans_le hi.1
  intro b hb
  exact (hu (1/2) (by norm_num) (by norm_num)).mono fun _ hi => hi.2.trans_lt hb

theorem r4_below_window (hp : ∀ᶠ n in atTop, 0 ≤ p n)
    (ht : Tendsto (fun n => windowPosition n (p n)) atTop atBot) :
    Tendsto (fun n => bookProbability (Fin (n-2)) 2 (p n)) atTop (𝓝 0) := by
  have hu (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
      ∀ᶠ n in atTop, 0 ≤ bookProbability (Fin (n-2)) 2 (p n) ∧
        bookProbability (Fin (n-2)) 2 (p n) ≤ u := by
    obtain ⟨B,_,h⟩ := r4_position_bound hu hu'
    filter_upwards [h,ht.eventually (eventually_lt_atBot (-B)),hp,eventually_ge_atTop 4]
      with n hn h' hp' hn'
    have he := (windowPosition_strict (by omega : 0 < n)).lt_iff_lt.mp
      (lt_of_lt_of_le h' (abs_le.mp hn).1)
    obtain ⟨hq,hq',_⟩ := book_quantile_solution (by decide : 1 ≤ 2) hn' ⟨hu.le,hu'.le⟩
    rw [← hq',book_probability_eq _ (by decide : 1 ≤ 2),book_probability_eq _ (by decide : 1 ≤ 2)]
    exact ⟨(probability_bounds _ _ hp' (he.le.trans hq.2)).1,probability_mono _ _ hp' he.le hq.2⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact (hu (1/2) (by norm_num) (by norm_num)).mono fun _ hi => ha.trans_le hi.1
  intro b hb
  obtain ⟨u,hu₁,hu₂⟩ := exists_between (lt_min zero_lt_one hb)
  exact (hu u hu₁ (lt_min_iff.mp hu₂).1).mono fun _ hi => hi.2.trans_lt (lt_min_iff.mp hu₂).2

end Triadic
