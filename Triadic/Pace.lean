import Triadic.Envelopes

noncomputable section
open Finset Real Filter Topology
namespace Triadic
variable {A : Palette} {n : ℕ} {t α : ℝ}

/-- The scale on the upper side can be finer than the one on the lower side. -/
def upperScale (A : Palette) (n : ℕ) := exp (log n / (2*((A.k:ℝ)+1)))
def pace (A : Palette) (α : ℝ) (n : ℕ) := α*upperScale A n/log n
def upperC (A : Palette) (t : ℝ) := A.profile.critical*(1+4/t)

structure Advance (A : Palette) (n : ℕ) (t : ℝ) : Prop where
  four : 4 ≤ t
  log1 : 1 ≤ log n
  room : (t*log n)^(A.k+1) ≤ √n

theorem upperScale_pow (A : Palette) (hn : 0 < n) :
    (upperScale A n)^(A.k+1) = √n := by
  unfold upperScale
  rw [← exp_nat_mul]
  push_cast
  rw [show ((A.k:ℝ)+1)*(log n/(2*((A.k:ℝ)+1))) = log n/2 by field_simp;ring,
    exp_half,exp_log (by positivity)]

theorem pace_grows (A : Palette) (ha : 0 < α) : Tendsto (pace A α) atTop atTop := by
  let d := 4*((A.k:ℝ)+1)
  have hd : 0 < d := by unfold d;positivity
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := tendsto_exp_atTop.comp (hl.atTop_div_const hd)
  refine tendsto_atTop_mono' atTop ?_ ((ht.const_mul_atTop ha).atTop_div_const hd)
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < log (n:ℝ) at hn
  let x := log n/d
  change α*exp x/d ≤ α*exp (log n/(2*((A.k:ℝ)+1)))/log n
  rw [show log n/(2*((A.k:ℝ)+1)) = x+x by unfold x d;field_simp;ring,exp_add,
    div_le_div_iff₀ hd hn]
  have hx : log n ≤ exp x*d := by
    rw [← div_le_iff₀ hd]
    exact le_trans (le_add_of_nonneg_right one_pos.le) (add_one_le_exp x)
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ α*exp x by positivity)]

theorem pace_power (A : Palette) (α : ℝ) (hn : 0 < n) (hl : 1 ≤ log n) :
    (pace A α n * log n)^(A.k+1) = α^(A.k+1)*√n := by
  rw [pace,div_mul_cancel₀ _ (one_pos.trans_le hl).ne',mul_pow,upperScale_pow A hn]

theorem eventually_advance (A : Palette) (ha : 0 < α) (ha' : α ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Advance A n (pace A α n) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(pace_grows A ha).eventually (eventually_ge_atTop 4),
    hl.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ)] with n h hl' hn
  refine ⟨h,hl',?_⟩
  rw [pace_power A _ hn hl']
  exact mul_le_of_le_one_left (sqrt_nonneg _) (pow_le_one₀ ha.le ha')

namespace Advance
variable (a : Advance A n t)
include a

theorem pos : 0 < t := by linarith [a.four]

theorem base : 1 ≤ t*log n :=
  one_le_mul_of_one_le_of_one_le (by linarith [a.four]) a.log1

theorem scale_le : t ≤ √n :=
  (le_mul_of_one_le_right a.pos.le a.log1).trans
    ((le_self_pow₀ a.base (by omega : A.k+1 ≠ 0)).trans a.room)

theorem positive : 0 < n := by
  have := a.pos.trans_le a.scale_le
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at this

theorem span_le : (span A n t:ℝ) ≤ spanFactor A * (t*log n) := by
  have ht := a.pos
  have hl := one_pos.trans_le a.log1
  have hh : (batch n t:ℝ) ≤ 3*(t*log n) := by
    unfold batch
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*t*log n by positivity),a.base]
  unfold span spanFactor
  push_cast
  linarith only [a.base,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) A.k)]

theorem small_discount : (n:ℝ)^2*(1-1/t)^(batch n t) ≤ 1 := by
  have ht := a.pos
  have hq : 0 ≤ 1-1/t := sub_nonneg.mpr ((div_le_one ht).mpr (by linarith [a.four]))
  have hx : 1-1/t ≤ exp (-(1/t)) := by linarith only [add_one_le_exp (-(1/t))]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hx (batch n t))
    (sq_nonneg (n:ℝ)))
  rw [← exp_nat_mul,← exp_log (show 0 < (n:ℝ)^2 by have := a.positive;positivity),
    ← exp_add,exp_le_one_iff,log_pow]
  push_cast
  have hh : 2*t*log n ≤ (batch n t:ℝ) := Nat.le_ceil _
  field_simp
  apply div_nonpos_of_nonpos_of_nonneg _ ht.le
  linarith only [hh]

theorem coeff :
    A.profile.critical ≤ upperC A t ∧ upperC A t ≤ 2*A.profile.critical := by
  have hc := A.profile.critical_pos
  have ht := a.pos
  unfold upperC
  constructor
  · exact le_mul_of_one_le_right hc.le (by simp [show 0 ≤ 4/t by positivity])
  · rw [mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ hc.le
    linarith only [(div_le_one ht).mpr a.four]

end Advance
end Triadic
