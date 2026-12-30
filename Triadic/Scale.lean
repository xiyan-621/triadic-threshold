import Triadic.Crossing
import Triadic.Window

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {A : Palette} {n : ℕ} {t : ℝ}

/-- The inverse of the normalized location error, for n > 1. -/
def precision (A : Palette) (n : ℕ) :=
  exp (log n/(4*((A.k:ℝ)+4))) / √(log n)

def batch (n : ℕ) (t : ℝ) := ⌈2*t*log n⌉₊

def span (A : Palette) (n : ℕ) (t : ℝ) := 1+2*A.k*batch n t

def spanFactor (A : Palette) : ℝ := 1+6*A.k

structure Timing (A : Palette) (n : ℕ) (t : ℝ) : Prop where
  four : 4 ≤ t
  log1 : 1 ≤ log n
  time : √n = (t^2*log n)^(A.k+4)

theorem precision_grows (A : Palette) : Tendsto (precision A) atTop atTop := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop_mono' atTop ?_ ((sqrt_to_top.comp ht).atTop_div_const
    (show 0 < 4*((A.k:ℝ)+4) by positivity))
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < log (n:ℝ) at hn
  change √(log (n:ℝ))/(4*((A.k:ℝ)+4)) ≤ _
  rw [precision,le_div_iff₀ (sqrt_pos.mpr hn),div_mul_eq_mul_div,← sq,sq_sqrt hn.le]
  linarith only [add_one_le_exp (log n/(4*((A.k:ℝ)+4)))]

theorem eventual_timing (A : Palette) :
    ∀ᶠ n : ℕ in atTop, Timing A n (precision A n) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(precision_grows A).eventually (eventually_ge_atTop 4),
    ht.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ)] with n h₁ h₂ h₃
  refine ⟨h₁,h₂,?_⟩
  have hl : 0 < log (n:ℝ) := one_pos.trans_le h₂
  rw [precision,div_pow,sq_sqrt hl.le,div_mul_cancel₀ _ hl.ne',← exp_nat_mul,← exp_nat_mul]
  have hh : (A.k+4:ℕ) * ((2:ℕ) * (log (n:ℝ)/(4*((A.k:ℝ)+4)))) = log (n:ℝ)/2 := by
    push_cast
    field_simp
    ring
  rw [hh,exp_half,exp_log (by positivity)]

namespace Timing
variable (a : Timing A n t)
include a

theorem pos : 0 < t := by linarith [a.four]

theorem base : 1 ≤ t*log n :=
  one_le_mul_of_one_le_of_one_le (by linarith [a.four]) a.log1

theorem span_le : (span A n t:ℝ) ≤ spanFactor A * (t*log n) := by
  have ht := a.pos
  have hl := one_pos.trans_le a.log1
  have hh : (batch n t:ℝ) ≤ 3*(t*log n) := by
    unfold batch
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 2*t*log n by positivity),a.base]
  unfold span spanFactor
  push_cast
  linarith only [a.base,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) A.k)]

theorem room {d : ℕ} (hd : d ≤ A.k+4) :
    t*(t*log n)^d ≤ √n := by
  have ht : 1 ≤ t := by linarith [a.four]
  rw [a.time,show t^2*log n = t*(t*log n) by ring,mul_pow t _ (A.k+4)]
  exact mul_le_mul (le_self_pow₀ ht (by omega))
    (pow_le_pow_right₀ a.base hd) (pow_nonneg (one_pos.le.trans a.base) _) (by positivity)

theorem scale_le : t ≤ √n := by simpa using a.room (d := 0) (by omega)

theorem positive : 0 < n := by
  have := a.pos.trans_le a.scale_le
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at this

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

end Timing
end Triadic
