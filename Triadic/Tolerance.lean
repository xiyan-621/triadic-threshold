import Triadic.SupportProbe

noncomputable section
open Finset Real Filter Topology
namespace Triadic.Names

/-- Scale t is the fourth root of the ordinary vertex count. -/
def tol (t : ℝ) (k : ℕ) := exp (log t / (2:ℝ)^k)
def ceiling (t : ℝ) := (log t)^8
def lowerEnd (t : ℝ) := ceiling t / t^2
def horizon (N : ℕ) := N^2
def pairRent (t : ℝ) := 12*log t

theorem tol_pos (t : ℝ) (k : ℕ) : 0 < tol t k := exp_pos _

theorem tol_power {t : ℝ} (ht : 0 < t) (k : ℕ) : tol t k ^ (2^k) = t := by
  rw [tol,← exp_nat_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity),exp_log ht]

theorem tol_one {t : ℝ} (ht : 1 ≤ t) (k : ℕ) : 1 ≤ tol t k := by
  rw [tol,one_le_exp_iff]
  exact div_nonneg (log_nonneg ht) (by positivity)

theorem tol_le {t : ℝ} (ht : 1 ≤ t) (k : ℕ) : tol t k ≤ t :=
  (le_self_pow₀ (tol_one ht k) (show (2:ℕ)^k ≠ 0 by positivity)).trans
    (tol_power (one_pos.trans_le ht) k).le

theorem tol_grows (k : ℕ) : Tendsto (fun t => tol t k) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_log_atTop.atTop_div_const (by positivity : 0 < (2:ℝ)^k))

theorem log_power_le {c : ℝ} (_hc : 0 ≤ c) (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, c * log t ^ m ≤ t := by
  have hl := Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero
  simp only [one_mul,add_zero] at hl
  filter_upwards [(hl.const_mul c).eventually (gt_mem_nhds
    (show c * (0:ℝ) < 1 by simp)),eventually_gt_atTop (0:ℝ)] with t h ht
  change c * (log t ^ m / t) < 1 at h
  rw [← mul_div_assoc,div_lt_one ht] at h
  exact h.le

theorem log_power_tol {c : ℝ} (hc : 0 ≤ c) (m k : ℕ) :
    ∀ᶠ t : ℝ in atTop, c * log t ^ m ≤ tol t k := by
  filter_upwards [log_power_le (pow_nonneg hc (2^k)) (m*2^k),
    eventually_gt_atTop (0:ℝ)] with t h ht
  by_contra! hb
  have hw := pow_lt_pow_left₀ hb (tol_pos t k).le (by positivity : (2:ℕ)^k ≠ 0)
  rw [tol_power ht,mul_pow,← pow_mul] at hw
  exact not_lt_of_ge h hw

theorem end_eventually : ∀ᶠ t : ℝ in atTop,
    1 ≤ t ∧ 1 ≤ ceiling t ∧ 0 < lowerEnd t ∧ lowerEnd t ≤ 1 := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℝ),log_power_le (by norm_num : (0:ℝ) ≤ 1) 8] with t h ht h'
  have ht0 := one_pos.trans_le ht
  have hh : 1 ≤ ceiling t := one_le_pow₀ h
  have hc := one_pos.trans_le hh
  refine ⟨ht,hh,div_pos hc (by positivity),(div_le_one (by positivity : 0 < t^2)).mpr ?_⟩
  rw [one_mul] at h'
  exact h'.trans (le_self_pow₀ ht (by decide : (2:ℕ) ≠ 0))

theorem rent_eq {t : ℝ} (ht : 0 < t) : exp (pairRent t) = t^12 := by
  rw [pairRent,show (12:ℝ) = ((12:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log ht]

end Triadic.Names
