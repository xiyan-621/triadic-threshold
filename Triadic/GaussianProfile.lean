import Triadic.HeatContradiction

/-! # The full limiting probability profile and its inverse -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine
open Names

def sigma := 2 * √variance / two.F two.root

theorem sigma_pos : 0 < sigma := by
  have := variance_pos
  have := two.F_pos two.root_pos.le
  unfold sigma
  positivity

theorem sigma_eq : sigma = √(2*two.root) / two.F two.root := by
  rw [sigma,variance,show 2*two.root = 2^2*(two.root/2) by ring,
    sqrt_mul (sq_nonneg (2:ℝ)),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem offset_eq (y : ℝ) :
    offset false y / √variance = y/sigma ∧ offset true y / √variance = -(y/sigma) := by
  have h := sqrt_pos.mpr variance_pos
  have hf := two.F_pos two.root_pos.le
  simp only [offset,orientSign,Bool.false_eq_true,if_false,if_true,sigma]
  constructor <;> field_simp

theorem profile (y : ℝ) :
    Tendsto (fun m => chanceAt (param correction y (unit m)) m) atTop
      (𝓝 (Normal.cdf (y/sigma))) := by
  obtain ⟨K,hK,hs⟩ := sparse_event
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    have hu : Normal.cdf (offset true y / √variance) < 1-c := by
      rw [(offset_eq y).2,Normal.cdf_neg]
      exact sub_lt_sub_left hc' 1
    have hg := (tendsto_add_atTop_nat 3).eventually
      (small_gapError (by norm_num : (0:ℝ) < 1/64) (sub_pos.mpr hc))
    filter_upwards [heat_limit_upper true y hK hu,hs,hg,param_safe correction y]
      with m hm hd he hp
    have h := hd _ hp.1.le hp.2.1.le hp.2.2
    linarith only [hm,h,he]
  intro b hb
  rw [← (offset_eq y).1] at hb
  filter_upwards [heat_limit_upper false y hK hb] with m hm
  rwa [lower_event] at hm

theorem inv_profile {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (error correction u) atTop (𝓝 (sigma * Normal.quantile u)) := by
  apply tendsto_order.mpr
  have hσ := sigma_pos
  constructor
  · intro b hb
    have hl : Normal.cdf (b/sigma) < u :=
      (Normal.cdf_strict ((div_lt_iff₀ hσ).mpr (by rwa [mul_comm]))).trans_eq (Normal.level hu hu')
    filter_upwards [(tendsto_order.mp (profile b)).2 u hl,param_safe correction b,
      eventually_ge_atTop (1:ℕ)] with m hm hp h₁
    obtain ⟨hr,he⟩ := rate_quantile hu hu' h₁
    have h : param correction b (unit m) < rate u m := by
      by_contra! hx
      exact not_le_of_gt hm (he.ge.trans (probability_mono _ _ hr.1 hx hp.2.1.le))
    have ht := unit_pos m
    rw [error,mul_comm,← div_lt_iff₀ (pow_pos ht 5)]
    rw [param] at h
    linarith only [h]
  intro b hb
  have hl : u < Normal.cdf (b/sigma) :=
    (Normal.level hu hu').symm.trans_lt
      (Normal.cdf_strict ((lt_div_iff₀ hσ).mpr (by rwa [mul_comm])))
  filter_upwards [(tendsto_order.mp (profile b)).1 u hl,param_safe correction b,
    eventually_ge_atTop (1:ℕ)] with m hm hp h₁
  obtain ⟨hr,he⟩ := rate_quantile hu hu' h₁
  have h : rate u m < param correction b (unit m) := by
    by_contra! hx
    exact not_le_of_gt hm ((probability_mono _ _ hp.1.le hx hr.2).trans he.le)
  have ht := unit_pos m
  rw [error,mul_comm,← lt_div_iff₀ (pow_pos ht 5)]
  rw [param] at h
  linarith only [h]

end Triadic.Fine
