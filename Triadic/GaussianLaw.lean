import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Standard Gaussian law and its inverse at interior levels

We work directly with the integral, so the normalization, the derivative
and the interpretation of the inverse are all part of the statement.
-/
noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace Triadic
namespace Normal

open MeasureTheory

def kernel (x : ℝ) := exp (-(1/2) * x ^ 2)
def density (x : ℝ) := kernel x / √(2*π)
def cdf (x : ℝ) := 1/2 + (∫ z in (0:ℝ)..x, kernel z) / √(2*π)

theorem kernel_cont : Continuous kernel := by unfold kernel;fun_prop
theorem density_cont : Continuous density := kernel_cont.div_const _
theorem density_pos (x : ℝ) : 0 < density x := by
  unfold density kernel
  positivity

theorem density_deriv (x : ℝ) : HasDerivAt density (-x * density x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).const_mul (-(1/2 : ℝ))).exp).div_const (√(2*π))
  unfold density kernel
  convert h using 1
  ring

theorem cdf_deriv (x : ℝ) : HasDerivAt cdf (density x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (kernel_cont.intervalIntegrable (0:ℝ) x)
    kernel_cont.stronglyMeasurable.stronglyMeasurableAtFilter kernel_cont.continuousAt
  exact (h.div_const _).const_add _

theorem cdf_cont : Continuous cdf := continuous_iff_continuousAt.mpr
  fun x => (cdf_deriv x).continuousAt

theorem cdf_strict : StrictMono cdf := strictMono_of_deriv_pos fun x =>
  (cdf_deriv x).deriv.symm ▸ density_pos x

@[simp] theorem cdf_zero : cdf 0 = 1/2 := by simp [cdf]

theorem cdf_neg (x : ℝ) : cdf (-x) = 1 - cdf x := by
  have he : (fun z => kernel (-z)) = kernel := by funext z; simp [kernel]
  have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := x) kernel
  rw [he,neg_zero,intervalIntegral.integral_symm 0 (-x)] at h
  unfold cdf
  rw [← neg_eq_iff_eq_neg.mpr h]
  ring

theorem cdf_top : Tendsto cdf atTop (𝓝 1) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  rw [integral_gaussian_Ioi,show π / (1/2) = 2*π by ring] at h
  have ht := (h.div_const (√(2*π))).const_add (1/2)
  rw [show 1/2 + √(2*π)/2 / √(2*π) = 1 by
    have : 0 < √(2*π) := by positivity
    field_simp;ring] at ht
  exact ht

theorem cdf_lt (x : ℝ) : cdf x < 1 := by
  apply (cdf_strict (lt_add_one x)).trans_le
  exact le_of_tendsto_of_tendsto tendsto_const_nhds cdf_top
    ((eventually_ge_atTop _).mono fun _ h => cdf_strict.monotone h)

theorem cdf_pos (x : ℝ) : 0 < cdf x := by linarith only [cdf_lt (-x),cdf_neg x]

theorem exists_level {u : ℝ} (hu : 0 < u) (hu' : u < 1) : ∃ z, cdf z = u := by
  obtain ⟨x,hx⟩ := ((tendsto_order.mp cdf_top).1 (1-u) (by linarith)).exists
  obtain ⟨y,hy⟩ := ((tendsto_order.mp cdf_top).1 u hu').exists
  exact intermediate_value_univ (-x) y cdf_cont ⟨by rw [cdf_neg];linarith,hy.le⟩

def quantile : ℝ → ℝ := Function.invFun cdf

theorem level {u : ℝ} (hu : 0 < u) (hu' : u < 1) : cdf (quantile u) = u :=
  Function.invFun_eq (exists_level hu hu')

theorem quantile_neg {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    quantile (1-u) = -quantile u := by
  apply cdf_strict.injective
  rw [cdf_neg,level hu hu',level (by linarith : 0 < 1-u) (by linarith)]

theorem quantile_lt {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    quantile u < quantile v := by
  rw [← cdf_strict.lt_iff_lt,level hu (huv.trans hv),level (hu.trans huv) hv]
  exact huv

end Normal
end Triadic
