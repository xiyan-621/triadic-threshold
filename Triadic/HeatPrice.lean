import Triadic.QuadraticTaylor
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A smooth upper test for the sign of the scalar innovation

The argument r is remaining variance. The added quadratic both enforces
a strict heat inequality and lets us cap the price outside a compact set.
-/
noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace Triadic
namespace Normal

def price (a r x : ℝ) := cdf (x / √r) + a * (x^2 + 2*r + 1)
def slopeX (a r x : ℝ) := density (x / √r) / √r + a * (2*x)
def curvature (a r x : ℝ) := -(x / √r) * density (x / √r) / √r / √r / 2 + a

theorem price_pos {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (x : ℝ) :
    0 < price a r x := by
  unfold price
  exact add_pos (cdf_pos _) (by positivity)

theorem price_x (a r x : ℝ) : HasDerivAt (price a r) (slopeX a r x) x := by
  have h := ((cdf_deriv (x/√r)).comp x ((hasDerivAt_id' x).div_const (√r))).add
    (((((hasDerivAt_id' x).pow 2).add_const (2*r)).add_const 1).const_mul a)
  unfold price slopeX
  convert h using 1
  ring

theorem slope_x (a r x : ℝ) : HasDerivAt (slopeX a r) (2*curvature a r x) x := by
  have h := (((density_deriv (x/√r)).comp x ((hasDerivAt_id' x).div_const (√r))).div_const
    (√r)).add (((hasDerivAt_id' x).const_mul 2).const_mul a)
  unfold slopeX curvature
  convert h using 1
  ring

theorem price_r (a x : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u => price a u x) (curvature a r x + a) r := by
  have h := ((cdf_deriv (x/√r)).comp r ((hasDerivAt_const r x).div
    (Real.hasDerivAt_sqrt hr.ne') (sqrt_pos.mpr hr).ne')).add
    (((((hasDerivAt_id' r).const_mul 2).const_add (x^2)).add_const 1).const_mul a)
  unfold price curvature
  convert h using 1
  ring

theorem step_x (a r x h : ℝ) :
    ∃ y, |y-x| ≤ |h| ∧
    price a r (x+h) = price a r x + slopeX a r x * h + curvature a r y * h^2 := by
  obtain ⟨y,hy,he⟩ := quad_step (price_x a r) (slope_x a r) x h
  exact ⟨y,hy,by rw [he];ring⟩

theorem step_r (a x : ℝ) {r h : ℝ} (hh : 0 < h) (hr : h < r) :
    ∃ s, |s-r| ≤ h ∧ price a (r-h) x = price a r x - (curvature a s x + a) * h := by
  have hc : ContinuousOn (fun u => price a u x) (Icc (r-h) r) :=
    fun u hu => (price_r a x (lt_of_lt_of_le (by linarith : 0 < r-h) hu.1)).continuousAt.continuousWithinAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ (fun u => curvature a u x + a)
    (by linarith : r-h < r) hc (fun u hu => price_r a x (by linarith [hu.1]))
  rw [show r-(r-h) = h by ring,eq_div_iff hh.ne'] at he
  exact ⟨s,abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩,by linarith⟩

theorem curvature_limit {ι : Type} {l : Filter ι} {r x : ℝ} {s y : ι → ℝ}
    (a : ℝ) (hr : 0 < r) (hs : Tendsto s l (𝓝 r)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => curvature a (s i) (y i)) l (𝓝 (curvature a r x)) := by
  have h := hy.div hs.sqrt (sqrt_pos.mpr hr).ne'
  exact (((((h.neg.mul (density_cont.continuousAt.tendsto.comp h)).div hs.sqrt
    (sqrt_pos.mpr hr).ne').div hs.sqrt (sqrt_pos.mpr hr).ne').div_const 2).add_const a)

end Normal
end Triadic
