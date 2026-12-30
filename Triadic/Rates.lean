import Triadic.UpperRate

noncomputable section
open Real Filter Topology
open scoped Classical
namespace Triadic
variable {k n : ℕ} {u v : ℝ}

def lowerRadius (k n : ℕ) :=
  √(log n)/(n:ℝ)^(1/(4*((k:ℝ)+4)))

def upperRadius (k n : ℕ) :=
  log n/(n:ℝ)^(1/(2*((k:ℝ)+1)))

theorem lower_eq (A : Palette) (hn : 0 < n) :
    lowerRadius A.k n = 1/precision A n := by
  rw [lowerRadius,precision,rpow_def_of_pos (by positivity),← div_eq_mul_one_div,one_div_div]

theorem upper_eq (A : Palette) (hn : 0 < n) :
    upperRadius A.k n = log n/upperScale A n := by
  rw [upperRadius,upperScale,rpow_def_of_pos (by positivity),← div_eq_mul_one_div]

theorem lower_vanishes (A : Palette) :
    Tendsto (lowerRadius A.k) atTop (𝓝 0) := by
  exact ((precision_grows A).const_div_atTop 1).congr'
    ((eventually_gt_atTop (0:ℕ)).mono fun n hn => (lower_eq A hn).symm)

theorem radius_order (A : Palette) :
    ∀ᶠ n : ℕ in atTop, upperRadius A.k n ≤ lowerRadius A.k n := by
  filter_upwards [eventual_timing A] with n a
  let x := log n/(4*((A.k:ℝ)+4))
  have hl := one_pos.trans_le a.log1
  have ht : √(log n) ≤ exp x := by
    have hh : 1 ≤ precision A n := by linarith [a.four]
    exact (one_le_div (sqrt_pos.mpr hl)).mp hh
  have hh : x+x ≤ log n/(2*((A.k:ℝ)+1)) := by
    unfold x
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hu : exp x*exp x ≤ upperScale A n := by rw [← exp_add];exact exp_le_exp.mpr hh
  rw [upper_eq A a.positive,lowerRadius,rpow_def_of_pos (by have := a.positive;positivity),
    ← div_eq_mul_one_div]
  change log n/upperScale A n ≤ √(log n)/exp x
  rw [div_le_div_iff₀ (by unfold upperScale;positivity) (exp_pos _)]
  calc
    _ = √(log n)*(√(log n)*exp x) := by rw [← mul_assoc,← sq,sq_sqrt hl.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans hu)
      (sqrt_nonneg _)

/-- Two different one-sided rates, for every fixed interior quantile. -/
theorem location_rates (A : Palette) (hk : 2 ≤ A.k) (hu : 0 < u) (hu' : u < 1) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop,
      A.profile.critical - A.profile.critical*(penalty A+1)*lowerRadius A.k n ≤
        √n*quantile A u n ∧ √n*quantile A u n ≤ A.profile.critical + J*upperRadius A.k n := by
  obtain ⟨J,hJ,h⟩ := location_upper A hk hu hu'
  refine ⟨J,hJ,?_⟩
  filter_upwards [h,location_lower A hu hu',eventually_gt_atTop (0:ℕ)] with n hh hl hn
  rw [lower_eq A hn,upper_eq A hn,← div_eq_mul_one_div,← mul_div_assoc]
  exact ⟨hl,hh⟩

theorem book_location (hk : 2 ≤ k) (hu : 0 < u) (hu' : u < 1) :
    let A := full k (by omega)
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop,
      A.profile.critical - A.profile.critical*(penalty A+1)*lowerRadius k n ≤
        √n*bookQuantile k u n ∧ √n*bookQuantile k u n ≤
          A.profile.critical + J*upperRadius k n := by
  simp only [bookQuantile,book_probability_eq _ (show 1 ≤ k by omega)]
  exact location_rates (full k (by omega)) hk hu hu'

/-- Two-sided bounds on the width in the p-coordinate. -/
theorem window_rates (A : Palette) (hk : 2 ≤ A.k) (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ w J : ℝ, 0 < w ∧ 0 < J ∧ ∀ᶠ n : ℕ in atTop,
      w < (n:ℝ)*√(√n)*(quantile A v n-quantile A u n) ∧
      √n*(quantile A v n-quantile A u n) ≤ J*lowerRadius A.k n := by
  obtain ⟨w,hw,hl⟩ := (critical_window A hk hu huv hv).1
  obtain ⟨J,hJ,hh⟩ := location_rates A hk (hu.trans huv) hv
  obtain ⟨_,_,h'⟩ := location_rates A hk hu (huv.trans hv)
  have hc := A.profile.critical_pos
  have hp := penalty_pos A
  refine ⟨w,J+A.profile.critical*(penalty A+1),hw,by positivity,?_⟩
  filter_upwards [hl,hh,h',radius_order A] with n h₀ h₁ h₂ h₃
  exact ⟨h₀,by linarith only [h₁.2,h₂.1,mul_le_mul_of_nonneg_left h₃ hJ.le]⟩

theorem book_window_rates (hk : 2 ≤ k) (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ w J : ℝ, 0 < w ∧ 0 < J ∧ ∀ᶠ n : ℕ in atTop,
      w < (n:ℝ)*√(√n)*(bookQuantile k v n-bookQuantile k u n) ∧
      √n*(bookQuantile k v n-bookQuantile k u n) ≤ J*lowerRadius k n := by
  simp only [bookQuantile,book_probability_eq _ (show 1 ≤ k by omega)]
  exact window_rates (full k (by omega)) hk hu huv hv

end Triadic
