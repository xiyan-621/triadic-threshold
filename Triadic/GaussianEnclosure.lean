import Triadic.GaussianLaw
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Rigorous alternating bounds for the Gaussian integral on the positive axis

A finite induction using derivatives suffices. No infinite series or
floating-point operations enter the numerical certificate.
-/
noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace Triadic
namespace Normal

def coeff : ℕ → ℝ
  | 0 => 1
  | n+1 => -coeff n / (2*((n:ℝ)+1))

def poly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => poly n x + coeff n * x^(2*n)

def primitive : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => primitive n x + coeff n * x^(2*n+1) / (2*(n:ℝ)+1)

theorem kernel_deriv (x : ℝ) : HasDerivAt kernel (-x * kernel x) x := by
  unfold kernel
  convert (((hasDerivAt_id' x).pow 2).const_mul (-(1/2 : ℝ))).exp using 1
  ring

theorem poly_zero (n : ℕ) : poly (n+1) 0 = 1 := by
  induction n with
  | zero => simp [poly,coeff]
  | succ n ih => rw [poly,ih,zero_pow (by omega),mul_zero,add_zero]

theorem primitive_zero (n : ℕ) : primitive n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [primitive,ih,zero_pow (by omega),mul_zero,zero_div,add_zero]

theorem poly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (poly (n+1)) (-x * poly n x) x := by
  induction n with
  | zero => simpa [poly,coeff] using (hasDerivAt_const x (1:ℝ))
  | succ n ih =>
    have h := ih.add (((hasDerivAt_id' x).pow (2*(n+1))).const_mul (coeff (n+1)))
    rw [show poly (n+1+1) = fun z => poly (n+1) z + coeff (n+1)*z^(2*(n+1)) by
      funext z;rw [poly]]
    apply h.congr_deriv
    rw [poly,coeff,show 2*(n+1)-1 = 2*n+1 by omega,pow_succ]
    push_cast
    field_simp
    ring

theorem primitive_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (primitive n) (poly n x) x := by
  induction n with
  | zero => exact hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    have h := ih.add ((((hasDerivAt_id' x).pow (2*n+1)).const_mul (coeff n)).div_const
      (2*(n:ℝ)+1))
    rw [show primitive (n+1) = fun z => primitive n z +
      coeff n*z^(2*n+1)/(2*(n:ℝ)+1) by funext z;rw [primitive]]
    apply h.congr_deriv
    rw [poly,Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

theorem nonneg_right {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (h₀ : 0 ≤ f 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  rcases hx.eq_or_lt with rfl|hx
  · exact h₀
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope _ _ hx
    (continuous_iff_continuousAt.mpr (fun a => (h a).continuousAt)).continuousOn
    (fun a _ => h a)
  rw [eq_div_iff (sub_pos.mpr hx).ne'] at he
  linarith only [h₀,he,mul_nonneg (hg u hu.1.le) (sub_nonneg.mpr hx.le)]

theorem kernel_bounds (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^n * (kernel x - poly n x) := by
  induction n generalizing x with
  | zero => simp only [pow_zero,one_mul,poly,sub_zero,kernel]; exact (exp_pos _).le
  | succ n ih =>
    refine nonneg_right (fun u => ((kernel_deriv u).sub (poly_deriv n u)).const_mul
      ((-1:ℝ)^(n+1))) ?_ ?_ x hx
    · simp [poly_zero,kernel]
    intro y hy
    convert mul_nonneg hy (ih y hy) using 1
    rw [pow_succ];ring

theorem integral_bounds (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^n * ((∫ z in (0:ℝ)..x, kernel z) - primitive n x) := by
  have hd (y : ℝ) := intervalIntegral.integral_hasDerivAt_right
    (kernel_cont.intervalIntegrable (0:ℝ) y)
    kernel_cont.stronglyMeasurable.stronglyMeasurableAtFilter kernel_cont.continuousAt
  exact nonneg_right (fun y => ((hd y).sub (primitive_deriv n y)).const_mul ((-1:ℝ)^n))
    (by simp [primitive_zero]) (kernel_bounds n) x hx

end Normal
end Triadic
