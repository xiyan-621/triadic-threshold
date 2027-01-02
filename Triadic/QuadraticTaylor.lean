import Triadic.GaussianLaw
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A second-order expansion along a segment, in either direction -/
noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace Triadic
namespace Normal

theorem quad_step {f g k : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (k x) x)
    (x h : ℝ) :
    ∃ y : ℝ, |y-x| ≤ |h| ∧ f (x+h) = f x + g x * h + k y * h^2 / 2 := by
  let r := fun u : ℝ => f (x+u*h) - f x - g x * (u*h)
  let v := fun u : ℝ => g (x+u*h)
  have ht (u : ℝ) : HasDerivAt (fun a => x+a*h) h u := by
    simpa only [one_mul] using (((hasDerivAt_id' u).mul_const h).const_add x)
  have hr (u : ℝ) : HasDerivAt r ((v u - g x)*h) u := by
    have ha := (((hf (x+u*h)).comp u (ht u)).sub_const (f x)).sub
      (((hasDerivAt_id' u).mul_const h).const_mul (g x))
    simpa only [r,v,Function.comp_def,sub_mul,one_mul] using ha
  have hv (u : ℝ) : HasDerivAt v (k (x+u*h)*h) u :=
    (hg (x+u*h)).comp u (ht u)
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope r (fun a => (v a - g x)*h)
    zero_lt_one (continuous_iff_continuousAt.mpr (fun a => (hr a).continuousAt)).continuousOn
    (fun a _ => hr a) (fun a => a^2) (fun a => 2*a) (by fun_prop)
    (fun a _ => by simpa using (hasDerivAt_id' a).pow 2)
  obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_slope v (fun a => k (x+a*h)*h) hc.1
    (continuous_iff_continuousAt.mpr (fun a => (hv a).continuousAt)).continuousOn
    (fun a _ => hv a)
  refine ⟨x+u*h,?_,?_⟩
  · rw [add_sub_cancel_left,abs_mul,abs_of_pos hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hu.2.trans hc.2).le
  simp only [r,v,one_mul,zero_mul,add_zero,sub_zero,sub_self,mul_zero,zero_pow,
    one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at he he'
  have he'' := (eq_div_iff hc.1.ne').mp he'
  apply mul_left_cancel₀ hc.1.ne'
  linear_combination - he/2 - h*he''/2

end Normal
end Triadic
