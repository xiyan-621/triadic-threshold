import Triadic.HeatUniform

/-! # Comparing one Bernoulli question with one heat step -/
noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace Triadic
namespace Normal

def missShift (p w h : ℝ) := -(p/(1-p))*(w*h)

theorem step_algebra {p a A L D₀ D₁ D₂ w h : ℝ}
    (hp : 0 ≤ p) (hp' : p < 1) (hb : w^2 * (p/(1-p)*D₀+D₁) ≤ D₂+a) :
    (1-p)*(A+L*missShift p w h + D₀*missShift p w h ^ 2) +
    p*(A+L*(w*h)+D₁*(w*h)^2-(D₂+a)*h^2) ≤ A := by
  have hd := sub_pos.mpr hp'
  rw [← sub_nonpos]
  refine le_trans (le_of_eq ?_)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (sq_nonneg h)) (sub_nonpos.mpr hb))
  unfold missShift
  field_simp
  ring

theorem price_fair {a d R B ε r x p w h : ℝ} (ht : Accurate a d R B ε)
    (hr : d ≤ r) (hr' : r ≤ R) (hx : |x| ≤ B) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hw : 1 ≤ w) (hw' : w ≤ 2) (h₁ : p ≤ ε) (h₂ : w-1 ≤ ε)
    (h₃ : 2*|h| ≤ ε) (h₄ : h^2 ≤ ε) (hh : h ≠ 0) (hs : h^2 < r) :
    (1-p)*price a r (x+missShift p w h) + p*price a (r-h^2) (x+w*h) ≤ price a r x := by
  obtain ⟨y,hy,hy'⟩ := step_x a r x (missShift p w h)
  obtain ⟨u,hu,hu'⟩ := step_x a r x (w*h)
  obtain ⟨s,hₛ,he⟩ := step_r a (x+w*h) (sq_pos_of_ne_zero hh) hs
  have hw₀ := zero_le_one.trans hw
  have hm : |w*h| ≤ ε := by
    rw [abs_mul,abs_of_nonneg hw₀]
    exact (mul_le_mul_of_nonneg_right hw' (abs_nonneg h)).trans h₃
  have hd : |missShift p w h| ≤ ε := by
    have hp₀ : 0 < 1-p := by linarith
    rw [missShift,abs_mul,abs_neg,abs_of_nonneg (div_nonneg hp hp₀.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (div_le_one_of_le₀ (by linarith) hp₀.le)).trans hm
  rw [he,hy',hu']
  apply step_algebra hp (by linarith)
  exact ht r x p w y u (x+w*h) s hr hr' hx (by rwa [sub_zero,abs_of_nonneg hp])
    (by rwa [abs_of_nonneg (sub_nonneg.mpr hw)]) (hy.trans hd) (hu.trans hm)
    (by rwa [add_sub_cancel_left]) (hₛ.trans h₄)

theorem clip_fair {a d R ε r x p w h : ℝ} (ha : 0 < a) (hr₀ : 0 ≤ r)
    (ht : Accurate a d R (√(1/a)) ε) (hr : d ≤ r) (hr' : r ≤ R)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hw : 1 ≤ w) (hw' : w ≤ 2)
    (h₁ : p ≤ ε) (h₂ : w-1 ≤ ε) (h₃ : 2*|h| ≤ ε) (h₄ : h^2 ≤ ε)
    (hh : h ≠ 0) (hs : h^2 < r) :
    (1-p)*min 1 (price a r (x+missShift p w h)) +
    p*min 1 (price a (r-h^2) (x+w*h)) ≤ min 1 (price a r x) := by
  have hm : 0 ≤ 1-p := by linarith
  have hb : (1-p)*min 1 (price a r (x+missShift p w h)) +
      p*min 1 (price a (r-h^2) (x+w*h)) ≤ 1 := by
    exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hm)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hp)).trans (by linarith)
  refine le_min hb ?_
  by_cases hx : |x| ≤ √(1/a)
  · exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hm)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)).trans
      (price_fair ht hr hr' hx hp hp' hw hw' h₁ h₂ h₃ h₄ hh hs)
  refine hb.trans ?_
  rw [le_sqrt (abs_nonneg _) (by positivity),sq_abs,le_div_iff₀ ha] at hx
  unfold price
  nlinarith only [hx,cdf_pos (x/√r),mul_nonneg ha.le hr₀,ha]

end Normal
end Triadic
