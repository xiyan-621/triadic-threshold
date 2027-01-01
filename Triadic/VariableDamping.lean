import Triadic.Timed

/-! # Damping after division by the distance from the critical point -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

theorem ratio_estimate {x c a : ℝ} (hx : 0 ≤ x) (hc : 1/3 ≤ c ∧ c ≤ 34/100)
    (ha : 0 ≤ a ∧ a ≤ 1) (h : x ≤ 64/100) :
    |c*(2+x^2)*x*a| ≤ 3/5 ∧ |c*(2+x^2)*x*a| ≤ 2/3 * secant x := by
  have hc' : 0 ≤ c := by linarith only [hc.1]
  have ha' := ha.1
  have he : |c*(2+x^2)*x*a| ≤ (34:ℝ)/100*(2+(64/100)^2)*x*1 := by
    rw [abs_of_nonneg (by positivity)]
    gcongr <;> first | exact hc.2 | exact ha.2
  constructor <;> linarith only [he,h,secant_low hx]

theorem ratio_step {x y a z : ℝ} (hx : 0 ≤ x) (hz : 0 < z)
    (ha : |a| ≤ 3/5 ∧ |a| ≤ 2/3*secant x)
    (hd : |y-two.critical*two.F x| ≤ z/10) :
    |a * (z+|x-two.root|)/(z+|y-two.root|)| ≤ 2/3 := by
  have h : |two.critical * two.F x - two.root| ≤ z/10 + |y-two.root| := by
    have he := abs_sub_le (two.critical*two.F x) y two.root
    rw [abs_sub_comm _ y] at he
    exact he.trans (add_le_add hd le_rfl)
  rw [secant_eq,abs_mul,abs_of_pos (secant_pos hx)] at h
  rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < z+|x-two.root|),
    abs_of_pos (by positivity : 0 < z+|y-two.root|),div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha.1 hz.le,
    mul_le_mul_of_nonneg_right ha.2 (abs_nonneg (x-two.root)),h]

namespace Tower
variable (s : Tower)

def gauge (k : ℕ → ℕ) (i j : ℕ) :=
  (1/s.t i + |s.x i (k i) - two.root|) + |s.x i j - two.root|

theorem gauge_pos (k : ℕ → ℕ) (i j : ℕ) : 0 < s.gauge k i j := by
  have := s.positive i
  unfold gauge
  positivity

theorem gauge_end (k : ℕ → ℕ) (i j : ℕ) : 1 / s.t i ≤ s.gauge k i j :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)

theorem gauge_ratio (k : ℕ → ℕ) (i j : ℕ)
    (hd : |s.drift i j| ≤ 1 / s.t i / 10) : s.gauge k i j / s.gauge k i (j+1) ≤ 4 := by
  have h₁ := abs_sub_le (two.critical*two.F (s.x i j)) (s.x i (j+1)) two.root
  rw [abs_sub_comm _ (s.x i (j+1))] at h₁
  rw [div_le_iff₀ (s.gauge_pos _ _ _),gauge,gauge]
  rw [drift] at hd
  linarith only [h₁,hd,secant_bound (s.x_nn i j),abs_nonneg (s.x i (k i)-two.root),
    abs_nonneg (s.x i (j+1)-two.root),one_div_pos.mpr (s.positive i)]

def dampWeight (A : SetOf) (k : ℕ → ℕ) (i j : ℕ) :=
  s.a A i j * s.gauge k i j / s.gauge k i (j+1)

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ}

theorem Regular.precise_step (h : l.Regular J) (hj : l.Below (fun i => j i+1) J) :
    ∀ᶠ i in l.L, |s.drift i (j i)| ≤ 1 / s.t i / 10 := by
  have ht : l.H 2 s.t := (Rate.zpow_t 1).of_eq (Eventually.of_forall fun _ => by simp)
  have hh := ((h.drift hj).mul ht.soft).trim (by decide) (1/10) (by norm_num)
  filter_upwards [hh] with i hi
  rw [abs_mul,abs_of_pos (s.positive i)] at hi
  rw [div_right_comm,le_div_iff₀ (s.positive i)]
  exact hi

theorem Regular.weighted (h : l.Regular J) (A : SetOf) (k : ℕ → ℕ) :
    l.Damped J (s.dampWeight A k) := by
  intro j hj
  have hh := h.precise_step hj
  constructor
  · have hr : l.H 0 (fun i => s.gauge k i (j i) / s.gauge k i (j i+1)) := by
      apply Rate.of_const 4
      filter_upwards [hh] with i hi
      rw [abs_of_pos (div_pos (s.gauge_pos _ _ _) (s.gauge_pos _ _ _))]
      exact s.gauge_ratio _ _ _ hi
    apply (((h.read.damped A j hj).1).mulR hr).of_eq
    exact Eventually.of_forall fun _ => mul_div_assoc _ _ _
  filter_upwards [hh,l.ev s.c_range,l.dilute_range A] with i hi hc ha
  intro hx
  have ht := s.positive i
  exact ratio_step (z := 1/s.t i + |s.x i (k i)-two.root|) (y := s.x i (j i+1))
    (s.x_nn i (j i)) (by positivity) (ratio_estimate (s.x_nn _ _) hc ha hx)
    (hi.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)))

end Cut
end Triadic.Fine
