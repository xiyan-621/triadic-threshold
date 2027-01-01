import Triadic.TestPath
import Triadic.Deciles

/-!
# The exact-window scale

In this namespace n is the ordinary vertex count minus one. This convention
makes Fin (n+1) nonempty, and the original total vertex count is n+3.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine

abbrev Vert (n : ℕ) := Fin (n+1)
def unit (n : ℕ) := √(√((n+1:ℕ):ℝ))
def rate (u : ℝ) (n : ℕ) := quantile r4 u (n+3)
def chanceAt (p : ℝ) (n : ℕ) := probability (Vert n) r4 p
def centre (μ t : ℝ) := (two.critical - μ/t^2)/t^2
def param (μ j t : ℝ) := centre μ t + j/t^5
def scaled (μ j t : ℝ) := two.critical - μ/t^2 + j/t^3
def error (μ u : ℝ) (n : ℕ) := (unit n)^5*(rate u n - centre μ (unit n))

theorem unit_grows : Tendsto unit atTop atTop :=
  sqrt_to_top.comp (sqrt_to_top.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))

theorem unit_pos (n : ℕ) : 0 < unit n := by unfold unit;positivity
theorem unit_four (n : ℕ) : ((n+1:ℕ):ℝ) = unit n ^ 4 := by
  rw [unit,show 4 = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]

theorem unit_card (n : ℕ) : (Fintype.card (Vert n):ℝ) = unit n ^ 4 := by
  rw [Fintype.card_fin,unit_four]

theorem unit_one (n : ℕ) : 1 ≤ unit n := by
  unfold unit
  rw [one_le_sqrt,one_le_sqrt]
  exact_mod_cast Nat.succ_pos n

theorem unit_total (n : ℕ) :
    unit n ^ 2 ≤ √((n+3:ℕ):ℝ) ∧ √((n+3:ℕ):ℝ) ≤ 2*unit n ^ 2 := by
  have hh := unit_pos n
  constructor
  · rw [le_sqrt (by positivity) (by positivity),← pow_mul,← unit_four]
    exact_mod_cast (show n+1 ≤ n+3 by omega)
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,← pow_mul,← unit_four]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem scaled_eq (μ j : ℝ) {t : ℝ} (ht : 0 < t) :
    param μ j t * t^2 = scaled μ j t := by
  unfold param centre scaled
  field_simp
  ring

theorem scaled_near {μ j t : ℝ} (ht : 0 < t) (hj : |j| ≤ t) :
    |scaled μ j t - two.critical| ≤ (|μ|+1)/t^2 := by
  rw [scaled,show two.critical-μ/t^2+j/t^3-two.critical = -(μ/t^2)+j/t^3 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_div,abs_pow,abs_pow,abs_of_pos ht,add_div]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg t)]

theorem param_safe (μ j : ℝ) :
    ∀ᶠ n in atTop, 0 < param μ j (unit n) ∧ param μ j (unit n) < 1 ∧
      16*(1/64) ≤ param μ j (unit n) * √((n+3:ℕ):ℝ) := by
  have hu := unit_grows
  have ht := (hu.eventually (eventually_gt_atTop (max 1 (|j|))))
  have hg := (hu.eventually (eventually_ge_atTop (20*(|μ|+1))))
  filter_upwards [ht,hg] with n hn hh
  have h1 := (max_lt_iff.mp hn).1
  have h2 := (max_lt_iff.mp hn).2
  have hp := unit_pos n
  have hm := scaled_near (μ := μ) hp h2.le
  have he : (|μ|+1)/(unit n)^2 ≤ 1/20 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [← scaled_eq μ j hp] at hm
  have h := abs_le.mp (hm.trans he)
  have hb : 16*(1/64) ≤ param μ j (unit n)*unit n^2 := by linarith only [h.1,two_bounds.1]
  have hh' : 0 < param μ j (unit n) :=
    pos_of_mul_pos_left ((by norm_num : (0:ℝ)<16*(1/64)).trans_le hb) (sq_nonneg _)
  refine ⟨hh',?_,hb.trans (mul_le_mul_of_nonneg_left (unit_total n).1 hh'.le)⟩
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (unit n))
  nlinarith only [h.2,two_bounds.2,h1]

theorem rate_quantile {u : ℝ} (hu : 0 < u) (hu' : u < 1) {n : ℕ} (hn : 1 ≤ n) :
    rate u n ∈ Set.Icc (0:ℝ) 1 ∧ chanceAt (rate u n) n = u := by
  have hh := quantile_solution r4 (show r4.k+2 ≤ n+3 by change 2+2 ≤ n+3;omega)
    ⟨hu.le,hu'.le⟩
  exact ⟨hh.1,hh.2.1⟩

end Triadic.Fine
