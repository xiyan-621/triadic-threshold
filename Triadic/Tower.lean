import Triadic.Scenarios

/-! # Scales and finite underlying sets for a putative counterexample sequence -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine
open Names

structure Tower where
  side : Bool
  μ : ℝ
  α : ℝ
  K : ℝ
  pos : 0 < α
  big : 10 < K
  data : ∀ k, Scenario side μ K α k

namespace Tower
variable (s : Tower)

abbrev V (i : ℕ) := Vert (s.data i).n
def t (i : ℕ) := unit (s.data i).n
def u (i : ℕ) := tol (s.t i) i
def p (i : ℕ) := param s.μ (deviation s.side i) (s.t i)
def c (i : ℕ) := s.p i * s.t i ^ 2
def M (i : ℕ) := (s.data i).b.M
def H (i : ℕ) := (s.data i).b.H
def T (i : ℕ) := horizon (Fintype.card (s.V i))
def G (i j : ℕ) := (s.data i).run.G j
def Z (i j : ℕ) (e : Edge (s.V i)) := s.t i ^ 2 * (s.data i).run.Z j e
def A (i j : ℕ) (e : Edge (s.V i)) := flag (e ∈ s.G i j)
def B (i j : ℕ) (e : Edge (s.V i)) := s.t i ^ 2 * s.A i j e
def x (i j : ℕ) := 2*(s.G i j).card/(s.t i)^6
def inside (i j : ℕ) := (s.data i).run.inside j
def safe (i j : ℕ) := j ≤ s.T i ∧ s.inside i j ∧ (s.G i j).card ≤ s.M i

theorem card (i : ℕ) : (Fintype.card (s.V i):ℝ) = s.t i ^ 4 := unit_card _
theorem one (i : ℕ) : 1 ≤ s.t i := unit_one _
theorem positive (i : ℕ) : 0 < s.t i := unit_pos _
theorem log_le (i : ℕ) : log (s.t i) ≤ s.u i := (s.data i).slow
theorem hundred (i : ℕ) : 100 ≤ log (s.t i) := (s.data i).log
theorem u_one (i : ℕ) : 1 ≤ s.u i := tol_one (s.one i) _
theorem u_pos (i : ℕ) : 0 < s.u i := tol_pos _ _
theorem u_large (i : ℕ) : (i:ℝ) ≤ s.u i := (s.data i).large
theorem u_le (i : ℕ) : s.u i ≤ s.t i := tol_le (s.one i) i
theorem u_power (i : ℕ) : s.u i ^ (2^i) = s.t i := tol_power (s.positive i) i
theorem u_grows : Tendsto s.u atTop atTop :=
  tendsto_atTop_mono s.u_large (tendsto_natCast_atTop_atTop (R := ℝ))
theorem grows : Tendsto s.t atTop atTop := tendsto_atTop_mono s.u_le s.u_grows

theorem negligible (m : ℕ) : ∀ᶠ i in atTop, s.u i ^ m ≤ s.t i := by
  filter_upwards [eventually_ge_atTop m] with i hi
  exact (pow_le_pow_right₀ (s.u_one i) (hi.trans (Nat.lt_two_pow_self.le))).trans
    (s.u_power i).le

theorem c_relation (i : ℕ) : s.c i = scaled s.μ (deviation s.side i) (s.t i) :=
  scaled_eq _ _ (s.positive i)

theorem c_near (i : ℕ) :
    |s.c i - two.critical| ≤ (|s.μ|+1)/(s.t i)^2 := by
  rw [s.c_relation]
  apply scaled_near (s.positive i)
  rw [abs_deviation,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (s.u_large i).trans (s.u_le i)

theorem c_limit : Tendsto s.c atTop (𝓝 two.critical) := by
  have ht := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp s.grows).const_div_atTop (|s.μ|+1)
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
    (fun _ => dist_nonneg) (fun i => by rw [Real.dist_eq];exact s.c_near i) ht)

theorem c_range : ∀ᶠ i in atTop, 1/3 ≤ s.c i ∧ s.c i ≤ 34/100 := by
  exact s.c_limit.eventually (Icc_mem_nhds (by linarith only [two_bounds.1])
    (by linarith only [two_bounds.2]))

theorem p_nonneg (i : ℕ) : 0 ≤ s.p i := (s.data i).run.hp
theorem p_lt (i : ℕ) : s.p i < 1 := (s.data i).run.hp'
theorem K_pos : 0 < s.K := lt_trans (by norm_num) s.big
theorem reserve_pos : 0 < reserve s.K := by have := s.K_pos; unfold reserve;positivity
theorem mass_pos : 0 < massBound (reserve s.K) s.α := by
  have := s.reserve_pos
  have := s.pos
  unfold massBound; positivity

theorem H_eq (i : ℕ) : s.H i = massBound (reserve s.K) s.α*s.t i ^ 6 :=
  (s.data i).cost.error

theorem M_eq (i : ℕ) : s.M i = ⌊reserve s.K*s.t i ^ 6⌋₊ := (s.data i).cost.budget

theorem zero (i : ℕ) : s.G i 0 = ∅ := (s.data i).run.start
theorem increasing (i : ℕ) : Monotone (s.G i) := (s.data i).run.increasing
theorem sound (i j : ℕ) : Sound (s.G i j) := (s.data i).run.sound _
theorem x_nn (i j : ℕ) : 0 ≤ s.x i j := by have := s.positive i;unfold x;positivity
theorem x_zero (i : ℕ) : s.x i 0 = 0 := by simp [x,s.zero]
theorem x_grows (i : ℕ) : Monotone (s.x i) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (s.increasing i h)))
      (by norm_num)) (pow_nonneg (s.positive i).le _)

theorem within {i j : ℕ} (h : s.x i j ≤ 2*reserve s.K) : (s.G i j).card ≤ s.M i := by
  rw [s.M_eq]
  apply Nat.le_floor
  unfold x at h
  have := s.positive i
  rw [div_le_iff₀ (by positivity)] at h
  linarith only [h]

end Tower
end Triadic.Fine
