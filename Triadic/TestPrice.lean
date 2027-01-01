import Triadic.Tolerance

noncomputable section
open Finset Real Filter Topology
namespace Triadic.Names

theorem cost_small (A R : SetOf) (B : Edges) (k : ℕ) :
    ∃ r : ℕ, ∀ᶠ t : ℝ in atTop, ∀ N : ℕ, (N:ℝ) = t^4 →
      familyCost N (horizon N) A R B k r (ceiling t) t ≤ 1 / tol t k := by
  let d := 4*R.card + 8*B.card
  let r := d+1
  let m := 2^(k+(r+1))
  let j := B.card+1
  let a := Corners.labCost (m*(A \ R).card)*(2*(j:ℝ))^(m*B.card)
  let c := (2:ℝ)^B.card*a
  have ha : 0 ≤ a := by unfold a Corners.labCost; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨r,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),log_power_le hc (8*(m*B.card))] with t ht hl
  intro N hn
  have ht0 := one_pos.trans_le ht
  have hq : (horizon N:ℝ) + 1 ≤ 2*t^8 := by
    rw [horizon,Nat.cast_pow,hn,← pow_mul,show (4:ℕ)*2 = 8 by decide]
    linarith only [one_le_pow₀ ht (n := 8)]
  have hv : 1+1+d ≤ 2^(r+1) := by
    have hh : r+1 < 2^(r+1) := Nat.lt_two_pow_self
    omega
  have hs : (N:ℝ)^R.card * ((horizon N:ℝ)+1)^B.card ≤
      t^d*2^B.card := by
    rw [hn]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq B.card)
      (by positivity : 0 ≤ (t^4)^R.card)).trans ?_
    rw [mul_pow,← pow_mul,← pow_mul,show d = _ from rfl,pow_add]
    exact le_of_eq (by ring)
  change (N:ℝ)^R.card*((horizon N:ℝ)+1)^B.card*
    (a*(log t^8)^(m*B.card)/t^(2^(r+1))) ≤ _
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (tol_pos t k),one_mul]
  have hv' := pow_le_pow_right₀ ht hv
  rw [pow_add,pow_add,pow_one] at hv'
  calc
    _ ≤ t^d*2^B.card*(a*(log t^8)^(m*B.card))*t :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs (by positivity)) (tol_le ht k)
        (tol_pos _ _).le (by positivity)
    _ = t*(c * log t ^ (8*(m*B.card))) * t^d := by
      rw [pow_mul (log t) 8];unfold c;ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl ht0.le)
      (by positivity : 0 ≤ t^d)).trans hv'

theorem margin_le {t x : ℝ} (ht : 0 < t) {k a d : ℕ}
    (h : Corners.margin t k a d x) :
    |x| * t^d ≤ tol t k * t^(2*a) := by
  by_contra! hh
  have hu := tol_pos t k
  have hc := pow_lt_pow_left₀ hh (by positivity) (by positivity : (2:ℕ)^k ≠ 0)
  rw [mul_pow (tol t k),tol_power ht] at hc
  exact not_lt_of_ge h hc

end Triadic.Names
