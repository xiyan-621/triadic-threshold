import Triadic.RootMass

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {I : Graph V} {F : Edge V → Finset (Cert V)}
  {p η a : ℝ} {D : ℕ} {e : Edge V} {R : Cert V}

namespace RootData
variable (h : RootData A I F p η a D)
include h

theorem tilt_one (he : e ∈ I) (hr : R ⊆ coords V A) :
    avg (coords V A) p (fun S => hit R S * X (F e) S) = p^R.card * condMass p R (F e) := by
  unfold X condMass
  simp only [mul_sum,avg_sum]
  exact sum_congr rfl fun T ht => hit_pair p (h.legal he ht) hr

theorem tilt (hr : R ⊆ coords V A) :
    avg (coords V A) p (fun S => hit R S * tally I F S) = p^R.card * allMass I F p R := by
  unfold tally allMass
  simp only [mul_sum,avg_sum]
  exact sum_congr rfl fun e he => h.tilt_one he hr

theorem second_tally :
    avg (coords V A) p (fun S => (tally I F S)^2) ≤
      (exp η*(I.card*a))* (exp η*(I.card*a+(D:ℝ)^2)) := by
  let b := exp η*(I.card*a+(D:ℝ)^2)
  have hn : 0 ≤ b := by unfold b;have := h.root;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right h.upper_mean hn)
  rw [h.expectation]
  have heq : ∀ S, (tally I F S)^2 = ∑ e ∈ I, ∑ R ∈ F e, hit R S * tally I F S := by
    intro S
    rw [sq]
    conv_lhs => lhs;unfold tally
    simp only [X,sum_mul]
  simp only [heq,avg_sum,allMass,condMass,sum_mul,sdiff_empty]
  refine sum_le_sum fun e he => sum_le_sum fun R hr => ?_
  have hu := h.forests _ he _ hr
  rw [h.tilt (h.legal he hr)]
  exact mul_le_mul_of_nonneg_left (h.conditional hu.unique
    ((card_le_card subset_union_right).trans hu.size)) (pow_nonneg h.nonnegative _)

theorem second_same :
    avg (coords V A) p (squares I F) ≤ (exp η*(I.card*a)) * exp η := by
  apply le_trans _ (mul_le_mul_of_nonneg_right h.upper_mean (exp_pos _).le)
  rw [h.expectation]
  unfold squares allMass
  rw [avg_sum,sum_mul]
  refine sum_le_sum fun e he => ?_
  have hs : ∀ S, (X (F e) S)^2 = ∑ R ∈ F e, hit R S*X (F e) S := by
    intro S
    rw [sq]
    conv_lhs => lhs;unfold X
    rw [sum_mul]
  simp only [hs,avg_sum,condMass,sum_mul,sdiff_empty]
  refine sum_le_sum fun R hr => ?_
  rw [h.tilt_one he (h.legal he hr)]
  have hu := h.forests _ he _ hr
  have hi := h.upper _ he _ hu.unique ((card_le_card subset_union_right).trans hu.size)
  rw [if_pos (in_support (hu.forest.covers (mem_singleton_self e))),mul_one] at hi
  exact mul_le_mul_of_nonneg_left hi (pow_nonneg h.nonnegative _)

theorem certified (he : e ∈ I) (S : Cert V) :
    2*X (F e) S ≤ flag (e ∈ graph A S) + (X (F e) S)^2 := by
  by_cases hg : e ∈ graph A S
  · rw [flag_true hg];nlinarith [sq_nonneg (X (F e) S-1)]
  have hh : X (F e) S = 0 := by
    refine sum_eq_zero fun T ht => flag_false fun hs => hg ?_
    exact mem_graph.mpr ((h.forests _ he _ ht).forest.sufficient _ (coe_subset.mpr hs)
      _ (mem_singleton_self _))
  rw [hh,flag_false hg]
  norm_num

theorem count_once (S : Cert V) :
    2*tally I F S ≤ (graph A S).card + squares I F S := by
  rw [tally,mul_sum]
  apply le_trans (sum_le_sum fun e he => h.certified he S)
  rw [sum_add_distrib,sum_flag_card]
  apply add_le_add_right
  exact Nat.cast_le.mpr (card_le_card fun e he => (mem_filter.mp he).2)

omit [Fintype V] h in
theorem squares_ge (I : Graph V) (F : Edge V → Finset (Cert V)) (S : Cert V) :
    tally I F S ≤ squares I F S := by
  refine sum_le_sum fun e he => ?_
  unfold X hit
  rw [sum_flag_card]
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _

end RootData
end Triadic
