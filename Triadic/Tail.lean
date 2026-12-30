import Triadic.Layer

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {α β : Type} {I : Finset α} {p q t : ℝ}

theorem exp_no (J : Finset α) (hp : p ≤ 1) :
    (1-p)^J.card ≤ exp (-(J.card*p)) := by
  rw [← mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hp) (one_sub_le_exp_neg p) _

theorem touch_lower {J : Finset α} (h : J ⊆ I) (hp : p ≤ 1)
    (h0 : 0 ≤ q) (hq : q ≤ 1/2) (hq' : 2*q ≤ J.card*p) :
    q ≤ avg I p (fun S => flag (touches J S)) := by
  rw [touch_prob _ _ _ h]
  have t₁ := (exp_no J hp).trans (exp_le_exp.mpr (neg_le_neg hq'))
  rw [exp_neg] at t₁
  have t₂ : (exp (2*q))⁻¹ ≤ 1-q := by
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (2*q)) (show 0 ≤ 1-q by linarith)
    nlinarith
  linarith

theorem avg_not_flag (I : Finset α) (p : ℝ) (P : Finset α → Prop) :
    avg I p (fun S => flag (¬P S)) = 1 - avg I p (fun S => flag (P S)) := by
  have h : (fun S => flag (¬P S)) = (fun S => 1 - flag (P S)) := by
    funext S
    by_cases hh : P S <;> simp [flag,hh]
  rw [h, avg_sub,avg_const]

theorem avg_count (I : Finset α) (p : ℝ) (U : Finset β)
    (P : β → Finset α → Prop) [∀ v S, Decidable (P v S)] :
    avg I p (fun S => ((U.filter fun v => P v S).card:ℝ)) =
      ∑ v ∈ U, avg I p (fun S => flag (P v S)) := by
  rw [← avg_sum]
  congr 1
  funext S
  calc
    _ = ∑ _ ∈ U.filter (fun v => P v S), (1:ℝ) := by simp
    _ = _ := by
      rw [sum_filter]
      exact sum_congr rfl fun v _ => by by_cases h : P v S <;> simp [h,flag]

theorem one_event (I : Finset α) (p : ℝ) (P : Finset α → Prop)
    (hp : q ≤ avg I p (fun S => flag (P S))) (hq : 0 ≤ q) :
    avg I p (fun S => exp (-flag (P S))) ≤ exp (-(q/2)) := by
  have e : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp 1]
  have eq : (fun S => exp (-flag (P S))) =
      fun S => 1 - (1-exp (-1))*flag (P S) := by
    funext S
    by_cases h : P S <;> simp [h,flag]
  rw [eq,avg_sub,avg_const,avg_mul]
  apply le_trans _ (one_sub_le_exp_neg _)
  nlinarith

/-- Lower tail for a sum of independent indicators. -/
theorem low_tail (U : Finset β) (D : β → Finset α) (P : β → Finset α → Prop)
    (fail : Finset α → Prop)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (loc : ∀ i ∈ U, Depends (D i) (fun S => flag (P i S)))
    (dis : (↑U : Set β).PairwiseDisjoint D)
    (hit : ∀ i ∈ U, q ≤ avg I p (fun S => flag (P i S)))
    (hbad : ∀ S, fail S → ∑ i ∈ U, flag (P i S) ≤ t)
    (hs : 4*t ≤ (U.card:ℝ)*q) :
    avg I p (fun S => flag (fail S)) ≤ exp (-t) := by
  let f := fun i S => exp (-flag (P i S))
  have h : ∀ S, exp (-t) * flag (fail S) ≤ ∏ i ∈ U, f i S := by
    intro S
    by_cases hb : fail S
    · rw [flag_true hb,mul_one]
      unfold f
      rw [← exp_sum,sum_neg_distrib,exp_le_exp]
      exact neg_le_neg (hbad S hb)
    · rw [flag_false hb,mul_zero]
      exact prod_nonneg fun _ _ => (exp_pos _).le
  have loc' : ∀ i ∈ U, Depends (D i) (f i) := by
    intro i hi S T hST
    exact congrArg (fun z => exp (-z)) (loc i hi S T hST)
  apply le_of_mul_le_mul_left _ (exp_pos (-t))
  calc
    _ = avg I p (fun S => exp (-t) * flag (fail S)) := (avg_mul _ _ _ _).symm
    _ ≤ avg I p (fun S => ∏ i ∈ U, f i S) := avg_mono hp hp' h
    _ = _ := Depends.joint_prod U f D loc' dis I p
    _ ≤ ∏ _i ∈ U, exp (-(q/2)) := prod_le_prod
      (fun i _ => avg_nonneg _ hp hp' fun _ => (exp_pos _).le)
      (fun i hi => one_event _ _ _ (hit i hi) hq)
    _ ≤ _ := by
      rw [prod_const,← exp_nat_mul,← exp_add,exp_le_exp]
      linarith
end Triadic
