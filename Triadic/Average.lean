import Triadic.Bernoulli

/-! Elementary expectation on the finite product space. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {α β : Type}

def avg (I : Finset α) (p : ℝ) (f : Finset α → ℝ) :=
  ∑ S ∈ I.powerset, mass I p S * f S

def flag (a : Prop) : ℝ := if a then 1 else 0

@[simp] theorem flag_true {a : Prop} (h : a) : flag a = 1 := if_pos h
@[simp] theorem flag_false {a : Prop} (h : ¬a) : flag a = 0 := if_neg h
theorem flag_nn (a : Prop) : 0 ≤ flag a := by unfold flag;split <;> norm_num
theorem flag_le (a : Prop) : flag a ≤ 1 := by unfold flag;split <;> norm_num
theorem flag_and (a b : Prop) : flag (a ∧ b) = flag a * flag b := by
  by_cases h : a <;> simp [h,flag]

variable {I : Finset α} {p : ℝ} {f g : Finset α → ℝ}

theorem avg_mono (hp : 0 ≤ p) (hp' : p ≤ 1) (h : ∀ S, f S ≤ g S) :
    avg I p f ≤ avg I p g :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (mass_nonneg hp hp' I S)

@[simp] theorem avg_const (I : Finset α) (p c : ℝ) : avg I p (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul,mass_one,one_mul]

theorem avg_nonneg (I : Finset α) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : ∀ S, 0 ≤ f S) : 0 ≤ avg I p f :=
  (avg_const I p 0).ge.trans (avg_mono hp hp' h)

theorem avg_add (I : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    avg I p (fun S => f S + g S) = avg I p f + avg I p g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (I : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    avg I p (fun S => f S - g S) = avg I p f - avg I p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (I : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    avg I p (fun S => c * f S) = c * avg I p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem avg_sum (I : Finset α) (p : ℝ) (J : Finset β) (F : β → Finset α → ℝ) :
    avg I p (fun S => ∑ j ∈ J, F j S) = ∑ j ∈ J, avg I p (F j) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem avg_flag (I : Finset α) (p : ℝ) (P : Finset α → Prop) [DecidablePred P] :
    avg I p (fun S => flag (P S)) = ∑ S ∈ I.powerset.filter P, mass I p S := by
  rw [sum_filter]
  exact sum_congr rfl fun S _ => by by_cases h : P S <;> simp [h,flag]

def hit (T S : Finset α) := flag (T ⊆ S)

theorem hit_nn (T S : Finset α) : 0 ≤ hit T S := flag_nn _
theorem hit_le (T S : Finset α) : hit T S ≤ 1 := flag_le _

theorem avg_hit {T : Finset α} (p : ℝ) (h : T ⊆ I) : avg I p (hit T) = p^T.card := by
  unfold hit
  rw [avg_flag]
  exact joint I T p h

theorem hit_mul (T R S : Finset α) : hit T S * hit R S = hit (T ∪ R) S := by
  simp only [hit,union_subset_iff,flag_and]

theorem avg_hit_mul {T R : Finset α} (p : ℝ) (ht : T ⊆ I) (hr : R ⊆ I) :
    avg I p (fun S => hit R S * hit T S) = p^R.card * p^(T \ R).card := by
  simp only [hit_mul]
  rw [avg_hit p (union_subset hr ht),union_comm,← card_sdiff_add_card,pow_add,mul_comm]

theorem avg_union_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (J : Finset β)
    (P : Finset α → Prop) (Q : β → Finset α → Prop)
    (h : ∀ S, P S → ∃ j ∈ J, Q j S) :
    avg I p (fun S => flag (P S)) ≤ ∑ j ∈ J, avg I p (fun S => flag (Q j S)) := by
  rw [← avg_sum]
  apply avg_mono hp hp'
  intro S
  by_cases ht : P S
  · obtain ⟨j,hj,hq⟩ := h S ht
    rw [flag_true ht,← flag_true hq]
    exact single_le_sum (f := fun j => flag (Q j S)) (fun i _ => flag_nn _) hj
  · rw [flag_false ht]
    exact sum_nonneg fun _ _ => flag_nn _

end Triadic
