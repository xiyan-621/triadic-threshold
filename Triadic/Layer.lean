import Triadic.Independent

/-! Sprinkling on the same finite ground set. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {α : Type} {I : Finset α} {p q : ℝ}

theorem avg_antitone (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (f : Finset α → ℝ) (hf : Antitone f) : avg I q f ≤ avg I p f := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i I hi ih =>
    rw [avg_insert hi, avg_insert hi]
    have h₁ := ih f hf
    have h₂ := ih (fun S => f (insert i S)) (fun _ _ h => hf (insert_subset_insert _ h))
    have h₃ : avg I p (fun S => f (insert i S)) ≤ avg I p f :=
      avg_mono hp (hpq.trans hq) fun S => hf (subset_insert _ S)
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left h₂ (hp.trans hpq),
      mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr h₃)]

theorem avg_overlay (I : Finset α) (p q : ℝ) (f : Finset α → ℝ) :
    avg I (p+q-p*q) f = avg I p (fun S => avg I q (fun T => f (S ∪ T))) := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i I hi ih =>
    rw [avg_insert hi,avg_insert hi,ih f,ih (fun S => f (insert i S))]
    simp only [avg_insert hi q,union_insert,insert_union,insert_idem,avg_add,avg_mul]
    ring

/-- Use a supplied union operation, so specialised decidable-equality
instances for products and finite sets do not affect the statement. -/
theorem sprinkle [DecidableEq α] {s p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ s) (hle : s ≤ 1)
    (f : Finset α → ℝ) (hf : Antitone f) :
    avg I s f ≤ avg I p (fun S => avg I q (fun T => f (S ∪ T))) := by
  have h : 0 ≤ p+q-p*q := by nlinarith
  apply le_trans (avg_antitone (I := I) h (sub_le_self _ (mul_nonneg hp hq) |>.trans hs) hle f hf)
  apply le_of_eq
  refine (avg_overlay I p q f).trans ?_
  congr 1
  funext S
  congr 1
  funext T
  congr 3
  exact Subsingleton.elim _ _

def touches (J S : Finset α) := (J ∩ S).Nonempty

theorem touches_dep (J : Finset α) : Depends J (fun S => flag (touches J S)) := by
  intro S T h
  have eq : J ∩ S = J ∩ T := by
    ext i
    simp only [mem_inter]
    exact and_congr_right (h i)
  simp only [touches,eq]

theorem avoid_prob (J : Finset α) (p : ℝ) :
    avg J p (fun S => flag (touches J S)) = 1-(1-p)^J.card := by
  have H : avg J p (fun S => 1-flag (touches J S)) = (1-p)^J.card := by
    unfold avg
    rw [sum_eq_single ∅]
    · simp [touches,mass,flag]
    · intro S hs hn
      have hJ : touches J S := by
        unfold touches
        rw [inter_eq_right.mpr (mem_powerset.mp hs)]
        exact nonempty_iff_ne_empty.mpr hn
      simp only [flag_true hJ,sub_self,mul_zero]
    · simp
  rw [avg_sub,avg_const] at H
  linarith

theorem touch_prob (p : ℝ) (I J : Finset α) (sub : J ⊆ I) :
    avg I p (fun S => flag (touches J S)) = 1-(1-p)^J.card := by
  rw [(touches_dep J).restrict sub, avoid_prob]

theorem touches_iff {I J : Finset α} : touches I J ↔ ∃ x ∈ I, x ∈ J := by
  simp [touches,Finset.Nonempty]

end Triadic
