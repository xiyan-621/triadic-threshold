import Triadic.Allowance

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {n M D : ℕ} {s c H c₀ Z E η K : ℝ}

namespace BudgetInput
variable (h : BudgetInput V A s c H c₀ Z η M D)
include h

theorem admissible :
    ∃ δ, BookBudget V A s c H δ M D ∧ (M:ℝ)*δ ≤ η := by
  let E := reserveFactor A H c₀
  let δ := E*Z^A.k/s
  have hs := h.pos
  have hz := one_pos.trans_le h.zone
  have he : 0 < E := one_pos.trans_le (factor_one A H c₀)
  have hd : 0 < δ := by unfold δ; positivity
  have hdZ : Z * δ ≤ η := by
    unfold δ E
    rw [← mul_div_assoc,div_le_iff₀ hs]
    have hx := h.budget
    rw [pow_succ] at hx
    linarith only [hx]
  have hd' : δ < 1 := ((le_mul_of_one_le_left hd.le h.zone).trans hdZ).trans_lt h.small
  have h₁ : ∀ r : ℝ, r ≤ max 1 c₀ → r/s*charge A H D ≤ δ := by
    intro r hr
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hr (charge_nn _ _ _)).trans h.charge_le) hs.le
  have h₂ : A.k*Z/s^2 ≤ δ := by
    have h₃ := mul_le_mul (le_max_left (A.k:ℝ) (max 1 c₀ * (totalColours A * (H^2)^A.k)))
      (le_self_pow₀ h.zone (by have := A.hk;omega : A.k ≠ 0)) hz.le he.le
    have hv : s ≤ s^2 := by nlinarith [h.bound.trans h.scale]
    exact div_le_div₀ (mul_nonneg he.le (pow_nonneg hz.le _)) h₃ hs hv
  exact ⟨δ,⟨h.size,h.rate,h.bound,h.scale,h.maxMass,hd.le,hd'.le,
    h₁ _ (h.cap.trans (le_max_right _ _)),h₁ _ (le_max_left _ _),
    labels_lower hs hz h.plenty h.count h₂ hd'⟩,
    le_trans (mul_le_mul_of_nonneg_right h.steps hd.le) hdZ⟩

theorem pairs (hv : 11*s^2/12 ≤ (Fintype.card V:ℝ)) (hs : 4 ≤ s) :
    s^4/8 ≤ ((allPairs V).card:ℝ) := by
  have hh := h.pos
  have ht : 0 < s^2/2 := by positivity
  have ha := falling_bound (sqrt_pos.mpr ht) (j := 2) (N := Fintype.card V)
    (by rw [sq_sqrt ht.le];push_cast;nlinarith)
  rw [sq_sqrt ht.le,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at ha
  rw [allPairs,card_powersetCard,card_univ]
  norm_num [Nat.factorial] at ha
  linarith only [ha]

theorem finite_stop (hv : 11*s^2/12 ≤ (Fintype.card V:ℝ)) (hs : 4 ≤ s)
    (hp : c ≤ s) (hk : 1 ≤ K) (hb : 16*K ≤ massZ A c M 1) (hd : 2+A.k*M ≤ D) :
    1-probability V A (c/s) ≤ loss η +
      avg (coords V A) (c/s) (fun T => flag (graph A T ≠ allPairs V ∧
        K*s^3 < ((graph A T).card:ℝ))) := by
  obtain ⟨δ,u,hu⟩ := h.admissible
  obtain ⟨F,hF⟩ := u.roots hp hd hu
  let μ := ((allPairs V).card:ℝ)*units A c s M 1
  have hs' := h.pos
  have hk' := one_pos.trans_le hk
  have hh : 2*(K*s^3) ≤ μ := by
    unfold μ units
    rw [pow_one,← mul_div_assoc,le_div_iff₀ hs']
    exact le_trans (by exact le_of_eq (by ring) : _ ≤ s^4/8*(16*K))
      (mul_le_mul (h.pairs hv hs) hb (by positivity) (by positivity))
  have hm : s ≤ μ := by
    have ht := le_self_pow₀ (show 1 ≤ s by linarith) (by decide : (3:ℕ) ≠ 0)
    linarith only [hs',hh,ht,le_mul_of_one_le_left (show 0 ≤ s^3 by positivity) hk]
  exact hF.fail_bound (μ := μ) rfl (hs'.trans_le hm) hh (h.marked_room hm)

end BudgetInput
end Triadic
