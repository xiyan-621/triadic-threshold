import Triadic.Compensation

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {n M D : ℕ} {s c H δ Z E η : ℝ}

theorem labels_lower (hs : 0 < s) (hz : 0 < Z)
    (hv : s^2 ≤ (Fintype.card V:ℝ)+A.k) (hD : (D:ℝ)+2*A.k ≤ Z)
    (hd : (A.k:ℝ)*Z/s^2 ≤ δ) (hd' : δ < 1)
    (B : Finset V) (hb : B.card ≤ D) (j : ℕ) (hj : j ≤ A.k) :
    (1-δ)*((s^2)^j/j.factorial) ≤ ((univ \ B).card.choose j:ℝ) := by
  have hk : (1:ℝ) ≤ A.k := by exact_mod_cast A.hk
  have hs' := sq_pos_of_pos hs
  have hz' : Z < s^2 := by
    have h := (div_lt_one hs').mp (hd.trans_lt hd')
    nlinarith
  have ht := sub_pos.mpr hz'
  have ha : (s^2-Z) + j ≤ ((univ \ B).card:ℝ) := by
    have eq : ((univ \ B).card:ℝ)+B.card = Fintype.card V := by
      exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ B)).trans card_univ
    have hl : (j:ℝ) ≤ A.k := by exact_mod_cast hj
    have hm : (B.card:ℝ) ≤ D := by exact_mod_cast hb
    linarith
  have hh := falling_bound (sqrt_pos.mpr ht) (j := j) (N := (univ \ B).card)
    (by rw [sq_sqrt ht.le];exact ha)
  rw [sq_sqrt ht.le,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at hh
  have hn : 1-δ ≤ (1-Z/s^2)^j := by
    have hx := one_add_mul_le_pow
      (show -2 ≤ -(Z/s^2) by linarith [(div_lt_one hs').mpr hz']) j
    rw [← sub_eq_add_neg] at hx
    have hm := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ A.k by exact_mod_cast hj)
      (show 0 ≤ Z/s^2 by positivity)
    rw [← mul_div_assoc (A.k:ℝ)] at hm
    linarith only [hd,hm,hx]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ (j.factorial:ℝ)]
  apply le_trans _ hh
  apply le_trans (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [← mul_pow,sub_mul,div_mul_cancel₀ _ hs'.ne',one_mul]

/-- A single allowance controls label depletion and both overlap costs. -/
def reserveFactor (A : Palette) (H c₀ : ℝ) :=
  max (A.k:ℝ) (max 1 c₀ * (totalColours A * (H^2)^A.k))

structure BudgetInput (V : Type) [Fintype V] (A : Palette)
    (s c H c₀ Z η : ℝ) (M D : ℕ) : Prop where
  size : (Fintype.card V:ℝ) ≤ s^2
  plenty : s^2 ≤ (Fintype.card V:ℝ)+A.k
  rate : 0 < c
  cap : c ≤ c₀
  bound : 1 ≤ H
  scale : H ≤ s
  maxMass : massZ A c M 1 ≤ H
  count : (D:ℝ)+2*A.k ≤ Z
  steps : (M:ℝ) ≤ Z
  small : η < 1
  budget : reserveFactor A H c₀ * Z^(A.k+1) ≤ η*s

theorem factor_one (A : Palette) (H c₀ : ℝ) : 1 ≤ reserveFactor A H c₀ :=
  le_trans (by exact_mod_cast A.hk : (1:ℝ) ≤ A.k) (le_max_left _ _)

namespace BudgetInput
variable {c₀ : ℝ} (h : BudgetInput V A s c H c₀ Z η M D)
include h

theorem zlarge : (D:ℝ)+1 ≤ Z := by
  have hk : (1:ℝ) ≤ A.k := by exact_mod_cast A.hk
  linarith [h.count]

theorem zone : 1 ≤ Z := (le_add_of_nonneg_left (Nat.cast_nonneg D)).trans h.zlarge

theorem pos : 0 < s := one_pos.trans_le (h.bound.trans h.scale)

theorem charge_le : max 1 c₀ * charge A H D ≤ reserveFactor A H c₀ * Z^A.k := by
  have hnn : 0 ≤ totalColours A := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold charge
  rw [mul_pow]
  have hh := mul_le_mul (le_max_right (A.k:ℝ) (max 1 c₀ * (totalColours A * (H^2)^A.k)))
    (pow_le_pow_left₀ (by positivity) h.zlarge A.k)
    (by positivity) (le_trans one_pos.le (factor_one A H c₀))
  unfold reserveFactor
  linarith only [hh]

theorem marked_room {μ : ℝ} (hm : s ≤ μ) : (D:ℝ)^2 ≤ η*μ := by
  have hz := one_pos.trans_le h.zone
  have he := one_pos.trans_le (factor_one A H c₀)
  have ht : 0 ≤ η := nonneg_of_mul_nonneg_left
    ((show 0 ≤ reserveFactor A H c₀ * Z^(A.k+1) by positivity).trans h.budget) h.pos
  have hv : (D:ℝ) ≤ Z := by linarith [h.zlarge]
  exact (pow_le_pow_left₀ (by positivity) hv 2).trans <|
    (pow_le_pow_right₀ h.zone (by have := A.hk;omega : 2 ≤ A.k+1)).trans <|
    (le_mul_of_one_le_left (by positivity) (factor_one A H c₀)).trans <|
    h.budget.trans (mul_le_mul_of_nonneg_left hm ht)

end BudgetInput
end Triadic
