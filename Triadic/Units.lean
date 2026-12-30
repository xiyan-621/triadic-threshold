import Triadic.Scale

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette} {c s H δ : ℝ} {m M l d : ℕ}

/-- Reinsert the scale s^(-1) for each pending root. -/
def units (A : Palette) (c s : ℝ) (m r : ℕ) := massZ A c m r / s^r

@[simp] theorem units_nil (A : Palette) (c s : ℝ) (m : ℕ) : units A c s m 0 = 1 := by
  simp [units]

theorem units_nn (A : Palette) (hc : 0 ≤ c) (hs : 0 < s) (m l : ℕ) :
    0 ≤ units A c s m l := div_nonneg (mass_nn A hc _ _) (by positivity)

theorem units_step (A : Palette) (c : ℝ) (hs : 0 < s) (m l : ℕ) :
    units A c s (m+1) (l+1) =
      ∑ j ∈ Icc 0 A.k, ((s^2)^j/j.factorial)*A.colours j*(c/s*units A c s m (l+2*j)) := by
  unfold units
  rw [mass_step,mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [← div_eq_mul_inv]
  change c*((A.colours j:ℝ)/j.factorial * _) / _ = _
  rw [pow_add s l (2*j),pow_succ s l,pow_mul]
  field_simp
  ring

theorem units_seed (A : Palette) (hc : 0 ≤ c) (hs : 0 < s) (m l : ℕ) :
    c/s*units A c s m l ≤ units A c s (m+1) (l+1) := by
  rw [units_step A c hs]
  have hh := single_le_sum (s := Icc 0 A.k)
    (f := fun j : ℕ => ((s^2)^j/j.factorial)*A.colours j*(c/s*units A c s m (l+2*j)))
    (fun j hj => by have := units_nn A hc hs m (l+2*j);positivity)
    (show 0 ∈ Icc 0 A.k by simp)
  simpa [A.seed] using hh

theorem units_append (hc : 0 ≤ c) (hs : 0 < s) (hm : m ≤ M) (hH : massZ A c M 1 ≤ H)
    (l d : ℕ) :
    units A c s m (l+d) ≤ units A c s m l * (H/s)^d := by
  have hh := (mass_mono A hc hm 1).trans hH
  have ht := (mass_pow A hc m d).trans (pow_le_pow_left₀ (mass_nn A hc _ _) hh d)
  unfold units
  rw [pow_add,div_pow,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mass_product A hc m l d).trans (mul_le_mul_of_nonneg_left ht (mass_nn _ hc _ _))

theorem option_count (A : Palette) (Z : Finset V) (f : ℕ → ℝ) :
    (∑ r ∈ menu A ∅ Z, f r.1.card) =
      ∑ j ∈ Icc 0 A.k, (Z.card.choose j:ℝ)*A.colours j*f j := by
  rw [menu,sum_biUnion (groups_disjoint _ _ _)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr (g := fun _ => f j) rfl (fun r hr => by rw [(mem_groups.mp hr).1.2]),
      sum_const,groups,card_product,card_powersetCard,sdiff_empty,card_range,nsmul_eq_mul,Nat.cast_mul]

theorem option_upper (A : Palette) (hc : 0 ≤ c) (hs : 0 < s) {Z : Finset V}
    (hz : (Z.card:ℝ) ≤ s^2) (m l : ℕ) :
    (∑ r ∈ menu A ∅ Z, c/s*units A c s m (l+2*r.1.card)) ≤ units A c s (m+1) (l+1) := by
  rw [option_count A Z (fun j => c/s * units A c s m (l+2*j)),units_step A c hs]
  refine sum_le_sum fun j hj => ?_
  have hf : (0:ℝ) < j.factorial := by positivity
  have hh : (Z.card.choose j:ℝ) ≤ (s^2)^j/j.factorial := by
    rw [le_div_iff₀ hf,mul_comm]
    have ht : (Z.card.descFactorial j:ℝ) ≤ (Z.card:ℝ)^j := by
      exact_mod_cast Nat.descFactorial_le_pow Z.card j
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at ht
    exact ht.trans (pow_le_pow_left₀ (by positivity) hz j)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
    (mul_nonneg (by positivity) (units_nn A hc hs _ _))

theorem option_lower (A : Palette) (hc : 0 ≤ c) (hs : 0 < s) {Z : Finset V}
    (hz : ∀ j ≤ A.k, (1-δ)*((s^2)^j/j.factorial) ≤ (Z.card.choose j:ℝ)) (m l : ℕ) :
    (1-δ)*units A c s (m+1) (l+1) ≤ ∑ r ∈ menu A ∅ Z, c/s*units A c s m (l+2*r.1.card) := by
  rw [option_count A Z (fun j => c/s * units A c s m (l+2*j)),units_step A c hs,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc (1-δ),← mul_assoc (1-δ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hz j (mem_Icc.mp hj).2)
    (by positivity)) (mul_nonneg (by positivity) (units_nn A hc hs _ _))

end Triadic
