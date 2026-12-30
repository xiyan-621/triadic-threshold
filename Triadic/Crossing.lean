import Triadic.Mass

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {A : Palette} {c q B C : ℝ} {m L T : ℕ}

theorem mass_advance (A : Palette) (hc : 0 ≤ c) (L : ℕ) :
    c*A.profile.F (massZ A c L 1) ≤ massZ A c (1+2*A.k*L) 1 := by
  rw [add_comm 1,mass_step A c _ 0,A.F_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  apply sum_le_sum
  intro j hj
  rw [zero_add]
  apply mul_le_mul_of_nonneg_left _ (weight_nn A j)
  refine le_trans (mass_pack _ hc _ _) (mass_mono _ hc ?_ _)
  rw [mul_comm L]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (mem_Icc.mp hj).2)

theorem mass_advance_le (A : Palette) (hc : 0 ≤ c) (hB : massZ A c m 1 ≤ B) :
    massZ A c (m+1) 1 ≤ c*A.profile.F B := by
  rw [mass_step A c _ 0,A.F_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  apply sum_le_sum
  intro j hj
  rw [zero_add]
  exact mul_le_mul_of_nonneg_left ((mass_pow _ hc _ _).trans
    (pow_le_pow_left₀ (mass_nn A hc _ _) hB _)) (weight_nn A j)

theorem mass_tail (A : Palette) (hc : 0 ≤ c) (hq : 0 ≤ q) (hq' : q ≤ 1) (hL : L ≤ T) (r : ℕ) :
    massZ A (q*c) T r ≤ massZ A (q*c) L r + q^L * massZ A c T r := by
  induction L generalizing T r with
  | zero =>
    rw [pow_zero,one_mul]
    cases r with
    | zero => simp
    | succ r =>
      rw [mass_out,zero_add]
      exact mass_rate A (mul_nonneg hq hc) (by nlinarith) _ _
  | succ L ih =>
    cases r with
    | zero => simp [pow_nonneg hq]
    | succ r =>
      cases T with
      | zero => omega
      | succ T =>
        rw [mass_step,mass_step,mass_step,pow_succ]
        calc
          _ ≤ q*c * ∑ j ∈ Icc 0 A.k, A.profile.w j *
              (massZ A (q*c) L (r+2*j) + q^L * massZ A c T (r+2*j)) := by
            exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (ih (by omega : L ≤ T) _) (weight_nn _ _))
              (mul_nonneg hq hc)
          _ = _ := by
            simp only [mul_add,sum_add_distrib,mul_left_comm (A.profile.w _) (q^L)]
            rw [← mul_sum];ring

theorem critical_gain (A : Palette) {x b : ℝ} (hx : 0 ≤ x) (hb : A.profile.critical ≤ b) :
    x+(b-A.profile.critical) ≤ b*A.profile.F x := by
  have hf := (div_le_iff₀ (A.profile.F_pos hx)).mp (A.profile.optimal hx)
  have hl : 1 ≤ A.profile.F x :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (weight_nn _ _) (pow_nonneg hx _))
  linarith only [hf,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb)]

theorem budget_crossing (A : Palette) (hc : 0 < c) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hB : 0 < B) (hgap : q^L*B < q*c-A.profile.critical) :
    ∃ m, m ≤ 1+2*A.k*L ∧ B ≤ massZ A c m 1 ∧ massZ A c m 1 ≤ c*A.profile.F B := by
  let T := 1+2*A.k*L
  have hl : L ≤ T := by
    have := Nat.mul_le_mul_right L (show 1 ≤ 2*A.k by have := A.hk;omega)
    unfold T
    omega
  have hb : A.profile.critical ≤ q*c := by linarith [mul_nonneg (pow_nonneg hq L) hB.le]
  have hh : B ≤ massZ A c T 1 := by
    by_contra! h
    have hn := mul_nonneg hq hc.le
    have h₁ := critical_gain A (mass_nn A hn L 1) hb
    have h₂ : q*c*A.profile.F (massZ A (q*c) L 1) ≤ massZ A (q*c) T 1 := mass_advance A hn L
    have h₃ := mass_tail A hc.le hq hq' hl 1
    linarith only [h₁,h₂,h₃,hgap,mul_le_mul_of_nonneg_left h.le (pow_nonneg hq L)]
  have he : ∃ m, B ≤ massZ A c m 1 := ⟨T,hh⟩
  refine ⟨Nat.find he,Nat.find_min' he hh,Nat.find_spec he,?_⟩
  have hs := Nat.find_spec he
  cases hm : Nat.find he with
  | zero => rw [hm,mass_out] at hs;linarith
  | succ m =>
    have hm' : m < Nat.find he := by omega
    exact mass_advance_le _ hc.le (le_of_not_ge (Nat.find_min he hm'))

end Triadic
