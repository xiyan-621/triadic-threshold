import Triadic.Models

/-! A forest expansion with a budget on the *total* number of trials. -/
noncomputable section
open Finset
namespace Triadic
variable {A : Palette} {b c : ℝ} {m t r d : ℕ}

/-- Total mass of exploration paths starting with r pending edges and
finishing within m steps. No labels are assigned in this recurrence. -/
def massZ (A : Palette) (c : ℝ) : ℕ → ℕ → ℝ
  | 0, r => if r = 0 then 1 else 0
  | m+1, r => if r = 0 then 1 else c *
      ∑ j ∈ Icc 0 A.k, A.profile.w j * massZ A c m (r-1+2*j)

@[simp] theorem mass_nil (A : Palette) (c : ℝ) (m : ℕ) : massZ A c m 0 = 1 := by
  cases m <;> simp [massZ]

@[simp] theorem mass_out (A : Palette) (c : ℝ) (r : ℕ) : massZ A c 0 (r+1) = 0 := by
  simp [massZ]

theorem mass_step (A : Palette) (c : ℝ) (m r : ℕ) :
    massZ A c (m+1) (r+1) =
      c * ∑ j ∈ Icc 0 A.k, A.profile.w j * massZ A c m (r+2*j) := by
  rw [massZ,if_neg (Nat.succ_ne_zero r),Nat.succ_sub_one]

theorem weight_nn (A : Palette) (j : ℕ) : 0 ≤ A.profile.w j := A.profile.nonneg j

theorem mass_nn (A : Palette) (hc : 0 ≤ c) (m r : ℕ) : 0 ≤ massZ A c m r := by
  induction m generalizing r with
  | zero => cases r <;> simp
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [mass_step]
      exact mul_nonneg hc (sum_nonneg fun j _ => mul_nonneg (weight_nn _ _) (ih _))

theorem mass_mono (A : Palette) (hc : 0 ≤ c) (h : m ≤ t) (r : ℕ) :
    massZ A c m r ≤ massZ A c t r := by
  induction m generalizing t r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => rw [mass_out];exact mass_nn A hc _ _
  | succ m ih =>
    cases t with
    | zero => omega
    | succ t =>
      cases r with
      | zero => simp
      | succ r =>
        rw [mass_step,mass_step]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (ih (by omega : m ≤ t) _) (weight_nn _ _)) hc

theorem mass_rate (A : Palette) (hb : 0 ≤ b) (h : b ≤ c) (m r : ℕ) :
    massZ A b m r ≤ massZ A c m r := by
  induction m generalizing r with
  | zero => cases r <;> simp
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [mass_step,mass_step]
      exact mul_le_mul h (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih _) (weight_nn _ _))
        (sum_nonneg fun _ _ => mul_nonneg (weight_nn _ _) (mass_nn A hb _ _)) (hb.trans h)

theorem mass_product (A : Palette) (hc : 0 ≤ c) (m r d : ℕ) :
    massZ A c m (r+d) ≤ massZ A c m r * massZ A c m d := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp [Nat.succ_add]
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.succ_add,mass_step,mass_step A c m r,mul_assoc,sum_mul]
      apply mul_le_mul_of_nonneg_left _ hc
      refine sum_le_sum fun j hj => ?_
      rw [mul_assoc,add_right_comm r]
      exact mul_le_mul_of_nonneg_left ((ih _).trans (mul_le_mul_of_nonneg_left
        (mass_mono A hc (Nat.le_succ m) _) (mass_nn A hc _ _))) (weight_nn _ _)

theorem mass_pow (A : Palette) (hc : 0 ≤ c) (m r : ℕ) :
    massZ A c m r ≤ (massZ A c m 1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ]
    exact (mass_product A hc m r 1).trans (mul_le_mul_of_nonneg_right ih (mass_nn A hc _ _))

theorem mass_join (A : Palette) (hc : 0 ≤ c) (m t r d : ℕ) :
    massZ A c m r * massZ A c t d ≤ massZ A c (m+t) (r+d) := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => rw [mass_out,zero_mul];exact mass_nn _ hc _ _
  | succ m ih =>
    cases r with
    | zero =>
      rw [mass_nil,one_mul,zero_add]
      exact mass_mono A hc (by omega) _
    | succ r =>
      rw [Nat.succ_add,Nat.succ_add,mass_step,mass_step,mul_assoc,sum_mul]
      apply mul_le_mul_of_nonneg_left _ hc
      refine sum_le_sum fun j hj => ?_
      rw [mul_assoc,add_right_comm r d]
      exact mul_le_mul_of_nonneg_left (ih _) (weight_nn _ _)

theorem mass_pack (A : Palette) (hc : 0 ≤ c) (m r : ℕ) :
    (massZ A c m 1)^r ≤ massZ A c (m*r) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (mul_le_mul_of_nonneg_right ih (mass_nn A hc _ _)).trans (mass_join A hc _ _ _ _)

end Triadic
