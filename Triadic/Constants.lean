import Triadic.Quantile

/-! Explicit constants for the two page conventions. -/
noncomputable section
open Finset Real Filter Topology
namespace Triadic
variable {k : ℕ}

theorem Profile.strict_optimal (P : Profile) {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ P.root) :
    x / P.F x < P.critical := by
  let u := x/P.root
  have hu : u ≠ 1 := fun h => hne ((div_eq_one_iff_eq P.root_pos.ne').mp h)
  have strict : ∀ j ∈ Icc 1 P.k, (1 + 2*(j:ℝ)*(u-1)) < u^(2*j) := by
    intro j hj
    have hj' : 0 < (j:ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
    have h := one_add_mul_le_pow (show -2 ≤ u^2-1 by nlinarith) j
    rw [show 1+(u^2-1) = u^2 by ring] at h
    rw [pow_mul]
    linarith [mul_pos hj' (sq_pos_of_ne_zero (sub_ne_zero.mpr hu))]
  have H : ∑ j ∈ Icc 1 P.k, (u * (P.w j * P.root ^ (2*j)) +
      (u-1)*(((2:ℝ)*j-1)*P.w j*P.root^(2*j))) <
      ∑ j ∈ Icc 1 P.k, P.w j * (u * P.root) ^ (2*j) := by
    apply sum_lt_sum
    · intro j hj
      have h := mul_le_mul_of_nonneg_right (strict j hj).le
        (mul_nonneg (P.nonneg j) (pow_nonneg P.root_pos.le (2*j)))
      rw [mul_pow]
      linarith only [h]
    · have hk := mem_Icc.mpr (show 1 ≤ P.k ∧ P.k ≤ P.k from ⟨P.hk,le_rfl⟩)
      refine ⟨P.k,hk,?_⟩
      have h := mul_lt_mul_of_pos_right (strict _ hk)
        (mul_pos P.top (pow_pos P.root_pos (2*P.k)))
      rw [mul_pow]
      linarith only [h]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← balance, root_eq] at H
  have h : u*P.F P.root < P.F (u * P.root) := by unfold F;linarith only [H]
  unfold u at h
  rw [div_mul_cancel₀ _ P.root_pos.ne', div_mul_eq_mul_div, div_lt_iff₀ P.root_pos] at h
  rw [critical, div_lt_div_iff₀ (P.F_pos hx) (P.F_pos P.root_pos.le)]
  simpa only [mul_comm (P.F x)] using h

theorem pure_F (hk : 1 ≤ k) (x : ℝ) :
    (purePages k hk).profile.F x = 1 + x^(2*k)/k.factorial := by
  change 1+(∑ j ∈ Icc 1 k, ((purePages k hk).colours j:ℝ)/j.factorial*x^(2*j)) = _
  rw [sum_eq_single k]
  · simp [purePages];ring
  · intro j hj hne
    have h0 : j ≠ 0 := by have := (mem_Icc.mp hj).1;omega
    simp [purePages,hne,h0]
  · simp [hk]

theorem pure_balance (hk : 1 ≤ k) (x : ℝ) :
    (purePages k hk).profile.balance x = (2*k-1)*x^(2*k)/k.factorial := by
  change (∑ j ∈ Icc 1 k, ((2:ℝ)*j-1)*
    (((purePages k hk).colours j:ℝ)/j.factorial)*x^(2*j)) = _
  rw [sum_eq_single k]
  · simp [purePages];ring
  · intro j hj hne
    have h0 : j ≠ 0 := by have := (mem_Icc.mp hj).1;omega
    simp [purePages,hne,h0]
  · simp [hk]

def pureConstant (k : ℕ) : ℝ :=
  ((2:ℝ)*k-1)/(2*k)*((k.factorial:ℝ)/(2*k-1))^((2*(k:ℝ))⁻¹)

theorem pure_critical (hk : 1 ≤ k) :
    (purePages k hk).profile.critical = pureConstant k := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ : 0 < 2*(k:ℝ)-1 := by linarith
  have h₂ : 0 < (k.factorial:ℝ)/(2*k-1) := by positivity
  let x := ((k.factorial:ℝ)/(2*k-1))^((2*(k:ℝ))⁻¹)
  have hx : 0 < x := rpow_pos_of_pos h₂ _
  have hp : x^(2*k) = (k.factorial:ℝ)/(2*k-1) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (rpow_inv_natCast_pow h₂.le (show 2*k ≠ 0 by omega))
  have heq : (purePages k hk).profile.root = x := by
    symm
    apply Profile.unique_root _ hx.le
    rw [pure_balance,hp,mul_div_cancel₀ _ h₁.ne',div_self (by positivity)]
  rw [Profile.critical,heq,pure_F,hp]
  change x / (1 + (k.factorial:ℝ)/(2*k-1)/k.factorial) = ((2:ℝ)*k-1)/(2*k)*x
  have hk0 : 0 < (k:ℝ) := by linarith
  field_simp
  ring

theorem full_F_gt (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    1+k*x^2 < (full k (by omega)).profile.F x := by
  let f := fun j : ℕ => (k.choose j:ℝ)/j.factorial*x^(2*j)
  change 1+k*x^2 < 1 + ∑ j ∈ Icc 1 k, f j
  have h : ({1,k} : Finset ℕ) ⊆ Icc 1 k := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_Icc]
    omega
  have hle := sum_le_sum_of_subset_of_nonneg (f := f) h (fun _ _ _ => by unfold f; positivity)
  rw [sum_pair (show 1 ≠ k by omega)] at hle
  have h₁ : f 1 = k*x^2 := by simp [f]
  have h₂ : 0 < f k := by unfold f;rw [Nat.choose_self];positivity
  linarith

theorem full_strict (hk : 2 ≤ k) :
    (full k (by omega)).profile.critical < 1/(2*√k) := by
  let x := (full k (by omega)).profile.root
  have hx : 0 < x := Profile.root_pos _
  have h : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [Profile.critical,div_lt_div_iff₀ (Profile.F_pos _ hx.le) (by positivity),one_mul]
  refine lt_of_le_of_lt ?_ (full_F_gt hk hx)
  nlinarith [sq_nonneg (1-x*√k),congrArg (fun z => x^2*z) (sq_sqrt h.le)]


theorem full_lt_pure (hk : 2 ≤ k) :
    (full k (by omega)).profile.critical < pureConstant k := by
  have h₁ : 1 ≤ k := by omega
  let x := (full k h₁).profile.root
  have hx : 0 < x := Profile.root_pos _
  have h : (purePages k h₁).profile.F x < (full k h₁).profile.F x := by
    rw [pure_F]
    let f := fun j : ℕ => (k.choose j:ℝ)/j.factorial*x^(2*j)
    change 1+x^(2*k)/k.factorial < 1 + ∑ j ∈ Icc 1 k, f j
    have hs : ({1,k} : Finset ℕ) ⊆ Icc 1 k := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [mem_Icc]
      omega
    have hle := sum_le_sum_of_subset_of_nonneg (f := f) hs (fun _ _ _ => by unfold f; positivity)
    rw [sum_pair (show 1 ≠ k by omega)] at hle
    have h₁ : f k = x^(2*k)/k.factorial := by simp [f];ring
    have h₂ : 0 < f 1 := by
      unfold f
      rw [Nat.choose_one_right]
      have : 0 < k := by omega
      positivity
    linarith
  rw [← pure_critical h₁]
  exact lt_of_lt_of_le (div_lt_div_of_pos_left hx (Profile.F_pos _ hx.le) h)
    (Profile.optimal _ hx.le)

/-- The candidate in Conjecture 4.1, expressed as a multiple of the pure constant. -/
def conjectured (k : ℕ) : ℝ := (k:ℝ)^((2*(k:ℝ))⁻¹) * pureConstant k

theorem pure_lt_conjectured (hk : 2 ≤ k) : pureConstant k < conjectured k := by
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hp : 0 < (k:ℝ) := by linarith
  have hc : 0 < pureConstant k := by
    rw [← pure_critical (show 1 ≤ k by omega)]
    exact Profile.critical_pos _
  exact lt_mul_of_one_lt_left hc (one_lt_rpow hk' (by positivity))

theorem full_threshold (hk : 2 ≤ k) :
    Sharp (full k (by omega)) (full k (by omega)).profile.critical :=
  sharp_threshold _ hk

theorem pure_threshold (hk : 2 ≤ k) :
    Sharp (purePages k (by omega)) (pureConstant k) := by
  rw [← pure_critical (show 1 ≤ k by omega)]
  exact sharp_threshold _ hk

theorem r4_exact :
    Sharp (full 2 (by decide)) (√((√10-2)/3)/(1+2*((√10-2)/3)+((√10-2)/3)^2/2)) := by
  rw [← two_critical]
  exact full_threshold (by decide)

theorem r4_at_two_fifths :
    Tendsto (chance (full 2 (by decide)) (2/5)) atTop (𝓝 1) :=
  (full_threshold (k := 2) (by decide)).2.2 _ (two_bounds.2.trans (by norm_num))

end Triadic
