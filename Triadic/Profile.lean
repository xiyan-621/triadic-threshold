import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The profile variational problem
A type-j page group carries a coefficient w j (including the factorial).
All the polynomials below are evaluated over the reals.
-/
noncomputable section
open Finset Filter Topology
namespace Triadic

structure Profile where
  k : ℕ
  hk : 1 ≤ k
  w : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ w j
  top : 0 < w k

namespace Profile
variable (P : Profile)

def F (x : ℝ) := 1 + ∑ j ∈ Icc 1 P.k, P.w j * x ^ (2*j)

def balance (x : ℝ) :=
  ∑ j ∈ Icc 1 P.k, ((2:ℝ)*j-1) * P.w j * x ^ (2*j)

theorem F_pos {x : ℝ} (hx : 0 ≤ x) : 0 < P.F x := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  exact sum_nonneg (fun j _ => mul_nonneg (P.nonneg j) (pow_nonneg hx _))

theorem continuous_F : Continuous P.F := by
  unfold F
  exact continuous_const.add (continuous_finset_sum _ fun j _ =>
    continuous_const.mul (continuous_id.pow _))

theorem continuous_balance : Continuous P.balance := by
  unfold balance
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_id.pow _)

theorem balance_zero : P.balance 0 = 0 := by
  apply sum_eq_zero
  intro j hj
  have h := (mem_Icc.mp hj).1
  rw [zero_pow (by omega : 2*j ≠ 0), mul_zero]

theorem balance_strict {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    P.balance x < P.balance y := by
  unfold balance
  apply sum_lt_sum
  · intro j hj
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _)
      (mul_nonneg (by linarith) (P.nonneg j))
  · have hk : (1:ℝ) ≤ P.k := by exact_mod_cast P.hk
    refine ⟨P.k, mem_Icc.mpr ⟨P.hk, le_rfl⟩, ?_⟩
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by have := P.hk; omega))
      (mul_pos (by linarith) P.top)

theorem balance_exists : ∃ x : ℝ, 0 < x ∧ P.balance x = 1 := by
  let d := ((2:ℝ)*P.k-1)*P.w P.k
  have hk : (1:ℝ) ≤ P.k := by exact_mod_cast P.hk
  have hd : 0 < d := mul_pos (by linarith) P.top
  let R := 1 + d⁻¹
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hr : 1 ≤ P.balance R := by
    calc
      1 = d * d⁻¹ := (mul_inv_cancel₀ hd.ne').symm
      _ ≤ d * R ^ (2*P.k) := by
        apply mul_le_mul_of_nonneg_left _ hd.le
        exact le_trans (le_add_of_nonneg_left zero_le_one)
          (le_self_pow₀ hR (by have := P.hk; omega))
      _ ≤ P.balance R := by
        unfold balance
        apply single_le_sum (f := fun j => ((2:ℝ)*j-1)*P.w j * R ^ (2*j)) _ (mem_Icc.mpr ⟨P.hk, le_rfl⟩)
        intro j hj
        have hj' : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
        exact mul_nonneg (mul_nonneg (by linarith) (P.nonneg j)) (pow_nonneg hR0 _)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hR0 P.continuous_balance.continuousOn
    (show (1:ℝ) ∈ Set.Icc (P.balance 0) (P.balance R) from ⟨by rw [P.balance_zero]; norm_num,hr⟩)
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,he⟩
  intro h
  rw [← h,P.balance_zero] at he
  norm_num at he

def root := Classical.choose P.balance_exists
theorem root_pos : 0 < P.root := (Classical.choose_spec P.balance_exists).1
theorem root_eq : P.balance P.root = 1 := (Classical.choose_spec P.balance_exists).2

def critical := P.root / P.F P.root

theorem critical_pos : 0 < P.critical := div_pos P.root_pos (P.F_pos P.root_pos.le)

theorem unique_root {x : ℝ} (hx : 0 ≤ x) (he : P.balance x = 1) : x = P.root := by
  rcases lt_trichotomy x P.root with h | h | h
  · have H := P.balance_strict hx h
    rw [he,P.root_eq] at H
    exact (lt_irrefl _ H).elim
  · exact h
  · have H := P.balance_strict P.root_pos.le h
    rw [he,P.root_eq] at H
    exact (lt_irrefl _ H).elim

/-- A supporting line proved directly by Bernoulli's inequality. -/
theorem support {u : ℝ} (hu : 0 ≤ u) : u * P.F P.root ≤ P.F (u * P.root) := by
  have S : ∑ j ∈ Icc 1 P.k,
      (u * (P.w j * P.root ^ (2*j)) +
      (u - 1) * (((2:ℝ)*j - 1)*P.w j * P.root ^ (2*j))) ≤
      ∑ j ∈ Icc 1 P.k, P.w j * (u * P.root) ^ (2*j) := by
    apply sum_le_sum
    intro j _
    have A := one_add_mul_le_pow (show -2 ≤ u - 1 by linarith) (2*j)
    rw [show 1+(u-1) = u by ring] at A
    push_cast at A
    rw [mul_pow]
    have B := mul_le_mul_of_nonneg_left A
      (mul_nonneg (P.nonneg j) (pow_nonneg P.root_pos.le (2*j)))
    linarith only [B]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← balance, root_eq] at S
  unfold F
  linarith only [S]

theorem optimal {x : ℝ} (hx : 0 ≤ x) : x / P.F x ≤ P.critical := by
  have h := P.support (div_nonneg hx P.root_pos.le)
  rw [div_mul_cancel₀ _ P.root_pos.ne', div_mul_eq_mul_div, div_le_iff₀ P.root_pos] at h
  rw [critical, div_le_div_iff₀ (P.F_pos hx) (P.F_pos P.root_pos.le)]
  simpa only [mul_comm (P.F x)] using h

theorem subcritical {c : ℝ} (hc : c < P.critical) :
    ∃ x > (0:ℝ), c * P.F x < x :=
  ⟨_,P.root_pos,(lt_div_iff₀ (P.F_pos P.root_pos.le)).mp hc⟩

theorem supercritical {c : ℝ} (hc : P.critical < c) {x : ℝ} (hx : 0 ≤ x) :
    x < c * P.F x :=
  (div_lt_iff₀ (P.F_pos hx)).mp ((P.optimal hx).trans_lt hc)

def iter (c : ℝ) : ℕ → ℝ
  | 0 => c
  | t+1 => c * P.F (iter c t)

theorem iter_pos {c : ℝ} (hc : 0 < c) (t : ℕ) : 0 < P.iter c t := by
  induction t with
  | zero => exact hc
  | succ t ih => exact mul_pos hc (P.F_pos ih.le)

theorem diverges {c : ℝ} (hc : P.critical < c) : Tendsto (P.iter c) atTop atTop := by
  have hc' := P.critical_pos.trans hc
  have hm : Monotone (P.iter c) :=
    (strictMono_nat_of_lt_succ fun t => P.supercritical hc (P.iter_pos hc' t).le).monotone
  by_cases H : BddAbove (Set.range (P.iter c))
  · have ht := tendsto_atTop_ciSup hm H
    have hl := (tendsto_add_atTop_iff_nat 1).mpr ht
    have hr := (P.continuous_F.continuousAt.tendsto.comp ht).const_mul c
    have eq : (⨆ t, P.iter c t) = c * P.F (⨆ t, P.iter c t) :=
      tendsto_nhds_unique hl hr
    exact ((P.supercritical hc ((P.iter_pos hc' 0).le.trans (le_ciSup H 0))).ne eq).elim
  · apply hm.tendsto_atTop_atTop
    intro b
    by_contra! h
    exact H ⟨b, by rintro _ ⟨a,rfl⟩; exact (h a).le⟩

end Profile
end Triadic
