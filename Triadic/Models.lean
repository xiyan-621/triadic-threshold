import Triadic.Profile
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Triadic

/-- Multiplicities of the page choices with j ordinary vertices. -/
structure Palette where
  k : ℕ
  hk : 1 ≤ k
  colours : ℕ → ℕ
  seed : colours 0 = 1
  top : 0 < colours k

def full (k : ℕ) (hk : 1 ≤ k) : Palette where
  k := k
  hk := hk
  colours := k.choose
  seed := by simp
  top := by simp

def purePages (k : ℕ) (hk : 1 ≤ k) : Palette where
  k := k
  hk := hk
  colours j := if j = 0 ∨ j = k then 1 else 0
  seed := by simp
  top := by simp

namespace Palette
variable (A : Palette)

def profile : Profile where
  k := A.k
  hk := A.hk
  w j := (A.colours j : ℝ) / j.factorial
  nonneg _ := by positivity
  top := by
    have := A.top
    have := Nat.factorial_pos A.k
    positivity

theorem F_sum (x : ℝ) : A.profile.F x =
    ∑ j ∈ Icc 0 A.k, (A.colours j : ℝ) / j.factorial * x ^ (2*j) := by
  have h : Icc 0 A.k = insert 0 (Icc 1 A.k) := by
    ext j
    simp only [mem_Icc,mem_insert]
    omega
  rw [h, sum_insert (by simp)]
  simp only [A.seed,Nat.factorial_zero,Nat.cast_one,div_one,mul_zero,pow_zero,mul_one]
  rfl

end Palette

def two := (full 2 (by decide)).profile

theorem two_F (x : ℝ) : two.F x = 1 + 2*x^2 + x^4/2 := by
  have h : Icc (1:ℕ) 2 = {1,2} := by decide
  change 1 + (∑ j ∈ Icc 1 2, ((2:ℕ).choose j : ℝ) / j.factorial * x^(2*j)) = _
  rw [h]
  norm_num [Nat.factorial]
  ring

theorem two_balance (x : ℝ) : two.balance x = 2*x^2 + 3*x^4/2 := by
  have h : Icc (1:ℕ) 2 = {1,2} := by decide
  change (∑ j ∈ Icc 1 2, ((2:ℝ)*j-1)*(((2:ℕ).choose j : ℝ) / j.factorial)*x^(2*j)) = _
  rw [h]
  norm_num [Nat.factorial]
  ring

theorem two_root : two.root = Real.sqrt ((Real.sqrt 10 - 2) / 3) := by
  symm
  apply two.unique_root (Real.sqrt_nonneg _)
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have hx : 0 ≤ (Real.sqrt 10 - 2) / 3 := by
    nlinarith [Real.sqrt_nonneg 10]
  rw [two_balance, show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt hx]
  nlinarith

theorem two_critical :
    two.critical = Real.sqrt ((Real.sqrt 10 - 2) / 3) /
      (1 + 2*((Real.sqrt 10 - 2) / 3) + ((Real.sqrt 10 - 2) / 3)^2/2) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  have hx : 0 ≤ (Real.sqrt 10 - 2) / 3 := by nlinarith [Real.sqrt_nonneg 10]
  rw [Profile.critical, two_root, two_F, show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt hx]

/-- An exact rational enclosure without floating-point operations. -/
theorem two_bounds :
    336469565/1000000000 < two.critical ∧ two.critical < 336469566/1000000000 := by
  have hp := two.root_pos
  have hLo : (62243544783:ℝ)/100000000000 < two.root := by
    by_contra! h
    rcases h.eq_or_lt with h'|h'
    · have hh := two.root_eq
      rw [h', two_balance] at hh
      norm_num at hh
    · have hh := two.balance_strict hp.le h'
      rw [two.root_eq, two_balance] at hh
      norm_num at hh
  have hHi : two.root < (62243544784:ℝ)/100000000000 := by
    by_contra! h
    rcases h.eq_or_lt with h'|h'
    · have hh := two.root_eq
      rw [← h', two_balance] at hh
      norm_num at hh
    · have hh := two.balance_strict (by norm_num) h'
      rw [two.root_eq,two_balance] at hh
      norm_num at hh
  have hF := two.F_pos hp.le
  rw [Profile.critical, lt_div_iff₀ hF, div_lt_iff₀ hF, two_F]
  have h2 := pow_le_pow_left₀ hp.le hHi.le 2
  have h4 := pow_le_pow_left₀ hp.le hHi.le 4
  have l2 := pow_le_pow_left₀ (by norm_num) hLo.le 2
  have l4 := pow_le_pow_left₀ (by norm_num) hLo.le 4
  constructor <;> linarith only [hLo,hHi,h2,h4,l2,l4]
end Triadic
