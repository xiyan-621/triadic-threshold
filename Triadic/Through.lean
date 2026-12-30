import Triadic.Pace
import Triadic.LowerRate

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {A : Palette} {V : Type} [Fintype V] {n : ℕ} {t K η : ℝ}

def maxTree (A : Palette) (K : ℝ) := max 1 (2*A.profile.critical * A.profile.F (16*K))
def labelFactor (A : Palette) := 2 + 2*(A.k:ℝ) + (A.k+1:ℝ)*spanFactor A
def costFactor (A : Palette) (K : ℝ) :=
  reserveFactor A (maxTree A K) (2*A.profile.critical) * (labelFactor A)^(A.k+1)

theorem costFactor_ge (A : Palette) (K : ℝ) : 1 ≤ costFactor A K := by
  have h : 1 ≤ labelFactor A := by
    unfold labelFactor
    have := mul_nonneg (show 0 ≤ (A.k+1:ℝ) by positivity) (spanFactor_pos A).le
    linarith [Nat.cast_nonneg (α := ℝ) A.k]
  exact one_le_mul_of_one_le_of_one_le (factor_one _ _ _) (one_le_pow₀ h)

namespace Advance
variable (a : Advance A n t)
include a

theorem threshold_mass (hk : 1 ≤ K) (hn : 16*K < n*A.profile.critical) :
    ∃ M, M ≤ span A n t ∧ 16*K ≤ massZ A (upperC A t) M 1 ∧
      massZ A (upperC A t) M 1 ≤ maxTree A K := by
  have hp := A.profile.critical_pos
  have ht := a.pos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast a.positive
  have hmi : t ≤ n := by nlinarith [a.scale_le,a.four,sq_sqrt hn'.le]
  have hq : 0 ≤ 1-1/t := sub_nonneg.mpr ((div_le_one ht).mpr (by linarith [a.four]))
  have hk' := one_pos.trans_le hk
  have hgap : (1-1/t)^batch n t * (16*K) < (1-1/t)*upperC A t-A.profile.critical := by
    calc
      _ < A.profile.critical/(n:ℝ) := by
        have h₁ := mul_le_mul_of_nonneg_right a.small_discount
          (show 0 ≤ 16*K by positivity)
        rw [lt_div_iff₀ hn']
        apply lt_of_mul_lt_mul_left _ hn'.le
        linarith only [h₁,hn]
      _ ≤ A.profile.critical/t := div_le_div_of_nonneg_left hp.le ht hmi
      _ ≤ _ := by
        unfold upperC
        field_simp
        rw [div_le_div_iff₀ ht (mul_pos ht ht)]
        linarith only [mul_le_mul_of_nonneg_left a.four (mul_pos hp ht).le,mul_pos hp ht]
  obtain ⟨M,hm,hb,hu⟩ := budget_crossing A (hp.trans_le a.coeff.1) hq
    (sub_le_self _ (by positivity)) (show 0 < 16*K by positivity) hgap
  refine ⟨M,hm,hb,hu.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right a.coeff.2
    (A.profile.F_pos (by positivity)).le).trans (le_max_right _ _)

theorem labels :
    (2+A.k*span A n t:ℕ) + (2:ℝ)*A.k ≤ labelFactor A * (t*log n) ∧
    (span A n t:ℝ) ≤ labelFactor A * (t*log n) := by
  have h := mul_le_mul_of_nonneg_left a.span_le (Nat.cast_nonneg (α := ℝ) A.k)
  have h' := mul_le_mul_of_nonneg_left a.base (Nat.cast_nonneg (α := ℝ) A.k)
  have h₁ : 0 ≤ spanFactor A * (t*log n) :=
    mul_nonneg (spanFactor_pos A).le (one_pos.le.trans a.base)
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) A.k) h₁
  unfold labelFactor
  push_cast
  constructor <;> linarith only [h,h',h₁,h₂,a.base,a.span_le]

theorem upper_tail (hk : 1 ≤ K) (hn : 16*K < n*A.profile.critical)
    (hv : 11*(√n)^2/12 ≤ (Fintype.card V:ℝ)) (hv' : (Fintype.card V:ℝ) ≤ (√n)^2)
    (hn' : (√n)^2 ≤ (Fintype.card V:ℝ)+A.k)
    (hs : maxTree A K ≤ √n) (hp : 2*A.profile.critical ≤ √n)
    (he : η < 1) (hcost : costFactor A K * (t*log n)^(A.k+1) ≤ η*√n) :
    1-probability V A (upperC A t/√n) ≤ loss η +
      avg (coords V A) (upperC A t/√n) (fun T => flag (graph A T ≠ allPairs V ∧
        K*(√n)^3 < ((graph A T).card:ℝ))) := by
  obtain ⟨M,hm,hb,hu⟩ := a.threshold_mass hk hn
  let D := 2+A.k*span A n t
  let Z := labelFactor A * (t*log n)
  have h : BudgetInput V A √n (upperC A t) (maxTree A K) (2*A.profile.critical) Z η M D := by
    refine ⟨hv',hn',A.profile.critical_pos.trans_le a.coeff.1,a.coeff.2,le_max_left _ _,
      hs,hu,a.labels.1,(Nat.cast_le.mpr hm).trans a.labels.2,he,?_⟩
    unfold Z
    rw [mul_pow]
    unfold costFactor at hcost
    rwa [mul_assoc] at hcost
  exact h.finite_stop hv (a.four.trans a.scale_le) (a.coeff.2.trans hp) hk hb
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _)

end Advance
end Triadic
