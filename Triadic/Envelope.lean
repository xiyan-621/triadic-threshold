import Triadic.Averaging

/-! # Pointwise majorants along a safe initial segment -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine.Tower
open Names
variable (s : Tower) {i j k : ℕ}

def X (i j : ℕ) (e : Edge (s.V i)) := s.B i j e - s.x i j
def W (i j : ℕ) (e : Edge (s.V i)) := s.B i j e - s.Z i j e
def cap (i : ℕ) := ceiling (s.t i)
def pad (i : ℕ) := 2*s.cap i + 2*reserve s.K + 1
def env (i j : ℕ) (e : Edge (s.V i)) := s.Z i j e + s.pad i
def sheet (i j : ℕ) := ((s.data i).run.d j).X

theorem safe_zero (i : ℕ) : s.safe i 0 :=
  ⟨Nat.zero_le _,(s.data i).run.inside_zero,by rw [s.zero];simp⟩

theorem x_limit (h : s.safe i k) (hj : j ≤ k) : s.x i j ≤ 2*reserve s.K := by
  have hg := h.2.2
  rw [s.M_eq] at hg
  have hp := s.positive i
  refine (s.x_grows i hj).trans ?_
  rw [x,div_le_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr hg).trans (Nat.floor_le (mul_nonneg s.reserve_pos.le (by positivity))))
    (by norm_num)

theorem read (h : s.safe i k) : AllRead (s.t i) i (s.sheet i k) :=
  (s.data i).cost.pass _ h.2.1 ((s.data i).run.probe h.2.1 h.2.2)

theorem scaled (hj : j ≤ k) (e : Edge (s.V i)) :
    s.Z i j e = s.t i^2 * s.sheet i k e j := by
  rw [Z,sheet,(s.data i).run.tape_eq hj]

theorem last (h : s.safe i k) (e : Edge (s.V i)) :
    s.sheet i k e (s.T i) = (s.data i).run.Z k e :=
  ((s.data i).run.d k).current e (s.T i) h.1

theorem cap_pos (i : ℕ) : 0 < s.cap i :=
  pow_pos (lt_of_lt_of_le (by norm_num) (s.hundred i)) _

theorem lower_cap (i : ℕ) :
    s.t i^2 * (s.data i).b.l = s.cap i := by
  rw [(s.data i).cost.box]
  exact mul_div_cancel₀ _ (by have := s.positive i;positivity)

theorem B_nonneg (j : ℕ) (e : Edge (s.V i)) : 0 ≤ s.B i j e :=
  mul_nonneg (sq_nonneg _) (flag_nn _)

theorem B_le (j : ℕ) (e : Edge (s.V i)) : s.B i j e ≤ s.t i^2 := by
  apply mul_le_of_le_one_right (sq_nonneg _)
  by_cases h : e ∈ s.G i j <;> simp [A,h]

theorem B_increasing (hj : j ≤ k) (e : Edge (s.V i)) : s.B i j e ≤ s.B i k e := by
  by_cases h : e ∈ s.G i j
  · simp [B,A,h,s.increasing i hj h]
  exact (show s.B i j e = 0 by simp [B,A,h]).le.trans (s.B_nonneg k e)

theorem Z_on {e : Edge (s.V i)} (h : e ∈ s.G i j) : s.Z i j e = s.t i^2 := by
  rw [Z,RoundPath.Z,innovation,if_pos (show e ∈ graph r4 ((s.data i).run.d j).S from h),mul_one]

theorem W_on {e : Edge (s.V i)} (h : e ∈ s.G i j) : s.W i j e = 0 := by
  rw [W,s.Z_on h,B,A,flag_true h,mul_one,sub_self]

theorem W_nonneg (j : ℕ) (e : Edge (s.V i)) : 0 ≤ s.W i j e := by
  by_cases h : e ∈ s.G i j
  · exact (s.W_on h).ge
  rw [W,B,A,flag_false h,mul_zero,Z,RoundPath.Z,innovation,if_neg (show e ∉ graph r4 ((s.data i).run.d j).S from h),mul_neg,sub_neg_eq_add,
    zero_add]
  exact mul_nonneg (sq_nonneg _) (odds_nn (s.p_nonneg i) (s.p_lt i) _)

theorem Z_min (h : s.inside i k) (hj : j ≤ k) (e : Edge (s.V i)) :
    -s.cap i ≤ s.Z i j e := by
  rw [s.scaled hj,← s.lower_cap,← mul_neg]
  exact mul_le_mul_of_nonneg_left (h e j).1 (sq_nonneg _)

theorem W_max (h : s.inside i k) (hj : j ≤ k) (e : Edge (s.V i)) :
    s.W i j e ≤ s.cap i := by
  by_cases he : e ∈ s.G i j
  · rw [s.W_on he];exact (s.cap_pos i).le
  rw [W,B,A,flag_false he,mul_zero,zero_sub]
  exact neg_le.mp (s.Z_min h hj e)

theorem env_big (h : s.inside i k) (hj : j ≤ k) (e : Edge (s.V i)) :
    s.B i j e + s.cap i + 2*reserve s.K + 1 ≤ s.env i k e := by
  have hh := s.W_max h le_rfl e
  unfold W at hh
  unfold env pad
  linarith only [hh,s.B_increasing hj e]

theorem env_one (h : s.inside i k) (e : Edge (s.V i)) : 1 ≤ s.env i k e := by
  linarith only [s.env_big h le_rfl e,s.B_nonneg k e,s.cap_pos i,s.reserve_pos]

theorem env_X (h : s.safe i k) (hj : j ≤ k) (e : Edge (s.V i)) :
    |s.X i j e| ≤ s.env i k e := by
  rw [X,abs_le]
  constructor <;> linarith only [s.env_big h.2.1 hj e,s.B_nonneg j e,s.cap_pos i,
    s.reserve_pos,s.x_nn i j,s.x_limit h hj]

theorem env_Z (h : s.inside i k) (hj : j ≤ k) (e : Edge (s.V i)) :
    |s.Z i j e| ≤ s.env i k e := by
  have hh := s.W_nonneg j e
  unfold W at hh
  rw [abs_le]
  constructor <;> linarith only [s.env_big h hj e,s.B_nonneg j e,s.cap_pos i,s.reserve_pos,
    hh,s.Z_min h hj e]

end Triadic.Fine.Tower
