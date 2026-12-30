import Triadic.Scale

noncomputable section
open Real Filter Topology
namespace Triadic
variable {A : Palette} {n : ℕ} {t : ℝ}

def penalty (A : Palette) := 2*spanFactor A*(1+A.profile.root)/A.profile.root^2
def discount (A : Palette) (t : ℝ) := 1-penalty A/t
def lowerC (A : Palette) (t : ℝ) := A.profile.critical * discount A t * (1-1/t)
def reuse (A : Palette) (n : ℕ) (t : ℝ) := (1+A.profile.root)/(t^2*log n)

theorem spanFactor_pos (A : Palette) : 0 < spanFactor A := by unfold spanFactor;positivity
theorem penalty_pos (A : Palette) : 0 < penalty A := by
  have := A.profile.root_pos
  have := spanFactor_pos A
  unfold penalty
  positivity

theorem discount_mem (ht : 0 < t) (hd : penalty A < t) :
    0 < discount A t ∧ discount A t ≤ 1 :=
  ⟨sub_pos.mpr ((div_lt_one ht).mpr hd),sub_le_self _ (div_pos (penalty_pos A) ht).le⟩

namespace Timing
variable (a : Timing A n t)
include a

theorem quadratic : t^2 ≤ √n := by
  have h := a.room (d := 1) (by omega)
  rw [pow_one] at h
  linarith only [h,mul_le_mul_of_nonneg_left a.log1 (sq_nonneg t)]

theorem q_pos : 0 < 1-1/t := sub_pos.mpr ((div_lt_one a.pos).mpr (by linarith [a.four]))

theorem reuse_pos : 0 < reuse A n t := by
  have := a.pos
  have := one_pos.trans_le a.log1
  have := A.profile.root_pos
  unfold reuse
  positivity

theorem reuse_le (hr : 1+A.profile.root ≤ t) : reuse A n t ≤ 1 := by
  have := a.pos
  have := one_pos.trans_le a.log1
  exact (div_le_one (by positivity : 0 < t^2 * log n)).mpr <| hr.trans
    (by nlinarith [a.four,mul_le_mul_of_nonneg_left a.log1 (sq_nonneg t)])

theorem reuse_cover (hd : penalty A < t) :
    (A.profile.root*discount A t)/√n ≤ (reuse A n t)^(A.k+4) := by
  have hr := A.profile.root_pos
  have hl := one_pos.trans_le a.log1
  have ht := a.pos
  rw [reuse,div_pow,← a.time]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  refine le_trans ?_ (le_self_pow₀ (show 1 ≤ 1+A.profile.root by linarith)
    (show A.k+4 ≠ 0 by omega))
  linarith only [mul_le_mul_of_nonneg_left (discount_mem ht hd).2 hr.le]

theorem reuse_budget (hd : penalty A < t) {s : ℕ} (hs : s ≤ span A n t) :
    2*(s:ℝ)*reuse A n t + (A.profile.root*discount A t)^2 ≤ A.profile.root^2 := by
  have hr := A.profile.root_pos
  have hl := one_pos.trans_le a.log1
  have ht := a.pos
  have h₁ := (Nat.cast_le.mpr hs).trans a.span_le
  have h₂ : 2*(s:ℝ)*reuse A n t ≤ A.profile.root^2*(penalty A/t) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
      (show (0:ℝ) ≤ 2 by norm_num)) a.reuse_pos.le
    apply hh.trans
    unfold reuse penalty
    apply le_of_eq
    field_simp
    ring
  have h₃ := discount_mem ht hd
  have h₄ : (discount A t)^2 ≤ discount A t := by nlinarith [h₃.1,h₃.2]
  rw [mul_pow]
  apply le_trans (add_le_add h₂ (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)))
  unfold discount
  exact le_of_eq (by ring)

theorem linear_limits (hd : penalty A < t) (hr : 1+A.profile.root ≤ t)
    (s : ℕ) (hs : s ≤ span A n t) :
    Limits A n s (A.profile.critical*discount A t)
      (A.profile.root*discount A t) (reuse A n t) := by
  have hp := (discount_mem a.pos hd).1
  have hf := A.profile.F_pos A.profile.root_pos.le
  refine ⟨a.positive,mul_pos A.profile.critical_pos hp,mul_pos A.profile.root_pos hp,
    a.reuse_pos,?_,a.reuse_budget hd hs,?_⟩
  · unfold Profile.critical
    exact le_of_eq (by field_simp)
  · intro H d _ _ hlin
    refine le_trans (pow_le_pow_left₀ (div_nonneg (mul_pos A.profile.root_pos hp).le
      (sqrt_nonneg _)) (a.reuse_cover hd) H) ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one a.reuse_pos.le (a.reuse_le hr) hlin

end Timing
end Triadic
