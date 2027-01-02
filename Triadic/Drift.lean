import Triadic.Boundary

/-!
# Reduction to two local estimates

The constant μ is shared by the two sides. A displacement of size μ/t⁴
is therefore allowed even though the desired width is of order t⁻⁵.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine
namespace Tower
variable (s : Tower) {i j : ℕ}

def drift (i j : ℕ) :=
  s.x i (j+1)-two.critical*two.F (s.x i j)
def residual (i j : ℕ) :=
  s.x i (j+1)-s.c i*two.F (s.x i j)-s.μ*two.F (s.x i j)/(s.t i)^2

structure Estimates : Prop where
  safe : ∀ᶠ i in atTop, s.safeSteps i
  rough : ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in atTop, ∀ j, s.early i j →
    |s.drift i j| ≤ R/(s.t i)^2
  local_bound : ∀ A : ℝ, 0 < A → ∃ L : ℝ, ∀ᶠ i in atTop, ∀ j, s.early i j →
    |s.x i j - two.root| ≤ A/s.t i → |s.residual i j| ≤ L/(s.t i)^3

theorem residual_eq (i j : ℕ) : s.residual i j =
    s.drift i j - (s.data i).shift * two.F (s.x i j)/(s.t i)^3 := by
  rw [residual,drift,s.c_relation,scaled]
  ring

theorem hit_sign (hh : s.hit i j) : deviation s.side (s.drift i j) ≤ 0 := by
  unfold hit at hh
  unfold deviation drift
  split
  next h =>
    rw [if_pos h] at hh
    rw [hh]
    linarith only [saddle_lower (s.x_nn i j), sq_nonneg (s.x i j-two.root)]
  next h =>
    rw [if_neg h] at hh
    linarith only [rising_lower (s.x_nn i j) hh.1,hh.2,sq_nonneg (s.x i j-two.root)]

theorem hit_gap (hd : (s.data i).shift = deviation s.side i) (hh : s.hit i j) :
    (i:ℝ) ≤ |s.residual i j| * s.t i ^ 3 := by
  rw [← abs_of_pos (pow_pos (s.positive i) 3),← abs_mul,s.residual_eq,hd,
    sub_mul,div_mul_cancel₀ _ (by have := s.positive i;positivity)]
  have hm := s.hit_sign hh
  have he : (i:ℝ) ≤ i*two.F (s.x i j) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_F _)
  cases hs : s.side
  · simp only [deviation,hs,Bool.false_eq_true,if_false] at hm ⊢
    refine le_trans ?_ (le_abs_self _)
    linarith only [he,mul_le_mul_of_nonneg_right hm (pow_nonneg (s.positive i).le 3)]
  · simp only [deviation,hs,if_true] at hm ⊢
    refine le_trans ?_ (neg_le_abs _)
    linarith only [he,mul_le_mul_of_nonneg_right hm (pow_nonneg (s.positive i).le 3)]

theorem no_tower (hd : ∀ i, (s.data i).shift = deviation s.side i) (h : s.Estimates) : False := by
  obtain ⟨R,hR,hr⟩ := h.rough
  obtain ⟨L,hl⟩ := h.local_bound (√(2*R)) (by positivity)
  obtain ⟨i,hi,h₀,hs,h₁,h₂⟩ := ((s.grows.eventually (eventually_ge_atTop 2)).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop L)).and
      (h.safe.and (hr.and hl)))).exists
  obtain ⟨j,hj,hh⟩ := s.critical_round hi hs
  have ha : s.x i (j+1) = s.x i j ∨ s.x i j ≤ two.root ∧ two.root ≤ s.x i (j+1) := by
    unfold hit at hh
    split at hh <;> first | exact .inl hh | exact .inr hh
  have hx := saddle_near (s.positive i) hR.le (s.x_nn i j) (h₁ j hj) ha
  exact not_lt_of_ge ((s.hit_gap (hd i) hh).trans
    ((le_div_iff₀ (pow_pos (s.positive i) 3)).mp (h₂ j hj hx))) h₀

end Tower

def expansion (μ : ℝ) := ∀ s : Tower, s.μ = μ → s.Estimates

theorem bounded_of_expansion {μ u : ℝ} (h : expansion μ) (hu : 0 < u)
    (hu' : u < 1) (side : Bool) : BoundedSide side μ u := by
  by_contra hbad
  obtain ⟨K,α,hK,hα,⟨data⟩⟩ := scenarios hu hu' hbad
  let s : Tower := ⟨side,μ,α,K,hα,hK,fun i => (data i).val⟩
  exact s.no_tower (fun i => (data i).property) (h s rfl)

end Triadic.Fine
