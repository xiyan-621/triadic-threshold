import Triadic.Precision

/-! # Location of the neighbouring time levels -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def beta := two.critical * (2+two.root^2)

theorem beta_root : beta * two.root = 1/2 := by
  unfold beta
  linarith only [tangent]

def secant (x : ℝ) := two.critical * (x+two.root) * (2+(x^2+two.root^2)/2)

theorem secant_eq (x : ℝ) : two.critical*two.F x - two.root =
    secant x * (x-two.root) := by
  have h := at_xi
  rw [two_F] at h ⊢
  unfold secant
  linarith only [h]

theorem secant_low {x : ℝ} (hx : 0 ≤ x) : 2/3*(x+62/100) ≤ secant x := by
  have hr := two.root_pos
  have hc : (1:ℝ)/3 ≤ two.critical := by linarith only [two_bounds.1]
  unfold secant
  rw [show 2/3*(x+62/100) = 1/3*(x+62/100)*2 by ring]
  gcongr
  · exact xi_bounds.1.le
  · exact le_add_of_nonneg_right (by positivity)

theorem secant_pos {x : ℝ} (hx : 0 ≤ x) : 0 < secant x :=
  lt_of_lt_of_le (by positivity) (secant_low hx)

theorem secant_bound {x : ℝ} (hx : 0 ≤ x) :
    |x-two.root| ≤ 3*|two.critical*two.F x - two.root| := by
  rw [secant_eq,abs_mul,abs_of_pos (secant_pos hx),← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [secant_low hx,hx])

namespace Cut
variable {s : Tower} {l : Cut s} {ε : ℕ → ℝ} {J j k : ℕ → ℕ}

structure Timed (l : Cut s) (J : ℕ → ℕ) (ε : ℕ → ℝ) (j : ℕ → ℕ) : Prop where
  le : l.Below j J
  near : l.Near ε (fun i => s.x i (j i)) two.root

theorem Precision.c (h : l.Precision ε) : l.Near ε s.c two.critical :=
  h.lift (l.closeC.up (by decide))

theorem Precision.dilute (h : l.Precision ε) (A : SetOf) : l.Near ε (s.dilute A) 1 :=
  h.lift ((l.dilute_close A).up (by decide))

theorem Timed.lin (h : l.Timed J ε j) :
    l.Near ε (fun i => s.lin i (j i)) beta :=
  h.near.prec.c.mul ((h.near.prec.const 2).add (h.near.pow 2))

theorem Timed.coefficient (h : l.Timed J ε j) (A : SetOf) :
    l.Near ε (fun i => s.a A i (j i)) (1/2) :=
  ((h.lin.mul h.near).mul (h.near.prec.dilute A)).change (by rw [beta_root,mul_one])

theorem Timed.F (h : l.Timed J ε j) :
    l.Near ε (fun i => two.F (s.x i (j i))) (two.F two.root) := by
  simp only [two_F]
  exact ((h.near.prec.const 1).add ((h.near.pow 2).scale 2)).add ((h.near.pow 4).div 2)

theorem Timed.eq (h : l.Timed J ε j) (he : ∀ᶠ i in l.L, k i = j i) : l.Timed J ε k :=
  ⟨(h.le.and he).mono fun _ hi => hi.2.le.trans hi.1,
    h.near.of_eq (he.mono fun _ hi => by rw [hi])⟩

theorem Timed.min (h : l.Timed J ε j) (h' : l.Timed J ε k) :
    l.Timed J ε (fun i => min (j i) (k i)) := by
  rcases l.cases (fun i => j i ≤ k i) with hh|hh
  · exact h.eq (hh.mono fun _ hi => min_eq_left hi)
  exact h'.eq (hh.mono fun _ hi => min_eq_right (le_of_not_ge hi))

theorem Timed.prev (h : l.Timed J ε (fun i => j i+1)) (hr : l.Regular J) : l.Timed J ε j := by
  have hd : l.Near ε (fun i => two.critical*two.F (s.x i (j i))) two.root := by
    apply h.near.replace (d := -4) _ (by decide)
    exact (hr.drift h.le).neg.of_eq (Eventually.of_forall fun i => by rw [Tower.drift,neg_sub])
  refine ⟨h.le.prev,hd.prec,(hd.error.scale 3).of_le ?_⟩
  filter_upwards with i
  rw [abs_div,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (secant_bound (s.x_nn _ _)) (abs_nonneg _)

theorem Timed.start (h : l.Timed J ε j) (hz : ∀ᶠ i in l.L, j i = 0) (a : ℝ) :
    l.Near ε (fun _ => 0) a := by
  have hh := h.near.scale (a/two.root)
  apply (hh.change (div_mul_cancel₀ _ two.root_pos.ne')).of_eq
  exact hz.mono fun _ hi => by rw [hi,s.x_zero,mul_zero]

end Cut
end Triadic.Fine
