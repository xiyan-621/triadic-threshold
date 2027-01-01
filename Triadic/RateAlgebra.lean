import Triadic.Orders

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine.Cut
variable {s : Tower} {l : Cut s} {b : Bool} {d e : ℤ} {f g : ℕ → ℝ}

theorem Rate.mulL (h : l.Rate b 0 f) (k : l.Rate b e g) :
    l.Rate b e (fun i => f i * g i) := by simpa using h.mul k
theorem Rate.mulR (h : l.Rate b d f) (k : l.Rate b 0 g) :
    l.Rate b d (fun i => f i * g i) := by simpa using h.mul k

theorem Rate.of_const (C : ℝ) (h : ∀ᶠ i in l.L, |f i| ≤ C) :
    l.Rate b 0 f := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨m,h.mono ?_⟩
  intro i hi
  rw [zpow_zero,mul_one]
  exact hi.trans (hm.le.trans (pow_le_pow_left₀ (by norm_num) (s.cost_ge _ i) m))

theorem Rate.const (a : ℝ) : l.Rate b 0 (fun _ => a) :=
  .of_const |a| (Eventually.of_forall fun _ => le_rfl)

theorem Rate.zero : l.Rate b d (fun _ => 0) := by
  refine ⟨0,Eventually.of_forall fun i => ?_⟩
  rw [abs_zero,pow_zero,one_mul]
  exact zpow_nonneg (s.v_pos i).le _

theorem Rate.power (h : l.Rate b d f) (n : ℕ) :
    l.Rate b (d*n) (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using (Rate.const 1 : l.Rate b 0 _)
  | succ n ih =>
    simp only [Nat.cast_succ,mul_add,mul_one,pow_succ]
    exact ih.mul h

theorem Rate.pow (h : l.Rate b 0 f) (n : ℕ) :
    l.Rate b 0 (fun i => f i ^ n) := by simpa using h.power n

theorem Rate.scale (h : l.Rate b d f) (a : ℝ) :
    l.Rate b d (fun i => a * f i) := (Rate.const a).mulL h

theorem Rate.div (h : l.Rate b d f) (a : ℝ) :
    l.Rate b d (fun i => f i / a) := by
  simpa only [div_eq_mul_inv] using h.mulR (Rate.const a⁻¹)

theorem Rate.sum {α : Type} {S : Finset α} {F : ℕ → α → ℝ}
    (h : ∀ a ∈ S, l.Rate b d (fun i => F i a)) :
    l.Rate b d (fun i => ∑ a ∈ S, F i a) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Rate.zero (l := l) (b := b) (d := d))
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Rate.prod {α : Type} {S : Finset α} {F : ℕ → α → ℝ}
    (h : ∀ a ∈ S, l.Rate b 0 (fun i => F i a)) :
    l.Rate b 0 (fun i => ∏ a ∈ S, F i a) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Rate.const 1 (l := l) (b := b))
  | @insert a S ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mulL (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Rate.zpow_v (d : ℤ) : l.Rate b d (fun i => s.v i ^ d) :=
  ⟨0,Eventually.of_forall fun i => by
    rw [pow_zero,one_mul,abs_of_pos (zpow_pos (s.v_pos i) _)]⟩

theorem Rate.zpow_t (d : ℤ) : l.Rate b (2*d) (fun i => s.t i ^ d) :=
  (Rate.zpow_v (2*d)).of_eq (Eventually.of_forall fun i => by
    rw [zpow_mul,show s.v i ^ (2:ℤ) = s.t i by exact s.v_sq i])

theorem Rate.div_t (h : l.Rate b d f) (n : ℕ) :
    l.Rate b (d - 2*n) (fun i => f i / s.t i ^ n) := by
  simpa only [zpow_neg,zpow_natCast,mul_neg,← sub_eq_add_neg,div_eq_mul_inv] using
    h.mul (Rate.zpow_t (-(n:ℤ)))

theorem rateU (l : Cut s) : l.O 0 s.u :=
  ⟨1,Eventually.of_forall fun i => by
    rw [pow_one,zpow_zero,mul_one,abs_of_pos (s.u_pos i)]; exact le_rfl⟩

theorem rateLog (l : Cut s) : l.O 0 (fun i => log (s.t i)) :=
  l.rateU.of_le (Eventually.of_forall fun i => by
    rw [abs_of_nonneg (show 0 ≤ log (s.t i) by linarith only [s.hundred i]),
      abs_of_pos (s.u_pos i)]; exact s.log_le i)

theorem rateC (l : Cut s) : l.H 0 s.c := Rate.of_const 1 ((l.ev s.c_range).mono
  fun _ h => abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)

theorem closeC (l : Cut s) : l.H (-4) (fun i => s.c i - two.critical) := by
  refine ((Rate.const (|s.μ|+1)).div_t 2).of_le (Eventually.of_forall fun i => ?_)
  exact (s.c_near i).trans (le_abs_self _)

end Triadic.Fine.Cut
