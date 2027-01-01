import Triadic.ClosePairs

/-! # Only a bounded number of steps can lie above the damping range -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Tower
variable (s : Tower) {i j : ℕ}

theorem tail_length (h : s.safe i j)
    (hstep : ∀ k, k+1 ≤ j → 64/100 < s.x i k → 1/40000 ≤ s.x i (k+1) - s.x i k)
    {r : ℕ} (hr : 80000 * reserve s.K < r) : s.x i (j-r) ≤ 64/100 := by
  by_contra! hx
  have hle : r ≤ j := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he.le,s.x_zero] at hx
    norm_num at hx
  have ht : ∀ n ≤ r, (n:ℝ)/40000 ≤ s.x i (j-r+n) := by
    intro n
    induction n with
    | zero => intro;simp only [Nat.cast_zero,zero_div];exact s.x_nn _ _
    | succ n ih =>
      intro hn
      have hh := hstep (j-r+n) (by omega) (hx.trans_le (s.x_grows _ (by omega)))
      rw [Nat.cast_add_one,← Nat.add_assoc]
      linarith only [ih (by omega),hh]
  have hh := ht r le_rfl
  rw [Nat.sub_add_cancel hle] at hh
  linarith only [hr,hh,s.x_limit h le_rfl]

end Tower

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {d : ℤ}

theorem c_dist (l : Cut s) : l.H (-4) (fun i => s.c i - two.critical) := by
  apply ((Rate.const (|s.μ| + 1)).div_t 2).of_le
  exact Eventually.of_forall fun i => (s.c_near i).trans (le_abs_self _)

theorem SmallBias.step (h : l.SmallBias J d) (hs : l.Readable J) (hd : d < 0)
    (hj : l.Below (fun i => j i+1) J) :
    ∀ᶠ i in l.L, 64/100 < s.x i (j i) →
      1/40000 ≤ s.x i (j i+1) - s.x i (j i) := by
  have h₁ := (h j hj).trim hd (1/80000) (by norm_num)
  have h₂ := (l.c_dist.mulR (hs.F hj.prev)).trim (by decide) (1/80000) (by norm_num)
  filter_upwards [h₁,h₂] with i h₁ h₂
  intro hi
  have h₃ : (1/100:ℝ)^2 ≤ (s.x i (j i) - two.root)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hi,xi_bounds.2]) _
  rw [Tower.bias] at h₁
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,saddle_lower (s.x_nn i (j i)),h₃]

theorem SmallBias.short (h : l.SmallBias J d) (hs : l.Readable J) (hd : d < 0) :
    l.ShortTail J := by
  obtain ⟨r,hr⟩ := exists_nat_gt (80000 * reserve s.K)
  have ht := l.all (A := fun _ => ℕ) (p := fun i k => k+1 ≤ J i)
    (q := fun i k => 64/100 < s.x i k → 1/40000 ≤ s.x i (k+1) - s.x i k)
    fun _ hj => h.step hs hd hj
  exact ⟨r,(hs.and ht).mono fun _ hi => s.tail_length hi.1 hi.2 hr⟩

end Cut
end Triadic.Fine
