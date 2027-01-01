import Triadic.WideEstimate

/-! # Leaf substitutions over an unbounded number of rounds -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {b : Bool} {d : ℤ}
  {F a : ℕ → ℕ → ℝ}

def ShortTail (l : Cut s) (J : ℕ → ℕ) :=
  ∃ r : ℕ, ∀ᶠ i in l.L, s.x i (J i - r) ≤ 64/100

def Recurs (l : Cut s) (b : Bool) (d : ℤ) (J : ℕ → ℕ) (F a : ℕ → ℕ → ℝ) :=
  ∀ j : ℕ → ℕ, l.Below (fun i => j i + 1) J →
    l.Rate b d (fun i => F i (j i+1) - a i (j i) * F i (j i))

def Damped (l : Cut s) (J : ℕ → ℕ) (a : ℕ → ℕ → ℝ) :=
  ∀ j : ℕ → ℕ, l.Below (fun i => j i + 1) J →
    l.H 0 (fun i => a i (j i)) ∧
    ∀ᶠ i in l.L, s.x i (j i) ≤ 64/100 → |a i (j i)| ≤ 2/3

theorem Below.trans {k : ℕ → ℕ} (h : l.Below j k) (g : l.Below k J) : l.Below j J :=
  (h.and g).mono fun _ hh => hh.1.trans hh.2
theorem Below.refl : l.Below J J := Eventually.of_forall fun _ => le_rfl
theorem Below.zero : l.Below (fun _ => 0) J := Eventually.of_forall fun _ => Nat.zero_le _
theorem Below.prev (h : l.Below (fun i => j i+1) J) : l.Below j J :=
  h.mono fun _ hi => (Nat.le_succ _).trans hi

theorem damped_all (h : l.Recurs b d J F a) (ha : l.Damped J a)
    (h₀ : l.Rate b d (fun i => F i 0)) {r : ℕ}
    (hr : ∀ᶠ i in l.L, s.x i (J i - r) ≤ 64/100)
    (hj : l.Below j (fun i => J i-r)) : l.Rate b d (fun i => F i (j i)) := by
  have hex (i) : ∃ k ≤ J i-r, ∀ a ≤ J i-r, |F i a| ≤ |F i k| := by
    obtain ⟨k,hk,hm⟩ := (range (J i-r+1)).exists_max_image (fun a => |F i a|)
      ⟨0,mem_range.mpr (by omega)⟩
    exact ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),fun _ he => hm _ (mem_range.mpr
      (Nat.lt_succ_of_le he))⟩
  choose k hk hm using hex
  rcases l.cases (fun i => k i = 0) with hz|hz
  · apply h₀.of_le
    exact (hj.and hz).mono fun i hi => hi.2 ▸ hm i _ hi.1
  let u := fun i => k i - 1
  have hu : ∀ᶠ i in l.L, u i + 1 = k i := hz.mono fun i hi => Nat.sub_add_cancel
    (Nat.pos_of_ne_zero hi)
  have huu : l.Below (fun i => u i + 1) J := hu.mono fun i hi =>
    hi.le.trans ((hk i).trans (Nat.sub_le _ _))
  apply ((h u huu).scale 3).of_le
  filter_upwards [hu,hr,hj,(ha u huu).2] with i hi hh hji hai
  rw [hi,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have hle : u i ≤ J i - r := (Nat.le_succ _).trans (hi.le.trans (hk i))
  have h1 := hai ((s.x_grows i hle).trans hh)
  have h2 : |a i (u i) * F i (u i)| ≤ 2/3*|F i (k i)| := by
    rw [abs_mul]
    exact mul_le_mul h1 (hm i _ hle) (abs_nonneg _) (by norm_num)
  have h3 := abs_sub_abs_le_abs_sub (F i (k i)) (a i (u i) * F i (u i))
  exact (hm i _ hji).trans (by linarith only [h2,h3])

theorem damped (h : l.Recurs b d J F a) (ha : l.Damped J a)
    (h₀ : l.Rate b d (fun i => F i 0)) (ht : l.ShortTail J)
    (hj : l.Below j J) : l.Rate b d (fun i => F i (j i)) := by
  obtain ⟨r,hr⟩ := ht
  suffices aux : ∀ q (k : ℕ → ℕ), l.Below k J →
      (∀ᶠ i in l.L, k i ≤ J i-r+q) → l.Rate b d (fun i => F i (k i)) from
    aux r j hj (hj.mono fun i h => by omega)
  intro q
  induction q with
  | zero =>
    intro k hk hk'
    exact damped_all h ha h₀ hr (show l.Below k (fun i => J i-r) by simpa [Below] using hk')
  | succ q ih =>
    intro k hk hk'
    rcases l.cases (fun i => k i = 0) with hz|hz
    · exact h₀.of_eq (hz.mono fun _ hi => by rw [hi])
    let v := fun i => k i - 1
    have hv : ∀ᶠ i in l.L, v i + 1 = k i := hz.mono fun i hi => Nat.sub_add_cancel
      (Nat.pos_of_ne_zero hi)
    have hv' : l.Below (fun i => v i + 1) J := (hv.and hk).mono fun _ h => h.1.le.trans h.2
    have hs := ih v hv'.prev ((hv.and hk').mono fun _ h => by omega)
    have hc : l.Rate b 0 (fun i => a i (v i)) := by
      cases b
      · exact (ha v hv').1
      exact (ha v hv').1.soft
    apply ((h v hv').add (hc.mulL hs)).of_eq
    exact hv.mono fun i hi => by rw [sub_add_cancel,hi]

end Triadic.Fine.Cut
