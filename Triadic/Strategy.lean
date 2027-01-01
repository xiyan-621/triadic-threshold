import Triadic.Interaction

/-!
# A pathwise form of a stopped second-moment bound

'Room' is the strict excess of the conditional probability (times a positive
budget) over the current test. For every eligible question, at least one of
its two answers preserves strict excess. Auxiliary tests can be added.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {p H : ℝ} {M : ℕ} {f : Graph V → ℝ} {g : Cert V → Cert V → ℝ}

def FairTest (A : Palette) (p : ℝ) (g : Cert V → Cert V → ℝ) :=
  ∀ ⦃S I : Cert V⦄ ⦃i : Trial V⦄, Observed A S I → i ∈ I → eligible A (graph A S) i →
    (1-p)*g S (I.erase i) + p*g (insert i S) (I.erase i) ≤ g S I

theorem quadratic_fair (V : Type) [Fintype V] (A : Palette) (hp : p < 1) (M : ℕ) :
    FairTest (V := V) A p (quadraticFund A p M) :=
  fun _ _ _ h hi he => (quadraticFund_step M h hi he hp).le

theorem FairTest.add {g' : Cert V → Cert V → ℝ} (hg : FairTest A p g)
    (hg' : FairTest A p g') : FairTest A p (fun S I => g S I + g' S I) := by
  intro S I i h hi he
  dsimp only
  linarith only [hg h hi he,hg' h hi he]

def Room (A : Palette) (p H : ℝ) (f : Graph V → ℝ) (g : Cert V → Cert V → ℝ)
    (S I : Cert V) := Observed A S I ∧ g S I < H*score A S I p f

theorem Room.next (h : Room A p H f g S I) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : FairTest A p g) (hi : i ∈ I) (he : eligible A (graph A S) i) :
    Room A p H f g S (I.erase i) ∨ Room A p H f g (insert i S) (I.erase i) := by
  have hc := h.2
  rw [score_split A S hi] at hc
  by_cases ht : g S (I.erase i) < H*score A S (I.erase i) p f
  · exact .inl ⟨h.1.miss hi he,ht⟩
  refine .inr ⟨h.1.add hi he,?_⟩
  by_contra! hn
  linarith only [hc,hg h.1 hi he,
    mul_le_mul_of_nonneg_left (not_lt.mp ht) (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left hn hp]

theorem Room.upper (h : Room A p H f g S I) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hh : 0 ≤ H) (hf : ∀ G, f G ≤ 1) : g S I < H := by
  have hu : score A S I p f ≤ 1 :=
    (avg_mono hp hp' (g := fun _ => 1) (fun _ => hf _)).trans (avg_const _ _ _).le
  exact h.2.trans_le (mul_le_of_le_one_right hh hu)

theorem Room.balance (h : Room A p H f (quadraticFund A p M) S I)
    (hp : 0 ≤ p) (hp' : p < 1) (hh : 0 ≤ H) (hf : ∀ G, f G ≤ 1)
    (hm : (graph A S).card ≤ M) (ho : BoundedOdds A p S I) :
    |balanceSum A p S I| < √H := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (square_le_quadraticFund hp hp' hm ho |>.trans_lt
    (h.upper hp hp'.le hh hf))

theorem Room.terminal (h : Room A p H f g S I) (hc : 0 ≤ g S I)
    (hh : 0 ≤ H) (hstop : ¬ ∃ i ∈ I, eligible A (graph A S) i) :
    0 < f (graph A S) := by
  have ht := hc.trans_lt h.2
  rw [score_end hstop] at ht
  exact pos_of_mul_pos_right ht hh

theorem room_initial {V : Type} [Fintype V] {A : Palette} {p H : ℝ} {M : ℕ} {f : Graph V → ℝ}
    (h : 2*M < H*avg (coords V A) p (fun T => f (graph A T))) :
    Room A p H f (quadraticFund A p M) ∅ (coords V A) := by
  refine ⟨.start,?_⟩
  rwa [quadraticFund_start,score_empty]

end Triadic
