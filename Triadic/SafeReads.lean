import Triadic.AverageBias

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names
namespace Tower
variable (s : Tower) {i j k : ℕ}

theorem safe_past (h : s.safe i k) (hj : j ≤ k) : s.safe i j := by
  refine ⟨hj.trans h.1,?_,(card_le_card (s.increasing i hj)).trans h.2.2⟩
  intro e t
  by_cases ht : t ≤ j
  · rw [(s.data i).run.tape_eq ht,← (s.data i).run.tape_eq (ht.trans hj)]
    exact h.2.1 _ _
  have he : ((s.data i).run.d j).X e t = (s.data i).run.Z j e :=
    ((s.data i).run.d j).current e t (le_of_not_ge ht)
  rw [he,← (s.data i).run.tape_eq hj]
  exact h.2.1 _ _

theorem total_rude (h : s.inside i k) :
    |s.totalError i k| ≤ 2*√(massBound (reserve s.K) s.α+1)/s.t i^2 := by
  have ht := s.positive i
  have hh := (s.data i).run.coarse h
  change (s.data i).run.total k ^ 2 < s.H i + 2*(s.G i k).card at hh
  rw [s.H_eq] at hh
  have hs : s.G i k ⊆ allPairs (s.V i) := fun _ he => mem_allPairs.mpr (s.sound i k _ he)
  have he := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  rw [s.complete_count] at he
  have hh' : s.t i^6 ≤ s.t i^8 := pow_le_pow_right₀ (s.one i) (by decide)
  have ha : |(s.data i).run.total k| ≤ √(massBound (reserve s.K) s.α+1) * s.t i^4 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),sq_abs,mul_pow,
      sq_sqrt (by have := s.mass_pos; positivity)]
    linarith only [hh,he,pow_pos ht 4,mul_le_mul_of_nonneg_left hh' s.mass_pos.le]
  rw [totalError,abs_div,abs_mul,abs_of_pos (pow_pos ht 6),
    abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (s.t i))]

theorem occupied_nn (j : ℕ → ℕ) (i : ℕ) :
    0 ≤ mean (s.occupied j) i := Names.mass_nonneg fun _ _ =>
  mul_nonneg (s.B_nonneg _ _) (mul_nonneg (sq_nonneg _)
    (odds_nn (s.p_nonneg i) (s.p_lt i) _))

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {d : ℤ}

theorem Readable.past (hs : l.Readable J) (hj : l.Below j J) : l.Readable j :=
  (hs.and hj).mono fun _ hi => s.safe_past hi.1 hi.2

theorem Counts.bias (hc : l.Counts J ∅ 2 true d) (hs : l.Readable J) (hd : -4 ≤ d) :
    l.SmallBias J d :=
  fun _ hj => bias_at hs hj (hs.past hj) hc hd

theorem Readable.improved (hs : l.Readable J) (ht : l.ShortTail J) (hp : l.Approx J)
    (hx : l.SmallBias J (-1)) :
    l.SmallBias J (-2) ∧ l.Counts J ∅ 2 true (-4) ∧ l.SmallBias J (-4) := by
  have h₂ := Counts.bias (initial_counts hs ht hp hx) hs (by decide)
  have h₄ : l.Counts J ∅ 2 true (-4) := improved_counts hs ht hp h₂
  exact ⟨h₂,h₄,h₄.bias hs le_rfl⟩

theorem total_coarse (h : ∀ᶠ i in l.L, s.inside i (j i)) :
    l.H (-4) (fun i => s.totalError i (j i)) := by
  apply ((Rate.const (2*√(massBound (reserve s.K) s.α+1))).div_t 2).of_le
  exact h.mono fun i hi => (s.total_rude hi).trans (le_abs_self _)

end Cut
end Triadic.Fine
