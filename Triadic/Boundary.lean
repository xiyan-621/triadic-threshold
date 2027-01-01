import Triadic.Tangency

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine.Tower
variable (s : Tower) {i j : ℕ}

def early (i j : ℕ) := j < s.T i ∧ s.x i j ≤ 2*s.K

theorem complete_count (i : ℕ) :
    (↑(allPairs (s.V i)).card:ℝ) = s.t i^4*(s.t i^4-1)/2 := by
  rw [allPairs,card_powersetCard,card_univ,cast_two_choices,s.card]

theorem capacity (i : ℕ) : (allPairs (s.V i)).card < s.T i := by
  have ht := s.positive i
  have he : (s.T i:ℝ) = (s.t i^4)^2 := by rw [T,Names.horizon,Nat.cast_pow,s.card]
  rw [← Nat.cast_lt (α := ℝ),he,s.complete_count]
  linarith only [sq_nonneg (s.t i^4),pow_pos ht 4]

theorem stall (i : ℕ) : ∃ j < s.T i, s.G i (j+1) = s.G i j := by
  by_contra! h
  have hh : ∀ j ≤ s.T i, j ≤ (s.G i j).card := by
    intro j
    induction j with
    | zero => intro;omega
    | succ j ih =>
      intro hj
      have hs : s.G i j ⊂ s.G i (j+1) := (s.increasing i (Nat.le_succ j)).ssubset_of_ne
        (Ne.symm (h _ hj))
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hj)).trans_lt (card_lt_card hs))
  have hsub : s.G i (s.T i) ⊆ allPairs (s.V i) :=
    fun e he => mem_allPairs.mpr (s.sound i _ e he)
  exact not_le_of_gt (s.capacity i) ((hh _ le_rfl).trans (card_le_card hsub))

theorem upper_restricted (hs : s.side = true) (h : s.safe i j) :
    s.x i j ≤ 2*s.K := by
  obtain ⟨Q,hq,hb⟩ := (s.data i).run.consistent h.2.1 h.2.2
  rw [(s.data i).cost.target,objective,if_pos hs] at hb
  have hh : ((s.G i j).card:ℝ) ≤ Q.card := Nat.cast_le.mpr (card_le_card hq)
  have ht := s.positive i
  rw [x,div_le_iff₀ (by positivity)]
  change (Q.card:ℝ) ≤ s.K*s.t i ^ 6 at hb
  linarith

theorem lower_full (hs : s.side = false) (h : s.safe i (j+1))
    (he : s.G i (j+1) = s.G i j) (hi : 2 ≤ s.t i) :
    two.root < s.x i j := by
  have hb := (s.data i).run.stalled h.2.1 h.2.2 he
  rw [(s.data i).cost.target,objective,if_neg (by simp [hs])] at hb
  have hh : s.G i j = allPairs (s.V i) := he.symm.trans hb
  have ht := s.positive i
  rw [x,hh,s.complete_count,lt_div_iff₀ (by positivity)]
  have ht' : 4 ≤ (s.t i)^2 := by nlinarith
  have hr : 0 < s.t i^4-1-two.root*s.t i^2 := by
    linarith only [mul_lt_mul_of_pos_right xi_bounds.2 (pow_pos ht 2),ht',
      mul_le_mul_of_nonneg_right ht' (sq_nonneg (s.t i))]
  linarith only [mul_pos (pow_pos ht 4) hr]

def safeSteps (i : ℕ) := ∀ j, s.early i j → s.safe i (j+1)

def hit (i j : ℕ) :=
  if s.side then s.x i (j+1) = s.x i j
  else s.x i j ≤ two.root ∧ two.root ≤ s.x i (j+1)

theorem critical_round (hi : 2 ≤ s.t i) (h : s.safeSteps i) :
    ∃ j, s.early i j ∧ s.hit i j := by
  obtain ⟨j,hj,he⟩ := s.stall i
  cases hs : s.side
  · have hb : two.root ≤ 2*s.K := by linarith only [s.big,xi_bounds.2]
    by_contra! hn
    have ht : ∀ k ≤ j, s.x i k ≤ two.root := by
      intro k
      induction k with
      | zero => intro;rw [s.x_zero];exact two.root_pos.le
      | succ k ih =>
        intro hk
        have ha := ih (Nat.le_of_succ_le hk)
        by_contra! hw
        apply hn k ⟨by omega,ha.trans hb⟩
        rw [hit,if_neg (by simp [hs])]
        exact ⟨ha,hw.le⟩
    exact not_le_of_gt (s.lower_full hs (h j ⟨hj,(ht j le_rfl).trans hb⟩) he hi) (ht j le_rfl)
  · have ht : ∀ k ≤ j, s.x i k ≤ 2*s.K := by
      intro k
      induction k with
      | zero => intro;rw [s.x_zero];linarith only [s.big]
      | succ k ih =>
        intro hk
        exact s.upper_restricted hs (h k ⟨by omega,ih (Nat.le_of_succ_le hk)⟩)
    refine ⟨j,⟨hj,ht j le_rfl⟩,?_⟩
    rw [hit,if_pos hs,x,he]
    rfl

end Triadic.Fine.Tower
