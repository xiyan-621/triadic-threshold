import Triadic.Gap

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {p s b R L D : ℝ}

def earlyStop (V : Type) [Fintype V] (D s : ℝ) : ℕ :=
  min (⌊4*D*s^3⌋₊ + 1) (allPairs V).card

theorem earlyStop_le (V : Type) [Fintype V] (hd : 0 < D) (hs : 1 ≤ s) :
    (earlyStop V D s:ℝ) ≤ (4*D+1)*s^3 := by
  have h0 := lt_of_lt_of_le one_pos hs
  apply le_trans (Nat.cast_le.mpr (min_le_left _ _))
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [Nat.floor_le (show 0 ≤ 4*D*s^3 by positivity),one_le_pow₀ hs (n := 3)]

def reached (M : ℕ) (G : Graph V) := flag (M ≤ G.card)

def truncated (V : Type) [Fintype V] (A : Palette) (M : ℕ) (p : ℝ) :=
  avg (coords V A) p (fun T => reached M (graph A T))

def gapError (b s : ℝ) := s^2*exp (-s) + (s^2)^2*exp (-(b*s))

theorem gap_tail (V : Type) [Fintype V] (hk : 2 ≤ A.k)
    (h : GapConstants A b R L D) (t : GapScale A b L D s)
    (hn : 11*s^2/12 ≤ (Fintype.card V:ℝ)) (hn' : (Fintype.card V:ℝ) ≤ s^2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 16*b ≤ p*s) (ht : s^2*exp (-(b*s)) ≤ 1) :
    avg (coords V A) p (fun T => flag (graph A T ≠ allPairs V ∧
      4*D*s^3 < ((graph A T).card:ℝ))) ≤ gapError b s := by
  let F := coords V A
  let f := fun T : Cert V => flag (¬Controlled A p s (graph A T))
  let g := fun T : Cert V => flag (¬Expands b s (graph A T))
  apply le_trans (b := avg F p (fun T => f T + g T))
  · apply avg_mono hp hp'
    intro T
    by_cases hc : Controlled A p s (graph A T)
    · by_cases he : Expands b s (graph A T)
      · have hv := gap_deterministic hk h t hn' hr hc he
        rw [flag_false (fun ⟨miss,big⟩ => (not_lt.mpr (hv.resolve_left miss)) big)]
        exact add_nonneg (flag_nn _) (flag_nn _)
      · unfold g;rw [flag_true he];exact (flag_le _).trans (le_add_of_nonneg_left (flag_nn _))
    · unfold f;rw [flag_true hc];exact (flag_le _).trans (le_add_of_nonneg_right (flag_nn _))
  rw [avg_add]
  exact add_le_add ((controlled_bound V A hp hp' s).trans
    (mul_le_mul_of_nonneg_right hn' (exp_pos _).le))
    (expansion_tail V A hp hp' (one_pos.trans_le t.one) hr hn hn' ht)

theorem truncation_error (V : Type) [Fintype V] (hk : 2 ≤ A.k)
    (h : GapConstants A b R L D) (t : GapScale A b L D s)
    (hn : 11*s^2/12 ≤ (Fintype.card V:ℝ)) (hn' : (Fintype.card V:ℝ) ≤ s^2)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 16*b ≤ p*s) (ht : s^2*exp (-(b*s)) ≤ 1) :
    probability V A p ≤ truncated V A (earlyStop V D s) p ∧
      truncated V A (earlyStop V D s) p - probability V A p ≤ gapError b s := by
  rw [probability_avg,truncated]
  constructor
  · refine avg_mono hp hp' fun T => ?_
    unfold success reached
    by_cases hv : Propagates (V := V) A ↑T
    · rw [graph_iff.mpr hv,flag_true (show earlyStop V D s ≤ (allPairs V).card from min_le_right _ _)]
      exact flag_le _
    · rw [flag_false hv];exact flag_nn _
  rw [← avg_sub]
  refine le_trans (avg_mono hp hp' ?_) (gap_tail V hk h t hn hn' hp hp' hr ht)
  intro T
  unfold success reached
  by_cases hv : graph A T = allPairs V
  · rw [flag_true (graph_iff.mp hv)]
    exact (sub_nonpos.mpr (flag_le _)).trans (flag_nn _)
  by_cases hh : earlyStop V D s ≤ (graph A T).card
  · have hlt : 4*D*s^3 < ((graph A T).card:ℝ) := by
      rcases min_le_iff.mp hh with a|a
      · exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast a)
      · exact False.elim (hv (eq_of_subset_of_card_le (filter_subset _ _) a))
    rw [flag_true (And.intro hv hlt)]
    exact sub_le_self _ (flag_nn _) |>.trans (flag_le _)
  rw [flag_false hh]
  exact (sub_nonpos.mpr (flag_nn _)).trans (flag_nn _)

end Triadic
