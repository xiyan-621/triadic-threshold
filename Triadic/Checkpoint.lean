import Triadic.Sweep

/-! # Reading the scalar and rooted estimates at a round boundary -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {p : ℝ} {k : ℕ} {G : Graph V} {b : Plan V} {X : Tape V}

def ControlledRound (b : Plan V) (A : Palette) (p : ℝ) (S I : Cert V) (X : Tape V) :=
  b.openRoom A p S I X ∧ InBox b.l X ∧ BoundedOdds A p S I

theorem current_cheap (h : Current A p S I X k) (hx : InBox b.l X) :
    BoundedOdds A p S I := by
  intro e _ he
  have hh := (hx e k).1
  rw [h e k le_rfl,innovation,if_neg he,neg_le_neg_iff] at hh
  exact hh.trans b.small

theorem Plan.initial_state (h : b.cheap A p) :
    ControlledRound b A p ∅ (coords V A) 0 ∧ Current A p ∅ (coords V A) 0 0 := by
  have hc : Current A p ∅ (coords V A) 0 0 := by
    intro e t ht
    rw [innovation_initial];rfl
  have hx : InBox b.l (0 : Tape V) := fun _ _ => ⟨neg_nonpos.mpr b.pos.le,zero_le_one⟩
  exact ⟨⟨b.start h,hx,current_cheap hc hx⟩,hc⟩

theorem next_box {Y : Tape V} {T J : Cert V} (hp : 0 ≤ p) (hp' : p < 1)
    (hc : Current A p T J Y (k+1)) (hl : Limited A G J)
    (hy : ∀ e, ∀ t ≤ k, Y e t = X e t) (hx : InBox b.l X)
    (ho : ∀ e, odds p (offered A G e).card ≤ b.l) :
    InBox b.l Y := by
  intro e t
  by_cases ht : t ≤ k
  · rw [hy e t ht]; exact hx _ _
  rw [hc e t (by omega),innovation]
  split
  · exact ⟨(neg_nonpos.mpr b.pos.le).trans zero_le_one,le_rfl⟩
  exact ⟨neg_le_neg ((odds_mono hp hp' (card_le_card (hl.sub e))).trans (ho e)),
    (neg_nonpos.mpr (odds_nn hp hp' _)).trans zero_le_one⟩

theorem Plan.total_le (hp : 0 ≤ p) (hp' : p < 1) (h : b.openRoom A p S I X) :
    b.fund A p S I X + b.H * b.extra.price A p S I < b.H := by
  have h' : score A S I p b.payoff ≤ 1 :=
    (avg_mono hp hp'.le (g := fun _ => 1) (fun _ => flag_le _)).trans (avg_const _ _ _).le
  exact h.2.trans_le (mul_le_of_le_one_right b.positive.le h')

theorem Plan.fund_le (hp : 0 ≤ p) (hp' : p < 1) (h : b.openRoom A p S I X) :
    b.fund A p S I X < b.H :=
  lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg b.positive.le (b.extra.nn _ _ _ _)))
    (Plan.total_le hp hp' h)

namespace ControlledRound
variable (h : ControlledRound b A p S I X)
include h

theorem aux_nonneg :
    0 ≤ b.H * ((exp b.r)⁻¹ * commonFund A p S I + b.P X) :=
  mul_nonneg b.positive.le (add_nonneg
    (mul_nonneg (by positivity) (commonFund_nn _ _ _ _)) (b.valid.pos X h.2.1))

theorem price_lt (hp : 0 ≤ p) (hp' : p < 1) (hm : (graph A S).card ≤ b.M) :
    b.extra.price A p S I < 1 := by
  have hn := (sq_nonneg _).trans (square_le_quadraticFund hp hp' hm h.2.2)
  have ht := Plan.total_le hp hp' h.1
  unfold Plan.fund at ht
  apply lt_of_mul_lt_mul_left _ b.positive.le
  rw [mul_one]
  linarith only [hn,ht,h.aux_nonneg]

theorem coarse (hp : 0 ≤ p) (hp' : p < 1) :
    (balanceSum A p S I)^2 < b.H + 2*(graph A S).card := by
  have hf := Plan.fund_le hp hp' h.1
  unfold Plan.fund quadraticFund at hf
  linarith only [hf,square_plus_linear hp hp' h.2.2,h.aux_nonneg,
    Nat.cast_nonneg (α := ℝ) b.M]

theorem scalar (hp : 0 ≤ p) (hp' : p < 1) (hm : (graph A S).card ≤ b.M) :
    |balanceSum A p S I| < √b.H := by
  rw [← sqrt_sq_eq_abs]
  apply sqrt_lt_sqrt (sq_nonneg _)
  have hf := Plan.fund_le hp hp' h.1
  unfold Plan.fund at hf
  linarith only [hf,square_le_quadraticFund hp hp' hm h.2.2,h.aux_nonneg]

theorem tests (hp : 0 ≤ p) (hp' : p < 1) (hm : (graph A S).card ≤ b.M) :
    b.P X < 1 ∧ ∀ x y : V, x ≠ y →
      co (graph A S) x y ≤ 4*b.r + 4*p*pairCost A I (graph A S) x y := by
  have hf := Plan.fund_le hp hp' h.1
  unfold Plan.fund at hf
  have hn := (sq_nonneg _).trans (square_le_quadraticFund hp hp' hm h.2.2)
  have he : (exp b.r)⁻¹ * commonFund A p S I + b.P X < 1 := by
    apply lt_of_mul_lt_mul_left _ b.positive.le
    rw [mul_one]
    linarith only [hn,hf]
  refine ⟨lt_of_le_of_lt (le_add_of_nonneg_left
    (mul_nonneg (inv_nonneg.mpr (exp_pos _).le) (commonFund_nn _ _ _ _))) he,?_⟩
  intro x y hxy
  apply pair_estimate
  refine (commonFund_le hxy _ _ _ _).trans ?_
  rw [← div_le_one (exp_pos _),div_eq_inv_mul]
  linarith only [he,b.valid.pos X h.2.1]

theorem possible (hp : 0 ≤ p) (hp' : p < 1) (hm : (graph A S).card ≤ b.M) :
    0 < score A S I p b.payoff := by
  have hn := (sq_nonneg _).trans (square_le_quadraticFund hp hp' hm h.2.2)
  exact pos_of_mul_pos_right ((add_nonneg (add_nonneg hn h.aux_nonneg)
    (mul_nonneg b.positive.le (b.extra.nn _ _ _ _))).trans_lt h.1.2) b.positive.le

theorem success (hp : 0 ≤ p) (hp' : p < 1) (hm : (graph A S).card ≤ b.M)
    (he : Processed A (graph A S) S I) : b.goal (graph A S) := by
  have hh := h.possible hp hp' hm
  rw [score_end he.stalled,Plan.payoff] at hh
  by_contra hn
  rw [flag_false hn] at hh
  exact lt_irrefl _ hh

end ControlledRound
end Triadic
