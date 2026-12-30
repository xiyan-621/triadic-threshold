import Triadic.Rows

/-! Counting the trials left unsuccessful at a vertex, without conditioning
on the unknown final graph. The induction is a finite exponential bound. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {p s : ℝ} {I S : Cert V} {x : V}

def potential (A : Palette) (p : ℝ) (x : V) (I : Cert V) (G : Graph V) :=
  exp (p/2 * (remaining A I G x).card - (row G x).card)

theorem one_step_cost (hp : 0 ≤ p) (b : Prop) :
    exp (p/2*flag b) * ((1-p) + p*exp (-flag b)) ≤ 1 := by
  by_cases hb : b
  · rw [flag_true hb,mul_one]
    have h : exp (-1) ≤ 1/2 := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp 1]
    calc
      _ ≤ exp (p/2) * exp (-(p/2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [one_sub_le_exp_neg (p/2)]) (exp_pos _).le
      _ = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  · simp [flag,hb]

theorem potential_erase (A : Palette) (hp : 0 ≤ p) (x : V) (I : Cert V) (i : Trial V)
    (G : Graph V) : potential A p x I G ≤
      exp (p/2 * flag (x ∈ i.1)) * potential A p x (I.erase i) G := by
  unfold potential
  rw [← exp_add,exp_le_exp]
  by_cases h : x ∈ i.1
  · have hc : ((remaining A I G x).card:ℝ) ≤ (remaining A (I.erase i) G x).card+1 :=
      by exact_mod_cast remaining_erase A G I i x
    rw [flag_true h]
    nlinarith
  · rw [remaining_skip A G I h,flag_false h]
    linarith

theorem pay_success {i : Trial V} (h : eligible A (graph A S) i) (x : V) :
    exp (-((row (graph A (insert i S)) x).card:ℝ)) ≤
      exp (-flag (x ∈ i.1)) * exp (-((row (graph A S) x).card:ℝ)) := by
  rw [← exp_add,exp_le_exp]
  by_cases hx : x ∈ i.1
  · have hh : ((row (graph A S) x).card:ℝ) + 1 ≤ (row (graph A (insert i S)) x).card :=
      by exact_mod_cast fires_row h hx
    rw [flag_true hx]; linarith
  · rw [flag_false hx,neg_zero,zero_add,neg_le_neg_iff,Nat.cast_le]
    exact card_le_card (row_mono x (graph_mono A (subset_insert _ _)))

theorem row_moment (A : Palette) (hp : 0 ≤ p) (hp' : p ≤ 1) (x : V) (S I : Cert V) :
    score A S I p (potential A p x I) ≤ exp (-((row (graph A S) x).card:ℝ)) := by
  induction I using Finset.strongInductionOn generalizing S with
  | _ I ih =>
    by_cases h : ∃ i ∈ I, eligible A (graph A S) i
    · obtain ⟨i,hi,he⟩ := h
      let D := exp (p/2 * flag (x ∈ i.1))
      let E := exp (-((row (graph A S) x).card:ℝ))
      let g := potential A p x (I.erase i)
      have h₀ := ih _ (erase_ssubset hi) S
      have h₁ := (ih _ (erase_ssubset hi) (insert i S)).trans (pay_success he x)
      calc
        _ ≤ score A S I p (fun G => D * g G) :=
          score_mono hp hp' (potential_erase A hp x I i)
        _ = D * ((1-p)*score A S (I.erase i) p g +
            p*score A (insert i S) (I.erase i) p g) := by rw [score_mul,score_split A S hi]
        _ ≤ D * ((1-p)*E + p*(exp (-flag (x ∈ i.1))*E)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp'))
            (mul_le_mul_of_nonneg_left h₁ hp)) (exp_pos _).le
        _ = (D*((1-p)+p*exp (-flag (x ∈ i.1))))*E := by ring
        _ ≤ E := mul_le_of_le_one_left (exp_pos _).le (one_step_cost hp _)
    · rw [score_end h,potential,remaining_empty h]
      simp

def Controlled (A : Palette) (p s : ℝ) (G : Graph V) :=
  ∀ x : V, p/2 * (remaining A (coords V A) G x).card ≤ (row G x).card+s

theorem row_tail (A : Palette) (hp : 0 ≤ p) (hp' : p ≤ 1) (x : V) (I : Cert V) (s : ℝ) :
    avg I p (fun T => flag (¬ p/2 * (remaining A I (graph A T) x).card ≤
      (row (graph A T) x).card+s)) ≤ exp (-s) := by
  have h := row_moment A hp hp' x ∅ I
  rw [score_empty] at h
  have h' := h.trans (exp_le_one_iff.mpr (by simp))
  apply le_of_mul_le_mul_left _ (exp_pos s)
  rw [← avg_mul,← exp_add,add_neg_cancel,exp_zero]
  refine le_trans (avg_mono hp hp' ?_) h'
  intro T
  unfold flag potential
  split
  next ht =>
    rw [mul_one,exp_le_exp]
    linarith
  next => rw [mul_zero];exact (exp_pos _).le

theorem controlled_bound (V : Type) [Fintype V] (A : Palette) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s : ℝ) : avg (coords V A) p (fun T => flag (¬ Controlled A p s (graph A T))) ≤
      Fintype.card V * exp (-s) := by
  let Q := fun x (T : Cert V) => ¬ p/2 * (remaining A (coords V A) (graph A T) x).card ≤
    (row (graph A T) x).card+s
  refine le_trans (avg_union_bound hp hp' univ _ Q ?_) ?_
  · intro T ht
    by_contra! h
    exact ht fun x => le_of_not_gt (h x (mem_univ x))
  · simpa [Q] using (sum_le_sum (s := univ) (fun x _ => row_tail A hp hp' x (coords V A) s))

end Triadic
