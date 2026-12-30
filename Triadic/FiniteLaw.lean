import Triadic.Stopping

/-! Continuity and strict increase of the nontrivial finite propagation law.
A single monotone coupling event gives an explicit lower bound on the gap. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {α V : Type} [Fintype V] {p q : ℝ}

theorem avg_gap (I : Finset α) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (f g : Finset α → ℝ) (hm : ∀ S T, S ⊆ T → f S ≤ g T) :
    (q-p)^I.card * (g I - f ∅) ≤ avg I q g - avg I p f := by
  induction I using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert i I hi ih =>
    let f' := fun S => f (insert i S)
    let g' := fun S => g (insert i S)
    have h₁ : 0 ≤ avg I q g - avg I p f :=
      le_trans (mul_nonneg (pow_nonneg (by linarith) _) (sub_nonneg.mpr (hm _ _ (empty_subset I))))
        (ih f g hm)
    have h₂ : 0 ≤ avg I q g' - avg I p f' := by
      have h' : ∀ S T, S ⊆ T → f' S ≤ g' T :=
        fun S T h => hm _ _ (insert_subset_insert i h)
      exact le_trans (mul_nonneg (pow_nonneg (by linarith) _)
        (sub_nonneg.mpr (h' _ _ (empty_subset I)))) (ih f' g' h')
    have h₃ := ih f g' (fun S T h => hm _ _ (h.trans (subset_insert _ T)))
    rw [card_insert_of_not_mem hi,pow_succ',mul_assoc,avg_insert hi,avg_insert hi]
    refine le_trans (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hpq)) ?_
    change _ ≤ (1-q)*avg I q g + q*avg I q g' - ((1-p)*avg I p f + p*avg I p f')
    linarith only [mul_nonneg (sub_nonneg.mpr hq) h₁,mul_nonneg hp h₂]

theorem continuous_probability (V : Type) [Fintype V] (A : Palette) : Continuous (probability V A) := by
  unfold probability
  apply continuous_finset_sum
  intro S hS
  have hs := mem_powerset.mp (mem_filter.mp hS).1
  simp only [mass,if_pos hs,prod_const]
  exact (continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)

def success (A : Palette) (S : Cert V) := flag (Propagates (V := V) A ↑S)

omit [Fintype V] in
theorem success_mono (A : Palette) (S T : Cert V) (h : S ⊆ T) : success A S ≤ success A T := by
  unfold success
  by_cases hs : Propagates (V := V) A ↑S
  · rw [flag_true (hs.more (coe_subset.mpr h))]
    exact flag_le _
  · rw [flag_false hs]
    exact flag_nn _

theorem success_full (A : Palette) : success (V := V) A (coords V A) = 1 := by
  apply flag_true
  apply propagates_iff.mpr
  intro e he
  have hl : Legal A e (∅,0) := ⟨he,disjoint_empty_right _,by simp,by simp [A.seed]⟩
  exact ⟨1,_,hl,mem_coords.mpr hl,by simp [links]⟩

theorem success_none (A : Palette) (hv : 1 < Fintype.card V) : success (V := V) A ∅ = 0 := by
  apply flag_false
  rintro ⟨d,hd⟩
  obtain ⟨x,y,_,_,hne⟩ := one_lt_card_iff.mp (show 1 < (univ : Finset V).card by simpa)
  exact not_mem_empty _ (hd {x,y} (card_pair hne))

theorem probability_avg (V : Type) [Fintype V] (A : Palette) (p : ℝ) :
    probability V A p = avg (coords V A) p (success A) := by
  unfold success
  rw [avg_flag];rfl

theorem probability_gap (A : Palette) (hv : 1 < Fintype.card V)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    (q-p)^(coords V A).card ≤ probability V A q - probability V A p := by
  have h := avg_gap (coords V A) hp hpq hq _ _ (success_mono A)
  rw [success_full,success_none A hv,sub_zero,mul_one,← probability_avg,← probability_avg] at h
  exact h

theorem probability_strict (A : Palette) (hv : 1 < Fintype.card V) :
    StrictMonoOn (probability V A) (Set.Icc (0:ℝ) 1) := by
  intro p hp q hq hpq
  exact sub_pos.mp (lt_of_lt_of_le (pow_pos (sub_pos.mpr hpq) _)
    (probability_gap A hv hp.1 hpq.le hq.2))

theorem probability_endpoints (A : Palette) (hv : 1 < Fintype.card V) :
    probability V A 0 = 0 ∧ probability V A 1 = 1 := by
  have h := probability_gap A hv (le_refl 0) zero_le_one (le_refl 1)
  rw [sub_zero,one_pow] at h
  have hl := (probability_bounds V A (le_refl 0) zero_le_one).1
  have hu := (probability_bounds V A zero_le_one (le_refl 1)).2
  constructor <;> linarith

theorem quantile_iff (A : Palette) {n : ℕ} (hn : A.k+2 ≤ n)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    p = quantile A u n ↔ probability (Fin (n-A.k)) A p = u := by
  let V := Fin (n-A.k)
  have hv : 1 < Fintype.card V := by rw [Fintype.card_fin];omega
  obtain ⟨h₁,h₂⟩ := probability_endpoints A hv
  obtain ⟨v,hv',hvp⟩ := intermediate_value_Icc zero_le_one (continuous_probability V A).continuousOn
    (show u ∈ Set.Icc (probability V A 0) (probability V A 1) by rw [h₁,h₂];exact hu)
  let D := {s : ℝ | s ∈ Set.Icc (0:ℝ) 1 ∧ u ≤ probability V A s}
  have hm : IsLeast D v := by
    refine ⟨⟨hv',hvp.ge⟩,fun s hs => ?_⟩
    exact le_of_not_gt fun hl => (not_le_of_gt (probability_strict A hv hs.1 hv' hl))
      (hvp.le.trans hs.2)
  have eq : quantile A u n = v := hm.csInf_eq
  rw [eq,← hvp]
  exact ⟨fun h => by rw [h], fun h => (probability_strict A hv).injOn hp hv' h⟩

end Triadic
