import Triadic.Match

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {B X : Finset V} {e : Edge V}
  {G : Graph V} {R : Cert V} {s c H δ : ℝ} {m M D : ℕ}
  (u : BookBudget V A s c H δ M D)

namespace BookBudget
include u

theorem dark_sum (hm : m ≤ M) (l : ℕ) (hr : distinctSpines R)
    (hx : X.card ≤ D) (hx' : support R ⊆ X) (he : e ⊆ X)
    (ha : ∀ r ∈ menu A ∅ (univ \ B), Expansion A B G e r) :
    (∑ r ∈ menu A ∅ (univ \ B), toll (c/s) R e r *
        units A c s m (l + outside X (links e r.1))) ≤
      (1+δ)*units A c s (m+1) l := by
  let I := menu A ∅ (univ \ B)
  let f := fun r => toll (c/s) R e r * units A c s m (l + outside X (links e r.1))
  let J := I.filter fun r => (e,r) ∈ R
  have hn := units_nn A u.rate.le u.pos m l
  have hp := div_nonneg u.rate.le u.pos.le
  have h₁ : ∑ r ∈ J, f r ≤ units A c s m l := by
    calc
      _ ≤ ∑ _ ∈ J, units A c s m l := by
        refine sum_le_sum fun r h => ?_
        have hv := (mem_filter.mp h).2
        unfold f toll
        rw [if_pos hv,one_mul,outside_dark he (matched_sub hx' hv).2,add_zero]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left hn (by exact_mod_cast unique_match hr e I)
  have h₂ : ∑ r ∈ I.filter (fun r => ¬(e,r) ∈ R), f r ≤ δ * units A c s m l := by
    calc
      _ ≤ ∑ r ∈ I.filter (fun r => ¬(e,r) ∈ R), (c/s*units A c s m l)*weightPage s H X r.1 := by
        refine sum_le_sum fun r h => ?_
        obtain ⟨hi,hmiss⟩ := mem_filter.mp h
        unfold f toll
        rw [if_neg hmiss,mul_assoc]
        exact mul_le_mul_of_nonneg_left (u.append_page hm _ (ha r hi) _) hp
      _ ≤ _ := by
        rw [← mul_sum]
        have hw := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun r => ¬(e,r) ∈ R) I)
          (f := fun r => weightPage s H X r.1) (fun _ _ _ => page_nn _ _ _ _)).trans
          (u.uniform_charge B hx)
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hw hp).trans u.internal) hn
  have ht : units A c s m l ≤ units A c s (m+1) l :=
    div_le_div_of_nonneg_right (mass_mono A u.rate.le (Nat.le_succ m) l) (pow_nonneg u.pos.le _)
  change ∑ r ∈ I, f r ≤ _
  rw [← sum_filter_add_sum_filter_not I (fun r => (e,r) ∈ R)]
  apply (add_le_add h₁ h₂).trans
  rw [add_mul,one_mul]
  exact add_le_add ht (mul_le_mul_of_nonneg_left ht u.slack)

theorem light_sum (hm : m ≤ M) (l : ℕ)
    (hx : X.card ≤ D) (hx' : support R ⊆ X) (he : ¬e ⊆ X)
    (ha : ∀ r ∈ menu A ∅ (univ \ B), Expansion A B G e r) :
    (∑ r ∈ menu A ∅ (univ \ B), toll (c/s) R e r *
        units A c s m (l + outside X (links e r.1))) ≤
      (1+δ)*units A c s (m+1) (l+1) := by
  let I := menu A ∅ (univ \ B)
  have hp := div_nonneg u.rate.le u.pos.le
  have hn := units_nn A u.rate.le u.pos m l
  let f := fun r : Choice V => c/s*units A c s m (l+2*r.1.card)
  let g := fun r : Choice V => c/s*units A c s m l*(1/s)*weightPage s H X r.1
  have h₁ : ∑ r ∈ I, f r ≤ units A c s (m+1) (l+1) :=
    option_upper A u.rate.le u.pos ((Nat.cast_le.mpr (card_le_univ _)).trans u.size) m l
  have h₂ : ∑ r ∈ I, g r ≤ δ * units A c s (m+1) (l+1) := by
    unfold g
    rw [← mul_sum,mul_assoc,mul_comm]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left (u.uniform_charge B hx)
      (div_nonneg one_pos.le u.pos.le)).trans u.external)
      (units_seed _ u.rate.le u.pos _ _) (mul_nonneg hp hn) u.slack
  rw [add_mul,one_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have h := ha r hr
  rw [toll,if_neg (fun h => he (matched_sub hx' h).1)]
  by_cases hw : (r.1 ∩ X).Nonempty
  · apply le_add_of_nonneg_of_le (mul_nonneg hp (units_nn A u.rate.le u.pos _ _))
    unfold g
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (u.append_hit hm l h he hw) hp
  · rw [outside_clean h.legal.2.1 h.legal.1 hw]
    exact le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (mul_nonneg hp hn) (div_nonneg one_pos.le u.pos.le)) (page_nn _ _ _ _))

theorem conditioned_step (hm : m ≤ M) (hr : distinctSpines R)
    (hx : X.card ≤ D) (hx' : support R ⊆ X) (he : e ∈ G)
    (ha : ∀ r ∈ menu A ∅ (univ \ B), Expansion A B G e r) :
    (∑ r ∈ menu A ∅ (univ \ B), toll (c/s) R e r *
        units A c s m (outside X (nextG G e r.1))) ≤
      (1+δ)*units A c s (m+1) (outside X G) := by
  rw [outside_erase he]
  rw [sum_congr (g := fun r => toll (c/s) R e r * units A c s m
    (outside X (G.erase e) + outside X (links e r.1))) rfl
    (fun r hr => by rw [(ha r hr).outside_next])]
  by_cases h : e ⊆ X
  · rw [if_pos h,add_zero]
    exact u.dark_sum hm _ hr hx hx' h ha
  · rw [if_neg h]
    exact u.light_sum hm _ hx hx' h ha

end BookBudget
end Triadic
