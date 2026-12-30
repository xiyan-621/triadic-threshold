import Triadic.Graft

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {B : Finset V}
  {G : Graph V} {s c H δ : ℝ} {m M D : ℕ}
  (u : BookBudget V A s c H δ M D)

namespace BookBudget
include u

theorem empty_family (hb : B.card ≤ D) (m : ℕ) :
    BoundedFamily A B ∅ s c δ m D {∅} := by
  constructor
  · intro T ht
    rw [mem_singleton.mp ht]
    exact ⟨forest_empty _ _,by simp [distinctSpines],by simpa [support] using hb⟩
  · simp only [card_empty,units_nil,mul_one,condMass,sum_singleton,empty_sdiff,pow_zero]
    exact pow_le_one₀ (sub_nonneg.mpr u.small) (sub_le_self _ u.slack)
  · intro R hr X hx hsub
    simp only [condMass,sum_singleton,empty_sdiff,card_empty,pow_zero,outside,filter_empty,
      units_nil,mul_one]
    exact one_le_pow₀ (le_add_of_nonneg_right u.slack)

/-- Simultaneous lower bound and conditional upper bounds for every marked tree. -/
theorem family (hm : m ≤ M) (hs : Sound G) (hv : pts G ⊆ B)
    (hb : B.card + A.k*m ≤ D) :
    ∃ F, BoundedFamily A B G s c δ m D F := by
  induction m generalizing B G with
  | zero =>
    rcases G.eq_empty_or_nonempty with h|h
    · subst G;exact ⟨_,u.empty_family (by omega) _⟩
    refine ⟨∅,by simp,?_,?_⟩
    · have hh := card_pos.mpr h
      simp [units,massZ,condMass,hh.ne']
    · intro R hr X hx hsub
      simpa [condMass] using units_nn A u.rate.le u.pos 0 (outside X G)
  | succ m ih =>
    rcases G.eq_empty_or_nonempty with h|⟨e,he⟩
    · subst G;exact ⟨_,u.empty_family (by omega) _⟩
    let I := menu A ∅ (univ \ B)
    have ha : ∀ r ∈ I, Expansion A B G e r :=
      fun r hr => option_expansion (t := 1) he hs hv (by simpa [options] using hr)
    have recs : ∀ r ∈ I, ∃ F, BoundedFamily A (B ∪ r.1)
        (nextG G e r.1) s c δ m D F := by
      intro r hr
      have hx := ha r hr
      apply ih (by omega) (hx.next_sound hs) hx.next_pts
      rw [card_union_of_disjoint hx.fresh]
      rw [Nat.mul_succ] at hb
      have := hx.legal.2.2.1
      omega
    choose! F hf using recs
    have hg := fun r hr => (hf r hr).good
    have hsum := graft_sum ha hg (c/s)
    have hp := div_nonneg u.rate.le u.pos.le
    refine ⟨graftFamily I e F,?_,?_,?_⟩
    · intro T ht
      obtain ⟨r,hr,hT⟩ := mem_biUnion.mp ht
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hT
      exact (ha r hr).graft_simple (hg r hr Y hy)
    · rw [hsum,pow_succ,mul_assoc]
      have heq : G.card-1+1 = G.card := by have := card_pos.mpr ⟨_,he⟩;omega
      have hl := option_lower A u.rate.le u.pos (u.enough B (by omega)) m (G.card-1)
      rw [heq] at hl
      refine le_trans (mul_le_mul_of_nonneg_left hl (pow_nonneg (sub_nonneg.mpr u.small) m)) ?_
      rw [mul_sum]
      refine sum_le_sum fun r hr => ?_
      have hl := (ha r hr).next_count
      have hh : G.card-1+2*r.1.card = (nextG G e r.1).card := by omega
      rw [hh,mul_left_comm,toll,if_neg (not_mem_empty _)]
      exact mul_le_mul_of_nonneg_left (hf r hr).lower hp
    · intro R hr X hx hsub
      rw [hsum,pow_succ,mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (u.conditioned_step (by omega : m ≤ M) hr hx hsub he ha)
        (pow_nonneg (add_nonneg one_pos.le u.slack) m))
      rw [mul_sum]
      refine sum_le_sum fun r h => ?_
      rw [mul_left_comm ((1+δ)^m)]
      exact mul_le_mul_of_nonneg_left ((hf r h).upper R hr X hx hsub) (toll_nn hp _ _ _)

end BookBudget
end Triadic
