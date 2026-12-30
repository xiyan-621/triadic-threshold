import Triadic.Average
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Linear expectation, disjoint coordinates, and coupling by union. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {α β : Type} {I J K : Finset α} {p q : ℝ}

theorem avg_insert {i : α} (hi : i ∉ I) (p : ℝ) (f : Finset α → ℝ) :
    avg (insert i I) p f = (1-p)*avg I p f + p*avg I p (fun S => f (insert i S)) := by
  unfold avg
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro S hS
    have hs := mem_powerset.mp hS
    have hn : i ∉ S := fun h => hi (hs h)
    rw [mass,if_pos (hs.trans (subset_insert _ _)),mass,if_pos hs,
      insert_sdiff_of_not_mem I hn,prod_insert (fun h => hi (mem_sdiff.mp h).1)]
    ring
  · apply sum_congr rfl
    intro S hS
    have hs := mem_powerset.mp hS
    have hn : i ∉ S := fun h => hi (hs h)
    rw [mass,if_pos (insert_subset_insert i hs),mass,if_pos hs,insert_sdiff_insert,
      sdiff_insert_of_not_mem hi,prod_insert hn]
    ring

@[simp] theorem avg_empty (p : ℝ) (f : Finset α → ℝ) : avg ∅ p f = f ∅ := by
  simp [avg,mass]

def Depends (J : Finset α) (f : Finset α → ℝ) :=
  ∀ S T : Finset α, (∀ i ∈ J, i ∈ S ↔ i ∈ T) → f S = f T

namespace Depends
variable {f g : Finset α → ℝ}
theorem ignore (h : Depends J f) {i : α} (hi : i ∉ J) : (fun S => f (insert i S)) = f := by
  funext S
  apply h
  intro x hx
  rw [mem_insert, or_iff_right (show x ≠ i from fun hh => hi (hh ▸ hx))]

theorem fix_bit (h : Depends J f) (i : α) : Depends J (fun S => f (insert i S)) := by
  intro S T hm
  apply h
  intro x hx
  rw [mem_insert,mem_insert,hm x hx]

theorem restrict (h : Depends J f) (sub : J ⊆ I) (p : ℝ) : avg I p f = avg J p f := by
  have aux (D : Finset α) (hd : Disjoint D J) : avg (D ∪ J) p f = avg J p f := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      obtain ⟨hn,hd⟩ := disjoint_insert_left.mp hd
      rw [insert_union,avg_insert (by simp [hi,hn]),h.ignore hn,ih hd]
      ring
  rw [← sdiff_union_of_subset sub]
  exact aux _ (by exact disjoint_left.mpr fun _ hs => (mem_sdiff.mp hs).2)

theorem factor (h : Depends J f) (hg : Depends K g) (d : Disjoint J K) (I : Finset α)
    (p : ℝ) : avg I p (fun S => f S * g S) = avg I p f * avg I p g := by
  induction I using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert i I hi ih =>
    rw [avg_insert hi, avg_insert hi p f,avg_insert hi p g,ih h hg]
    have hh := ih (h.fix_bit i) (hg.fix_bit i)
    rw [hh]
    by_cases ht : i ∈ J
    · rw [hg.ignore (disjoint_left.mp d ht)]; ring
    · rw [h.ignore ht];ring

theorem joint_prod (U : Finset β) (F : β → Finset α → ℝ) (D : β → Finset α)
    (hf : ∀ i ∈ U, Depends (D i) (F i)) (hd : (↑U : Set β).PairwiseDisjoint D)
    (I : Finset α) (p : ℝ) :
    avg I p (fun S => ∏ i ∈ U, F i S) = ∏ i ∈ U, avg I p (F i) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    have h₁ : ∀ j ∈ U, Depends (D j) (F j) := fun j hj => hf j (mem_insert_of_mem hj)
    have hi' := mem_insert_self i U
    have h₂ : Depends (U.biUnion D) (fun S => ∏ j ∈ U, F j S) := by
      intro S T hs
      exact prod_congr rfl fun j hj => h₁ j hj S T fun a ha =>
        hs a (mem_biUnion.mpr ⟨j,hj,ha⟩)
    have h₃ : Disjoint (D i) (U.biUnion D) := by
      apply disjoint_left.mpr
      intro x hx hh
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hh
      exact disjoint_left.mp (hd hi' (mem_insert_of_mem hj) (by rintro rfl;contradiction)) hx hj'
    simp only [prod_insert hi]
    rw [(hf i hi').factor h₂ h₃,ih h₁ (fun _ h₁ _ h₂ => hd (mem_insert_of_mem h₁) (mem_insert_of_mem h₂))]
end Depends
end Triadic
