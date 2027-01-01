import Triadic.SparseClass

/-! # Substitution increases the credit except for one leaf term -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic.Fine
open Names
variable {R A g h : SetOf} {B D : Edges} {u v a b : ℕ}

def Held (R : SetOf) (D : Edges) (u : ℕ) := u ∈ R ∨ u ∈ pts D

theorem retained (he : ({u,v} : Edge ℕ) ∈ B) (hu : Held R (B.erase {u,v}) u)
    (hd : B.erase {u,v} ⊆ D) :
    pts B \ R ⊆ insert v (pts D \ R) := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
  obtain ⟨e,he',hz'⟩ := mem_pts.mp h₁
  by_cases h : e = {u,v}
  · subst e
    simp at hz'
    rcases hz' with rfl|rfl
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨pts_mono hd (hu.resolve_left h₂),h₂⟩)
    exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_sdiff.mpr ⟨pts_edge (hd (mem_erase.mpr ⟨h,he'⟩)) hz',h₂⟩)

theorem kept_both (he : ({u,v} : Edge ℕ) ∈ B) (hu : Held R (B.erase {u,v}) u)
    (hd : B.erase {u,v} ⊆ D) (hv : Held R D v) : pts B \ R ⊆ pts D \ R := by
  intro z hz
  rcases mem_insert.mp (retained he hu hd hz) with rfl|h
  · exact mem_sdiff.mpr ⟨hv.resolve_left (mem_sdiff.mp hz).2,(mem_sdiff.mp hz).2⟩
  exact h

theorem part_size (hg : g ∈ parts u v) : g.card ≤ 2 := by
  exact (card_le_card (part_sub hg)).trans ((card_insert_le u ({v} : SetOf)).trans (by simp))
theorem part_or (hg : g ∈ parts u v) : v ∈ g ∨ g = {u} := by
  rcases in_parts hg with rfl|rfl|rfl <;> simp

theorem credit_single (he : ({u,v} : Edge ℕ) ∈ B) (hu : Held R (B.erase {u,v}) u)
    (ha : a ∉ pts B) (hr : a ∉ R) (hg : g ∈ parts u v)
    (hv : Held R (B.erase {u,v}) v ∨ g ≠ {u}) :
    credit R B < credit R (B.erase {u,v} ∪ spokes g a) := by
  let D := B.erase {u,v} ∪ spokes g a
  have hd : B.erase {u,v} ⊆ D := subset_union_left
  have ht : Held R D v := by
    rcases hv with hh|hh
    · exact hh.imp_right (fun h => pts_mono hd h)
    exact .inr (pts_mono (show spokes g a ⊆ D from subset_union_right) (by
      rw [spokes_pts (part_ne hg)]; exact mem_insert_of_mem ((part_or hg).resolve_right hh)))
  have h₀ := kept_both he hu hd ht
  have hc : insert a (pts B \ R) ⊆ pts D \ R :=
    insert_subset (mem_sdiff.mpr
      ⟨pts_mono (show spokes g a ⊆ D from subset_union_right) (by
        rw [spokes_pts (part_ne hg)];simp),hr⟩) h₀
  have h₁ := card_le_card hc
  rw [card_insert_of_not_mem (fun hh => ha (mem_sdiff.mp hh).1)] at h₁
  have h₂ := (spokes_card (fun hx => ha (pts_edge he (part_sub hg hx)))).le.trans (part_size hg)
  have he' := card_erase_add_one he
  have h₃ := card_union_le (B.erase {u,v}) (spokes g a)
  change credit R B < credit R D
  unfold credit D at *
  omega

theorem credit_two (he : ({u,v} : Edge ℕ) ∈ B) (hu : Held R (B.erase {u,v}) u)
    (ha : a ∉ pts B) (hb : b ∉ pts B) (hab : a ≠ b) (hra : a ∉ R) (hrb : b ∉ R)
    (hg : g ∈ parts u v) (hh : h ∈ parts u v) :
    credit R B < credit R (B.erase {u,v} ∪ spokes g a ∪ spokes h b) := by
  let D := B.erase {u,v} ∪ spokes g a ∪ spokes h b
  have hd : B.erase {u,v} ⊆ D := subset_union_left.trans subset_union_left
  have hg' : insert a g ⊆ pts D := by
    rw [← spokes_pts (part_ne hg) a]
    exact (pts_mono (show spokes g a ⊆ D from subset_union_right.trans subset_union_left))
  have hh' : insert b h ⊆ pts D := by
    rw [← spokes_pts (part_ne hh) b]
    exact (pts_mono (show spokes h b ⊆ D from subset_union_right))
  let Q := (pts B \ R).erase v
  have hQ : Q ⊆ pts D \ R := fun z hz => (mem_insert.mp
    (retained he hu hd (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
  have aux (T : SetOf) (hT : T ⊆ pts B \ R) (hT' : T ⊆ pts D \ R) :
      T.card + 2 ≤ (pts D \ R).card := by
    have h₀ : insert a (insert b T) ⊆ pts D \ R :=
      insert_subset (mem_sdiff.mpr ⟨hg' (mem_insert_self _ _),hra⟩)
        (insert_subset (mem_sdiff.mpr ⟨hh' (mem_insert_self _ _),hrb⟩) hT')
    have ha' : a ∉ T := fun h => ha (mem_sdiff.mp (hT h)).1
    have hb' : b ∉ T := fun h => hb (mem_sdiff.mp (hT h)).1
    simpa [card_insert_of_not_mem,ha',hb',hab] using card_le_card h₀
  have h₁ := card_erase_add_one he
  have h₂ := card_union_le (B.erase {u,v}) (spokes g a)
  have h₃ := card_union_le (B.erase {u,v} ∪ spokes g a) (spokes h b)
  rw [spokes_card (fun hx => ha (pts_edge he (part_sub hg hx)))] at h₂
  rw [spokes_card (fun hx => hb (pts_edge he (part_sub hh hx)))] at h₃
  change credit R B < credit R D
  unfold credit
  by_cases hh₀ : Held R D v
  · have hc := aux _ Subset.rfl (kept_both he hu hd hh₀)
    have := part_size hg
    have := part_size hh
    unfold D at *
    omega
  have hg₀ := (part_or hg).resolve_left fun h' => hh₀ (.inr (hg' (mem_insert_of_mem h')))
  have hh₁ := (part_or hh).resolve_left fun h' => hh₀ (.inr (hh' (mem_insert_of_mem h')))
  have hc := aux _ (erase_subset _ _) hQ
  have hg₁ : g.card = 1 := by rw [hg₀,card_singleton]
  have hh₂ : h.card = 1 := by rw [hh₁,card_singleton]
  have hq : (pts B \ R).card ≤ Q.card + 1 := by
    by_cases hv : v ∈ pts B \ R
    · exact (card_erase_add_one hv).symm.le
    simp [Q,erase_eq_of_not_mem hv]
  unfold D at *
  unfold Q at hq
  omega

end Triadic.Fine
