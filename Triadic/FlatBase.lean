import Triadic.Cancel

/-! # Removing one edge of a triangle-free graph -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

variable {A : SetOf} {B D : Edges} {e : Edge ℕ} {u v a : ℕ} {b : Bool}

theorem Class.weaken (h : Class ∅ B 3) : Class ∅ B 2 :=
  ⟨h.sound,h.can,.inl ⟨rfl,le_rfl⟩,.inl rfl,by decide,
    fun _ h' he => le_trans (by decide : (2:ℤ) ≤ 3) (h.bound _ h' he)⟩

theorem Class.chord (h : Class ∅ B 3) (huv : u ≠ v) : Class ∅ (insert {u,v} B) 2 := by
  refine ⟨sound_insert_edge h.sound huv,
    h.strong.add (mem_insert_self _ _) (not_mem_empty _),.inl ⟨rfl,le_rfl⟩,.inl rfl,
    by decide,?_⟩
  intro D hd hne
  by_cases he : ({u,v} : Edge ℕ) ∈ D
  · have hsub : D.erase {u,v} ⊆ B := by
      intro e he
      exact (mem_insert.mp (hd (mem_erase.mp he).2)).resolve_left (mem_erase.mp he).1
    by_cases hn : (D.erase {u,v}).Nonempty
    · have hh := h.bound _ hsub hn
      have hp := card_le_card (pts_mono (erase_subset ({u,v} : Edge ℕ) D))
      have hc := card_erase_add_one he
      simp only [credit,sdiff_empty] at *
      omega
    have heq := insert_erase he
    rw [not_nonempty_iff_eq_empty.mp hn] at heq
    rw [← heq,insert_empty_eq,singleton_floor (card_pair huv)]
    decide
  exact h.weaken.bound _ (fun _ ha => (mem_insert.mp (hd ha)).resolve_left
    (ne_of_mem_of_not_mem ha he)) hne

structure Base (A : SetOf) (D : Edges) (u v : ℕ) : Prop where
  dom : pts (insert {u,v} D) ⊆ A
  ok : Class ∅ (insert {u,v} D) 3
  flat : Flat (insert {u,v} D)
  absent : ({u,v} : Edge ℕ) ∉ D
  nonempty : D.Nonempty

theorem Replacement.base (H : Replacement A ∅ B u v 3 b) (hf : Flat B) :
    Base A (without B u v) u v := by
  have he : insert ({u,v} : Edge ℕ) (without B u v) = B := insert_erase H.mem
  have hu : u ∈ pts (without B u v) := H.held.resolve_left (not_mem_empty _)
  obtain ⟨e,he',_⟩ := mem_pts.mp hu
  exact ⟨he.symm ▸ H.dom,he.symm ▸ H.level.toClass,he.symm ▸ hf,
    not_mem_erase _ _,e,he'⟩

namespace Base
variable (p : Base A D u v)
include p
theorem small : Class ∅ D 3 := p.ok.sub (subset_insert _ _)
theorem inside : pts D ⊆ A := (pts_mono (subset_insert _ _)).trans p.dom
theorem cu : u ∈ A := p.dom (left_pt (mem_insert_self _ _))
theorem cv : v ∈ A := p.dom (right_pt (mem_insert_self _ _))
theorem diff : u ≠ v := distinct p.ok.sound (mem_insert_self _ _)

theorem flip : Base A D v u := by
  constructor
  · rw [pair_comm];exact p.dom
  · rw [pair_comm];exact p.ok
  · rw [pair_comm];exact p.flat
  · rw [pair_comm];exact p.absent
  exact p.nonempty

theorem missing (a : ℕ) : ({u,a} : Edge ℕ) ∈ D → ({v,a} : Edge ℕ) ∉ D :=
  fun h₁ h₂ => p.flat _ (mem_insert_self _ _) _ _ rfl a
    (mem_insert_of_mem h₁) (mem_insert_of_mem h₂)

theorem site (he : e ∈ D) : Site A D u v e :=
  ⟨p.inside,p.small.weaken,p.cu,p.cv,p.diff,he,ne_of_mem_of_not_mem he p.absent,
    p.flat _ (mem_insert_of_mem he)⟩

theorem site_full (he : e ∈ D) : Site A (insert {u,v} D) u v e :=
  ⟨p.dom,p.ok.weaken,p.cu,p.cv,p.diff,mem_insert_of_mem he,ne_of_mem_of_not_mem he p.absent,
    by rw [insert_idem]; exact p.flat _ (mem_insert_of_mem he)⟩

end Base
end Triadic.Fine
