import Triadic.NewPage

/-! # Loss-free extension of a signed estimate by a fresh page -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic.Fine
open Names Corners
variable {S : SetOf} {B D : Edges} {w : Edge ℕ → ℕ}
  {n u v a : ℕ} {e : Edge ℕ}

theorem on_union (B D : Edges) : pts (B ∪ D) = pts B ∪ pts D := by
  ext i
  simp only [mem_pts,mem_union]
  constructor
  · rintro ⟨e,(he|he),h⟩
    · exact .inl ⟨e,he,h⟩
    exact .inr ⟨e,he,h⟩
  rintro (⟨e,he,h⟩|⟨e,he,h⟩)
  · exact ⟨e,.inl he,h⟩
  exact ⟨e,.inr he,h⟩

theorem charged_of_orientation (h : Orientation (pts B \ S) B D w) : Charged S D w := by
  refine ⟨h.endpoint,fun e he => (mem_sdiff.mp (h.atFree e he)).2,?_⟩
  intro b
  by_cases hb : b ∈ pts B \ S
  · exact h.cap b hb
  have hf : (D.filter fun e => w e = b) = ∅ :=
    eq_empty_iff_forall_not_mem.mpr fun e he =>
      hb ((mem_filter.mp he).2 ▸ h.atFree e (mem_filter.mp he).1)
  simp [freq_eq,hf]

theorem orient_of_charged (h : Charged S D w) (hd : D ⊆ B) :
    Orientation (pts B \ S) B D w :=
  ⟨hd,fun _ he => mem_sdiff.mpr ⟨pts_edge (hd he) (h.edge _ he),h.free _ he⟩,
    h.edge,fun _ _ => h.cap _⟩

theorem Wide.push (h : Wide S B n) (huv : u ≠ v) (hua : u ≠ a)
    (ha : a ∉ pts B) (har : a ∉ S) : Wide S (B ∪ page u v a) n := by
  obtain ⟨D,w,ho,hg⟩ := h
  have hD : a ∉ pts D := fun he => ha (pts_mono ho.sub he)
  obtain ⟨y,hy,_⟩ := (charged_of_orientation ho).both huv hua hD har
  refine ⟨_,_,orient_of_charged hy (union_subset_union ho.sub Subset.rfl),?_⟩
  have hc : insert a (pts B \ S) ⊆ pts (B ∪ page u v a) \ S := by
    rw [on_union,page_pts]
    intro i hi
    rcases mem_insert.mp hi with rfl|hh
    · simp [har]
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hh).1,(mem_sdiff.mp hh).2⟩
  have hh := card_le_card hc
  rw [card_insert_of_not_mem (fun hi => ha (mem_sdiff.mp hi).1)] at hh
  unfold grade at *
  rw [card_union_of_disjoint (page_free ha),card_union_of_disjoint (page_free hD),
    page_card huv hua]
  omega

theorem Wide.replace (h : Wide S B n) (he : ({u,v} : Edge ℕ) ∈ B) (huv : u ≠ v)
    (ha : a ∉ pts B) (har : a ∉ S) : Wide S (B.erase {u,v} ∪ page u v a) n := by
  have hu : u ∈ pts B := pts_edge he (by simp)
  have hv : v ∈ pts B := pts_edge he (by simp)
  have hua := touch hu ha
  obtain ⟨D,w,ho,hg⟩ := h
  let D' := D.erase {u,v}
  have hd : D' ⊆ B.erase {u,v} := erase_subset_erase _ ho.sub
  have hD : a ∉ pts D' := fun hi => ha (pts_mono ((erase_subset _ _).trans ho.sub) hi)
  have hb : a ∉ pts (B.erase {u,v}) := fun hi => ha (pts_mono (erase_subset _ _) hi)
  obtain ⟨y,hy,_⟩ := ((charged_of_orientation ho).sub (show D' ⊆ D from
    erase_subset _ _)).both huv hua hD har
  refine ⟨_,_,orient_of_charged hy (union_subset_union hd Subset.rfl),?_⟩
  have hc : insert a (pts B \ S) ⊆ pts (B.erase {u,v} ∪ page u v a) \ S := by
    rw [on_union,page_pts]
    intro i hi
    rcases mem_insert.mp hi with rfl|hh
    · simp [har]
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hh
    obtain ⟨e,hb,he⟩ := mem_pts.mp hi
    refine mem_sdiff.mpr ⟨?_,hi'⟩
    by_cases heq : e = {u,v}
    · subst e
      exact mem_union_right _ (by simp at he ⊢;tauto)
    exact mem_union_left _ (pts_edge (mem_erase.mpr ⟨heq,hb⟩) he)
  have hh := card_le_card hc
  rw [card_insert_of_not_mem (fun hi => ha (mem_sdiff.mp hi).1)] at hh
  have hx : D.card ≤ D'.card + 1 := by
    by_cases hy : ({u,v} : Edge ℕ) ∈ D
    · exact (card_erase_add_one hy).symm.le
    simp [D',erase_eq_of_not_mem hy]
  have hy := card_erase_add_one he
  unfold grade at *
  rw [card_union_of_disjoint (page_free hb),card_union_of_disjoint (page_free hD),
    page_card huv hua]
  omega

end Triadic.Fine
