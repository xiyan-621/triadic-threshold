import Triadic.SupportState

noncomputable section
open Finset
open scoped Classical
namespace Triadic.Fine
open Names

theorem in_page {u v a : ℕ} {f : Edge ℕ} (hf : f ∈ page u v a) :
    f ⊆ ({u,v,a} : SetOf) := (pts_edge hf).trans (by rw [page_pts])

theorem page_in {A : SetOf} {u v a : ℕ} (hu : u ∈ A) (hv : v ∈ A) (ha : a ∈ A) :
    pts (page u v a) ⊆ A := by rw [page_pts];exact insert_subset hu (pair_in hv ha)

namespace Support
variable {A R S : SetOf} {B P D : Edges} {n u v a : ℕ}
  {e f : Edge ℕ} (h : Support A R S B P n)
include h

theorem grow (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) (ha : a ∉ A)
    (hd : D ⊆ B) (hr : u ∉ R ∨ v ∉ R) (hw : Wide S (D ∪ page u v a) n) :
    Support (insert a A) R S (D ∪ page u v a) P n := by
  have ha' : a ∉ pts (P ∪ D) := by
    rw [on_union]
    exact fun hx => ha (union_subset (h.pins.trans h.sa) ((pts_mono hd).trans h.active) hx)
  refine ⟨h.rs,h.sa.trans (subset_insert _ _),h.pins,?_,?_,
    sound_join (sound_sub h.sound hd) (page_sound (touch hu ha) (touch hv ha)),?_,hw⟩
  · rw [on_union]
    exact union_subset (((pts_mono hd).trans h.active).trans (subset_insert _ _))
      (page_in (mem_insert_of_mem hu) (mem_insert_of_mem hv) (mem_insert_self _ _))
  · exact disjoint_union_right.mpr ⟨h.dis.mono_right hd,
      page_free (fun hx => ha (h.sa (h.pins hx)))⟩
  rw [← union_assoc]
  exact h.room.imp_right fun hrm =>
    ⟨(hrm.1.sub (union_subset_union (Subset.refl _) hd)).page_add huv (touch hu ha)
      (touch hv ha) ha' (fun hx => ha (h.base hx)) hr,hrm.2⟩

theorem replace (he : ({u,v} : Edge ℕ) ∈ B) (ha : a ∉ A) :
    Support (insert a A) R S (B.erase {u,v} ∪ page u v a) P n :=
  h.grow (h.left he) (h.right he) (distinct h.sound he) ha (erase_subset _ _) (h.roots he)
    (h.wide.replace he (distinct h.sound he) (fun hi => ha (h.active hi)) (fun hi => ha (h.sa hi)))

theorem push (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) (ha : a ∉ A)
    (hr : u ∉ R ∨ v ∉ R) : Support (insert a A) R S (B ∪ page u v a) P n :=
  h.grow hu hv huv ha Subset.rfl hr
    (h.wide.push huv (touch hu ha) (fun hi => ha (h.active hi)) (fun hi => ha (h.sa hi)))

theorem one_chord (e : Edge ℕ) (hf : OpenEdge R (P ∪ B) f) :
    Tame R (P ∪ {f} ∪ B.erase e) := by
  rcases h.room with hr|hh
  · exact .inl hr
  obtain ⟨b,hb,hr⟩ := hf.2
  refine .inr ((hh.1.add hb hr).sub ?_)
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · rcases mem_union.mp ha with ha|ha
    · exact mem_insert_of_mem (mem_union_left _ ha)
    exact mem_insert.mpr (.inl (mem_singleton.mp ha))
  exact mem_insert_of_mem (mem_union_right _ (mem_erase.mp ha).2)

theorem old (he : ({u,v} : Edge ℕ) ∈ B) (ha : a ∈ A) (hf : f ∈ page u v a)
    (ho : OpenEdge R (P ∪ B) f) (hn : 4 < n) :
    Support A R (S ∪ {u,v,a}) (B.erase {u,v}) (P ∪ {f}) (n-4) := by
  have hh : ({u,v,a} : SetOf) ⊆ A := insert_subset (h.left he) (pair_in (h.right he) ha)
  refine ⟨h.rs.trans subset_union_left,union_subset h.sa hh,?_,
    (pts_mono (erase_subset _ _)).trans h.active,?_,sound_sub h.sound (erase_subset _ _),
    .inl (h.room.resolve_right (fun h => not_le.mpr hn h.2)),
    h.wide.pin subset_union_left (erase_subset _ _) ?_ ?_⟩
  · rw [on_union,show pts {f} = f by ext;simp]
    exact union_subset_union h.pins (in_page hf)
  · apply disjoint_union_left.mpr
    exact ⟨h.dis.mono_right (erase_subset _ _),disjoint_singleton_left.mpr
      fun hx => ho.1 (mem_union_right _ (mem_erase.mp hx).2)⟩
  · intro b hb
    obtain ⟨e,he',hb⟩ := mem_pts.mp hb
    have eq : e = {u,v} := by_contra fun h =>
      (mem_sdiff.mp he').2 (mem_erase.mpr ⟨h,(mem_sdiff.mp he').1⟩)
    subst e
    exact mem_union_right _ (by simp at hb ⊢;tauto)
  have hc := card_le_card (show (S ∪ {u,v,a}) \ S ⊆ ({u,v,a} : SetOf) from fun _ hx =>
    (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2)
  have h₁ := card_insert_le u ({v,a} : SetOf)
  have h₂ := card_insert_le v ({a} : SetOf)
  rw [card_singleton] at h₂
  have := card_erase_add_one he
  omega

end Support
end Triadic.Fine
