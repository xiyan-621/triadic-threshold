import Triadic.Colouring

/-! # Accounting for changes of support in the large-pattern estimate -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic.Fine
open Names

structure Support (A R S : SetOf) (B P : Edges) (n : ℕ) : Prop where
  rs : R ⊆ S
  sa : S ⊆ A
  pins : pts P ⊆ S
  active : pts B ⊆ A
  dis : Disjoint P B
  sound : Sound B
  room : R = ∅ ∨ (Slack R (P ∪ B) ∧ n ≤ 4)
  wide : Wide S B n

namespace Support
variable {A R S : SetOf} {B P D : Edges} {n u v a : ℕ}
  {e : Edge ℕ} (h : Support A R S B P n)
include h

theorem tame : Tame R (P ∪ B) := h.room.imp_right fun x => x.1.can
theorem base : R ⊆ A := h.rs.trans h.sa
theorem left (he : ({u,v} : Edge ℕ) ∈ B) : u ∈ A := h.active (left_pt he)
theorem right (he : ({u,v} : Edge ℕ) ∈ B) : v ∈ A := h.active (right_pt he)
theorem roots (he : ({u,v} : Edge ℕ) ∈ B) : u ∉ R ∨ v ∉ R := by
  rcases h.room with hr|hh
  · simp [hr]
  exact can_touches hh.1.can (mem_union_right P he)

theorem absorb (hd : D ⊆ B) (hc : 2*(pts D \ S).card ≤ D.card) :
    Support A R (S ∪ pts D) (B \ D) (P ∪ D) n := by
  have hu : (P ∪ D) ∪ (B \ D) = P ∪ B := by
    ext e
    simp only [mem_union,mem_sdiff]
    have hh := @hd e
    tauto
  have hh : B \ (B \ D) = D := by
    ext e
    simp only [mem_sdiff]
    have he := @hd e
    tauto
  refine ⟨h.rs.trans subset_union_left,union_subset h.sa ((pts_mono hd).trans h.active),
    ?_,(pts_mono sdiff_subset).trans h.active,?_,sound_sub h.sound sdiff_subset,
    by rw [hu];exact h.room,h.wide.pin subset_union_left sdiff_subset ?_ ?_⟩
  · rw [on_union];exact union_subset_union h.pins Subset.rfl
  · refine disjoint_left.mpr fun e he he' => ?_
    rcases mem_union.mp he with hp|hp
    · exact disjoint_left.mp h.dis hp (mem_sdiff.mp he').1
    exact (mem_sdiff.mp he').2 hp
  · rw [hh];exact subset_union_right
  · rw [show (S ∪ pts D) \ S = pts D \ S by ext;simp;tauto]
    have := card_sdiff_add_card_eq_card hd
    omega

theorem error (he : e ∈ B) (hn : 0 < n) :
    Support A R (S ∪ e) (B.erase e) (P ∪ {e}) (n-1) := by
  have hp : pts {e} = e := by ext;simp
  have hu : P ∪ {e} ∪ B.erase e = P ∪ B := by
    ext f
    by_cases hf : f = e
    · simp [hf,he]
    simp [hf]
  refine ⟨h.rs.trans subset_union_left,union_subset h.sa ((pts_edge he).trans h.active),
    ?_,(pts_mono (erase_subset _ _)).trans h.active,?_,sound_sub h.sound (erase_subset _ _),
    ?_,h.wide.pin subset_union_left (erase_subset _ _) ?_ ?_⟩
  · rw [on_union,hp];exact union_subset_union h.pins Subset.rfl
  · refine disjoint_left.mpr fun f hf hf' => ?_
    rcases mem_union.mp hf with hp|hp
    · exact disjoint_left.mp h.dis hp (mem_erase.mp hf').2
    exact (mem_erase.mp hf').1 (mem_singleton.mp hp)
  · rw [hu];exact h.room.imp_right fun hh => ⟨hh.1,(Nat.sub_le _ _).trans hh.2⟩
  · have hh : B \ B.erase e ⊆ ({e} : Edges) := fun f hf => mem_singleton.mpr
      (by_contra fun h => (mem_sdiff.mp hf).2 (mem_erase.mpr ⟨h,(mem_sdiff.mp hf).1⟩))
    exact (pts_mono hh).trans (by rw [hp];exact subset_union_right)
  · have hc := card_le_card (show (S ∪ e) \ S ⊆ e from fun _ hx =>
      (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2)
    have := h.sound e he
    have := card_erase_add_one he
    omega

end Support
end Triadic.Fine
