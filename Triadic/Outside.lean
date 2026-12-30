import Triadic.Marked

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette} {B X W : Finset V} {e : Edge V}
  {r : Choice V} {G : Graph V}

/-- The pending edges not wholly supported on the marked set. -/
def outside (X : Finset V) (G : Graph V) := (G.filter fun e => ¬e ⊆ X).card

theorem outside_le (X : Finset V) (G : Graph V) : outside X G ≤ G.card :=
  card_le_card (filter_subset _ _)

theorem outside_erase (he : e ∈ G) (X : Finset V) :
    outside X G = outside X (G.erase e) + (if e ⊆ X then 0 else 1) := by
  unfold outside
  conv_lhs => rw [← insert_erase he,filter_insert]
  by_cases h : e ⊆ X
  · simp [h]
  · rw [if_pos h,if_neg h,card_insert_of_not_mem (by simp)]

theorem outside_links (hd : Disjoint e W) (he : e.card = 2) :
    2*(W \ X).card ≤ outside X (links e W) := by
  rw [← he,← links_card (hd.mono_right (sdiff_subset (t := X)))]
  apply card_le_card
  intro f hf
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_links.mp hf
  exact mem_filter.mpr ⟨mem_links.mpr ⟨x,hx,w,(mem_sdiff.mp hw).1,rfl⟩,
    fun h => (mem_sdiff.mp hw).2 (h (by simp))⟩

theorem outside_hit (hd : Disjoint e W) (he : e.card = 2)
    (hl : ¬e ⊆ X) (hw : (W ∩ X).Nonempty) :
    2*(W \ X).card+1 ≤ outside X (links e W) := by
  rw [← he,← links_card (hd.mono_right (sdiff_subset (t := X)))]
  apply card_lt_card
  have sub : links e (W \ X) ⊆ (links e W).filter (fun f => ¬f ⊆ X) := by
    intro f hf
    obtain ⟨x,hx,w,hw,rfl⟩ := mem_links.mp hf
    exact mem_filter.mpr ⟨mem_links.mpr ⟨x,hx,w,(mem_sdiff.mp hw).1,rfl⟩,
      fun h => (mem_sdiff.mp hw).2 (h (by simp))⟩
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hl
  obtain ⟨w,hw⟩ := hw
  exact (ssubset_iff_of_subset sub).mpr ⟨{x,w},
    mem_filter.mpr ⟨mem_links.mpr ⟨x,hx,w,(mem_inter.mp hw).1,rfl⟩,fun h => hx' (h (by simp))⟩,
    by
      intro h
      obtain ⟨y,hy,z,hz,eq⟩ := mem_links.mp h
      have hzw := (links_disjoint_pair hd hy (mem_inter.mp hw).1 eq).2
      exact (mem_sdiff.mp hz).2 (hzw.symm ▸ (mem_inter.mp hw).2)⟩

theorem outside_clean (hd : Disjoint e W) (he : e.card = 2) (hw : ¬(W ∩ X).Nonempty) :
    outside X (links e W) = 2*W.card := by
  have hh : W \ X = W := by
    ext x
    exact ⟨fun h => (mem_sdiff.mp h).1,fun h =>
      mem_sdiff.mpr ⟨h,fun g => hw ⟨x,mem_inter.mpr ⟨h,g⟩⟩⟩⟩
  have hl := outside_links (X := X) hd he
  rw [hh] at hl
  exact le_antisymm ((outside_le _ _).trans (by rw [links_card hd,he])) hl

theorem outside_dark (he : e ⊆ X) (hw : W ⊆ X) : outside X (links e W) = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_not_mem.mpr fun f hf => ?_
  obtain ⟨hh,hf⟩ := mem_filter.mp hf
  obtain ⟨x,hx,w,hw',rfl⟩ := mem_links.mp hh
  exact hf (insert_subset (he hx) (singleton_subset_iff.mpr (hw hw')))

theorem Expansion.outside_next (h : Expansion A B G e r) (X : Finset V) :
    outside X (nextG G e r.1) = outside X (G.erase e) + outside X (links e r.1) := by
  unfold outside nextG
  rw [filter_union,card_union_of_disjoint]
  exact (h.freshLinks.mono_left ((filter_subset _ _).trans (erase_subset _ _))).mono_right
    (filter_subset _ _)

theorem outside_empty (G : Graph V) (hs : Sound G) : outside ∅ G = G.card := by
  unfold outside
  rw [filter_true_of_mem]
  intro e he hh
  have := card_le_card hh
  simp [hs e he] at this

end Triadic
