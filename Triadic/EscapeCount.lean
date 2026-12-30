import Triadic.Recurrence

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {G H : Graph V}

def neighboursOf (H : Graph V) (e : Edge V) :=
  (univ \ e).filter fun w => ∀ x ∈ e, ({x,w} : Edge V) ∈ H

theorem available_iff {A : Palette} {e : Edge V} {r : Choice V} (he : e.card = 2) :
    r ∈ menu A e (neighboursOf H e) ↔ Legal A e r ∧ links e r.1 ⊆ H := by
  rw [mem_menu he]
  refine and_congr_right fun hl => ⟨?_,?_⟩
  · intro h f hf
    obtain ⟨x,hx,w,hw,rfl⟩ := mem_links.mp hf
    exact (mem_filter.mp (h hw)).2 x hx
  · intro h w hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun he => disjoint_left.mp hl.2.1 he hw⟩,
      fun x hx => h (mem_links.mpr ⟨x,hx,w,hw,rfl⟩)⟩

theorem escape_count (A : Palette) (hg : Sound G) (H : Graph V) :
    (escapes A G H).card =
      ∑ e ∈ G \ H, ∑ j ∈ Icc 0 A.k, (neighboursOf H e).card.choose j * A.colours j := by
  let J := fun e => (menu A e (neighboursOf H e)).image (Prod.mk e)
  have hd : (↑(G \ H) : Set (Edge V)).PairwiseDisjoint J := by
    intro e _ f _ hne
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨r,_,rfl⟩ := mem_image.mp hi
    obtain ⟨s,_,eq⟩ := mem_image.mp hj
    exact hne (Prod.mk.inj eq).1.symm
  have eq : escapes A G H = (G \ H).biUnion J := by
    ext ⟨e,r⟩
    constructor
    · intro h
      obtain ⟨hi,hg',hn,hs⟩ := mem_filter.mp h
      have he : e ∈ G := (mem_filter.mp hi).2
      exact mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨he,hn⟩,
        mem_image.mpr ⟨r,(available_iff (hg e he)).mpr ⟨hg',hs⟩,rfl⟩⟩
    · intro h
      obtain ⟨f,hf,hi⟩ := mem_biUnion.mp h
      obtain ⟨s,hs,he⟩ := mem_image.mp hi
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨hf,hf'⟩ := mem_sdiff.mp hf
      obtain ⟨hh,hl⟩ := (available_iff (hg f hf)).mp hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_coords.mpr hh,hf⟩,hh,hf',hl⟩
  rw [eq,card_biUnion hd]
  refine sum_congr rfl fun e he => ?_
  have hs : neighboursOf H e \ e = neighboursOf H e := by
    ext w
    simp [neighboursOf]
    tauto
  unfold J
  rw [card_image_of_injective _ (by intro x y h;exact (Prod.mk.inj h).2),
    menu,card_biUnion (groups_disjoint _ _ _)]
  exact sum_congr rfl fun j _ => by
    rw [groups,card_product,hs,card_powersetCard,card_range]

end Triadic
