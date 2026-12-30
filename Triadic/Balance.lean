import Triadic.Forest

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette} {e : Edge V} {r : Choice V}
  {G : Graph V} {B : Finset V} {T R : Cert V}

theorem support_split (D B W : Finset V) (hd : Disjoint B W) :
    (D \ (B ∪ W)).card + (D ∩ W).card = (D \ B).card := by
  have h₁ : (D \ B) \ W = D \ (B ∪ W) := by ext; simp; tauto
  have h₂ : (D \ B) ∩ W = D ∩ W := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hm => disjoint_left.mp hd hm h.2⟩,h.2⟩⟩
  rw [← h₁,← h₂,card_sdiff_add_card_inter]

theorem links_hit {W : Finset V} {x : V} (hx : x ∈ W) : links e {x} ⊆ links e W :=
  links_mono _ (singleton_subset_iff.mpr hx)

theorem links_support {W : Finset V} {x : V}
    (h : links e W ⊆ targets T) (hx : x ∈ W) : e ⊆ support T :=
  fun u hu => in_support (h (mem_links.mpr ⟨u,hu,x,hx,rfl⟩)) (by simp)

namespace Expansion

theorem sub_erase (hT : T ⊆ insert (e,r) R) : T.erase (e,r) ⊆ R := by
  intro t ht
  obtain ⟨hne,ht⟩ := mem_erase.mp ht
  exact (mem_insert.mp (hT ht)).resolve_left hne

theorem removed (h : Expansion A B G e r) (T : Cert V) :
    support (T.erase (e,r)) \ (B ∪ r.1) = support T \ (B ∪ r.1) := by
  ext x
  constructor
  · exact fun hx => mem_sdiff.mpr ⟨support_mono (erase_subset _ _) (mem_sdiff.mp hx).1,
      (mem_sdiff.mp hx).2⟩
  · intro hx
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    obtain ⟨t,ht,hh⟩ := mem_biUnion.mp hu
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨?_,ht⟩,hh⟩,hn⟩
    rintro rfl
    exact hn (union_subset_union h.spine (Subset.refl _) hh)

theorem recovery (h : Expansion A B G e r)
    (F : Forest A (B ∪ r.1) (nextG G e r.1) R) (hT : T ⊆ insert (e,r) R)
    (ht : e ∈ targets T) : (e,r) ∈ T := by
  obtain ⟨t,hm,hh⟩ := mem_image.mp ht
  rcases mem_insert.mp (hT hm) with rfl|hr
  · exact hm
  · exact (h.prior F (mem_image.mpr ⟨_,hr,hh⟩)).elim

theorem count_change (h : Expansion A B G e r)
    (F : Forest A (B ∪ r.1) (nextG G e r.1) R) (hT : T ⊆ insert (e,r) R) :
    T.card + ((G.erase e) ∩ targets (T.erase (e,r))).card =
      (T.erase (e,r)).card + (G ∩ targets T).card := by
  have q : G.erase e ∩ targets (T.erase (e,r)) = (G ∩ targets T).erase e := by
    rw [← erase_inter]
    apply Subset.antisymm (inter_subset_inter (Subset.refl _) (targets_mono (erase_subset _ _)))
    intro f hf
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hf
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h₂
    exact mem_inter.mpr ⟨h₁,mem_image.mpr ⟨t,mem_erase.mpr ⟨fun eq =>
      (mem_erase.mp h₁).1 (congrArg Prod.fst eq),ht⟩,rfl⟩⟩
  rw [q]
  by_cases ht : (e,r) ∈ T
  · have hx : e ∈ G ∩ targets T := mem_inter.mpr ⟨h.root,mem_image.mpr ⟨_,ht,rfl⟩⟩
    rw [card_erase_of_mem ht,card_erase_of_mem hx]
    have := card_pos.mpr ⟨_,hx⟩
    have := card_pos.mpr ⟨_,ht⟩
    omega
  · rw [erase_eq_of_not_mem ht,erase_eq_of_not_mem (show e ∉ G ∩ targets T from
      fun hm => ht (h.recovery F hT (mem_inter.mp hm).2))]

theorem compare (h : Expansion A B G e r)
    (F : Forest A (B ∪ r.1) (nextG G e r.1) R) (hT : T ⊆ insert (e,r) R) :
    T.card ≤ allowance B G T ∧ (T.card = allowance B G T →
      (T.erase (e,r)).card = allowance (B ∪ r.1) (nextG G e r.1) (T.erase (e,r)) ∧
      links e (support T ∩ r.1) ⊆ targets (T.erase (e,r))) := by
  let U := T.erase (e,r)
  have sub : links e r.1 ∩ targets U ⊆ links e (support T ∩ r.1) := by
    intro f hf
    obtain ⟨hl,ht⟩ := mem_inter.mp hf
    obtain ⟨x,hx,w,hw,rfl⟩ := mem_links.mp hl
    exact mem_links.mpr ⟨x,hx,w,mem_inter.mpr
      ⟨in_support (targets_mono (erase_subset _ _) ht) (by simp),hw⟩,rfl⟩
  have cnt : (links e (support T ∩ r.1)).card = 2*(support T ∩ r.1).card := by
    rw [links_card (h.legal.2.1.mono_right inter_subset_right),h.legal.1]
  have c := card_le_card sub
  have q := h.count_change F hT
  have w := support_split (support T) B r.1 h.fresh
  have u := F.bound U (sub_erase hT)
  have d : Disjoint ((G.erase e) ∩ targets U) (links e r.1 ∩ targets U) :=
    h.freshLinks.mono (inter_subset_left.trans (erase_subset _ _)) inter_subset_left
  change T.card + ((G.erase e) ∩ targets U).card = U.card + (G ∩ targets T).card at q
  change _ ∧ (_ → U.card = allowance _ _ U ∧ _)
  unfold allowance nextG at *
  rw [union_inter_distrib_right, card_union_of_disjoint d, show support U \ (B ∪ r.1) =
    support T \ (B ∪ r.1) from h.removed T] at u ⊢
  refine ⟨by omega,fun ht => ⟨by omega,?_⟩⟩
  rw [← eq_of_subset_of_card_le sub (by omega)]
  exact inter_subset_right

theorem balanced (h : Expansion A B G e r)
    (F : Forest A (B ∪ r.1) (nextG G e r.1) R) :
    Balanced B G (insert (e,r) R) := by
  refine ⟨?_,fun _ ht => (h.compare F ht).1,?_,?_⟩
  · have split := support_split (support (insert (e,r) R)) B r.1 h.fresh
    have hr := h.removed (insert (e,r) R)
    rw [erase_insert (h.fresh_not_mem F)] at hr
    rw [← hr, inter_eq_right.mpr (show r.1 ⊆ support (insert (e,r) R) by
      rw [insert_support]; exact subset_union_right.trans subset_union_left)] at split
    rw [card_insert_of_not_mem (h.fresh_not_mem F)]
    have := h.next_count
    have := F.all
    omega
  · intro T ht eq hn
    obtain ⟨hm,hL⟩ := (h.compare F ht).2 eq
    by_cases he : (e,r) ∈ T
    · exact ⟨e,h.root,in_support (mem_image.mpr ⟨_,he,rfl⟩)⟩
    have hn' : (T.erase (e,r)).Nonempty := by rwa [erase_eq_of_not_mem he]
    obtain ⟨g,hg,hs⟩ := F.touches _ (sub_erase ht) hm hn'
    have sub : support (T.erase (e,r)) ⊆ support T := support_mono (erase_subset _ _)
    rcases mem_union.mp hg with a|a
    · exact ⟨g,(mem_erase.mp a).2, hs.trans sub⟩
    obtain ⟨x,hx,w,hw,rfl⟩ := mem_links.mp a
    have hw' : w ∈ support T ∩ r.1 := mem_inter.mpr ⟨sub (hs (by simp)),hw⟩
    exact ⟨e,h.root,(links_support hL hw').trans sub⟩
  · intro T ht eq sub
    obtain ⟨hm,hL⟩ := (h.compare F ht).2 eq
    have ht₀ := h.recovery F ht (sub h.root)
    have hs : r.1 ⊆ support T :=
      fun x hx => mem_biUnion.mpr ⟨_,ht₀,mem_union_right _ hx⟩
    rw [inter_eq_right.mpr hs] at hL
    have ha : nextG G e r.1 ⊆ targets (T.erase (e,r)) := by
      apply union_subset _ hL
      intro a hh
      obtain ⟨ha,hg⟩ := mem_erase.mp hh
      obtain ⟨t,ht,rfl⟩ := mem_image.mp (sub hg)
      exact mem_image.mpr ⟨t,mem_erase.mpr ⟨fun h => ha (congrArg Prod.fst h),ht⟩,rfl⟩
    have hh := F.total _ (sub_erase ht) hm ha
    rw [← hh,insert_erase ht₀]

theorem graft (h : Expansion A B G e r)
    (F : Forest A (B ∪ r.1) (nextG G e r.1) R) :
    Forest A B G (insert (e,r) R) := by
  have g : ∀ x ∈ targets (insert (e,r) R), x ⊆ B ∪ r.1 →
      x ∈ G ∨ x ∈ links e r.1 := by
    intro x hx hh
    rw [insert_targets] at hx
    rcases mem_insert.mp hx with rfl|hx
    · exact .inl h.root
    rcases mem_union.mp (F.fixed x hx hh) with a|a
    · exact .inl (mem_erase.mp a).2
    · exact .inr a
  refine ⟨h.balanced F,?_,?_,?_,?_,?_⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl|h'
    · exact h.legal
    · exact F.valid t h'
  · intro ω hw f hf
    have H := F.sufficient ω (Set.Subset.trans (coe_subset.mpr (subset_insert _ _)) hw)
    by_cases eq : f = e
    · subst f
      exact Obtained.grow h.legal (hw (mem_insert_self _ _))
        (fun y hy => H y (mem_union_right _ hy))
    · exact H f (mem_union_left _ (mem_erase.mpr ⟨eq,hf⟩))
  · rw [insert_targets]
    intro f hf
    by_cases eq : f = e
    · exact mem_insert.mpr (.inl eq)
    · exact mem_insert.mpr (.inr (F.covers (mem_union_left _ (mem_erase.mpr ⟨eq,hf⟩))))
  · intro f hf hsub
    rcases g f hf (hsub.trans subset_union_left) with a|a
    · exact a
    obtain ⟨x,hx,w,hw,rfl⟩ := mem_links.mp a
    exact (disjoint_left.mp h.fresh (hsub (by simp)) hw).elim
  · intro E hc hsub he x hx all
    by_cases hw : x ∈ r.1
    · apply he
      have hs : E ⊆ e := by
        intro v hv
        have q := all (mem_links.mpr ⟨v,hv,x,mem_singleton_self x,rfl⟩)
        have sub : ({v,x} : Edge V) ⊆ B ∪ r.1 :=
          insert_subset (mem_union_left _ (hsub hv)) (singleton_subset_iff.mpr (mem_union_right _ hw))
        rcases g _ q sub with a|a
        · exact (hx (h.vertices (pts_edge a (by simp)))).elim
        obtain ⟨u,hu,w,hw',eq⟩ := mem_links.mp a
        exact (links_disjoint_pair h.fresh (hsub hv) hw' eq.symm).1.symm ▸ hu
      exact eq_of_subset_of_card_le hs (h.legal.1.trans hc.symm).le ▸ h.root
    · have notin : E ∉ nextG G e r.1 := by
        intro h'
        rcases mem_union.mp h' with m|m
        · exact he (mem_erase.mp m).2
        obtain ⟨u,hu,w,hw',rfl⟩ := mem_links.mp m
        exact disjoint_left.mp h.fresh (hsub (by simp)) hw'
      apply F.avoid E hc (hsub.trans subset_union_left) notin x (by simp [hx,hw])
      intro f hf
      have ht := all hf
      rw [insert_targets] at ht
      apply (mem_insert.mp ht).resolve_left
      intro eq
      obtain ⟨u,_,w,hw',rfl⟩ := mem_links.mp hf
      have hwx := mem_singleton.mp hw'
      exact hx (h.spine (by rw [← eq,← hwx];simp))

end Expansion
end Triadic
