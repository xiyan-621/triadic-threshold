import Triadic.Frame

/-! A linear bound for reused pages. The older pair either touches one of the
two designated parents or the spine itself has to be internal to the other
older neighbours, unless the spine is outside the frame. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {e₀ : Edge V} {G : Graph V} {b : V → ℕ} {P : V → Finset V}
    {W : Edge V → Finset V} {time : Edge V → ℕ}

def framePairs (e₀ : Edge V) (G : Graph V) (b : V → ℕ) (P : V → Finset V) (v : V) :=
  let X := back G b v \ P v
  {P v} ∪ links (P v) X ∪ ((frameEdges e₀ G P).filter fun e => e ⊆ X)

theorem framePairs_count (h : Frame e₀ G b P) (v : V) (hv : v ∈ pts G \ e₀) :
    (framePairs e₀ G b P v).card ≤ 1+4*(back G b v \ P v).card := by
  let X := back G b v \ P v
  have hd : Disjoint (P v) X := disjoint_sdiff_self_right
  refine card_union_le _ _ |>.trans ?_
  have he := card_union_le ({P v} : Graph V) (links (P v) X)
  rw [card_singleton,links_card hd,h.pair v hv] at he
  exact (Nat.add_le_add he (h.inside X)).trans (by unfold X;omega)

theorem framePairs_cover (h : Frame e₀ G b P) (D : Derives G W time)
    {e : Edge V} (he : e ∈ frameEdges e₀ G P) {w : V}
    {v : V} (hv : v ∈ pts G \ e₀) {t : Edge V} (ht : t ∈ (back G b v).powersetCard 2)
    (eq : insert v t = insert w e) : t ∈ framePairs e₀ G b P v := by
  obtain ⟨ht,ht'⟩ := mem_powersetCard.mp ht
  unfold framePairs
  dsimp only
  by_cases hx : t ⊆ P v
  · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr
      (eq_of_subset_of_card_le hx (by rw [ht',h.pair v hv]))))
  by_cases hy : t ⊆ back G b v \ P v
  · have he' : e ⊆ insert v t := by rw [eq];exact subset_insert _ _
    have hvt : v ∉ e := by
      intro hve
      have hc : (e.erase v).card = 1 := by rw [card_erase_of_mem hve,D.size e (h.subset he)]
      obtain ⟨x,hex⟩ := card_eq_one.mp hc
      have hm := mem_erase.mp (show x ∈ e.erase v by rw [hex];simp)
      obtain ⟨hb,hn⟩ := mem_sdiff.mp (hy ((mem_insert.mp (he' hm.2)).resolve_left hm.1))
      exact hn (h.oriented (mem_back.mp hb).1 (by rw [pair_comm,← hex,insert_erase hve];exact he))
    have het : e ⊆ t := fun z hz =>
      (mem_insert.mp (he' hz)).resolve_left (by rintro rfl;contradiction)
    have eq' := eq_of_subset_of_card_le het (by rw [ht',D.size e (h.subset he)])
    exact mem_union_right _ (mem_filter.mpr ⟨eq' ▸ he,hy⟩)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hx
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hy
  have hyp : y ∈ P v := by by_contra hp;exact hy' (mem_sdiff.mpr ⟨ht hy,hp⟩)
  have hne : y ≠ x := fun hh => hx' (hh ▸ hyp)
  exact mem_union_left _ (mem_union_right _ (mem_links.mpr ⟨y,hyp,x,mem_sdiff.mpr ⟨ht hx,hx'⟩,
    eq_of_subset_of_card_le (insert_subset hy (singleton_subset_iff.mpr hx))
      (by rw [card_pair hne,ht'])⟩))

theorem frame_pages (h : Frame e₀ G b P) (D : Derives G W time) :
    ∑ e ∈ frameEdges e₀ G P, (W e).card ≤
      ∑ v ∈ pts G \ e₀, (1+4*(back G b v \ P v).card) := by
  let J := (pts G \ e₀).biUnion fun v => (framePairs e₀ G b P v).image (insert v)
  apply le_trans (b := J.card)
  · rw [← card_sigma]
    apply card_le_card_of_injOn (fun a => insert a.snd a.fst)
    · intro a ha
      obtain ⟨he,hw⟩ := mem_sigma.mp ha
      obtain ⟨v,hv,hvt⟩ := mem_biUnion.mp (page_mem h.toBirth D (h.subset he) hw)
      obtain ⟨t,ht,htr⟩ := mem_image.mp hvt
      exact mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨t,framePairs_cover h D he hv ht htr,htr⟩⟩
    · rintro ⟨e,x⟩ hx ⟨f,y⟩ hy heq
      obtain ⟨he,hx⟩ := mem_sigma.mp hx
      obtain ⟨hf,hy⟩ := mem_sigma.mp hy
      have he := h.subset he
      have hf := h.subset hf
      change insert x e = insert y f at heq
      by_cases ef : e = f
      · subst f
        have hxe : x ∉ e := fun H => disjoint_left.mp (D.disj e he) H hx
        have hxy : x = y := (mem_insert.mp (heq ▸ mem_insert_self x e : x ∈ insert y e)).resolve_right hxe
        subst y
        rfl
      · have t₁ := (D.prev e he f (other_side (D.size e he) (D.size f hf)
          (by rw [heq]; exact subset_insert _ _) (Ne.symm ef) hx)).2
        have t₂ := (D.prev f hf e (other_side (D.size f hf) (D.size e he)
          (by rw [← heq]; exact subset_insert _ _) ef hy)).2
        omega
  exact card_biUnion_le.trans (sum_le_sum fun v hv => card_image_le.trans (framePairs_count h v hv))

theorem Birth.linear_excess (h : Birth e₀ G b) (D : Derives G W time)
    {k : ℕ} (hc : ∀ e ∈ G, (W e).card ≤ k) :
    ∃ H : ℕ, G.card = 1 + 2 * (pts G \ e₀).card + H ∧
      (∑ e ∈ G, (W e).card) ≤ (pts G \ e₀).card + (k+4)*H := by
  obtain ⟨P,hp⟩ := choose_frame h
  let T := pts G \ e₀
  let a := fun v => (back G b v \ P v).card
  have ha : ∀ v ∈ T, (back G b v).card = 2 + a v := by
    intro v hv
    exact (card_sdiff_add_card_eq_card (hp.sub v hv)).symm.trans (by rw [hp.pair v hv,add_comm])
  have hg : 2*T.card + ∑ v ∈ T, a v ≤ G.card - 1 := by
    have hh := h.total_back
    rw [sum_congr (s₁ := T) rfl ha, sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at hh
    exact hh
  let H := G.card - (1 + 2*T.card)
  have hH : ∑ v ∈ T, a v ≤ H := by unfold H; omega
  have h₀ := hp.cardinal
  have h₁ := card_sdiff_add_card_eq_card hp.subset
  have h₂ : (G \ frameEdges e₀ G P).card ≤ H := by unfold H T;omega
  refine ⟨H,by unfold H T;omega,?_⟩
  rw [← sum_sdiff hp.subset]
  have h₃ := sum_le_card_nsmul (G \ frameEdges e₀ G P) (fun e => (W e).card) k
    (fun e he => hc e (mem_sdiff.mp he).1)
  rw [smul_eq_mul,mul_comm] at h₃
  have h₄ := frame_pages hp D
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum] at h₄
  have h₅ := h₃.trans (Nat.mul_le_mul_left _ h₂)
  change _ ≤ T.card + 4*∑ v ∈ T, a v at h₄
  rw [add_mul]
  change _ ≤ T.card + _
  omega

end Triadic
