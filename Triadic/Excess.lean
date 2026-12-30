import Triadic.Birth

/-! The excess lemma for acyclic witnesses, with no probabilistic hypotheses. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type}

theorem other_side {e f W : Finset V} {w : V} (he : e.card = 2)
    (hf : f.card = 2) (h : f ⊆ insert w e) (hne : f ≠ e) (hw : w ∈ W) :
    f ∈ links e W := by
  have hh : w ∈ f := by
    by_contra hw'
    apply hne
    apply eq_of_subset_of_card_le _ (by omega)
    intro v hv
    exact (mem_insert.mp (h hv)).resolve_left (by rintro rfl; contradiction)
  have h₁ : (f.erase w).card = 1 := by rw [card_erase_of_mem hh,hf]
  obtain ⟨x,hx⟩ := card_eq_one.mp h₁
  have h₂ : x ∈ f.erase w := by rw [hx];simp
  obtain ⟨hxw,hxf⟩ := mem_erase.mp h₂
  exact mem_links.mpr ⟨x,(mem_insert.mp (h hxf)).resolve_left hxw,w,hw,
    by rw [pair_comm,← hx, insert_erase hh]⟩

structure Derives (G : Graph V) (W : Edge V → Finset V) (time : Edge V → ℕ) : Prop where
  size : Sound G
  disj : ∀ e ∈ G, Disjoint e (W e)
  prev : ∀ e ∈ G, ∀ f ∈ links e (W e), f ∈ G ∧ time f < time e

def triangles (e₀ : Edge V) (G : Graph V) (b : V → ℕ) :=
  (pts G \ e₀).biUnion fun v => ((back G b v).powersetCard 2).image (insert v)

variable {e₀ : Edge V} {G : Graph V} {b : V → ℕ}
    {W : Edge V → Finset V} {time : Edge V → ℕ}

theorem page_mem (h : Birth e₀ G b) (D : Derives G W time)
    {e : Edge V} (he : e ∈ G) {w : V} (hw : w ∈ W e) :
    insert w e ∈ triangles e₀ G b := by
  let T := insert w e
  have hc : T.card = 3 := by
    rw [show T = insert w e from rfl, card_insert_of_not_mem
      (fun H => disjoint_left.mp (D.disj e he) H hw), D.size e he]
  have hg : T ⊆ pts G := by
    apply insert_subset
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [D.size e he]; decide)
      have H := (D.prev e he {x,w} (mem_links.mpr ⟨x,hx,w,hw,rfl⟩)).1
      exact pts_edge H (by simp)
    · exact pts_edge he
  obtain ⟨v,hv,H⟩ := exists_max_image T b (card_pos.mp (by omega))
  have hp : 0 < b v := by
    by_contra! hz
    have sub : T ⊆ e₀ := by
      intro x hx
      by_contra hn
      have := h.pos x (mem_sdiff.mpr ⟨hg hx,hn⟩)
      have := H x hx
      omega
    have := card_le_card sub
    rw [hc,h.two] at this
    contradiction
  have hvm : v ∈ pts G \ e₀ :=
    mem_sdiff.mpr ⟨hg hv,fun h' => hp.ne (h.zero v h').symm⟩
  apply mem_biUnion.mpr
  refine ⟨v, hvm, mem_image.mpr ⟨T.erase v,
    mem_powersetCard.mpr ⟨?_,by rw [card_erase_of_mem hv,hc]⟩,insert_erase hv⟩⟩
  intro x hx
  obtain ⟨hn,hx'⟩ := mem_erase.mp hx
  apply mem_back.mpr
  constructor
  · apply lt_of_le_of_ne (H x hx')
    intro eq
    have hxm : x ∈ pts G \ e₀ := mem_sdiff.mpr ⟨hg hx',
      fun h' => hp.ne ((h.zero x h').symm.trans eq)⟩
    exact hn (h.inj hxm hvm eq)
  · by_cases eq : ({x,v} : Edge V) = e
    · rwa [eq]
    exact (D.prev e he _ (other_side (D.size e he) (card_eq_two.mpr ⟨x,v,hn,rfl⟩)
      (insert_subset hx' (singleton_subset_iff.mpr hv)) eq hw)).1

theorem pages_bound (h : Birth e₀ G b) (D : Derives G W time) :
    (∑ e ∈ G, (W e).card) ≤ (triangles e₀ G b).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun a => insert a.snd a.fst)
  · intro a ha
    exact page_mem h D (mem_sigma.mp ha).1 (mem_sigma.mp ha).2
  · rintro ⟨e,x⟩ hx ⟨f,y⟩ hy heq
    obtain ⟨he,hx⟩ := mem_sigma.mp hx
    obtain ⟨hf,hy⟩ := mem_sigma.mp hy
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

theorem Birth.excess (h : Birth e₀ G b) (D : Derives G W time) :
    ∃ H : ℕ, G.card = 1 + 2 * (pts G \ e₀).card + H ∧
      (∑ e ∈ G, (W e).card) ≤ (pts G \ e₀).card + 2 * H^2 := by
  let T := pts G \ e₀
  let a := fun x => (back G b x).card - 2
  have ha : ∀ x ∈ T, (back G b x).card = 2 + a x := by
    intro x hx
    have := h.base x hx
    unfold a
    omega
  have hg : 2*T.card + ∑ x ∈ T, a x ≤ G.card - 1 := by
    have hh := h.total_back
    rw [sum_congr (s₁ := T) rfl ha, sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at hh
    exact hh
  have hp : 0 < G.card := card_pos.mpr ⟨e₀,h.root⟩
  let H := G.card - (1 + 2*T.card)
  have hH : ∑ x ∈ T, a x ≤ H := by unfold H; omega
  refine ⟨H, by change G.card = 1+2*T.card+H; unfold H; omega, ?_⟩
  calc
    _ ≤ (triangles e₀ G b).card := pages_bound h D
    _ ≤ ∑ x ∈ T, (1 + 2 * (a x)^2) := by
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro x hx
      apply card_image_le.trans
      rw [card_powersetCard, ha x hx, Nat.choose_two_right]
      have hh : 3 * a x ≤ 3 * a x ^ 2 := by
        simpa using Nat.mul_le_mul_left 3
          (Nat.le_self_pow (by decide : 2 ≠ 0) (a x))
      rw [show 2 + a x - 1 = 1 + a x by omega]
      have eq : (2 + a x)*(1 + a x) = 2 + 3 * a x + a x ^ 2 := by ring
      omega
    _ ≤ T.card + 2*H^2 := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((sum_sq_le_sq_sum_of_nonneg
        (fun x (_ : x ∈ T) => Nat.zero_le (a x))).trans (Nat.pow_le_pow_left hH 2))) _

end Triadic
