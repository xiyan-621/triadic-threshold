import Triadic.Excess

/-! Choose exactly two older neighbours of every non-root vertex. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {e₀ : Edge V} {G : Graph V} {b : V → ℕ} {P : V → Finset V}

structure Frame (e₀ : Edge V) (G : Graph V) (b : V → ℕ) (P : V → Finset V)
    : Prop extends Birth e₀ G b where
  sub : ∀ v ∈ pts G \ e₀, P v ⊆ back G b v
  pair : ∀ v ∈ pts G \ e₀, (P v).card = 2

theorem choose_frame (h : Birth e₀ G b) : ∃ P, Frame e₀ G b P := by
  have hP : ∀ v ∈ pts G \ e₀, ∃ p : Finset V, p ⊆ back G b v ∧ p.card = 2 := by
    intro v hv
    obtain ⟨p,hp⟩ := powersetCard_nonempty.mpr (h.base v hv)
    exact ⟨p,mem_powersetCard.mp hp⟩
  choose! P hp hq using hP
  exact ⟨P,h,hp,hq⟩

def frameEdges (e₀ : Edge V) (G : Graph V) (P : V → Finset V) : Graph V :=
  insert e₀ ((pts G \ e₀).biUnion fun v => (P v).image fun x => ({x,v} : Edge V))

namespace Frame

theorem subset (h : Frame e₀ G b P) : frameEdges e₀ G P ⊆ G := by
  intro e he
  rcases mem_insert.mp he with rfl|he
  · exact h.root
  obtain ⟨v,hv,hh⟩ := mem_biUnion.mp he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
  exact (mem_back.mp (h.sub v hv hx)).2

theorem cardinal (h : Frame e₀ G b P) :
    1+2*(pts G \ e₀).card ≤ (frameEdges e₀ G P).card := by
  have h₁ : ∑ v ∈ pts G \ e₀, (P v).card = 2*(pts G \ e₀).card := by
    rw [sum_congr rfl h.pair,sum_const,smul_eq_mul,mul_comm]
  have h₂ : e₀ ∈ frameEdges e₀ G P := mem_insert_self _ _
  have he : 2*(pts G \ e₀).card ≤ ((frameEdges e₀ G P).erase e₀).card := by
    rw [← h₁,← card_sigma]
    apply card_le_card_of_injOn (fun a => ({a.snd,a.fst} : Edge V))
    · intro a ha
      obtain ⟨hv,hx⟩ := mem_sigma.mp ha
      exact mem_erase.mpr ⟨fun H => (mem_sdiff.mp hv).2 (by rw [← H];simp),
        mem_insert_of_mem (mem_biUnion.mpr ⟨_,hv,mem_image.mpr ⟨_,hx,rfl⟩⟩)⟩
    · rintro ⟨v,x⟩ hx ⟨w,y⟩ hy heq
      have ha : b x < b v := (mem_back.mp (h.sub v (mem_sigma.mp hx).1 (mem_sigma.mp hx).2)).1
      have hb : b y < b w := (mem_back.mp (h.sub w (mem_sigma.mp hy).1 (mem_sigma.mp hy).2)).1
      change ({x,v}:Edge V) = {y,w} at heq
      have r : x = y ∨ x = w := by
        have t : x ∈ ({y,w} : Edge V) := by rw [← heq];simp
        simpa using t
      have s : v = y ∨ v = w := by
        have t : v ∈ ({y,w} : Edge V) := by rw [← heq];simp
        simpa using t
      rcases r with hxy|hxw <;> rcases s with hvy|hvw <;> subst_vars <;> first | rfl | omega
  rw [card_erase_of_mem h₂] at he
  have := card_pos.mpr ⟨_,h₂⟩
  omega

theorem oriented (h : Frame e₀ G b P) {x v : V} (hlt : b x < b v)
    (he : ({x,v} : Edge V) ∈ frameEdges e₀ G P) : x ∈ P v := by
  rcases mem_insert.mp he with he|he
  · have ht := h.zero v (by rw [← he];simp)
    omega
  obtain ⟨w,hw,hy⟩ := mem_biUnion.mp he
  obtain ⟨y,hy,eq⟩ := mem_image.mp hy
  have hb := (mem_back.mp (h.sub _ hw hy)).1
  have r : x = y ∨ x = w := by
    have t : x ∈ ({y,w} : Edge V) := by rw [eq];simp
    simpa using t
  have s : v = y ∨ v = w := by
    have t : v ∈ ({y,w} : Edge V) := by rw [eq];simp
    simpa using t
  rcases r with hxy|hxw <;> rcases s with hvy|hvw <;> subst_vars <;> first | assumption | omega

theorem inside (h : Frame e₀ G b P) (X : Finset V) :
    ((frameEdges e₀ G P).filter fun e => e ⊆ X).card ≤ 2*X.card := by
  let f := fun v => if v ∈ pts G \ e₀ then (P v).image fun x => ({x,v} : Edge V)
    else ({e₀} : Graph V)
  have hf : ∀ v ∈ X, (f v).card ≤ 2 := by
    intro v _
    unfold f
    split
    · exact card_image_le.trans (h.pair _ (by assumption)).le
    · simp
  rw [mul_comm]
  apply le_trans (card_le_card ?_) (card_biUnion_le_card_mul X f _ hf)
  intro e he
  obtain ⟨he,hx⟩ := mem_filter.mp he
  rcases mem_insert.mp he with rfl|he
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < e.card by rw [h.two];decide)
    exact mem_biUnion.mpr ⟨v,hx hv,by simp [f,hv]⟩
  obtain ⟨v,hv,hh⟩ := mem_biUnion.mp he
  obtain ⟨x,hxp,rfl⟩ := mem_image.mp hh
  exact mem_biUnion.mpr ⟨v,hx (by simp),by unfold f;rw [if_pos hv];exact hh⟩

end Frame
end Triadic
