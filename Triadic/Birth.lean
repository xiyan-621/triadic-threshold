import Triadic.Geometry

/-! Reverse exploration. Every ordinary vertex outside the root contributes
two edges back to older vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic

variable {V : Type}

def back (G : Graph V) (b : V → ℕ) (v : V) :=
  (pts G).filter fun x => b x < b v ∧ ({x,v} : Edge V) ∈ G

@[simp] theorem mem_back {G : Graph V} {b : V → ℕ} {v x : V} :
    x ∈ back G b v ↔ b x < b v ∧ ({x,v} : Edge V) ∈ G := by
  simp only [back,mem_filter]
  exact and_iff_right_of_imp fun h => pts_edge h.2 (by simp)

structure Birth (e₀ : Edge V) (G : Graph V) (b : V → ℕ) : Prop where
  root : e₀ ∈ G
  two : e₀.card = 2
  zero : ∀ v ∈ e₀, b v = 0
  pos : ∀ v ∈ pts G \ e₀, 0 < b v
  inj : Set.InjOn b (↑(pts G \ e₀) : Set V)
  base : ∀ v ∈ pts G \ e₀, 2 ≤ (back G b v).card

theorem birth_start {e : Edge V} (he : e.card = 2) : Birth e {e} (fun _ => 0) := by
  have q : pts ({e} : Graph V) = e := by ext; simp
  constructor
  · simp
  · exact he
  · simp
  · simp [q]
  · simp [q]
  · simp [q]

namespace Birth
variable {e₀ e : Edge V} {G : Graph V} {b : V → ℕ}

theorem grow [Fintype V] (h : Birth e₀ G b) (he : e ∈ G) (hc : e.card = 2) (W : Finset V) :
    ∃ b', Birth e₀ (G ∪ links e W) b' := by
  let q := (pts G).sup b
  let f := Fintype.equivFin V
  let g := fun v => if v ∈ pts G then b v else q + 1 + (f v).val
  have eq : ∀ v ∈ pts G, g v = b v := fun v hv => if_pos hv
  have le : ∀ v ∈ pts G, g v ≤ q := fun v hv =>
    (eq v hv).le.trans (le_sup (f := b) hv)
  have gt : ∀ v ∉ pts G, q < g v := by
    intro v hv
    simp only [g,if_neg hv]
    omega
  have hsub : pts G ⊆ pts (G ∪ links e W) := pts_mono subset_union_left
  refine ⟨g,mem_union.mpr (.inl h.root),h.two,?_,?_,?_,?_⟩
  · exact fun v hv => (eq v (pts_edge h.root hv)).trans (h.zero v hv)
  · intro v hv
    by_cases hy : v ∈ pts G
    · rw [eq v hy]
      exact h.pos v (mem_sdiff.mpr ⟨hy,(mem_sdiff.mp hv).2⟩)
    · exact lt_of_le_of_lt (Nat.zero_le q) (gt v hy)
  · intro x hx y hy heq
    by_cases u : x ∈ pts G <;> by_cases v : y ∈ pts G
    · apply h.inj (mem_sdiff.mpr ⟨u,(mem_sdiff.mp hx).2⟩)
        (mem_sdiff.mpr ⟨v,(mem_sdiff.mp hy).2⟩)
      rwa [← eq x u,← eq y v]
    · exact ((lt_of_le_of_lt (le x u) (gt y v)).ne heq).elim
    · exact ((lt_of_le_of_lt (le y v) (gt x u)).ne heq.symm).elim
    · simp only [g,if_neg u,if_neg v,Nat.add_left_cancel_iff] at heq
      exact f.injective (Fin.ext heq)
  · intro v hv
    by_cases u : v ∈ pts G
    · apply le_trans (h.base v (mem_sdiff.mpr ⟨u,(mem_sdiff.mp hv).2⟩))
      apply card_le_card
      intro x hx
      obtain ⟨lt,hh⟩ := mem_back.mp hx
      rw [mem_back,eq x (pts_edge hh (by simp)),eq v u]
      exact ⟨lt,mem_union.mpr (.inl hh)⟩
    · have hv' := (mem_sdiff.mp hv).1
      rw [links_pts he hc,mem_union] at hv'
      apply hc.ge.trans
      apply card_le_card
      intro x hx
      exact mem_back.mpr ⟨lt_of_le_of_lt (le x (pts_edge he hx)) (gt v u),
        mem_union.mpr (.inr (mem_links.mpr ⟨x,hx,v,hv'.resolve_left u,rfl⟩))⟩

theorem total_back (h : Birth e₀ G b) :
    (∑ v ∈ pts G \ e₀, (back G b v).card) ≤ G.card - 1 := by
  rw [← card_erase_of_mem h.root, ← card_sigma]
  apply card_le_card_of_injOn (fun a => ({a.snd,a.fst} : Edge V))
  · intro a ha
    obtain ⟨hv,hx⟩ := mem_sigma.mp ha
    exact mem_erase.mpr ⟨fun H => (h.pos _ hv).ne (h.zero _ (by rw [← H];simp)).symm,
      (mem_back.mp hx).2⟩
  · rintro ⟨v,x⟩ hx ⟨w,y⟩ hy heq
    have h₁ : b x < b v := (mem_back.mp (mem_sigma.mp hx).2).1
    have h₂ : b y < b w := (mem_back.mp (mem_sigma.mp hy).2).1
    change ({x,v}:Edge V) = {y,w} at heq
    have r : x = y ∨ x = w := by
      have t : x ∈ ({y,w} : Edge V) := by rw [← heq];simp
      simpa using t
    have s : v = y ∨ v = w := by
      have t : v ∈ ({y,w} : Edge V) := by rw [← heq];simp
      simpa using t
    rcases r with hxy|hxw <;> rcases s with hvy|hvw <;> subst_vars <;> first | rfl | omega

end Birth
end Triadic
