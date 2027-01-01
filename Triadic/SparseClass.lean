import Triadic.Spokes

/-! # Sparsity assumptions stable under page extension -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine
open Names
variable {R A : SetOf} {B D P : Edges} {k u v a : ℕ}

def Floor (R : SetOf) (B : Edges) (k : ℕ) :=
  ∀ H ⊆ B, H.Nonempty → (k:ℤ) ≤ credit R H

structure Class (R : SetOf) (B : Edges) (k : ℕ) : Prop where
  sound : Sound B
  can : Can R B
  room : (R = ∅ ∧ k ≤ 2) ∨ Slack R B
  rooted : R = ∅ ∨ k ≤ 1
  small : k ≤ 3
  bound : Floor R B k

theorem Floor.sub (h : Floor R B k) (hd : D ⊆ B) : Floor R D k :=
  fun _ he => h _ (he.trans hd)

theorem slack_floor (h : Slack R B) (hk : k ≤ 1) : Floor R B k := by
  intro H hH hne
  have := (h.sub hH).size hne
  unfold credit
  omega

theorem Class.sub (h : Class R B k) (hd : D ⊆ B) : Class R D k :=
  ⟨sound_sub h.sound hd,h.can.sub hd,h.room.imp_right fun hr => hr.sub hd,
    h.rooted,h.small,h.bound.sub hd⟩
theorem Class.strong (h : Class R B 3) : Slack R B :=
  h.room.resolve_left (fun hr => by have := hr.2;omega)
theorem Class.tame (h : Class R B k) : Tame R B := .inr h.can
theorem Class.cover (h : Class R B k) : R = ∅ ∨ Slack R B := h.room.imp And.left id

theorem singleton_floor {e : Edge ℕ} (he : e.card = 2) : credit ∅ {e} = 3 := by
  rw [credit,show pts {e} = e by ext;simp,sdiff_empty,he,card_singleton]
  norm_num

theorem page_floor (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a)
    (hk : k ≤ 3) : Floor ∅ (page u v a) k := by
  intro D hd hne
  by_cases he : D = page u v a
  · subst D
    have hh : ({u,v,a} : SetOf).card = 3 := by
      rw [card_insert_of_not_mem (by simp [huv,hua]),card_pair hva]
    rw [credit,sdiff_empty,page_pts,hh,page_card huv hua]
    omega
  have h₁ := card_lt_card (hd.ssubset_of_ne he)
  rw [page_card huv hua] at h₁
  have h₂ := card_pos.mpr hne
  obtain ⟨e,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
  rw [singleton_floor (page_sound hua hva _ (hd (mem_singleton_self _)))]
  omega

theorem Floor.extend (h : Floor ∅ B k) (hp : Floor ∅ P k) (ha : a ∉ pts B)
    (hc : P.card ≤ 2) (hf : ∀ e ∈ P, a ∈ e) : Floor ∅ (B ∪ P) k := by
  intro D hd hne
  by_cases he : D ⊆ B
  · exact h D he hne
  by_cases he' : D ⊆ P
  · exact hp D he' hne
  have hsub : D \ P ⊆ B := by
    intro e hx
    exact (mem_union.mp (hd (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  obtain ⟨e,he,heB⟩ := not_subset.mp he
  obtain ⟨f,hf',hfP⟩ := not_subset.mp he'
  have hk := h _ hsub ⟨f,mem_sdiff.mpr ⟨hf',hfP⟩⟩
  have hh : insert a (pts (D \ P)) ⊆ pts D :=
    insert_subset (pts_edge he (hf e ((mem_union.mp (hd he)).resolve_left heB)))
      (pts_mono sdiff_subset)
  have h₁ := card_le_card hh
  rw [card_insert_of_not_mem (fun h' => ha (pts_mono hsub h'))] at h₁
  have h₂ := card_sdiff_add_card D P
  have h₃ := card_le_card (show D ⊆ D ∪ P from subset_union_left)
  simp only [credit,sdiff_empty] at hk ⊢
  omega

theorem Class.push (h : Class R B k) (ha : a ∉ pts B) (har : a ∉ R) (huv : u ≠ v)
    (hua : u ≠ a) (hva : v ≠ a) (hr : u ∉ R ∨ v ∉ R) :
    Class R (B ∪ page u v a) k := by
  have hh := h.room.imp_right fun hrm => hrm.page_add huv hua hva ha har hr
  refine ⟨sound_join h.sound (page_sound hua hva),h.can.page_add huv hua ha har,
    hh,h.rooted,h.small,?_⟩
  by_cases hx : R = ∅
  · subst R
    refine h.bound.extend (page_floor huv hua hva h.small) ha (page_card huv hua).le ?_
    intro e he
    simp [page] at he
    rcases he with rfl|rfl <;> simp
  exact slack_floor (hh.resolve_left (fun h => hx h.1)) (h.rooted.resolve_left hx)

theorem Class.rooted_one (hg : Sound B) (h : Slack R B) : Class R B 1 :=
  ⟨hg,h.can,.inr h,.inr le_rfl,by decide,slack_floor h le_rfl⟩

end Triadic.Fine
