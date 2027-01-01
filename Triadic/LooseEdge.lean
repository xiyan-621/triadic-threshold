import Triadic.PinnedDecay

/-! # Edges outside triangles -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic.Names
variable {A S R : SetOf} {B D P : Edges} {e f : Edge ℕ} {u v a b c d : ℕ}

def Loose (B : Edges) (e : Edge ℕ) :=
  ∀ u v, e = {u,v} → ∀ a, ({u,a} : Edge ℕ) ∈ B → ({v,a} : Edge ℕ) ∉ B
def Flat (B : Edges) := ∀ e ∈ B, Loose B e

theorem Loose.sub (h : Loose B e) (hs : D ⊆ B) : Loose D e :=
  fun u v he a h₁ h₂ => h u v he a (hs h₁) (hs h₂)
theorem Flat.sub (h : Flat B) (hs : D ⊆ B) : Flat D :=
  fun _ he => (h _ (hs he)).sub hs

theorem left_pt (he : ({u,v} : Edge ℕ) ∈ B) : u ∈ pts B := pts_edge he (by simp)
theorem right_pt (he : ({u,v} : Edge ℕ) ∈ B) : v ∈ pts B := pts_edge he (by simp)
theorem pair_in (hu : u ∈ A) (hv : v ∈ A) : ({u,v} : Edge ℕ) ⊆ A :=
  insert_subset hu (singleton_subset_iff.mpr hv)

theorem distinct (hs : Sound B) (he : ({u,v} : Edge ℕ) ∈ B) : u ≠ v := by
  intro h
  subst v
  have hh := hs _ he
  simp at hh

theorem endpoints_cases (h : ({a,b} : Edge ℕ) = {u,v}) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have h₁ : a ∈ ({u,v} : Edge ℕ) := h ▸ mem_insert_self _ _
  have h₂ : b ∈ ({u,v} : Edge ℕ) := h ▸ (by simp : b ∈ ({a,b} : Edge ℕ))
  have h₃ : u ∈ ({a,b} : Edge ℕ) := h.symm ▸ mem_insert_self _ _
  have h₄ : v ∈ ({a,b} : Edge ℕ) := h.symm ▸ (by simp : v ∈ ({u,v} : Edge ℕ))
  simp only [mem_insert,mem_singleton] at *
  omega

theorem loose_pair (h : ∀ a, ({u,a} : Edge ℕ) ∈ B → ({v,a} : Edge ℕ) ∉ B) :
    Loose B {u,v} := by
  intro b c he a hb hc
  rcases endpoints_cases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h a hb hc
  exact h a hc hb

theorem mem_page (h : ({b,c} : Edge ℕ) ∈ page u v a) (hb : b ≠ a) :
    c = a ∧ (b = u ∨ b = v) := by
  simp only [page,mem_insert,mem_singleton] at h
  rcases h with h|h <;> rcases endpoints_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all

theorem Loose.push (h : Loose B e) (he : e ∈ B) (hs : Sound B)
    (hn : e ≠ {u,v}) (ha : a ∉ pts B) : Loose (B ∪ page u v a) e := by
  intro b c heq d hb hc
  subst e
  have hb' := touch (left_pt he) ha
  have hc' := touch (right_pt he) ha
  have hbc := distinct hs he
  rcases mem_union.mp hb with hb|hb <;> rcases mem_union.mp hc with hc|hc
  · exact h _ _ rfl _ hb hc
  · exact touch (right_pt hb) ha (mem_page hc hc').1
  · exact touch (right_pt hc) ha (mem_page hb hb').1
  rcases (mem_page hb hb').2 with rfl|rfl <;> rcases (mem_page hc hc').2 with h₁|h₁
  · exact hbc h₁.symm
  · exact hn (by rw [h₁])
  · exact hn (by rw [h₁,pair_comm])
  exact hbc h₁.symm

theorem loose_new_left (hs : Sound B) (ha : a ∉ pts B) (hua : u ≠ a) (hva : v ≠ a)
    (he : ({u,v} : Edge ℕ) ∉ B) : Loose (B ∪ page u v a) {u,a} := by
  refine loose_pair fun d hd hd' => ?_
  have hh : ({a,d} : Edge ℕ) ∈ page u v a :=
    (mem_union.mp hd').resolve_left fun hx => ha (left_pt hx)
  have hdne := distinct (sound_join hs (page_sound hua hva)) hd'
  rw [pair_comm] at hh
  have hx : ({u,d} : Edge ℕ) ∈ B := (mem_union.mp hd).resolve_right fun h =>
    hdne (mem_page h hua).1.symm
  rcases (mem_page hh hdne.symm).2 with rfl|rfl
  · exact distinct hs hx rfl
  exact he hx

theorem Flat.push (h : Flat B) (hs : Sound B) (ha : a ∉ pts B) (hua : u ≠ a)
    (hva : v ≠ a) (he : ({u,v} : Edge ℕ) ∉ B) : Flat (B ∪ page u v a) := by
  intro e h'
  rcases mem_union.mp h' with hh|hh
  · exact (h e hh).push hh hs (fun heq => he (heq ▸ hh)) ha
  simp only [page,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl
  · exact loose_new_left hs ha hua hva he
  rw [page_symm]
  exact loose_new_left hs ha hva hua (by rw [pair_comm];exact he)

end Triadic.Names
