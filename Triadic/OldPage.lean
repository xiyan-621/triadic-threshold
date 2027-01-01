import Triadic.LooseEdge

/-! # Old page labels and their two possible incidences -/
noncomputable section
open Finset
open scoped Classical
namespace Triadic.Names
variable {A R S : SetOf} {B P D : Edges} {u v a : ℕ} {e : Edge ℕ}

def Absorb (B : Edges) (S : SetOf) (e : Edge ℕ) : Prop :=
  ∃ D ⊆ B, e ∈ D ∧ 2*(pts D \ S).card ≤ D.card

def OpenEdge (R : SetOf) (G : Edges) (e : Edge ℕ) := e ∉ G ∧ ∃ u ∈ e, u ∉ R

def OpenPages (R : SetOf) (G : Edges) (u v : ℕ) :=
  ∀ a ∉ ({u,v} : SetOf), ∃ f ∈ page u v a, OpenEdge R G f

theorem can_touches (h : Can R B) (he : ({u,v} : Edge ℕ) ∈ B) : u ∉ R ∨ v ∉ R := by
  obtain ⟨w,hw⟩ := h
  have hh := hw.edge _ he
  have ha := hw.free _ he
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with h|h <;> rw [h] at ha
  · exact .inl ha
  exact .inr ha

theorem Absorb.single (he : e ∈ B) (hs : e ⊆ S) : Absorb B S e := by
  refine ⟨{e},singleton_subset_iff.mpr he,mem_singleton_self _,?_⟩
  have hp : pts {e} = e := by ext;simp
  rw [hp,sdiff_eq_empty_iff_subset.mpr hs,card_empty,card_singleton];decide

theorem Absorb.double (he : ({u,v} : Edge ℕ) ∈ B) (hf : ({u,a} : Edge ℕ) ∈ B)
    (hv : v ∈ S) (ha : a ∈ S) (hne : a ≠ v) : Absorb B S {u,v} := by
  have hn : ({u,v} : Edge ℕ) ≠ {u,a} := by
    rw [pair_comm u v,pair_comm u a]
    intro h
    rcases endpoints_cases h with ⟨h,_⟩|⟨rfl,h⟩ <;> exact hne h.symm
  refine ⟨{{u,v},{u,a}},insert_subset he (singleton_subset_iff.mpr hf),mem_insert_self _ _,?_⟩
  have hh : pts ({{u,v},{u,a}} : Edges) \ S ⊆ ({u} : SetOf) := by
    intro b hb
    simp at hb ⊢
    rcases hb with ⟨((h|rfl)|(h|rfl)),hnot⟩
    · exact h
    · exact (hnot hv).elim
    · exact h
    exact (hnot ha).elim
  have := card_le_card hh
  rw [card_singleton] at this
  rw [card_pair hn];omega

theorem closed_pair (hr : R ⊆ S) (hp : pts P ⊆ S) (hh : ¬OpenEdge R (P ∪ B) {u,a}) :
    ({u,a} : Edge ℕ) ∈ B ∨ (u ∈ S ∧ a ∈ S) := by
  by_cases he : ({u,a} : Edge ℕ) ∈ P ∪ B
  · rcases mem_union.mp he with h|h
    · exact .inr ⟨hp (left_pt h),hp (right_pt h)⟩
    exact .inl h
  exact .inr ⟨hr (by_contra fun h => hh ⟨he,u,by simp,h⟩),
    hr (by_contra fun h => hh ⟨he,a,by simp,h⟩)⟩

theorem absorb_or_open (hr : R ⊆ S) (hp : pts P ⊆ S) (he : ({u,v} : Edge ℕ) ∈ B)
    (hl : Loose B {u,v}) :
    Absorb B S {u,v} ∨ OpenPages R (P ∪ B) u v := by
  by_cases ht : OpenPages R (P ∪ B) u v
  · exact .inr ht
  unfold OpenPages at ht
  push_neg at ht
  obtain ⟨a,ha,hf⟩ := ht
  simp at ha
  have h₁ := closed_pair (u := u) (a := a) hr hp (hf _ (by simp [page]))
  have h₂ := closed_pair (u := v) (a := a) hr hp (hf _ (by simp [page]))
  left
  rcases h₁ with h₁|⟨hu,h₁⟩ <;> rcases h₂ with h₂|⟨hv,h₂⟩
  · exact (hl _ _ rfl a h₁ h₂).elim
  · exact Absorb.double he h₁ hv h₂ ha.2
  · rw [pair_comm u v] at he ⊢
    exact Absorb.double he h₂ hu h₁ ha.1
  exact Absorb.single he (pair_in hu hv)

theorem pages_disjoint (ha : a ∉ ({u,v} : SetOf)) {b : ℕ} (hne : a ≠ b) :
    Disjoint (page u v a) (page u v b) := by
  apply Disjoint.symm
  exact page_free (by rw [page_pts];simp at ha ⊢;tauto)

end Triadic.Names
