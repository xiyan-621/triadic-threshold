import Triadic.Branch

noncomputable section
open Finset
open scoped Classical
namespace Triadic
variable {V : Type} {A : Palette} {B X : Finset V} {e : Edge V}
  {G : Graph V} {R T : Cert V} {s c H δ : ℝ} {m M D : ℕ} {r : Choice V}

structure SimpleTree (A : Palette) (B : Finset V) (G : Graph V) (D : ℕ) (T : Cert V) : Prop where
  forest : Forest A B G T
  unique : distinctSpines T
  size : (B ∪ support T).card ≤ D

theorem Expansion.graft_simple (h : Expansion A B G e r)
    (ht : SimpleTree A (B ∪ r.1) (nextG G e r.1) D T) :
    SimpleTree A B G D (insert (e,r) T) := by
  refine ⟨h.graft ht.forest,?_,?_⟩
  · intro x hx y hy heq
    have h₁ := h.prior ht.forest
    rcases mem_insert.mp hx with rfl|ha <;> rcases mem_insert.mp hy with rfl|hb
    · rfl
    · exact False.elim (h₁ (mem_image.mpr ⟨_,hb,heq.symm⟩))
    · exact False.elim (h₁ (mem_image.mpr ⟨_,ha,heq⟩))
    · exact ht.unique ha hb heq
  · rw [insert_support]
    apply le_trans (card_le_card ?_) ht.size
    intro v hv
    simp only [mem_union] at hv ⊢
    exact hv.elim (fun ha => .inl (.inl ha)) fun ha =>
      ha.elim (fun hb => .inl (hb.imp_left (fun hh => h.spine hh))) Or.inr

def condMass (p : ℝ) (R : Cert V) (F : Finset (Cert V)) :=
  ∑ T ∈ F, p^(T \ R).card

theorem cond_insert {p : ℝ} (R : Cert V) {T : Cert V} (ht : (e,r) ∉ T) :
    p^(insert (e,r) T \ R).card = toll p R e r * p^(T \ R).card := by
  by_cases h : (e,r) ∈ R
  · rw [insert_sdiff_of_mem _ h,toll,if_pos h,one_mul]
  · rw [insert_sdiff_of_not_mem _ h,card_insert_of_not_mem
      (fun h => ht (mem_sdiff.mp h).1),pow_succ',toll,if_neg h]

def graftFamily (I : Finset (Choice V)) (e : Edge V)
    (F : Choice V → Finset (Cert V)) :=
  I.biUnion fun r => (F r).image (insert (e,r))

theorem graft_sum {I : Finset (Choice V)} {F : Choice V → Finset (Cert V)}
    (he : ∀ r ∈ I, Expansion A B G e r)
    (hf : ∀ r ∈ I, ∀ T ∈ F r, SimpleTree A (B ∪ r.1) (nextG G e r.1) D T)
    (p : ℝ) (R : Cert V) :
    condMass p R (graftFamily I e F) = ∑ r ∈ I, toll p R e r * condMass p R (F r) := by
  have hd : (↑I : Set (Choice V)).PairwiseDisjoint (fun r => (F r).image (insert (e,r))) := by
    intro r hr t ht hne
    apply disjoint_left.mpr
    intro U hU hU'
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hU
    obtain ⟨W,hw,eq⟩ := mem_image.mp hU'
    have hm : (e,r) ∈ insert (e,t) W := eq.symm ▸ mem_insert_self _ _
    rcases mem_insert.mp hm with a|a
    · exact hne (Prod.mk.inj a).2
    exact (he t ht).prior (hf t ht W hw).forest (mem_image.mpr ⟨_,a,rfl⟩)
  unfold condMass graftFamily
  rw [sum_biUnion hd]
  refine sum_congr rfl fun r hr => ?_
  have hn : ∀ T ∈ F r, (e,r) ∉ T :=
    fun T ht => (he r hr).fresh_not_mem (hf r hr T ht).forest
  have hi : Set.InjOn (insert (e,r) : Cert V → Cert V) (↑(F r)) := by
    intro U hu W hw eq
    have t := congrArg (fun R : Cert V => R.erase (e,r)) eq
    simpa only [erase_insert (hn U hu),erase_insert (hn W hw)] using t
  rw [sum_image hi,mul_sum]
  exact sum_congr rfl fun T ht => cond_insert R (hn T ht)

structure BoundedFamily (A : Palette) (B : Finset V) (G : Graph V)
    (s c δ : ℝ) (m D : ℕ) (F : Finset (Cert V)) : Prop where
  good : ∀ T ∈ F, SimpleTree A B G D T
  lower : (1-δ)^m*units A c s m G.card ≤ condMass (c/s) ∅ F
  upper : ∀ R : Cert V, distinctSpines R → ∀ X : Finset V, X.card ≤ D → support R ⊆ X →
    condMass (c/s) R F ≤ (1+δ)^m*units A c s m (outside X G)

end Triadic
