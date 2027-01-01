import Triadic.Contract

/-! # Geometry of a two-edge path -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

variable {A : SetOf} {u v a b : ℕ}

theorem empty_three : Class ∅ ∅ 3 := by
  refine ⟨empty_class.sound,empty_class.can,.inr (empty_slack _),.inl rfl,le_rfl,?_⟩
  rintro B hb ⟨e,he⟩
  exact (not_mem_empty _ (hb he)).elim

theorem empty_flat : Flat ∅ := fun _ he => (not_mem_empty _ he).elim

theorem basic_page (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a) :
    Class ∅ (page u v a) 3 ∧ Flat (page u v a) ∧ credit ∅ (page u v a) = 4 := by
  have h₀ : a ∉ pts (∅ : Edges) := by simp
  have h₁ := empty_three.push h₀ (not_mem_empty _) huv hua hva (.inl (not_mem_empty _))
  have h₂ := empty_flat.push empty_three.sound h₀ hua hva (not_mem_empty _)
  rw [empty_union] at h₁ h₂
  refine ⟨h₁,h₂,?_⟩
  rw [credit,sdiff_empty,page_pts,page_card huv hua,card_insert_of_not_mem (by simp [huv,hua]),
    card_pair hva]
  norm_num

def fork (u v a : ℕ) : Edges := {{u,v},{u,a}}

structure ForkAt (A : SetOf) (u v a : ℕ) : Prop where
  cu : u ∈ A
  cv : v ∈ A
  ca : a ∈ A
  uv : u ≠ v
  ua : u ≠ a
  va : v ≠ a

namespace ForkAt
variable (p : ForkAt A u v a)
include p

theorem swap : ForkAt A u a v := ⟨p.cu,p.ca,p.cv,p.ua,p.uv,p.va.symm⟩
theorem old : a ∈ A \ {u,v} := mem_sdiff.mpr ⟨p.ca,by simp [p.ua.symm,p.va.symm]⟩

theorem geometry : Class ∅ (fork u v a) 3 ∧ Flat (fork u v a) ∧ credit ∅ (fork u v a) = 4 := by
  have hh := basic_page p.va p.uv.symm p.ua.symm
  rwa [page,pair_comm v u,pair_comm a u] at hh

theorem different : ({u,v} : Edge ℕ) ≠ {u,a} :=
  by intro he;have := endpoints_cases he;have := p.va;omega

theorem erase : without (fork u v a) u v = {{u,a}} := by
  rw [without,fork,erase_insert (by simpa using p.different)]

theorem repl : Replacement A ∅ (fork u v a) u v 3 true := by
  have h := p.geometry
  refine ⟨empty_subset _,?_,⟨h.1,by simp⟩,mem_insert_self _ _,h.2.1 _ (mem_insert_self _ _),?_⟩
  · have he : fork u v a = page v a u := by rw [fork,page,pair_comm v u,pair_comm a u]
    rw [he]
    exact page_in p.cv p.ca p.cu
  rw [p.erase]
  exact .inr (left_pt (mem_singleton_self _))

theorem old_edge : ({v,a} : Edge ℕ) ∉ ({{u,a}} : Edges) := by
  intro he
  have := endpoints_cases (mem_singleton.mp he)
  have := p.uv
  omega

theorem replaced : Loose (insert {v,a} ({{u,a}} : Edges)) {u,a} :=
  (basic_page p.uv.symm p.va p.ua).2.1 _ (by simp [page])

theorem atom : Loose ({{u,a}} : Edges) {u,a} :=
  p.replaced.sub (subset_insert _ _)

end ForkAt
end Triadic.Fine
