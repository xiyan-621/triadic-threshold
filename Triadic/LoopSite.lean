import Triadic.SpineMean

/-! # A labelled four-cycle and the two exceptional old pages -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def threePath (u v a b : ℕ) : Edges := {{u,a},{a,b},{v,b}}
def loopGraph (u v a b : ℕ) : Edges := insert {u,v} (threePath u v a b)

structure LoopAt (A : SetOf) (u v a b : ℕ) : Prop where
  all : A = {u,v,a,b}
  uv : u ≠ v
  ua : u ≠ a
  ub : u ≠ b
  va : v ≠ a
  vb : v ≠ b
  ab : a ≠ b

namespace LoopAt
variable {A : SetOf} {u v a b : ℕ} (p : LoopAt A u v a b)
include p

theorem flip : LoopAt A v u b a :=
  ⟨by rw [p.all];ext;simp only [mem_insert,mem_singleton,mem_union,or_assoc,or_comm,or_left_comm,or_self,or_self_left],p.uv.symm,p.vb,p.va,p.ub,p.ua,p.ab.symm⟩

theorem turn : LoopAt A a u b v :=
  ⟨by rw [p.all];ext;simp only [mem_insert,mem_singleton,mem_union,or_assoc,or_comm,or_left_comm,or_self,or_self_left],p.ua.symm,p.ab,p.va.symm,p.ub,p.uv,p.vb.symm⟩

theorem cu : u ∈ A := by simp [p.all]
theorem cv : v ∈ A := by simp [p.all]
theorem ca : a ∈ A := by simp [p.all]
theorem cb : b ∈ A := by simp [p.all]

theorem row : ForkAt A v a b := ⟨p.cv,p.ca,p.cb,p.va,p.vb,p.ab⟩

theorem split : A \ {u,v} = {a,b} := by
  rw [p.all]
  ext i
  simp only [mem_sdiff,mem_insert,mem_singleton]
  have := p.ua;have := p.ub;have := p.va;have := p.vb
  omega

omit p in
theorem pages : loopGraph u v a b = page u b v ∪ page u b a := by
  rw [loopGraph,threePath,page,page,pair_comm b v,pair_comm b a]
  ext;simp only [mem_insert,mem_singleton,mem_union,or_assoc,or_comm,or_left_comm,or_self,or_self_left]

theorem geometry : Class ∅ (loopGraph u v a b) 3 ∧ Flat (loopGraph u v a b) ∧
    credit ∅ (loopGraph u v a b) = 4 ∧ pts (loopGraph u v a b) = A := by
  have hp := basic_page p.ub p.uv p.vb.symm
  have ha : a ∉ pts (page u b v) := by simp [page_pts,p.ua.symm,p.ab,p.va.symm]
  have hn : ({u,b} : Edge ℕ) ∉ page u b v := fun he => p.vb.symm (mem_page he p.uv).1
  have he : pts (loopGraph u v a b) = A := by
    rw [pages,on_union,page_pts,page_pts,p.all]
    ext;simp only [mem_insert,mem_singleton,mem_union,or_assoc,or_comm,or_left_comm,or_self,or_self_left]
  refine ⟨?_,?_,?_,he⟩
  · rw [pages]
    exact hp.1.push ha (not_mem_empty _) p.ub p.ua p.ab.symm (.inl (not_mem_empty _))
  · rw [pages]
    exact hp.2.1.push hp.1.sound ha p.ua p.ab.symm hn
  rw [credit,he,sdiff_empty,pages,card_union_of_disjoint (page_free ha),
    page_card p.ub p.uv,page_card p.ub p.ua,p.all,card_insert_of_not_mem
      (by simp [p.uv,p.ua,p.ub]),card_insert_of_not_mem (by simp [p.va,p.vb]),card_pair p.ab]
  norm_num

theorem absent : ({u,v} : Edge ℕ) ∉ threePath u v a b := by
  intro he
  simp only [threePath,mem_insert,mem_singleton] at he
  have := p.ua; have := p.ub; have := p.uv;have := p.va;have := p.vb
  rcases he with he|he|he <;> have := endpoints_cases he <;> omega

theorem erase : without (loopGraph u v a b) u v = threePath u v a b :=
  erase_insert p.absent

theorem repl : Replacement A ∅ (loopGraph u v a b) u v 3 true := by
  obtain ⟨h,hf,_,he⟩ := p.geometry
  refine ⟨empty_subset _,by rw [he],⟨h,by simp⟩,mem_insert_self _ _,hf _ (mem_insert_self _ _),?_⟩
  rw [p.erase]
  exact .inr (left_pt (mem_insert_self ({u,a} : Edge ℕ) _))

theorem path_base : Base A (threePath u v a b) u v := by
  have h := p.repl.base p.geometry.2.1
  rwa [p.erase] at h

omit p in
theorem held : Held ∅ (threePath u v a b) v :=
  .inr (left_pt (show ({v,b} : Edge ℕ) ∈ threePath u v a b by simp [threePath]))

theorem chord : ({v,a} : Edge ℕ) ∉ threePath u v a b :=
  p.path_base.missing a (mem_insert_self _ _)

theorem side : ({u,a} : Edge ℕ) ∉ ({{v,a},{a,b},{v,b}} : Edges) := by
  intro he
  simp only [mem_insert,mem_singleton] at he
  have := p.ua;have := p.ub;have := p.uv
  rcases he with he|he|he <;> have := endpoints_cases he <;> omega

theorem loose : Loose (insert {v,a} (threePath u v a b)) {u,a} := by
  apply loose_pair
  intro w hw hw'
  have := p.ua;have := p.ub;have := p.uv; have := p.ab;have := p.va
  simp only [threePath,mem_insert,mem_singleton] at hw hw'
  have he : w = a := by
    rcases hw with he|he|he|he <;> have := endpoints_cases he <;> omega
  subst w
  rcases hw' with he|he|he|he <;> have := endpoints_cases he <;> omega

end LoopAt
end Triadic.Fine
