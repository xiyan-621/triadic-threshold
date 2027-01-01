import Triadic.LoopCollision

/-! # A four-cycle with marks in cyclic order -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def loopMean {s : Tower} (A : SetOf) (u v a b : ℕ) (ρ : Pins s) (K L M N : Kernel s)
    (i : ℕ) := s.t i^2 * Names.mass A ∅ (ρ i)
      (fun x => K i (edge x {u,v}) * L i (edge x {u,a}) * M i (edge x {a,b}) * N i (edge x {v,b}))

theorem turn_mean {s : Tower} (A : SetOf) (u v a b : ℕ) (ρ : Pins s) (K L M N : Kernel s) :
    loopMean A u v a b ρ K L M N = loopMean A a u b v ρ L M N K := by
  funext i
  unfold loopMean
  congr 1
  refine mass_congr fun x _ => ?_
  rw [pair_comm a u,pair_comm b v]
  ring

def chainInk {s : Tower} (u _v a b : ℕ) (L M N : Kernel s) : Ink s :=
  fun i e => if e = {u,a} then L i else if e = {a,b} then M i else N i

namespace LoopAt
variable {s : Tower} {A : SetOf} {u v a b : ℕ} (p : LoopAt A u v a b) (L M N : Kernel s)
include p

omit p in
theorem ink_left (i : ℕ) : chainInk u v a b L M N i {u,a} = L i := by simp [chainInk]
theorem ink_mid (i : ℕ) : chainInk u v a b L M N i {a,b} = M i := by
  have hh : ({a,b} : Edge ℕ) ≠ {u,a} := (ne_of_mem_of_not_mem (mem_insert_self _ _) p.first)
  simp [chainInk,hh]
theorem ink_right (i : ℕ) : chainInk u v a b L M N i {v,b} = N i := by
  have h₁ : ({v,b} : Edge ℕ) ≠ {u,a} := ne_of_mem_of_not_mem (by simp) p.first
  have h₂ : ({v,b} : Edge ℕ) ≠ {a,b} := ne_of_mem_of_not_mem (mem_singleton_self _) p.tail
  simp [chainInk,h₁,h₂]

theorem as_path (K : Kernel s) (ρ : Pins s) (i : ℕ) :
    loopMean A u v a b ρ K L M N i = s.t i^2 * Names.mass A ∅ (ρ i) (fun x =>
      words (threePath u v a b) (chainInk u v a b L M N) i x * K i (edge x {u,v})) := by
  rw [loopMean]
  congr 1
  apply mass_congr
  intro x _
  rw [words,p.path_word,LoopAt.ink_left,p.ink_mid,p.ink_right]
  ring

end LoopAt
namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}

variable {z w : ℝ}

theorem loop_mixed (p : LoopAt A u v a b) (hl : l.SignedAt J ε L)
    (hm : l.SignedAt J ε M) (hn : l.SignedAt J ε N) :
    l.Mixed J (threePath u v a b) (chainInk u v a b L M N) := by
  intro e he
  have hy : l.Centre J (chainInk u v a b L M N) e := by
    simp only [threePath,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact hl.centre (LoopAt.ink_left _ _ _)
    · exact hm.centre (p.ink_mid _ _ _)
    exact hn.centre (p.ink_right _ _ _)
  have hf := p.path_base.flat.sub (subset_insert _ _)
  exact hy.imp_right fun hh => ⟨he,hf e he,hh⟩

theorem loop_reuse (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j)
    (hl : l.SignedAt J ε L) (hm : l.SignedAt J ε M) (hn : l.SignedAt J ε N)
    (h₁ : l.Near ε (triangleMean A v a b ρ (s.edges j) N M) z)
    (h₂ : l.Near ε (triangleMean A u b a ρ (s.edges j) L M) w) :
    l.Near ε (fun i => s.t i^2 * Names.mass A ∅ (ρ i) (fun x =>
      words (threePath u v a b) (chainInk u v a b L M N) i x * s.reuse A u v j i x))
        (two.root*z+two.root*w) := by
  have hr := (loop_mixed p hl hm hn).raw
  have he := collision_left (z := z) (ρ := ρ) h p hr hj
    (by simpa only [LoopAt.ink_left] using hl.dated)
    (by simpa only [p.ink_mid,p.ink_right] using h₁)
  have he' := collision_right (z := w) (ρ := ρ) h p hr hj
    (by simpa only [p.ink_right] using hn.dated)
    (by simpa only [p.ink_mid,LoopAt.ink_left] using h₂)
  apply (he.add he').of_eq
  exact Eventually.of_forall fun i => by
    simp only [Tower.reuse,p.split,sum_insert (by simpa using p.ab :
      a ∉ ({b} : SetOf)),sum_singleton,mul_add,mass_add]

end Cut
end Triadic.Fine
