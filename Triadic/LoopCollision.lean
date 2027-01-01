import Triadic.LoopSite

/-! # Each exceptional collision reduces the cycle to one triangle -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace LoopAt
variable {A : SetOf} {u v a b : ℕ} (p : LoopAt A u v a b)
include p

theorem tail : ({a,b} : Edge ℕ) ∉ ({{v,b}} : Edges) := by
  intro he
  have := endpoints_cases (mem_singleton.mp he)
  have := p.va
  omega

theorem first : ({u,a} : Edge ℕ) ∉ ({{a,b},{v,b}} : Edges) :=
  fun h => p.side (mem_insert_of_mem h)

theorem path_word {V : Type} (m : Marks V) (x : Map V) :
    word (threePath u v a b) m x =
      m {u,a} (edge x {u,a}) * (m {a,b} (edge x {a,b}) * m {v,b} (edge x {v,b})) := by
  rw [threePath,word,prod_insert p.first,prod_insert p.tail,prod_singleton]

omit p in
theorem path_swap : threePath v u b a = threePath u v a b := by
  rw [threePath,threePath,pair_comm b a]
  ext;simp only [mem_insert,mem_singleton,or_assoc,or_comm,or_left_comm]

theorem reduced :
    (insert ({v,a} : Edge ℕ) (threePath u v a b)).erase {u,a} =
      insert {v,a} ({{a,b},{v,b}} : Edges) := by
  rw [threePath,insert_comm,erase_insert p.side]

end LoopAt
namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}

variable {z w : ℝ}

theorem collision_left (h : l.Regular J) (p : LoopAt A u v a b)
    (hm : l.Raw J (threePath u v a b) m) (hj : l.Timed J ε j)
    (ht : l.Dated J ε (fun i => m i {u,a}))
    (hh : l.Near ε (triangleMean A v a b ρ (s.edges j)
      (fun i => m i {v,b}) (fun i => m i {a,b})) z) :
    l.Near ε (fun i => s.t i^2 * Names.mass A ∅ (ρ i) (fun x =>
      words (threePath u v a b) m i x * strip (s.edges j) u v a i x)) (two.root*z) := by
  apply h.collision p.path_base.inside p.path_base.small hm (mem_insert_self _ _) p.chord
    p.cv p.va p.loose hj ht
  rw [p.reduced]
  apply hh.of_eq
  filter_upwards with i
  apply mass_congr
  intro x _
  have he : ({v,a} : Edge ℕ) ∉ ({{a,b},{v,b}} : Edges) :=
    fun h' => p.chord (mem_insert_of_mem h')
  rw [write_one he,word,prod_insert p.tail,prod_singleton]
  simp only [words,solid,word,prod_singleton]
  ring

theorem collision_right (h : l.Regular J) (p : LoopAt A u v a b)
    (hm : l.Raw J (threePath u v a b) m) (hj : l.Timed J ε j)
    (ht : l.Dated J ε (fun i => m i {v,b}))
    (hh : l.Near ε (triangleMean A u b a ρ (s.edges j)
      (fun i => m i {u,a}) (fun i => m i {a,b})) z) :
    l.Near ε (fun i => s.t i^2 * Names.mass A ∅ (ρ i) (fun x =>
      words (threePath u v a b) m i x * strip (s.edges j) u v b i x)) (two.root*z) := by
  have h₁ : l.Raw J (threePath v u b a) m := by rwa [LoopAt.path_swap]
  rw [pair_comm a b] at hh
  have h₂ := collision_left h p.flip h₁ hj ht hh
  rw [LoopAt.path_swap] at h₂
  apply h₂.of_eq
  filter_upwards with i
  congr 1
  refine mass_congr fun x _ => ?_
  rw [s.strip_gate,s.strip_gate,mul_comm (gate s j {u,b} i x)]

end Cut
end Triadic.Fine
