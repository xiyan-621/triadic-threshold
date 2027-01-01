import Triadic.WedgeCoefficient

/-! # A wing of a page with just one possible complete old path -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

structure Wing (A : SetOf) (D : Edges) (u v a : ℕ) : Prop extends NewPage A ∅ D u v 2 where
  ca : a ∈ A
  ua : u ≠ a
  va : v ≠ a
  left : ({u,a} : Edge ℕ) ∈ D
  right : ({v,a} : Edge ℕ) ∈ D
  leaf : ∀ w ∈ A \ {u,v}, w ≠ a → ({v,w} : Edge ℕ) ∉ D
  loose : Loose D {v,a}

theorem Wing.old {A D u v a} (p : Wing A D u v a) :
    a ∈ A \ {u,v} := mem_sdiff.mpr ⟨p.ca,by simp [p.ua.symm,p.va.symm]⟩

theorem Wing.distinct {A D u v a} (p : Wing A D u v a) :
    ({v,a} : Edge ℕ) ≠ {u,a} := by
  intro he
  have := endpoints_cases he
  have := p.diff
  omega

namespace Tower
variable (s : Tower) {A : SetOf} {D : Edges} {u v a i : ℕ} {ρ x : Map (s.V i)}

def otherOld (A : SetOf) (u v a : ℕ) (j : ℕ → ℕ) : Factor s := fun i x =>
  3/2 + (s.common i (j i) (x u) (x v) + s.remaining A u v i (j i) x +
    strip (s.edges j) u v a i x)/2

theorem wing_offers (p : Wing A D u v a) (j : ℕ → ℕ) (hx : x ∈ pinned A ∅ ρ) :
    s.offers u v i (j i) x - bookCount (s.remaining A u v i (j i) x) -
        strip (s.edges j) u v a i x * (2 + s.remaining A u v i (j i) x) =
      ∑ w ∈ (A \ {u,v}).erase a,
        strip (s.edges j) u v w i x * s.otherOld A u v a j i x := by
  have he : s.common i (j i) (x u) (x v) = s.remaining A u v i (j i) x +
      ∑ w ∈ A \ {u,v}, strip (s.edges j) u v w i x := s.remaining_eq hx p.cu p.cv (j i)
  rw [← sum_mul,sum_erase_eq_sub p.old,offers,otherOld,he]
  unfold bookCount
  rcases s.strip_binary j u v a i x with hh|hh <;> rw [hh] <;> ring

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

theorem controlled_strip (l : Cut s) (A : SetOf) (ρ : Pins s) (u v a : ℕ) (j : ℕ → ℕ) :
    l.Controlled A ρ (strip (s.edges j) u v a) := by
  intro x _
  apply Rate.of_const 1
  filter_upwards with i
  rcases s.strip_binary j u v a i (x i) with he|he <;> simp [he]

theorem wing_book (h : l.Regular J) (p : Wing A D u v a) (hj : l.Below j J)
    (hm : l.Raw J D m) (ρ : Pins s) :
    l.Pairing true (-4) A ∅ ρ (words D m) (fun i x =>
      s.offers u v i (j i) x - two.F (s.x i (j i)) -
      strip (s.edges j) u v a i x * (2 + s.remaining A u v i (j i) x)) := by
  have hc : l.Controlled A ρ (s.otherOld A u v a j) := by
    intro x hx
    have hxy := pin_ne hx p.cu p.cv p.diff
    have h₀ := h.read.common_rate (x := fun i => x i u) (y := fun i => x i v) hj hxy
    have h₁ := h.read.remaining_rate (ξ := x) hj hxy A
    exact (Rate.const (3/2)).add (((h₀.add h₁).add (l.controlled_strip A ρ u v a j x hx)).div 2)
  let F := fun i (x : Map (s.V i)) w => strip (s.edges j) u v w i x * s.otherOld A u v a j i x
  have hh (w) (hw : w ∈ (A \ {u,v}).erase a) :
      l.Pairing true (-4) A ∅ ρ (words D m) (fun i x => F i x w) := by
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    apply (hm.new_gate h.read p.dom (p.leaf w hw hne) (pair_in p.cv (mem_sdiff.mp hw).1)
      hj (hc.gate j {u,w})).congr
    exact Eventually.of_forall fun i x _ => by dsimp only [F];rw [s.strip_gate];ring
  apply ((Pairing.sum (F := F) hh).add (h.book_local hj p.toNewPage hm ρ)).congr
  filter_upwards with i
  intro x hx
  dsimp only [F]
  rw [← s.wing_offers p j hx]
  ring

end Cut
end Triadic.Fine
