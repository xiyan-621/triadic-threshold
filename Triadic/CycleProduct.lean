import Triadic.CyclePieces

/-! # The density of a four-cycle to the second order -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}


theorem corner_lit (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j)
    (ρ : Pins s) :
    l.Contribution ε A ρ (fun i x => lit s j u v i x * lit s j u a i x) (3*two.root) :=
  two_lit h ⟨p.cu,p.cv,p.ca,p.uv,p.ua,p.va⟩ hj ρ

def fullLoop (s : Tower) (j : ℕ → ℕ) (u v a b : ℕ) : Factor s :=
  fun i x => s.B i (j i) (edge x {u,v}) * s.B i (j i) (edge x {u,a}) *
    s.B i (j i) (edge x {a,b}) * s.B i (j i) (edge x {v,b})

set_option maxHeartbeats 1800000 in
theorem cycle_product (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j)
    (ρ : Pins s) : l.Near ε (fun i => s.t i^2 *
      (avgPins A ∅ ρ (fullLoop s j u v a b) i - s.x i (j i)^4))
        (4*two.root + 12*two.root^3) := by
  have h₁ := (((one_lit h hj p.cu p.cv p.uv ρ).add (one_lit h hj p.cu p.ca p.ua ρ)).add
    ((one_lit h hj p.ca p.cb p.ab ρ).add (one_lit h hj p.cv p.cb p.vb ρ))).smul (hj.near.pow 3)
  have hs := ((corner_lit h p hj ρ).add (corner_lit h p.turn hj ρ)).add
    ((corner_lit h p.turn.turn hj ρ).add (corner_lit h p.turn.turn.turn hj ρ))
  have h₂ := (hs.add ((opposite_lit h p hj ρ).add (opposite_lit h p.turn hj ρ))).smul
    (hj.near.pow 2)
  have h₃ := (((three_lit h p hj ρ).add (three_lit h p.turn hj ρ)).add
    ((three_lit h p.turn.turn hj ρ).add (three_lit h p.turn.turn.turn hj ρ))).smul hj.near
  refine Contribution.finish ?_ (hj.near.rate.pow 4)
  apply (((h₁.add h₂).add h₃).add (four_lit h p hj ρ)).congr
  · intro i x _
    simp only [fullLoop,lit,Tower.X,pair_comm]
    ring
  ring

theorem path_product (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (ρ : Pins s) : l.Near ε (fun i => s.t i^2 * (avgPins A ∅ ρ
      (fun i x => s.B i (j i) (edge x {u,v}) * s.B i (j i) (edge x {u,a})) i -
        s.x i (j i)^2)) (3*two.root) := by
  have h₁ := ((one_lit h hj p.cu p.cv p.uv ρ).add (one_lit h hj p.cu p.ca p.ua ρ)).smul hj.near
  refine Contribution.finish ?_ (hj.near.rate.pow 2)
  apply (h₁.add (two_lit h p hj ρ)).congr
  · intro i x _
    simp only [lit,Tower.X]
    ring
  ring

end Cut
end Triadic.Fine
