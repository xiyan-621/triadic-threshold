import Triadic.LoopStep

/-! # The four rotations of the cycle -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}

theorem loop_one (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j) (ρ : Pins s) :
    l.Near ε (loopMean A u v a b ρ (s.centered j) (s.innov j) (s.innov j) (s.innov j))
      (two.root/2) := by
  exact (loop_step h p hj hj.Z hj.Z hj.Z
    (fun _ hk => tri_BZZ h p.row hk hj hj ρ)
    (fun _ hk => tri_BZZ h p.flip.row hk hj hj ρ) (loop_noise h p hj ρ)).change (by ring)

theorem loop_two (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j) (ρ : Pins s) :
    l.Near ε (loopMean A u v a b ρ (s.centered j) (s.centered j) (s.innov j) (s.innov j))
      (5*two.root/4) := by
  refine (loop_step h p hj hj.X hj.Z hj.Z
    (fun _ hk => tri_BZZ h p.row hk hj hj ρ)
    (fun _ hk => tri_BXZ h p.flip.row hk hj hj ρ) (r := two.root/2) ?_).change (by ring)
  rw [turn_mean]
  exact loop_one h p.turn hj ρ

theorem loop_three (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j) (ρ : Pins s) :
    l.Near ε (loopMean A u v a b ρ (s.centered j) (s.centered j) (s.centered j) (s.innov j))
      (5*two.root/2) := by
  refine (loop_step h p hj hj.X hj.X hj.Z
    (fun _ hk => tri_BZX h p.row hk hj hj ρ)
    (fun _ hk => tri_BXX h p.flip.row hk hj hj ρ) (r := 5*two.root/4) ?_).change (by ring)
  rw [turn_mean]
  exact loop_two h p.turn hj ρ

theorem loop_four (h : l.Regular J) (p : LoopAt A u v a b) (hj : l.Timed J ε j) (ρ : Pins s) :
    l.Near ε (loopMean A u v a b ρ (s.centered j) (s.centered j) (s.centered j) (s.centered j))
      (4*two.root) := by
  refine (loop_step h p hj hj.X hj.X hj.X
    (fun _ hk => tri_BXX h p.row hk hj hj ρ)
    (fun _ hk => tri_BXX h p.flip.row hk hj hj ρ) (r := 5*two.root/2) ?_).change (by ring)
  rw [turn_mean]
  exact loop_three h p.turn hj ρ

end Cut
end Triadic.Fine
