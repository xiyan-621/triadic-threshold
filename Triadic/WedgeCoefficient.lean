import Triadic.WedgeMean

/-! # Solving the two mixed time recurrences -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

def movingWedge (s : Tower) (A : SetOf) (u v a : ℕ) (ρ : Pins s)
    (M : Kernel s) (i r : ℕ) :=
  wedgeMean A u v a ρ (s.centered (fun _ => r)) M i

theorem wedge_eval (s : Tower) (A : SetOf) (u v a : ℕ) (ρ : Pins s) (M : Kernel s)
    (j : ℕ → ℕ) :
    (fun i => movingWedge s A u v a ρ M i (j i)) = wedgeMean A u v a ρ (s.centered j) M :=
  rfl

theorem wedge_origin (s : Tower) (A : SetOf) (u v a : ℕ) (ρ : Pins s) (M : Kernel s) (i : ℕ) :
    movingWedge s A u v a ρ M i 0 = 0 := by
  simp [movingWedge,wedgeMean,Tower.centered,s.X_zero,Names.mass]

theorem wedge_XZ (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) (ρ : Pins s) :
    l.Near ε (wedgeMean A u v a ρ (s.centered j) (s.innov k)) two.root := by
  rw [← wedge_eval]
  refine h.sum_errors A (movingWedge s A u v a ρ (s.innov k))
    (wedge_origin _ _ _ _ _ _ _) two.root ?_ hj hk
  intro r n hn hk'
  exact (wedge_equation (j := n) h p hn hk'.Z ρ (wedge_noise h p hn hk' ρ)).change (zero_add _)

theorem wedge_ZX (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) (ρ : Pins s) :
    l.Near ε (wedgeMean A u v a ρ (s.innov j) (s.centered k)) two.root := by
  apply (wedge_XZ h p.swap hk hj ρ).of_eq
  filter_upwards with i
  unfold wedgeMean
  congr 1
  exact mass_congr fun _ _ => mul_comm _ _

theorem wedge_XX (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (hk : l.Timed J ε k) (ρ : Pins s) :
    l.Near ε (wedgeMean A u v a ρ (s.centered j) (s.centered k)) (3*two.root) := by
  rw [← wedge_eval]
  refine h.sum_errors A (movingWedge s A u v a ρ (s.centered k))
    (wedge_origin _ _ _ _ _ _ _) (3*two.root) ?_ hj hk
  intro r n hn hk'
  exact (wedge_equation (j := n) h p hn hk'.X ρ (wedge_ZX h p hn hk' ρ)).change (by ring)

end Cut
end Triadic.Fine
