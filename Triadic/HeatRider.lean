import Triadic.HeatQuestion
import Triadic.AllowanceTest

/-! # Appending the heat test to any path plan -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
namespace Normal.Barrier
variable {V : Type} [Fintype V] {A : Palette} {S I : Cert V} {i : Trial V}
  {p h l D b : ℝ}

variable (w : Barrier D b)

def ticket (V : Type) [Fintype V] (l h : ℝ) : Rider V where
  price A p S I := if w.Small p l h then w.guard l h A p S I else 0
  nn A p S I := by
    split
    · exact w.guard_nonneg _ _ _ _ _ _
    exact le_rfl
  fair A p hp hp' := by
    by_cases ht : w.Small p l h
    · simp only [if_pos ht]
      exact w.guard_fair ht A hp hp'
    intro S I i ho hi he
    simp [ht]

theorem ticket_start (V : Type) [Fintype V] (hD : 0 < D) (hl : 0 ≤ l)
    (A : Palette) (p h : ℝ) :
    (w.ticket V l h).price A p ∅ (coords V A) ≤ w.cost := by
  simp only [ticket]
  split
  · exact w.guard_start V hD hl A p h
  have hd := w.d_pos
  exact (price_pos w.a_pos (by positivity : 0 ≤ D+2*w.d) _).le

theorem ticket_bound (hc : w.Small p l h) (ha : Active A p l I)
    (ht : (w.ticket V l h).price A p S I < 1)
    (hc' : |(graph A S).card * h^2 - D| ≤ w.d) :
    h*balanceSum A p S I + b < -w.a/2 := by
  simp only [ticket,if_pos hc,guard,if_pos ha] at ht
  apply w.forbid _ _ ht
  · rw [remaining]; linarith only [(abs_le.mp hc').2]
  rw [remaining]; linarith only [(abs_le.mp hc').1]

end Normal.Barrier
end Triadic
