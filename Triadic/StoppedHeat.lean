import Triadic.HeatBarrier

/-! # A stopped price that is valid on every branch -/
noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace Triadic
namespace Normal

namespace Barrier
variable {V b : ℝ} (w : Barrier V b)

/-- The variables are signed innovation and remaining variance. -/
def pay (r z : ℝ) :=
  if w.d ≤ r then min 1 (price w.a r (z+(b+w.a))) else 0

theorem pay_nn (r z : ℝ) : 0 ≤ w.pay r z := by
  rw [pay]
  split
  next h => exact le_min zero_le_one (price_pos w.a_pos (w.d_pos.le.trans h) _).le
  exact le_rfl

theorem start (hv : 0 < V) : w.pay (V+2*w.d) 0 ≤ w.cost := by
  rw [pay,if_pos (by linarith only [w.d_pos,hv]),zero_add]
  exact min_le_right _ _

theorem forbid {r z : ℝ} (hr : w.d ≤ r) (hr' : r ≤ 3*w.d) (hp : w.pay r z < 1) :
    z + b < -w.a/2 := by
  by_contra! hn
  rw [pay,if_pos hr] at hp
  exact not_lt.mpr (le_min le_rfl (w.terminal _ _ hr hr' (by linarith))) hp

structure Small (p l h : ℝ) : Prop where
  prob : p ≤ 1/2
  epsP : p ≤ w.ε
  epsL : l ≤ w.ε
  jump : 2*|h| ≤ w.ε
  square : h^2 ≤ w.ε
  safe : h^2 < w.d
  nonzero : h ≠ 0
  cap : l ≤ 1

theorem pay_step {r z p l W h : ℝ} (hc : w.Small p l h) (hr : r ≤ V+2*w.d)
    (hp : 0 ≤ p) (hW : 1 ≤ W) (hW' : W-1 ≤ l) :
    (1-p)*w.pay r (z+missShift p W h) + p*w.pay (r-h^2) (z+W*h) ≤ w.pay r z := by
  by_cases hd : w.d ≤ r
  · have hr₀ := w.d_pos.trans_le hd
    have hs := hc.safe.trans_le hd
    have hf := clip_fair (x := z+(b+w.a)) w.a_pos hr₀.le w.accurate hd hr hp hc.prob
      hW (by linarith only [hW',hc.cap]) hc.epsP (hW'.trans hc.epsL)
        hc.jump hc.square hc.nonzero hs
    simp only [pay,if_pos hd]
    rw [add_right_comm z (missShift _ _ _),add_right_comm z (W*h)]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp)) hf
    split
    · exact le_rfl
    exact le_min zero_le_one (price_pos w.a_pos (sub_nonneg.mpr hs.le) _).le
  have hh : ¬w.d ≤ r-h^2 := by linarith only [hd,sq_nonneg h]
  simp [pay,hd,hh]

end Barrier
end Normal
end Triadic
