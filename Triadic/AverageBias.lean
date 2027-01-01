import Triadic.RootAverages

/-! # Averaging the response, with the contribution on occupied pairs removed -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def Tower.totalError (s : Tower) (i j : ℕ) := 2*(s.data i).run.total j / s.t i^6
def Tower.occupied (s : Tower) (j : ℕ → ℕ) : Factor s :=
  fun i x => s.B i (j i+1) (duo (x 0) (x 1)) * s.rawOdds i (j i) (x 0) (x 1)

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {d : ℤ} {F : Factor s}

theorem response_identity (s : Tower) (j : ℕ → ℕ) (i : ℕ) :
    s.x i (j i+1) = s.totalError i (j i+1) + mean (replies s j) i -
      mean (s.occupied j) i / s.t i^2 := by
  rw [← average_B,show s.totalError i (j i+1) = _ from (average_Z s i (j i+1)).symm]
  unfold mean endpointsAvg
  rw [div_eq_mul_inv,← mass_mul,← mass_add,← mass_sub]
  refine mass_congr fun x _ => ?_
  have he := s.W_step i (j i) (x 0) (x 1)
  rw [s.cone_A,Tower.W] at he
  unfold Tower.occupied replies
  simp only [div_eq_mul_inv] at he
  linarith only [he]

theorem Readable.mean_raw (hs : l.Readable J) (hj : l.Below j J)
    (hc : l.Counts J ∅ 2 true d) (hd : -4 ≤ d) :
    l.O d (fun i => mean (replies s j) i - s.c i * two.F (s.x i (j i))) := by
  have hh : l.O (-4) (mean (fun i x => replies s j i x - s.c i*probes s j i x)) :=
    on_mean fun x hx => raw_diff (x := fun i => x i 0) (y := fun i => x i 1)
      hs hj (mean_ne hx)
  apply ((hh.up hd).add (hs.mean_offers hj hc (by omega))).of_eq
  exact Eventually.of_forall fun _ => by
    unfold mean endpointsAvg
    rw [mass_sub,mass_smul,sub_add_sub_cancel]

theorem mass_B_rate (hs : l.Readable J) (hj : l.Below j J)
    (h : ∀ x : Pins s, (∀ᶠ i in l.L, x i ∈ pinned {0,1} ∅ (anyPins s i)) →
      l.O d (fun i => F i (x i))) :
    l.O d (mean (fun i x => s.B i (j i) (duo (x 0) (x 1))*F i x)) := by
  have hh : l.O 0 (mean (fun i x => |s.B i (j i) (duo (x 0) (x 1))|)) :=
    (hs.x_bound hj).soft.of_eq (Eventually.of_forall fun i => by
      simp only [mean,abs_of_nonneg (s.B_nonneg _ _),average_B])
  have hp := mass_rate (G := atEdge (s.edges j)) (F := F) h hh
  rw [add_zero] at hp
  exact hp.of_eq (Eventually.of_forall fun _ => mass_congr fun _ _ => mul_comm _ _)

theorem Readable.occupied (hs : l.Readable J) (hj : l.Below (fun i => j i+1) J) :
    l.O 0 (mean (s.occupied j)) :=
  mass_B_rate (F := replies s j) hs hj fun x hx =>
    raw_rate (x := fun i => x i 0) (y := fun i => x i 1) hs hj.prev (mean_ne hx)

theorem Readable.scalar (hs : l.Readable J) :
    l.H (-6) (fun i => s.totalError i (J i)) := by
  apply ((Rate.const (2*√(massBound (reserve s.K) s.α))).div_t 3).of_le
  filter_upwards [hs] with i hi
  have ht := s.positive i
  have he := ((s.data i).run.scalar hi.2.1 hi.2.2).le
  change |(s.data i).run.total (J i)| ≤ √(s.H i) at he
  rw [s.H_eq,show s.t i^6 = (s.t i^3)^2 by ring,sqrt_mul s.mass_pos.le,
    sqrt_sq (by positivity)] at he
  rw [Tower.totalError,abs_div,abs_mul,abs_of_pos (pow_pos ht 6),abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (le_abs_self _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (pow_pos ht 3).le]

theorem bias_at (hs : l.Readable J) (hj : l.Below (fun i => j i+1) J)
    (hs' : l.Readable (fun i => j i+1))
    (hc : l.Counts J ∅ 2 true d) (hd : -4 ≤ d) :
    l.O d (fun i => s.bias i (j i)) := by
  have he := hs.mean_raw hj.prev hc hd
  have ho := (hs.occupied hj).div_t 2
  apply ((he.neg.sub (hs'.scalar.soft.up (by omega))).add (ho.up hd)).of_eq
  exact Eventually.of_forall fun i => by rw [Tower.bias,response_identity s j];ring

end Cut
end Triadic.Fine
