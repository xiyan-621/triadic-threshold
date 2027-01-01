import Triadic.ProbeExpansion

/-! # Second-order expansion of the uncensored response -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}


theorem drop_t_sq {d : ℤ} {f : ℕ → ℝ} (h : l.H d (fun i => s.t i^2*f i)) :
    l.H (d-4) f := by
  apply (h.div_t 2).of_eq
  exact Eventually.of_forall fun i => by
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (s.positive i).ne')]

theorem probe_first (h : l.Regular J) (hj : l.Timed J ε j) :
    l.Near ε (mean (probes s j)) (two.F two.root) :=
  hj.F.move ((drop_t_sq (mean_probe h hj).rate).up (by decide))

theorem probe_second (h : l.Regular J) (hj : l.Timed J ε j) :
    l.Near ε (mean (fun i x => probes s j i x^2)) (bookMoment two.root) := by
  have h₀ := hj.near.prec.const 1
  have hm := (((h₀.add ((hj.near.pow 2).scale 8)).add ((hj.near.pow 4).scale (19/2))).add
    ((hj.near.pow 6).scale 3)).add ((hj.near.pow 8).div 4)
  exact hm.replace (h.moment hj.le) (by decide)

theorem mean_quadratic (h : l.Regular J) (hj : l.Timed J ε j) :
    l.Near ε (mean (fun i x => quadratic (probes s j i x)))
      ((bookMoment two.root + two.F two.root)/2) := by
  apply (((probe_second h hj).add (probe_first h hj)).div 2).of_eq
  filter_upwards with i
  unfold mean endpointsAvg
  rw [← mass_add,div_eq_mul_inv,← mass_mul]
  apply mass_congr
  intro x _
  simp only [quadratic]
  ring

theorem raw_mean_error (h : l.Readable J) (hj : l.Below j J) :
    l.O (-8) (fun i => mean (replies s j) i - s.c i * mean (probes s j) i -
      s.c i^2 * mean (fun i x => quadratic (probes s j i x)) i / s.t i^2) := by
  have he : l.O (-8) (mean (fun i x => replies s j i x - s.c i * probes s j i x -
      s.c i^2 * quadratic (probes s j i x) / s.t i^2)) :=
    on_mean fun x hx => raw_series (x := fun i => x i 0) (y := fun i => x i 1)
      h hj (mean_ne hx)
  apply he.of_eq
  filter_upwards with i
  unfold mean endpointsAvg
  simp only [mass_sub,div_eq_mul_inv,mass_mul,mass_smul]

theorem mean_reply (h : l.Regular J) (hj : l.Timed J ε j) :
    l.Near ε (fun i => s.t i^2 * (mean (replies s j) i - s.c i * two.F (s.x i (j i))))
      (two.critical * (8*two.root+6*two.root^3) +
       two.critical^2 * ((bookMoment two.root + two.F two.root)/2)) := by
  have hc := hj.near.prec.c
  have hh := (hc.mul (mean_probe h hj)).add ((hc.pow 2).mul (mean_quadratic h hj))
  apply hh.replace (d := 4 + -8) _ (by decide)
  apply (times_t_sq (raw_mean_error h.read hj.le)).of_eq
  filter_upwards with i
  have ht := s.positive i
  field_simp
  ring

end Cut
end Triadic.Fine
