import Triadic.ReplyExpansion

/-! # The correction for pairs that the process has already occupied -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}


theorem Timed.next (hj : l.Timed J ε j) (h : l.Regular J)
    (hk : l.Below (fun i => j i+1) J) : l.Timed J ε (fun i => j i+1) :=
  ⟨hk,((hj.F.scale two.critical).change at_xi).replace (h.drift hk) (by decide)⟩

theorem occupied_error (hs : l.Readable J) (hk : l.Below (fun i => j i+1) J) :
    l.O (-4) (fun i => mean (s.occupied j) i -
      (s.c i * testedOffers (s.innov (fun i => j i+1)) j i +
       s.c i^2 * mean (fun i x => probes s j i x^2) i)) := by
  let y : Factor s := fun i x => s.c i * probes s j i x
  let r : Factor s := replies s j
  let w : Factor s := atEdge (s.edges (fun i => j i+1))
  have h₁ : l.O (-4) (mean (fun i x => w i x * (r i x-y i x))) :=
    mass_B_rate (F := fun i x => r i x-y i x) hs hk fun x hx =>
      raw_diff (x := fun i => x i 0) (y := fun i => x i 1) hs hk.prev (mean_ne hx)
  have hy (x : Pins s) (hx : ∀ᶠ i in l.L, x i ∈ pinned {0,1} ∅ (anyPins s i)) :
      l.O 0 (fun i => y i (x i)) :=
    l.rateC.soft.mulR (hs.common_rate (x := fun i => x i 0) (y := fun i => x i 1)
      hk.prev (mean_ne hx)).book
  have h₂ : l.O (-4) (mean (fun i x => (r i x - y i x) * y i x)) :=
    on_mean fun x hx =>
      (raw_diff (x := fun i => x i 0) (y := fun i => x i 1) hs hk.prev
        (mean_ne hx)).mulR (hy x hx)
  have h₃ : l.O (-4) (mean (fun i x => w i x * (r i x / s.t i^2 * y i x))) :=
    mass_B_rate (F := fun i x => r i x / s.t i^2 * y i x) hs hk fun x hx =>
      ((raw_rate (x := fun i => x i 0) (y := fun i => x i 1) hs hk.prev
        (mean_ne hx)).div_t 2).mulR (hy x hx)
  apply ((h₁.add h₂).sub h₃).of_eq
  filter_upwards with i
  unfold testedOffers mean endpointsAvg
  rw [← mass_smul,← mass_smul,← mass_add,← mass_sub,← mass_add,← mass_sub]
  apply mass_congr
  intro x _
  have he := s.W_step i (j i) (x 0) (x 1)
  rw [s.cone_A,Tower.W] at he
  dsimp only [w,r,y,atEdge,Tower.occupied,Tower.edges,Tower.innov,replies]
  linear_combination (s.c i * probes s j i x) * he

theorem mean_occupied (h : l.Regular J) (hj : l.Timed J ε j)
    (hk : l.Below (fun i => j i+1) J) :
    l.Near ε (mean (s.occupied j)) (two.critical * (3*two.root + two.root^3) +
      two.critical^2 * bookMoment two.root) := by
  have hc := hj.near.prec.c
  have hh := (hc.mul (innovation_mean h hj (hj.next h hk))).add
    ((hc.pow 2).mul (probe_second h hj))
  exact hh.replace (occupied_error h.read hk) (by decide)

end Cut
end Triadic.Fine
