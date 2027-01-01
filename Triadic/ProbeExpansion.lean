import Triadic.CycleProduct

/-! # The expected number of available books at a root pair -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}


theorem probe_split (s : Tower) (j : ℕ → ℕ) (i : ℕ) :
    mean (probes s j) i = mean (s := s) (fun _ _ => 1) i +
      2 * avgPins baseThree ∅ (anyPins s)
        (fun i x => s.B i (j i) (edge x {2,0}) * s.B i (j i) (edge x {2,1})) i +
      (1/2) * avgPins baseFour ∅ (anyPins s) (fullLoop s j 0 2 3 1) i := by
  have h := s.spine_mean (fun _ _ => 1) j i
  simp only [testedOffers,atEdge,one_mul] at h
  rw [h]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg (2 * ·) ?_))
    (congrArg (1/2 * ·) ?_)
  · apply mass_congr
    intro x _
    simp only [words,word,solid,prod_singleton,Tower.edges,one_mul,pair_comm]
  apply mass_congr
  intro x _
  dsimp only [words]
  rw [tri_word four_site]
  simp only [Tower.edges,one_mul,fullLoop,pair_comm]
  ring

theorem mean_probe (h : l.Regular J) (hj : l.Timed J ε j) :
    l.Near ε (fun i => s.t i^2 * (mean (probes s j) i - two.F (s.x i (j i))))
      (8*two.root+6*two.root^3) := by
  have h₀ : l.Near ε (fun i => s.t i^2 * (mean (s := s) (fun _ _ => 1) i - 1)) 0 := by
    exact hj.near.prec.small ((times_t_sq (l.unit_volume (ρ := anyPins s)
      (empty_subset {0,1}) (Eventually.of_forall fun _ => by simp))).up (by decide))
  have hp : LoopAt baseFour 0 2 3 1 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h₁ := path_product h two_site.rotate hj (anyPins s)
  have h₂ := cycle_product h hp hj (anyPins s)
  apply (((h₀.add (h₁.scale 2)).add (h₂.scale (1/2))).change
    (b := 8*two.root+6*two.root^3) (by ring)).of_eq
  exact Eventually.of_forall fun i => by rw [probe_split,two_F];ring

end Cut
end Triadic.Fine
