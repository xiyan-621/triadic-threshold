import Triadic.OldCorrection

/-! # Local substitution to the next order -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

variable {b : Bool}

theorem stable_all (u v : ℕ) : Stable (fun _ => True) u v := by
  intro _ _ _ _ _ _ _
  trivial

theorem second_cancel (h : l.Regular J) (p : Base A B u v) (hm : l.Mixed J B m)
    (hj : l.Below (fun i => j i+1) J) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words B m) (fun i => s.secondPart u v i (j i)) := by
  obtain ⟨f,hf⟩ := p.nonempty
  have hc := hm.centre hf
  have h₁ := Tests.quadratic (Regular.test h u v f) h.read hj.prev (stable_all u v)
    (p.site hf) trivial hm.raw hc ρ
  have h₂ := Tests.book (Regular.test h u v f) h.read hj.prev (stable_all u v)
    (p.site_full hf) trivial (hm.raw.add hj _) (hc.away
      (by simpa using ne_of_mem_of_not_mem hf p.absent) _) ρ
  have h₃ := Pairing.new_gate (j := fun i => j i+1) (m := m) p.absent h₂
  apply (((h₁.smul (l.rateC.pow 2).soft).div_t 2).sub (h₃.smul l.rateC.soft)).congr
  refine Eventually.of_forall fun i x _ => ?_
  rw [Tower.secondPart,gate,edge_duo,s.cone_A]
  ring

theorem bias_cancel (h : l.Regular J) (p : Base A B u v) (hm : l.Mixed J B m)
    (hj : l.Below (fun i => j i+1) J) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words B m) (fun i _ => s.bias i (j i)) := by
  have hh : l.O (-4) (avgPins A ∅ ρ (words B m)) :=
    h.facts.2.1 (empty_subset _) p.inside ⟨p.small.weaken,by simp⟩ p.nonempty hm ρ
  exact Pairing.constant hh (h.facts.2.2 j hj)

theorem fine_insert (h : l.Regular J) (H : Replacement A ∅ B u v 3 b) (hf : Flat B)
    (hm : l.Mixed J (without B u v) m) (hj : l.Below (fun i => j i+1) J) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words (without B u v) m) (fun i x =>
      s.rawGap A u v i (j i) x - s.lin i (j i) * s.reuse A u v j i x) := by
  have p := H.base hf
  have h₀ := pair_rest h.read H hm hj ρ
  have h₁ := second_cancel h p hm hj ρ
  have h₂ := old_correction h p hm.raw hj.prev ρ
  have h₃ := bias_cancel h p hm hj ρ
  apply (((h₀.add h₁).add h₂).add h₃).congr
  exact Eventually.of_forall fun _ _ _ => by ring

end Cut
end Triadic.Fine
