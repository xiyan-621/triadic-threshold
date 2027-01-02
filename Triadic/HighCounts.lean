import Triadic.Exception

/-! # Improving on the fluctuation scale on all flat patterns of credit at least five -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

theorem no_contribution (h : l.Regular J) (p : Base A B u v)
    (hc : 5 ≤ credit ∅ (insert {u,v} B)) (hm : l.Mixed J B m)
    (hj : l.Below j J) (ha : a ∈ A \ {u,v}) (he : ({v,a} : Edge ℕ) ∉ B) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words B m)
      (fun i x => gate s j {v,a} i x * gate s j {u,a} i x) := by
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  have hva := touch (by simp : v ∈ ({u,v} : Edge ℕ)) ha'
  have hd := on_insert_edge p.inside (pair_in p.cv ha)
  have hd' := p.small.chord hva
  have hm' := hm.raw.add hj ({v,a} : Edge ℕ)
  apply Pairing.new_gate (d := -4) he
  have hh := hm'.either_gate h.read hd (pair_in p.cu ha) hj (Controlled.one l A ρ)
  simp only [mul_one] at hh
  apply hh
  intro he' k hk
  have hne : ({u,a} : Edge ℕ) ≠ {v,a} := by
    intro heq
    have := endpoints_cases heq
    have := p.diff
    omega
  obtain ⟨f,hf,hf',hl⟩ := p.survivor hc ha' ((mem_insert.mp he').resolve_left hne)
  have hf₀ := ne_of_mem_of_not_mem hf he
  have hcf := ((hm.centre hf).away (D := {{v,a}}) (by simpa using hf₀) (s.edges j)).away
    (D := {{u,a}}) (by simpa using hf') (s.edges k)
  apply (h.loose hd hd' (hm'.update hk _) (mem_insert_of_mem hf) hl hcf ρ).of_eq
  exact Eventually.of_forall fun _ => mass_congr fun _ _ => mul_one _

theorem high_strip (h : l.Regular J) (p : Base A B u v)
    (hc : 5 ≤ credit ∅ (insert {u,v} B)) (hm : l.Mixed J B m)
    (hj : l.Below j J) (ha : a ∈ A \ {u,v}) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words B m) (strip (s.edges j) u v a) := by
  by_cases he : ({u,a} : Edge ℕ) ∈ B
  · apply (no_contribution h p hc hm hj ha (p.missing _ he) ρ).congr
    exact Eventually.of_forall fun i x _ => by rw [s.strip_gate,mul_comm]
  apply (no_contribution h p.flip (by rwa [pair_comm]) hm hj (by rwa [pair_comm]) he ρ).congr
  exact Eventually.of_forall fun i x _ => s.strip_gate _ _ _ _ i x

theorem high_reuse (h : l.Regular J) (p : Base A B u v)
    (hc : 5 ≤ credit ∅ (insert {u,v} B)) (hm : l.Mixed J B m)
    (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words B m) (s.reuse A u v j) :=
  Pairing.sum (S := A \ {u,v}) (F := fun i x a => strip (s.edges j) u v a i x)
    fun _ ha => high_strip h p hc hm hj ha ρ

theorem Regular.clears (h : l.Regular J) : l.Clears J ∅ 3 false (-7) := by
  intro A B u v m j H hm hj ρ
  obtain ⟨hf,hc⟩ := H.level.fine rfl
  have hr := high_reuse h (H.base hf) (by rw [without,insert_erase H.mem];exact hc) hm hj.prev ρ
  have hh := fine_insert h H hf hm hj ρ
  exact ((hh.add (hr.smul (h.read.lin_rate hj.prev).soft)).hard (by decide)).congr
    (Eventually.of_forall fun _ _ _ => (sub_add_cancel _ _).symm)

theorem Regular.high (h : l.Regular J) : l.Counts J ∅ 3 false (-7) :=
  transfer h.read h.approx h.short ⟨by simp,by simp⟩ h.clears

end Cut
end Triadic.Fine
