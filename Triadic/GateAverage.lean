import Triadic.Gates

/-! # Moving an indicator into a graph product -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

variable {d : ℤ}

theorem Raw.pair (h : l.Raw J B m) (hs : l.Readable J) (hb : pts B ⊆ A)
    (hφ : l.Controlled A ρ φ) : l.Pairing true 0 A ∅ ρ (words B m) φ :=
  pair_direct hs (empty_subset _) hb (.inl rfl) (h.major hs) hφ

theorem Pairing.div_t (h : l.Pairing true d A R ρ (words B m) φ) (n : ℕ) :
    l.Pairing true (d-2*n) A R ρ (words B m) (fun i x => φ i x/s.t i^n) := by
  apply (Rate.div_t h n).of_eq
  exact Eventually.of_forall fun _ => by
    simp only [avgPins,div_eq_mul_inv,← mul_assoc,mass_mul]

theorem Pairing.new_gate (he : e ∉ B)
    (h : l.Pairing true d A R ρ (words (Insert.insert e B) (writeOn m {e} (s.edges j))) φ) :
    l.Pairing true (d-4) A R ρ (words B m) (fun i x => gate s j e i x * φ i x) := by
  apply Rate.of_eq (h.div_t 2)
  refine Eventually.of_forall fun _ => mass_congr fun _ _ => ?_
  dsimp only [words,gate]
  rw [write_one he,Tower.edges,s.cone_A]
  ring

theorem Raw.new_gate (h : l.Raw J B m) (hs : l.Readable J) (hb : pts B ⊆ A)
    (he : e ∉ B) (hea : e ⊆ A) (hj : l.Below j J)
    (hφ : l.Controlled A ρ φ) :
    l.Pairing true (-4) A ∅ ρ (words B m) (fun i x => gate s j e i x * φ i x) := by
  have hh : pts (insert e B) ⊆ A := by
    intro v hv
    obtain ⟨f,hf,hvf⟩ := mem_pts.mp hv
    rcases mem_insert.mp hf with rfl|hh
    · exact hea hvf
    exact hb (pts_edge hh hvf)
  exact Pairing.new_gate (d := 0) (j := j) (m := m) he ((h.add hj e).pair hs hh hφ)

theorem Raw.old_gate (h : l.Raw J B m) (hs : l.Readable J) (hb : pts B ⊆ A)
    (he : e ∈ B) (hj : l.Below j J)
    (hφ : l.Controlled A ρ φ)
    (hh : ∀ k, l.Below k J →
      l.Pairing true (-4) A ∅ ρ (words B (writeOn m {e} (s.edges k))) φ) :
    l.Pairing true (-4) A ∅ ρ (words B m) (fun i x => gate s j e i x * φ i x) := by
  obtain ⟨k,hk,h₀⟩ := h.collapse hs hb he hj
  apply ((h₀ hφ).add (hh k hk)).of_eq
  filter_upwards with i
  rw [avgPins,avgPins,avgPins,← mass_add]
  exact mass_congr fun _ _ => by ring

theorem Raw.either_gate (h : l.Raw J B m) (hs : l.Readable J) (hb : pts B ⊆ A)
    (hea : e ⊆ A) (hj : l.Below j J)
    (hφ : l.Controlled A ρ φ)
    (hh : e ∈ B → ∀ k, l.Below k J →
      l.Pairing true (-4) A ∅ ρ (words B (writeOn m {e} (s.edges k))) φ) :
    l.Pairing true (-4) A ∅ ρ (words B m) (fun i x => gate s j e i x * φ i x) := by
  by_cases he : e ∈ B
  · exact h.old_gate hs hb he hj hφ (hh he)
  exact h.new_gate hs hb he hea hj hφ

end Cut
end Triadic.Fine
