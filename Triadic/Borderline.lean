import Triadic.SumErrors

/-! # The two terms surviving at credit four -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

theorem Regular.rises (h : l.Regular J) (hf : Flat B) (hc : 4 ≤ credit ∅ B) :
    l.Rises J ∅ B 3 false (-7) := by
  constructor
  · intro A D m _ hd H hh hm ρ
    have hn : D.Nonempty := by
      by_contra hn
      have he : credit ∅ ∅ = 0 := by
        rw [credit,show pts (∅ : Edges) = ∅ by ext;simp];simp
      rw [not_nonempty_iff_eq_empty.mp hn,he] at hh
      omega
    exact h.high (empty_subset _) hd H hn hm ρ
  exact fun h' hf' hh => ⟨h',fun _ => ⟨hf' hf,by omega⟩⟩

theorem Regular.border (h : l.Regular J) (H : Replacement A ∅ B u v 3 true) (hf : Flat B)
    (hc : 4 ≤ credit ∅ B) (hm : l.Mixed J (without B u v) m)
    (hj : l.Below (fun i => j i+1) J) (ρ : Pins s) :
    l.Pairing false (-7) A ∅ ρ (words (without B u v) m) (fun i x =>
      s.X i (j i+1) (edge x {u,v}) - s.Z i (j i+1) (edge x {u,v}) -
      s.back A ∅ (without B u v) v i (j i)*s.X i (j i) (edge x {u,v}) -
      s.lin i (j i)*s.reuse A u v j i x) := by
  have h₁ := (fine_insert h H hf hm hj ρ).hard (by decide : (-8:ℤ) < -7)
  have h₂ := (h.rises hf hc).polynomial h.read H hm hj.prev ρ
  apply (h₁.add h₂).congr
  exact Eventually.of_forall fun _ _ _ => by dsimp only [Tower.rawGap,Tower.centered];ring

theorem times_t_sq {b : Bool} {d : ℤ} {F : ℕ → ℝ} (hf : l.Rate b d F) :
    l.Rate b (4+d) (fun i => s.t i^2 * F i) :=
  (Rate.zpow_t 2).mul hf

theorem Regular.border_scaled (h : l.Regular J) (H : Replacement A ∅ B u v 3 true) (hf : Flat B)
    (hc : 4 ≤ credit ∅ B) (hm : l.Mixed J (without B u v) m)
    (hj : l.Below (fun i => j i+1) J) (ρ : Pins s) :
    l.H (-3) (fun i => s.t i^2 * Names.mass A ∅ (ρ i)
      (fun x => words (without B u v) m i x * s.X i (j i+1) (edge x {u,v})) -
      s.back A ∅ (without B u v) v i (j i) * (s.t i^2 * Names.mass A ∅ (ρ i)
        (fun x => words (without B u v) m i x * s.X i (j i) (edge x {u,v}))) -
      (s.t i^2 * Names.mass A ∅ (ρ i)
        (fun x => words (without B u v) m i x * s.Z i (j i+1) (edge x {u,v})) +
       s.lin i (j i) * (s.t i^2 * Names.mass A ∅ (ρ i)
        (fun x => words (without B u v) m i x * s.reuse A u v j i x)))) := by
  apply (times_t_sq (h.border H hf hc hm hj ρ)).of_eq
  filter_upwards with i
  simp only [avgPins,mul_sub,mass_sub,mul_left_comm (words _ _ _ _) (s.back _ _ _ _ _ _),
    mul_left_comm (words _ _ _ _) (s.lin _ _),mass_smul]
  ring

end Cut
end Triadic.Fine
