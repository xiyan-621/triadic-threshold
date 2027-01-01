import Triadic.SupportMoves

/-! # Linear estimates for an inserted factor -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {A R : SetOf} {ρ : Pins s}
  {b : Bool} {d e : ℤ} {η φ ψ : Factor s} {c : ℕ → ℝ}

def Pairing (l : Cut s) (b : Bool) (d : ℤ) (A R : SetOf) (ρ : Pins s) (η φ : Factor s) :=
  l.Rate b d (avgPins A R ρ (fun i x => η i x * φ i x))

theorem Pairing.congr (h : l.Pairing b d A R ρ η φ)
    (he : ∀ᶠ i in l.L, ∀ x ∈ pinned A R (ρ i), ψ i x = φ i x) :
    l.Pairing b d A R ρ η ψ :=
  Rate.of_eq h (he.mono fun _ hi => mass_congr fun x hx => by dsimp only;rw [hi x hx])

theorem Pairing.add (h : l.Pairing b d A R ρ η φ) (k : l.Pairing b d A R ρ η ψ) :
    l.Pairing b d A R ρ η (fun i x => φ i x + ψ i x) :=
  (Rate.add h k).of_eq (Eventually.of_forall fun _ => by simp only [avgPins,mul_add,mass_add])

theorem Pairing.sub (h : l.Pairing b d A R ρ η φ) (k : l.Pairing b d A R ρ η ψ) :
    l.Pairing b d A R ρ η (fun i x => φ i x - ψ i x) :=
  (Rate.sub h k).of_eq (Eventually.of_forall fun _ => by simp only [avgPins,mul_sub,mass_sub])

theorem Pairing.mul (h : l.Pairing b d A R ρ η φ) (k : l.Rate b e c) :
    l.Pairing b (d+e) A R ρ η (fun i x => φ i x * c i) :=
  (Rate.mul h k).of_eq (Eventually.of_forall fun _ => by simp only [avgPins,← mul_assoc,mass_mul])

theorem Pairing.smul (h : l.Pairing b d A R ρ η φ) (k : l.Rate b 0 c) :
    l.Pairing b d A R ρ η (fun i x => c i * φ i x) := by
  have hh := h.mul k
  rw [add_zero] at hh
  exact hh.congr (Eventually.of_forall fun _ _ _ => mul_comm _ _)

theorem Pairing.scale (h : l.Pairing b d A R ρ η φ) (a : ℝ) :
    l.Pairing b d A R ρ η (fun i x => a * φ i x) := h.smul (Rate.const a)

theorem Pairing.up (h : l.Pairing b d A R ρ η φ) (he : d ≤ e) :
    l.Pairing b e A R ρ η φ := Rate.up h he
theorem Pairing.soft (h : l.Pairing b d A R ρ η φ) :
    l.Pairing true d A R ρ η φ := Rate.soft h
theorem Pairing.hard (h : l.Pairing b d A R ρ η φ) (he : d < e) :
    l.Pairing false e A R ρ η φ := Rate.hard h he

theorem Pairing.sum {α : Type} {S : Finset α} {F : ∀ i, Map (s.V i) → α → ℝ}
    (h : ∀ a ∈ S, l.Pairing b d A R ρ η (fun i x => F i x a)) :
    l.Pairing b d A R ρ η (fun i x => ∑ a ∈ S, F i x a) := by
  refine (Rate.sum (F := fun i a => Names.mass A R (ρ i) (fun x => η i x * F i x a)) h).of_eq ?_
  exact Eventually.of_forall fun i => by simp only [avgPins,mul_sum,mass_sum]

theorem Pairing.constant (h : l.Rate b d (avgPins A R ρ η)) (k : l.Rate b e c) :
    l.Pairing b (d+e) A R ρ η (fun i _ => c i) :=
  (h.mul k).of_eq (Eventually.of_forall fun _ => by rw [avgPins,mass_mul];rfl)

variable {S : SetOf} {J : ℕ → ℕ} {B P : Edges} {m : Ink s} {f : Edge ℕ}

theorem Pairing.move (h : l.O d (integral A R B ρ (fun i x => φ i x * ψ i x) m)) :
    l.Pairing true d A R ρ (mix φ B m) ψ :=
  h.of_eq (Eventually.of_forall fun i => mass_congr fun x _ => by unfold mix;ring)

theorem Pairing.insert (K : Kernel s) (hf : f ∉ B)
    (h : l.Rate b d (integral A R (insert f B) ρ φ (writeOn m {f} K))) :
    l.Pairing b d A R ρ (mix φ B m) (fun i x => K i (edge x f)) := by
  apply h.of_eq
  exact Eventually.of_forall fun i => mass_congr fun x _ => by
    unfold mix
    rw [write_one hf];exact mul_assoc _ _ _

theorem Pairing.leg (hf : f ∈ B)
    (h : l.Pairing b d A R ρ (mix φ (B.erase f) m) (fun i x => m i f (edge x f))) :
    l.Rate b d (integral A R B ρ φ m) := by
  apply Rate.of_eq h
  exact Eventually.of_forall fun i => mass_congr fun x _ => by
    unfold mix
    rw [word_erase hf]
    ring

end Triadic.Fine.Cut
