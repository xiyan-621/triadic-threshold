import Triadic.LoopCoefficient

/-! # Linear arithmetic for coefficients of injective averages -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def lit (s : Tower) (j : ℕ → ℕ) (u v : ℕ) : Factor s :=
  fun i x => s.X i (j i) (edge x {u,v})

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}

variable {φ ψ : Factor s} {r w z : ℝ} {g : ℕ → ℝ}

def Contribution (l : Cut s) (ε : ℕ → ℝ) (A : SetOf) (ρ : Pins s) (φ : Factor s) (z : ℝ) :=
  l.Near ε (fun i => s.t i^2 * avgPins A ∅ ρ φ i) z

theorem Contribution.add (h : l.Contribution ε A ρ φ z) (k : l.Contribution ε A ρ ψ w) :
    l.Contribution ε A ρ (fun i x => φ i x + ψ i x) (z+w) := by
  apply (Near.add h k).of_eq
  exact Eventually.of_forall fun _ => by rw [avgPins,mass_add,mul_add];rfl

theorem Contribution.smul (h : l.Contribution ε A ρ φ z) (k : l.Near ε g r) :
    l.Contribution ε A ρ (fun i x => g i * φ i x) (r*z) := by
  apply (Near.mul k h).of_eq
  exact Eventually.of_forall fun _ => by rw [avgPins,mass_smul,mul_left_comm];rfl

theorem Contribution.congr (h : l.Contribution ε A ρ φ z)
    (he : ∀ i, ∀ x ∈ pinned A ∅ (ρ i), ψ i x = φ i x) (hw : z = w) :
    l.Contribution ε A ρ ψ w := by
  apply (Near.change h hw).of_eq
  exact Eventually.of_forall fun i => congrArg _ (mass_congr (he i))

theorem Contribution.finish (h : l.Contribution ε A ρ (fun i x => φ i x - g i) z)
    (hg : l.H 0 g) :
    l.Near ε (fun i => s.t i^2 * (avgPins A ∅ ρ φ i - g i)) z := by
  have hh := l.unit_volume (ρ := ρ) (empty_subset A) (Eventually.of_forall fun _ => by simp)
  apply Near.move h
  apply ((times_t_sq (hh.mulR hg)).up (by decide : (4+ -8:ℤ) ≤ -2)).of_eq
  filter_upwards with i
  have he : Names.mass A ∅ (ρ i) (fun _ => g i) = Names.mass A ∅ (ρ i) (fun _ => 1) * g i := by
    rw [← mass_mul];simp only [one_mul]
  simp only [avgPins,mass_sub,he]
  ring

theorem major_solid (h : l.Readable J) (hj : l.Below j J) (B : Edges) :
    l.MajorOn J B (solid (s.centered j)) :=
  (h.majorX hj).mono fun _ hi _ _ => hi

theorem one_lit (h : l.Regular J) (hj : l.Timed J ε j)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) (ρ : Pins s) :
    l.Contribution ε A ρ (lit s j u v) 0 := by
  have hd : pts ({{u,v}} : Edges) ⊆ A := by
    rw [show pts ({{u,v}} : Edges) = {u,v} by ext;simp]
    exact pair_in hu hv
  have hh := isolated_X h.read (empty_subset _) hd (.inl rfl)
    (major_solid h.read hj.le _) (mem_singleton_self _) huv
    (by simp [Held]) (by simp [Held]) ⟨j,hj.le,Eventually.of_forall fun _ => rfl⟩ ρ
  apply (hj.near.prec.tiny (times_t_sq hh) (by decide)).of_eq
  filter_upwards with i
  congr 1
  exact mass_congr fun _ _ => by simp [lit,word,solid,Tower.centered]

theorem two_lit (h : l.Regular J) (p : ForkAt A u v a) (hj : l.Timed J ε j)
    (ρ : Pins s) :
    l.Contribution ε A ρ (fun i x => lit s j u v i x * lit s j u a i x) (3*two.root) := by
  apply (wedge_XX h p.swap hj hj ρ).of_eq
  exact Eventually.of_forall fun _ => rfl

end Cut
end Triadic.Fine
