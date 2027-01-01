import Triadic.TrimCost

/-! # A uniform bound for the local cost after excluding the two endpoints -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

theorem bare_leg : NewPage baseThree bothRoots ∅ 0 2 1 :=
  ⟨by decide,by intro a ha;simp at ha,by decide,by decide,by decide,by decide,.inr (by decide),
    Class.rooted_one (by simp [Sound]) (empty_slack _)⟩

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {A R : SetOf} {D : Edges}
  {m : Ink s} {u v : ℕ}

theorem Counts.trim (hc : l.Counts J R 1 true (-1)) (hs : l.Readable J)
    (p : NewPage A R D u v 1) (hm : l.Mixed J D m) (hj : l.Below j J) (ρ : Pins s)
    (h₀ : l.H 0 (value A R D ρ m)) :
    l.Pairing false 0 A R ρ (words D m)
      (fun i x => s.c i * bookCount (s.remaining A u v i (j i) x)) := by
  have h₁ := hc.fresh hs p hm hj ρ
  have h₂ := pair_direct (ρ := ρ)
    (φ := fun i => s.finitePart A u v i (j i)) (d := -8) hs p.roots p.dom p.ok.tame
    (hm.major hs) (fun x hx => hs.finite_rate (ξ := x) hj (pin_ne hx p.cu p.cv p.diff) A)
  have h₃ := Pairing.constant (η := words D m) (ρ := ρ) (A := A) (R := R) h₀
    (l.rateC.mulL (hs.F hj))
  apply ((h₃.add (h₁.hard (by decide))).add (h₂.hard (by decide))).congr
  exact Eventually.of_forall fun _ _ hx => s.fresh_eq hx _ _ _

theorem Counts.trimmed (hc : l.Counts (fun i => J i+1) bothRoots 1 true (-1))
    (hs : l.Readable (fun i => J i+1)) (ρ : Pins s) :
    l.H 0 (fun i => Names.mass baseThree bothRoots (ρ i) (s.trimmed i (J i))) := by
  have p := leg_page (by decide : 0 ∈ bothRoots) (by decide : 1 ∈ bothRoots) (by decide)
  have hm := l.leg_X (fun i => J i+1) (by decide : 1 ∈ bothRoots)
  have h₁ := hc.trim hs p hm (Below.prev Below.refl) ρ
    ((hc p.roots p.dom ⟨p.ok,by simp⟩ (singleton_nonempty _) hm ρ).hard (by decide))
  have h₂ := hc.trim hs bare_leg (l.empty_mixed _) (Below.prev Below.refl) ρ
    (by
      apply (l.volume ρ p.roots).of_eq
      exact Eventually.of_forall fun i => mass_congr fun _ _ => by simp [word])
  apply (Rate.add h₁ ((hs.x_bound Below.refl).mulL h₂)).of_eq
  filter_upwards with i
  simp only [avgPins,← mass_smul,← mass_add]
  refine mass_congr fun z _ => ?_
  simp only [Tower.trimmed,words,word,legEdge,prod_singleton,prod_empty,edge_duo,Tower.X]
  ring

theorem Counts.close_pairs (hc : l.Counts (fun i => J i+1) bothRoots 1 true (-1))
    (hs : l.Readable (fun i => J i+1)) : ∀ᶠ i in l.L, s.smallPairs i (J i+1) := by
  apply l.pairs
  intro x y hxy
  have hh := ((hc.trimmed hs (fun i => endpoints (x i) (y i))).add
    (hc.trimmed hs (fun i => endpoints (y i) (x i)))).scale 12
  obtain ⟨C,_,hC⟩ := hh.bound
  have hl := l.ev ((Real.tendsto_log_atTop.comp s.grows).eventually (eventually_ge_atTop C))
  filter_upwards [hs,hxy,hC,hl] with i hi he h₁ h₂
  rw [zpow_zero,mul_one] at h₁
  change C ≤ log (s.t i) at h₂
  refine (s.charge_pair hi he).trans ?_
  nlinarith only [(abs_le.mp h₁).2,h₂,s.hundred i,
    mul_le_mul_of_nonneg_right (s.hundred i) (by linarith only [s.hundred i] : 0 ≤ log (s.t i))]

end Cut
end Triadic.Fine
