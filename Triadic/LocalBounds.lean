import Triadic.FreshCount

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def Tower.bias (s : Tower) (i j : ℕ) := s.c i * two.F (s.x i j) - s.x i (j+1)
def Tower.offers (s : Tower) (u v i j : ℕ) (x : Map (s.V i)) :=
  bookCount (s.common i j (x u) (x v))

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {A R : SetOf} {D : Edges}
  {u v : ℕ} {d : ℤ} {x y : Point s} {ρ ξ : Pins s} {m : Ink s} {φ : Factor s}

theorem inj_ne (hx : ∀ᶠ i in l.L, ξ i ∈ inj (s.V i) A) (hu : u ∈ A) (hv : v ∈ A)
    (huv : u ≠ v) : ∀ᶠ i in l.L, ξ i u ≠ ξ i v :=
  hx.mono fun _ hi h => huv ((inj_iff.mp hi).2 hu hv h)

theorem pin_ne (hx : ∀ᶠ i in l.L, ξ i ∈ pinned A R (ρ i)) (hu : u ∈ A) (hv : v ∈ A)
    (huv : u ≠ v) : ∀ᶠ i in l.L, ξ i u ≠ ξ i v :=
  inj_ne (hx.mono fun _ hi => (pinned_iff.mp hi).1) hu hv huv

theorem Readable.remaining_rate (hs : l.Readable J) (hj : l.Below j J)
    (hx : ∀ᶠ i in l.L, ξ i u ≠ ξ i v) (A : SetOf) :
    l.O 0 (fun i => s.remaining A u v i (j i) (ξ i)) :=
  (hs.common_rate (x := fun i => ξ i u) (y := fun i => ξ i v) hj hx).of_le
    (Eventually.of_forall fun i => (s.remaining_le A u v i _ _).trans (le_abs_self _))

theorem Readable.finite_rate (hs : l.Readable J) (hj : l.Below j J)
    (hx : ∀ᶠ i in l.L, ξ i u ≠ ξ i v) (A : SetOf) :
    l.O (-8) (fun i => s.finitePart A u v i (j i) (ξ i)) := by
  have hw := (hs.x_bound hj).soft.pow 2
  have hz := hs.remaining_rate (ξ := ξ) hj hx A
  have hh := (l.dilute_rate A).soft
  have hr : l.O (-8) (fun i => 1 - s.dilute A i) :=
    (l.dilute_close A).soft.neg.of_eq (Eventually.of_forall fun _ => neg_sub _ _ |>.symm)
  have h₁ := hw.mulL hr
  exact l.rateC.soft.mulL
    ((h₁.neg.mulR (((Rate.const 2).add hz).add ((h₁.up (by decide : (-8:ℤ) ≤ 0)).div 2))).sub
      (((hw.mulR hz).sub ((hh.mulR (hw.pow 2)).div 2)).divideN))

theorem pair_direct (hs : l.Readable J) (hr : R ⊆ A) (hd : pts D ⊆ A)
    (ht : Tame R D) (hm : l.MajorOn J D m)
    (h : ∀ x : Pins s, (∀ᶠ i in l.L, x i ∈ pinned A R (ρ i)) →
      l.O d (fun i => φ i (x i))) :
    l.Pairing true d A R ρ (words D m) φ := by
  have hh := mass_rate (G := words D m) (F := φ) h (absolute_word hs hr hd ht hm ρ)
  rw [add_zero] at hh
  exact hh.of_eq (Eventually.of_forall fun _ => mass_congr fun _ _ => mul_comm _ _)

theorem pair_singleton (hs : l.Readable J) (hr : R ⊆ A) (hd : pts D ⊆ A)
    (he : ({u,v} : Edge ℕ) ∉ D) (hu : u ∈ A) (hv : v ∈ A)
    (ht : Tame R (insert {u,v} D)) (hm : l.MajorOn J D m) {K : Kernel s}
    (hk : l.Major J K) (h : ∀ x : Pins s, (∀ᶠ i in l.L, x i ∈ pinned A R (ρ i)) →
      l.O d (fun i => φ i (x i))) :
    l.Pairing true d A R ρ (words D m) (fun i x => K i (duo (x u) (x v))*φ i x) := by
  let m' := writeOn m {{u,v}} K
  have hd' : pts (insert {u,v} D) ⊆ A := by
    intro a ha
    obtain ⟨e,h₁,h₂⟩ := mem_pts.mp ha
    rcases mem_insert.mp h₁ with rfl|h₁
    · exact pair_in hu hv h₂
    exact hd (pts_edge h₁ h₂)
  have hm' : l.MajorOn J (insert {u,v} D) m' := by
    filter_upwards [hm,hk] with i hi hj
    intro e hh a
    unfold m' writeOn
    split
    · exact hj _
    next he => exact hi _ ((mem_insert.mp hh).resolve_left (by simpa using he)) _
  apply Rate.of_eq (pair_direct hs hr hd' ht hm' h)
  refine Eventually.of_forall fun i => mass_congr fun x _ => ?_
  dsimp only [words,m']
  rw [write_one he,edge_duo,mul_assoc]

end Cut
end Triadic.Fine
