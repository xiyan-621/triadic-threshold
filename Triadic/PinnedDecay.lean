import Triadic.WeightsOnPins

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {A R S : SetOf} {B P : Edges}
  {d e : ℤ} {φ : Factor s} {m : Ink s} {n : ℕ}

def MajorOn (l : Cut s) (J : ℕ → ℕ) (B : Edges) (m : Ink s) :=
  ∀ᶠ i in l.L, ∀ e ∈ B, ∀ a, |m i e a| ≤ s.env i (J i) a

def ObservedZ (l : Cut s) (J : ℕ → ℕ) (m : Ink s) (e : Edge ℕ) :=
  ∃ j, l.Below j J ∧ ∀ᶠ i in l.L, m i e = s.Z i (j i)
def ObservedX (l : Cut s) (J : ℕ → ℕ) (m : Ink s) (e : Edge ℕ) :=
  ∃ j, l.Below j J ∧ ∀ᶠ i in l.L, m i e = s.X i (j i)

theorem ObservedZ.abs (hs : l.Readable J) {a : Edge ℕ} (h : l.ObservedZ J m a) :
    l.Major J (fun i => m i a) := by
  obtain ⟨j,hj,he⟩ := h
  exact ((hs.majorZ hj).and he).mono fun i hi => by dsimp only;rw [hi.2];exact hi.1

theorem ObservedX.abs (hs : l.Readable J) {a : Edge ℕ} (h : l.ObservedX J m a) :
    l.Major J (fun i => m i a) := by
  obtain ⟨j,hj,he⟩ := h
  exact ((hs.majorX hj).and he).mono fun i hi => by dsimp only;rw [hi.2];exact hi.1

theorem observed_major (hs : l.Readable J)
    (h : ∀ a ∈ B, l.ObservedZ J m a ∨ l.ObservedX J m a) :
    l.MajorOn J B m :=
  (eventually_all_finset B).mpr fun a ha =>
    (h a ha).elim (ObservedZ.abs hs) (ObservedX.abs hs)

theorem integral_basic (hs : l.Readable J) (hr : R ⊆ A) (ha : S ⊆ A) (hp : pts P ⊆ S)
    (hb : pts B ⊆ A) (hd : Disjoint P B) (ht : Tame R (P ∪ B))
    (hw : l.Weight J S P d φ) (hm : l.MajorOn J B m) (ρ : Pins s) :
    l.O d (integral A R B ρ φ m) := by
  have h := (hw.widen hp ha).mul (Weight.word hb hm) hd
  have he : pts (P ∪ B) ⊆ A := by rw [on_union];exact union_subset (hp.trans ha) hb
  rw [add_zero] at h
  apply (h.absolute hs hr Subset.rfl he ht ρ).of_le
  exact Eventually.of_forall fun i => (mass_abs _).trans (le_abs_self _)

theorem integral_split (hr : R ⊆ S) (ha : S ⊆ A) (hw : l.Weight J S P d φ)
    (ρ : Pins s) (m : Ink s) (B : Edges) (i : ℕ) :
    integral A R B ρ φ m i = Names.mass S R (ρ i) (fun y =>
      density A S B y (m i) * φ i y) := by
  unfold integral avgPins mix
  rw [disintegrate hr ha]
  refine mass_congr fun y _ => ?_
  rw [density,mul_comm,← mass_smul]
  exact mass_congr fun x hx => by rw [hw.dep i x y (pinned_iff.mp hx).2]

theorem integral_pinned (hs : l.Readable J) (hr : R ⊆ S) (ha : S ⊆ A) (hp : pts P ⊆ S)
    (ht : Tame R P) (hw : l.Weight J S P d φ)
    (hm : ∀ y : Pins s, l.O e (value A S B y m)) (ρ : Pins s) :
    l.O (e+d) (integral A R B ρ φ m) := by
  have hh := hw.absolute hs hr Subset.rfl hp ht ρ
  have h := mass_rate (F := fun i y => density A S B y (m i)) (G := φ)
    (fun y _ => hm y) hh
  exact h.of_eq (Eventually.of_forall (integral_split hr ha hw ρ m B))

theorem noise_clock (hz : ∀ a ∈ B, l.ObservedZ J m a) :
    ∃ τ, l.Past J B τ ∧ ∀ᶠ i in l.L, word B (m i) = word B (s.noise τ i) := by
  have h : ∀ a, ∃ j, a ∈ B → l.Below j J ∧ ∀ᶠ i in l.L, m i a = s.Z i (j i) := by
    intro a
    by_cases ha : a ∈ B
    · obtain ⟨j,hj⟩ := hz a ha
      exact ⟨j,fun _ => hj⟩
    exact ⟨J,fun hh => (ha hh).elim⟩
  choose j hj using h
  refine ⟨fun i a => j a i,(eventually_all_finset B).mpr (fun a ha => (hj a ha).1),?_⟩
  have he : ∀ᶠ i in l.L, ∀ a ∈ B, m i a = s.Z i (j a i) :=
    (eventually_all_finset B).mpr fun a ha => (hj a ha).2
  exact he.mono fun i hi => word_eq hi

theorem wide_noise (hs : l.Readable J) (ha : S ⊆ A) (hb : pts B ⊆ A)
    (hg : Wide S B n) (hz : ∀ e ∈ B, l.ObservedZ J m e) (ρ : Pins s) :
    l.O (-(n:ℤ)) (value A S B ρ m) := by
  obtain ⟨τ,ht,he⟩ := noise_clock hz
  obtain ⟨D,w,ho,hg⟩ := hg
  apply ((signed hs hb ha ho ht ρ).up (show grade (pts B \ S) B D ≤ -(n:ℤ) by omega)).of_eq
  exact he.mono fun _ hi => by unfold value density;rw [hi]

end Triadic.Fine.Cut
