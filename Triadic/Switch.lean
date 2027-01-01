import Triadic.LiftSteps

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def slotValue {s : Tower} (D : Edges) (u v : ℕ) (m : Ink s) (K : Kernel s) : Factor s :=
  fun i x => word D (m i) x * K i (edge x {u,v})

def Tower.rawGap (s : Tower) (A : SetOf) (u v i j : ℕ) (x : Map (s.V i)) :=
  s.X i (j+1) (edge x {u,v}) - s.Z i (j+1) (edge x {u,v}) -
    s.freshPart A u v i j x

def Tower.elapsed (s : Tower) (A R : SetOf) (D : Edges) (u v : ℕ) (ρ : Pins s)
    (m : Ink s) (i j : ℕ) :=
  Names.mass A R (ρ i) (fun x => word D (m i) x * s.X i j (edge x {u,v}))

theorem Tower.X_zero (s : Tower) (i : ℕ) (e : Edge (s.V i)) : s.X i 0 e = 0 := by
  simp [X,B,A,s.zero,s.x_zero]

theorem Tower.elapsed_start (s : Tower) (A R : SetOf) (D : Edges) (u v : ℕ) (ρ : Pins s)
    (m : Ink s) (i : ℕ) : s.elapsed A R D u v ρ m i 0 = 0 := by
  simp [elapsed,s.X_zero,Names.mass]

namespace Cut
variable {s : Tower} {l : Cut s} {j J : ℕ → ℕ} {A R : SetOf} {B U : Edges}
  {k u v : ℕ} {t : Bool} {d : ℤ} {m : Ink s} {ρ : Pins s}

def Clears (l : Cut s) (J : ℕ → ℕ) (R : SetOf) (k : ℕ) (t : Bool) (d : ℤ) :=
  ∀ {A B u v m j}, Replacement A R B u v k t → l.Mixed J (without B u v) m →
    l.Below (fun i => (j : ℕ → ℕ) i+1) J → ∀ ρ,
    l.Pairing t d A R ρ (words (without B u v) m) (fun i => s.rawGap A u v i (j i))

def Fixed (l : Cut s) (J : ℕ → ℕ) (A R : SetOf) (B U : Edges) (t : Bool) (d : ℤ) :=
  ∀ m, l.Coloured J B U m → ∀ ρ, l.Rate t d (value A R B ρ m)

theorem Fixed.noise (h : l.Fixed J A R B (U.erase {u,v}) t d)
    (he : ({u,v} : Edge ℕ) ∈ B) (hm : l.Coloured J B U m)
    (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing t d A R ρ (words (without B u v) m)
      (fun i x => s.Z i (j i) (edge x {u,v})) := by
  apply (h _ (hm.zero {u,v} hj) ρ).of_eq
  refine Eventually.of_forall fun i => mass_congr fun x _ => ?_
  dsimp only [words,without]
  exact (write_one (m := m) (K := fun i => s.Z i (j i)) (not_mem_erase {u,v} B) i x).symm.trans
    (by rw [insert_erase he])

theorem elapsed_step (hs : l.Readable J) (hc : l.Clears J R k t d)
    (h : l.Above J R k t d (credit R B)) (H : Replacement A R B u v k t)
    (h₀ : l.Fixed J A R B (U.erase {u,v}) t d) (hm : l.Coloured J B U m) (ρ : Pins s) :
    l.Recurs t d J (s.elapsed A R (without B u v) u v ρ m)
      (s.back A R (without B u v) v) := by
  intro j hj
  have h' : l.Mixed J (without B u v) m :=
    (hm.sub (erase_subset ({u,v} : Edge ℕ) B) (not_mem_erase _ _)).mixed
  have hh := ((hc H h' hj ρ).add (Rises.polynomial ⟨h,fun h' hf hc => H.level.raise h' hf hc⟩ hs H h' hj.prev ρ)).add
    (h₀.noise H.mem hm hj ρ)
  apply Rate.of_eq hh
  refine Eventually.of_forall fun i => ?_
  unfold Tower.elapsed avgPins
  rw [← mass_smul,← mass_sub]
  apply mass_congr
  intro x _
  dsimp only [Tower.rawGap,words,Tower.centered]
  ring

theorem advance (hs : l.Readable J) (ht : l.ShortTail J) (hc : l.Clears J R k t d)
    (h : l.Above J R k t d (credit R B)) (H : Replacement A R B u v k t)
    (h₀ : l.Fixed J A R B (U.erase {u,v}) t d) (hm : l.Coloured J B U m)
    (hx : l.ObservedX J m {u,v}) (ρ : Pins s) :
    l.Rate t d (value A R B ρ m) := by
  have hr := elapsed_step hs hc h H h₀ hm ρ
  have ha := (hs.damped A).gate (Held R (without B u v) v)
  have hz : l.Rate t d (fun i => s.elapsed A R (without B u v) u v ρ m i 0) :=
    Rate.zero.of_eq (Eventually.of_forall (s.elapsed_start _ _ _ _ _ _ _))
  obtain ⟨j,hj,he⟩ := hx
  apply (damped hr ha hz ht hj).of_eq
  filter_upwards [he] with i hi
  unfold value density Tower.elapsed
  exact mass_congr fun x _ => by rw [word_erase H.mem,hi,mul_comm];rfl

end Cut
end Triadic.Fine
