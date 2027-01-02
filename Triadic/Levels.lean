import Triadic.SeparateEdge

/-! # Ranges in which a substitution can be iterated -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine
open Names

structure Level (R : SetOf) (B : Edges) (k : ℕ) (b : Bool) : Prop extends Class R B k where
  fine : b = false → Flat B ∧ 5 ≤ credit R B

structure Target (R : SetOf) (k : ℕ) (b : Bool) (d : ℤ) : Prop where
  weak : b = true → -4 ≤ d ∧ -2*(k:ℤ) ≤ d
  fine : b = false → R = ∅ ∧ k = 3 ∧ d = -7

variable {s : Tower} {A R g h : SetOf} {B D : Edges} {u v : ℕ}
  {k : ℕ} {b : Bool} {d : ℤ}

theorem Target.range (h : Target R k b d) : -7 ≤ d := by
  cases b
  · rw [(h.fine rfl).2.2]
  have := (h.weak rfl).1
  omega

theorem Level.raise (H : Level R B k b) (h : Class R D k)
    (he : Flat B → Flat D) (hc : credit R B < credit R D) : Level R D k b :=
  ⟨h,fun hb => ⟨he (H.fine hb).1,le_trans (H.fine hb).2 hc.le⟩⟩

namespace Cut
variable {l : Cut s} {J j : ℕ → ℕ} {m : Ink s}

def Above (l : Cut s) (J : ℕ → ℕ) (R : SetOf) (k : ℕ) (b : Bool) (d r : ℤ) :=
  ∀ {A B m}, R ⊆ A → pts B ⊆ A → Level R B k b → r < credit R B →
    l.Mixed J B m → ∀ ρ, l.Rate b d (value A R B ρ m)

def Counts (l : Cut s) (J : ℕ → ℕ) (R : SetOf) (k : ℕ) (b : Bool) (d : ℤ) :=
  ∀ {A B m}, R ⊆ A → pts B ⊆ A → Level R B k b → B.Nonempty →
    l.Mixed J B m → ∀ ρ, l.Rate b d (value A R B ρ m)

theorem large_count (hs : l.Readable J) (hp : l.Approx J) (ht : Target R k b d)
    (hr : R ⊆ A) (hb : pts B ⊆ A) (H : Level R B k b) (hc : 96 ≤ credit R B)
    (hm : l.Mixed J B m) (ρ : Pins s) : l.Rate b d (value A R B ρ m) := by
  cases b
  · obtain ⟨rfl,rfl,rfl⟩ := ht.fine rfl
    exact (wide_unrooted hs hp hb H.sound H.can hc hm ρ).hard (by decide)
  have h := wide_estimate (n := 4) hs hp hr hb H.sound H.can (by decide)
    (H.toClass.cover.imp_right fun h => ⟨h,le_rfl⟩) (by omega) hm ρ
  exact h.up (ht.weak rfl).1

theorem pure_count (hs : l.Readable J) (ht : Target R k b d) (hr : R ⊆ A)
    (hb : pts B ⊆ A) (H : Level R B k b) (hne : B.Nonempty)
    (hm : ∀ e ∈ B, l.ObservedZ J m e) (ρ : Pins s) :
    l.Rate b d (value A R B ρ m) := by
  obtain ⟨τ,hτ,he⟩ := noise_clock hm
  obtain ⟨w,hw⟩ := H.can
  have hh : l.O (-2*credit R B) (value A R B ρ m) := by
    apply ((signed hs hb hr hw.orient hτ ρ).up (by unfold grade credit;omega :
      grade (pts B \ R) B B ≤ -2*credit R B)).of_eq
    exact he.mono fun _ hi => by unfold value density;rw [hi]
  cases b
  · have := (H.fine rfl).2
    exact hh.hard (by have := ht.range; omega)
  have := H.bound B Subset.rfl hne
  exact hh.up (by have := (ht.weak rfl).2;omega)

end Cut
end Triadic.Fine
