import Triadic.Segment

/-! # Uniform control through the first critical round -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Tower
variable (s : Tower) {i : ℕ}

theorem valid_all (h : ∀ j, s.valid i j ∧ s.early i j → s.valid i (j+1)) :
    ∀ j, s.early i j → s.valid i j ∧ s.valid i (j+1) := by
  intro j
  induction j with
  | zero =>
    intro he
    exact ⟨s.valid_zero i,h _ ⟨s.valid_zero i,he⟩⟩
  | succ j ih =>
    intro he
    have hp := (ih ⟨lt_trans (Nat.lt_succ_self _) he.1,
      (s.x_grows i (Nat.le_succ _)).trans he.2⟩).2
    exact ⟨hp,h _ ⟨hp,he⟩⟩

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ}

theorem every (l : Cut s) :
    ∀ᶠ i in l.L, ∀ j, s.early i j → s.valid i j ∧ s.valid i (j+1) := by
  have h := l.all (A := fun _ => ℕ) (p := fun i j => s.valid i j ∧ s.early i j)
    (q := fun i j => s.valid i (j+1))
    (fun j hj => Valid.next (J := j) (hj.mono fun _ hi => hi.1) (hj.mono fun _ hi => hi.2))
  exact h.mono fun _ hi => s.valid_all hi

theorem safe_steps (l : Cut s) : ∀ᶠ i in l.L, s.safeSteps i :=
  l.every.mono fun _ hi j hj => (hi j hj).2.1.1

theorem hitting (l : Cut s) : ∃ j : ℕ → ℕ, l.Regular (fun i => j i+1) ∧
    (∀ᶠ i in l.L, s.early i (j i)) ∧ ∀ᶠ i in l.L, s.hit i (j i) := by
  obtain ⟨j,hj⟩ := l.pick (p := fun i j => s.early i j ∧ s.hit i j)
    (((l.ev (s.grows.eventually (eventually_ge_atTop 2))).and l.safe_steps).mono
      fun _ hi => s.critical_round hi.1 hi.2)
  refine ⟨j,?_,hj.mono fun _ hi => hi.1,hj.mono fun _ hi => hi.2⟩
  exact (l.every.and hj).mono fun _ hi => (hi.1 _ hi.2.1).2.1

theorem Regular.drift (h : l.Regular J) (hj : l.Below (fun i => j i+1) J) :
    l.O (-4) (fun i => s.drift i (j i)) := by
  apply ((l.c_dist.mulR (h.read.F hj.prev)).soft.sub (h.facts.2.2 j hj)).of_eq
  exact Eventually.of_forall fun i => by rw [Tower.drift,Tower.bias];ring

theorem Regular.past (h : l.Regular J) (hj : l.Below j J) : l.Regular j :=
  (h.and hj).mono fun _ hi => ⟨s.safe_past hi.1.1 hi.2,fun k hk =>
    hi.1.2 k (hk.trans hi.2)⟩

end Cut
end Triadic.Fine
