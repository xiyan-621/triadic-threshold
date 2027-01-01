import Triadic.Approximation

/-! # The termination estimate for substitution of centred edges -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {A R : SetOf} {B U : Edges}
  {n : ℕ} {m : Ink s}

theorem wide_estimate (hs : l.Readable J) (hp : l.Approx J)
    (hr : R ⊆ A) (hb : pts B ⊆ A) (hg : Sound B) (ho : Can R B)
    (hn : n ≤ 7) (ht : R = ∅ ∨ (Slack R B ∧ n ≤ 4))
    (hc : 12*(n:ℤ) ≤ credit R B) (hm : l.Coloured J B U m) (ρ : Pins s) :
    l.O (-(n:ℤ)) (value A R B ρ m) := by
  have H : Support A R R B ∅ n := ⟨Subset.rfl,hr,by intro x hx;simp at hx,hb,disjoint_empty_left _,
    hg,by simpa using ht,wide_of_can ho hc⟩
  have h := wide_law hs hp U hn H Weight.one hm ρ
  rw [zero_sub] at h
  exact h.of_eq (Eventually.of_forall fun _ => by
    unfold value integral avgPins density mix
    simp only [one_mul])

theorem wide_rooted (hs : l.Readable J) (hp : l.Approx J)
    (hr : R ⊆ A) (hb : pts B ⊆ A) (hg : Sound B) (ho : Slack R B)
    (hc : 48 ≤ credit R B) (hm : l.Coloured J B U m) (ρ : Pins s) :
    l.O (-4) (value A R B ρ m) :=
  wide_estimate (n := 4) hs hp hr hb hg ho.can (by decide)
    (.inr ⟨ho,le_rfl⟩) hc hm ρ

theorem wide_unrooted (hs : l.Readable J) (hp : l.Approx J)
    (hb : pts B ⊆ A) (hg : Sound B) (ho : Can ∅ B)
    (hc : 84 ≤ credit ∅ B) (hm : l.Coloured J B U m) (ρ : Pins s) :
    l.O (-7) (value A ∅ B ρ m) :=
  wide_estimate (n := 7) hs hp (empty_subset _) hb hg ho (by decide)
    (.inl rfl) hc hm ρ

end Triadic.Fine.Cut
