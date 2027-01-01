import Triadic.Isolated

/-! # Averaging estimates on finite state spaces -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {b : Bool} {d e : ℤ}
  {A R U : SetOf} {ρ : ∀ i, Map (s.V i)}
  {F G : ∀ i, Map (s.V i) → ℝ}

theorem uniform {W : ℕ → Type} [∀ i, Nonempty (W i)] (S : ∀ i, Finset (W i))
    (f : ∀ i, W i → ℝ)
    (h : ∀ a : ∀ i, W i, (∀ᶠ i in l.L, a i ∈ S i) → l.Rate b d (fun i => f i (a i))) :
    ∃ g : ℕ → ℝ, l.Rate b d g ∧ ∀ᶠ i in l.L, 0 ≤ g i ∧ ∀ a ∈ S i, |f i a| ≤ g i := by
  rcases l.cases (fun i => (S i).Nonempty) with hs|hs
  · obtain ⟨a,ha⟩ := l.pick (hs.mono fun i hi => (S i).exists_max_image (fun a => |f i a|) hi)
    exact ⟨_,(h a (ha.mono fun _ hi => hi.1)).abs,
      ha.mono fun _ hi => ⟨abs_nonneg _,hi.2⟩⟩
  exact ⟨_,Rate.zero,hs.mono fun _ hi => ⟨le_rfl,fun a ha => (hi ⟨a,ha⟩).elim⟩⟩

theorem mass_rate (h : ∀ x : ∀ i, Map (s.V i), (∀ᶠ i in l.L, x i ∈ pinned A R (ρ i)) →
      l.Rate b d (fun i => F i (x i)))
    (hG : l.Rate b e (fun i => Names.mass A R (ρ i) (fun x => |G i x|))) :
    l.Rate b (d+e) (fun i => Names.mass A R (ρ i) (fun x => F i x * G i x)) := by
  obtain ⟨g,hg,hg'⟩ := uniform (fun i => pinned A R (ρ i)) F h
  apply (hg.mul hG).of_le
  filter_upwards [hg'] with i hi
  refine le_trans ?_ (le_abs_self _)
  rw [← mass_smul]
  refine mass_dom fun x hx => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hi.2 x hx) (abs_nonneg _)

theorem mass_rate_le (hr : R ⊆ A)
    (h : ∀ x : ∀ i, Map (s.V i), (∀ᶠ i in l.L, x i ∈ pinned A R (ρ i)) →
      l.Rate b d (fun i => F i (x i))) :
    l.Rate b d (fun i => Names.mass A R (ρ i) (F i)) := by
  obtain ⟨g,hg,hg'⟩ := uniform (fun i => pinned A R (ρ i)) F h
  apply hg.of_le
  filter_upwards [hg'] with i hi
  have hb := mul_le_of_le_one_right hi.1 (mass_one_le hr (ρ i))
  rw [← mass_smul] at hb
  exact (mass_dom (A := A) (R := R) (ρ := ρ i) (f := F i)
    (g := fun _ => g i * 1) fun x hx => by rw [mul_one]; exact hi.2 _ hx).trans
    (hb.trans (le_abs_self _))

theorem Rate.reinsert (h : l.Rate b d (fun i => Names.mass U R (ρ i) (F i)))
    (hr : R ⊆ U) (hu : U ⊆ A) (hf : ∀ i, Local U (F i)) :
    l.Rate b d (fun i => Names.mass A R (ρ i) (F i)) :=
  h.of_le (Eventually.of_forall fun i => mass_shrink hu hr (ρ i) (hf i))

theorem volume (l : Cut s) (ρ : ∀ i, Map (s.V i)) (hr : R ⊆ A) :
    l.H 0 (fun i => Names.mass A R (ρ i) (fun _ => 1)) :=
  mass_rate_le hr fun _ _ => Rate.const _

theorem card_rate (l : Cut s) :
    l.H (-8) (fun i => 1/(Fintype.card (s.V i):ℝ)) := by
  simp_rw [s.card]
  exact (Rate.const 1).div_t 4

theorem unit_volume (l : Cut s) (hr : R ⊆ A)
    (hρ : ∀ᶠ i in l.L, Set.InjOn (ρ i) R) :
    l.H (-8) (fun i => Names.mass A R (ρ i) (fun _ => 1) - 1) := by
  refine over_subsets (P := fun U => l.H (-8) (fun i => Names.mass U R (ρ i) (fun _ => 1) - 1))
    hr ?_ ?_
  · exact Rate.zero.of_eq (hρ.mono fun _ hi => by simp [mass_pin hi])
  intro a U ha hu ih
  have hh := ((l.card_rate.scale U.card).mulR (l.volume ρ hu))
  apply (ih.sub hh).of_eq
  exact Eventually.of_forall fun i => by rw [mass_drop ha hu _ (fun _ _ _ => rfl)];ring

end Triadic.Fine.Cut
