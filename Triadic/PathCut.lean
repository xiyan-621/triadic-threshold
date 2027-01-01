import Triadic.WindowCriterion

/-!
# Subsequences and uniform estimates
We may refine the cofinite filter on sizes to decide any finite disjunction.
No assumption about convergence of the graphs is involved.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine

def Tower.v (s : Tower) (i : ℕ) := √(s.t i)
theorem Tower.v_one (s : Tower) (i : ℕ) : 1 ≤ s.v i := one_le_sqrt.mpr (s.one i)
theorem Tower.v_pos (s : Tower) (i : ℕ) : 0 < s.v i := one_pos.trans_le (s.v_one i)
theorem Tower.v_sq (s : Tower) (i : ℕ) : s.v i ^ 2 = s.t i := sq_sqrt (s.positive i).le

structure Cut (s : Tower) where
  ul : Ultrafilter ℕ
  lim : (ul : Filter ℕ) ≤ atTop

namespace Cut
variable {s : Tower} (l : Cut s)

abbrev L : Filter ℕ := l.ul
instance : NeBot l.L := by unfold L; infer_instance

theorem eventually_of_all {p : ℕ → Prop} (h : ∀ l : Cut s, ∀ᶠ i in l.L, p i) :
    ∀ᶠ i in atTop, p i :=
  (le_principal_iff.mp ((le_iff_ultrafilter.mpr
    fun u hu => le_principal_iff.mpr (h ⟨u,hu⟩)) : (atTop : Filter ℕ) ≤ 𝓟 {i | p i}))

theorem ev {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) : ∀ᶠ i in l.L, p i :=
  h.filter_mono l.lim

theorem cases (p : ℕ → Prop) : (∀ᶠ i in l.L, p i) ∨ ∀ᶠ i in l.L, ¬p i :=
  Ultrafilter.eventually_or.mp (Eventually.of_forall fun i => em (p i))

theorem finite_cases {α : Type} {A : Finset α} {p : ℕ → α → Prop}
    (h : ∀ᶠ i in l.L, ∃ a ∈ A, p i a) : ∃ a ∈ A, ∀ᶠ i in l.L, p i a := by
  by_contra! hn
  have ha : ∀ᶠ i in l.L, ∀ a ∈ A, ¬p i a :=
    (eventually_all_finset A).mpr fun a ha => (l.cases (fun i => p i a)).resolve_left
      (hn a ha)
  obtain ⟨i,⟨a,h₁,h₂⟩,h₃⟩ := (h.and ha).exists
  exact h₃ a h₁ h₂

theorem pick {A : ℕ → Type} [∀ i, Nonempty (A i)] {p : ∀ i, A i → Prop}
    (h : ∀ᶠ i in l.L, ∃ a, p i a) : ∃ f : ∀ i, A i, ∀ᶠ i in l.L, p i (f i) :=
  ⟨fun i => Classical.epsilon (p i),h.mono fun _ hi => Classical.epsilon_spec hi⟩

theorem all {A : ℕ → Type} [∀ i, Nonempty (A i)] {p q : ∀ i, A i → Prop}
    (h : ∀ f : ∀ i, A i, (∀ᶠ i in l.L, p i (f i)) → ∀ᶠ i in l.L, q i (f i)) :
    ∀ᶠ i in l.L, ∀ a, p i a → q i a := by
  refine (l.cases _).resolve_right fun he => ?_
  push_neg at he
  obtain ⟨f,hf⟩ := l.pick he
  obtain ⟨_,⟨_,h₁⟩,h₂⟩ := (hf.and (h f (hf.mono fun _ e => e.1))).exists
  exact h₁ h₂

theorem u_ge (a : ℝ) : ∀ᶠ i in l.L, a ≤ s.u i :=
  l.ev (s.u_grows.eventually (eventually_ge_atTop a))
theorem t_ge (a : ℝ) : ∀ᶠ i in l.L, a ≤ s.t i :=
  l.ev (s.grows.eventually (eventually_ge_atTop a))
theorem room (m : ℕ) : ∀ᶠ i in l.L, s.u i ^ m ≤ s.v i := by
  filter_upwards [l.ev (s.negligible (m*2))] with i hi
  rw [pow_mul] at hi
  exact (le_sqrt (pow_nonneg (s.u_pos i).le _) (s.positive i).le).mpr hi

end Cut
end Triadic.Fine
