import Triadic.TestPrice

/-! # Covering all fixed patterns by one initial budget -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Names

abbrev Spec := SetOf × SetOf × Edges × Edges

def library (k : ℕ) : Finset Spec :=
  let P := (range k).powerset
  let Q := P.powerset
  P ×ˢ (P ×ˢ (Q ×ˢ Q))

def Read {V : Type} [Fintype V] [Nonempty V] (t : ℝ) (k : ℕ) (s : Spec) (X : Tape V) :=
  let A := s.1
  let R := s.2.1
  let B := s.2.2.1
  let D := s.2.2.2
  let q := horizon (Fintype.card V)
  pts B ⊆ A →
    PositiveAccurate (lowerEnd t) A B q (tol t k) X ∧
    (A \ R ⊆ pts B → ∀ w, Orientation (A \ R) B D w → Accurate A R B D.card q k t X)

def AllRead {V : Type} [Fintype V] [Nonempty V] (t : ℝ) (k : ℕ) (X : Tape V) :=
  ∀ s ∈ library k, Read t k s X

theorem spec_eventually (s : Spec) : ∀ᶠ k in atTop, s ∈ library k := by
  obtain ⟨A,R,B,D⟩ := s
  have h (U : SetOf) : ∀ᶠ k in atTop, U ⊆ range k := by
    have h' : ∀ᶠ k in atTop, ∀ i ∈ U, i ∈ range k :=
      (eventually_all_finset U).mpr fun i _ => (eventually_gt_atTop i).mono
        fun _ hi => mem_range.mpr hi
    exact h'.mono fun _ hh _ hi => hh _ hi
  have hh (H : Edges) : ∀ᶠ k in atTop, H ⊆ (range k).powerset := by
    have h' : ∀ᶠ k in atTop, ∀ e ∈ H, e ⊆ range k :=
      (eventually_all_finset H).mpr fun e _ => h e
    exact h'.mono fun _ hu _ he => mem_powerset.mpr (hu _ he)
  filter_upwards [h A,h R,hh B,hh D] with k ha hr hb hd
  simp only [library,mem_product,mem_powerset]
  exact ⟨ha,hr,hb,hd⟩

theorem read_test (s : Spec) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (V : Type) [Fintype V] [Nonempty V], (Fintype.card V:ℝ) = t^4 →
      Certified (V := V) (lowerEnd t) (2/tol t k) (Read t k s) := by
  obtain ⟨A,R,B,D⟩ := s
  obtain ⟨r,hr⟩ := cost_small A R B k
  filter_upwards [hr,end_eventually] with t ht hh
  intro V inst ne hn
  have ht0 := one_pos.trans_le hh.1
  have hu := tol_pos t k
  by_cases hb : pts B ⊆ A
  · have hp := positive_certificate (V := V) hb (horizon (Fintype.card V)) hh.2.2.1 hu
    by_cases ha : A \ R ⊆ pts B ∧ ∃ w, Orientation (A \ R) B D w
    · obtain ⟨ha,w,hw⟩ := ha
      have he : lowerEnd t*t^2 ≤ ceiling t := (div_mul_cancel₀ _ (by positivity)).le
      have h' := all_choices hb ha hw hh.1 hn.le hh.2.2.1 hh.2.2.2 hh.2.1 he
        (horizon (Fintype.card V)) k r
      refine (hp.and h').mono ?_ fun _ _ h _ => ⟨h.1,fun _ _ _ => h.2⟩
      rw [show (2:ℝ) = 1+1 by norm_num,add_div]
      exact add_le_add le_rfl (ht _ hn)
    exact hp.mono (by gcongr;norm_num)
      fun _ _ h _ => ⟨h,fun he w hw => False.elim (ha ⟨he,w,hw⟩)⟩
  exact Certified.trivial (by positivity) fun _ _ h => False.elim (hb h)

theorem all_read_test (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, ∀ (V : Type) [Fintype V] [Nonempty V], (Fintype.card V:ℝ) = t^4 →
      Certified (V := V) (lowerEnd t) c (AllRead t k) := by
  have hh : ∀ᶠ t : ℝ in atTop, ∀ s ∈ library k, ∀ (V : Type) [Fintype V] [Nonempty V],
      (Fintype.card V:ℝ) = t^4 → Certified (V := V) (lowerEnd t) (2/tol t k) (Read t k s) :=
    (eventually_all_finset (library k)).mpr fun s _ => read_test s k
  filter_upwards [hh,(tol_grows k).eventually
    (eventually_ge_atTop ((library k).card*2/c))] with t h ht
  intro V inst ne hn
  refine (Certified.all (library k) (Read t k)
    (fun i hi => h i hi V hn)).mono ?_ (fun _ _ h' => h')
  rw [← mul_div_assoc,div_le_iff₀ (tol_pos t k),mul_comm c]
  exact (div_le_iff₀ hc).mp ht

end Triadic.Names
