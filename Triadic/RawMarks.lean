import Triadic.EveryStep

/-! # Uncentred, centred and innovation marks at possibly different times -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

def ObservedB (l : Cut s) (J : ℕ → ℕ) (m : Ink s) (e : Edge ℕ) :=
  ∃ j, l.Below j J ∧ ∀ᶠ i in l.L, m i e = s.B i (j i)

def Centre (l : Cut s) (J : ℕ → ℕ) (m : Ink s) (e : Edge ℕ) :=
  l.ObservedZ J m e ∨ l.ObservedX J m e

def Raw (l : Cut s) (J : ℕ → ℕ) (B : Edges) (m : Ink s) :=
  ∀ e ∈ B, l.Centre J m e ∨ l.ObservedB J m e

theorem Centre.congr (h : l.Centre J m e) (he : ∀ i, n i e = m i e) : l.Centre J n e := by
  rcases h with ⟨j,hj,h⟩|⟨j,hj,h⟩
  · exact .inl ⟨j,hj,h.mono fun i hi => (he i).trans hi⟩
  exact .inr ⟨j,hj,h.mono fun i hi => (he i).trans hi⟩

theorem Centre.away (h : l.Centre J m e) (he : e ∉ D) (K : Kernel s) :
    l.Centre J (writeOn m D K) e := h.congr fun _ => if_neg he

theorem Raw.sub (h : l.Raw J B m) (hd : D ⊆ B) : l.Raw J D m :=
  fun e he => h e (hd he)

theorem Raw.join (h : l.Raw J B m) (hj : l.Below j J) (D : Edges) :
    l.Raw J (B ∪ D) (writeOn m D (s.edges j)) := by
  intro e he
  by_cases h' : e ∈ D
  · exact .inr ⟨j,hj,Eventually.of_forall fun _ => if_pos h'⟩
  rcases h e ((mem_union.mp he).resolve_right h') with hh|⟨k,hk,hh⟩
  · exact .inl (hh.away h' _)
  exact .inr ⟨k,hk,hh.mono fun _ hi => (if_neg h').trans hi⟩

theorem Raw.add (h : l.Raw J B m) (hj : l.Below j J) (e : Edge ℕ) :
    l.Raw J (insert e B) (writeOn m {e} (s.edges j)) := by
  rw [show insert e B = B ∪ {e} by ext;simp;tauto]
  exact h.join hj _

theorem Raw.update (h : l.Raw J B m) (hj : l.Below j J) (e : Edge ℕ) :
    l.Raw J B (writeOn m {e} (s.edges j)) :=
  (h.add hj e).sub (subset_insert _ _)

theorem Coloured.raw (h : l.Coloured J B U m) : l.Raw J B m :=
  fun e he => .inl ((h e he).imp_right fun hh => hh.2.2)
theorem Coloured.centre (h : l.Coloured J B U m) (he : e ∈ B) : l.Centre J m e :=
  (h e he).imp_right fun hh => hh.2.2

theorem Raw.major (h : l.Raw J B m) (hs : l.Readable J) : l.MajorOn J B m := by
  refine (eventually_all_finset B).mpr ?_
  intro e he
  rcases h e he with (hz|hx)|⟨k,hk,h⟩
  · exact hz.abs hs
  · exact hx.abs hs
  exact ((hs.majorB hk).and h).mono fun _ hi => by rw [hi.2];exact hi.1

theorem Raw.split (h : l.Raw J B m) (he : e ∈ B) (hs : l.Readable J) :
    ∃ k, l.Below k J ∧ ∀ᶠ i in l.L, ∀ z,
      |m i e z - s.B i (k i) z| ≤ s.pad i := by
  have hp (i) : 0 ≤ s.pad i := by
    unfold Tower.pad; linarith only [s.cap_pos i,s.reserve_pos]
  rcases h e he with (⟨k,hk,h⟩|⟨k,hk,h⟩)|⟨k,hk,h⟩
  · refine ⟨k,hk,?_⟩
    filter_upwards [h,hk,hs] with i hi hi' hs'
    intro z
    rw [hi,abs_sub_comm,← Tower.W,abs_of_nonneg (s.W_nonneg _ _),Tower.pad]
    linarith only [s.W_max hs'.2.1 hi' z,s.cap_pos i,s.reserve_pos]
  · refine ⟨k,hk,?_⟩
    filter_upwards [h,hk,hs] with i hi hi' hs'
    intro z
    rw [hi,Tower.X,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (s.x_nn _ _),Tower.pad]
    linarith only [s.x_limit hs' hi',s.cap_pos i]
  exact ⟨k,hk,h.mono fun i hi z => by rw [hi,sub_self,abs_zero];exact hp i⟩

end Cut
end Triadic.Fine
