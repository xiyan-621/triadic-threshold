import Triadic.Borderline

/-! # Times on the repeated edges of a small pattern -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def Tower.innov (s : Tower) (j : ℕ → ℕ) : Kernel s := fun i => s.Z i (j i)

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {K M : Kernel s}

def Dated (l : Cut s) (J : ℕ → ℕ) (ε : ℕ → ℝ) (K : Kernel s) :=
  ∃ k, l.Timed J ε k ∧ (K = s.edges k ∨ K = s.centered k ∨ K = s.innov k)

def SignedAt (l : Cut s) (J : ℕ → ℕ) (ε : ℕ → ℝ) (K : Kernel s) :=
  ∃ k, l.Timed J ε k ∧ (K = s.centered k ∨ K = s.innov k)

theorem SignedAt.dated (h : l.SignedAt J ε K) : l.Dated J ε K := by
  obtain ⟨k,hk,h⟩ := h
  exact ⟨k,hk,.inr h⟩

theorem SignedAt.centre (h : l.SignedAt J ε K) (he : ∀ i, m i e = K i) :
    l.Centre J m e := by
  obtain ⟨k,hk,rfl|rfl⟩ := h
  · exact .inr ⟨k,hk.le,Eventually.of_forall he⟩
  exact .inl ⟨k,hk.le,Eventually.of_forall he⟩

theorem Timed.X (h : l.Timed J ε j) : l.SignedAt J ε (s.centered j) := ⟨j,h,.inl rfl⟩
theorem Timed.Z (h : l.Timed J ε j) : l.SignedAt J ε (s.innov j) := ⟨j,h,.inr rfl⟩
theorem Timed.edge_time (h : l.Timed J ε j) : l.Dated J ε (s.edges j) := ⟨j,h,.inl rfl⟩

theorem Dated.raw (h : l.Dated J ε K) (he : ∀ i, m i e = K i) :
    l.Centre J m e ∨ l.ObservedB J m e := by
  obtain ⟨k,hk,rfl|hh⟩ := h
  · exact .inr ⟨k,hk.le,Eventually.of_forall he⟩
  exact .inl (SignedAt.centre ⟨k,hk,hh⟩ he)

theorem Dated.split (h : l.Dated J ε K) (hs : l.Readable J) :
    ∃ k, l.Timed J ε k ∧ ∀ᶠ i in l.L, ∀ z, |K i z - s.B i (k i) z| ≤ s.pad i := by
  obtain ⟨k,hk,hh⟩ := h
  refine ⟨k,hk,?_⟩
  filter_upwards [hk.le,hs] with i hi hs'
  intro z
  rcases hh with rfl|rfl|rfl
  · rw [Tower.edges,sub_self,abs_zero,Tower.pad]
    linarith only [s.cap_pos i,s.reserve_pos]
  · rw [Tower.centered,Tower.X,sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_of_nonneg (s.x_nn _ _),Tower.pad]
    linarith only [s.x_limit hs' hi,s.cap_pos i]
  rw [Tower.innov,abs_sub_comm,← Tower.W,abs_of_nonneg (s.W_nonneg _ _),Tower.pad]
  linarith only [s.W_max hs'.2.1 hi z,s.cap_pos i,s.reserve_pos]

theorem Raw.collapse_time (h : l.Raw J B m) (hs : l.Readable J) (hb : pts B ⊆ A)
    (he : e ∈ B) (hj : l.Timed J ε j) (ht : l.Dated J ε (fun i => m i e)) :
    ∃ r, l.Timed J ε r ∧ ∀ {φ : Factor s} {ρ : Pins s}, l.Controlled A ρ φ →
    l.O (-4) (avgPins A ∅ ρ (fun i x =>
      (words B m i x * gate s j e i x - words B (writeOn m {e} (s.edges r)) i x) * φ i x)) := by
  obtain ⟨k,hk,heq⟩ := ht.split hs
  let r := fun i => min (k i) (j i)
  refine ⟨r,hk.min hj,?_⟩
  intro φ ρ hφ
  have h₀ := h.update hj.le e
  let F : Factor s := fun i x =>
    (m i e (edge x e) - s.B i (k i) (edge x e))/s.t i^2 * φ i x
  have h₁ : l.Pairing true (-4) A ∅ ρ (words B (writeOn m {e} (s.edges j))) F := by
    apply pair_direct hs (empty_subset _) hb (.inl rfl) (h₀.major hs)
    intro x hx
    have hd : l.O 0 (fun i => m i e (edge (x i) e) - s.B i (k i) (edge (x i) e)) :=
      l.pad_rate.of_le (heq.mono fun _ hi => (hi _).trans (le_abs_self _))
    exact (hd.div_t 2).mulR (hφ x hx)
  apply Rate.of_eq h₁
  filter_upwards with i
  apply mass_congr
  intro x _
  simp only [words,F,gate,rewrite_one he,Tower.edges,r,← s.B_gate]
  rw [word_erase he,s.cone_A]
  ring

end Cut
end Triadic.Fine
