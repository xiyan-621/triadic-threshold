import Triadic.RawMarks

/-! # Products on a repeated edge at different observation times -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

theorem rewrite_one {s : Tower} {B : Edges} {e : Edge ℕ} (he : e ∈ B)
    (m : Ink s) (K : Kernel s) (i : ℕ) (x : Map (s.V i)) :
    word B (writeOn m {e} K i) x = word (B.erase e) (m i) x * K i (edge x e) := by
  have hh := write_one (m := m) (K := K) (not_mem_erase e B) i x
  rwa [insert_erase he] at hh

def gate (s : Tower) (j : ℕ → ℕ) (e : Edge ℕ) : Factor s :=
  fun i x => s.A i (j i) (edge x e)

namespace Tower
variable (s : Tower) {i : ℕ}

theorem B_gate (j k : ℕ) (e : Edge (s.V i)) :
    s.B i k e * s.A i j e = s.B i (min k j) e := by
  rcases le_total k j with h|h
  · rw [min_eq_left h]
    by_cases he : e ∈ s.G i j
    · rw [A,flag_true he,mul_one]
    rw [s.B_miss he h,zero_mul]
  rw [min_eq_right h]
  by_cases he : e ∈ s.G i j
  · simp [B,A,he,s.increasing i h he]
  rw [A,flag_false he,mul_zero,s.B_miss he le_rfl]

theorem strip_gate (j : ℕ → ℕ) (u v a : ℕ) (i : ℕ) (x : Map (s.V i)) :
    strip (s.edges j) u v a i x = gate s j {u,a} i x * gate s j {v,a} i x := by
  rw [strip,piece,path,s.card,gate,gate,edge_duo,edge_duo,edges,B,B]
  have hp := s.positive i
  field_simp
  ring

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

def Controlled (l : Cut s) (A : SetOf) (ρ : Pins s) (φ : Factor s) :=
  ∀ x : Pins s, (∀ᶠ i in l.L, x i ∈ pinned A ∅ (ρ i)) → l.O 0 (fun i => φ i (x i))

theorem Controlled.times (h : l.Controlled A ρ φ) (h' : l.Controlled A ρ ψ) :
    l.Controlled A ρ (fun i x => φ i x * ψ i x) :=
  fun x hx => (h x hx).mulR (h' x hx)

theorem Controlled.gate (h : l.Controlled A ρ φ) (j : ℕ → ℕ) (e : Edge ℕ) :
    l.Controlled A ρ (fun i x => gate s j e i x * φ i x) := by
  apply Controlled.times _ h
  intro x _
  apply Rate.of_const 1
  filter_upwards with i
  rw [Fine.gate,abs_of_nonneg (s.A_range _ _).1]
  exact (s.A_range _ _).2

theorem Below.min (h : l.Below k J) (h' : l.Below j J) :
    l.Below (fun i => min (k i) (j i)) J :=
  (h.and h').mono fun _ hi => min_le_of_left_le hi.1

theorem Raw.collapse (h : l.Raw J B m) (hs : l.Readable J) (hb : pts B ⊆ A)
    (he : e ∈ B) (hj : l.Below j J) :
    ∃ r, l.Below r J ∧ ∀ {φ : Factor s} {ρ : Pins s}, l.Controlled A ρ φ →
    l.O (-4) (avgPins A ∅ ρ (fun i x =>
      (words B m i x * gate s j e i x - words B (writeOn m {e} (s.edges r)) i x) * φ i x)) := by
  obtain ⟨k,hk,heq⟩ := h.split he hs
  let r := fun i => min (k i) (j i)
  refine ⟨r,hk.min hj,?_⟩
  intro φ ρ hφ
  have h₀ := h.update hj e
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
