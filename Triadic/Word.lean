import Triadic.Envelope

/-! # Products and signed trajectory statistics -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Names
abbrev Marks (V : Type) := Edge ℕ → Edge V → ℝ

def word {V : Type} (B : Edges) (m : Marks V) (x : Map V) :=
  ∏ e ∈ B, m e (edge x e)

variable {V : Type} {A R : SetOf} {B D : Edges} {m n : Marks V}
  {e : Edge ℕ} {x y : Map V}

theorem word_local (hb : pts B ⊆ A) (m : Marks V) : Local A (word B m) :=
  fun _ _ h => prod_congr rfl fun _ he => by rw [edge_congr fun _ hi => h _ (hb (pts_edge he hi))]

theorem word_eq (h : ∀ e ∈ B, m e = n e) : word B m = word B n := by
  funext x
  exact prod_congr rfl fun e he => by rw [h e he]

theorem word_erase (he : e ∈ B) (m : Marks V) (x : Map V) :
    word B m x = m e (edge x e) * word (B.erase e) m x :=
  (mul_prod_erase B (fun e => m e (edge x e)) he).symm

theorem word_union (h : Disjoint B D) (m : Marks V) (x : Map V) :
    word (B ∪ D) m x = word B m x * word D m x := prod_union h

theorem word_abs_le (h : ∀ e ∈ B, |m e (edge x e)| ≤ n e (edge x e)) :
    |word B m x| ≤ word B n x := by
  rw [word,Finset.abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) h

theorem word_nonneg (h : ∀ e ∈ B, 0 ≤ m e (edge x e)) : 0 ≤ word B m x :=
  prod_nonneg h

variable [Fintype V] [Nonempty V]
def density (A R : SetOf) (B : Edges) (ρ : Map V) (m : Marks V) := mass A R ρ (word B m)

theorem density_scale (A R : SetOf) (B : Edges) (ρ : Map V) (m : Marks V) (c : ℝ) :
    density A R B ρ (fun e a => c*m e a) = c^B.card * density A R B ρ m := by
  unfold density word
  simp only [prod_mul_distrib,prod_const,mass_smul]

theorem density_tape (A R : SetOf) (B : Edges) (ρ : Map V) (τ : Edge ℕ → ℕ)
    (X : Tape V) (t : ℝ) :
    density A R B ρ (fun e a => t^2*X a (τ e)) =
      (t^2)^B.card * (raw A R B ρ τ X / (Fintype.card V:ℝ)^(A \ R).card) :=
  density_scale A R B ρ (fun e a => X a (τ e)) (t^2)

theorem density_bound (ha : pts B ⊆ A) (hr : R ⊆ A) (ρ : Map V) (m : Marks V) :
    |density A R B ρ m| ≤ |density (pts B ∪ R) R B ρ m| :=
  mass_shrink (union_subset ha hr) subset_union_right ρ (word_local subset_union_left m)

end Triadic.Names

namespace Triadic.Fine
open Names
abbrev Clock := ℕ → Edge ℕ → ℕ
abbrev Pins (s : Tower) := ∀ i, Map (s.V i)
abbrev Ink (s : Tower) := ∀ i, Marks (s.V i)

def Tower.noise (s : Tower) (τ : Clock) : Ink s := fun i e => s.Z i (τ i e)
def Tower.vault (s : Tower) (J : ℕ → ℕ) : Ink s := fun i _ => s.env i (J i)
def Tower.limit (s : Tower) (J : ℕ → ℕ) : Ink s :=
  fun i _ a => s.Z i (J i) a + s.cap i

def value {s : Tower} (A R : SetOf) (B : Edges) (ρ : Pins s) (m : Ink s) (i : ℕ) :=
  density A R B (ρ i) (m i)

def grade (U : SetOf) (B D : Edges) : ℤ :=
  2*(2*(B.card:ℤ) - 2*(U.card:ℤ) - (D.card:ℤ))

def credit (R : SetOf) (B : Edges) : ℤ :=
  2*((pts B \ R).card:ℤ) - B.card

end Triadic.Fine
