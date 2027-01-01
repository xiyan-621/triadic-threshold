import Triadic.LegValues

/-! # Contribution from pages on unused labels -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V]

theorem single_sum {α : Type} (L : Finset α) (D : Finset V) (f : V → α → ℝ) :
    single D (fun x => ∑ a ∈ L, f x a) = ∑ a ∈ L, single D (fun x => f x a) := by
  unfold single
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]
theorem twin_sum {α : Type} (L : Finset α) (D : Finset V) (f : V → α → ℝ) (g : V → ℝ) :
    twin D (fun x => ∑ a ∈ L, f x a) g = ∑ a ∈ L, twin D (fun x => f x a) g := by
  simp only [twin,sum_mul,single_sum]
theorem twin_both {α : Type} (L : Finset α) (D : Finset V) (f : V → α → ℝ) (c : α → ℝ) :
    twin D (fun x => ∑ a ∈ L, c a * f x a) (fun x => ∑ a ∈ L, c a * f x a) =
      ∑ a ∈ L, ∑ b ∈ L, c a * c b * twin D (fun x => f x a) (fun x => f x b) := by
  rw [twin_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [twin_swap,twin_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [twin_smul,twin_swap,twin_smul]
  ring

theorem twin_congr {D : Finset V} {f f' g g' : V → ℝ} (h : ∀ y ∈ D, f y = f' y)
    (k : ∀ y ∈ D, g y = g' y) : twin D f g = twin D f' g' :=
  single_eq fun _ hy => by
    rw [h _ hy,single_eq (f := g) (g := g') (fun _ hx => k _ (mem_erase.mp hx).2)]

end Triadic.Names

namespace Triadic.Fine
open Names
variable {s : Tower} {A R : SetOf} {B : Edges} {u v i j : ℕ}

def Tower.Tleg (s : Tower) (i j : ℕ) (x y z : s.V i) :=
  path (s.B i j) x y z - (s.x i j)^2

def Tower.lin (s : Tower) (i j : ℕ) := s.c i * (2+(s.x i j)^2)
def Tower.dilute (s : Tower) (A : SetOf) (i : ℕ) :=
  1-(A.card:ℝ)/(Fintype.card (s.V i):ℝ)
def Tower.a (s : Tower) (A : SetOf) (i j : ℕ) :=
  s.lin i j * s.x i j * s.dilute A i

def Tower.T1 (s : Tower) (A : SetOf) (u v i j : ℕ) (x : Map (s.V i)) :=
  single (unused A x) (s.Tleg i j (x u) (x v))
def Tower.T2 (s : Tower) (A : SetOf) (u v i j : ℕ) (x : Map (s.V i)) :=
  twin (unused A x) (s.Tleg i j (x u) (x v)) (s.Tleg i j (x u) (x v))

def Tower.freshPart (s : Tower) (A : SetOf) (u v i j : ℕ) (x : Map (s.V i)) :=
  s.lin i j * s.T1 A u v i j x + s.c i/2 * s.T2 A u v i j x

theorem Tower.leg_eq (s : Tower) (i j : ℕ) (x : Map (s.V i)) (huv : u ≠ v) (z : s.V i) :
    s.Tleg i j (x u) (x v) z =
      ∑ g ∈ parts u v, coeff g (s.x i j) * leg g (s.X i j) x z := by
  rw [parts_sum huv,Tower.Tleg,path,Tower.X,Tower.X]
  ring

theorem Tower.first_eq (s : Tower) (i : ℕ) (j : ℕ → ℕ) (A : SetOf) (x : Map (s.V i))
    (huv : u ≠ v) :
    s.T1 A u v i (j i) x =
      s.x i (j i) * legOne A {u} (s.centered j) i x +
      s.x i (j i) * legOne A {v} (s.centered j) i x +
      legOne A {u,v} (s.centered j) i x := by
  unfold T1 legOne centered
  rw [← single_smul,← single_smul,← single_add,← single_add]
  apply single_eq
  intro z _
  rw [leg_one,leg_one,leg_full huv,Tleg,path,path]
  simp only [X]
  ring

theorem Tower.second_eq (s : Tower) (i : ℕ) (j : ℕ → ℕ) (A : SetOf) (x : Map (s.V i))
    (huv : u ≠ v) :
    s.T2 A u v i (j i) x =
      ∑ g ∈ parts u v, ∑ h ∈ parts u v,
        (coeff g (s.x i (j i)) * coeff h (s.x i (j i))) *
          legTwo A g h (s.centered j) i x := by
  unfold T2 legTwo centered
  have he := funext (s.leg_eq i (j i) x huv)
  rw [he]
  exact twin_both _ _ (fun z g => leg g (s.X i (j i)) x z) (fun g => coeff g (s.x i (j i)))

end Triadic.Fine
