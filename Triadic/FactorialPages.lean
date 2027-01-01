import Triadic.HighCounts

/-! # Counting ordered distinct pages with falling factorials -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def fall : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, z => z * fall k (z-1)

theorem second_polynomial (z : ℝ) : bookCount z ^ 2 =
    1 + 8 * fall 1 z + 19/2 * fall 2 z + 3 * fall 3 z + 1/4 * fall 4 z := by
  simp only [fall,bookCount]
  ring

def bookMoment (x : ℝ) := 1 + 8*x^2 + 19/2*x^4 + 3*x^6 + x^8/4

namespace Tower
variable (s : Tower) {A R : SetOf} {u v i a : ℕ} {x ρ : Map (s.V i)}

theorem local_rest (hu : u ∈ A) (hv : v ∈ A) (i j : ℕ) : Local A (s.remaining A u v i j) := by
  intro x y he
  have he' : unused A x = unused A y := by
    ext z
    rw [mem_unused,mem_unused]
    exact forall_congr' fun a => forall_congr' fun ha => by rw [he _ ha]
  rw [remaining,remaining,he _ hu,he _ hv,he']

theorem remaining_drop (ha : a ∉ A) (hx : x ∈ pinned (insert a A) R ρ) (u v j : ℕ) :
    s.remaining (insert a A) u v i j x =
      s.remaining A u v i j x - path (s.B i j) (x u) (x v) (x a)/(Fintype.card (s.V i):ℝ) := by
  have h₁ : x a ∈ unused A x := by
    rw [mem_unused]
    intro b hb he
    exact ha ((pinned_inj hx (mem_insert_self _ _) (mem_insert_of_mem hb) he).symm ▸ hb)
  have h₂ := unused_step ha x (x a)
  rw [Function.update_eq_self] at h₂
  rw [remaining,remaining,h₂,single_erase h₁]

theorem page_test (ha : a ∉ A) (hx : x ∈ pinned (insert a A) R ρ) (u v j : ℕ) (g : ℝ → ℝ) :
    path (s.B i j) (x u) (x v) (x a) * g (s.remaining (insert a A) u v i j x) =
      path (s.B i j) (x u) (x v) (x a) * g (s.remaining A u v i j x - 1) := by
  rw [s.remaining_drop ha hx]
  rcases s.path_binary i j (x u) (x v) (x a) with h|h
  · simp [h]
  rw [h,div_self (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (s.V i):ℝ) ≠ 0)]

theorem extract (ha : a ∉ A) (hu : u ∈ A) (hv : v ∈ A) {f : Map (s.V i) → ℝ}
    (hf : Local A f) (j : ℕ) (g : ℝ → ℝ) :
    Names.mass A ∅ ρ (fun x => f x *
      (s.remaining A u v i j x * g (s.remaining A u v i j x-1))) =
    Names.mass (insert a A) ∅ ρ (fun x => f x *
      path (s.B i j) (x u) (x v) (x a) * g (s.remaining (insert a A) u v i j x)) := by
  have hg : Local A (fun x => g (s.remaining A u v i j x-1)) :=
    fun x y he => by dsimp only;rw [s.local_rest hu hv i j x y he]
  have h := fill_path (ρ := ρ) (empty_subset _) ha hu hv (hf.mul hg) (s.B i j)
  refine Eq.trans (mass_congr ?_) (h.trans (mass_congr ?_))
  · intro x _
    dsimp only [remaining];ring
  intro x hx
  rw [mul_assoc (f x) (path _ _ _ _),s.page_test ha hx]
  ring

end Tower
end Triadic.Fine
