import Triadic.TwoOld

/-! # The linear contribution of a reused vertex -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

theorem factorial_sum (S : SetOf) (f : ℕ → ℝ) (hf : ∀ a, f a = 0 ∨ f a = 1) :
    (∑ a ∈ S, ∑ b ∈ S.erase a, f a * f b) =
      (∑ a ∈ S, f a)^2 - ∑ a ∈ S, f a := by
  rw [sq,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sum,sum_erase_eq_sub ha,mul_sub]
  rcases hf a with h|h <;> simp [h]

namespace Tower
variable (s : Tower) {A R : SetOf} {i u v : ℕ} {ρ x : Map (s.V i)}

def reuse (A : SetOf) (u v : ℕ) (j : ℕ → ℕ) : Factor s :=
  fun i x => ∑ a ∈ A \ {u,v}, strip (s.edges j) u v a i x

theorem strip_binary (j : ℕ → ℕ) (u v a i : ℕ) (x : Map (s.V i)) :
    strip (s.edges j) u v a i x = 0 ∨ strip (s.edges j) u v a i x = 1 := by
  rw [strip,piece,edges]
  rcases s.path_binary i (j i) (x u) (x v) (x a) with h|h
  · exact .inl (by rw [h,zero_div])
  exact .inr (by rw [h,div_self (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card (s.V i):ℝ) ≠ 0)])

theorem old_expansion (hx : x ∈ pinned A R ρ) (hu : u ∈ A) (hv : v ∈ A) (j : ℕ → ℕ) :
    s.oldPart A u v i (j i) x - s.lin i (j i) * s.reuse A u v j i x =
      s.c i * (∑ a ∈ A \ {u,v}, strip (s.edges j) u v a i x *
        (s.remaining A u v i (j i) x - s.x i (j i)^2)) +
      s.c i/2 * (∑ a ∈ A \ {u,v}, ∑ b ∈ (A \ {u,v}).erase a,
        strip (s.edges j) u v a i x * strip (s.edges j) u v b i x) := by
  rw [factorial_sum _ (fun a => strip (s.edges j) u v a i x)
    (fun a => s.strip_binary j u v a i x),← sum_mul,oldPart,offers,s.remaining_eq hx hu hv,lin,reuse]
  unfold strip edges bookCount
  ring

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {A R : SetOf} {B D U : Edges}
  {m n : Ink s} {e f : Edge ℕ} {u v a : ℕ} {ρ : Pins s} {φ ψ : Factor s}

theorem old_correction (h : l.Regular J) (p : Base A B u v) (hm : l.Raw J B m)
    (hj : l.Below j J) (ρ : Pins s) :
    l.Pairing true (-8) A ∅ ρ (words B m) (fun i x =>
      s.oldPart A u v i (j i) x - s.lin i (j i) * s.reuse A u v j i x) := by
  have h₁ := Pairing.sum (S := A \ {u,v}) (F := fun i x a => strip (s.edges j) u v a i x *
    (s.remaining A u v i (j i) x - s.x i (j i)^2)) (fun _ ha => strip_diff h p hj ha hm ρ)
  have h₂ := double_sum h.read p hj hm ρ
  apply ((h₁.smul l.rateC.soft).add (h₂.smul (l.rateC.div 2).soft)).congr
  exact Eventually.of_forall fun _ _ hx => s.old_expansion hx p.cu p.cv j

end Cut
end Triadic.Fine
