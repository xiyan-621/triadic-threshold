import Triadic.TimeControl

/-! # Exact renaming of a fresh leaf including the dilution factor -/
noncomputable section
open Finset Function
open scoped Classical
namespace Triadic.Names
variable {V : Type} [Fintype V] [Nonempty V] {D : Finset V} {x : Map V}
  {A R : SetOf} {ρ : Map V} {a : ℕ} {g : Map V → ℝ} {f : Map V → V → ℝ}

omit [Nonempty V] in
theorem single_leaf (D : Finset V) (f : V → ℝ) :
    single D (fun y => single (D.erase y) f) =
      ((D.card:ℝ)-1) / Fintype.card V * single D f := by
  have he : single D (fun y => single (D.erase y) f) =
      single D (fun y => single D f - f y / Fintype.card V) :=
    single_eq fun _ hy => single_erase hy f
  rw [he,single_sub,show (fun y => f y / (Fintype.card V:ℝ)) =
    (fun y => f y * (Fintype.card V:ℝ)⁻¹) by funext;rw [div_eq_mul_inv],single_mul]
  simp only [single,sum_const,nsmul_eq_mul]
  ring

theorem leaf_insert (hr : R ⊆ A) (ha : a ∉ A) (hg : Local A g)
    (hf : ∀ z, Local A (fun x => f x z)) :
    mass (insert a A) R ρ (fun x => g x * single (unused (insert a A) x) (f x)) =
      (1-((insert a A).card:ℝ)/Fintype.card V) *
        mass (insert a A) R ρ (fun x => g x * f x (x a)) := by
  rw [integrate_new ha hr,← fill hr ha hg hf,← mass_smul]
  refine mass_congr fun x hx => ?_
  have h (z : V) : f (update x a z) = f x := funext fun y => (hf y).upd ha x z
  have he : ((unused A x).card-1:ℝ)/Fintype.card V =
      1 - ((insert a A).card:ℝ)/Fintype.card V := by
    rw [card_unused_real hx,card_insert_of_not_mem ha,Nat.cast_add,Nat.cast_one]
    have hn : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
    ring
  simp only [hg.upd ha,h,unused_step ha]
  change single (unused A x) (fun z => g x * single ((unused A x).erase z) (f x)) = _
  rw [single_smul,single_leaf,he,mul_left_comm]

theorem leaf_swap (hr : R ⊆ A) (ha : a ∈ A) (hn : a ∉ R) (hg : Local (A.erase a) g)
    (hf : ∀ z, Local (A.erase a) (fun x => f x z)) :
    mass A R ρ (fun x => g x * single (unused A x) (f x)) =
      (1-(A.card:ℝ)/Fintype.card V) * mass A R ρ (fun x => g x * f x (x a)) := by
  have hh := leaf_insert (ρ := ρ) (subset_erase.mpr ⟨hr,hn⟩) (not_mem_erase _ _) hg hf
  rwa [insert_erase ha] at hh

end Triadic.Names
