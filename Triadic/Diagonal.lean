import Triadic.RootPaths

/-! # Repeated middle vertices in the square of the innovation sum -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

theorem single_bound {V : Type} [Fintype V] {D : Finset V} {f g : V → ℝ}
    (h : ∀ z ∈ D, |f z| ≤ g z) :
    |single D f| ≤ single D g := by
  rw [single,single,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h)) (by positivity)

theorem single_one {V : Type} [Fintype V] (D : Finset V) :
    |single D (fun _ => 1)| ≤ 1 := by
  simp only [single,sum_const,nsmul_eq_mul,mul_one,abs_div,Nat.abs_cast]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ _)) (Nat.cast_nonneg _)

namespace Tower
variable (s : Tower) {i j : ℕ}

theorem Z_sq (j : ℕ) (e : Edge (s.V i)) :
    s.Z i j e ^ 2 = s.t i ^ 2 * s.B i j e + s.W i j e ^ 2 := by
  by_cases h : e ∈ s.G i j
  · rw [s.Z_on h,s.W_on h,B,A,flag_true h]
    ring
  rw [W,s.B_miss h le_rfl]
  ring

theorem repeated_leg (h : s.inside i j) (x y z : s.V i) :
    |path (s.Z i j) x y z * path (s.Z i j) x y z / (Fintype.card (s.V i):ℝ) -
      path (s.B i j) x y z| ≤
      s.cap i^2 / s.t i^2 * (s.B i j (duo x z) + s.B i j (duo y z)) +
      s.cap i^4 / s.t i^4 := by
  let a := duo x z
  let b := duo y z
  have ht := s.positive i
  have h₁ := s.B_nonneg j a
  have h₂ := s.B_nonneg j b
  have he : ∀ e, s.W i j e^2 ≤ s.cap i^2 := fun e =>
    pow_le_pow_left₀ (s.W_nonneg _ _) (s.W_max h le_rfl e) _
  rw [s.card,path,path,← sq,mul_pow,s.Z_sq,s.Z_sq]
  change |(s.t i^2*s.B i j a + s.W i j a^2)*(s.t i^2*s.B i j b + s.W i j b^2) /
    s.t i^4 - s.B i j a*s.B i j b| ≤ _
  rw [show (s.t i^2*s.B i j a + s.W i j a^2)*(s.t i^2*s.B i j b + s.W i j b^2) /
    s.t i^4 - s.B i j a*s.B i j b =
    (s.W i j b^2*s.B i j a + s.W i j a^2*s.B i j b)/s.t i^2 +
    s.W i j a^2 * s.W i j b^2/s.t i^4 by field_simp;ring,
    abs_of_nonneg (by positivity),div_mul_eq_mul_div,mul_add,
    show s.cap i ^ 4 = s.cap i ^ 2 * s.cap i ^ 2 by ring]
  exact add_le_add (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (he b) h₁) (mul_le_mul_of_nonneg_right (he a) h₂)) (sq_nonneg _))
    (div_le_div_of_nonneg_right (mul_le_mul (he a) (he b) (sq_nonneg _) (sq_nonneg _)) (by positivity))

end Tower
namespace Cut
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {x y : Point s}

theorem Readable.diagonal (hs : l.Readable J) (x y : Point s) :
    l.O (-4) (fun i => cone (s.Z i (J i)) (x i) (y i)^2 -
      squareBook (s.Z i (J i)) (x i) (y i) - s.common i (J i) (x i) (y i)) := by
  let D := fun i => freePair (x i) (y i)
  have h := hs.majorB Below.refl
  have h₁ := ((l.cap_rate.pow 2).div_t 2).mulR ((h.row hs x D).add (h.row hs y D))
  have h₂ : l.O 0 (fun i => single (D i) (fun _ => 1)) :=
    (Rate.const 1).of_le (Eventually.of_forall fun i => (single_one _).trans (le_abs_self _))
  apply (h₁.add ((((l.cap_rate.pow 4).div_t 4).mulR h₂).up (by decide))).of_le
  filter_upwards [hs] with i hi
  rw [s.common_eq,squareBook,twin_id,cone,cone,sq,sub_sub_cancel,div_eq_mul_inv,
    ← single_mul,← single_sub,marginal,marginal,← single_add,← single_smul,← single_smul,
    ← single_add]
  refine (single_bound ?_).trans (le_abs_self _)
  intro z _
  rw [← div_eq_mul_inv,mul_one]
  exact s.repeated_leg hi.2.1 _ _ _

end Cut
end Triadic.Fine
