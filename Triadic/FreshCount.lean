import Triadic.ScaledOdds

/-! # Exact evaluation of the contribution of unused vertices -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names
namespace Tower
variable (s : Tower) {A R : SetOf} {i u v : ℕ} {x ρ : Map (s.V i)}

def remaining (A : SetOf) (u v i j : ℕ) (x : Map (s.V i)) :=
  single (unused A x) (path (s.B i j) (x u) (x v))

theorem remaining_le (A : SetOf) (u v i j : ℕ) (x : Map (s.V i)) :
    |s.remaining A u v i j x| ≤ s.common i j (x u) (x v) := by
  have h (z) : 0 ≤ path (s.B i j) (x u) (x v) z :=
    mul_nonneg (s.B_nonneg _ _) (s.B_nonneg _ _)
  rw [s.common_path,remaining,single,single,
    abs_of_nonneg (div_nonneg (sum_nonneg fun z _ => h z) (Nat.cast_nonneg _))]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => h _)) (Nat.cast_nonneg _)

theorem remaining_eq (hx : x ∈ pinned A R ρ) (hu : u ∈ A) (hv : v ∈ A) (j : ℕ) :
    s.common i j (x u) (x v) = s.remaining A u v i j x +
      ∑ a ∈ A \ {u,v}, piece x (path (s.B i j) (x u) (x v)) a := by
  rw [s.common_eq,cone,single_split hx hu hv]
  rfl

theorem mean_blank (hx : x ∈ pinned A R ρ) (z : ℝ) :
    single (unused A x) (fun _ => z) = s.dilute A i * z := by
  rw [single,sum_const,nsmul_eq_mul,card_unused_real hx,dilute]
  have hn : (Fintype.card (s.V i):ℝ) ≠ 0 := by rw [s.card];exact pow_ne_zero _ (s.positive i).ne'
  field_simp

theorem T1_eq (hx : x ∈ pinned A R ρ) (u v j : ℕ) :
    s.T1 A u v i j x = s.remaining A u v i j x - s.dilute A i * s.x i j ^ 2 := by
  unfold T1 Tleg remaining
  rw [single_sub,s.mean_blank hx]

theorem T2_eq (hx : x ∈ pinned A R ρ) (u v j : ℕ) :
    s.T2 A u v i j x = s.T1 A u v i j x ^ 2 - s.remaining A u v i j x +
      (2*s.x i j ^ 2 * s.remaining A u v i j x - s.dilute A i * s.x i j ^ 4) /
        Fintype.card (s.V i) := by
  let N := (Fintype.card (s.V i):ℝ)
  let g := path (s.B i j) (x u) (x v)
  have he (z) : s.Tleg i j (x u) (x v) z * s.Tleg i j (x u) (x v) z =
      (N - 2*s.x i j ^ 2)*g z + s.x i j ^ 4 := by
    unfold Tleg g N
    rcases s.path_binary i j (x u) (x v) z with h|h <;> rw [h] <;> ring
  have hh : single (unused A x) (fun z =>
      s.Tleg i j (x u) (x v) z*s.Tleg i j (x u) (x v) z) =
      (N-2*s.x i j^2)*s.remaining A u v i j x + s.dilute A i*s.x i j^4 := by
    simp_rw [he,single_add,single_smul,s.mean_blank hx]
    rfl
  rw [T2,twin_id,hh,T1]
  have hn : (Fintype.card (s.V i):ℝ) ≠ 0 := by rw [s.card];exact pow_ne_zero _ (s.positive i).ne'
  unfold N
  field_simp
  ring

def finitePart (A : SetOf) (u v i j : ℕ) (x : Map (s.V i)) :=
  let r := 1-s.dilute A i
  let w := s.x i j ^ 2
  let z := s.remaining A u v i j x
  s.c i * (-(w*r)*(2+z+w*r/2) - (w*z - s.dilute A i*w^2/2)/Fintype.card (s.V i))

theorem fresh_eq (hx : x ∈ pinned A R ρ) (u v j : ℕ) :
    s.c i*bookCount (s.remaining A u v i j x) =
      s.c i*two.F (s.x i j) + s.freshPart A u v i j x + s.finitePart A u v i j x := by
  rw [two_F,freshPart,s.T2_eq hx,s.T1_eq hx,lin,bookCount,finitePart]
  ring

end Tower
end Triadic.Fine
