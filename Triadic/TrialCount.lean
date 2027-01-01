import Triadic.OddsExpansion

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names
namespace Tower
variable (s : Tower) {i j : ℕ}

def common (i j : ℕ) (x y : s.V i) := co (s.G i j) x y
def offeredN (i j : ℕ) (x y : s.V i) := (offered r4 (s.G i j) (duo x y)).card
def rawOdds (i j : ℕ) (x y : s.V i) :=
  s.t i^2 * odds (s.p i) (s.offeredN i j x y)
def smallPairs (i j : ℕ) := ∀ x y : s.V i, x ≠ y →
  s.common i j x y ≤ log (s.t i)^2

theorem common_path (i j : ℕ) (x y : s.V i) :
    s.common i j x y =
      single univ (path (s.B i j) x y) := by
  rw [single,s.card,common,co]
  have hh (z : s.V i) : path (s.B i j) x y z =
      (adj (s.G i j) x z * adj (s.G i j) y z) * s.t i ^ 4 := by
    change s.t i ^ 2 * adj (s.G i j) x z * (s.t i ^ 2 * adj (s.G i j) y z) = _
    ring
  simp_rw [hh]
  rw [← sum_mul,mul_div_cancel_right₀ _ (pow_ne_zero _ (s.positive i).ne')]

theorem common_eq (i j : ℕ) (x y : s.V i) :
    s.common i j x y = cone (s.B i j) x y := by
  rw [s.common_path,cone,single,single]
  refine congrArg (fun z : ℝ => z / (Fintype.card (s.V i):ℝ)) (sum_subset (subset_univ _) ?_).symm
  intro z _ hz
  simp [freePair,duo] at hz
  rcases or_iff_not_imp_left.mpr hz with rfl|rfl <;> simp [path,s.B_diag]

theorem common_nn (i j : ℕ) (x y : s.V i) : 0 ≤ s.common i j x y := by
  unfold common co adj
  exact sum_nonneg fun _ _ => mul_nonneg (flag_nn _) (flag_nn _)

theorem offer_formula {x y : s.V i} (hx : x ≠ y) (j : ℕ) :
    (s.offeredN i j x y:ℝ) = bookCount (s.common i j x y) :=
  r4_pair (s.sound _ _) hx

theorem W_step (i j : ℕ) (x y : s.V i) :
    s.W i (j+1) (duo x y) =
      (1-s.A i (j+1) (duo x y))*s.rawOdds i j x y := by
  have hh := (s.data i).run.step_equation j x y
  change s.A i (j+1) (duo x y) = (s.data i).run.Z (j+1) (duo x y) +
    (1-s.A i (j+1) (duo x y))*odds (s.p i) (s.offeredN i j x y) at hh
  rw [W,B,Z,← mul_sub,sub_eq_iff_eq_add'.mpr hh,rawOdds,mul_left_comm]

theorem cone_A (i j : ℕ) (e : Edge (s.V i)) :
    s.A i j e = s.B i j e / s.t i^2 := by
  rw [B,mul_div_cancel_left₀ _ (pow_ne_zero _ (s.positive i).ne')]

theorem A_range (j : ℕ) (e : Edge (s.V i)) : 0 ≤ s.A i j e ∧ s.A i j e ≤ 1 :=
  ⟨flag_nn _,flag_le _⟩

theorem path_binary (i j : ℕ) (x y z : s.V i) :
    path (s.B i j) x y z = 0 ∨ path (s.B i j) x y z = (Fintype.card (s.V i):ℝ) := by
  rw [s.card,path,B,B,A,A]
  by_cases h : duo x z ∈ s.G i j <;> by_cases h' : duo y z ∈ s.G i j <;>
    simp [h,h']
  right
  ring

end Tower

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {x y : Point s}

theorem Readable.common_rate (hs : l.Readable J) (hj : l.Below j J)
    (hx : ∀ᶠ i in l.L, x i ≠ y i) :
    l.O 0 (fun i => s.common i (j i) (x i) (y i)) := by
  simp_rw [s.common_eq]
  exact (hs.majorB hj).cone_bound hs hx

theorem Rate.book {b : Bool} {f : ℕ → ℝ} (h : l.Rate b 0 f) :
    l.Rate b 0 (fun i => bookCount (f i)) :=
  ((Rate.const 1).add (h.scale 2)).add ((h.mulR (h.sub (Rate.const 1))).div 2)

theorem Readable.offer_rate (hs : l.Readable J) (hj : l.Below j J)
    (hx : ∀ᶠ i in l.L, x i ≠ y i) :
    l.O 0 (fun i => (s.offeredN i (j i) (x i) (y i):ℝ)) :=
  (hs.common_rate hj hx).book.of_eq (hx.mono fun _ hi => s.offer_formula hi _)

end Cut
end Triadic.Fine
