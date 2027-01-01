import Triadic.ApproxNext

/-! # Excluding the diagonal in the cost of creating common neighbours -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

theorem side_distinct {V : Type} [Fintype V] {G : Graph V} {S I : Cert V}
    (hl : Limited r4 G I) (hg : Sound G) (hs : Sound (graph r4 S)) (x y : V) :
    sideCost r4 I (graph r4 S) x y ≤
      ∑ z ∈ freePair x y, adj (graph r4 S) y z * bookCount (co G x z) := by
  rw [sideCost,← sum_subset (subset_univ (freePair x y))]
  · apply sum_le_sum
    intro z hz
    have hx : x ≠ z := by rintro rfl;simp [freePair,duo] at hz
    rw [← r4_pair hg hx]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (hl.sub _))) (flag_nn _)
  intro z _ hz
  have hh : z = x ∨ z = y := by simp [freePair,duo] at hz; tauto
  rcases hh with rfl|rfl
  · have h := card_le_card (hl.sub {z,z})
    rw [offered_none _ _ (by simp),card_empty] at h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero]
  have he : ({z,z} : Edge V) ∉ graph r4 S := fun h => (by simpa using hs _ h : False)
  rw [adj,flag_false he,zero_mul]

theorem root_integral {V : Type} [Fintype V] [Nonempty V] {x y : V} (hxy : x ≠ y)
    (f : V → ℝ) :
    single (freePair x y) f =
      Names.mass baseThree bothRoots (endpoints x y) (fun z => f (z 2)) := by
  have hh := fill (ρ := endpoints x y) (R := bothRoots) (A := bothRoots) (a := 2)
    (p := fun _ => f) Subset.rfl (by decide) (Local.const 1) (fun z => Local.const (f z))
  rw [mass_pin (endpoints_inj hxy),unused_pair,restrict_in (by decide : 0 ∈ bothRoots),
    restrict_in (by decide : 1 ∈ bothRoots),one_mul] at hh
  simpa only [one_mul] using hh

namespace Tower
variable (s : Tower) {i j : ℕ}

def charge (i j : ℕ) (x y : s.V i) :=
  s.p i * sideCost r4 ((s.data i).run.d (j+1)).I (s.G i (j+1)) x y

def trimmed (i j : ℕ) (x : Map (s.V i)) := s.B i (j+1) (duo (x 1) (x 2)) *
  (s.c i * bookCount (s.remaining baseThree 0 2 i j x))

theorem trim_point {x y : s.V i} {z : Map (s.V i)}
    (hz : z ∈ pinned baseThree bothRoots (endpoints x y)) (j : ℕ) :
    s.B i (j+1) (duo y (z 2)) * (s.c i * bookCount (s.common i j x (z 2))) ≤
      3*s.trimmed i j z := by
  have h₀ : z 0 = x := (pinned_iff.mp hz).2 0 (by decide)
  have h₁ : z 1 = y := (pinned_iff.mp hz).2 1 (by decide)
  rw [trimmed,h₁,← h₀,mul_left_comm (3:ℝ),mul_left_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (s.B_nonneg _ _)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (s.p_nonneg _) (sq_nonneg _))
  have he := s.remaining_eq hz (by decide : 0 ∈ baseThree) (by decide : 2 ∈ baseThree) j
  rw [show baseThree \ {0,2} = {1} by decide,sum_singleton,piece] at he
  have hn : 0 ≤ s.remaining baseThree 0 2 i j z :=
    div_nonneg (sum_nonneg fun _ _ => mul_nonneg (s.B_nonneg _ _) (s.B_nonneg _ _)) (by positivity)
  rw [he]
  rcases s.path_binary i j (z 0) (z 2) (z 1) with hd|hd
  · rw [hd,zero_div,bookCount,bookCount]
    nlinarith
  rw [hd,div_self (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (s.V i):ℝ) ≠ 0),
    bookCount,bookCount]
  nlinarith

theorem trim_side {x y : s.V i} (hxy : x ≠ y) (j : ℕ) :
    s.charge i j x y ≤ 3 * Names.mass baseThree bothRoots (endpoints x y) (s.trimmed i j) := by
  have h := side_distinct ((s.data i).run.step j).2.1 (s.sound i j) (s.sound i (j+1)) x y
  refine (mul_le_mul_of_nonneg_left h (s.p_nonneg i)).trans ?_
  let f := fun z => s.B i (j+1) (duo y z) * (s.c i * bookCount (s.common i j x z))
  have h₁ : s.p i * (∑ z ∈ freePair x y, adj (s.G i (j+1)) y z *
      bookCount (co (s.G i j) x z)) = single (freePair x y) f := by
    rw [single,s.card,Finset.mul_sum,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro z _
    have hp := s.positive i
    change s.p i * (s.A i (j+1) (duo y z) * bookCount (s.common i j x z)) =
      s.t i^2 * s.A i (j+1) (duo y z) * (s.p i*s.t i^2 * bookCount (s.common i j x z)) /
        s.t i^4
    field_simp
    ring
  refine h₁.le.trans ?_
  rw [root_integral hxy,← mass_smul]
  exact Names.mass_mono fun _ hz => s.trim_point hz j

theorem charge_pair (h : s.safe i (j+1)) {x y : s.V i} (hxy : x ≠ y) :
    s.common i (j+1) x y ≤ 48*log (s.t i) +
      12*(Names.mass baseThree bothRoots (endpoints x y) (s.trimmed i j) +
          Names.mass baseThree bothRoots (endpoints y x) (s.trimmed i j)) := by
  have hh := (((s.data i).run.controlled h.2.1).tests (s.p_nonneg i) (s.p_lt i)
    h.2.2).2 x y hxy
  refine hh.trans ?_
  rw [(s.data i).cost.rent,pairRent,pairCost,mul_assoc,mul_add]
  change 4*(12*log (s.t i)) + 4*(s.charge i j x y + s.charge i j y x) ≤ _
  linarith only [s.trim_side hxy j,s.trim_side hxy.symm j]

end Tower
end Triadic.Fine
