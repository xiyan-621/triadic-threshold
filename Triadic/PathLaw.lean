import Triadic.RoundPath

noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.RoundPath
variable {V : Type} [Fintype V] {b : Plan V} {p : ℝ} {k : ℕ}
  (a : RoundPath b r4 p)

def entry (k : ℕ) (x y : V) := adj (a.G k) x y
def noise (k : ℕ) (x y : V) := a.Z k {x,y}
def count (k : ℕ) (x y : V) := co (a.G k) x y
def weightedBooks (k : ℕ) (x y : V) := ∑ z, a.entry (k+1) y z * bookCount (a.count k x z)

/-- The centered correction vanishes on edges that have already appeared.
The equation holds at every round, without a regularity assumption. -/
theorem equation (k : ℕ) (e : Edge V) :
    flag (e ∈ a.G (k+1)) = a.Z (k+1) e +
      (1-flag (e ∈ a.G (k+1)))*response p (a.G k) e :=
  processed_edge (a.step k).2.2.1 (a.step k).1 (a.step k).2.1 p e

theorem mean_equation (k : ℕ) :
    ((a.G (k+1)).card:ℝ) = a.total (k+1) +
      ∑ e ∈ allPairs V, (1-flag (e ∈ a.G (k+1)))*response p (a.G k) e := by
  have hh : (allPairs V).filter (· ∈ a.G (k+1)) = a.G (k+1) := by
    ext e
    exact mem_filter.trans ⟨And.right,fun h => ⟨mem_allPairs.mpr (a.sound _ e h),h⟩⟩
  rw [total,← sum_add_distrib]
  simpa only [sum_flag_card,hh] using
    sum_congr (s₁ := allPairs V) rfl (fun e _ => a.equation k e)

theorem noise_zero (e : Edge V) : a.Z 0 e = 0 := by
  rw [← a.tape_eq le_rfl e,a.empty]
  rfl

theorem noise_diag (k : ℕ) (x : V) : a.noise k x x = 0 := by
  cases k with
  | zero => exact a.noise_zero _
  | succ k =>
    have hn : ({x,x} : Edge V) ∉ a.G (k+1) := fun h =>
      (by simpa using a.sound _ _ h : False)
    have hh := a.equation k {x,x}
    rw [flag_false hn,response,offered_none _ _ (by simp)] at hh
    simpa [odds,noise] using hh.symm

theorem step_equation (k : ℕ) (x y : V) :
    a.entry (k+1) x y = a.noise (k+1) x y +
      (1-a.entry (k+1) x y) * odds p (offered r4 (a.G k) {x,y}).card :=
  a.equation k {x,y}

theorem pair_bound (h : a.inside (k+1)) (hm : (a.G (k+1)).card ≤ b.M)
    {x y : V} (hxy : x ≠ y) :
    a.count (k+1) x y ≤ 4*b.r + 4*p*(a.weightedBooks k x y + a.weightedBooks k y x) := by
  refine (((a.controlled h).tests a.hp a.hp' hm).2 x y hxy).trans ?_
  have hp := a.hp
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (side_le (a.step k).2.1 (a.sound k) _ _)
      (side_le (a.step k).2.1 (a.sound k) _ _)) (by positivity))

end Triadic.RoundPath
