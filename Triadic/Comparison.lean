import Triadic.Rounds

/-! Direct comparison with Tian–Yang, arXiv:2611.25447v1, under the
independent (spine, page set) convention. We make no assertion about the
different model using one bit per unmarked vertex set. -/
noncomputable section
open Real Filter Topology
namespace Triadic
variable {k : ℕ}

/-- Formula in Conjecture 4.1 after substituting r = k+2. -/
def candidate (k : ℕ) : ℝ :=
  1/2 * (k.factorial:ℝ)^(1/(2*(k:ℝ))) * ((2*(k:ℝ)-1)/k)^((2*(k:ℝ)-1)/(2*k))

theorem candidate_eq (hk : 2 ≤ k) : candidate k = conjectured k := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hl : 0 < 2*(k:ℝ)-1 := by linarith
  have eq : (2*(k:ℝ)-1)/(2*k) = 1-(2*(k:ℝ))⁻¹ := by field_simp
  unfold candidate conjectured pureConstant
  rw [one_div (2*(k:ℝ)),eq,rpow_sub (div_pos hl hp),rpow_one,
    div_rpow hl.le hp.le,div_rpow (show 0 ≤ (k.factorial:ℝ) by positivity) hl.le,← eq]
  have h1 := rpow_pos_of_pos hp (2*(k:ℝ))⁻¹
  have h2 := rpow_pos_of_pos hl (2*(k:ℝ))⁻¹
  field_simp
  ring

theorem critical_order (hk : 2 ≤ k) :
    (full k (by omega)).profile.critical < pureConstant k ∧ pureConstant k < candidate k := by
  rw [candidate_eq hk]
  exact ⟨full_lt_pure hk,pure_lt_conjectured hk⟩

theorem book_two_fifths (hk : 2 ≤ k) :
    Tendsto (bookChance k (2/5)) atTop (𝓝 1) := by
  apply (book_threshold hk (2/5) (by norm_num)).2
  apply lt_trans (full_strict hk)
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hs : 5/4 < √k := by nlinarith [sq_sqrt (show 0 ≤ (k:ℝ) by positivity),sqrt_nonneg k]
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

def bookQuantile (k : ℕ) (u : ℝ) (n : ℕ) : ℝ :=
  sInf {p : ℝ | p ∈ Set.Icc (0:ℝ) 1 ∧ u ≤ bookProbability (Fin (n-k)) k p}

theorem book_quantile (hk : 2 ≤ k) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n : ℕ => √n * bookQuantile k u n) atTop
      (𝓝 (full k (by omega)).profile.critical) := by
  simp only [bookQuantile,book_probability_eq _ (show 1 ≤ k by omega)]
  exact (full_threshold hk).quantile_limit hu hu'

end Triadic
