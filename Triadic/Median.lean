import Triadic.FiniteLaw

noncomputable section
open Finset Filter Topology
namespace Triadic
variable {k n : ℕ} {u : ℝ}

/-- The defined quantile is the unique solution in the entire probability interval. -/
theorem quantile_solution (A : Palette) (hn : A.k+2 ≤ n) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    let f := probability (Fin (n-A.k)) A
    quantile A u n ∈ Set.Icc (0:ℝ) 1 ∧ f (quantile A u n) = u ∧
      ∀ p ∈ Set.Icc (0:ℝ) 1, f p = u → p = quantile A u n := by
  let V := Fin (n-A.k)
  have hv : 1 < Fintype.card V := by rw [Fintype.card_fin];omega
  obtain ⟨hl,hh⟩ := probability_endpoints A hv
  obtain ⟨v,hv',hvp⟩ := intermediate_value_Icc zero_le_one (continuous_probability V A).continuousOn
    (show u ∈ Set.Icc (probability V A 0) (probability V A 1) by rw [hl,hh];exact hu)
  have eq := (quantile_iff A hn hu hv').mpr hvp
  refine ⟨eq ▸ hv',?_,fun _ hp => (quantile_iff A hn hu hp).mpr⟩
  rw [← eq]
  exact hvp

theorem book_quantile_solution (hk : 1 ≤ k) (hn : k+2 ≤ n) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    let f := bookProbability (Fin (n-k)) k
    bookQuantile k u n ∈ Set.Icc (0:ℝ) 1 ∧ f (bookQuantile k u n) = u ∧
      ∀ p ∈ Set.Icc (0:ℝ) 1, f p = u → p = bookQuantile k u n := by
  dsimp only
  simp only [bookQuantile,book_probability_eq _ hk]
  exact quantile_solution (full k hk) hn hu

theorem r4_median :
    Tendsto (fun n : ℕ => Real.sqrt n * bookQuantile 2 (1/2) n) atTop
      (𝓝 (Real.sqrt ((Real.sqrt 10-2)/3) /
      (1+2*((Real.sqrt 10-2)/3)+((Real.sqrt 10-2)/3)^2/2))) := by
  rw [← two_critical]
  exact book_quantile (by decide) (by norm_num) (by norm_num)

end Triadic
