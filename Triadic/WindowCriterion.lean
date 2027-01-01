import Triadic.Drift

/-! # From a common deterministic correction to matching quantile bounds

The theorem in this file is an implication. Its hypothesis requires both
the coarse and local estimates for trajectories of the book process.
-/
noncomputable section
open Finset Real Filter Topology
namespace Triadic.Fine
variable {μ u v : ℝ}

theorem common_shift (h : expansion μ) (hu : 0 < u) (hu' : u < 1) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n in atTop,
      |rate u n - centre μ (unit n)| ≤ J/(unit n)^5 := by
  obtain ⟨L,hL,h₁⟩ := bounded_of_expansion h hu hu' false
  obtain ⟨R,hR,h₂⟩ := bounded_of_expansion h hu hu' true
  refine ⟨L+R,by positivity,?_⟩
  filter_upwards [h₁,h₂] with n a b
  simp only [deviation,Bool.false_eq_true,if_false,if_true,error] at a b
  have hh := unit_pos n
  rw [le_div_iff₀ (by positivity),← abs_of_pos (pow_pos hh 5),← abs_mul,abs_le]
  constructor <;> linarith only [a,b,hL,hR]

theorem factor_price (n : ℕ) :
    ((n+3:ℕ):ℝ)*√(√((n+3:ℕ):ℝ)) ≤ 8*(unit n)^5 := by
  have ht := unit_pos n
  have hn : ((n+3:ℕ):ℝ) ≤ 4*(unit n)^4 := by
    rw [← unit_four]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hs : √(√((n+3:ℕ):ℝ)) ≤ 2*unit n := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by linarith only [(unit_total n).2,sq_nonneg (unit n)]⟩
  exact (mul_le_mul hn hs (sqrt_nonneg _) (by positivity)).trans (le_of_eq (by ring))

theorem width_from_expansion (h : expansion μ) (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      d < (n:ℝ)*√(√n)*(bookQuantile 2 v n - bookQuantile 2 u n) ∧
      (n:ℝ)*√(√n)*(bookQuantile 2 v n - bookQuantile 2 u n) ≤ D := by
  obtain ⟨d,hd,hl⟩ := (book_window (by decide : 2 ≤ 2) hu huv hv).1
  obtain ⟨U,hU,hu'⟩ := common_shift h hu (huv.trans hv)
  obtain ⟨W,hW,hv'⟩ := common_shift h (hu.trans huv) hv
  refine ⟨d,8*(U+W),hd,by positivity,hl.and ?_⟩
  simp only [bookQuantile,book_probability_eq _ (by decide : 1 ≤ 2)]
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (hu'.and hv')
  filter_upwards [eventually_ge_atTop (n₀+3)] with m hm
  obtain ⟨n,rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
  obtain ⟨a,b⟩ := hn n (by omega)
  change ↑(n+3)*√(√((n+3:ℕ):ℝ))*(rate v n-rate u n) ≤ _
  have ht := unit_pos n
  have he : rate v n-rate u n ≤ (U+W)/unit n^5 := by
    rw [add_div]
    linarith only [(abs_le.mp a).1,(abs_le.mp b).2]
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ ((n+3:ℕ):ℝ)*√(√((n+3:ℕ):ℝ)))).trans ?_
  refine (mul_le_mul_of_nonneg_right (factor_price n) (by positivity :
    0 ≤ (U+W)/unit n^5)).trans ?_
  exact le_of_eq (by field_simp;ring)

end Triadic.Fine
