import Triadic.ShiftValue

/-!
# The sharp window for the independent two-page book process

Here n counts all vertices. The two fixed vertices do not participate
in the random graph on which closure evolves. Thus N = n − 2.
-/
noncomputable section
open Real Filter Topology
namespace Triadic
open Fine
variable {u v : ℝ}

theorem Fine.rate_eq (u : ℝ) (m : ℕ) : bookQuantile 2 u (m+3) = rate u m := by
  simp only [bookQuantile,book_probability_eq _ (by decide : 1 ≤ 2)]
  rfl

/-- Every fixed quantile has the same order-1/N displacement. -/
theorem r4_second_order (hu : 0 < u) (hu' : u < 1) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ n : ℕ in atTop,
      let N : ℝ := n - 2
      |bookQuantile 2 u n - (two.critical / √N - ((272 - 59*√10)/128) / N)| ≤
        J / (N * √(√N)) := by
  obtain ⟨J,hJ,h⟩ := common_shift expansion_proved hu hu'
  refine ⟨J,hJ,?_⟩
  obtain ⟨m₀,hm⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (m₀+3)] with n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  have he : ((m+3:ℕ):ℝ) - 2 = unit m^4 := by rw [← unit_four];push_cast;ring
  have ht := unit_pos m
  dsimp only
  rw [rate_eq,he,show √(unit m^4) = unit m^2 by
    rw [show 4 = 2*2 by decide,pow_mul,sqrt_sq (sq_nonneg _)],
    sqrt_sq ht.le,← correction_exact,← pow_succ]
  have hc : two.critical / unit m^2 - correction / unit m^4 = centre correction (unit m) := by
    rw [centre];field_simp;ring
  rw [hc]
  exact hm m (by omega)

/-- The width between any two fixed quantiles is Θ(n^(-5/4)). -/
theorem r4_window (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ d D : ℝ, 0 < d ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      d < (n:ℝ)*√(√n)*(bookQuantile 2 v n - bookQuantile 2 u n) ∧
      (n:ℝ)*√(√n)*(bookQuantile 2 v n - bookQuantile 2 u n) ≤ D :=
  width_from_expansion expansion_proved hu huv hv

theorem r4_decile_window :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      (1:ℝ)/10000 < (n:ℝ)*√(√n)*(bookQuantile 2 (9/10) n - bookQuantile 2 (1/10) n) ∧
      (n:ℝ)*√(√n)*(bookQuantile 2 (9/10) n - bookQuantile 2 (1/10) n) ≤ D := by
  obtain ⟨_,D,_,hD,h⟩ := r4_window (by norm_num : (0:ℝ) < 1/10)
    (by norm_num : (1:ℝ)/10 < 9/10) (by norm_num : (9:ℝ)/10 < 1)
  exact ⟨D,hD,r4_deciles.and (h.mono fun _ hi => hi.2)⟩

end Triadic
