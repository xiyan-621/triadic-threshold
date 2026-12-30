import Triadic.RootSquare

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {I : Graph V} {F : Edge V → Finset (Cert V)}
  {p η a μ K : ℝ} {D : ℕ}

/-- A second moment corrected for multiple certificates of the same edge. -/
def loss (η : ℝ) := 4*((exp η)^2*(2+η)-3*(1-η)+1)

theorem loss_zero {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => loss (f n)) atTop (𝓝 0) := by
  have hc : Continuous loss := by unfold loss;fun_prop
  have heq : loss 0 = 0 := by norm_num [loss]
  simpa only [Function.comp_def,heq] using (hc.tendsto _).comp h

theorem compensation {x y g : ℝ} (hμ : 0 < μ) (hk : 2*K ≤ μ)
    (hg : 2*x ≤ g + y) (hy : x ≤ y) :
    μ^2/4 * flag (g ≤ K) ≤ x^2 + μ*y + μ^2 - (3*μ)*x := by
  by_cases h : g ≤ K
  · rw [flag_true h]
    have hh : 2*x-μ/2 ≤ y := by linarith only [h,hk,hg]
    linarith only [sq_nonneg (x-μ/2),mul_le_mul_of_nonneg_left hh hμ.le]
  · rw [flag_false h]
    linarith only [sq_nonneg (x-μ),mul_le_mul_of_nonneg_left hy hμ.le]

theorem RootData.small_graph (h : RootData A I F p η a D)
    (hμ : μ = I.card*a) (hm : 0 < μ) (hk : 2*K ≤ μ) (hd : (D:ℝ)^2 ≤ η*μ) :
    avg (coords V A) p (fun S => flag (((graph A S).card:ℝ) ≤ K)) ≤ loss η := by
  let Q := fun S => (tally I F S)^2 + μ*squares I F S + μ^2 - (3*μ)*tally I F S
  have h₁ : μ^2/4 * avg (coords V A) p (fun S => flag (((graph A S).card:ℝ) ≤ K)) ≤
      avg (coords V A) p Q := by
    rw [← avg_mul]
    exact avg_mono h.nonnegative h.small fun S =>
      compensation hm hk (h.count_once S) (RootData.squares_ge I F S)
  have h₂ := h.second_tally
  have h₃ := h.second_same
  have h₄ := h.lower_mean
  rw [← hμ] at h₂ h₃ h₄
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add_right hd μ) (show 0 ≤ (exp η)^2*μ by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < μ^2/4 by positivity)
  apply h₁.trans
  unfold Q loss
  rw [avg_sub,avg_add,avg_add,avg_mul,avg_mul,avg_const]
  linarith only [h₂,h₅,mul_le_mul_of_nonneg_left h₃ hm.le,mul_le_mul_of_nonneg_left h₄ hm.le]

theorem RootData.fail_bound (h : RootData A I F p η a D)
    (hμ : μ = I.card*a) (hm : 0 < μ) (hk : 2*K ≤ μ) (hd : (D:ℝ)^2 ≤ η*μ) :
    1 - probability V A p ≤ loss η +
      avg (coords V A) p (fun S => flag (graph A S ≠ allPairs V ∧
        K < ((graph A S).card:ℝ))) := by
  rw [probability_avg]
  apply le_trans _ (add_le_add_right (h.small_graph hμ hm hk hd) _)
  rw [← avg_add,← avg_const (coords V A) p 1,← avg_sub]
  refine avg_mono h.nonnegative h.small fun S => ?_
  by_cases hg : graph A S = allPairs V
  · rw [success,flag_true (graph_iff.mp hg),sub_self]
    exact add_nonneg (flag_nn _) (flag_nn _)
  by_cases hs : ((graph A S).card:ℝ) ≤ K
  · rw [flag_true hs]
    exact (sub_le_self _ (flag_nn _)).trans (le_add_of_nonneg_right (flag_nn _))
  rw [flag_true (And.intro hg (lt_of_not_ge hs))]
  exact (sub_le_self _ (flag_nn _)).trans (le_add_of_nonneg_left (flag_nn _))

end Triadic
