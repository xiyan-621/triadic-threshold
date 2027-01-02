import Triadic.ScaleBounds
import Triadic.DecileNormal

/-! # An explicit characterization and a certified enclosure of the limit -/
noncomputable section
open Real Filter Topology
namespace Triadic
open Fine

theorem decileConstant_bounds :
    1.54589398712946991072 < decileConstant ∧ decileConstant < 1.54589398712946991074 := by
  obtain ⟨hl,hr⟩ := precise_sigma
  obtain ⟨hu,hv⟩ := Normal.quantile_bounds
  have h₁ := mul_le_mul hl.le hu.le (by norm_num) sigma_pos.le
  have h₂ := mul_le_mul hr.le hv.le (by linarith only [hu]) (by norm_num)
  rw [decileConstant]
  constructor <;> linarith only [h₁,h₂]

/-- An assertion with no named scale, inverse function or free real parameters.
The integral determines z uniquely. Its value determines the limiting width. -/
theorem r4_decile_exact :
    ∃! z : ℝ, (∫ x in (0:ℝ)..z, exp (-(1/2)*x^2)) = 2/5 * √(2*π) ∧
      let ξ := √((√10-2)/3)
      Tendsto (fun n : ℕ => (n:ℝ)*√(√n) * (bookQuantile 2 (9/10) n - bookQuantile 2 (1/10) n))
        atTop (𝓝 (2 * √(2*ξ) / (1 + 2*ξ^2 + ξ^4/2) * z)) := by
  have hp : 0 < √(2*π) := by positivity
  have ha := Normal.level (by norm_num : (0:ℝ) < 9/10) (by norm_num)
  refine ⟨Normal.quantile (9/10),⟨?_,?_⟩,?_⟩
  · rw [Normal.cdf,add_comm,← eq_sub_iff_add_eq,div_eq_iff hp.ne'] at ha
    rw [show (2:ℝ)/5 = 9/10-1/2 by ring]
    exact ha
  · have ht := r4_decile_limit
    rw [decileConstant_eq,two_F,two_root] at ht
    exact ht
  intro z hz
  apply Normal.cdf_strict.injective
  rw [ha,Normal.cdf]
  unfold Normal.kernel
  rw [hz.1,mul_div_cancel_right₀ _ hp.ne']
  norm_num

theorem r4_certified_width :
    Tendsto (fun n : ℕ => (n:ℝ)*√(√n) * (bookQuantile 2 (9/10) n - bookQuantile 2 (1/10) n))
      atTop (𝓝 decileConstant) ∧
    1.54589398712946991072 < decileConstant ∧ decileConstant < 1.54589398712946991074 :=
  ⟨r4_decile_limit, decileConstant_bounds⟩

end Triadic
