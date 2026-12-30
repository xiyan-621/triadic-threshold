import Triadic.Information

/-! Lower bounds on the critical window, in the original p-coordinate. -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {A : Palette} {b R L D u v w : ℝ}

theorem quantile_zero (A : Palette) (hk : 2 ≤ A.k) (hu : 0 < u) (hu' : u < 1) :
    Tendsto (quantile A u) atTop (𝓝 0) := by
  have h := sharp_threshold A hk
  obtain ⟨b,hb,hb'⟩ := exists_between h.1
  have h₁ := h.bracket hu hu' hb hb' (show A.profile.critical < A.profile.critical+1 by linarith)
  apply tendsto_const_nhds.squeeze' (small_rate (A.profile.critical+1))
  · filter_upwards [eventually_ge_atTop (A.k+2)] with n hn
    exact (quantile_solution A hn ⟨hu.le,hu'.le⟩).1.1
  · filter_upwards [h₁,eventually_gt_atTop (0:ℕ)] with n hn hn'
    rw [le_div_iff₀ (show 0 < √(n:ℝ) by positivity),mul_comm]
    exact hn.2

theorem cut_quantile (hk : 2 ≤ A.k) (h : GapConstants A b R L D)
    (hb : 16*b < A.profile.critical) (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => cutRate A D n (quantile A u n)) atTop (𝓝 u) := by
  have h₁ := (tendsto_order.mp ((sharp_threshold A hk).quantile_limit hu hu')).1 _ hb
  have h₂ : ∀ᶠ n : ℕ in atTop, u ≤ cutRate A D n (quantile A u n) ∧
      cutRate A D n (quantile A u n) - u ≤ gapError b √n := by
    filter_upwards [h₁,eventual_size h,eventually_ge_atTop (A.k+2)] with n hr t hn
    obtain ⟨hp,heq,_⟩ := quantile_solution A hn ⟨hu.le,hu'.le⟩
    rw [mul_comm (√(n:ℝ))] at hr
    have ht := truncation_error _ hk h t.scale t.lower t.upper hp.1 hp.2 hr.le t.small
    rw [heq] at ht
    exact ht
  apply tendsto_order.mpr
  refine ⟨fun a ha => h₂.mono fun _ hh => ha.trans_le hh.1,?_⟩
  intro a ha
  filter_upwards [h₂,small_gapError h.pos (show 0 < (a-u)/2 by linarith)] with n hn hε
  linarith only [hn.2,hε,ha]

theorem quantiles_inside (A : Palette) (hk : 2 ≤ A.k) (hu : 0 < u) (huv : u < v)
    (hv : v < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < quantile A u n ∧ quantile A u n < quantile A v n ∧
      quantile A v n < 1 := by
  have h := sharp_threshold A hk
  have hl := (tendsto_order.mp (h.quantile_limit hu (huv.trans hv))).1 0 h.1
  have hr := (tendsto_order.mp (quantile_zero A hk (hu.trans huv) hv)).2 1 one_pos
  filter_upwards [hl,hr,eventually_ge_atTop (A.k+2)] with n hn hn' hsize
  obtain ⟨hp,he,_⟩ := quantile_solution A hsize ⟨hu.le,(huv.trans hv).le⟩
  obtain ⟨hq,hf,_⟩ := quantile_solution A hsize ⟨(hu.trans huv).le,hv.le⟩
  refine ⟨pos_of_mul_pos_right hn (sqrt_nonneg _),?_,hn'⟩
  by_contra! hm
  have hh := probability_mono (Fin (n-A.k)) A hq.1 hm hp.2
  rw [he,hf] at hh
  exact not_le_of_gt huv hh

theorem window_lower (hk : 2 ≤ A.k) (h : GapConstants A b R L D)
    (hb : 16*b < A.profile.critical) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hw' : (4*D+1)*w^2 < -8*A.profile.critical^2*log (affinity u v)) :
    ∀ᶠ n : ℕ in atTop, w < (n:ℝ)*√(√n)*(quantile A v n - quantile A u n) := by
  have h₁ := cost_limit ((sharp_threshold A hk).quantile_limit hu (huv.trans hv))
    (quantile_zero A hk (hu.trans huv) hv) (affinity_interior hu huv hv).1
    (cut_quantile hk h hb hu (huv.trans hv)) (cut_quantile hk h hb (hu.trans huv) hv)
  filter_upwards [(tendsto_order.mp h₁).1 _ hw',quantiles_inside A hk hu huv hv,
    eventual_size h] with n hn hi t
  have h₂ := scaled_cost A h.cap_pos t.scale.one hi.1 hi.2.1.le hi.2.2
  have hd := h.cap_pos
  have hp : 0 ≤ (n:ℝ)*√(√n)*(quantile A v n - quantile A u n) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hi.2.1.le)
  by_contra! hm
  exact not_le_of_gt (hn.trans_le h₂) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp hm 2) (by positivity))

theorem window_upper (A : Palette) (hk : 2 ≤ A.k) (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    Tendsto (fun n : ℕ => √n*(quantile A v n - quantile A u n)) atTop (𝓝 0) := by
  have h := sharp_threshold A hk
  simpa only [mul_sub,sub_self] using
    (h.quantile_limit (hu.trans huv) hv).sub (h.quantile_limit hu (huv.trans hv))

/-- Every nondegenerate fixed quantile interval has width Ω(n^(-5/4)) and o(n^(-1/2)). -/
theorem critical_window (A : Palette) (hk : 2 ≤ A.k) (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    (∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop,
      w < (n:ℝ)*√(√n)*(quantile A v n - quantile A u n)) ∧
    Tendsto (fun n : ℕ => √n*(quantile A v n - quantile A u n)) atTop (𝓝 0) := by
  refine ⟨?_,window_upper A hk hu huv hv⟩
  have hc := A.profile.critical_pos
  obtain ⟨R,L,D,h⟩ := choose_gap A (show 0 < A.profile.critical/32 by positivity)
  have hd := h.cap_pos
  obtain ⟨h₀,h₁⟩ := affinity_interior hu huv hv
  have ht : 0 < -8*A.profile.critical^2*log (affinity u v) :=
    mul_pos_of_neg_of_neg (by rw [neg_mul];exact neg_neg_of_pos (by positivity)) (log_neg h₀ h₁)
  have hp : 0 < 4*D+1 := by positivity
  obtain ⟨w,hw,hw'⟩ := exists_between (sqrt_pos.mpr (div_pos ht hp))
  refine ⟨w,hw,window_lower hk h (by linarith) hu huv hv ?_⟩
  rw [mul_comm,← lt_div_iff₀ hp]
  exact (lt_sqrt hw.le).mp hw'

theorem book_window {k : ℕ} (hk : 2 ≤ k) (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    (∃ w : ℝ, 0 < w ∧ ∀ᶠ n : ℕ in atTop,
      w < (n:ℝ)*√(√n)*(bookQuantile k v n - bookQuantile k u n)) ∧
    Tendsto (fun n : ℕ => √n*(bookQuantile k v n - bookQuantile k u n)) atTop (𝓝 0) := by
  simp only [bookQuantile,book_probability_eq _ (show 1 ≤ k by omega)]
  exact critical_window (full k (by omega)) hk hu huv hv

end Triadic
