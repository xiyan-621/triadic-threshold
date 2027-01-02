import Triadic.UniformProfile

/-! # Uniform third-order term on every compact interval of levels -/
noncomputable section
open Real Set Filter Topology
namespace Triadic
open Fine

theorem Normal.tendsto_of_cdf {f : ℕ → ℝ} {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (h : Tendsto (fun i => Normal.cdf (f i)) atTop (𝓝 u)) :
    Tendsto f atTop (𝓝 (Normal.quantile u)) := by
  rw [← Normal.level hu hu'] at h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact ((tendsto_order.mp h).1 _ (Normal.cdf_strict ha)).mono fun i hi =>
      Normal.cdf_strict.lt_iff_lt.mp hi
  intro a ha
  exact ((tendsto_order.mp h).2 _ (Normal.cdf_strict ha)).mono fun i hi =>
    Normal.cdf_strict.lt_iff_lt.mp hi

/-- Quantile locations converge uniformly after centering and rescaling, away from 0 and 1. -/
theorem r4_uniform_position {a b ε : ℝ} (ha : 0 < a) (hb : b < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc a b,
      |windowPosition n (bookQuantile 2 u n) - sigma * Normal.quantile u| < ε := by
  rw [eventually_atTop]
  by_contra! h
  choose n hn u hu hbad using h
  obtain ⟨w,hw,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq hu
  have hw₀ := ha.trans_le hw.1
  have hw₁ := lt_of_le_of_lt hw.2 hb
  have ht : Tendsto (n ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hn tendsto_id).comp hφ.tendsto_atTop
  let y := fun i => windowPosition (n (φ i)) (bookQuantile 2 (u (φ i)) (n (φ i)))
  have hprob : Tendsto (fun i => Normal.cdf (y i / sigma)) atTop (𝓝 w) := by
    have hd : Tendsto (fun i => u (φ i) - Normal.cdf (y i / sigma)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [ht.eventually (r4_uniform_profile hδ),
        ht.eventually (eventually_ge_atTop 4)] with i hδ' h₄
      obtain ⟨hp,hp',_⟩ := book_quantile_solution (by decide : 1 ≤ 2) h₄
        (show u (φ i) ∈ Icc (0:ℝ) 1 from
          ⟨ha.le.trans (hu _).1, (hu _).2.trans hb.le⟩)
      have hc := hδ' _ hp
      rw [hp'] at hc
      rw [Real.dist_eq,sub_zero]
      exact hc
    have hh := hl.sub hd
    rw [sub_zero] at hh
    exact hh.congr' (Eventually.of_forall fun i => sub_sub_cancel _ _)
  have hy : Tendsto y atTop (𝓝 (sigma * Normal.quantile w)) := by
    apply ((Normal.tendsto_of_cdf hw₀ hw₁ hprob).const_mul sigma).congr'
    exact Eventually.of_forall fun i => mul_div_cancel₀ _ sigma_pos.ne'
  have hu' : Tendsto (fun i => Normal.quantile (u (φ i))) atTop (𝓝 (Normal.quantile w)) := by
    apply Normal.tendsto_of_cdf hw₀ hw₁
    apply hl.congr'
    exact Eventually.of_forall fun i =>
      (Normal.level (ha.trans_le (hu _).1) (lt_of_le_of_lt (hu _).2 hb)).symm
  have hgap := ge_of_tendsto (hy.sub (hu'.const_mul sigma)).abs
    (Eventually.of_forall fun i => hbad (φ i))
  rw [sub_self,abs_zero] at hgap
  exact not_le_of_gt he hgap

/-- A single size bound works for every pair of interior levels in a compact interval.
This controls absolute error on the scaled width, even when the levels approach each other. -/
theorem r4_uniform_width {a b ε : ℝ} (ha : 0 < a) (hb : b < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |(n:ℝ)*√(√n)*(bookQuantile 2 v n - bookQuantile 2 u n) -
        sigma * (Normal.quantile v - Normal.quantile u)| < ε := by
  filter_upwards [r4_uniform_position ha hb (half_pos he)] with n h
  intro u hu v hv
  have hv' := abs_lt.mp (h v hv)
  have hu' := abs_lt.mp (h u hu)
  unfold windowPosition at hv' hu'
  apply abs_lt.mpr
  constructor <;> linarith only [hv'.1,hv'.2,hu'.1,hu'.2]

end Triadic
