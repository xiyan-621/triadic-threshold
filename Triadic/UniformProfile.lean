import Triadic.WidthConstant

/-! # Uniform approximation of the whole transition and of its interior inverse -/
noncomputable section
open Real Filter Topology Set
namespace Triadic
open Fine

/-- The fitted Gaussian probability at an exact finite quantile converges to its level. -/
theorem r4_gaussian_at_quantile {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => Normal.cdf (windowPosition n (bookQuantile 2 u n) / sigma))
      atTop (𝓝 u) := by
  have h := (r4_position_limit hu hu').div_const sigma
  rw [mul_div_cancel_left₀ _ sigma_pos.ne'] at h
  simpa only [Normal.level hu hu'] using (Normal.cdf_cont.tendsto _).comp h

set_option maxHeartbeats 900000 in
/-- The approximation error in probability tends to zero uniformly for all trial rates. -/
theorem r4_uniform_profile {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ Icc (0:ℝ) 1,
      |bookProbability (Fin (n-2)) 2 p - Normal.cdf (windowPosition n p / sigma)| < ε := by
  rw [eventually_atTop]
  by_contra! h
  choose n hn p hp hbad using h
  let f := fun i => bookProbability (Fin (n i-2)) 2 (p i)
  let g := fun i => Normal.cdf (windowPosition (n i) (p i) / sigma)
  have hb (i) : (f i, g i) ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
    refine ⟨?_,(Normal.cdf_pos _).le,(Normal.cdf_lt _).le⟩
    dsimp [f]
    rw [book_probability_eq _ (by decide : 1 ≤ 2)]
    exact probability_bounds _ _ (hp i).1 (hp i).2
  obtain ⟨⟨a,b⟩,hab,φ,hφ,hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hb
  have ha : Tendsto (f ∘ φ) atTop (𝓝 a) := hlim.fst_nhds
  have hb' : Tendsto (g ∘ φ) atTop (𝓝 b) := hlim.snd_nhds
  have htop : Tendsto (n ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hn tendsto_id).comp hφ.tendsto_atTop
  have h4 := htop.eventually (eventually_ge_atTop 4)
  have hgap : ε ≤ |a-b| := ge_of_tendsto (ha.sub hb').abs
    (Eventually.of_forall fun i => hbad (φ i))
  have hne : a ≠ b := by intro hx;rw [hx,sub_self,abs_zero] at hgap;exact not_le_of_gt he hgap
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨u,hu,hv⟩ := exists_between hlt
    have hu₀ := lt_of_le_of_lt hab.1.1 hu
    have hu₁ := lt_of_lt_of_le hv hab.2.2
    have ht := (r4_gaussian_at_quantile hu₀ hu₁).comp htop
    obtain ⟨i,hi,hf,hg⟩ :=
      (h4.and ((ha.eventually_lt tendsto_const_nhds hu).and (ht.eventually_lt hb' hv))).exists
    obtain ⟨hq,hq',_⟩ := book_quantile_solution (by decide : 1 ≤ 2) hi ⟨hu₀.le,hu₁.le⟩
    have hle := (windowPosition_strict (Nat.lt_of_lt_of_le (by decide : 0 < 4) hi)).lt_iff_lt.mp
      ((div_lt_div_iff_of_pos_right sigma_pos).mp (Normal.cdf_strict.lt_iff_lt.mp hg))
    apply not_le_of_gt hf
    rw [← hq']
    dsimp [Function.comp_def,f]
    simp only [book_probability_eq _ (by decide : 1 ≤ 2)]
    exact probability_mono _ _ hq.1 hle.le (hp _).2
  obtain ⟨u,hu,hv⟩ := exists_between hgt
  have hu₀ := lt_of_le_of_lt hab.2.1 hu
  have hu₁ := lt_of_lt_of_le hv hab.1.2
  have ht := (r4_gaussian_at_quantile hu₀ hu₁).comp htop
  obtain ⟨i,hi,hg,hf⟩ :=
    (h4.and ((hb'.eventually_lt ht hu).and (tendsto_const_nhds.eventually_lt ha hv))).exists
  obtain ⟨hq,hq',_⟩ := book_quantile_solution (by decide : 1 ≤ 2) hi ⟨hu₀.le,hu₁.le⟩
  have hle := (windowPosition_strict (Nat.lt_of_lt_of_le (by decide : 0 < 4) hi)).lt_iff_lt.mp
    ((div_lt_div_iff_of_pos_right sigma_pos).mp (Normal.cdf_strict.lt_iff_lt.mp hg))
  apply not_le_of_gt hf
  rw [← hq']
  dsimp [Function.comp_def,f]
  simp only [book_probability_eq _ (by decide : 1 ≤ 2)]
  exact probability_mono _ _ (hp _).1 hle.le hq.2

end Triadic
