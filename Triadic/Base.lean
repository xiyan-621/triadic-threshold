import Triadic.Moments

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Triadic

theorem small_rate (c : ℝ) :
    Tendsto (fun n : ℕ => c / Real.sqrt n) atTop (𝓝 0) :=
  (sqrt_to_top.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop c

theorem eventually_small (c : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, c/Real.sqrt n ≤ u :=
  ((tendsto_order.mp (small_rate c)).2 _ hu).mono fun _ h => h.le

/-- Most-pairs estimate, uniform in the choice of two ordinary endpoints.
Only fixed iteration depth is used before letting n tend to infinity. -/
theorem many_common (A : Palette) {c ε : ℝ} (hc : A.profile.critical < c)
    (L : ℕ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V], Fintype.card V = n-A.k →
      ∀ E : Edge V, E.card = 2 →
        avg (coords V A) (c/Real.sqrt n) (fun S => flag ((common A S E).card < L)) ≤ ε := by
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  have hb' := A.profile.critical_pos.trans hb
  have hc' := hb'.trans hbc
  obtain ⟨t,ht⟩ := ((A.profile.diverges hb).eventually
    (eventually_ge_atTop (Real.sqrt (max (4*(L:ℝ)) (8/ε))))).exists
  have hsq : max (4*(L:ℝ)) (8/ε) ≤ (A.profile.iter b t)^2 :=
    (Real.sqrt_le_iff.mp ht).2
  let K := scaleCap A t
  have hpos : 0 < 1 - (b/c)^2 := by
    have h1 := (div_lt_one hc').mpr hbc
    nlinarith [div_pos hb' hc']
  have htend := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hpos
  filter_upwards [eventually_ge_atTop A.k, eventually_gt_atTop (0:ℕ),
      eventually_small c one_pos, eventually_small (overlapCost A K c)
      (show 0 < ε/8 by positivity),htend.eventually
        (eventually_ge_atTop (2*(A.k:ℝ)+3+K))] with n hn hn' hp ho hm
  intro V inst hv E he
  let y := (b/c)*Real.sqrt n
  have hy : 0 < y := by unfold y; positivity
  have hy' : y^2 + A.k + 3 + (K:ℝ) ≤ Fintype.card V := by
    rw [hv,Nat.cast_sub hn]
    unfold y
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hm]
  obtain ⟨F,P,H⟩ := pool_exists A he hb' hy t hy'
  have eq : b/y = c/Real.sqrt n := by unfold y;field_simp;ring
  rw [eq] at H
  have hm' := hsq.trans H
  have hx : Fintype.card V ≤ n := hv.le.trans (Nat.sub_le _ _)
  exact bad_probability P (by positivity) hp rfl hε hε' (le_max_left _ _ |>.trans hm')
    ((div_le_iff₀' hε).mp ((le_max_right _ _).trans hm'))
    (fun R hr => (overlap_estimate P hr hx hn' hc'.le hp).trans ho)

end Triadic
