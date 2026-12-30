import Triadic.Cleanup

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {n r h ε s : ℝ} {S : Cert V}

theorem polyexp_small {d : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ n : ℝ in atTop, n^2 * exp (-(d*√n)) ≤ ε := by
  have lim := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (sqrt_to_top.const_mul_atTop hd)
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_order.mp lim).2 _ (show 0 < d^4*ε by positivity)] with n hn h
  change (d*√n)^4*exp (-(d*√n)) < d^4*ε at h
  rw [mul_pow,show √n^4 = n^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt hn],
    mul_assoc] at h
  exact le_of_mul_le_mul_left h.le (by positivity)

theorem eventually_ready (hk : 2 ≤ A.k) (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Ready A n h ε := by
  suffices ∀ᶠ n : ℝ in atTop, Ready A n h ε from
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually this
  filter_upwards [eventually_ge_atTop (16:ℝ),sqrt_to_top.eventually (eventually_ge_atTop (16*h)),
    (sqrt_to_top.const_mul_atTop (show 0 < h/16 by positivity)).eventually
      (eventually_ge_atTop (A.k:ℝ)),
    polyexp_small (highRate_pos A hh) he,polyexp_small (show 0 < h/8 by positivity) he]
    with n hn h₁ h₂ h₃ h₄
  have h0 : 0 < n := by linarith
  refine ⟨hk,hn,hh,he,(div_le_one (sqrt_pos.mpr h0)).mpr (by linarith),?_,h₂,h₃,h₄⟩
  nlinarith [sq_sqrt h0.le,mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg n)]

/-- Backward induction on a bound for the remaining number of doublings.
Both the rate and the error are accounted for by the same geometric sum. -/
theorem reserve_induct (R : Ready A n h ε) (hn' : (Fintype.card V:ℝ) ≤ n)
    (i : ℕ) (hi : √n/4 ≤ 2^i*r) (hr : Large A r) (hc : Core A n r S)
    (hl : (2/r+5*h)/√n ≤ s) (hs : s ≤ 1) :
    future A S s ≤ 2/r+5*ε := by
  have hh := R.hh
  have he := R.he
  have hn := R.hn
  have hn0 : 0 < n := by linarith
  induction i generalizing S s r with
  | zero =>
    rw [pow_zero,one_mul] at hi
    have hp : 0 < r := by linarith [hr.1]
    have bc : 5*(h/√n) ≤ s := by
      rw [add_div,mul_div_assoc] at hl
      exact (le_add_of_nonneg_left (by positivity : 0 ≤ 2/r/√n)).trans hl
    exact (cleanup R hn' hr hi hc bc hs).trans (le_add_of_nonneg_left (by positivity))
  | succ i ih =>
    have hp : 0 < r := by linarith [hr.1]
    by_cases stop : √n/4 ≤ r
    · have bc : 5*(h/√n) ≤ s := by
        rw [add_div,mul_div_assoc] at hl
        exact (le_add_of_nonneg_left (by positivity : 0 ≤ 2/r/√n)).trans hl
      exact (cleanup R hn' hr stop hc bc hs).trans (le_add_of_nonneg_left (by positivity))
    have eq : 1/r/√n + (2/(2*r)+5*h)/√n = (2/r+5*h)/√n := by ring
    have hl' := eq.le.trans hl
    rw [show 2/r+5*ε = 1/r + (2/(2*r)+5*ε) by ring]
    refine future_step (fun T => Core A n (2*r) (S ∪ T)) (by positivity)
      (by positivity) hl' hs (by positivity)
      (amplify R.hk hr hn hn' (lt_of_not_ge stop) hc) ?_
    intro T ht
    rw [pow_succ,mul_assoc] at hi
    exact ih hi hr.double ht le_rfl (by linarith [show 0 < 1/r/√n by positivity])

theorem reserve (R : Ready A n h ε) (hn' : (Fintype.card V:ℝ) ≤ n)
    (hr : Large A r) (hc : Core A n r S) (hl : (2/r+5*h)/√n ≤ s) (hs : s ≤ 1) :
    future A S s ≤ 2/r+5*ε := by
  have hp : 0 < r := by linarith [hr.1]
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (√n/4/r) (show (1:ℝ) < 2 by norm_num)
  exact reserve_induct R hn' i ((div_lt_iff₀ hp).mp hi).le hr hc hl hs

theorem choose_large (A : Palette) {u : ℝ} (hu : 0 < u) :
    ∃ r : ℝ, Large A r ∧ 2/r ≤ u := by
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ := (show ∀ᶠ r : ℝ in atTop,
      16 ≤ r ∧ 16*A.k ≤ r ∧ 1024*(A.k.factorial:ℝ) ≤ r ∧ 2/u ≤ r from
    (eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _)))).exists
  refine ⟨r,⟨h₁,by nlinarith,by nlinarith⟩,?_⟩
  rw [div_le_iff₀ (by linarith : 0 < r),mul_comm]
  exact (div_le_iff₀ hu).mp h₄

end Triadic
