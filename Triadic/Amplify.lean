import Triadic.Core

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
variable {V : Type} [Fintype V] {A : Palette} {n r p δ : ℝ}
  {S : Cert V} {B : Finset V}

theorem summable_error (hr : 16 ≤ r) :
    (2*r)^2 * exp (-((2*r)^2/8)) ≤ 1/r := by
  have hp : 0 < r := by linarith
  have hl : 2*r ≤ exp ((2*r)^2/24) := by nlinarith [add_one_le_exp ((2*r)^2/24)]
  have h := pow_le_pow_left₀ (by positivity) hl 3
  rw [← exp_nat_mul, show (↑(3:ℕ):ℝ)*((2*r)^2/24) = (2*r)^2/8 by push_cast;ring] at h
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hp]
  nlinarith [show 0 < r^3 by positivity]

theorem amplify (hk : 2 ≤ A.k) (hr : Large A r) (hn : 16 ≤ n)
    (hn' : (Fintype.card V:ℝ) ≤ n) (hsmall : r < √n/4)
    (hc : Core A n r S) :
    avg (coords V A) (1/r/√n) (fun T => flag (¬ Core A n (2*r) (S ∪ T))) ≤ 1/r := by
  have hr' : 0 < r := by linarith [hr.1]
  have hn0 : 0 < n := by linarith
  have hp : 1/r/√n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul,div_le_iff₀ hr']
    nlinarith [hr.1]
  obtain ⟨B,hB⟩ := hc
  have hb : (3/4 + 3/(2*r))*n ≤ (B.card:ℝ) := by
    apply le_trans _ hB.1
    apply mul_le_mul_of_nonneg_right _ hn0.le
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ (by positivity) hr']
    linarith
  refine (core_bound (fun T => S ∪ T) (by positivity) hn0 hb
    ((Nat.cast_le.mpr (card_le_univ B)).trans hn') (by positivity) hp (exp_pos _).le ?_).trans
      (summable_error hr.1)
  intro x hx y hy hxy
  obtain ⟨Z,hd,hz,hgood⟩ := hB.reserve hn hr.1 hx hy hxy
  exact growth_pair hk hr (sqrt_pos.mpr hn0) rfl hp hsmall hxy hd
    (by rw [sq_sqrt hn0.le];exact hz) (fun z h => (hgood z h).2)

theorem initial_core {b ε : ℝ} (hb : A.profile.critical < b)
    (hr : 16 ≤ r) (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V], Fintype.card V = n-A.k →
      avg (coords V A) (b/√n) (fun S => flag (¬ Core A n r S)) ≤ ε := by
  have hr' : 0 < r := by linarith
  have hb' := A.profile.critical_pos.trans hb
  have hd : 0 < ε/r^2 := by positivity
  have hd' : ε/r^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  filter_upwards [many_common A hb ⌈r^2/8⌉₊ hd hd',eventually_small b one_pos,
    eventually_ge_atTop (16*A.k), eventually_gt_atTop (0:ℕ)] with n h h1 hn hn0 V _ hV
  have hn' : 0 < (n:ℝ) := by positivity
  have hcard : ((univ : Finset V).card:ℝ) = (n:ℝ) - A.k := by
    rw [card_univ,hV,Nat.cast_sub (by omega)]
  have hB : (3/4+3/r)*(n:ℝ) ≤ ((univ : Finset V).card:ℝ) := by
    rw [hcard]
    have h₁ : 3/r ≤ 3/16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
    have h₂ : 16*(A.k:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  refine (core_bound id hr' hn' hB (by rw [hcard];simp) (by positivity) h1 hd.le ?_).trans
    (by rw [mul_div_cancel₀ _ (by positivity)])
  intro x _ y _ hxy
  refine le_trans (avg_mono (by positivity) h1 ?_) (h V hV _ (card_pair hxy))
  intro S
  by_cases hx : ((common A S {x,y}).card:ℝ) < r^2/8
  · have hlt := hx.trans_le (Nat.le_ceil _)
    have hn : (common A S {x,y}).card < ⌈r^2/8⌉₊ := by exact_mod_cast hlt
    rw [flag_true hn]
    exact flag_le _
  · exact (flag_false hx).le.trans (flag_nn _)

end Triadic
