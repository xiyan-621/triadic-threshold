import Triadic.Library
import Triadic.PathLaw

/-! # Enforcing observations on a propagation or a non-propagation path -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic
open Names

def massBound (D α : ℝ) := 8*D/α

/-- The test at stage k contains all fixed patterns whose names are less than k.
The number of observations can grow polynomially with the graph size. -/
structure Tested {V : Type} [Fintype V] [Nonempty V]
    (b : Plan V) (D α t : ℝ) (k : ℕ) (goal : Graph V → Prop) : Prop where
  budget : b.M = ⌊D*t^6⌋₊
  error : b.H = massBound D α*t^6
  rent : b.r = pairRent t
  box : b.l = lowerEnd t
  target : b.goal = goal
  pass : ∀ X, InBox b.l X → b.P X < 1 → AllRead t k X

theorem pair_fund_cost {α : ℝ} (hα : 0 < α) :
    ∀ᶠ t : ℝ in atTop, (exp (pairRent t))⁻¹*(t^4)^2 ≤ α/4 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4/α)] with t ht h
  have ht0 := one_pos.trans_le ht
  have he := (div_le_iff₀ hα).mp (h.trans (le_self_pow₀ ht (by decide : (4:ℕ) ≠ 0)))
  rw [rent_eq ht0,← div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg ht0.le 8)]

theorem select_rider {α D : ℝ} (hα : 0 < α) (hd : 0 < D) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (V : Type) [Fintype V] [Nonempty V], (Fintype.card V:ℝ) = t^4 →
    ∀ (p : ℝ), 0 ≤ p → p < 1 → ∀ (goal : Graph V → Prop),
    ∀ Q : Rider V, α + Q.price r4 p ∅ (coords V r4) ≤ avg (coords V r4) p (fun T => flag (goal (graph r4 T))) →
      ∃ b : Plan V, Tested b D α t k goal ∧ b.extra = Q ∧ Nonempty (RoundPath b r4 p) := by
  filter_upwards [all_read_test k (by positivity : 0 < α/4),pair_fund_cost hα,
    end_eventually] with t ht hc he
  intro V inst ne hn p hp hp' goal Q h
  have ht0 := one_pos.trans_le he.1
  obtain ⟨P,hP,hs,ha⟩ := ht V hn
  let b : Plan V := ⟨massBound D α*t^6,pairRent t,⌊D*t^6⌋₊,lowerEnd t,P,goal,
    by unfold massBound; positivity, he.2.2.2,he.2.2.1,hP,Q⟩
  refine ⟨b,⟨rfl,rfl,rfl,rfl,rfl,ha⟩,rfl,⟨Plan.path hp hp' ?_⟩⟩
  have hM : (b.M:ℝ) ≤ D*t^6 := Nat.floor_le (by positivity)
  have heq : b.H*α = 8*D*t^6 := by
    change 8*D/α*t^6*α = _
    field_simp
  have hcost : (exp b.r)⁻¹*(Fintype.card V:ℝ)^2 + b.P 0 ≤ α/2 := by
    rw [hn]
    change (exp (pairRent t))⁻¹*(t^4)^2 + P 0 ≤ _
    linarith only [hc,hs]
  unfold Plan.cheap
  rw [show b.extra = Q from rfl]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h b.positive.le)
  linarith only [mul_le_mul_of_nonneg_left hcost b.positive.le,hM,heq,
    show 0 < D*t^6 by positivity]

theorem select_path {α D : ℝ} (hα : 0 < α) (hd : 0 < D) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (V : Type) [Fintype V] [Nonempty V], (Fintype.card V:ℝ) = t^4 →
    ∀ (p : ℝ), 0 ≤ p → p < 1 → ∀ (goal : Graph V → Prop),
      α ≤ avg (coords V r4) p (fun T => flag (goal (graph r4 T))) →
      ∃ b : Plan V, Tested b D α t k goal ∧ Nonempty (RoundPath b r4 p) := by
  filter_upwards [select_rider hα hd k] with t hc
  intro V inst ne hn p hp hp' goal h
  obtain ⟨b,hb,_,hpath⟩ := hc V hn p hp hp' goal (Rider.empty V)
    (by simpa only [Rider.empty,add_zero] using h)
  exact ⟨b,hb,hpath⟩

end Triadic
