import Triadic.EdgeScale

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine
variable {u μ j K : ℝ} {n : ℕ}

/-- The lower-side contradiction needs a path which propagates.
The upper-side contradiction needs a sparse failed terminal graph. -/
def objective {V : Type} [Fintype V] (upper : Bool) (K t : ℝ) (G : Graph V) : Prop :=
  if upper then (G.card:ℝ) ≤ K*t^6 else G = allPairs V

def deviation (upper : Bool) (x : ℝ) := if upper then x else -x

def Events (upper : Bool) (K t p : ℝ) (n : ℕ) :=
  avg (coords (Vert n) r4) p (fun T => flag (objective upper K t (graph r4 T)))

theorem lower_event (K t p : ℝ) (n : ℕ) :
    Events false K t p n = chanceAt p n := by
  unfold chanceAt
  rw [probability_avg]
  simp only [Events,objective,Bool.false_eq_true,if_false,graph_iff,success]
  rfl

theorem sparse_event :
    ∃ K : ℝ, 10 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      16*(1/64) ≤ p*√((n+3:ℕ):ℝ) →
      1-chanceAt p n-gapError (1/64) √((n+3:ℕ):ℝ) ≤ Events true K (unit n) p n := by
  obtain ⟨D,hD,hd⟩ := sparse_or_complete r4 (by decide) (by norm_num : (0:ℝ) < 1/64)
  refine ⟨8*D+11,by linarith,?_⟩
  filter_upwards [(tendsto_add_atTop_nat 3).eventually hd] with n hn
  intro p hp hp' ht
  have hc : D*(√((n+3:ℕ):ℝ))^3 ≤ (8*D+11)*(unit n)^6 := by
    have hw := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sqrt_nonneg _) (unit_total n).2 3) hD.le
    linarith only [hw,pow_nonneg (unit_pos n).le 6]
  have hs : avg (coords (Vert n) r4) p (fun T => flag (graph r4 T ≠ allPairs (Vert n) ∧
      D * √((n+3:ℕ):ℝ) ^ 3 < ((graph r4 T).card:ℝ))) ≤ gapError (1/64) √((n+3:ℕ):ℝ) :=
    hn p hp hp' ht
  unfold chanceAt
  rw [probability_avg]
  refine (sub_le_sub_left hs _).trans ?_
  let F := coords (Vert n) r4
  rw [← avg_const F p 1,← avg_sub,← avg_sub]
  apply avg_mono hp hp'
  intro T
  unfold success objective
  simp only [if_true]
  by_cases h : Propagates (V := Vert n) r4 ↑T
  · rw [flag_true h,sub_self]
    exact (sub_nonpos.mpr (flag_nn _)).trans (flag_nn _)
  rw [flag_false h,sub_zero]
  by_cases he : ((graph r4 T).card:ℝ) ≤ (8*D+11)*unit n^6
  · rw [flag_true he]
    exact sub_le_self _ (flag_nn _)
  have heq : graph r4 T ≠ allPairs (Vert n) := mt graph_iff.mp h
  rw [flag_true (And.intro heq (hc.trans_lt (lt_of_not_ge he))),sub_self]
  exact flag_nn _

theorem rate_side (side : Bool) (hu : 0 < u) (hu' : u < 1) (hn : 1 ≤ n)
    (hp : 0 ≤ param μ (deviation side j) (unit n))
    (hp' : param μ (deviation side j) (unit n) < 1)
    (h : j < deviation side (error μ u n)) :
    if side then chanceAt (param μ (deviation side j) (unit n)) n ≤ u
    else u ≤ chanceAt (param μ (deviation side j) (unit n)) n := by
  have ht := unit_pos n
  obtain ⟨hr,he⟩ := rate_quantile hu hu' hn
  cases side
  · simp only [deviation,Bool.false_eq_true,if_false,error] at h ⊢
    refine he.ge.trans (probability_mono (Vert n) r4 hr.1 ?_ hp'.le)
    simp only [param,deviation,if_true,Bool.false_eq_true,if_false]
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [h]
  · simp only [deviation,if_true,error] at h ⊢
    refine (probability_mono (Vert n) r4 hp ?_ hr.2).trans he.le
    simp only [param,deviation,if_true,Bool.false_eq_true,if_false]
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith only [h]

end Triadic.Fine
