import Triadic.BadRate

/-!
# What an unbounded scaled error would force

This reduction chooses a separate graph size for each requested accuracy.
The cost of the signed tests can depend on that accuracy. The scalar
fluctuation and the sparse-graph cutoff have constants independent of it.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine
open Names

def reserve (K : ℝ) := 1000*(K+1)^6

structure Scenario (side : Bool) (μ K α : ℝ) (k : ℕ) where
  n : ℕ
  b : Plan (Vert n)
  shift : ℝ
  within : |shift| ≤ unit n
  run : RoundPath b r4 (param μ shift (unit n))
  cost : Tested b (reserve K) α (unit n) k (objective side K (unit n))
  log : 100 ≤ Real.log (unit n)
  slow : Real.log (unit n) ≤ tol (unit n) k
  large : (k:ℝ) ≤ tol (unit n) k

def BoundedSide (side : Bool) (μ u : ℝ) :=
  ∃ J : ℝ, 0 < J ∧ ∀ᶠ n in atTop, deviation side (error μ u n) ≤ J

theorem abs_deviation (side : Bool) (x : ℝ) : |deviation side x| = |x| := by
  cases side <;> simp [deviation]

theorem scenarios {side : Bool} {μ u : ℝ} (hu : 0 < u) (hu' : u < 1)
    (bad : ¬BoundedSide side μ u) :
    ∃ K α : ℝ, 10 < K ∧ 0 < α ∧ Nonempty (∀ k, {d : Scenario side μ K α k // d.shift = deviation side k}) := by
  obtain ⟨K,hK,hs⟩ := sparse_event
  let α := min u ((1-u)/2)
  have hα : 0 < α := lt_min hu (by linarith)
  have hr : 0 < reserve K := by
    have : 0 < K := by linarith
    unfold reserve;positivity
  have hg := (tendsto_add_atTop_nat 3).eventually
    (small_gapError (by norm_num : (0:ℝ) < 1/64) (by linarith : 0 < (1-u)/2))
  suffices aux : ∀ k, Nonempty {d : Scenario side μ K α k // d.shift = deviation side k} from
    ⟨K,α,hK,hα,⟨fun k => Classical.choice (aux k)⟩⟩
  intro k
  have hf : ∃ᶠ n : ℕ in atTop, (k:ℝ) < deviation side (error μ u n) := by
    by_contra hn
    have hh := not_frequently.mp hn
    exact bad ⟨k+1,by positivity,hh.mono fun _ h => by linarith⟩
  have hgood : ∀ᶠ n : ℕ in atTop, (k:ℝ) < deviation side (error μ u n) →
      Nonempty {d : Scenario side μ K α k // d.shift = deviation side k} := by
    filter_upwards [hs,hg,param_safe μ (deviation side k),
      unit_grows.eventually (select_path hα hr k),
      (tendsto_log_atTop.comp unit_grows).eventually (eventually_ge_atTop 100),
      unit_grows.eventually (log_power_tol (by norm_num : (0:ℝ) ≤ 1) 1 k),
      ((tol_grows k).comp unit_grows).eventually (eventually_ge_atTop (k:ℝ)),
      eventually_ge_atTop (1:ℕ)] with n h₁ h₂ hp hc hl h₃ h₄ hn
    intro he
    let p := param μ (deviation side k) (unit n)
    have hside := rate_side (μ := μ) (j := (k:ℝ)) side hu hu' hn hp.1.le hp.2.1 he
    have hgoal : α ≤ Events side K (unit n) p n := by
      cases side
      · rw [lower_event]
        exact (min_le_left _ _).trans hside
      · refine (min_le_right _ _).trans (le_trans ?_ (h₁ p hp.1.le hp.2.1.le hp.2.2))
        change chanceAt p n ≤ u at hside
        linarith only [h₂,hside]
    obtain ⟨b,hb,⟨a⟩⟩ := hc (Vert n) (unit_card n) p hp.1.le hp.2.1 _ hgoal
    rw [pow_one,one_mul] at h₃
    have hw : |deviation side k| ≤ unit n := by
      rw [abs_deviation,abs_of_nonneg (Nat.cast_nonneg _)]
      exact h₄.trans (tol_le (unit_one n) k)
    exact ⟨⟨⟨n,b,deviation side k,hw,a,hb,hl,h₃,h₄⟩,rfl⟩⟩
  obtain ⟨n,h₁,h₂⟩ := (hf.and_eventually hgood).exists
  exact h₂ h₁

end Triadic.Fine
