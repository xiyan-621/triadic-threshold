import Triadic.HeatRider
import Triadic.WindowCriterion

/-! # From excess mass at one fixed coordinate to a tested sequence of histories -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine
open Names

def variance : ℝ := two.root/2
theorem variance_pos : 0 < variance := half_pos two.root_pos

/-- Positive sign for completion and negative sign for a sparse stall. -/
def orientSign (upper : Bool) (x : ℝ) := if upper then -x else x

theorem orient_abs (upper : Bool) (x : ℝ) : |orientSign upper x| = |x| := by
  cases upper <;> simp [orientSign]

theorem orient_sq (upper : Bool) (x : ℝ) : (orientSign upper x)^2 = x^2 := by
  cases upper <;> simp [orientSign]

def offset (side : Bool) (y : ℝ) := orientSign side (y * two.F two.root / 2)
def jump (side : Bool) (t : ℝ) := orientSign side (1/t^3)

def Attached {side : Bool} {μ K α y : ℝ} {k : ℕ}
    (w : Normal.Barrier variance (offset side y)) (d : Scenario side μ K α k) :=
  d.shift = y ∧ d.b.extra =
    w.ticket (Vert d.n) (lowerEnd (unit d.n)) (jump side (unit d.n))

theorem price_scenarios {side : Bool} {μ K q y : ℝ} (hK : 10 < K)
    (w : Normal.Barrier variance (offset side y)) (hq : w.cost < q)
    (hf : ∃ᶠ n : ℕ in atTop, q ≤ Events side K (unit n) (param μ y (unit n)) n) :
    ∃ s : Tower, s.μ = μ ∧ ∃ h : s.side = side,
      ∀ i, Attached (h.symm ▸ w : Normal.Barrier variance (offset s.side y)) (s.data i) := by
  let α := q-w.cost
  have hα : 0 < α := sub_pos.mpr hq
  have hr : 0 < reserve K := by
    have : 0 < K := by linarith
    unfold reserve;positivity
  have aux (k : ℕ) : Nonempty {d : Scenario side μ K α k // Attached w d} := by
    obtain ⟨n,h₀,hp,hc,hl,h₃,h₄,hw,hend⟩ := (hf.and_eventually
      ((param_safe μ y).and ((unit_grows.eventually (select_rider hα hr k)).and
        (((tendsto_log_atTop.comp unit_grows).eventually (eventually_ge_atTop 100)).and
          ((unit_grows.eventually (log_power_tol (by norm_num : (0:ℝ) ≤ 1) 1 k)).and
            ((((tol_grows k).comp unit_grows).eventually (eventually_ge_atTop (k:ℝ))).and
              ((unit_grows.eventually (eventually_ge_atTop |y|)).and
                (unit_grows.eventually end_eventually)))))))).exists
    let p := param μ y (unit n)
    let Q := w.ticket (Vert n) (lowerEnd (unit n)) (jump side (unit n))
    have hgoal : α + Q.price r4 p ∅ (coords (Vert n) r4) ≤ Events side K (unit n) p n := by
      refine le_trans ?_ h₀
      have ht : Q.price r4 p ∅ (coords (Vert n) r4) ≤ w.cost :=
        w.ticket_start _ variance_pos hend.2.2.1.le _ _ _
      unfold α
      linarith only [ht]
    obtain ⟨b,hb,he,⟨a⟩⟩ := hc (Vert n) (unit_card n) p hp.1.le hp.2.1 _ Q hgoal
    rw [pow_one,one_mul] at h₃
    exact ⟨⟨⟨n,b,y,hw,a,hb,hl,h₃,h₄⟩,rfl,he⟩⟩
  let data := fun i => Classical.choice (aux i)
  exact ⟨⟨side,μ,α,K,hα,hK,fun i => (data i).val⟩,rfl,rfl,fun i => (data i).property⟩

end Triadic.Fine
