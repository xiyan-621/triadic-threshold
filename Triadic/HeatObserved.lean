import Triadic.HeatScenarios
import Triadic.EveryStep

/-! # The test is still running at the critical round

All query counts, including those of already occupied spines, are
controlled by the *previous* round. The success clock is the edge count.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine
open Names

namespace Tower
variable (s : Tower) {i j : ℕ}

theorem active_next (hc : s.c i ≤ 1) (ht : s.cap i * s.p i ≤ 1)
    (hp : s.smallPairs i j) :
    Normal.Barrier.Active r4 (s.p i) (lowerEnd (s.t i)) ((s.data i).run.d (j+1)).I := by
  intro e
  refine le_trans (odds_mono (s.p_nonneg i) (s.p_lt i)
    (card_le_card (((s.data i).run.step j).2.1.sub e))) ?_
  let m := (offered r4 (s.G i j) e).card
  have he : 2*(m:ℝ) ≤ s.cap i := s.offer_small hp e
  have hm : (m:ℝ)*s.p i ≤ 1/2 :=
    by linarith only [ht,mul_le_mul_of_nonneg_right he (s.p_nonneg i)]
  have hh := odds_upper (s.p_nonneg i) (s.p_lt i) hm
  change odds (s.p i) m ≤ lowerEnd (s.t i)
  rw [lowerEnd,le_div_iff₀ (pow_pos (s.positive i) _)]
  have h₁ : ((2*(m:ℝ))*s.p i)*s.t i^2 = 2*(m:ℝ)*s.c i := by rw [c];ring
  change _ ≤ s.cap i
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg (s.t i))).trans
    (h₁.le.trans ((mul_le_of_le_one_right (by positivity) hc).trans he))

def noiseScale (i j : ℕ) := (s.data i).run.total j / s.t i ^ 3

theorem marked_step {y : ℝ} (w : Normal.Barrier variance (offset s.side y))
    (hw : Attached w (s.data i)) (hs : s.safe i (j+1)) (hc : s.c i ≤ 1)
    (ht : s.cap i*s.p i ≤ 1) (hp : s.smallPairs i j)
    (hsm : w.Small (s.p i) (lowerEnd (s.t i)) (jump s.side (s.t i)))
    (hx : |s.x i (j+1) - two.root| ≤ 2*w.d) :
    orientSign s.side (s.noiseScale i (j+1)) + offset s.side y < -w.a/2 := by
  have h₀ := ((s.data i).run.controlled hs.2.1).price_lt (s.p_nonneg i) (s.p_lt i) hs.2.2
  rw [hw.2] at h₀
  have hc' : |(s.G i (j+1)).card * (jump s.side (s.t i))^2 - variance| ≤ w.d := by
    rw [jump,orient_sq]
    have he : ((s.G i (j+1)).card:ℝ)*(1/s.t i^3)^2 - variance =
        (s.x i (j+1) - two.root)/2 := by
      rw [x,variance,div_pow,one_pow,← pow_mul];ring
    rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by linarith)
  have hf := w.ticket_bound hsm (s.active_next hc ht hp) h₀ hc'
  change jump s.side (s.t i) * (s.data i).run.total (j+1) + _ < _ at hf
  have he : jump s.side (s.t i) * (s.data i).run.total (j+1) =
      orientSign s.side (s.noiseScale i (j+1)) := by
    unfold jump orientSign noiseScale
    split <;> ring
  rwa [he] at hf

end Tower
namespace Cut
variable {s : Tower} (l : Cut s)

theorem admissible_heat {b : ℝ} (w : Normal.Barrier variance b) :
    ∀ᶠ i in l.L, w.Small (s.p i) (lowerEnd (s.t i)) (jump s.side (s.t i)) := by
  have ht : l.H (-6) (fun i => 1/s.t i^3) := (Rate.const 1).div_t 3
  have h₂ := (ht.power 2)
  filter_upwards [l.ev (s.grows.eventually end_eventually),
    l.p_rate.trim (by decide) (1/2) (by norm_num),l.p_rate.trim (by decide) w.ε w.eps_pos,
    (l.cap_rate.div_t 2).trim (by decide) w.ε w.eps_pos,
    ht.trim (by decide) (w.ε/2) (half_pos w.eps_pos),h₂.trim (by decide) w.ε w.eps_pos,
    h₂.trim (by decide) (w.d/2) (half_pos w.d_pos)] with i he h₁ hp hc hh hs hd
  refine ⟨(abs_le.mp h₁).2,(abs_le.mp hp).2,(abs_le.mp hc).2,?_,?_,?_,?_,he.2.2.2⟩
  · rw [jump,orient_abs];linarith only [hh]
  · rw [jump,orient_sq];exact (abs_le.mp hs).2
  · rw [jump,orient_sq];linarith only [(abs_le.mp hd).2,w.d_pos]
  · rw [← abs_pos,jump,orient_abs]
    exact abs_pos.mpr (one_div_ne_zero (pow_ne_zero _ (s.positive i).ne'))

end Cut
end Triadic.Fine
