import Triadic.CriticalClock

/-! # No excess probability above the Gaussian price -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine
open Names

theorem sign_conflict {a D t U y : ℝ} {side : Bool} (ht : 0 < t)
    (hs : deviation side D ≤ 0)
    (he : |D*t^3 - (2*U + y*two.F two.root)| ≤ a)
    (hw : orientSign side U + offset side y < -a/2) : False := by
  have h₁ := (abs_le.mp he).1
  have h₂ := (abs_le.mp he).2
  have hd := mul_nonpos_of_nonpos_of_nonneg hs (pow_nonneg ht.le 3)
  cases side <;> simp only [orientSign,offset,deviation,Bool.false_eq_true,if_false,if_true] at hd hw <;>
    linarith only [hd,hw,h₁,h₂]

theorem heat_contradiction {y : ℝ} (s : Tower) (hμ : s.μ = correction)
    (w : Normal.Barrier variance (offset s.side y)) (hw : ∀ i, Attached w (s.data i)) : False := by
  let l : Cut s := ⟨Ultrafilter.of atTop,Ultrafilter.of_le _⟩
  obtain ⟨j,h,he,hh⟩ := l.hitting
  have hy : ∀ i, (s.data i).shift = y := fun i => (hw i).1
  have hj := Cut.clock_precision hμ hy h hh
  have hf := (Cut.critical_expansion hμ hy h hj).trim (by decide) _ w.a_pos
  have hx := ((hj.next h Cut.Below.refl).near.diff l.one_div_zoom).trim (by decide)
    (2*w.d) (mul_pos (by norm_num) w.d_pos)
  have ht := (l.cap_rate.mulL l.p_rate.soft).trim (by decide) 1 one_pos
  obtain ⟨i,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := (l.every.and (he.and (hh.and
    ((l.ev s.c_range).and (ht.and ((l.admissible_heat w).and (hx.and hf))))))).exists
  obtain ⟨hs,hs'⟩ := h₀ _ h₁
  have hm := s.marked_step w (hw i) hs'.1.1 (by linarith only [h₃.2])
    (abs_le.mp h₄).2 hs.2 h₅ h₆
  exact sign_conflict (s.positive i) (s.hit_sign h₂) h₇ hm

theorem heat_limit_upper {K q : ℝ} (side : Bool) (y : ℝ) (hK : 10 < K)
    (hq : Normal.cdf (offset side y / √variance) < q) :
    ∀ᶠ n : ℕ in atTop, Events side K (unit n) (param correction y (unit n)) n < q := by
  obtain ⟨w,hw⟩ := Normal.choose_barrier variance_pos hq
  by_contra hn
  have hf : ∃ᶠ n : ℕ in atTop, q ≤ Events side K (unit n) (param correction y (unit n)) n := by
    intro h
    exact hn (h.mono fun _ hh => lt_of_not_ge hh)
  obtain ⟨s,hμ,hs,ha⟩ := price_scenarios hK w hw hf
  exact heat_contradiction s hμ _ ha

end Triadic.Fine
