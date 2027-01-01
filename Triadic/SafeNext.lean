import Triadic.SafeReads

/-! # Extending the budget by one round -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

theorem crude_offer {y d : ℝ} (hy : 100 ≤ y) (hd : 0 ≤ d) (hu : d ≤ y^2) :
    2*bookCount d ≤ y^8 := by
  have hy' : 100 ≤ y^2 := by nlinarith
  have hy'' : 100 ≤ y^4 := by nlinarith
  have h₁ : d^2 ≤ (y^2)^2 := pow_le_pow_left₀ hd hu 2
  rw [bookCount]
  linarith only [h₁,hu,hy',hy'',mul_le_mul_of_nonneg_right hy' (sq_nonneg y),
    mul_le_mul_of_nonneg_right hy'' (by positivity : 0 ≤ y^4)]

theorem budget_fits {x K c : ℝ} (hk : 10 < K) (hx : 0 ≤ x) (hu : x ≤ 2*K)
    (hc : c ≤ 34/100) : c * two.F x + 2 ≤ 2*reserve K := by
  have hk' : 1 ≤ K+1 := by linarith
  have he (m : ℕ) (h : m ≤ 6) : x^m ≤ 2^m*(K+1)^6 :=
    calc
      x^m ≤ (2*(K+1))^m := pow_le_pow_left₀ hx (by linarith) _
      _ = _ := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk' h) (by positivity)
  have h := mul_le_mul_of_nonneg_right hc (two.F_pos hx).le
  rw [two_F] at h ⊢
  unfold reserve
  linarith only [h,he 2 (by decide),he 4 (by decide),one_le_pow₀ (n := 6) hk']

theorem as_duo {V : Type} {e : Edge V} (he : e.card = 2) :
    ∃ x y, x ≠ y ∧ e = duo x y := card_eq_two.mp he

namespace Tower
variable (s : Tower) {i j : ℕ}

theorem offer_small (h : s.smallPairs i j) (e : Edge (s.V i)) :
    2*((offered r4 (s.G i j) e).card:ℝ) ≤ s.cap i := by
  by_cases he : e.card = 2
  · obtain ⟨x,y,hxy,rfl⟩ := as_duo he
    change 2*(s.offeredN i j x y:ℝ) ≤ _
    rw [s.offer_formula hxy]
    exact crude_offer (s.hundred i) (s.common_nn i j x y) (h x y hxy)
  rw [offered_none _ _ he,card_empty,Nat.cast_zero,mul_zero]
  exact (s.cap_pos i).le

theorem inside_extend (h : s.inside i j) (hc : s.c i ≤ 1)
    (ht : s.cap i * s.p i ≤ 1) (hp : s.smallPairs i j) : s.inside i (j+1) := by
  apply (s.data i).run.inside_step h
  intro e
  let m := (offered r4 (s.G i j) e).card
  have he : 2*(m:ℝ) ≤ s.cap i := s.offer_small hp e
  have hm : (m:ℝ)*s.p i ≤ 1/2 :=
    by linarith only [ht,mul_le_mul_of_nonneg_right he (s.p_nonneg i)]
  have hh := odds_upper (s.p_nonneg i) (s.p_lt i) hm
  change odds (s.p i) m ≤ _
  apply le_of_mul_le_mul_left _ (pow_pos (s.positive i) 2)
  rw [s.lower_cap]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg (s.t i))).trans ?_
  rw [show s.t i^2*(2*(m:ℝ)*s.p i) = 2*(m:ℝ)*s.c i by rw [c];ring]
  exact (mul_le_of_le_one_right (by positivity) hc).trans he

end Tower

namespace Cut
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ}

theorem inside_next (hs : l.Readable J) (h : ∀ᶠ i in l.L, s.smallPairs i (J i)) :
    ∀ᶠ i in l.L, s.inside i (J i+1) := by
  have ht := (l.cap_rate.mulL l.p_rate.soft).trim (by decide) 1 one_pos
  filter_upwards [hs,h,l.ev s.c_range,ht] with i hi hh hc ht
  exact s.inside_extend hi.2.1 (by linarith only [hc.2]) (abs_le.mp ht).2 hh

theorem read_next (hs : l.Readable J) (he : ∀ᶠ i in l.L, s.early i (J i))
    (hi : ∀ᶠ i in l.L, s.inside i (J i+1)) (hc : l.Counts J ∅ 2 true (-4)) :
    l.Readable (fun i => J i+1) := by
  have hr := (hs.mean_raw Below.refl hc le_rfl).trim (by decide) 1 one_pos
  have hz := (total_coarse (j := fun i => J i+1) hi).trim (by decide) 1 one_pos
  filter_upwards [he,hi,hr,hz,l.ev s.c_range] with i h₁ h₂ h₃ h₄ h₅
  refine ⟨h₁.1,h₂,s.within ?_⟩
  have hw := budget_fits s.big (s.x_nn _ _) h₁.2 h₅.2
  have ho := div_nonneg (s.occupied_nn J i) (sq_nonneg (s.t i))
  rw [response_identity s J]
  linarith only [ho,hw,(abs_le.mp h₃).2,(abs_le.mp h₄).2]

theorem bias_next (hs : l.Readable J) (hs' : l.Readable (fun i => J i+1))
    (hc : l.Counts J ∅ 2 true (-4)) : l.O (-4) (fun i => s.bias i (J i)) := by
  have hh := hs.mean_raw Below.refl hc le_rfl
  have ho := (hs'.occupied (j := J) Below.refl).div_t 2
  apply ((hh.neg.sub (hs'.scalar.soft.up (by decide))).add ho).of_eq
  exact Eventually.of_forall fun i => by rw [Tower.bias,response_identity s J];ring

end Cut
end Triadic.Fine
