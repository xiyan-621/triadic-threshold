import Triadic.Guard

/-! # A simultaneous signed pattern estimate with an adjustable tail exponent -/
noncomputable section
open Finset Real
open scoped Classical
namespace Triadic.Corners
variable {V J U D Ω : Type} [Fintype V] [Fintype J] [Nonempty J] [Fintype Ω]
  {B D₀ : Finset D} {A : Finset U} {w : D → U}
  {f : Ω → U → V} {G : Ω → D → Edge V}
  {l L t : ℝ}

def margin (t : ℝ) (k a d : ℕ) (x : ℝ) : Prop :=
  (|x| *t^d)^(2^k) ≤ t*(t^(2*a))^(2^k)

def price (L t : ℝ) (a b j k r : ℕ) : ℝ :=
  let m := 2^(k+(r+1))
  labCost (m*a)*(2*(j:ℝ))^(m*b)*L^(m*b)/t^(2^(r+1))

theorem margin_of_power {x z : ℝ} {k r a d : ℕ} (ht : 1 ≤ t)
    (hz : |x|^(2^(k+(r+1))) ≤ z)
    (h : (t^((2^(k+(r+1)))*d)/(t^(2^(r+1))*t^(2*((2^(k+(r+1)))*a)))) * z < 1) :
    margin t k a d x := by
  have ht0 := one_pos.trans_le ht
  have he : |x|^(2^(k+(r+1)))*t^(2^(k+(r+1))*d) ≤
      t^(2^(r+1))*t^(2*(2^(k+(r+1))*a)) := by
    rw [div_mul_eq_mul_div,div_lt_one (by positivity)] at h
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans h.le
  unfold margin
  by_contra! hh
  have hb := pow_lt_pow_left₀ hh (show 0 ≤ t*(t^(2*a))^(2^k) by positivity)
    (by positivity : (2:ℕ)^(r+1) ≠ 0)
  apply (not_lt_of_ge he)
  simp only [mul_pow,← pow_mul] at hb
  rw [pow_add (2:ℕ) k]
  convert hb using 1 <;> ring

theorem price_bound (j : D → J) (τ : J → ℕ) (h : Pattern A B D₀ f G w)
    (ht : 1 ≤ t) (hn : (Fintype.card V:ℝ) ≤ t^4) (hl : 0 < l) (hl' : l ≤ 1)
    (hL : 1 ≤ L) (hlL : l*t^2 ≤ L) (k r : ℕ) :
    Certified l (price L t A.card B.card (Fintype.card J) k r)
      (fun X => margin t k A.card D₀.card (poly B G j (table τ X))) := by
  let m := 2^(k+(r+1))
  let c := t^(m*D₀.card)/(t^(2^(r+1))*t^(2*(m*A.card)))
  have ht0 := one_pos.trans_le ht
  have he : Even m := even_two.pow_of_ne_zero (by omega)
  have hP := (monitor_valid hl B G j τ he).scale (by unfold c; positivity : 0 ≤ c)
  refine ⟨_,hP,?_,fun X hx hh => margin_of_power ht (test_trigger (k := k+r) hl j τ h.simple hx) hh⟩
  have hb := poly_moment j h.record (h.matched m) ht hn hl hl' hL hlL
  have hw : table τ (0 : Tape V) = 0 := rfl
  change c * monitor l B G j τ m 0 ≤ _
  rw [monitor,hw]
  unfold price
  dsimp only
  unfold bound at hb
  unfold c
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ t^(2^(r+1)))]

end Triadic.Corners
