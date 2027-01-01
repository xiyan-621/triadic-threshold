import Triadic.TrialCount

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {x y : Point s}
  {b : Bool} {f : ℕ → ℝ}

theorem Rate.quad (h : l.Rate b 0 f) : l.Rate b 0 (fun i => quadratic (f i)) :=
  (h.mulR (h.add (Rate.const 1))).div 2
theorem Rate.cube (h : l.Rate b 0 f) : l.Rate b 0 (fun i => cubic (f i)) :=
  ((h.mulR (h.add (Rate.const 1))).mulR (h.add (Rate.const 2))).div 6

theorem p_rate (l : Cut s) : l.H (-4) s.p := by
  apply (l.rateC.div_t 2).of_eq
  exact Eventually.of_forall fun i => by
    rw [Tower.c,mul_div_cancel_right₀ _ (pow_ne_zero _ (s.positive i).ne')]

theorem scaled_series {f : ℕ → ℕ} (hf : l.O 0 (fun i => (f i:ℝ))) :
    l.O (-8) (fun i => s.t i^2*odds (s.p i) (f i) - s.c i*f i -
      s.c i ^ 2 * quadratic (f i) / (s.t i)^2) := by
  have hh := (hf.mulL l.p_rate.soft).trim (by decide) (1/2) (by norm_num)
  have hg := ((l.rateC.soft.pow 3).mulR hf.cube).scale 2
  apply (hg.div_t 4).of_le
  filter_upwards [hh] with i hi
  have he := odds_expansion (s.p_nonneg i) (s.p_lt i) (n := f i) (abs_le.mp hi).2
  have ht := s.positive i
  have eq : s.t i ^ 2 * odds (s.p i) (f i) - s.c i * f i -
        s.c i ^ 2 * quadratic (f i) / s.t i ^ 2 =
      s.t i ^ 2 * (odds (s.p i) (f i) - f i*s.p i - quadratic (f i) * s.p i^2) := by
    rw [Tower.c];field_simp;ring
  rw [eq,abs_mul,abs_of_pos (pow_pos ht 2)]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans (le_trans ?_ (le_abs_self _))
  rw [Tower.c]
  exact le_of_eq (by field_simp;ring)

theorem raw_series (hs : l.Readable J) (hj : l.Below j J)
    (hx : ∀ᶠ i in l.L, x i ≠ y i) :
    l.O (-8) (fun i => s.rawOdds i (j i) (x i) (y i) -
      s.c i * bookCount (s.common i (j i) (x i) (y i)) -
      s.c i ^ 2 * quadratic (bookCount (s.common i (j i) (x i) (y i))) / (s.t i)^2) := by
  apply (scaled_series (f := fun i => s.offeredN i (j i) (x i) (y i))
    (hs.offer_rate hj hx)).of_eq
  exact hx.mono fun i hi => by unfold Tower.rawOdds;rw [s.offer_formula hi]

theorem raw_diff (hs : l.Readable J) (hj : l.Below j J)
    (hx : ∀ᶠ i in l.L, x i ≠ y i) :
    l.O (-4) (fun i => s.rawOdds i (j i) (x i) (y i) -
      s.c i * bookCount (s.common i (j i) (x i) (y i))) := by
  have hh := ((l.rateC.soft.pow 2).mulR (hs.common_rate hj hx).book.quad).div_t 2
  exact (((raw_series hs hj hx).up (by decide : (-8:ℤ) ≤ -4)).add hh).of_eq
    (Eventually.of_forall fun _ => by rw [sub_add_cancel])

theorem raw_rate (hs : l.Readable J) (hj : l.Below j J)
    (hx : ∀ᶠ i in l.L, x i ≠ y i) :
    l.O 0 (fun i => s.rawOdds i (j i) (x i) (y i)) := by
  have hh := l.rateC.soft.mulR (hs.common_rate hj hx).book
  exact (((raw_diff hs hj hx).up (by decide : (-4:ℤ) ≤ 0)).add hh).of_eq
    (Eventually.of_forall fun _ => by rw [sub_add_cancel])

end Triadic.Fine.Cut
