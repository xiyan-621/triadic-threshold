import Triadic.LocalPolynomial

noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine.Cut
open Names
variable {s : Tower} {l : Cut s} {J j : ℕ → ℕ} {A R : SetOf}

theorem Rate.any {f : ℕ → ℝ} {b : Bool} {d : ℤ} (h : l.H d f) : l.Rate b d f := by
  cases b
  · exact h
  exact h.soft

theorem Readable.coeff_rate (hs : l.Readable J) (hj : l.Below j J) (g : SetOf) :
    l.H 0 (fun i => coeff g (s.x i (j i))) := by
  by_cases he : g.card = 1
  · simpa [coeff,he] using hs.x_bound hj
  simp only [coeff,he,if_false]
  exact Rate.const _

theorem Readable.lin_rate (hs : l.Readable J) (hj : l.Below j J) :
    l.H 0 (fun i => s.lin i (j i)) :=
  l.rateC.mulR ((Rate.const 2).add ((hs.x_bound hj).pow 2))

theorem dilute_close (l : Cut s) (A : SetOf) :
    l.H (-8) (fun i => s.dilute A i - 1) := by
  apply ((Rate.const A.card).divideN.neg).of_eq
  exact Eventually.of_forall fun i => by dsimp only [Tower.dilute];ring

theorem dilute_range (l : Cut s) (A : SetOf) :
    ∀ᶠ i in l.L, 0 ≤ s.dilute A i ∧ s.dilute A i ≤ 1 := by
  filter_upwards [(l.dilute_close A).trim (by decide) 1 one_pos] with i hi
  refine ⟨by linarith only [(abs_le.mp hi).1],?_⟩
  unfold Tower.dilute
  exact sub_le_self _ (by positivity)

theorem dilute_rate (l : Cut s) (A : SetOf) : l.H 0 (s.dilute A) :=
  Rate.of_const 1 ((l.dilute_range A).mono fun _ hi => by rw [abs_of_nonneg hi.1];exact hi.2)

theorem damper {c x a : ℝ} (hc : 1/3 ≤ c ∧ c ≤ 34/100)
    (hx : 0 ≤ x) (h : x ≤ 64/100) (ha : 0 ≤ a ∧ a ≤ 1) :
    |c*(2+x^2)*x*a| ≤ 2/3 := by
  have hc' : 0 ≤ c := by linarith only [hc.1]
  have ha' := ha.1
  rw [abs_of_nonneg (by positivity)]
  calc
    c*(2+x^2)*x*a ≤ (34:ℝ)/100*(2+(64/100)^2)*(64/100)*1 := by gcongr <;> first | exact hc.2 | exact ha.2
    _ ≤ 2/3 := by norm_num

theorem Readable.damped (hs : l.Readable J) (A : SetOf) : l.Damped J (s.a A) := by
  intro j hj
  refine ⟨((hs.lin_rate hj.prev).mulR (hs.x_bound hj.prev)).mulR (l.dilute_rate A),?_⟩
  filter_upwards [l.ev s.c_range,l.dilute_range A] with i hi hd
  exact fun h => damper hi (s.x_nn _ _) h hd

theorem Damped.gate {a : ℕ → ℕ → ℝ} (ha : l.Damped J a) (p : Prop) :
    l.Damped J (fun i k => if p then 0 else a i k) := by
  by_cases h : p
  · simp only [h,if_true]
    exact fun _ _ => ⟨Rate.const 0,Eventually.of_forall fun _ _ => by norm_num⟩
  simpa only [if_neg h] using ha

end Triadic.Fine.Cut
