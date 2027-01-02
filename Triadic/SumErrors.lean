import Triadic.VariableDamping

/-! # Summation with a moving error budget -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε f : ℕ → ℝ} {a : ℝ}

theorem Readable.gauge (hs : l.Readable J) (hj : l.Below j J) (hk : l.Below k J) :
    l.Precision (fun i => s.gauge k i (j i)) := by
  refine ⟨Eventually.of_forall fun _ => s.gauge_end _ _ _,?_⟩
  have h₁ := ((hs.x_bound hk).sub (Rate.const two.root)).abs
  have h₂ := ((hs.x_bound hj).sub (Rate.const two.root)).abs
  exact ((l.focused.top.add h₁).add h₂)

theorem Readable.timed (hs : l.Readable J) (hj : l.Below j J) (hk : l.Below k J) :
    l.Timed J (fun i => s.gauge k i (j i)) j ∧ l.Timed J (fun i => s.gauge k i (j i)) k := by
  have hp := hs.gauge hj hk
  constructor
  · refine ⟨hj,hp,Rate.of_const 1 ?_⟩
    filter_upwards with i
    rw [abs_div,abs_of_pos (s.gauge_pos _ _ _)]
    apply div_le_one_of_le₀ _ (s.gauge_pos _ _ _).le
    rw [Tower.gauge]
    exact le_add_of_nonneg_left (add_nonneg (one_div_pos.mpr (s.zoom_pos _)).le (abs_nonneg _))
  refine ⟨hk,hp,Rate.of_const 1 ?_⟩
  filter_upwards with i
  rw [abs_div,abs_of_pos (s.gauge_pos _ _ _)]
  apply div_le_one_of_le₀ _ (s.gauge_pos _ _ _).le
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (one_div_pos.mpr (s.zoom_pos _)).le)
    (abs_nonneg _)

theorem Timed.compare (hj : l.Timed J ε j) (hk : l.Timed J ε k) :
    l.H 0 (fun i => s.gauge k i (j i) / ε i) := by
  have h₀ := hj.near.prec.divide l.one_div_zoom
  apply ((h₀.add hk.near.error.abs).add hj.near.error.abs).of_eq
  filter_upwards [hj.near.prec.pos] with i hi
  rw [Tower.gauge,add_div,add_div,abs_div,abs_div,abs_of_pos hi]

theorem Timed.convert (hj : l.Timed J ε j) (hk : l.Timed J ε k)
    (h : l.Near (fun i => s.gauge k i (j i)) f a) : l.Near ε f a := by
  refine ⟨hj.near.prec,(h.error.mulR (hj.compare hk)).of_eq ?_⟩
  filter_upwards with i
  rw [← mul_div_assoc,div_mul_cancel₀ _ (s.gauge_pos _ _ _).ne']

theorem Regular.sum_errors (h : l.Regular J) (A : SetOf) (G : ℕ → ℕ → ℝ)
    (h₀ : ∀ i, G i 0 = 0) (L : ℝ)
    (hs : ∀ {r : ℕ → ℝ} {m : ℕ → ℕ},
      l.Timed J r (fun i => m i+1) → l.Timed J r k →
      l.Near r (fun i => G i (m i+1) - s.a A i (m i) * G i (m i)) (L/2))
    (hj : l.Timed J ε j) (hk : l.Timed J ε k) : l.Near ε (fun i => G i (j i)) L := by
  let F := fun i m => (G i m - L) / s.gauge k i m
  have h₁ : l.Recurs false 0 J F (s.dampWeight A k) := by
    intro m hm
    obtain ⟨hm',hk'⟩ := h.read.timed hm hk.le
    have ha := ((hm'.prev h).coefficient A).scale L
    have hh := (hs hm' hk').add ha
    apply hh.error.of_eq
    filter_upwards with i
    dsimp only [F,Tower.dampWeight]
    have hg := s.gauge_pos k i (m i)
    have hg' := s.gauge_pos k i (m i+1)
    field_simp
    ring
  have h₂ : l.H 0 (fun i => F i 0) := by
    have hx := (h.read.timed Below.zero hk.le).1
    apply (hx.start (Eventually.of_forall fun _ => rfl) L).error.of_eq
    exact Eventually.of_forall fun i => by dsimp only [F];rw [h₀ i]
  exact hj.convert hk ⟨h.read.gauge hj.le hk.le,damped h₁ (h.weighted A k) h₂ h.short hj.le⟩

end Cut
end Triadic.Fine
