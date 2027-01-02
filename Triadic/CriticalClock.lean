import Triadic.HeatObserved
import Triadic.ResponseConstant

/-! # Localization to t^(-3/2) and separation of the scalar fluctuation -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Triadic.Fine
open Names

namespace Cut
variable {s : Tower} {l : Cut s} {j : ℕ → ℕ} {y : ℝ}

theorem hitting_shape {i k : ℕ} (hh : s.hit i k) :
    s.x i (k+1) = s.x i k ∨ s.x i k ≤ two.root ∧ two.root ≤ s.x i (k+1) := by
  unfold Tower.hit at hh
  split at hh <;> first | exact Or.inl hh | exact Or.inr hh

theorem localize {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hd : l.H 0 (fun i => s.drift i (j i) * a i^2))
    (hh : ∀ᶠ i in l.L, s.hit i (j i)) :
    ∃ A : ℝ, ∀ᶠ i in l.L, |s.x i (j i)-two.root| ≤ A / a i := by
  obtain ⟨R,hR,hr⟩ := hd.bound
  refine ⟨√(2*R),?_⟩
  filter_upwards [hr,hh] with i hi he
  rw [abs_mul,abs_of_pos (pow_pos (ha i) 2),zpow_zero,mul_one] at hi
  exact saddle_near (ha i) hR.le (s.x_nn _ _) ((le_div_iff₀ (pow_pos (ha i) 2)).mpr hi)
    (hitting_shape he)

theorem clock_precision (hμ : s.μ = correction) (hy : ∀ i, (s.data i).shift = y)
    (h : l.Regular (fun i => j i+1)) (hh : ∀ᶠ i in l.L, s.hit i (j i)) :
    l.Timed (fun i => j i+1) (fun i => 1 / s.zoom i) j := by
  have hd := hard_drift (j := j) h Below.refl
  have ht : l.H 4 (fun i => s.t i^2) := by
    simpa only [zpow_natCast] using (Rate.zpow_t (l := l) (b := false) (2:ℕ))
  obtain ⟨A,ha⟩ := localize (s.positive) (hd.mul ht) hh
  have he := hard_residual hμ h Below.refl ha
  have hu := (((h.read.F (j := j) Below.refl.prev).scale y).div_t 3)
  have hb : l.H (-6) (fun i => s.drift i (j i)) := by
    apply (he.add hu).of_eq
    filter_upwards with i
    rw [s.residual_eq,hy,sub_add_cancel]
  have ht' : l.H 6 (fun i => s.zoom i^2) := by
    simp only [s.zoom_sq]
    simpa only [zpow_natCast] using (Rate.zpow_t (l := l) (b := false) (3:ℕ))
  obtain ⟨B,hb'⟩ := localize s.zoom_pos (hb.mul ht') hh
  refine ⟨Below.refl.prev,l.focused,Rate.of_const B ?_⟩
  filter_upwards [hb'] with i hi
  have hp := one_div_pos.mpr (s.zoom_pos i)
  rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_one_div]

theorem critical_expansion (hμ : s.μ = correction) (hy : ∀ i, (s.data i).shift = y)
    (h : l.Regular (fun i => j i+1))
    (hj : l.Timed (fun i => j i+1) (fun i => 1 / s.zoom i) j) :
    l.H (-1) (fun i => s.drift i (j i) * s.t i^3 -
      (2*s.noiseScale i (j i+1) + y*two.F two.root)) := by
  have he := clean_residual hμ h Below.refl hj
  have ht : l.H 6 (fun i => s.t i^3) := by
    simpa only [zpow_natCast] using (Rate.zpow_t (l := l) (b := false) (3:ℕ))
  have hf := ((hj.F.diff l.one_div_zoom).scale y).up (by decide : (-3:ℤ) ≤ -1)
  apply ((he.mul ht).add hf).of_eq
  filter_upwards with i
  rw [s.residual_eq,hy,Tower.totalError,Tower.noiseScale]
  have ht₀ := s.positive i
  field_simp
  ring

end Cut
end Triadic.Fine
