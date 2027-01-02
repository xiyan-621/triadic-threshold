import Triadic.Occupation

/-! # The common deterministic shift in the two-page process -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

def responseConstant : ℝ :=
  5*two.critical*two.root*(1+two.root^2) -
    two.critical^2 * (bookMoment two.root - two.F two.root)/2

def correction : ℝ := responseConstant / two.F two.root

theorem correction_eq : correction * two.F two.root = responseConstant :=
  div_mul_cancel₀ _ (two.F_pos two.root_pos.le).ne'

namespace Cut
variable {s : Tower} {l : Cut s} {J j k : ℕ → ℕ} {ε : ℕ → ℝ} {A : SetOf} {B D : Edges}
  {m : Ink s} {e f : Edge ℕ} {u v a b : ℕ} {ρ : Pins s} {K L M N : Kernel s}

theorem deterministic_part (h : l.Regular J) (hj : l.Timed J ε j)
    (hk : l.Below (fun i => j i+1) J) :
    l.Near ε (fun i => s.t i^2 * (s.x i (j i+1) - s.totalError i (j i+1) - s.c i * two.F (s.x i (j i))))
      responseConstant := by
  have hh := (mean_reply h hj).sub (mean_occupied h hj hk)
  apply (hh.change (b := responseConstant) (by unfold responseConstant;ring)).of_eq
  filter_upwards with i
  rw [response_identity s j]
  have ht := s.positive i
  field_simp
  ring

theorem second_order (h : l.Regular J) (hj : l.Timed J ε j)
    (hk : l.Below (fun i => j i+1) J) (hl : ∀ᶠ i in l.L, 1 / s.t i ≤ ε i) :
    l.Near ε (fun i => s.t i^2 * (s.x i (j i+1) - s.c i * two.F (s.x i (j i))))
      responseConstant := by
  have he : l.Near ε (fun i => s.t i^2 * s.totalError i (j i+1)) 0 := by
    refine ⟨hj.near.prec,?_⟩
    have ht : l.H 2 s.t := (Rate.zpow_t 1).of_eq (Eventually.of_forall fun _ => by simp)
    apply ((times_t_sq (h.read.past hk).scalar).mul ht).of_le
    filter_upwards [hl,hj.near.prec.pos] with i hi hp
    rw [sub_zero,abs_div,abs_of_pos hp,abs_mul _ (s.t i),abs_of_pos (s.positive i),
      div_le_iff₀ hp,mul_assoc]
    exact le_mul_of_one_le_right (abs_nonneg _) (by
      rw [mul_comm];exact (div_le_iff₀ (s.positive i)).mp hi)
  apply ((he.add (deterministic_part h hj hk)).change (zero_add _)).of_eq
  filter_upwards with i
  ring

theorem clean_residual (hμ : s.μ = correction) (h : l.Regular J)
    (hk : l.Below (fun i => j i+1) J) (hj : l.Timed J (fun i => 1/s.zoom i) j) :
    l.H (-7) (fun i => s.residual i (j i) - s.totalError i (j i+1)) := by
  have he := ((deterministic_part h hj hk).sub ((hj.F.scale s.μ).change
    (by rw [hμ,correction_eq]))).diff l.one_div_zoom
  apply drop_t_sq (d := -3)
  apply he.of_eq
  filter_upwards with i
  rw [Tower.residual,sub_self,sub_zero]
  have ht := s.positive i
  field_simp
  ring

theorem hard_drift (h : l.Regular J) (hk : l.Below (fun i => j i+1) J) :
    l.H (-4) (fun i => s.drift i (j i)) := by
  have hj : l.Timed J (fun _ => 1) j :=
    ⟨hk.prev,l.standard,by
      simp only [div_one]
      exact (h.read.x_bound hk.prev).sub (Rate.const _)⟩
  have hh := drop_t_sq (second_order h hj hk (Eventually.of_forall fun i =>
    div_le_one_of_le₀ (s.one i) (s.positive i).le)).rate
  apply (hh.add (l.closeC.mulR (h.read.F hk.prev))).of_eq
  exact Eventually.of_forall fun _ => by rw [Tower.drift];ring

theorem hard_residual (hμ : s.μ = correction) (h : l.Regular J)
    (hk : l.Below (fun i => j i+1) J) {A : ℝ}
    (ha : ∀ᶠ i in l.L, |s.x i (j i) - two.root| ≤ A / s.t i) :
    l.H (-6) (fun i => s.residual i (j i)) := by
  have hj : l.Timed J (fun i => 1 / s.t i) j := by
    refine ⟨hk.prev,l.narrow,Rate.of_const A ?_⟩
    filter_upwards [ha] with i hi
    rw [abs_div,abs_of_pos (one_div_pos.mpr (s.positive i)),div_le_iff₀
      (one_div_pos.mpr (s.positive i)),mul_one_div]
    exact hi
  have he := ((second_order h hj hk (Eventually.of_forall fun _ => le_rfl)).sub ((hj.F.scale s.μ).change
    (by rw [hμ,correction_eq]))).diff l.one_div_t
  apply drop_t_sq (d := -2)
  apply he.of_eq
  filter_upwards with i
  rw [Tower.residual,sub_self,sub_zero]
  have ht := s.positive i
  field_simp
  ring

end Cut
end Triadic.Fine
