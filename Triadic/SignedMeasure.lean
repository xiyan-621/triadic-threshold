import Triadic.Word

/-! # Signed estimates in the normalization of graph densities -/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

theorem margin_norm {v t u x : ℝ} {a b d : ℕ} (ht : 0 < t)
    (he : v^2 = t) (hm : |x| * t^d ≤ u * t^(2*a)) :
    |(t^2)^b * (x/(t^4)^a)| ≤ u * v^(2*(2*(b:ℤ)-2*(a:ℤ)-(d:ℤ))) := by
  have hv' : v^(2:ℤ) = t := he
  rw [abs_mul,abs_of_pos (by positivity : 0 < (t^2)^b),abs_div,
    abs_of_pos (by positivity : 0 < (t^4)^a),zpow_mul,hv',zpow_sub₀ ht.ne',
    zpow_sub₀ ht.ne',zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,zpow_natCast]
  rw [show t ^ (2:ℤ) = t^(2:ℕ) by rfl]
  have hp := mul_le_mul_of_nonneg_left hm (pow_nonneg (sq_nonneg t) b)
  rw [pow_mul] at hp
  rw [show (t^4)^a = (t^2)^a * (t^2)^a by
    rw [← mul_pow];ring_nf]
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (t^2)^a) using 1 <;> ring

namespace Cut
variable {s : Tower} {l : Cut s} {J : ℕ → ℕ} {A R : SetOf} {B D : Edges}
  {τ : Clock} {w : Edge ℕ → ℕ}

def Readable (l : Cut s) (J : ℕ → ℕ) := ∀ᶠ i in l.L, s.safe i (J i)
def Past (l : Cut s) (J : ℕ → ℕ) (B : Edges) (τ : Clock) :=
  ∀ᶠ i in l.L, ∀ e ∈ B, τ i e ≤ J i

theorem signed_exact (hs : l.Readable J) (hb : pts B ⊆ A) (ha : A \ R ⊆ pts B)
    (ho : Orientation (A \ R) B D w) (hτ : l.Past J B τ) (ρ : Pins s) :
    l.O (grade (A \ R) B D) (value A R B ρ (s.noise τ)) := by
  refine ⟨1,?_⟩
  filter_upwards [hs,hτ,l.ev (spec_eventually (A,R,B,D))] with i hi ht htest
  have hh := ((s.read hi (A,R,B,D) htest hb).2 ha w ho) (ρ i) (τ i)
    (fun e he => (ht e he).trans hi.1)
  have hm := margin_le (s.positive i) hh
  have he : density A R B (ρ i) (s.noise τ i) =
      density A R B (ρ i) (fun e a => s.t i^2 * s.sheet i (J i) a (τ i e)) := by
    unfold density
    rw [word_eq (m := s.noise τ i) (n := fun e a => s.t i^2 * s.sheet i (J i) a (τ i e))
      (fun e he => funext fun a => s.scaled (ht e he) a)]
  rw [value,he,density_tape,s.card,pow_one]
  exact margin_norm (s.positive i) (s.v_sq i) hm

theorem signed (hs : l.Readable J) (hb : pts B ⊆ A) (hr : R ⊆ A)
    (ho : Orientation (pts B \ R) B D w) (hτ : l.Past J B τ) (ρ : Pins s) :
    l.O (grade (pts B \ R) B D) (value A R B ρ (s.noise τ)) := by
  have h : (pts B ∪ R) \ R = pts B \ R := by ext;simp;tauto
  have hm : l.O (grade (pts B \ R) B D) (value (pts B ∪ R) R B ρ (s.noise τ)) := by
    have hh := signed_exact hs (A := pts B ∪ R) (R := R) (B := B)
      (D := D) (w := w) subset_union_left (by rw [h];exact sdiff_subset)
      (by rw [h];exact ho) hτ ρ
    rwa [h] at hh
  exact hm.of_le (Eventually.of_forall fun i => density_bound hb hr (ρ i) _)

theorem pad_rate (l : Cut s) : l.O 0 s.pad :=
  (((l.rateLog.pow 8).scale 2).add (Rate.const (2*reserve s.K))).add (Rate.const 1)

theorem cap_rate (l : Cut s) : l.O 0 s.cap := l.rateLog.pow 8

end Cut
end Triadic.Fine
