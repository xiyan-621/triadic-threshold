import Triadic.FactorialMean

/-!
# Local arithmetic at an adjustable precision

The same formulas are needed with bounded error along a whole path and
with error O(t^(-3/2)) at the bottleneck. An intermediate precision also lets
us sum a damped recurrence without truncating it at a logarithmic time.
-/
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Triadic.Fine
open Names

/-- At a bounded window coordinate, a relevant step is within order t^(-3/2). -/
def Tower.zoom (s : Tower) (i : ℕ) := s.v i ^ 3

theorem Tower.zoom_pos (s : Tower) (i : ℕ) : 0 < s.zoom i := pow_pos (s.v_pos i) 3

theorem Tower.zoom_le (s : Tower) (i : ℕ) : s.t i ≤ s.zoom i := by
  rw [Tower.zoom,← s.v_sq i]
  exact pow_le_pow_right₀ (s.v_one i) (by decide)

theorem Tower.zoom_sq (s : Tower) (i : ℕ) : s.zoom i ^ 2 = s.t i ^ 3 := by
  rw [Tower.zoom,← s.v_sq i];ring

namespace Cut
variable {s : Tower} {l : Cut s} {ε f g : ℕ → ℝ} {a b : ℝ} {d : ℤ}

structure Precision (l : Cut s) (ε : ℕ → ℝ) : Prop where
  low : ∀ᶠ i in l.L, 1 / s.zoom i ≤ ε i
  top : l.H 0 ε

structure Near (l : Cut s) (ε f : ℕ → ℝ) (a : ℝ) : Prop where
  prec : l.Precision ε
  error : l.H 0 (fun i => (f i - a) / ε i)

theorem Precision.pos (h : l.Precision ε) : ∀ᶠ i in l.L, 0 < ε i :=
  h.low.mono fun i hi => (one_div_pos.mpr (s.zoom_pos i)).trans_le hi

theorem standard (l : Cut s) : l.Precision (fun _ => 1) :=
  ⟨Eventually.of_forall fun _ => div_le_one_of_le₀ ((s.one _).trans (s.zoom_le _)) (s.zoom_pos _).le,Rate.const _⟩

theorem one_div_t (l : Cut s) : l.H (-2) (fun i => 1 / s.t i) := by
  simpa only [pow_one] using (show l.H (0-2*(1:ℕ)) _ from (Rate.const 1).div_t 1)

theorem narrow (l : Cut s) : l.Precision (fun i => 1 / s.t i) :=
  ⟨Eventually.of_forall fun i => one_div_le_one_div_of_le (s.positive i) (s.zoom_le i),
    l.one_div_t.up (by decide)⟩

theorem zoom_rate (l : Cut s) : l.H 3 s.zoom := by
  simpa only [Tower.zoom,zpow_natCast] using
    (Rate.zpow_v (l := l) (b := false) (3:ℕ))

theorem one_div_zoom (l : Cut s) : l.H (-3) (fun i => 1 / s.zoom i) := by
  simpa only [Tower.zoom,one_div,zpow_neg,zpow_natCast] using
    (Rate.zpow_v (l := l) (b := false) (-((3:ℕ):ℤ)))

theorem focused (l : Cut s) : l.Precision (fun i => 1 / s.zoom i) :=
  ⟨Eventually.of_forall fun _ => le_rfl,l.one_div_zoom.up (by decide)⟩

theorem Precision.const (h : l.Precision ε) (a : ℝ) : l.Near ε (fun _ => a) a :=
  ⟨h, Rate.zero.of_eq (Eventually.of_forall fun _ => by simp)⟩

theorem Precision.divide (h : l.Precision ε) (hf : l.H (-3) f) :
    l.H 0 (fun i => f i / ε i) := by
  apply (hf.mul l.zoom_rate).of_le
  filter_upwards [h.low,h.pos] with i hi hp
  rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos (s.zoom_pos i),div_le_iff₀ hp,mul_assoc]
  exact le_mul_of_one_le_right (abs_nonneg _) (by
    rw [mul_comm];exact (div_le_iff₀ (s.zoom_pos i)).mp hi)

theorem Precision.lift (h : l.Precision ε) (hf : l.H (-3) (fun i => f i - a)) :
    l.Near ε f a := ⟨h,h.divide hf⟩

theorem Precision.tiny (h : l.Precision ε) (hf : l.O d f) (hd : d < -3) : l.Near ε f 0 :=
  h.lift (by simpa only [sub_zero] using hf.hard hd)

theorem Precision.small (h : l.Precision ε) (hf : l.H (-3) f) : l.Near ε f 0 :=
  h.lift (by simpa only [sub_zero] using hf)

theorem Near.rate (h : l.Near ε f a) : l.H 0 f := by
  apply ((h.error.mulR h.prec.top).add (Rate.const a)).of_eq
  exact h.prec.pos.mono fun i hi => by rw [div_mul_cancel₀ _ hi.ne',sub_add_cancel]

theorem Near.diff (h : l.Near ε f a) {d : ℤ} (he : l.H d ε) :
    l.H d (fun i => f i - a) :=
  (h.error.mulL he).of_eq (h.prec.pos.mono fun _ hi => (div_mul_cancel₀ _ hi.ne').symm)

theorem Near.of_eq (h : l.Near ε f a) (he : ∀ᶠ i in l.L, g i = f i) :
    l.Near ε g a :=
  ⟨h.prec,h.error.of_eq (he.mono fun _ hi => by rw [hi])⟩

theorem Near.change (h : l.Near ε f a) (hb : a = b) : l.Near ε f b := hb ▸ h

theorem Near.add (h : l.Near ε f a) (k : l.Near ε g b) :
    l.Near ε (fun i => f i + g i) (a+b) := by
  refine ⟨h.prec,(h.error.add k.error).of_eq ?_⟩
  exact Eventually.of_forall fun _ => by ring

theorem Near.sub (h : l.Near ε f a) (k : l.Near ε g b) :
    l.Near ε (fun i => f i - g i) (a-b) := by
  refine ⟨h.prec,(h.error.sub k.error).of_eq ?_⟩
  exact Eventually.of_forall fun _ => by ring

theorem Near.mul (h : l.Near ε f a) (k : l.Near ε g b) :
    l.Near ε (fun i => f i * g i) (a*b) := by
  refine ⟨h.prec,((h.error.mulR k.rate).add (k.error.scale a)).of_eq ?_⟩
  exact Eventually.of_forall fun _ => by ring

theorem Near.pow (h : l.Near ε f a) (n : ℕ) :
    l.Near ε (fun i => f i ^ n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using h.prec.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Near.scale (h : l.Near ε f a) (c : ℝ) :
    l.Near ε (fun i => c*f i) (c*a) := (h.prec.const c).mul h

theorem Near.div (h : l.Near ε f a) (c : ℝ) :
    l.Near ε (fun i => f i/c) (a/c) := by
  simpa only [div_eq_mul_inv] using h.mul (h.prec.const c⁻¹)

theorem Near.move (h : l.Near ε f a) (hg : l.H (-3) (fun i => g i - f i)) :
    l.Near ε g a :=
  (((h.prec.small hg).add h).change (zero_add _)).of_eq
    (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)

theorem Near.replace (h : l.Near ε f a) (hg : l.O d (fun i => g i - f i)) (hd : d < -3) :
    l.Near ε g a := h.move (hg.hard hd)

end Cut
end Triadic.Fine
